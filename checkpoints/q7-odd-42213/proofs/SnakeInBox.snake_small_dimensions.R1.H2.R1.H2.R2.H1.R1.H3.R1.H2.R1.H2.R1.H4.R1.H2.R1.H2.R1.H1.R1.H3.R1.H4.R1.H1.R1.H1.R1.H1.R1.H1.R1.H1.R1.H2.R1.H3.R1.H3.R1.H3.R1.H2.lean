import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1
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
private def s2749552 : Store4 := (node (node (node (node (node (lf 57349) (lf 32988906012708) (lf 4501428942933745877018) (lf 3309861)) (node (lf 13892722831) (lf 140200686117039) (lf 9445746396616225063072) (lf 3162463)) (node (lf 6510092321) (lf 1035945575865442438) (lf 1639378441399271468) (lf 138550545711156)) (node (lf 483375) (lf 12396576851988690042896) (lf 1153060608667254972) (lf 483375))) (node (node (lf 9463472261) (lf 12953526441) (lf 139103322218715) (lf 3260721)) (node (lf 1220629) (lf 35738289143840) (lf 1892455) (lf 3162479)) (node (lf 10773132750418941878276) (lf 8560262138234951729288) (lf 16040911055) (lf 136352864600136)) (node (lf 15906250925) (lf 5704933395) (lf 141304359002337) (lf 15906250925))) (node (node (lf 11208302727) (lf 1548349) (lf 12913288357382577635406) (lf 3277119)) (node (lf 1252047976952643590) (lf 55530236715013) (lf 1071984270166769830) (lf 125353990062096)) (node (lf 1324114368627269638) (lf 7315497029) (lf 811091) (lf 125359358771296)) (node (lf 16040452263) (lf 51682885648406) (lf 3187075) (lf 16040452263))) (node (node (lf 4899086345) (lf 1135012671898730668) (lf 17114587343) (lf 3260747)) (node (lf 155037179535378) (lf 56630687899719) (lf 16712016103) (lf 98967321215016)) (node (lf 468396903785332744) (lf 5302181903) (lf 1153058409375531192) (lf 468396903785332744)) (node (lf 11879702673) (lf 123709622493385) (lf 3195157) (lf 11879702673)))) (node (node (node (lf 1106053) (lf 846777897163456660) (lf 1810525) (lf 3227943)) (node (lf 2951623176328392572936) (lf 17114325179) (lf 57731139264581) (lf 3318163)) (node (lf 15100813457) (lf 40136939708425) (lf 16980484301) (lf 117660629778496)) (node (lf 1532079) (lf 114912858284177) (lf 69827243532351) (lf 1532079))) (node (node (lf 13221601413) (lf 136902151184553) (lf 1135030266232520916) (lf 3195187)) (node (lf 3556941829) (lf 106115557105825) (lf 56631493189671) (lf 3309935)) (node (lf 95119098552453) (lf 745549) (lf 1144045712428351662) (lf 123159530176596)) (node (lf 8707709976289488437388) (lf 1744981) (lf 17249067233) (lf 8707709976289488437388))) (node (node (lf 13355901063) (lf 35738221977645) (lf 123710025162959) (lf 3195205)) (node (lf 14429642887) (lf 11953940561512800755716) (lf 57731273498697) (lf 1376296)) (node (lf 127004935774343) (lf 15906513101) (lf 2072825) (lf 139653010145376)) (node (lf 26941189333009) (lf 119311441649815) (lf 3260675) (lf 26941189333009))) (node (node (lf 110512261111943) (lf 1432179870104240174) (lf 53332689952801) (lf 3211601)) (node (lf 119859250946194) (lf 56630687883271) (lf 128108608430249) (lf 117659019165736)) (node (lf 101716168335525) (lf 4058707078566841466894) (lf 8523833435) (lf 101716168335525)) (node (lf 106114751766673) (lf 1008925627905638600) (lf 3162391) (lf 106114751766673)))) (node (node (node (lf 1409359877) (lf 12752191654) (lf 53332555767885) (lf 3162411)) (node (lf 7674638256168252850316) (lf 17114325167) (lf 59930430971973) (lf 3309923)) (node (lf 29140078370853) (lf 468414498119122952) (lf 1957999) (lf 136352327729216)) (node (lf 4094042157) (lf 14027432137) (lf 69827176415294) (lf 4094042157))) (node (node (lf 2617319431) (lf 4094124083) (lf 69825498701915) (lf 3326259)) (node (lf 10182981059645083369476) (lf 9445602264933595480224) (lf 468430992672604198) (lf 3219847)) (node (lf 810742502202318980) (lf 1794253) (lf 1153052362330144944) (lf 138552693194836)) (node (lf 7449485359) (lf 50583239802900) (lf 17249050849) (lf 7449485359))) (node (node (lf 1140924423) (lf 11658630518499585720364) (lf 15101321423) (lf 3342661)) (node (lf 1543675913) (lf 112713432342661) (lf 57731273269289) (lf 1736788)) (node (lf 1384489) (lf 15906611405) (lf 2072805) (lf 139653278580836)) (node (lf 35737416572945) (lf 999917878962077846) (lf 3350935) (lf 35737416572945))) (node (node (lf 900812293645844612) (lf 1432213954964701230) (lf 53332622835744) (lf 3342673)) (node (lf 999887088542466190) (lf 118211393167559) (lf 16712016073) (lf 138549740404776)) (node (lf 101716705222821) (lf 13893165199) (lf 68727732019261) (lf 101716705222821)) (node (lf 12953460881) (lf 1117015867454554312) (lf 3326231) (lf 12953460881)))) (node (node (node (lf 2483200005) (lf 12752044182) (lf 12839366271999406669900) (lf 3309867)) (node (lf 5570207763) (lf 35738356162593) (lf 486445941139456036) (lf 3195245)) (node (lf 55528088969221) (lf 119310502125705) (lf 1648386740300070990) (lf 117661166649416)) (node (lf 7315365933) (lf 14027399313) (lf 140754602934462) (lf 7315365933))) (node (node (lf 2617434119) (lf 4501284810151336230938) (lf 69825364451415) (lf 3277117)) (node (lf 116560313360516) (lf 46734412161093) (lf 131407143297191) (lf 109960827043856)) (node (lf 56628003282983) (lf 5436448837) (lf 1153051262549885104) (lf 126458199326806)) (node (lf 7449600047) (lf 1761367) (lf 17249018049) (lf 7449600047))) (node (node (lf 1140924421) (lf 139101174472891) (lf 17114587355) (lf 3342663)) (node (lf 1476558856) (lf 1026937276964839556) (lf 66527500509225) (lf 1884262)) (node (lf 26940786647049) (lf 6376005711) (lf 1876149) (lf 138555109113976)) (node (lf 97318524493969) (lf 136903762043093) (lf 3326217) (lf 97318524493969))) (node (node (lf 112161729937549) (lf 12953575599) (lf 8302034753247350751392) (lf 3244381)) (node (lf 999903581216882830) (lf 127007083520135) (lf 68726792429645) (lf 117659824472116)) (node (lf 8560118009301034123400) (lf 53331750412305) (lf 68727664902204) (lf 8560118009301034123400)) (node (lf 1378133375302656018) (lf 8255152219) (lf 3326241) (lf 1378133375302656018))))) (node (node (node (node (lf 155653) (lf 32988906012692) (lf 14967087323) (lf 3326245)) (node (lf 927837190414786694) (lf 17114341567) (lf 6913040483) (lf 3211615)) (node (lf 53330676293649) (lf 1646665) (lf 16980484325) (lf 139650057355316)) (node (lf 163831125229612) (lf 12396644407632502292496) (lf 2089087) (lf 163831125229612))) (node (node (lf 11074084997) (lf 16711688377) (lf 123709890928845) (lf 3309873)) (node (lf 3556941843) (lf 35738289045536) (lf 61029942616135) (lf 3211631)) (node (lf 10773348923201055662084) (lf 8560262142083443769480) (lf 16040911023) (lf 138551887888456)) (node (lf 12684992677) (lf 6107619411) (lf 141304359002305) (lf 12684992677))) (node (node (lf 13355786375) (lf 35738222026805) (lf 123710025195735) (lf 3326271)) (node (lf 1237139) (lf 55531042086981) (lf 130857387475110) (lf 126453501706256)) (node (lf 11745435815) (lf 7315628109) (lf 811059) (lf 126458870415456)) (node (lf 16040583343) (lf 47834259308566) (lf 3195139) (lf 16040583343))) (node (node (lf 4899282953) (lf 1564735) (lf 1843297) (lf 3293515)) (node (lf 155037179789339) (lf 47833655336967) (lf 15638257865) (lf 105564391079976)) (node (lf 468400752277372936) (lf 7449862223) (lf 8523849851) (lf 468400752277372936)) (node (lf 106114751766697) (lf 136904298930389) (lf 3227925) (lf 106114751766697)))) (node (node (node (lf 1204357) (lf 12819308711) (lf 53332555817045) (lf 3260711)) (node (lf 2951695233922430500872) (lf 1564847) (lf 59930162520133) (lf 3342687)) (node (lf 15101075617) (lf 44535120453641) (lf 16980484269) (lf 123158187999296)) (node (lf 12483674284) (lf 15101206735) (lf 69826438225983) (lf 12483674284))) (node (node (lf 7231862348606289805445) (lf 1116998273120764072) (lf 1135030266232471756) (lf 3227955)) (node (lf 5704425477) (lf 7121298999747529801888) (lf 61029808136231) (lf 3342703)) (node (lf 125905692598437) (lf 745551) (lf 16040960177) (lf 125358553464916)) (node (lf 1433647) (lf 51132995624981) (lf 17249067201) (lf 1433647))) (node (node (lf 13356032135) (lf 68723839311925) (lf 140202833862871) (lf 3227973)) (node (lf 1761431) (lf 11953940565911115702276) (lf 57731273498665) (lf 1474612)) (node (lf 15503581351) (lf 14832738501) (lf 2040037) (lf 126459138850916)) (node (lf 35737416605737) (lf 122060287959238) (lf 3293443) (lf 35737416605737))) (node (node (lf 110510650499205) (lf 11732696719620923932718) (lf 53332555735073) (lf 3244369)) (node (lf 10805797015) (lf 12027664488512367419398) (lf 15638241481) (lf 123156577386536)) (node (lf 101716705222823) (lf 14966989007) (lf 8523833403) (lf 101716705222823)) (node (lf 12953460909) (lf 1117015867454570708) (lf 3227927) (lf 12953460909)))) (node (node (node (lf 2483101701) (lf 12752191638) (lf 68725987057749) (lf 3195179)) (node (lf 7674638256168252850312) (lf 1581121) (lf 57731139018789) (lf 3342691)) (node (lf 55528357437477) (lf 468418346611163144) (lf 69826438291535) (lf 138551351017536)) (node (lf 7315267629) (lf 15101206733) (lf 69826371108926) (lf 7315267629))) (node (node (lf 4764803079) (lf 8254890043) (lf 53332690001999) (lf 3178813)) (node (lf 117110136283283) (lf 9445602264933327044768) (lf 495453140528185382) (lf 1179664)) (node (lf 1026919682631049348) (lf 1794255) (lf 1071986469257216176) (lf 139652204838996)) (node (lf 4228243495) (lf 46734747664404) (lf 17249050817) (lf 4228243495))) (node (node (lf 2751537159) (lf 11658900736126696767532) (lf 17114603743) (lf 3211591)) (node (lf 2214780937) (lf 125908377215173) (lf 66527500738633) (lf 1753174)) (node (lf 26940786663461) (lf 14832738445) (lf 2072789) (lf 136354877866086)) (node (lf 11215841098488869093392) (lf 122060220711062) (lf 3178761) (lf 11215841098488869093392))) (node (node (lf 1207006484530044932) (lf 12953575611) (lf 53332488618016) (lf 3162451)) (node (lf 999903581619568790) (lf 127007486189767) (lf 16712016041) (lf 139649252048936)) (node (lf 8560118009301034123428) (lf 8781650092566125265038) (lf 68727731888189) (lf 8560118009301034123428)) (node (lf 3959857203) (lf 1794139) (lf 3195163) (lf 3959857203)))) (node (node (node (lf 4630683653) (lf 12953526453) (lf 12839492374438441861196) (lf 3326251)) (node (lf 3422740499) (lf 35738221944865) (lf 468429893160960036) (lf 3244397)) (node (lf 29140078338053) (lf 8560262142083443769540) (lf 1648378493358686254) (lf 123158724870216)) (node (lf 3984766962290204639244) (lf 15101206673) (lf 1153061708313116862) (lf 3984766962290204639244))) (node (node (lf 4764917767) (lf 12819341499) (lf 69825364418639) (lf 3309885)) (node (lf 1237015) (lf 55530505183301) (lf 130857454854342) (lf 116557896908816)) (node (lf 56627600613383) (lf 6241787981) (lf 1007715) (lf 136353804124246)) (node (lf 4058562945784431820814) (lf 52232641470535) (lf 17248821441) (lf 4058562945784431820814))) (node (node (lf 2751537157) (lf 106115557138605) (lf 140202699579599) (lf 3162443)) (node (lf 2147663880) (lf 1630279) (lf 13282128667113555558440) (lf 2031736)) (node (lf 57727649128485) (lf 7449747535) (lf 1745077) (lf 139654620758136)) (node (lf 11879702697) (lf 123709622509769) (lf 3178765) (lf 11879702697))) (node (node (lf 112161729912964) (lf 1581247) (lf 9445746397716005191840) (lf 3277149)) (node (lf 1318945) (lf 127008023109831) (lf 68726792429613) (lf 123157382692916)) (node (lf 8560118009301034107016) (lf 53331750395977) (lf 68727664771132) (lf 8560118009301034107016)) (node (lf 1482805) (lf 6376087635) (lf 3178789) (lf 1482805))))) (node (node (node (node (lf 155655) (lf 29140413874196) (lf 14832853147) (lf 3162407)) (node (lf 44533509398541) (lf 1564859) (lf 194620404039779) (lf 3244383)) (node (lf 1297089473536073744) (lf 44535120453701) (lf 15906676941) (lf 109964048269376)) (node (lf 1433773) (lf 123709085573321) (lf 69827243663455) (lf 1433773))) (node (node (lf 13221568645) (lf 16711622825) (lf 139103322218701) (lf 3326257)) (node (lf 5704425491) (lf 35738154827808) (lf 61029808365639) (lf 3244399)) (node (lf 10773348927599370608644) (lf 8560262142083443753096) (lf 17114718415) (lf 139651399532616)) (node (lf 11611185293) (lf 5839151123) (lf 17249067257) (lf 11611185293))) (node (node (lf 11208351879) (lf 68723839311931) (lf 140202833862875) (lf 3350935)) (node (lf 14429642899) (lf 55531042021381) (lf 1908841) (lf 138548129792016)) (node (lf 11342766215) (lf 6241755149) (lf 679987) (lf 136354475212896)) (node (lf 1450033) (lf 51682885550102) (lf 3227907) (lf 1450033))) (node (node (lf 79791760605864921497911300) (lf 69823350956091) (lf 53332690051153) (lf 3342667)) (node (lf 12550627475) (lf 56629748359175) (lf 15638257833) (lf 109962437656616)) (node (lf 468400752277356552) (lf 6375989263) (lf 8389615707) (lf 468400752277356552)) (node (lf 97318390276241) (lf 136903762026697) (lf 3277077) (lf 97318390276241)))) (node (node (node (lf 1204359) (lf 12819308695) (lf 68725987057755) (lf 3309863)) (node (lf 97317584773257) (lf 17114325167) (lf 59930162520101) (lf 3162467)) (node (lf 123708011454609) (lf 44535120437257) (lf 15906480301) (lf 125357211287616)) (node (lf 1417261) (lf 123709085573265) (lf 69827176546398) (lf 1417261))) (node (node (lf 1105927) (lf 1531963) (lf 1826911) (lf 3277107)) (node (lf 5704687637) (lf 9445602264933595545776) (lf 495453140528414790) (lf 3252619)) (node (lf 99517145063557) (lf 181425459019852) (lf 17248690353) (lf 126458065109076)) (node (lf 3288719399) (lf 51132995510293) (lf 141304358772929) (lf 3288719399))) (node (node (lf 7305658333200028598407) (lf 68723839311917) (lf 15101321431) (lf 3260741)) (node (lf 14429642887) (lf 117111747322053) (lf 66527500755017) (lf 1572928)) (node (lf 15503515783) (lf 15906480325) (lf 2040021) (lf 136354743648356)) (node (lf 26941055115281) (lf 122060287959190) (lf 3318163) (lf 26941055115281))) (node (node (lf 110512261111941) (lf 1432213955031851066) (lf 53332622934096) (lf 3260753)) (node (lf 14966595739) (lf 12027736546106405347334) (lf 15638241449) (lf 125355600674856)) (node (lf 101716168335497) (lf 14966972615) (lf 2072701) (lf 101716168335497)) (node (lf 12953460905) (lf 1117012018962530504) (lf 3277079) (lf 12953460905)))) (node (node (node (lf 4630585349) (lf 12349390998) (lf 68725987057741) (lf 3244331)) (node (lf 1543675923) (lf 35738356260913) (lf 59930162274341) (lf 3178857)) (node (lf 29139809902597) (lf 468418346611146760) (lf 69826438291503) (lf 139650862661696)) (node (lf 4094009381) (lf 15101206729) (lf 140754603065566) (lf 4094009381))) (node (node (lf 1543626759) (lf 4228341811) (lf 69825498701911) (lf 3195197)) (node (lf 117110136283269) (lf 9445602263833815416992) (lf 131407277777063) (lf 98965710602256)) (node (lf 1368103) (lf 14631420108) (lf 1153052362329948336) (lf 123159664394326)) (node (lf 3154436111) (lf 50583239688212) (lf 141304224555201) (lf 3154436111))) (node (node (lf 4899020807) (lf 11658900734477227950124) (lf 140202699612375) (lf 3227975)) (node (lf 2214764553) (lf 1026937276964864197) (lf 66527500738601) (lf 1835104)) (node (lf 22542605918217) (lf 8707854109071898083468) (lf 2072757) (lf 138553901154406)) (node (lf 11215908654132681342992) (lf 123709622509781) (lf 3211529) (lf 11215908654132681342992))) (node (node (lf 94567664820356) (lf 12953575611) (lf 123710025179297) (lf 3277139)) (node (lf 999903581619568782) (lf 127008023060679) (lf 15638012073) (lf 105565196386356)) (node (lf 8560081976655523119240) (lf 1712209) (lf 68726792364093) (lf 8560081976655523119240)) (node (lf 3557187603) (lf 6376104027) (lf 3326235) (lf 3557187603)))) (node (node (node (lf 4630814725) (lf 12416622761) (lf 12839492372788973043788) (lf 3178801)) (node (lf 5570224147) (lf 292768064666468384) (lf 486445941139210276) (lf 3309933)) (node (lf 55528894341157) (lf 7969930299079227113608) (lf 1648386740299874350) (lf 125357748158536)) (node (lf 11879686309) (lf 5839167571) (lf 140203706269886) (lf 11879686309))) (node (node (lf 4765048839) (lf 12819325083) (lf 12913153249393756520526) (lf 3326269)) (node (lf 5838659603) (lf 55531042054213) (lf 130857454854310) (lf 117657408552976)) (node (lf 1324083581899038726) (lf 7315529805) (lf 1007699) (lf 138552827412566)) (node (lf 12819226791) (lf 52232641372183) (lf 9482770506747171569856) (lf 12819226791))) (node (node (lf 4899020805) (lf 139101174472885) (lf 14967038159) (lf 3195211)) (node (lf 2147647496) (lf 47834058006599) (lf 15638257893) (lf 2064508)) (node (lf 216195324652584968) (lf 6375989319) (lf 2039929) (lf 139654889193596)) (node (lf 106114751783057) (lf 136904298930391) (lf 3260685) (lf 106114751783057))) (node (node (lf 9731956871) (lf 17114341567) (lf 9445746397716005126304) (lf 3293533)) (node (lf 4362346513) (lf 963883583378350214) (lf 1639378441399468108) (lf 125356405981236)) (node (lf 385069) (lf 53331750395921) (lf 563017030879117372) (lf 385069)) (node (lf 29140480991253) (lf 8255168603) (lf 3195173) (lf 29140480991253))))) (node (node (node (node (lf 141838207991812) (lf 32988905898004) (lf 122060556427418) (lf 3211559)) (node (lf 44533509529617) (lf 17114325179) (lf 1876069) (lf 3293535)) (node (lf 12953329809) (lf 57729259987013) (lf 15906676909) (lf 116561118134336)) (node (lf 1532077) (lf 14027448521) (lf 69827243663423) (lf 1532077))) (node (node (lf 11074117765) (lf 106115288703145) (lf 1008927827197329612) (lf 3162419)) (node (lf 46732801122323) (lf 106115691421857) (lf 61029808365607) (lf 3285391)) (node (lf 99517413531813) (lf 647245) (lf 17114718383) (lf 117661971955796)) (node (lf 15906349229) (lf 12470404365078758055954) (lf 141304358969569) (lf 15906349229))) (node (node (lf 13355835527) (lf 68723570860085) (lf 15101321435) (lf 3178821)) (node (lf 1237127) (lf 11953868503918762827780) (lf 66527500755045) (lf 139647641436176)) (node (lf 15503532199) (lf 14027432133) (lf 67076786634802) (lf 138553498501216)) (node (lf 35737416622121) (lf 122610110881991) (lf 3252619) (lf 35737416622121))) (node (node (lf 110510650499207) (lf 69823350956079) (lf 53332690051105) (lf 3178833)) (node (lf 14698373275) (lf 56630687948871) (lf 136904835915945) (lf 116559507521576)) (node (lf 97318121824421) (lf 7449731087) (lf 8389615675) (lf 97318121824421)) (node (lf 11879686313) (lf 136904298930377) (lf 3293461) (lf 11879686313)))) (node (node (node (lf 9798992004) (lf 12416508055) (lf 68725718605909) (lf 3326247)) (node (lf 7674566190327676371080) (lf 2089151) (lf 55531981545509) (lf 3228003)) (node (lf 1351717) (lf 468418346611163204) (lf 1135037413527748780) (lf 126456722931776)) (node (lf 3288703013) (lf 123709085556937) (lf 69827176546366) (lf 3288703013))) (node (node (lf 1543577607) (lf 4228358203) (lf 53332690034775) (lf 3309875)) (node (lf 46732801122309) (lf 9445602264933595545760) (lf 495453140528414758) (lf 3187075)) (node (lf 125906229469349) (lf 1695949) (lf 1153052362330144976) (lf 136353669906516)) (node (lf 4228259887) (lf 50583239802948) (lf 17249050873) (lf 4228259887))) (node (node (lf 1122313) (lf 68723570810925) (lf 140202833862863) (lf 3293509)) (node (lf 2214780949) (lf 125907840344261) (lf 66527500754985) (lf 1638472)) (node (lf 1035923583082487942) (lf 13758931085) (lf 2039989) (lf 138553766936676)) (node (lf 35737416605713) (lf 118761685827734) (lf 3326211) (lf 35737416605713))) (node (node (lf 110512261177481) (lf 1432213955031851054) (lf 53332622934048) (lf 3293521)) (node (lf 14966595735) (lf 12027736550504854511622) (lf 128108474212521) (lf 126455112319016)) (node (lf 128105521160359) (lf 16040714439) (lf 68727732019293) (lf 128105521160359)) (node (lf 11879653521) (lf 1117015867454570696) (lf 3293463) (lf 11879653521)))) (node (node (node (lf 4630618117) (lf 104465954029718) (lf 68725718556749) (lf 3260715)) (node (lf 3422724115) (lf 35738356260897) (lf 486445941139456068) (lf 3178861)) (node (lf 55528894308389) (lf 119311039013063) (lf 61029808201775) (lf 116561655005256)) (node (lf 7315234853) (lf 123709085524113) (lf 140754603065534) (lf 7315234853))) (node (node (lf 4764852231) (lf 3959840795) (lf 69825498701903) (lf 3244349)) (node (lf 116560313360530) (lf 1613893) (lf 128108608413863) (lf 105562780467216)) (node (lf 25841275035655) (lf 1679437) (lf 1153052362061512880) (lf 125358687682646)) (node (lf 7449468967) (lf 990910679573102740) (lf 17249018081) (lf 7449468967))) (node (node (lf 40134925950983) (lf 106115557187765) (lf 14967070935) (lf 3293511)) (node (lf 2147663892) (lf 954875284611965060) (lf 57731139051561) (lf 1867876)) (node (lf 26940786663433) (lf 5436465223) (lf 1876181) (lf 139653412798566)) (node (lf 106114751783081) (lf 119311441764553) (lf 3293449) (lf 106114751783081))) (node (node (lf 112159850864772) (lf 140200686117051) (lf 9445746397716005191888) (lf 3178845)) (node (lf 999903581619536014) (lf 118210990497927) (lf 1941613) (lf 109963242962996)) (node (lf 8560118005452542083208) (lf 53331750412361) (lf 68727664902236) (lf 8560118005452542083208)) (node (lf 3959840787) (lf 6241869907) (lf 3211553) (lf 3959840787)))) (node (node (node (lf 2508919334607006007301) (lf 16711622837) (lf 123709890978005) (lf 3211569)) (node (lf 3025491222364862709779) (lf 35738289143856) (lf 1062977070777794724) (lf 3342701)) (node (lf 55528894275589) (lf 8560226109437932765320) (lf 17114718439) (lf 126457259802696)) (node (lf 11879686285) (lf 6107603027) (lf 17249067261) (lf 11879686285))) (node (node (lf 10134560903) (lf 104466222637210) (lf 12913288357932669026382) (lf 3211583)) (node (lf 5838659591) (lf 46734143692805) (lf 127558852591782) (lf 123154966773776)) (node (lf 1324114368224616454) (lf 6241755205) (lf 1007667) (lf 139652339056726)) (node (lf 11745419407) (lf 51682885648454) (lf 3162371) (lf 11745419407))) (node (node (lf 2751602697) (lf 139101174472877) (lf 17114587351) (lf 3244363)) (node (lf 155035032051730) (lf 56630151028807) (lf 128108608659625) (lf 2080894)) (node (lf 468400752277372964) (lf 7449731143) (lf 16711884985) (lf 468400752277372964)) (node (lf 12953460911) (lf 136903762043081) (lf 3178773) (lf 12953460911))) (node (node (lf 11745239183) (lf 12953575599) (lf 9445746397715736690848) (lf 3342685)) (node (lf 6509830161) (lf 1035941177416278150) (lf 1639370194458083372) (lf 126455917625396)) (node (lf 483373) (lf 53331750363153) (lf 68726725247036) (lf 483373)) (node (lf 33538661720085) (lf 6376087579) (lf 3227941) (lf 33538661720085))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xefa3afc2e1077d 0x35a3b0c2e70866 0x158c2c84763815a 0x1d9e1ce83c08ecb) (w 0x1da62bb853d075d 0x9de13b82810315 0x80a3b5c53d0b21 0xb841e2476d815a)) (q (w 0x1dc61ce83b08edf 0x1dce22482f107a1 0x62a305c6a70c15 0x12b213fc27504fe) (w 0x42c38847758906 0x1ac432e47778e8a 0x1dee14185988ef3 0x126a3bec28f042d))) (q (q (w 0xa3c109477f8a82 0x1c14277870c8f03 0x1e0438a47838dc6 0x1e1e17a83ce8f0b) (w 0x16323c4c44d0799 0x1e361df878b8a7a 0x17ca17bc2f707a1 0x1e3e34185f38d62)) (q (w 0x62a3c8c4f10ac1 0xb341db479383c6 0x1e560f682b4859b 0x198a2e6c5cd0bdd) (w 0x60c19686190d12 0x1c842a786f68bdf 0x2ce059800e8f2f 0xd861b083670f19)))) (q (q (q (w 0x186a1b3c2630425 0x126a30dc1830ba2 0x1ab42f5478d8a86 0x17c62e885f08bd7) (w 0x62a3ccc143042d 0x13dc2c0479b850e 0x1e7e1ce83b28f3b 0xeca3d0c5690b21)) (q (w 0x18640c147a38a8a 0x100c1a583348c33 0x1e9623f848106da 0x1e9e28581e70a71) (w 0x2ca3d4c117040d 0x158c2bd40b3816a 0x15ea3d5c24b016b 0x10d41df47ad8a7e))) (q (q (w 0xcb43bc86a28f5f 0x17123d9c51b0f63 0x1c30a87b58d5a 0x1c3da865e8f6f) (w 0x13dc2bc47b5865a 0x1eee356865e8f73 0xeba3dec53b0931 0xe743d747bf857a)) (q (w 0x1f0e08b849a8f83 0x196a2e7c5d10b9d 0x1cc19685db0d5e 0x1f162a084968ba3) (w 0x45c0af47c7875e 0x1f2e125857a8f93 0x1f3608b84d70935 0x1c123e7c10108dd))))) (q (q (q (q (w 0xec23e8c70d057a 0x90415847d3815a 0x1f5e10585968fab 0x68629b81a10a5d) (w 0xa3c2cb47d98316 0xf1c2ca47db8972 0x68428743c78ac2 0x115c1e647dd8a5e)) (q (w 0x1f7e2a686d088af 0x15da3f0c4d702c1 0x14f41d847e38ac6 0x171c2e280068fcb) (w 0x171e2a283b08b8b 0x152c39b47e78826 0xbd43f38205022e 0xed23f3c4130ee2))) (q (q (w 0xaf436747e9857a 0x152c1da86d70fd7 0x1f7c05687e70826 0x171e2e382048fcf) (w 0x1b223f6c27b0425 0x3723f3c1470fce 0x135c18847ef8202 0xaf418847f180c6)) (q (w 0x1fd603184d70fe7 0x153c2a586e10dfa 0x1f9c3ef814705b6 0xbd43e086f88fef) (w 0x15742a787970e06 0x1f7c3f387f705b6 0xaf437e46f98fb6 0xb6c3f847978dee)))) (q (q (q (w 0x1f6e30d86aa8f83 0x15da3f3c0bb01ad 0x153c3cb47f78682 0xbd42b187cb0a96) (w 0x18c0b147f98826 0x1bf43e086e08ff7 0x152c17a87f90dee 0x51c2b184130f96)) (q (w 0x1edc0c147c18a9e 0x1fe629f82028f6f 0x1f2e3e5824b015a 0x15da30ac6150305) (w 0x15da3fec3b10a7a 0x14ec24b47ff8a7e 0x200e03183109003 0xcb2402c0fb01b9))) (q (q (w 0x95c0c5465f8cbe 0x201e2dc86cc84af 0x1b7a3e0c6f90f82 0x14f42bd48098b4a) (w 0x1f04404480b875e 0x152436e47c18df2 0x203e3d18204901b 0x1b2a408c0ad0409)) (q (w 0x4043664813815a 0x205e29f8590902b 0x1a40cc411075d 0x3722dfc5c10b7e) (w 0x1f0440645c1815a 0x206e05687708f83 0x202240ec0bb0789 0x20261ce82db0f5e)))))) (q (q (q (q (q (w 0x1b4a40fc42d08dd 0x1f0436e86f91012 0xe741e146f98a92 0x146c13287da8f83) (w 0x1f6e2c685910372 0x36a3f0c1170fc1 0x10d4237480980c6 0x1be637c86d09043)) (q (w 0x1ee2411c0a901b9 0x10b41e647b98496 0x80a412c46f0176 0x18c06e48278f5a) (w 0x20ae3d486d69053 0x1672416c0630fc1 0x51c371482f8512 0x20ce2a786ca9063))) (q (q (w 0x15ea37cc54d0df1 0x74415248358826 0xcb43bc8682906f 0x20a41cc4410ef3) (w 0x96c12b41bf837e 0x1f5e25c87d684af 0xc5c0de82870fb1 0x165c2ca836d05fa)) (q (w 0x12c3eb8561078e 0x1c92143c4b9096e 0xf9c3a887330fea 0xc5e2b0854b0a9a) (w 0x45c1e3c0ad040d 0x1d743a887330496 0x1c542a4854b0a9a 0x153c38183170446)))) (q (q (q (w 0xa1c3a481470de6 0xa1e37c84b705b6 0xeda18bc44d08f1 0x16dc3a444b7856e) (w 0xa1c2d282870df2 0x8142a18498850f 0x14dc1a485308973 0xf0c2a084ac8693)) (q (w 0x1f660ef82b28faf 0xf2a3fac07f0125 0x12d429c483b8886 0x112c2cc44b58a6a) (w 0x20fe2298598907b 0x1922420c1eb0569 0x2ec3c246498d62 0x12402582148f0b))) (q (q (w 0x144c28a85ee9087 0x211e2a084b0908b 0x1e42424c3950649 0x13842b0484b87ce) (w 0x213e20280e8909b 0x2102428c1df04ad 0xe3c240484184b6 0x7ac13f438f884a)) (q (w 0x11fa429c2af056a 0x85242ac38b0892 0x16dc42648578176 0x216616d84b0909b) (w 0xf3242dc27d0421 0x144425d485d87aa 0x1364267871e90bf 0x218e17083c290c3))))) (q (q (q (q (w 0x1f62432c043097d 0x147c2ca486784ee 0x173e2e7800690d3 0x95a435c14d0429) (w 0x21b615a82b304f2 0x842146c28d0f35 0x6f410a41c18382 0x120c25741bd8426)) (q (w 0x21be2d887128f37 0xb84438c4830961 0x21d613e821290e7 0xc8a1b9c08106e5) (w 0xaca43bc39509c6 0x1f0243cc10b04fe 0x9e43ec487b85c2 0x1f6612f82590316))) (q (q (w 0x21f612f82590315 0x85a42fc2db10bd 0x158c2c7487f84f6 0xcb43dd864a9103) (w 0x214442947bb8592 0xa242cc486d90da 0x1140df42898316 0x1dce1ed8772837f)) (q (w 0x212a43ac21b10e9 0x1324439484b8b6e 0xd8621d836090e7 0x1a2e5c5cb000d) (w 0x172400345c38b86 0x17263088182800f 0x60a308c6130305 0x18ac0fc41838c2e)))) (q (q (q (w 0x185e31681f88c27 0x7e2314c62903f1 0x189c0fc462b8c5e 0x7e631881f88c4f) (w 0xcb2316c65b0659 0x1984196462f8cba 0x196e331832c8c63 0xe9a196c6650659)) (q (w 0x19cc1d3465d8cea 0x19863478484874f 0x1212331c6930909 0x1a3424246658d22) (w 0x17a635785e8890b 0x1a02302c6af0c09 0x1abc35046738d5e 0x172635785c88ceb))) (q (q (w 0x18b2313c6af0c4d 0x1abc1d3462d8d5e 0x12163578484874f 0x17f22f0c6b10bc1) (w 0x1ac431a45fd8d62 0x1a0635886988c6b 0x18422e1c6b10b85 0x1ac431446118d62)) (q (w 0x18be358862e8c53 0x17fa2f1c6ad0bc5 0x1ab430445ff8d5a 0x192e356864a8c13) (w 0x184a32ac6ad0ca9 0x1ab433046138d5a 0x1936353864c8cc3 0x18822eec6a70bb9))))))) (q (q (q (q (q (q (w 0x1a9c33646218d4e 0x1e35380068cdb 0x18c20c1c6a70305 0x1a242eb46318d4e) (w 0x179e34485e68baf 0x195a327c6890c9d 0x1a2433746578d12 0x19f6344867c8cdf)) (q (w 0x172a343c6890d0d 0x1a2432d45cb8d12 0x190e32286428cb7 0x17d2301c6450c05) (w 0x191430745f58c8a 0x176632285d88c1f 0x17e231ec6450c79 0x191431245f98c8a))) (q (q (w 0x7e632281f88c4b 0x12e2322c5430409 0x45c24e44b9822e 0x45c3c682008d13) (w 0x136426a871c8d1b 0x7d40f987b68d1f 0x81c10181150d23 0x1a660a384be8d27)) (q (w 0x64c350c3410bdd 0x1712353c4990936 0xf141d286ad85c6 0xaf439246af8782) (w 0x134c3a846b18ea2 0x134c37e48838e4a 0x134c39148858dee 0x51c25e48878e9e)))) (q (q (q (w 0xaca444c4ed0a3e 0x14ec2bb427984f2 0xe7c3da488b8932 0x43c24d488d8742) (w 0xebc05085410412 0x1e8c101488f876a 0x4e409d87b69123 0x7a40ee818a9127)) (q (w 0x7a621887a083bb 0x11c22c3c5870a8d 0x1c2f647a18b16 0xe444bc0c1112b) (w 0x36c0b180ab014a 0x32c3f6489981ba 0x151a44ec21b1137 0x3ec3f3489f8916))) (q (q (w 0x228620583ae8fcf 0x228e205843108dd 0x9ba452c45f0b31 0x151a136c26d0302) (w 0x115419a426f891e 0x22a60c18638914f 0x117c3bd48ab84aa 0x1792457c5a3115b)) (q (w 0x46416348b1800e 0xc52459c4970932 0x166245ac063057a 0x10241d848b78b46) (w 0x22ee14182b09173 0x205245ec21b0425 0xb1400f48bf913a 0x7e08c805b0156))))) (q (q (q (q (w 0x230636782f50db1 0xbda461c0cd001d 0x104c23940c98192 0x2316319825085ef) (w 0x232611988c78b92 0xb6c17a87750ea9 0x15fc46485769197 0x15ec2b288389193)) (q (w 0x8bc2c748cd816a 0x233e32d88390c32 0x59424e805b058d 0x234e2b3857a91a3) (w 0x163a461c0c51185 0x164a46ac1af0362 0x1b7246bc1af0362 0x144429a48d98aaa))) (q (q (w 0x18bc33445358b1e 0x36c01c816091b7 0x236c1c048dd80a6 0x23860e886cc91bf) (w 0x167c471c28f0b31 0x1404340861e91cb 0x239e0c9833d03aa 0x23a631686970a01)) (q (w 0x23a2475c05b02c1 0x16ac45d48ed8326 0x23be28d858c9177 0x63c353853b0906) (w 0x187c35181d502fe 0x172430e48f18c5e 0x64c28048f383aa 0xb1c2e7865091eb)))) (q (q (q (w 0xf5c1e648f78036 0x23ee2cf859491f3 0xcb247ec01b01b9 0x17c646e80c10be2) (w 0x127406082c11129 0x36c06e809511ba 0x184c30a489580c6 0x146c2c748ff846a)) (q (w 0x240e2d5877a9203 0x1554482c55b0e61 0x754312832c920f 0x15dc46a819109f2) (w 0x158c05a8431086e 0x242412285ee9213 0xd6405a819111aa 0x15dc27c843108e6))) (q (q (w 0x12c428d49098ac6 0xe401d88cf091a 0x36c05280c111ba 0x2354484805f01ba) (w 0x18c42f680b50322 0x13e4218865b0d52 0x11cc1ac85630aee 0x30400080b0919f)) (q (w 0x18c42ef85ed1217 0x37406d80950c5a 0xd640fd890900be 0x15dc27c843108e6) (w 0x151a2f6c8cf0ac6 0x242628d88cf8906 0x13e41cf87bf0701 0x19cc33785770882)))))) (q (q (q (q (q (w 0x23cc30e86230ace 0x15fa486c35903aa 0x244627d890f8322 0x18e415e866d0701) (w 0x23341cf8251075e 0x244e23983591072 0x245627c82c30f8d 0x244448681811225)) (q (w 0xe02486c91508e6 0xebc30c82bd0cde 0x20e4466839f048a 0x914469491386b2) (w 0x71c4898472922f 0x243648a8911121a 0xebc24a88dd112d 0x29441c88c9073e))) (q (q (w 0x72406e80db003e 0x243402f81d1010a 0x11cc1ac8911122a 0x36c04a890a803f) (w 0x2161c0806301ba 0x17a4337857709f2 0x187431185670bc2 0x24440ea88f30c3e)) (q (w 0x151a464c47306b2 0x1fc41c086690c52 0x125424688970076 0x36c0b080950232) (w 0x942486c1fb01ba 0x18c1c086690c6a 0x15941fd8577121a 0xd640fd8839119a)))) (q (q (q (w 0x22ee08388ba8c6b 0x15da31ac63508e5 0x233627c83391002 0x23240c081ad0c69) (w 0x11cc466891103f6 0x193c3114635917e 0x173433780848c47 0x23341ac86190bce)) (q (w 0x18d40e3891708e6 0x21645f891103f6 0x2c22f3c48d0a8d 0x23e436746359162) (w 0x2ec21688b18da2 0x21402f837f01b6 0x22fc23985ed003e 0x11ba00fc8d903f6))) (q (q (w 0x12c200fc01f117e 0x14c06040858076 0x6c40d6879a8bdb 0x16c05580dc9193) (w 0x24462418498921b 0xec41da82c31119 0x86c12b82089227 0x246e1b184ac9233)) (q (w 0x16c47e491d86ba 0x36c04a85ce91fb 0x247e0ac811901ba 0x212490c25d0db9) (w 0xa3c45240858072 0xce416349238e2a 0x249e22f875c924b 0x125a494c51f0a6d))))) (q (q (q (q (w 0x18c0b0492b8906 0x247c475492d8282 0x23ae34b869f0b7e 0x28448c85550e25) (w 0xca41c0491981ba 0x1044058491f8656 0x75430f85e10c5e 0x36c06e81ab012a)) (q (w 0x63c0ac81191232 0x23a2497c1fb021e 0x1a9c24c817f0686 0xcfc1a1849c9263) (w 0x24d6052841c9267 0x197c31885c50cf6 0x24e6134858e926f 0x23540ea851b02fe))) (q (q (w 0x14ec32086250d52 0x1264318832d0cb6 0x24bc49988ed1222 0x24be21b83f508ce) (w 0xd404483450ba1 0xd1604a8119112e 0x2541a289330be1 0x17c0e680db01ba)) (q (w 0x11941fa8437125e 0x2641d341cd88ce 0x8621a2c3ab07ee 0xd6c48443ab8196) (w 0xd142c8858d11fe 0x18742b580950cea 0x75447980db01ba 0x235c0fd818f02b2)))) (q (q (q (w 0x183c49689248ba3 0x1a8c355840b0c92 0x16341ad851b11e2 0x126424e853b11fa) (w 0x239c2e888dd1222 0x1746238833b11ae 0x24640de821b11c1 0x6f602f80db0176)) (q (w 0x7a42c8853b1261 0x58409a821904c6 0x36c05d81bd021e 0x11c42e8805f06f2) (w 0x7c0e688d7117e 0x22cc1d68496837b 0x17461a188ec839b 0x18bc13286a31201))) (q (q (w 0x1264488853b0bde 0x186c34f45f19266 0x2c246bc8f51167 0x14ec2c648e18816) (w 0x174413281e891cf 0x14ec3ed48f191ae 0x23c647884991222 0x99429d88d70931)) (q (w 0x23c41ad85930b1a 0x120c0e648f18676 0xec2c783130a36 0x1a8c32582650ad6) (w 0x18bc32f85ef126e 0x7342088904839b 0x56408c80db01ba 0xfd421b85d10be2)))))))) (q (q (q (q (q (q (q (w 0x72c0e3810108ca 0x9942b58590839b 0x125c1ad88e69203 0xeb448088d70bde) (w 0x3742ad87311146 0x11c419d88f102b2 0x40400f8555039a 0x6f60de81cb038e)) (q (w 0x7362cf85b30e29 0x2c42ef86730881 0x2541fa83270822 0x23c61fa883891cf) (w 0x73438985ab0eb9 0x86c4908208839b 0x73444e8922920b 0x24661a184969213))) (q (q (w 0x249c490c51f0b35 0x1072493c75d0eaa 0xeb4163864b0cf2 0x19e60de89088c97) (w 0x12ea484c59f0dbd 0x24be271892d85ea 0x1d5439189318a3e 0x2426484893b8eba)) (q (w 0x249a49ec4830109 0x249e2aa875d051e 0x225c189893d1212 0x7c23288f106ba) (w 0x37404a8119037a 0x19e4080815901b6 0x1784470862e927f 0x241a2f0c3810cd2)))) (q (q (q (w 0x225c01d87f1075a 0x36c06e8119012a 0x249a470c10102b2 0x17824a0c897127a) (w 0x4640e881fb11c2 0x56406d80dd012a 0x24f448448e18202 0xddc4a08095112e)) (q (w 0x7c49f847111c2 0x37404a8119037a 0x19e4080815901b6 0xcec473847091c3) (w 0x46406d80dd11c2 0x6f400f81fb02b2 0x23c2470c6790202 0x23d424e48e79266))) (q (q (w 0x19a43248681058e 0x11c42f08381014a 0x18c06b893311ce 0x24d22f0c0db00b6) (w 0x23d434e88eb0cfa 0x1784195864b093a 0x35c031805b02ae 0x178649988dd01b6)) (q (w 0x1274492840b0c5d 0x19a4324868111ea 0x502324c9330702 0x181c47a864b9222) (w 0x2542e785c30d3e 0x11c2475c16101ba 0xc7a324c8e70c92 0x1b1c27182f50732))))) (q (q (q (q (w 0xadc2cf87250eae 0x19f420e83b30d8f 0x1272473c8f50d3a 0x24ec49988e70d8e) (w 0x225c04e8871124e 0x239e195835d0d8f 0x239c23883570d8d 0x55c06886490656)) (q (w 0x2374475804f00c6 0x7440e385e11266 0x5020abc1fb0202 0x23d424186970c0a) (w 0x23f40b0849d0936 0x2374499815700b6 0x4040de801f11c2 0x22920abc679038e))) (q (q (w 0x27406c41bd8b3e 0x12342a383a7068a 0x23cc11a822f0af2 0x119c0ea87650c3a) (w 0x2354206841301fe 0x23ba2f0c18f0ac6 0x754044846506f2 0x19d42ee862100e6)) (q (w 0xd449e85df0bca 0x37404a86350162 0x56408c85e101b6 0x235420a8413031e) (w 0x18c18944658ac6 0x18342e680c08bc3 0x192624d84830282 0x37404a863511fa)))) (q (q (q (w 0x158c46a816101b6 0xd6c2c6467591ba 0x15e233cc43708e2 0x19d2363c4fb0322) (w 0x18b430e81d500be 0x7ec23288bf0cf2 0x235420684150826 0x177a232c5630d8e)) (q (w 0x37404a80b10c5a 0x18760ac811901b6 0x15d433ac2650541 0x19e430e85f10bde) (w 0x104c0fd84650202 0x1b1c46a840d082a 0xde431644658ac6 0x15bc2f340898112))) (q (q (w 0x179e400857886f3 0xc4a2f8c2c706f2 0x9442f8861d86ee 0x7540c0862d0c4e) (w 0x188431b80730112 0xd41d3864d0bba 0x177c2f285e30076 0x37404a80b10c6a)) (q (w 0x10540fd88bf01b6 0x5640c78413081a 0x8d41bc40358232 0x172412282a10bce) (w 0x2262098415058e 0x22418983770c59 0x179401d83a70c9a 0x25405886350bbe)))))) (q (q (q (q (q (w 0x4040e380db01ba 0x63c0ac8119006a 0x104c206841503f6 0x22604a8634806b) (w 0xb1c15085750939 0x172431f864704e2 0x12d410c40b18c22 0x11c43ab85bd06ea)) (q (w 0x118c458842d08be 0xa8413182930ada 0x13dc46783a7848a 0x2c412285670af2) (w 0x105444b809d0136 0x2ec08088dd0826 0x23f43248160893b 0x127225ac00300b6))) (q (q (w 0x7ec25a80891052 0x127608088dd0826 0x32c2bc84f7074d 0x105405882450ace) (w 0x159c46743a78826 0x26404b80b1074e 0x35c031805b0c6a 0x10540fd849d01b6)) (q (w 0x72c08088dd0826 0xd423281c5038e 0x1b3200fc01f02ae 0x1ef43634035913a) (w 0x7c01a409989f6 0x640b0401f8dae 0x29404e83b08163 0xe9e0c9890e82af)))) (q (q (q (w 0x18fc232c67904e1 0x8bc24ec5ef0c22 0x167225ac2a50546 0x117c45845bd8a3e) (w 0x58c03185dd8dbe 0x2ec25a82670366 0x32c2ee44b58546 0x36c031849d04ce)) (q (w 0x934151822f096a 0x10542068573054a 0x2374325449d854a 0x182c089819902be) (w 0x12d631f86410c22 0xa8c152822f1155 0x50430786508bbb 0x237444a891111a2))) (q (q (w 0x44c0cc815f1266 0x5922eec2a50bba 0x11c22efc11900b6 0x11c22f2c3f5123e) (w 0x1074193833b0882 0x19cc336867d0bca 0x95431986390c76 0x6cc0b1806300be)) (q (w 0x8bc0fd817d04ce 0x12742ee82a50546 0x1194317444183f6 0x14ec46e81410c0e) (w 0x6640af89110932 0x8bc25a88ab0226 0x7ec20584110826 0xe64271831e88cb))))) (q (q (q (q (w 0x1c8c36287551196 0xe841d982b70aaa 0x14c02f85bf014a 0x1e6c319804f00c6) (w 0x6e40d982551132 0x8bc0fd846502fa 0x104c2ef82a50546 0x222220c01f0882)) (q (w 0x58c06d80dd0072 0xd622080348113 0xd2220c51f0981 0x177c0444035917e) (w 0x1b7c2de872c8113 0x6e413381b30f36 0xd641c086690c22 0x11bc13188cd085a))) (q (q (w 0x18c02f82a308e6 0xa9412682450112 0x7ec2ad89070e0e 0x22644e8035003e) (w 0xe0405285c50cd5 0x1196029805f1226 0x127619c833d0f8d 0xebc1fe84950aed)) (q (w 0xe42e2888d0cbe 0x36c0b2816302ae 0x55e1ac890d08ca 0x8bc0d981131155) (w 0xa94151816502c6 0xd640ab871308ca 0x2434239846f093a 0xfc441280da896b)))) (q (q (q (w 0x155425a830300c6 0xd400f81fb08c6 0x241225ac0890752 0x59406e810f0142) (w 0x12741ac815708ca 0x7c486847308de 0x55e25a8089006a 0x58c1d780391119)) (q (w 0xc5424e837701b6 0x18c15e80dd0156 0xd400f808902ae 0xd6352851a803f) (w 0x50200fc8bf003d 0x15ac2c740898c12 0x1196292859482af 0x1da200fc01f0dad))) (q (q (w 0x13fa25ac339067a 0x146a2eec65b0d3a 0x9343db45e58d56 0x7c26a86d68bcf) (w 0x17c62b2857a803f 0x1886188803b112d 0x18ce271851f0979 0x186231cc2450ce9)) (q (w 0xa8a324c1c70396 0x52c25e464b84ce 0x7c369466b8a46 0x19b61468598803f) (w 0x1b6a339c27b0559 0x1904138401f803e 0x1b161bd84728ceb 0x1b1e31686770839))))))) (q (q (q (q (q (q (w 0xeba3e3c9010bdd 0x9dc2cc4801873e 0x9dc2cb48258b56 0xc4244ac5ab03d6) (w 0x120c24d48998582 0x22c619e85769157 0x22fe0f881070561 0x2254271851f0691)) (q (w 0xcd2465c5ab0a3e 0x11ba467c3870722 0xadc18848d186b2 0x22d626b88b491bb) (w 0x196a00fc54f003d 0x197a470c4370862 0x11c2473c4370862 0xe7c45048eb86ee))) (q (q (w 0x1b1620886c49143 0x1e02477c41308dd 0xdf423948f18196 0x7ac0ef818a86fb) (w 0x223c120880a91fb 0x241e1788334911f 0xc6a484c2d10649 0xc6a487c323004a)) (q (w 0x158c2c642d985b2 0x249629287dc923f 0xa92493c05501b5 0x12441d74935849a) (w 0x24fe46482a29277 0x125a4a0c2df1235 0x62a4a1c2bb09f2 0x14cc41781e703b6)))) (q (q (q (w 0x20be16f830e83b7 0x76a48ec91d08e1 0xf417541db8a3e 0x251e327869c928b) (w 0x6c4a4c4ff0592 0x20024a5c3b10332 0xb0c3b444918922 0x2344239476989f2)) (q (w 0xd6c1ab84ac91a3 0x76a48ec91d129b 0x14743cd41db89ca 0x2546351851c929f) (w 0x8604980210121 0xf2a048c1cf0549 0x2ac1da41cf88aa 0x14442574953858a))) (q (q (w 0x16762bd853b0b3a 0x160c25d82870979 0x25561258578850f 0x10a621583310851) (w 0x11fa1f2c3e50f21 0x1e46228842b870a 0x22523ecc7d910a5 0x10443248958a3e)) (q (w 0x255e282853890cb 0x256624184f7092d 0xaba3ecc5b30fb1 0x1bba4adc84104ee) (w 0xb224aec6e5099a 0x1d7a4afc5bf0c8e 0x85c09a8847908e 0x1d943b782630176))))) (q (q (q (q (w 0x12f24b0c2e1099a 0x7024b1c4bb0df2 0x31c00741c18386 0x65c47441c38186) (w 0x2f405f85ce91d3 0x197c19686af12cb 0xd861b0836892cf 0xda62b0854d07d1)) (q (w 0xa924b4c3950a71 0x11fa4b5c24d074e 0xec24b6c3db072a 0xeca4b7c3f507f6) (w 0x158c2a34971815a 0x25d62db847692e7 0x11da4bbc5270b35 0x11f24bcc39507b6))) (q (q (w 0x25f62d8897b8736 0x166a4bfc2f30975 0xc424c0c525089e 0x89c104498389b2) (w 0xe54487412f825e 0x11842cd498585ea 0x243c16c49878a4a 0xe541ed850905b3)) (q (w 0xb4c24f498992d2 0xae03c802a9317 0x1e2203cc06101b9 0x1241e6478987ba) (w 0xe4c240498d8796 0xa1e28f8286931f 0xeda4c8c05f01b9 0x110c20342d385a6)))) (q (q (q (w 0x264e20987ca880f 0x127a4cac3870a6d 0x51c0bb4997821e 0x266e283849e9333) (w 0x14724cec37508f9 0x51c10a499f836e 0x119622784649343 0x8620d2c1a50261)) (q (w 0x2ec43f49a3851e 0x12c409a89a290ff 0x269e12582a0934b 0x16a4197838b1249) (w 0x75e0eb8792924b 0x1e4e1a183f50659 0x12b425881b70279 0xdce1c483729353))) (q (q (w 0x173a4d5c0d308e1 0x202a4d6c0a7015e 0x1084203480b8826 0x8f611e80e8880f) (w 0x15e400c85cf0f25 0x26be100857b0406 0x15ea348c6910405 0x137c34c49b1849e)) (q (w 0x8040cb857e9367 0xd5c17649b5849e 0x26e613d8210936f 0xf024ddc0cb07a5) (w 0x19bc35449bd8f16 0x163433c851b0702 0x404238846f0676 0x147c2cb49bf886a)))))) (q (q (q (q (q (w 0x270e1a0830e9383 0x16324e2c6310cb9 0x1dc24e3c563086a 0x13fc2bc49c98826) (w 0xaf4269888e9397 0x207e07d881e911f 0x256c420886704ad 0x12f41b782fc90cf)) (q (w 0x273606783c492b7 0x26524e7c95b0d31 0x104c1d849958a4a 0x1e76120879c93a3) (w 0x1fd225bc0a1096d 0x15a42a341d983b2 0x107619d841c93a7 0x12023e7c4350f9d))) (q (q (w 0x1eba4eac39507c2 0x275e33c83570a7a 0xa92143c4e1050d 0x104c41349d98202) (w 0x14241c9853893b7 0x277e2cf89c093bb 0x1e6a438c4c710e1 0x131c49e49e1898e)) (q (w 0x22ee0f888ba927b 0x1da24f1c4c71221 0x86c4364769882e 0x219e2d5886690db) (w 0x262204cc18f0131 0x2c05c49898b62 0x105c48a40b7816e 0x127619d849c8173)))) (q (q (q (w 0x12d2466c33b1199 0x13543a544b5882e 0x10441964915899e 0x120c3e149e58816) (w 0x2576430895c8f87 0x5824f3c11f0409 0x25ea4f4c13b00a6 0x19bc34e497b8b52)) (q (w 0xd361a6858093d7 0x27b61d280bd0785 0xe541f649ef85c2 0x12b24f8c47b08fa) (w 0x27d624189f385c2 0x27de21084250669 0x27e61ca83e108ed 0x37406d809511ed))) (q (q (w 0x27f605e83c093f7 0x1ed24ffc4d50de5 0xefc05e8a0185ce 0x1a0c21f4a038ece) (w 0x103c1d746838c5e 0x1fdc1d74a05865a 0x6c2f34a07882e 0x179e1d883af0af6)) (q (w 0x2826110814710b5 0x1972505c0ad0971 0x9342bd465d87f6 0x24607e8090941b) (w 0x1632062c0c50799 0x3c2507c5690872 0x19641764a118212 0x10e421d85ee9427))))) (q (q (q (q (w 0x1db60f9876c942b 0x11ba50bc5a111c5 0x1e2250cc4710676 0x18c433d47898196) (w 0x51c26f84bc9437 0x1cdc08b86e889bf 0x287e2948532943b 0x1f0c24c83410a01)) (q (w 0x174a510c1170906 0x18022e9c0650b7e 0x4f2511c1230b96 0x164a512c6150c12) (w 0xe442974a278876 0x140c29c4a298a12 0xd361a5834c9457 0x5ca516c1170409))) (q (q (w 0x1b42011c1790046 0x19dc20c4a2f815a 0xb741df4a318c5a 0x60c33a4a338876) (w 0x10cc217865e8ceb 0x28de0d8851a946b 0x1f3251cc2b90f69 0x171a3e6c2050a86)) (q (w 0x137425e4a3b822e 0x197c32a82ec947b 0x290605680d8947f 0x284a521c0a311ed) (w 0x186c2f24a138b9e 0x86416d881c948b 0x291e26c87fa903b 0xbf2524c1010545)))) (q (q (q (w 0xeba525c3dd07ce 0x8741084a4d8812 0x6540cc8498949f 0x90c124861a94a3) (w 0x29563b5875e94a7 0x295e0f981f51125 0x19c03e80c70099 0x19e2d4852e809b)) (q (w 0x1852297c2e1108d 0x103c2bb48478bfe 0xa3c41f4a598aca 0x296e0318164907f) (w 0x15e252ec10f0401 0x172c3064a5f8ac6 0x10344224a619352 0x299608b820094c7))) (q (q (w 0x299e3af854113e5 0x2242534c39d075d 0x2b45214a6b815a 0x11e02382fe9487) (w 0x2b4536c2bd0765 0x29c613d82b294df 0x2582447c413111d 0x28c3da4961886a)) (q (w 0x29d60f9820094e7 0x10dc53bc5130b19 0x81405482c694f3 0xaf44484a7b9022) (w 0x2643db4a7d815a 0x2a06207880094ff 0x10e41df4a83857a 0x225a542c2e10746))))))))) (q (q (q (q (q (q (q (q (w 0x72c0b24a8783ea 0x236c1c14a898226 0x24f41de89a891b7 0x29406c4a8b8906) (w 0xb1424d4a8d817a 0xba443841198232 0xcb2548c13b151f 0xcfc2394a938876)) (q (w 0x187a54ac37b062a 0x74c02e80550b86 0x2a661328156952f 0xc5a54dc1b70c35) (w 0xfd42bb431787b6 0x33c3b84a9d8aca 0x91c2bc4a9f8ece 0x9042c04aa18ace))) (q (q (w 0x2a9610e82129547 0x1e7a024c04905f9 0x4044d34aa7856e 0x2aa611082b2934f) (w 0x2aae13382650c31 0x281a554c27b1551 0xd7c1964aad873a 0x2ac629d84ae955f)) (q (w 0xcb21bec41506f9 0x6e42574ab3885e 0xaf43e64ab58366 0xdd418e47cd822e) (w 0x1efc15e877e863b 0x14c05f80d88eff 0xcc01e8162956f 0x285a55dc2ed1573)))) (q (q (q (w 0x740b24a1788a6 0x1d9c1ae83c2957b 0x8bc0ca8618957f 0x58c0b285cb0366) (w 0x34405f82a3054a 0xba41e14ac1819e 0x1f02561c9650b9e 0x4ec1748163005e)) (q (w 0x8d4118829e958b 0x1e4c24b4ac78c56 0xff432f82c3075e 0x2b043b383c306ba) (w 0x151c05280ab073a 0x2b0c2e585c5158e 0x2b1405280ab073a 0x15c44f147938906))) (q (q (w 0x2b1c12a81210a8e 0x8bc52886010c76 0x24f415182a50b96 0x1002090c483019e) (w 0x24641d74237846e 0x268c36f45718586 0x2b162aa87469233 0x1e6c438835f0a39)) (q (w 0x1aac47a89e302a6 0x2402564c8c90d3e 0x144c30c832d0872 0x23d44f181530f36) (w 0x2b0c2e5869f1592 0x23d654881c70396 0x120c2b880a50156 0xd8c3cd4ac9873a))))) (q (q (q (q (w 0x126c32f8a0302a6 0x186448b83ad081e 0x120c0e381cb073a 0x29405585c50b96) (w 0x2a442b88ac902a7 0x2afa564c39d0906 0x8d432f82a1019e 0x245c1228547081e)) (q (w 0x172c2e286190ace 0x2afe05280ab073a 0x281632882c91409 0x106c565c3f90a8d) (w 0x2b0c2e5867f158e 0x286e50d841a959b 0x1d9c1e1896f06ba 0xcfc0fd8acd017a))) (q (q (w 0xe741d982c50762 0x246a566ca910906 0x2b0c1968a0305ce 0x13ec4f1491b873a) (w 0x55609c81550bde 0x1e6c0af81131089 0x158c2a381f702aa 0xf0c1ae86830906)) (q (w 0x246c05e8a8d0ece 0x2a44241839d081e 0xb141d8833f159a 0x247a0aac39d0766) (w 0x10ec1df8acd86be 0x2b4607e8064959f 0x25bc1ae88ed13c5 0x2a343b383c302b2)))) (q (q (q (w 0xec419f88f5017a 0x23b61ce83b3058a 0x1a9c2b781f70a8d 0xf0c0ac835d13c6) (w 0x246c05e8a8d0ece 0x120c54888ed081e 0xecc16283b1067e 0x1b620fbc1c7073a)) (q (w 0x7dc36c415582aa 0x19fc20d415582aa 0xf0c1df896512de 0xe741d883b3067e) (w 0xc7c1ca83ea8d4f 0xb6c35348ed8642 0xee41d4855d11da 0x138c1ce83b3056e))) (q (q (w 0x2b56195841a95a7 0x196433f86a71576 0x2b4c02780d912ca 0xe741d883b3067e) (w 0x15cc14f4ad38942 0x2b1c0a085470366 0x123c2e185cb0c0e 0x3640b18165017e)) (q (w 0x2b5e162839d151a 0x123c30c81b302bd 0x8bc2b9824d0a8e 0x172c15182a5158e) (w 0xb6c1e180bd01a6 0x2b5c027805311da 0xea42ae84e315a6 0xaf415b83b10772)))))) (q (q (q (q (q (w 0x12841ce83b3058a 0xcac176457383f6 0x259432c867f0836 0x23b402780d9017e) (w 0x1a9c569c3b905b6 0xcfc15b83a90aba 0xecc16282bd0762 0x2b5e27184a1073a)) (q (w 0x159c0b084950af1 0x172c30386190282 0x37405f829b0b86 0x72c1628a8d01b2) (w 0x8d42a34ad9838e 0x9142bc82a10916 0x34c2e586190ace 0x23b416d83c3017a))) (q (q (w 0x2b5c56c804f00a6 0xee41d4855d09c6 0xe741d982c5056e 0x15cc0e381cb0942) (w 0x1fac1d940d382aa 0x26fa069c0d3073a 0x2944138853b0906 0xa94117825502fa)) (q (w 0xefa0aac1011492 0x28d4238817d936e 0xaf419f815503ee 0x37402f83b10826) (w 0x18fc4b286590b8a 0x2f42e5863b0b86 0xb1408080d7017e 0x18b20aac39d0766)))) (q (q (q (w 0x55406941f786ba 0x25ea069c6c903f6 0x1e4c069415588a6 0x9c60698ac903f6) (w 0x25942e78ab90785 0x6cc12a829c8ae7 0x2a240b181410302 0x2aea12ac0cf01a2)) (q (w 0xe743b383c306ba 0xe742b986591582 0x1d9a14ec0a50156 0x181c20783f504aa) (w 0x17142e1832d0c6e 0x12743f882e305ba 0xa7445a82bd0f7e 0x2ac0fd839d0ae6))) (q (q (w 0x16a42cd4255814a 0xa7628f8453051e 0xa3c4ef459b8eba 0x166c4bdc6df0fd7) (w 0x1fac3a1459b8db2 0x24042cd87470e92 0x28dc0ab47eb8c2a 0x2b124dfcaab0876)) (q (w 0x26fc30a459b8b36 0x172c35587eb0b36 0x29405585cf0b8a 0x163a3f5c1c70396) (w 0xcb451b85710a76 0x15c431749bf8d56 0x146c11c86a30a86 0x186c07081570ad6))))) (q (q (q (q (w 0x10e42fac9bf0bea 0xd7414c829b0b36 0x14c3b383c301b6 0x2941ce87eb017e) (w 0x166e12a81c70396 0x14ec24682450af1 0x50455f861502c2 0x2fc2e285c30c0e)) (q (w 0x72c05280ab01a2 0x103c2f847eb838e 0x26fc2fa8682937f 0x14c06d82990536) (w 0x1d9c1e1835d1426 0xe742cd80b90fd6 0x71c0e580a50156 0x19c41c1459b84aa))) (q (q (w 0x1fc417182dd0b9e 0x166c45a82bd093a 0x9540e880a50156 0x12741fa893684ab) (w 0xe7445a87bf05c6 0x9522cdc35d0156 0x23d212ac0d304e2 0x2a443c9857102a6)) (q (w 0x294055839d0906 0xd5c205865e82a7 0x11c41df8a1908de 0x12742394271873a) (w 0x9c42198a3513ca 0x40405f89650b8a 0x14c0318a1284e3 0x1d9c1e180db0866)))) (q (q (q (w 0x54c080839d04e2 0x29405581fb04aa 0x2a0c17640d381a6 0x54e2e78659065a) (w 0x1b2212ac4fb0af1 0x12740a940d381a6 0xd7450988b50b36 0x1c5224ec0a50156)) (q (w 0x8dc315459b8b22 0x21d436642378a7e 0x8dc2a345f58dbe 0x155436e840f0aca) (w 0x4642b885cb1236 0x2f40fd839d0906 0x22f211bc767017e 0x8d4315467184f6))) (q (q (w 0x19c633887128f27 0x19c43f5c91f0be9 0xb14509835f0aaa 0xefc06983b3057a) (w 0x2fc05e80bb073a 0x50245ec2370ece 0x23d60b08165035a 0x2e40a9835f0fd5)) (q (w 0x22f405585550ce2 0x2ec05e80bf046e 0x34c1ce8767077e 0xcb42fc810482a7) (w 0x35c02f835d08ce 0x246c05e8a8d0786 0x54c06983b112de 0x120c2b881191522))))))) (q (q (q (q (q (q (w 0x26fc3894237873a 0x86c42d86de8fd7 0x22f409a894e917b 0x8c40c085550fd6) (w 0x10e435185470c56 0x170c2e5832b07fa 0x15c411b80a51236 0xe742418a910232)) (q (w 0x8de0a980d303f6 0x106c35381f70ced 0xec41d9833f12de 0x25944f241f7873a) (w 0xec4233843301ae 0x14c06c46a7873a 0xbb23f5c9650b9e 0x1fac32983c3000a))) (q (q (w 0x194e196862f12ca 0x17d61e180bb0be9 0x194c1ce835d0876 0x25bc19f82bd058a) (w 0x194e1ce83b10766 0x14c1e1803d02c1 0x34447a491b817e 0x12742e183c30c0e)) (q (w 0x294055839d1236 0x8c431388c4893b 0x1254247857d0a8e 0x15f61fa83fd075e) (w 0x1e4c11783790af1 0x235430c851b02ae 0x1b32462c1130ac6 0x231420d493781a6)))) (q (q (q (w 0x196c2b986770d46 0x10ec196862d0c5e 0x294055839d0872 0x12543f14573893a) (w 0x12741ce8573075e 0xd742fa45738172 0x2e42b985f58d06 0x28408789050afa)) (q (w 0x194c052849d0226 0x9422b9c39d03f6 0x18f42bf85770ace 0x10cc1d7832d092a) (w 0x2e42be85730826 0x43c0898937120a 0x194c05080a5093a 0x7ec1ce8153046e))) (q (q (w 0x22da069c6c901a6 0x5fc31541538506 0xfe447a8547024a 0xb744b386070c02) (w 0x170c2e5866300c6 0x2fc05e896512be 0x185211bc33f077e 0x5940d686090396)) (q (w 0x5400e816111ea 0x94605f8901046e 0x127634b85671395 0x2b022b9c5670af1) (w 0x2fc2e589010c92 0xb844af457d817a 0xefc05f80bd046e 0x183c47a4237867e))))) (q (q (q (q (w 0x17841ac832c8ca7 0xef405e896512be 0x23162ac86d6916f 0xc244af40d381a6) (w 0xc243dd4905802a 0xf0c06c835d002a 0x253e00a80dc926f 0xecc1d886a708ce)) (q (w 0x25bc49b46a7873a 0xec41d9833f0ece 0x294412949cb873a 0x1bd408b820703e6) (w 0x283c25587c89573 0x2aee48086490c56 0x45c10382491441 0x2afe3c087029443))) (q (q (w 0x151c55c8abb1442 0xcac1fc8a130906 0x18ee2e5863b0836 0x45c509c575040d) (w 0x285c3814a219416 0x18ea55cc7010df6 0x2fc1d8833f0176 0xefc3f5869f0cfe)) (q (w 0xecc15e8767017a 0x2884365463b873a 0xe741d8863b1443 0x1b7c55585908c77) (w 0x1b5420d8a1707f2 0xcb255dc6cd0dba 0x23d40888abb081e 0x24144af82e105ba)))) (q (q (q (w 0x19fc303863b046e 0x2f43f585c30b96 0xcfc1df8767017e 0x18ee1ce83b10766) (w 0x6443f5c8a904a5 0x1bd4408820703e6 0x94425585929153 0xa6414d82071572)) (q (w 0xec43b388a9077e 0x9460d6839d0766 0x1df429f82630b35 0x166e37a8811042e) (w 0x1c0c37d81550d69 0xa6414d8765040e 0x4d4128859b01fa 0x24340b0816501f6))) (q (q (w 0x18ec1628015003a 0xe741d883b30812 0x2afa128c7670176 0x2b405586f50afa) (w 0x1d9c05d822b04a2 0x1402128c55d01a6 0x282c08b82070332 0x1d9c4b2869f0d96)) (q (w 0xe741d883b3067e 0x58c0da808a8afb 0x151c0f986190392 0x106c039810507f2) (w 0xc1433288f50222 0x24144af80dd05c2 0x172c149857d046e 0x181c2fb89650cfe)))))) (q (q (q (q (q (w 0x2f42df85db0b86 0xcfc3b380bf077e 0x1ce1ce83b10766 0x28844af82dd12cd) (w 0xecc19f8073081e 0x1d9c05f80bd0762 0x1ce409839d077e 0x4d40dac27b0431)) (q (w 0x16c1d9801d02c2 0x2ec12880730156 0x1ce069839d0ece 0x8de55b88b7126d) (w 0x7dc1ce8a210761 0x8da128c0d300e6 0xec41d9833f12de 0x8de0398251073a))) (q (q (w 0xcb2128c5cb0c55 0x10e421d8563155a 0x34c4098236860b 0x15f606986ca846f) (w 0x6d41158a150f09 0x81c0f9829b0322 0x4d40d6857d1022 0x7405d816102ca)) (q (w 0xec41d980d9067e 0x8dc055805b121a 0x1574069839d00e6 0xd5c4d588f480e7) (w 0x170c4f286071406 0x2f4162811712ca 0xecc1df8767017e 0x2b41d884110816)))) (q (q (q (w 0xb7419641b5873a 0x2fc05e896512be 0x6440d687ea846f 0x81c0b0816503e6) (w 0x40411b801d1022 0x104c0da890501ba 0xec41d9840b0822 0x2f405f86cb015a)) (q (w 0x6d61ce8767077e 0x1a9a11bc10108e5 0x1cc06981b51026 0x34e05686a680e7) (w 0x6d6124811d040d 0x16442c983f9155d 0x6d44b285cb1556 0x2f419f80ad058a))) (q (q (w 0x1cc364457d817e 0x35c0198ad08b37 0x17644b283c301b2 0x120c4b981f68bb3) (w 0xcc2e782ed03ea 0x259432a83c301b2 0xcfc21d832d0cbe 0xaf4162896f0762)) (q (w 0x176e1ce80ad0766 0x9522fbc64304d1 0x12942a34255849a 0xcac1fc8a0f05da) (w 0x140c275853887f3 0x496092815e8a07 0x1ed231dc2450ae5 0x1852353c2bf05ba))))) (q (q (q (q (w 0x8cc2a340898112 0x1ed600a8abc8efb 0x84a454c14d097d 0x4405848b784fe) (w 0x110627184408163 0x81a47ac60711e9 0xcb24b9c1110492 0x64c0b249ab8ad2)) (q (w 0x15a41af8a1a9443 0x196a557c5910b26 0x205c2c6879306be 0x8bc2c84ab98a7e) (w 0xd5c2384abb8ad6 0x137428f84ba957b 0xe2c1c98334957f 0xb22564c47d1583))) (q (q (w 0x19ec316864d05ba 0x193619f841b0cee 0xb8433dc65b0cc9 0x103c32f4ad185ba) (w 0x91c53a4ad7882e 0x2b561938ad494eb 0xec41d9833f12bd 0x1f44220870e95b3)) (q (w 0x1140a744418e2a 0xae417186a695b7 0x16c42d9870a95bb 0x2b86471874895bf) (w 0x2a4a0d2c0270349 0xd0427f4a938872 0x28f2572c57f15c7 0x7fc2bf4a3d8a3e)))) (q (q (q (w 0x2ba6327860095cf 0x16ec4364aeb8592 0x1c2c481874895db 0x1f8c0fc889e95df) (w 0x6dc0d9888095e3 0x15be2b7889e95e7 0x25f244fc53f0af1 0x544039497d8212)) (q (w 0xb0c561832c80e7 0x254c1d883af014a 0x240c3874af5873a 0x1b3408386b295ef) (w 0x2824418844095f3 0x25941e182db15ee 0xebc57a82c3065a 0x10b4039839d12a6))) (q (q (w 0x166c2178433090e 0x51c57a87568883 0x166c2208715117a 0x1dd2220c42f0866) (w 0xb0c341835d06c6 0x248245ec39d075e 0xa3c1084a0984f6 0xebc16185f495f7)) (q (w 0x60409e45f5873a 0xba42e582510c1a 0x18362418775095e 0x6040db8a8f04a1) (w 0x2b0c355860d0a3a 0x151c4a983b1012e 0x6062418073073a 0x602306c1ed1551)))))))) (q (q (q (q (q (q (q (w 0x16b45044a8f83f6 0x20c410e8afa8b5b 0x2a3c5778af70b5a 0x1cc2fa832b07fa) (w 0x42c57645ad885a 0x16b43a487150beb 0xec2220c4410b36 0x11041ce85ad9026)) (q (w 0x28263e986f48883 0x1b52547c7d30e05 0x96c4124aef8216 0x28421686d7025e) (w 0xec422086df0b36 0x9da097c813073a 0x209615782b503c6 0x4be1ce812f0761))) (q (q (w 0x266e276812b1335 0x282257bc02f0625 0x4bc386839d0ab2 0xca421f412f8882) (w 0x42c1574327864e 0x9640eb444184f6 0x9dc0eb82b29413 0x168c412825f04b2)) (q (w 0x21f40eb82788b47 0x2b0a13cc79504b2 0x20961ce86ff014a 0x13dc29f8a5d093d) (w 0x2144d44a5d8af6 0x2bf624a812295f7 0xf0a57fc24b0afd 0x259406d85cf0066)))) (q (q (q (w 0x2c061ce8101014a 0x6c2178433065a 0x802581c39d075e 0xce411b4b058a7e) (w 0x1dc41ce83af1606 0x8742cd4237825e 0x90c12486189607 0x2c260568700960f)) (q (w 0xb2445e87810ead 0x3444d086510626 0xd641e180bb12ca 0x6c11b868306ba) (w 0x2c0c3b8839d075e 0x49c2d4866c917b 0x1d042bf82410412 0x22f416183410ea2))) (q (q (w 0x8dc216859b0ab2 0xe741d787710142 0xa6c0dd457f9606 0xcc01b80db052e) (w 0x18541e18519007a 0x94430980bf0d4a 0x245c0c0848b0a8e 0x7ec1ce83af0036)) (q (w 0x1dc40528a0d0af6 0x122e061800e806f 0x1d4428cc1c30f01 0x8242cd812d006e) (w 0x2c0c2bd82410ab2 0xff454e87710142 0xde097857f0656 0x8622bfc0ad0df5))))) (q (q (q (q (w 0x2ec37f828f028e 0xd741b183c30eea 0x8dc16180ad0d06 0x2a3c2cd8771075e) (w 0x257a45ec39d006e 0xf0c06880bf0626 0x294341835d06b2 0xe741d7801b046e)) (q (w 0xc9a585c8bd0ee2 0x26cc41283278d16 0x25941934b0d85b6 0x2bfc37e8b0d0786) (w 0x8dc45e8b0b0682 0x1dc41ce83af0036 0xc9e2cd8037025e 0x6041ca81db0dfd))) (q (q (w 0xebc21684870f2e 0x15fc1ce8a8f0b36 0x2a7427b832b046e 0x1dc419383fd015a) (w 0x218c5024181806e 0xef44d988250dfe 0x76e37e839d05b6 0x259411bc69f09fd)) (q (w 0x2b40c081db0786 0xca41fe8a9d141a 0x6c2cd83270656 0x4bc3b8839d075e) (w 0x2c142bd4037806e 0x1b720c0c495025f 0x267c4384037806e 0x3f435941db8eea)))) (q (q (q (w 0xde2aa8036864f 0x16b21fec0ad0df9 0x2c0201bc39d006e 0x104c46c45ad8156) (w 0x1f0245ec037104b 0x1e0405d868306ba 0x2c0c01b841707ea 0x36a45ec8d9117a)) (q (w 0x22f4365405180a2 0xdc20986d4917b 0x34e06988bc933f 0x1d1c216859f15c1) (w 0xeca069c99f01a6 0x10fc19f868b135a 0x1e0221fc3f50d06 0x2ec366868b8442))) (q (q (w 0xd742cd839d0786 0xdc1fa84170d06 0x48a4cfc0d308c6 0x16fc24a81970bf6) (w 0x81c29f801d0af2 0x2fc05e8a6b0406 0x1f04502c073015a 0x1a0c1ae899f0496)) (q (w 0x34c23188bd07ea 0x94a4cfc037082e 0x4140f9808b0322 0x814103863d0bf2) (w 0x7400b867f01ba 0xd641b28ad5002a 0x7dc000843f0766 0x22f401b839d015a)))))) (q (q (q (q (q (w 0x6ea045c0d308c6 0x92430285c9027e 0x7cc256829b052e 0xd741b283630cee) (w 0x3741028645040e 0x740008a1b0836 0x22c0fb833f002a 0xe744cf80ad0766)) (q (w 0x22f401b83f500e6 0x1b8a01bc0d308c6 0x62a045c6f102a6 0x26a2069c28b050a) (w 0xdc36f413f8906 0x42c5048aa8806f 0x2a7c23741538882 0x6ec41286ca8377))) (q (q (w 0x25944a783b28377 0x27920fbc39d0b5a 0xd960fb847106ae 0x11c20ddc0370375) (w 0x25945018659136e 0x1a9c07d80dd002a 0x2f41ce83bf017e 0x1e142d186dc887f)) (q (w 0x2b43b383b3087e 0x104c205859b073a 0xdc0dd881b0822 0x11c4027831c887f) (w 0x280c387431d81ba 0xe743c184e9058a 0x3fc35b44418e0a 0xc84027806f01ba)))) (q (q (q (w 0xb6c11087050882 0xecc1df82b715ba 0x1d9c05680bf017a 0x206c2058411087e) (w 0x166c01b8073073a 0xea42ae83b907d6 0x1f4a21fc1bb08c6 0x1d9c1df810106ca)) (q (w 0xdc1ce81bb087e 0xd96303813e8377 0xc041b6836f0b29 0x1164230833486db) (w 0x118605d8780887f 0x1d9a2d1ca170db9 0x1b2a230c03708c2 0x14da230c4611606))) (q (q (w 0x1c2a2d6c39509ea 0x181603986eb0d16 0x2b6231ec24b1409 0x5bc10c4645803a) (w 0x37407e86be8cef 0x19dc190804f00de 0x1d02190c3b3056e 0xaf433bc7431366)) (q (w 0x1e04190871b05c2 0xefc16d828f0c0a 0x15fc3b380bb0766 0xe741dc83a907d6) (w 0x11840fd80370aba 0x6ee0dd80730dd6 0xc8605d87ed0f09 0x1d9c19082210d99))))) (q (q (q (q (w 0x168a190c59b006e 0x6ec19087670c7a 0x288a01bc03708c2 0x1b7a0ddc01d0492) (w 0x7dc4f24037806e 0xcb20fbc10108de 0x228c50c896506ae 0x10d406780ab08e2)) (q (w 0x11862d982ac8643 0x1ebc21a83210ecd 0x19c2302c39d006e 0x10d43b380bb0aaa) (w 0x1b2c01b86051392 0x13a627486988c0b 0xc1231ec1470421 0x1a2e1e1867192ca))) (q (q (w 0x18145778aed0da9 0x54a302c6cb0d9a 0x129433241538b6a 0x15cc11a856f0a8e) (w 0x8d62b1858d1576 0xc422b7cad10a8d 0x4615f83b30022 0x17622b9c2bf1471)) (q (w 0x1cc1ce83ad058a 0x29405585ce8bb3 0x1dc42ec89368ccb 0x2ab41ce83050872) (w 0x2bc22ecc0370ac6 0x2ac1d687bb122e 0x10ec21c85d9014a 0x1814556839d060a)))) (q (q (q (w 0x1b622ecc0370ac6 0x2ac56186cf09d2 0x13a616d839d014a 0x166c27485d90765) (w 0xdc1ce83c3060a 0x2b741848a8c89d3 0x13a417186650766 0xe741e183050872)) (q (w 0x268436c4309806e 0x17660c782a489d3 0x286a184c30911b1 0x2ac33846a7867e) (w 0x23123c1c309006e 0x1e0c1d98671058a 0x1e0e1848037073a 0x151c15082310c51))) (q (q (w 0x120c303858b0b0a 0x1b5c36c8a8b0eea 0xef4039839d019e 0x1a9c1d94585817a) (w 0x26843c185850ee2 0xc2405d8b030ab2 0x10d42cd8605073a 0xc2601b843b0872)) (q (w 0x146a2c2c5590e95 0x103c2b7458b8372 0x25922b7c39d0ac6 0x2ab4207832d0156) (w 0xe741d983af0ac6 0x13a2314c0370ece 0x1d9c17080bb1606 0xc242cd839d077e))))))) (q (q (q (q (q (q (w 0x247c1af86288f07 0x18a601b839d077e 0x120c1fc85d1092d 0x1b5c32c82e70242) (w 0x2ac33286d904a2 0x240403985591342 0xebc1df803b0176 0x1d9c1ce83b3012a)) (q (w 0x15c624185708243 0x1e0c2cd8b030241 0x18141848629006e 0x2541d685e68243) (w 0x151c04d8ab88ba3 0x1dc42078a3f094a 0x2ab4133835f0ba2 0x24042b18765123e))) (q (q (w 0x1d9c1ce83bf0076 0x2bd22e8c0370c0a 0x1b5c173848313a6 0x2ec1ce855909d2) (w 0xe741df83ad1606 0x6c12880370ece 0xec480859b012a 0x18143b3839d077e)) (q (w 0x179e1848121006e 0x66a2c2c9a10b09 0x189c47f869709fa 0x15a450784a50a8e) (w 0x286c13382970532 0x161417380dd155e 0x54162801d002e 0x5e19f8901073a)))) (q (q (q (w 0x196433f83f90835 0xec48085cf04a2 0x166a0cdc39d077e 0x2ec1ce83bf002e) (w 0x179c3b8833f0336 0xc243b387830ba2 0x2c0c09080370c0a 0x5e1848767017a)) (q (w 0x66e1ce827115b1 0x2f40cd80150fdd 0x1e0c09085e7002e 0x1d9c1ce83bf0076) (w 0x34a00bc6050612 0x5c36541219336 0x7dc0808abc802f 0x25c20cdc39d077e))) (q (q (w 0x8020fbc017073a 0x2aac4404251832e 0x163c51b829e84e3 0x16c41c5847c8613) (w 0x106e2dd886e87f3 0x15ba27ec8d5053d 0x1a2c15e8add03ea 0x158c5568439057e)) (q (w 0x176c00b456f873a 0x2ec49b8037086a 0x10e42b18aad073a 0x2bf22c2c037075a) (w 0x15e41038197003a 0x26a427445d18496 0x741de8a7b0a86 0x176c16489cb0002))))) (q (q (q (q (w 0x191c30784350b0a 0x10e421d8aad0c5a 0x15bc2b18305075a 0x1cc01b801703ee) (w 0x13a61ce80170fa6 0x51c090c1210431 0x29ec2a189a90e1e 0x19c405f8011003a)) (q (w 0x272c38680bb077a 0x1cc1ce85d10bb6 0x180c15b8435002e 0x18b432383050c1e) (w 0x10e421d8563155a 0x13a411081f7006e 0x1a9a008c017015a 0xdc21d8439086a))) (q (q (w 0x5c3e9801103ee 0x2b5a008c59b073a 0xebc05380af0b8a 0x174413443058766) (w 0x196c2ff863f046a 0xeb42078ad70c5e 0xc140dc8563155a 0xefc01d891f06be)) (q (w 0x2bc3db4235873a 0xec44d88abb014e 0xec0dc8235016a 0x1d943b383bf123e) (w 0xdc039839d0ac6 0x283a11ac011002e 0x193413389650bca 0xaf415f833f155e)))) (q (q (q (w 0xefc01b8a3305c2 0xc160088767073a 0x37400e8297040d 0x15f405e890515b2) (w 0xec19f83ad073a 0x118c274c33f155e 0x118c00b8037060a 0x443b3839d077e)) (q (w 0x1b7457787d8860b 0xc1423186cd0442 0x5ca182c1f7046a 0x1d0a2b7c0230266) (w 0x1f644d080fb08e2 0x19dc20589668afb 0xefc51982db05c2 0xcfc15f82bd073a))) (q (q (w 0xefc0cd84e88b0b 0x11820cdc767073a 0x9ec3cc887d03da 0x2ec3a3870b0442) (w 0x1d541ab857c88c3 0x1ada274ca3f0e1e 0xc7447680ff00de 0x15741dc83a90882)) (q (w 0xefc01d82db056e 0x9a218ec767073a 0x150c0f98817156a 0x190c501801d1022) (w 0x268427482e713ca 0x1184205803b0176 0x66c3b3839d077e 0xc1401b8585046a)))))) (q (q (q (w 0x5c00881f7067e 0x1cc367831d0442 0xee41f5833f075a 0x118420583a90aba) (w 0x1d9c0fb85850336 0x4411a8305002e 0x166c00b881b006e 0x5e0ca81228023)) (q (w 0xcec18740378406 0x66e47e82b080e7 0x7de273895b097d 0xe743b38321077d) (w 0x6e40cc88c6846b 0xc762098820860b 0x1202190c4090ee1 0xcd219dc5b10736))) (q (q (w 0x11441fc444188a2 0x11863df872087f3 0x28d2274c4590669 0xe74536457d8b8a) (w 0x21e40d182b48b0b 0x2409941a38216 0x5dc0bc819d03ee 0xb9c21d83be8267)) (q (w 0x1414167849e82ef 0x100e2018426856b 0x13f22cdc1fd0935 0x144426044fd84ce) (w 0x7de0a381f68ba3 0x12c22edc01d1121 0x103c2f745e58062 0x5e7882e))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,220453289377796),(8,66527433515093),(11,10773348932546904498180),(15,1026920227353051177),(16,7674638256168252850309),(17,8560118009301034123397),(21,505138779740014902056903049349),(26,1783486482179801134),(27,722987208043732520057752944644),(35,1035941177416278159),(36,963883583378350231),(38,905332387893878919),(40,17593662578695),(51,9408911464061128679632),(57,3837341644433029382212),(60,40134322061329),(66,468430992672219143),(68,3763397025106856566790),(69,9408839369076446330920),(72,35738154803217),(76,563007134804353069),(88,468396903785209861),(89,117110136283270),(90,69827377725500),(91,14228553877),(92,563007134804648013),(98,122060287959187),(100,999917878962102407),(105,1564844),(140,3837377684775725506565),(144,1031432078150123670),(146,5922721126019523290836145675747332),(151,563000534983155748),(153,338959789750933655956196196517401809174664),(159,88859885128368867581952006),(169,1139534413736378537),(170,1148541614802862225),(171,69826370846779),(187,572013783364026447),(190,807167736690847856388574085126),(192,37782953708079374922121269),(193,220455974060076),(205,9445602264933595562144),(208,1153052362061512877),(209,9445746381770670342309),(210,98967322140813),(218,454899300049461268),(221,2028411815737883735100150828384262),(222,140204712845502),(223,113260906021007),(224,16040525999),(225,1237124),(230,141295700901952),(231,1148538315999994054),(235,106115355779241),(236,7674633757517434462344),(237,906210194384796718875747663942),(238,106115355779217),(244,69825498669118),(251,9187518997882446618758),(252,1842004136921817106),(282,4685909895568966721557),(283,1837528578062385196),(286,119859586490514),(296,490925348289396781),(298,563017030409134125),(299,106115557138606),(310,174830805057599),(311,4501460462632102674469),(312,14905541237436853002284),(315,140200686117036),(316,9445872482560236658848),(319,12953575596),(323,17114800359),(324,1153061707238981804),(326,17114325164),(334,17114652897),(346,1044961021390299300),(358,8117540287063462060180),(361,8449599696438547783828),(364,574473094970082798742581878982),(379,563003285440167968),(386,33551713172779043142451252),(388,906210496653136089734894305340),(395,8302025743298780012704),(398,4686035998007800537120),(400,121501874036756),(403,9664208929),(406,224306412503116),(413,9335065932173967360145),(418,1751951388109856789),(420,1153052362061488304),(422,1153060606586691772),(432,38387453479846891496267846),(434,118478567708927282362253318),(435,12349259839),(436,77380439978843247753101496),(438,9445881510102470025350),(441,8781650092015966797969),(444,37782953708079925550268453),(446,563003284902903825),(455,77380587521266241387438240),(467,68725651152941),(469,14429962406),(483,46733271146532),(498,1153058408100339896),(508,1139534415548506272),(510,1026919677798555669),(513,1008928926910283980),(515,1139534415481462938),(525,141302344679488),(526,12839492372788973043793),(532,138553499295956),(533,77379554490087314904653984),(543,17114587340),(544,123710025187532),(555,120411020517526),(560,74960780054223979448803410),(562,140754602959055),(578,213861857525859),(581,10134536324),(584,4021863141561068118101),(590,117270416639039205540323372),(602,68725181653069),(603,990910679572062229),(604,3984965149811403989012),(623,130857387729065),(628,140202699505868),(638,572024227247915055),(641,9445872502353056833712),(652,17114267780),(663,3837386689776091471910),(666,77379960255384546129690686),(695,574473093789347045242760929446),(696,3837386693624248025165),(697,27203967239142594794635270),(702,29319956398883712532529156),(703,1008905279020638229),(706,454911396825079828),(707,4685972948162437439538),(709,1648378493358686271),(717,31435797993673398306627605),(718,5172564151737207253092909745405990),(721,17114603644),(726,9445804946159153053865),(734,140203236507838),(735,213856219611140),(736,46732801212424),(737,216055242866692),(738,218254266122244),(739,414377898519330836),(740,213858904293420),(741,222652312633348),(742,3318039),(743,224851335888900),(744,1044962120431878255),(745,21762140573662811898560516),(747,3318025),(748,292766964148117536),(749,3136216737647807332357),(750,4021840617514677665836),(751,468429889805295621),(752,468418346611163177),(753,3252501),(754,3837386691973973352455),(755,37782363340203724858834988),(756,3186967),(757,3252503),(758,10256777037091996581897),(759,3320765255823988736044),(760,68725651497020),(761,3219739),(762,15101075637),(763,1842007436194955310),(764,3350817),(766,3219749),(767,3252517),(769,3350821),(772,3252519),(773,3285287),(774,140750441750688),(775,3350823),(776,216057927548972),(777,1787960941393371154),(778,217707194990636),(779,1801471740275482642),(780,222105241501740),(781,224854020571180),(782,3837359659931050491912),(784,257517522770011703888121495556),(785,2662705),(786,3350833),(789,1819486138784964626),(790,213861052039244),(791,216060075294796),(792,220458121805900),(793,140203236335782),(794,3099287203109908037636),(796,572025876515348512),(797,68726725025851),(798,127006345199785),(802,2028451434957481501056686832631814),(804,1819489987478298665),(805,571992890025566240),(807,3318085),(809,123616502437752869096587270),(810,3252551),(811,3318087),(813,222657145061452),(814,14757823148216879308818),(815,217709342736460),(816,218259904036963),(817,224307217989731),(818,224855832305670),(821,15571148975),(822,140754602934444),(823,3318097),(825,1153027620096901296),(826,567488191557648428),(828,572024229395554336),(829,3763586205431351590988),(830,3318109),(832,3219821),(833,4649011904371877331020),(835,3318111),(836,3984965149812410720297),(838,3837377668281373466665),(839,1026930674324283433),(840,18135842856281024290144260),(841,18135842856281025699545094),(844,127558852591785),(848,32946549349750620708782124),(851,4575224926977527496773),(854,14647106647829904506884),(855,14647138180724011745284),(856,9371972920119111884869),(866,436895898267099168),(867,4575211414528975290444),(892,1121523314164293729),(943,463922444504809545),(944,463924093772251215),(945,46732801212438),(946,69827377741886),(947,51682885672982),(948,68726255427661),(949,69825297276990),(950,46733271195701),(951,463922444504735766),(953,1013428127551529110),(954,495453140528439366),(955,1116981226327769152),(956,192970331111500),(957,140754602934465),(958,441397847553171506),(959,3837377681477190885412),(960,17114267798),(963,1040450275608436886),(964,16711950551),(965,69826371108947),(966,468429891147554852),(967,2875675),(968,9445746394416597770400),(969,1819488887564034066),(970,9445602263833815359648),(971,8412616116498780954676),(972,855785096015585430),(973,495453140528439334),(974,1153060607592603709),(975,47834460618772),(976,4685972947612547407904),(977,46733808001044),(978,77379554463061318557016224),(979,9445872504002324045993),(980,454896551270359060),(981,572025878327337013),(982,68725651243059),(983,572010484829143110),(984,201766424133708),(985,4095636601008770613294),(986,468412297619251205),(987,2140029502323630850052),(988,1067421839351357493),(989,30226466255621554296102916),(990,554002134774620196),(992,47834460635158),(993,3837386693623106936873),(994,486445941139333188),(995,314465183056012789434441646124),(996,3837377660034230853670),(997,563000536660975669),(998,3726625148993387438100),(999,572010485164728385),(1000,8412616123095850721344),(1002,9445602264932790042685),(1003,4058752127208035762198),(1004,139101174431904),(1005,38387896237737305700835372),(1006,77380550686333686760734924),(1007,2039892),(1008,3726571094801937383432),(1009,69827377856604),(1010,67626139820052),(1011,10805764116),(1012,454914145604149268),(1013,4575080794195117850668),(1014,12953518230),(1016,454903699237011497),(1017,3837377677628094857224),(1018,7674638264415596716168),(1019,563017029805252677),(1020,67623992074260),(1021,468414496642506790),(1022,563009333223923732),(1023,68726725247027),(1024,50583642480708),(1025,468414498119122985),(1026,10804690952),(1027,17249017920),(1028,40134926139414),(1029,563003285440069692),(1030,2039932),(1031,382843355278901268),(1032,46732801359908),(1033,12080291861),(1034,12885696545),(1035,69825297104947),(1036,436895898602676292),(1037,50583374045237),(1038,896320790592208983),(1039,122606351818844),(1041,29139205685253),(1043,563000534983155732),(1044,40134926139412),(1045,1026853703946412052),(1046,454903698095939622),(1047,3837386682078973206596),(1048,1040437078246555688),(1049,2039860),(1050,563017030140862524),(1051,292766963879641105),(1052,4649007398023202455628),(1053,1013430327178879174),(1054,1153061707440644286),(1055,17181958369),(1056,9445602261634590810272),(1057,13356171399),(1058,38387490413869084560539692),(1059,161082346160172),(1060,8560302678878136598664),(1061,136904298799288),(1062,1121523315909525688),(1063,121508518387858),(1064,106115557138609),(1065,1153027620096901280),(1066,9445746394417134690464),(1067,12349390871),(1068,896273507364388902),(1069,140200686059686),(1070,1013431976379195542),(1071,127558851878983),(1072,1035937873579024425),(1073,463918595878494230),(1074,127558852092039),(1075,1148524020201070752),(1076,140754603008222),(1077,127005942268039),(1078,140750441848992),(1080,544992186539229222),(1081,463926292795432998),(1082,140200686035094),(1083,8523409190730717511816),(1084,9445746381770670342316),(1085,463918596079820822),(1086,139101174472878),(1087,106115221471255),(1088,69827377872958),(1089,9371972920119112179817),(1090,8412616116501197168692),(1091,9298185943824139755625),(1092,140203236565161),(1093,4612172464368527310884),(1094,3136320334185749331972),(1095,455616642962588512647180361801),(1096,382843355748802580),(1097,31131979875570177766735876),(1098,140203236270257),(1099,387322213545590788),(1100,3837377671030823256069),(1101,14429987000),(1102,14429986997),(1103,68726724984883),(1104,53332421550148),(1106,140754602877118),(1107,1148540514956067020),(1108,127558852591751),(1109,468430992873914404),(1110,140754602877121),(1111,140204712845505),(1112,563017029805285453),(1113,200664764760108),(1114,454910296977907753),(1115,106115221520534),(1116,121501739794452),(1117,140200686092433),(1119,1153027620231151761),(1120,118210855485512),(1121,14429642884),(1124,468430992873758767),(1125,1148544912331448513),(1126,563007134804615245),(1127,14631444681),(1128,53332488609824),(1129,68725651243067),(1130,69827176046639),(1131,37480722140567033904218156),(1133,3542180230654153293840),(1134,887266306096152584),(1135,3320778767723590647824),(1136,1824027674583752780),(1137,17181958366),(1138,17114833118),(1139,1783495277937418316),(1140,4575283472122610548773),(1141,436900846203641888),(1143,563003286044188704),(1144,17114521784),(1145,2361444477154332344336),(1146,118478567704390695104086022),(1147,25390246441303524251942918),(1148,999917329072070806),(1149,140204713033950),(1150,12953534641),(1151,2324523968508660645906),(1152,69825297129531),(1153,17114579137),(1154,30225949715258441121996806),(1155,981902929958609095),(1156,70125667467949770584162437),(1157,688378080897443153892555792402),(1158,46731995906053),(1159,8560262142083443769477),(1160,486445941273698340),(1161,30528771529027799841030148),(1162,1035953266741813289),(1163,68725651284027),(1164,11141300350),(1165,3837314625581896466439),(1166,3837386691975785865248),(1167,69827377872990),(1168,1153061707843354814),(1169,1153039714992767040),(1170,9408974512256620175567),(1171,40134322077703),(1172,9445881511203122577584),(1173,486445941273698372),(1174,1071984270166909129),(1175,130857387614409),(1176,140203236450505),(1177,468429892825489444),(1178,562985690770808864),(1180,96114288681857373589422126),(1181,4021863141561068068946),(1182,544992186538844167),(1183,31435871794158843363450912),(1184,3837386691975651647561),(1185,4612154448320548937801),(1186,12027664488512367419431),(1187,2990405),(1188,32946918275626545650696196),(1189,2211030262614319319231187575676989),(1190,468430992672694351),(1191,37935298805765),(1192,1765480330611507246),(1193,55531511914501),(1194,563017030878896181),(1195,9445777926760882086064),(1196,1067410293204492356),(1198,1035937876733272169),(1199,30225949719762040749342724),(1200,455600322464023716252833472585),(1201,1121527164670107745),(1202,224855966539780),(1203,28413077566733106960474116),(1204,9445795942809799827632),(1205,563000535318634528),(1206,9445746397715669524640),(1207,52232909922324),(1209,292763115857453076),(1210,9187491980684071469264),(1211,1153061707239112879),(1212,9445746397716005183689),(1213,16980435070),(1214,1139534415682830481),(1215,1071984270166843593),(1216,1153061707440578750),(1217,4464440867097980248072),(1218,70126220946839223790018693),(1219,140754602811582),(1220,5132024102819174754963721633185968),(1221,8707908163812835532964),(1222,122060287959175),(1223,9445746396616225038496),(1224,22542136016913),(1225,563003285440045109),(1226,9445881511201511907504),(1227,1062977070777794597),(1228,8560329682881567031432),(1229,125907236135081),(1230,9445746397716004733009),(1232,127005942423702),(1233,17114120342),(1234,9408515074717494558790),(1235,563003284097843253),(1236,88859885128367218314510342),(1237,1837538475210555468),(1238,1842018980395655174),(1239,2535603286540910613948541442342918),(1240,563017029805056045),(1241,127008962560169),(1242,563000534513369133),(1244,12953518246),(1245,14899929286),(1246,572017632124526614),(1247,68725584339004),(1248,140754603008190),(1249,4021858626415561875526),(1250,27204004159657838140555282),(1251,572025879535558743),(1252,563003285574426644),(1253,450407797197291540),(1254,423386198426525717),(1255,70126220897290828708626566),(1256,563003285440184340),(1258,9445746396616023679136),(1259,4685909891720273322016),(1260,53330676514864),(1261,4612122914324513988628),(1262,9445872504003465158832),(1263,140204712976574),(1264,544996034964398118),(1265,544994935452770340),(1267,454892702778163205),(1268,468430988847120391),(1269,2990417),(1270,5839044627),(1271,56630687899667),(1272,633900261816965561004399952032),(1273,4058752127208774099017),(1274,4058752127208975425609),(1275,139103322218702),(1276,9445746397716005167305),(1277,25390246441303524990058502),(1278,51682885648403),(1279,9371702663459204046949),(1280,255042852133805447216663412740),(1283,563017029335531597),(1285,3984965149813551570985),(1287,69826371084375),(1288,8302034716959037333646),(1289,4612176961917619044372),(1290,38386900045993434027507756),(1292,53332622811168),(1294,8412679160296561352741),(1295,628944875140655635248625090734),(1296,4021858607171692167176),(1298,2140029502325107515398),(1299,572017631654699070),(1300,9445872507302469804233),(1301,9445872504003733618864),(1302,454892702778335252),(1303,14227513365),(1304,3542193746401240399948),(1305,572004986935435337),(1307,1648378493358686257),(1309,3726656680787848798228),(1310,140203236565158),(1311,30830929165428868883472390),(1312,46732801130504),(1313,2804229396313730621446),(1314,4095636594410358423596),(1315,544975690307805222),(1316,53330676531248),(1317,9187491977934352736390),(1318,121501739794500),(1319,104465752727718),(1320,468429893160902701),(1321,1842007985816510510),(1322,4685936917166730846270),(1323,31131795439656287464644612),(1324,68726725238869),(1325,468414496642506788),(1326,574473396463276071850569334837),(1327,69827377856572),(1328,257522661627091286292695138308),(1329,2576175538225075449395465706487852),(1330,454896551270432809),(1331,4058752127208505663561),(1332,50583374045252),(1333,46733808074805),(1334,454910297112125460),(1335,454910297112125493),(1336,1153027619828400288),(1337,27203708975707365268570116),(1338,68723436593188),(1339,572024229798330447),(1340,572024229798355023),(1342,454910296508039221),(1343,2535558722512147150374194114510852),(1344,68725584339012),(1345,563005484866117705),(1346,572013783632502857),(1347,3173078699497383575556),(1348,3837377666631099293704),(1351,9371756706652786171986),(1352,4464575992130506661895),(1353,1837538473331581004),(1354,3837359658831538552840),(1355,180754056774254434498985984009),(1356,69826370871355),(1357,1842033274382549031),(1358,68726725271643),(1360,68726724976693),(1361,1153060608667254845),(1362,104465752727702),(1363,108307734503444),(1365,1819524072808636460),(1366,563017029469773901),(1368,554003234286264358),(1369,15052980065543490486348),(1370,468430992672546863),(1371,47831507435527),(1373,69825297096763),(1375,140203236565190),(1376,15101280465),(1377,15089900570890291265540),(1378,123157450031200),(1379,14905261974123822055442),(1380,9445746397716005208224),(1381,441403896880578610),(1382,572025878461669447),(1383,572025877991931983),(1385,1520409198916588647792612920250738176353406503723299143684),(1386,1567320846489067599),(1387,1783494178157273166),(1388,247613700556333164107648778244),(1389,1035923583082487951),(1391,141304223498304),(1393,1639370194458026028),(1394,110016861721360227189096492),(1395,4612172457768235868181),(1396,2662693),(1397,10810242428942808555524),(1398,123708011618464),(1399,12953329760),(1401,69827377356839),(1403,3837283095438648598535),(1404,10805051408),(1405,88859885128367218314510359),(1407,563009333223759925),(1410,67623992074276),(1411,1819489987679658030),(1412,1135006070466060309)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2749552,get4 s2749552 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2749552 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13fa247c48f0765 0x5f423646059166 0x189e1c8853882fb 0x51c0fb88650265) (w 0x4ce2a584e7044a 0x14a20fbc0ad0b09 0x14e40e084e78716 0xba450045858a62)) (q (w 0x174616d85d08c53 0x81456c801d0765 0x193620887ba8c87 0x190c1d983b10006) (w 0x19c604080928c87 0x80c10282490245 0x1936000864c8cef 0xec2345c8470245))) (q (q (w 0x2042390c3b30d4e 0x6ee05682030376 0x35c06e805912c9 0x1e0e06982188ee3) (w 0x19164488645040d 0x1faa0a9c22102a5 0x1e161178195832a 0x7b4285827f0559)) (q (w 0xdfc189427f8442 0x1f4e11289a08f7f 0x15ca3f7c0ff1321 0x12e2410c43b0872) (w 0x9da3cec2070f3a 0x124c1d942778a16 0x76603781d8904b 0x14c2423c5210a6d)))) (q (q (q (w 0x225428f89df04ee 0x219643e82b084ef 0xec40be89ad0cb1 0x14ac25d417d873a) (w 0x11c413180fb0562 0x28fc1af8357144e 0x1024208840b0b02 0x1d9c16d803b02fa)) (q (w 0x1d9e1ce84350f5e 0x1b5c437c4d50d91 0x228e0eb8178912b 0x2452459c9ff0ea1) (w 0x13543a848bd8aa2 0x131413b86f30aa2 0x22f645e86ee84ef 0x1b6a462c5510dd9))) (q (q (w 0xe5428148c78a92 0x23660fa8ad88a07 0x1354476c5510dad 0x1d9c36c49378022) (w 0x23123b3c011098a 0x443b384c704fe 0xe741d884090b02 0xcd211ac2350d96)) (q (w 0xc842c083f90a12 0xac447e823f01ce 0x24dc375810b04f6 0x8843394321815a) (w 0x9fc4b443f983da 0xc861fc832084ff 0x1bdc37d81ed04fd 0x131411a83210dc2))))) (q (q (q (q (w 0x8d62aa89370022 0x9fe3cf894f12bd 0x231413b84c71179 0x24dc11a801107f2) (w 0x42c45c847c846b 0xe7437286eb072a 0x24dc1fc8435085a 0x9de2aa82351026)) (q (w 0x24dc2b6808b0de5 0x231c13b8235085a 0x7b411082ac8117 0x22e1fc808a846b) (w 0x154411081430add 0x1b240eb8011098a 0x97412c825f10fa 0x16cc463808b126e))) (q (q (w 0x75e2a888848117 0x2ec4d085510e95 0x88413c80fb01ae 0x134c26c88c5099a) (w 0x440eb80ad0022 0x16cc0458303118e 0x2ec3c1408b8aaa 0x22e04586cc83af)) (q (w 0x1fd212fc387108d 0x14844bf41e183c2 0xc86265891084ef 0x21121c3c1f50409) (w 0xfe62c8858d04ca 0x84a2b7c2b71121 0x3f406e467381a6 0x19341d9476780be)))) (q (q (q (w 0x36a321c6430762 0x444100464d80a6 0x15e02b81628feb 0xad2423c21d1341) (w 0x168423242b589d6 0x168626587c288cb 0x5523e1c5b113b9 0x16c428141558212)) (q (w 0x9de27182768a07 0x1e5245cc19311ad 0x88413c47958442 0x140e281898884f3) (w 0x241245ec4c913e9 0x1ac41d948c58066 0x1e246bc303073a 0xdbc024490581fa))) (q (q (w 0x12626f89b31342 0xc7a1b7c1150409 0xe3423e4911809e 0x7661cc81d8926f) (w 0x1bba4a7c68f0dc9 0x1bbe48a86ed098e 0x1bb244ac8950021 0x253e347894f09a6)) (q (w 0x1fe244ac895118d 0x164c05687f9852e 0xd5c1af84710b1a 0x256e1ce84350f5e) (w 0x5f4208840b147d 0x256c1ce83c10076 0x5f61ce84350f5e 0x163429f80ad0c85)))))) (q (q (q (q (q (w 0x1ebc4ad84a3141e 0x102e008839d086a 0x1f02321c5511129 0x1e0c34c80bb05b6) (w 0x225600884c5028e 0x256e3a884c70ead 0xcd410385091545 0xec420486d70926)) (q (w 0x261c00880ad0f3e 0x167c4718459051e 0x1bfa4b8c8c7073a 0x256a37fc6fd098e) (w 0x444bd86ff12e2 0x25945494971918e 0xb1456987c1077e 0x1e7c1d882b7067e))) (q (q (w 0x15741ce83a9015a 0x25ee00884d3098a 0x134c250817d0e36 0xb6c25f497f8022) (w 0xe7437d89898f5e 0x267e0a38011098a 0x267c4bf89890e81 0x44262839d028e)) (q (w 0x22c4b886430ada 0x142c44a497f918e 0x102410382410b02 0xe743cf83b10926) (w 0x2b446386430022 0x1e9c44a499f8b62 0x13144cf8885072a 0x16c446386430022)))) (q (q (q (w 0x2ec4e5489592fe 0xe543d383fd0f06 0x25fc2d88011098a 0x190c0a388c7112a) (w 0x1024084833a933f 0xfb448283b10d82 0x267c38e83a9015a 0x25fc2ae839d0772)) (q (w 0x231c04588950dfa 0x131c0be87428677 0x4419d86ff09a6 0x5f6463808b12e2) (w 0x1d2c3a084cd0815 0xcec37f817d0022 0x231c04589710022 0x131c4bd871e82fb))) (q (q (w 0x1bfc4b8856d09a6 0x118c46380110676 0x10b440b43ed82fa 0x191407d829713e2) (w 0x2fc05e827f0376 0xec44e5833f0812 0x1d2c26683fd0f3e 0xe741d483b907da)) (q (w 0x1bfc32181510aba 0x22c4b880110676 0x22e0be85b1118e 0x22a0bec4a3077d) (w 0x1b5a045c5550aa2 0x1c7a0ddc6d9098e 0x1d2a13fc4d3098e 0x9fe13f871d099a))))) (q (q (q (q (w 0x1b4419dc54d0db5 0xff608b879c87db 0x1a42205c0bd01ad 0x128e0da8207023e) (w 0x502321c0bf0781 0xbe402641418062 0x154c373404d829a 0x1bf612186488c8b)) (q (w 0x1b4237fc1c70c95 0x205e045879d8aa6 0x3da44ac08b0da1 0x24a4b8c4510102) (w 0xdae04080f706d6 0x1b524bdc147139d 0x22e424c497f8202 0x144440e84c09173))) (q (q (w 0x14f43b5858d04c6 0x266240ec4351312 0x3c10680d30252 0x1e32094c0c70186) (w 0x1e3608f89e70582 0x80a071c5f301c5 0x1444261498983e6 0x130e1e289bd05b6)) (q (w 0x176612485d9040d 0xa82169c3e105a5 0xd7c01a49998202 0xd61e289bd0d5e) (w 0xc52357c5c311e9 0x191c16548f581aa 0x26de19c8310933f 0x249a326c0bf0c99)))) (q (q (q (w 0x6e43b54927817e 0xd601a89bd0782 0xa9415082650c91 0x26f61d183c08ed7) (w 0x12dc10349cb8872 0x23da25bc1170d1a 0xefa4e7c20703ea 0x135c0b249d38a82)) (q (w 0x6b447949dd822e 0x1efe03087be93bf 0x21a2344c2b70d11 0xa0c4c349e5888a) (w 0x1ade03c86b693e3 0x1b2a37dcac50df5 0x16c54449f58aaa 0x97e271825e93ff))) (q (q (w 0x3d2401c2e11005 0x60c3204a018102 0x280e05d82128307 0x45c53289cf0d19) (w 0x281602d8964939f 0x11c2504c05b1045 0x16324ebc43513ae 0xec51f458b8b16)) (q (w 0xf12506c3bf0782 0x1d7c170854115f6 0x18bc0db8950942f 0x173a45ec8bd10e6) (w 0x19c24a8c0a90146 0x131c38643898712 0x134c38246718e1e 0x5f45074a1b8e1a))))))) (q (q (q (q (q (q (w 0x28643634a238746 0x42c3714a2788de 0xc94021831a946b 0xc9606382188087) (w 0x21624eac10b13a9 0x28c2054859826a 0x226602e88988817 0x28e605f82e90789)) (q (w 0x29824fec3a513f9 0x8fa530c2e113de 0x534192423f84e6 0xc960a38a4e829b) (w 0x293e13e85ab1381 0x166253dc21d02e5 0x27444b420d841a 0x2a2e26784ac9513))) (q (q (w 0x2172546c5210975 0x2b4414485d8196 0x1fb611187ec9527 0x11e6223841f08f1) (w 0x274e4a6835913a5 0xbf2306c5bb0c19 0x85429083c91086 0x21e21e4c4bd097e)) (q (w 0x2106420885310a2 0x24aa421c4c912b1 0x1c1a428c2bd0992 0x17454348538aa6) (w 0x35c06e8203005e 0x256601780dc90f3 0x77603f81dd10c9 0x3dc0ee81bf0431)))) (q (q (q (w 0xccc073827b0196 0x42c22185b5080e 0x776222877a837f 0x6fe40b81bf0da5) (w 0x5921e5c2f10795 0x45c03187e1035a 0xa9c3cc887c880f 0x2ac42c742a78442)) (q (w 0x1e7404586d28f33 0x11241ed83ca90cb 0xaa615485808797 0x324062890f001d) (w 0x11241ed838505e2 0xe1640983b485e3 0x204c1c28a3b0f2d 0x1e742aa86c90dae))) (q (q (w 0x26721c2c40902a6 0x1bdc45a844d0216 0xe142aa881307fa 0x2194463879d129e) (w 0x1e5e36b85b502a6 0x16041d984f70f89 0xaf43e2ca6b0482 0x253c37086e50dda)) (q (w 0x1e742da88130f2e 0x54c1c28555118e 0xf2c19a43858aa2 0x1e5e2aa88128797) (w 0x264436083fd0d69 0xf2c2128555146a 0x3ec08685510f2e 0x54c0df85b50526))))) (q (q (q (q (w 0x4363ce8865070a 0x54e1ed84490855 0x16d4086838f066a 0x21941c283db037e) (w 0x142415487c2821b 0xbc419a8425071e 0xf6c0df85b5098a 0x4360868865070a)) (q (w 0x1ba439d84d50e6d 0x1134085896c837f 0x54c3f387728553 0x247c2e883be82a7) (w 0xe160e5893485e3 0xe3e12682451429 0x18521e5c37d0659 0x84a215c96b122e))) (q (q (w 0x34c065821902d6 0x374017891282d7 0x28f22dac95301ae 0x1fd2025cabf0096) (w 0x103419645d1849e 0xbc00a888c8f2f 0x35c06e83b50762 0xc401984b08f87)) (q (w 0x1c223f3c93d01b6 0x16e443647f58022 0x169e2d3883e9227 0x4ca49ac0a90409) (w 0x3f441b41338a9e 0x254e216891e906f 0x127a306c10b0c19 0x80c087853f0f72)))) (q (q (q (w 0x1ca23dcc24b040e 0x229a4c8c08b0aa6 0x64c0af48a788b6 0xefa089c1130642) (w 0x1ca4cec3a307ea 0xd0c5184073867e 0x1de63bc843c946b 0x17ba417c94d105d)) (q (w 0xe841d84a3b86ba 0x1f32543c0a7147b 0x25142564a9f815a 0x98c4d34945895e) (w 0x2aa620f847a9547 0x190a4d1c0cb1345 0x10642e583a30872 0x19f405480ad0146))) (q (q (w 0x2abe01880d88c87 0x172a18bc397062d 0xefa55cc0a50156 0x263255ec3a3153a) (w 0xa041304ac58886 0x170a0c2c23b030a 0x2ad449f423b8146 0x1eb453242618906)) (q (w 0x17402a8a608503 0xdec20a84728b87 0x24fe17d8a8c8f5b 0x36a268c4d11005) (w 0xcd2401c0550072 0x108c4c74a61883e 0x6640c982a4931f 0x2a36559846e8333)))))) (q (q (q (q (q (w 0xe02559c4d914b5 0x2b46239846f06b2 0x25d2569c3390595 0x124c3a849758716) (w 0x131415b82070f72 0x2b43ad80110f3e 0x63c10344938496 0x16a44944ad98322)) (q (w 0x104c25a84729253 0x1436286862695bb 0x298223dc44d08f5 0xf5423d8855131e) (w 0x11ee0f88a7087ab 0xefa313c0cb0fd9 0x255a42ac91f10be 0x9cc10c485f8722))) (q (q (w 0x73c4c682fe84e7 0x17402a85c4839f 0x2afc02582fc92af 0xbf608082f68097) (w 0x147c51488a710d1 0x79c0b548698b3e 0xec400d87ba82d7 0x116c47d401b875e)) (q (w 0xae440c445b8a4a 0x206626e893e8573 0xc3a2c5c58b0b21 0x10dc1bb858d06be) (w 0x15dc182891e86bf 0x158c3b280b5045e 0x2ac44683ae860b 0x23ee2768532914f)))) (q (q (q (w 0xc1249fcab50b1d 0x263a182c46f0202 0x644151498d8b76 0x24862d58920931f) (w 0x120c46487e70f6d 0xa41a782d68f6f 0x8ee054823a8053 0x2b4a1a7c35713a5)) (q (w 0x65c24a8ae3128e 0x5416348c9803a 0xefc2a08afa928f 0xbe445449d3878a) (w 0x1bcc26c872485f3 0x260e03189829153 0xdd4186880508f9 0x6960d28354900b))) (q (q (w 0x6c41b183f50f65 0xd0c14f85910b1e 0x92c05a856312aa 0xc241a187b0853f) (w 0xfd42b180b50af2 0x1d941b185630af6 0x229c1da47b19102 0x13fc160830e914f)) (q (w 0x270a160c65b06b6 0x1ce03987e3067a 0xb041ad8af70b89 0xefc1d183a50bde) (w 0x285434f891f078a 0xb0630c861b0c2a 0xc3e3b281b9123d 0x21724e1c5ab13e1))))) (q (q (q (q (w 0x4244b8485d889a 0xc5e084831692e3 0x1fca275c4eb10bd 0x16ec42047f389a6) (w 0x44e26581129083 0x170a1c3c0a3070d 0x131c3f344cb80c6 0x1f1605687c48b87)) (q (w 0x1f023dbc4c70f6d 0xec419f80d9118a 0x1ee23f3c79f073a 0x131405687b9954e) (w 0x13143dc485f8022 0x297457f47b98022 0xeb612582b7075a 0x26cc16d81d70f81))) (q (q (w 0x5ca0ebc12b028e 0x124c38a81ed0442 0x22240a387030eba 0x44262855d0116) (w 0x8620ebc1d70ab2 0x22043e082630176 0xadc05d81209113 0xb6c0a3879f0f82)) (q (w 0x222458481219366 0x51c26f82db0a22 0x22c2ac81d71366 0x118c584872083af) (w 0xefc507843b1112 0xb6c2ac839d0116 0x131425e8511097e 0x69415a49f18022)))) (q (q (q (w 0x22c36e41a58a0a 0x16ec577847c9453 0xd9c4404a5d88c6 0x1f0451b80bb14c3) (w 0x5426d8a3f02ba 0x1a543518001003a 0x44316862f0f76 0x2a620aec563155a)) (q (w 0x1bd430b8ac7146e 0x1e7c2a38097015a 0x196c0ae86610d46 0x8ac318865f0c5e) (w 0x10ec00d840914ba 0x2ab442a842d0872 0x27c409a8a290ac6 0x13141ce855d0ab2))) (q (q (w 0x121c1ca83030022 0x29720aec1d70942 0x10b421c801b0812 0x1eec3cf44db873a) (w 0x18c600180970c2f 0x8c63c982310611 0x26fc52c894b1001 0xc261ce8329081e)) (q (w 0x1024547851f00cd 0xcd41678505034a 0x13141ce855904ee 0x5740eb83950022) (w 0x6962d489e480cf 0x1b7a0ebc4930e29 0x19e0ae8067034a 0xa8c07d8a4d08f9)))))))) (q (q (q (q (q (q (q (w 0x1c3c26786e282bb 0x67424f82b702ba 0x141c4b481c503ce 0x8c40fc415d851a) (w 0x1c3c2a3885f0c62 0x196c26d86610d46 0x2834196865f0c5e 0x1d5c2b18aad159e)) (q (w 0x121c1ca8303073a 0x12720fcc3f300ce 0x14543168845071e 0x287a118c65b04e2) (w 0x156435a81ef03b2 0x13dc0cc80fb0d92 0x8c4126809114be 0x133c24384c510be))) (q (q (w 0x2b3c2b18aad0022 0xe5426d86cd073a 0x2b3c0fc833300ce 0x121c1f98563155a) (w 0x247a048c39d0606 0x44048817d82fa 0x1b7436f81f9073a 0x98c0ae40918116)) (q (w 0x16a40ee84450b32 0x44262839d0122 0x19b2048c067072a 0x149419a82cf1336) (w 0xa34108415d8b2a 0x13ac4cd817102ce 0x113c19a82cf056a 0x288a0aec5a902ba)))) (q (q (q (w 0x156458441678872 0x5c40bb872082e3 0x118c0ae875d02ce 0x133c3788091073a) (w 0x22c00880670eaa 0x67415a833480cf 0x141c0d089690a4a 0x114c262866d072a)) (q (w 0x24600880910dbe 0x24604885a90dbd 0x19c2ac885f0d95 0x5f4506415d8d9a) (w 0x2ab4567815d09b6 0x4404885630612 0x121c1ca8303073a 0x6ec008406780ce))) (q (q (w 0xadc488409180ce 0x44262879f01b2 0xcb20aec7c105b6 0x1244184416792ca) (w 0x5f6008840f14b2 0xa7c4aa84fb1555 0x24ec3f141d98ac6 0x1bc200dc01b03bb)) (q (w 0x1b7a0fcc74f09aa 0x4426281ed1252 0x1e52118c091072a 0x254c36e41a7834e) (w 0x69c287835114ba 0x131429c80670116 0x144457783950022 0x118c2dd81ed0b5a))))) (q (q (q (q (w 0x297420481dc834f 0x2ab4506842d09b6 0x7e40be8563159e 0xe740458011034e) (w 0x128403383950606 0x91431541a78122 0x7762b18a5f12aa 0x64c0cb83c7158d)) (q (w 0x18c40ee857509fe 0x196c33086970a8e 0x6c3868ad70c5a 0x5f45678563155a) (w 0x57200dc011073a 0x25e56380970136 0x22c0fc886f0035 0x128403383030022))) (q (q (w 0x1a620aec1a70122 0x2ac0b387c105b6 0x2b3c2a384890f3e 0x44262839d0ed2) (w 0x28dc44041678ac6 0x1a8c0ec8aab012e 0xc0c0be862f0cb6 0x9543b4839d159e)) (q (w 0x5f425081670ac6 0xb143cf40978606 0x59e05f89650cca 0x2441ca80970d99) (w 0x22c36e815d034e 0x25c00d874e812f 0x19c181808b034e 0x24200dc0910942)))) (q (q (q (w 0x8c438a4097853a 0x34c19287030926 0x157404b88b30eba 0x244033808b0022) (w 0x6c11840978036 0x1c0c0938a7a82bb 0x51c0ae87150926 0x1574459875d03ce)) (q (w 0x19c00884c50116 0x6e04b801b0122 0x6c28f85a90341 0x13141ca8091012e) (w 0x2b040d0401b8022 0x16a4262851f034a 0x5ec105859880cf 0xcd4012844502ea))) (q (q (w 0x14e41c5839305ae 0x79c283899b0256 0x1314033895d04fe 0x114c33640258b52) (w 0x4400d80250b52 0x133436c40258752 0x19ec2a340678d9e 0xb6c28888888123)) (q (w 0x48204bc9b309be 0x8840eb412182e2 0x22c1dc875d0092 0x144444481208093) (w 0x22c4d984df05b6 0x940a4855d0092 0x25c38040498036 0x5242ac80490e06)))))) (q (q (q (q (q (w 0x1c12024c0250116 0x1bc204bc6e309b2 0x1bda090c72309b2 0x1564370415d8ab2) (w 0x5320b8c15d09b2 0x4843dc809704f6 0x68600881710116 0x1aac2c584390659)) (q (w 0x5c40d089ad034b 0xe742b18aad159e 0x124090802d0942 0x22a4008808b0036) (w 0x9400d80110092 0x98c14f88848093 0x31c0a6870d108e 0x134c4a784a10c1a))) (q (q (w 0x94441808b110e 0x536024801b0022 0x28fc19681670f81 0x2b3c21c814d0e3a) (w 0x5242b18aad05e2 0x1244a788871106 0x13141ce808b005a 0x1284012801b0022)) (q (w 0x52600d86ce8093 0x1f04048809b0ae5 0x1e7c1d88307081e 0x442698aad073a) (w 0x5240d286650123 0x158c556839d159e 0x44441808b110e 0x53600d80250942)))) (q (q (q (w 0x53417180bf0f81 0x2b40ae414d8292 0x2fc3e087e705c6 0x534243801b000a) (w 0x2b3c2b1809082bb 0x25ec0b84091873a 0x13141dc8091015a 0x53402480110942)) (q (w 0x2460a4801b02ba 0x1364048897b0de5 0x4426283b90292 0x9602480250036) (w 0x482048c9ab0349 0x131400d83b912f6 0x22c01280490022 0x6e008801b00ce))) (q (q (w 0x962b283f50af5 0x1cdc024c08b0e55 0x2c00680708243 0x1c1c00d87088017) (w 0x154c39641498e22 0x11244ba414d8116 0x59e1ae8acc82bb 0x5c61ad8359123d)) (q (w 0x1b440d0c5530db9 0x69e32286f0834b 0x75e0d981b90965 0x7661898ad30621) (w 0x18f20eec4471551 0xb62094c129044a 0x1d3a0fcc31b0696 0x1e94424420b953e))))) (q (q (q (q (w 0xe54487810900d6 0x8c605d87ec80d7 0x24aa138c4590b31 0xd0c4464277898e) (w 0xa3615e83b514da 0xb5e06b8a0501b9 0xc3a154c5bb0551 0x2a6c35542d9886a)) (q (w 0x255c4db831285e3 0x147435186a50c5e 0xc262d489f8860f 0x27ec16b8651128d) (w 0xc52192c64d11ee 0x187215dc2bb119a 0x113423b431585ba 0xd462f385768697))) (q (q (w 0x173a1adc41314d1 0x10cc4754445924e 0xcb427f8a58888f 0x66452f44498d3e) (w 0x116626c85e0889f 0x297a23ec5bb13a9 0xe0a244c0b5146a 0x36c0b18469010e)) (q (w 0x162c177803b007a 0x18b435486550cce 0x1fc41ab865b0cbe 0xaf403188b51506) (w 0xbbe26a87690ac6 0x23ea014c0290351 0x117c47c43578a0e 0x6c425944918196)))) (q (q (q (w 0x22c42364493835a 0x16cc0cd449d882a 0x12e4e1804a8337 0xeca259c5050a65) (w 0xdc402344db911a 0x95e12b86ca808f 0x1fda12ec25d0d95 0xd041924371867e)) (q (w 0x18d2192c49b0932 0x154c02440b18162 0x1b2c2ac870c8093 0x137e48986ca8937) (w 0x276a287c5b914e1 0x1b743688525815a 0x9d4157824104b2 0x16e41f2850f11fa))) (q (q (w 0x22c4e486dc84eb 0xed2287c0ad055f 0x88c13a457395c6 0xf9213ac6cf09be) (w 0x212c36a43e58446 0x14c213ac2750446 0x9d436744df89ce 0x3ec118876284eb)) (q (w 0x16e41f282750da2 0x225436942318d9e 0x8c6118883284eb 0x25221f2c24711a5) (w 0x1a241db44e78682 0xb32298c4090aea 0x23442da42cd8846 0x166610d86ca8b2b))))))) (q (q (q (q (q (q (w 0x1b422d6c5290a6d 0x17c35d45b59026 0x7ae0f5850c8bc3 0x1436369801b0da1) (w 0x17d4365460d8552 0x1834211847c8beb 0x187605685c68c1b 0x18ae39f801b0e65)) (q (w 0x18c627b82b7132d 0x1e4231ac86d0d95 0xcd408583e10b76 0x107c23e463d8a1a) (w 0x25e223ec50d0c7a 0xaa423e44438886 0xb361f082cc88fb 0x18f639c801b0e59))) (q (q (w 0x11f6367860d08f9 0xed41b8839f0bb9 0x191644e86ca8c1b 0x81a134c63f04d1) (w 0x93c52f8661832e 0x240c07788748ccb 0x13fa077c21b10ce 0x86e19e838113d6)) (q (w 0xc1421a889d0da5 0x156c368433d8d96 0x1b74365833d0826 0x19ee20986d0867b) (w 0xcf623e833d0da9 0x1b2c19e80ef0dbd 0xf4a077c6cb0aaa 0x15fc2e3433d920e)))) (q (q (q (w 0x45c30e455583f6 0x155420483fc8d13 0x45c2a987290afe 0x16cc0fd86eb0e82) (w 0x5360a687388aab 0x290a34ac9910e69 0x27a419087ef0682 0x1cdc50e86bd0b42)) (q (w 0xe1c19246998dd2 0x1aec241811701fe 0x154c0458049034e 0x15b40a686950d32) (w 0x30406c40498dde 0xb1c4a380030152 0x1a5c34e85e90c9e 0xd044e78a510a02))) (q (q (w 0x45c2d089e90642 0x69e373872b0906 0x45c1fe84090c39 0xb1e05687ef0d82) (w 0x16cc2b681a70d92 0x18dc12941a78dde 0x80c2e2895f14a2 0x742a285410742)) (q (w 0x10242e383b50762 0xe44284834d06aa 0xcf2129c56d066e 0x1d4129833508ba) (w 0x39c0a78009005a 0x61c116823f04e6 0x154437785b30526 0xd4c03b402d8196))))) (q (q (q (q (w 0x43c0a781a90012 0x160420485c70432 0xb447e818b0a16 0x16cc11a80cb117e) (w 0x22fc02481fb1026 0xb62d982350aa2 0x154c01681a70e59 0x22fc02483b90aaa)) (q (w 0x8d437780ef08fa 0x1b3c2a885b304f6 0x84c075823e805b 0x16cc3ec82ad11fa) (w 0x6fc16387268093 0x14ac49686950dd2 0x205c27185b303e2 0x1cdc505872680eb))) (q (q (w 0xf4a03bc6e9037e 0xbd425f820f01da 0x13dc03a82b100ee 0x16cc11a85810aa6) (w 0x12440b84e30aa2 0x1de3c583b080eb 0x1bcc3a888b30f91 0x714368881300ee)) (q (w 0xf4c21680ed0562 0x12fc2888135041e 0x7ec17a8553125a 0x138c2d982350aa2) (w 0x1d436984090092 0x1b4a024c817047e 0x100c20280f90196 0xe6417c8083084e)))) (q (q (q (w 0x7ac2c085390aa6 0x23f40c5825f0a16 0x138c2d988170092 0x3bc23e8231005a) (w 0x19aa016c6cf04f6 0x1a24394404989c6 0x178203ac6eb0e82 0x16543764077858e)) (q (w 0x1d406e80770dce 0x102408385530b6a 0x3ec07781fb08fa 0x6240cd80490dde) (w 0x16cc13d8235005a 0x1b6203ac6cf0aa2 0x1b2436b811713c6 0x8d4016804901de))) (q (q (w 0x13dc367855104f6 0xb62d980750b02 0x1b641a089e911ed 0x150c0fa80ad0932) (w 0x45c532868d040e 0x90437786d70d92 0x130417a86d28093 0x138c291814b102e)) (q (w 0xb4367887d0092 0x122a024c55101de 0x50c451802300d2 0x88427a8279054e) (w 0x21f412c81df0092 0x8e2d986cf005a 0x9a2016c41514c5 0x1d63b280498c22)))))) (q (q (q (q (q (w 0x29ca03bc0a512bd 0x90c3b640838152 0x1bfc583876a81d7 0xf3a07cc5cb01db) (w 0x92c1e34107841e 0x66e29f89548297 0x11120d3c08b0e69 0x14c20d4c0a90146)) (q (w 0x45c44584b90142 0x77e126861a837f 0x1c120cdc19b0405 0x7ae3868707153e) (w 0x7c625b84090501 0xddc19681a905ad 0x11bc2388a19081a 0x1b3c54f86d68353))) (q (q (w 0x7e00f86ca841f 0x292c197838b0fb9 0x16dc270854b0976 0x83c365422d909a) (w 0x15342a586d11096 0x83c36842358a9e 0x153c365854d0a96 0x92c41b86b2841f)) (q (w 0x1ac11186cb0d9a 0x153c11a820f07ce 0x1ae40684e10b6e 0x1ac107c2250d91) (w 0x1b940fb86e8846b 0xf7409986d10dda 0x1b2c11a884d1096 0x1ac2a6854b0a9e)))) (q (q (q (w 0x1d4454f872480d7 0x7ac37141338de6 0x1b5403581c283d7 0x144453086dc80d7) (w 0x4cc2a4886b045a 0x1ac36882870fa6 0x153c365884b0a9a 0x1b22035c54b0daa)) (q (w 0x92c2da8207022e 0x1b742a686cd0d96 0x153c2a586d70a92 0x1ae03582250446) (w 0x4a20e1c24b03e1 0x12fc1e489a10632 0x138411281470ac2 0x1ccc4e387268253))) (q (q (w 0x2b44e4870883ef 0x8c40fb82259326 0x1b2c23183690606 0x258c28882870a9e) (w 0x15242a686dd00d6 0x88c112422d89c2 0x1b2c36e822d03ee 0xa1c2a4854d0a9e)) (q (w 0x138403589630a22 0x189c3d581ea83ef 0x1c5a099c4130266 0x4cc39586e7105a) (w 0x15841ef83c9026a 0x153c365806b0a96 0xa1c2a6812909c2 0x1be4083413383ee))))) (q (q (q (q (w 0x2a8c10c410780d6 0x12fc17a81eb0196 0x4cc111855f020e 0x4a42a786cb0a96) (w 0x7dc270806b0a9a 0x158408384be8267 0x7dc27083df05ea 0x41c54f8722820f)) (q (w 0x4cc3a786f10e62 0x1b2c2a5854d0a92 0x1b72083c1290a9e 0x200c357412984ea) (w 0x2a403184d70fc2 0x45c03180dd0146 0x1f6c16e82c08267 0x148417d84c083d7))) (q (q (w 0x8b6403810683ef 0x1b2a11ac993003d 0x8b4035854f1326 0x16bc36e406b8fbe) (w 0x1e1a035c06b020e 0x143c3a441079186 0x8fe21789bc845b 0x25520d3c1a70e51)) (q (w 0xfd436342538f7a 0xa4407a425988e2 0x67c03d40f580fe 0x1de203dc093011e) (w 0x22c384425f86c6 0x18b44cf42698e0e 0x93c128857884e7 0x9e6226873684a3)))) (q (q (q (w 0x1b2a143c43308d9 0x2a406c42918ab6 0x12541da42a780ba 0x150424788108563) (w 0x1c2160c0ad0a86 0x2aaa010c0930042 0x117c3364071889e 0xb761258826858f)) (q (w 0x73e1998455039d 0x255a17cc40d08dd 0x16944c342fb93de 0xc9614782708633) (w 0x2c12071c0e30ba9 0x6641528955031e 0x49c365432f8492 0x87e10f86ca824f))) (q (q (w 0x1b2a12dc25b0d95 0x156436542098412 0x89e11386ca867b 0x1b2a096c12d0d95) (w 0x7ec115421d843a 0x4c60fd81308457 0x1b2a059c0b30d95 0x7ec05b434d90ce)) (q (w 0xd4e44786ca816f 0x15fa1c5caa50d95 0x7ec40943c783f6 0xf2642386ca83f7) (w 0x1b2a1facaed0d95 0x1e8c4f343fd9082 0x4c40742c5858a 0x97c3b24403802a))))))))) (q (q (q (q (q (q (q (q (w 0xc4a12fc5630b1e 0x81a202c17102ce 0x1de2213c0af0bb6 0x444103444592de) (w 0xdbe054836e889f 0xc220efc24503bd 0x9451a445d88a6 0x197a245c0b514be)) (q (w 0x2a406785c51432 0x12de0868852891f 0x217439e44b99322 0x1b5225dc7310e8e) (w 0x1b7225bc4bb096e 0x12ee25b84b98972 0x4343758a470045 0x2b7c15644c18b06))) (q (q (w 0x32c11088b703c6 0x1304086873510fa 0x78e25d86dd1452 0x3c16a836b0055) (w 0x5a40b6842513ee 0x8641098ac9008a 0x39c07280b70aa2 0x3cc07b838b0316)) (q (w 0x9a40b5844d0196 0x5bc26f87a68057 0x54410c82131062 0x160c0b5802b0a16) (w 0x1c2c20d82690196 0x1ada015c3a90dba 0xac07d810903f6 0x9a4065870b0716)))) (q (q (q (w 0xae38283a90dba 0xac37180970ff5 0xf6c1e6402b8e0a 0x1c2c22680cb0056) (w 0xea436e81e304d2 0x99c0d781b30976 0x7a015c2630356 0x143436d4045867a)) (q (w 0x2de0888a20812f 0x13fa072c9e90b95 0x15ec4aa80e78686 0x19e42f740f38496) (w 0x5ae3bc83f882d3 0xb7412583ad1015 0x154439b416d8826 0x2a8408b80e682df))) (q (q (w 0x29ba073c17f14ea 0x42c1fe418b911a 0x78e42e86d48357 0x25420cdc24b0335) (w 0x18ba10cc2d70c9a 0x1c415042d5881a 0xb5e2d4898080e3 0x2420f5c56303d5)) (q (w 0x18e40b440918bee 0xa9420a840d0326 0x2d44aa810109fa 0xbe20b4c5630496) (w 0xf451241938862 0xdae121898885f3 0xeb62f785e70be1 0xff60568a130c39))))) (q (q (q (q (w 0xf7441d8ac505fd 0x106e4c782a085ff 0x12ee46a81ad1561 0xbfa260c5b112f1) (w 0x220217fc06b0666 0x2aac30c83338a2a 0x48c301823689bf 0x14f409782b915fe)) (q (w 0x2bc1258487106a 0x14fc4da423785ba 0x92c41a82370573 0xed419c87c2846f) (w 0x2bfc0c0880a89c3 0x25120c0c4130496 0x2bc16244ff8a3a 0x14062ba83b4858b))) (q (q (w 0x24da02bc4d900ad 0x3a4508450988a2 0x24c010800b007e 0xfe15e87c48043) (w 0x24e018803d0fe5 0xd8207cca0901f1 0xd860b885130876 0xd42285c2551555)) (q (w 0x104c3fe43518c76 0x148e33d86dc8a3b 0x14ae399808b0e7d 0x3e2298c05b01b9) (w 0xc032453993d2 0x2354325454f8182 0x196c196807103be 0x158c081837d0326)))) (q (q (q (w 0x40e0bd86c880e3 0x11ba0bdc1ed0d91 0x28a20efc6c51072 0x13cc36441ed86b6) (w 0x94e08b825286b7 0x29420abc22f02ad 0x6543f582050a86 0x9940e5861a845f)) (q (w 0x1bfc52982a1054a 0x15561b18a4489e7 0x3dc1c5807f15b5 0xc9c48c8453051e) (w 0x40436a858301f6 0x114c2d4828880ff 0xcd40748a008513 0x20cc04b8423083e))) (q (q (w 0x213c07a40e9830e 0x3a414440f58312 0x554147845301ea 0x1b5419380cb0186) (w 0xa7407d810100fe 0x40435f407f92fe 0x3d6148850c81d3 0x3411e80f1089a)) (q (w 0x852006c07d018e 0x34198807b0082 0xe6c03e80c70012 0x364bf80fb064e) (w 0x34020c8330db5 0x3d2006c0c70426 0x1ee4bf82130196 0x1b3a03ec5530a19)))))) (q (q (q (q (q (w 0xcf436b82ef125e 0xee4364814f0942 0x1de454186ce829f 0x1b5c299876909ea) (w 0x14541a8835709ee 0xf240f286d90736 0x1d942888363029e 0x27d436e85631102)) (q (w 0xee442e82150da2 0x34c0c6828b04c6 0x1b7c03d80f50196 0x25fc080807f064e) (w 0x1812006c041001a 0xa641328a5b032e 0x105c18b825f0d9e 0x2d44df84fd0812))) (q (q (w 0xee42b1832714be 0x1814194843c8083 0x1a1c28a851306a2 0xa5c26f858f0eca) (w 0x158c0208245049a 0x184a020c4cf0772 0x25bc30a8547014a 0x1d9412f8515073e)) (q (w 0x158c12282970b1e 0xc5c4a086ce80f7 0x26fc20483f902d6 0x1da412a807b016a) (w 0xc9c26780410906 0x7e2020c3b90ac6 0x230418b83db09c6 0xcf436b82ef0d9e)))) (q (q (q (w 0x1b441cd80410db2 0x87436483b910ba 0x1b7c193897f0202 0x3410f86db00fe) (w 0xbcc29083728083 0x11e4166833508a2 0xe6c02683e10166 0x7ac14b8a5e809b)) (q (w 0x1ee3b2830f1202 0xe3c2c781b70ff5 0x10ec24582970536 0x1b3c03182bb00f6) (w 0xc9c08080fb009a 0x13544bf801b0a1a 0x1b5c12a821d0d92 0x10436986d9067a))) (q (q (w 0x158c006821f0db6 0x9da026c07f0dbe 0x122a03dc4f906e2 0x1d9428a8513071e) (w 0x171207ac5630b1e 0x285430a85df13fa 0x3d4133829904ca 0x158c548825500f6)) (q (w 0x155c36b40f5899e 0x6c02680f5029f 0x1b2402086d30a1a 0x1b7c4bf8101043a) (w 0x3410f86db00fe 0x136226897c8083 0x67c11e800b011d 0x2043b9802101e2))))) (q (q (q (q (w 0x10944be400b889a 0x13403e4021889a 0xcd41c6800a80ff 0xa14010807f0842) (w 0x2e03e80cb01a6 0x2c4b889f712f9 0x1b7403e80cb089a 0x87407d83270082)) (q (w 0x3410f86db12fe 0x19e40c987c68017 0x861468850801b 0x1b42020c4f50d91) (w 0x3f4074407f8166 0x23e51481a48103 0x1422059c31d1451 0x135c20340e98212))) (q (q (w 0x3d642e850281e3 0x12ea084c17d1451 0x131c0ed41558362 0x5f62b184fc82d7) (w 0xaea0c3c2e706c1 0x2ac201418989a6 0x64e24185c2831b 0x1b220cfc1bf03e1)) (q (w 0x49c36441a583ce 0x6fe27686c8824f 0x1b220edc4ef0d91 0x8a436441e589ca) (w 0x7ae11086c883cf 0x1b220fcc2270d91 0x1bc36441ef83de 0x1a603486c880df)))) (q (q (q (w 0x1b22096c12d0d91 0x50c364421d843a 0x51e0a386c88287 0x1b22095c12b0d91) (w 0x514364406d80da 0x5ce0b986c8828b 0x1b220bcc1790d91 0x544098417582ea)) (q (w 0x5460a8822a8263 0x87e12780b714bd 0x24fa110c147097d 0x7fc3f442278a2a) (w 0xaf4209877f1016 0x21442808a7c8453 0x29aa115c0ad057a 0x2b41fe84950a02))) (q (q (w 0x29d401c8a7e847b 0x45c41680f113ba 0x7ac10b427780c6 0x1262142c27b028e) (w 0x81410385430aea 0x58404c89de8513 0x7ac159409982ca 0x273c2a2891a8517)) (q (w 0x1994024428d8402 0x1924073842a8577 0x1a4c05185cb0b8a 0x8643268a090d3e) (w 0x171421542bd8496 0x1aaa177c19304c2 0x22f40b583a31586 0x812179c9ef05c2))))))) (q (q (q (q (q (q (w 0xc5e05480d90026 0x5d60d2812b02e9 0xb2218ec54511b1 0x2902198c3b3067e) (w 0x82018c93d0062 0x28f42e5402185be 0x1524389433f9572 0xd5e0fc82ac86a3)) (q (w 0x40a1b0c5130ee9 0x104c57f4373834a 0x51c0f5885a8717 0x5761ee815c871b) (w 0x1c121c7c44d0e4d 0x19440ec439f88fa 0x51c42b84c28793 0x80c00c812287f3))) (q (q (w 0x184412381f314ea 0xe435744038bfa 0x1e3406c81f514ae 0x20b40318117145a) (w 0xcc01d80d8880f 0xee13e828a8067 0x70a145ca4f0e15 0x155c39441c389aa)) (q (w 0x109622f88e48843 0x5e2215c33911b5 0x1f220bcc14703ca 0x91c4c4445189aa) (w 0xf0c1ae83c088f3 0xcce13383328783 0x1dd448f8ab51475 0x158c24188450b1e)))) (q (q (q (w 0x122e21a8a388787 0x12660bd828306ad 0x23a225dc8cf1211 0x120c42888ab105e) (w 0x130e0868706897f 0x21c226bc521125d 0x20bc453809305ca 0x1f4438684830172)) (q (w 0xbca049c705099a 0x250c44c8313069e 0x120c26682e10996 0x1dd4178816a8173) (w 0x1d8c398416b90e2 0x82e105873085e3 0x15141d1836f12cd 0x77422044cb8ebe))) (q (q (w 0xf320eec98d08fe 0x33410a444188be 0x19da066c21d028a 0x8dc39b41458a86) (w 0x4420981810e32 0x11fe3fa8706846f 0x1a6a11bc2370e4d 0x9d226fc1230bfe)) (q (w 0x32c2204275884a 0x110411b86dc8883 0x9d4008855d07e2 0x110610e88f0846f) (w 0x29405582ef09cd 0x1cda052ca8114b2 0xd640ef833d1506 0x40447782fd0826))))) (q (q (q (q (w 0x8dc22087190dba 0x19c2c1801104ea 0x2ae1fb8aca80cf 0x73a033c0670da1) (w 0x12fc19b833507e2 0x15443e8870d1142 0x11fc2ae856d08b6 0x1c14383870f099a)) (q (w 0x18c41da41cf80ce 0x104c056861d0a3a 0x24c0df833d03bf 0x1c3c0e787130826) (w 0x19e36a80670e0e 0x27da049c18304d5 0x137c079418388ca 0xb5c138833481e7))) (q (q (w 0x16a441f41bf8b52 0x2892033c067039f 0x16ac4564237836e 0x133438d426b80ce) (w 0x4405682af0e86 0x1434368826b0da6 0xcf413f427584d6 0x9d413586d30022)) (q (w 0x4d4439872a85af 0x1c9c0fc885b067a 0x9ac16b87170e5a 0x19da033c06704ea) (w 0x239436e41f995d6 0x248a135c45f1326 0x1c3213ac583039a 0x104c3fe81df047a)))) (q (q (q (w 0x10413580ad04ea 0x7e2135c0670daa 0xec41d98411003a 0xb24574812283f3) (w 0x224420b8197092a 0x1f2c0cd8427040e 0x1b7416bc0ad0496 0x16a44bc81830606)) (q (w 0x1b34033826b0896 0x11e4302819a8307 0x159c0798a7484d7 0xdf413580a90cea) (w 0x6bc201861f03a6 0x40419789d90542 0x60c36842ef8496 0x195c35584fe8307))) (q (q (w 0x98448e8b0714a6 0x98425143378906 0xbc2a88737066e 0x264c3b180dd0dba) (w 0x1cd439c8101015a 0x19c18185830022 0x1d841a087ba84c3 0xe7408481ed0716)) (q (w 0x5bc36e41099452 0xcde1258a2902df 0x109c18181090da5 0xb5c3a34109866e) (w 0x131c08443378d2a 0x6040b6874a8213 0xcdc084814d0eaa 0x19c181804104c2)))))) (q (q (q (q (q (w 0xb5c2d141098306 0x42608480670606 0x131433881df0db9 0x52423f82690e16) (w 0x1b440c1855d0212 0x64c17589a88213 0x42422041498906 0x1384052883882db)) (q (w 0x23bc1ac84b512d6 0x6060938372814b 0x1b720c1c0151155 0x29417e41df93ea) (w 0x1cd408081df0826 0x160c0b6847f0e72 0x4408480670606 0x2940b68096814b))) (q (q (w 0xcf40dd40978aba 0x165a04bc0970212 0x144408183230a5a 0x1e6c027812d05b6) (w 0x4d406d800f0962 0x84405d80c70186 0x15741f5828f0f02 0x1cac2638483043a)) (q (w 0x73c19e80410016 0x25c383872d02da 0x35a04bc0670212 0xacc07d80ad1406) (w 0x16ac0bd827d03d6 0x1262052c6d1012e 0xd2427440c38b56 0x95c0c2852712ee)))) (q (q (q (w 0x31e12e85ab132a 0x294020817b0186 0x1c4a033c067012e 0x25e382870d0452) (w 0x268a052c82503f1 0x51c31940c3828e 0x147c0a384bc8207 0x19c096c1e50213)) (q (w 0x5b6056851c80cf 0x1a6034806d001d 0x61615186fd0541 0x225a02bc13b00ad) (w 0x159c41a413b810a 0x45c27341cf848e 0x28b420882c883f3 0xe8454381f50766))) (q (q (w 0x203a053c003014e 0x2be08a80af0f6a 0x280a114c2c90765 0x1b54080876302a2) (w 0x19c14982630aba 0x9762a886dc84af 0x1bec0338a29003e 0x9d4369426184ae)) (q (w 0x22bc36e42699452 0x98436981cd1246 0x1c6a130c5831452 0x180c09242759262) (w 0xd6433a84490366 0x23bc243824d15ba 0x2764080890d05ee 0x442098917046a))))) (q (q (q (q (w 0x1da092c0670b06 0x19340f682af15ba 0x136426a8045121a 0x19c130800b024a) (w 0xcf43a0407784ae 0x1dc36a412589aa 0x44455a809280ef 0x7b62bd812f0a76)) (q (w 0x57c2a081ff13a1 0x93c0498893156a 0x2a1c05781cf03da 0x24c438240938826) (w 0x207c31a41ed949e 0x50212bc5ab1206 0x45c3e481650366 0x2b412785728283))) (q (q (w 0x24c0a0852502da 0x182c31f86810826 0x160c03b826d0c82 0x1b62049c26100ce) (w 0x50626784d903da 0x24e03b80670126 0xee40f6c04500cd 0x126a049c09304c3)) (q (w 0x136426a850f01de 0x19c04986d30022 0x1d5203bc6d500ee 0xd043024093837a) (w 0x104c572880a837b 0x104c2b9851c84db 0x104c158851c84fb 0xac62d4883c855f)))) (q (q (q (w 0x1b4a159c26300ee 0x1de15980770036 0xac431e85a91381 0x1b52159c067099e) (w 0x229203bc0771492 0x12c2164c583039a 0x14f42a08371118a 0x16740ff83b1076a)) (q (w 0x224c228815f02c6 0x104c54380af039e 0x9860338261015f 0x1c2c13085bd0e1d) (w 0x1b62130c0770592 0x95c4908067015e 0xb2413086d50826 0x9a2057c45f00ee))) (q (q (w 0xa3c057426184f6 0xb22057c0110da6 0x44369826184c2 0x104c127812e84d3) (w 0x7b4033811104d2 0x2bc03b80110daa 0x4415886d2815f 0x1c8a057c28f015e)) (q (w 0x1d3a097c9310aa2 0x1314097868f10d2 0x4be03384d509b2 0x3ba0a0c14100cd) (w 0x133c3a1870f0a1e 0x504369806709b2 0xefc21685bc83db 0x293c3868abf05b6)))))))) (q (q (q (q (q (q (q (w 0x19c26a828f073a 0x5060f681410da6 0xaca03bc0af00ee 0x1de03b80af051e) (w 0x73c1c581bd1015 0x3ac33a40af8496 0x6f60e581c70b06 0x372158ca9300cd)) (q (w 0x29c05682f10bda 0x61415885cd0c9e 0x1b540de84250202 0x61603380770022) (w 0xf1c3e5841704d5 0x72c0e38487015e 0x77c0338077030a 0x2b441bb8448815f))) (q (q (w 0x9b414d8add08e6 0x172430d866f0d2e 0x6f620989170c32 0x121c0e381cb0daa) (w 0x2bc03b806703a2 0x1a5c056827c815f 0xf9403b83a70b92 0x23140b041df8826)) (q (w 0x274450383af03fe 0x12bc55884930a82 0x6c40d68413150e 0x1dc0ef85250db2) (w 0x95c36641ad80ce 0x9842098487035a 0x22e2057c6d5015e 0x1a342a181f30586)))) (q (q (q (w 0x24a0d8c11714ca 0xac405385cb13d2 0x2c1c08b82c50202 0x71c0d88a530ca2) (w 0x1b5c147807700ce 0x4403386d5003e 0x4411a4093815e 0x2bc03380930daa)) (q (w 0x19c34481ac8127 0x44033801f0826 0x2bc04982610daa 0x28aa049c0110da6) (w 0x6f43aa40a78b3e 0x72c3618399014e 0x7b43a181d1038e 0x133c26a891510c2))) (q (q (w 0x7140338093098a 0x71c0de409380ee 0x29e20983a703a2 0x440338185003d) (w 0x9a436a812904ba 0xcd41ba84b2815f 0x16f4216845508da 0x147c20984dd1032)) (q (w 0xa3c03b81c50126 0x4a600880af0da6 0x2bc20986890dad 0x4a400f812900ce) (w 0x2be36a801100ce 0x19c26a812f02dd 0x4a605780931452 0x1dc05784d5014d))))) (q (q (q (q (w 0x2bc0a0812900ce 0x4940a58a28814f 0x293c13a870b0e6a 0x2bc26c815b014e) (w 0x19e03b80670126 0x19c2d4844b11c5 0x1b32033c0670a1a 0x19c368407788fa)) (q (w 0xe140e382bc80cf 0xa32049c10113b2 0x18454b40a7822e 0x2be4ab831080c3) (w 0x6ea092c25908e5 0x2a82094c0670aae 0x1d3a097c17f0bba 0x1d544d284830aae))) (q (q (w 0x32c4dd82db0aa6 0x269436c414180ce 0x2a8400c80f3091a 0x19d453a84790ace) (w 0xa9415081af065e 0x6607d85830496 0x6457c87bf0d9d 0x26ec02380f705b6)) (q (w 0x1b540a080cb051e 0xee2d5803a8033 0x30c03384910031 0x131408481290033) (w 0x217403382910032 0x544478401980ce 0x11e48180190aba 0x11c00c83b90089)))) (q (q (q (w 0x217403340198daa 0x1b3200cc45f0032 0x5c1c340458496 0x239c0c585ff12ae) (w 0x5e02a818d086e 0x11c41bb830d09b5 0xee400b8878808f 0x11c05680dd0d8a)) (q (w 0x17402a86c50dbe 0x1b4400c8a2f01ba 0x50c43e40178d9e 0x16343fc8592808f) (w 0x20540f5889a8187 0x55c3f54017802e 0xb7c29d8a8a81ef 0x1812084ca790a26))) (q (q (w 0x812094c5d114ca 0xaea0a0c2030f0a 0xb2c1af414388f2 0x1a7408a85dd0c9e) (w 0x91c0738a7514ca 0x158c0bf81f31542 0x3020a5c40d082a 0x83c2b04157810a)) (q (w 0x4ac014849e82b7 0x148a014c1a50a0e 0x5be46386db0a9a 0xf320c2c5a511c5) (w 0x1b620c5c561041a 0x6120d2c6db00d6 0x1e8c516418588be 0x16dc22182fe835b)))))) (q (q (q (q (q (w 0x6ee54f87408363 0x11da079c2bf01e5 0x6c419a8393071e 0xf741dc815d0b6e) (w 0x20aa0dec54d0e52 0x7ec406824b0a96 0xd6c2db815a838f 0x6f436a81c707ba)) (q (w 0xd2a0adc16f0812 0x16dc0d883350726 0x56c36d415d82ba 0x1e607f807882b7) (w 0x15242a685230e51 0x1c2c209871282df 0xd6c0f385608363 0x104c0dd41bd8b72))) (q (q (w 0x152c11881bd0416 0x15240b783a90362 0x6c4383415b82b6 0x152429186d482df) (w 0x113a0adc15b07b2 0xb9404141bb849e 0x56c36d408385be 0x24d400e82ca82b7)) (q (w 0x70429441c78596 0x1b6c1ee815c8383 0xab20adc40902b6 0x32c13d8217008e) (w 0x93c30a404783d6 0x23cc0b1415d848e 0x15141b784e683a3 0x2b41d883b50aee)))) (q (q (q (w 0x58a0efc0ad0fca 0x1fa20f6c13902aa 0x226a0fdc729078e 0x8361a8820b83ce) (w 0x8d6035820b0e1d 0x13242a680970e0d 0x8d410587050e1a 0x1b6c2a5820d0ada)) (q (w 0xf740fd8740812f 0x7ee0de82310a9a 0x1c342a6822b0e0d 0x1ac0fd87050e1e) (w 0x25c2a486dd0a96 0x1cb204bc6db02b6 0x1b420fdc74b153e 0x8c4105c6d7153e))) (q (q (w 0x1b6c04b854d0a96 0x1eac36e40978d9a 0x1b7c04b88c702b6 0x1cb44c98754812f) (w 0x1b6c0c28096841b 0xc0c11886cc812f 0x12ea0c2c0970db6 0x3740078907009e)) (q (w 0x115c06480c507a2 0x35c23780bb085a 0xf7c2788731015a 0x1cca007c5490202) (w 0x153400789930f56 0x1e243e58728801f 0x61400786dd0a9a 0x1b6c04b854902b6))))) (q (q (q (q (w 0x169422f818a801f 0x25c00783df09e2 0x41410c400f8db6 0x1d941878048812f) (w 0xf840ee40c98872 0x1420adc5bb072a 0x2544414405181fe 0x11c4542837b065a)) (q (w 0x4042238435124e 0x81c0cb80f2830b 0x92c0cd889114fa 0x62e08b826a81e7) (w 0xeca0cbc1470f05 0x170406b8965002a 0x105c196839d015a 0x10341f240158f96))) (q (q (w 0x866116873283bb 0x18a2106c20d0e85 0x8ae20a846713fa 0x1b4a116cae71115) (w 0x158c0794235801e 0x83c1b44257815a 0x1b6c1ad830304b3 0x1534383425d801e)) (q (w 0x1b6c12e823104c3 0x1b4212ec6db100e 0x98436d81bd07c6 0x1b5a12ec6db04ba) (w 0x161427b86d910a2 0xd6c03585830a96 0x6f41f481e702f6 0x8c4181800f0752)))) (q (q (q (w 0x11d401d42618db6 0x161201dc17b0ef6 0x1d5c3a886b11086 0xfa4130854b0076) (w 0x6f40bd81e70606 0xd6c035800f0462 0xec201dc3a90db6 0xec36641b18362)) (q (w 0x16e40d8403b84ba 0xe74056803b0b6e 0x8d436d825d0116 0xc04168831e8077) (w 0xc64004806d066a 0xc941478519119e 0x26107835b00d6 0x1ac10681770029))) (q (q (w 0x1b6c1ce808b0752 0x28a401d87cb081e 0x1c7200ac23507da 0x22440cd8207092a) (w 0x158c00a884b01e6 0xfb4514824b015a 0x83c2a5803b046a 0x243a440158db6)) (q (w 0xd6c007800984b2 0x8d41f68a291326 0x1b600a86db0076 0x3ce2d380ad11ad) (w 0x212c07985a70e49 0xfb400a806d01e7 0x1b6c107854b046a 0x7841c485ac80db))))))) (q (q (q (q (q (w 0x2041cc806f03de 0x3ec1ad806b04b2 0xfb412b8a2880df 0x14da040c03b046a) (w 0xe6c0f780e90382 0x1bc42580810d72 0x3c2c187cb0812 0x8d41f68a2900d6)) (q (w 0x3f436d835b041e 0x22036c03b00da 0x152c03680f306b6 0xfb45148993041e) (w 0xec36d8235001e 0xec4bf80148013 0x1b7c36d80090b6e 0x2636d80090b4a))) (q (q (w 0x2adc05e88210ebd 0xe74056887b09a2 0xee1c38538802b 0x21cc09a887f01b5) (w 0x11ec359406d80c6 0x1b5c03680fb01fe 0x1b6c2dc82230a96 0x1a4a036c2350012)) (q (w 0x152c0fd406f82fa 0x20600486db00d6 0x1b4383816f1035 0x8d436d80810a92) (w 0x832036c4630676 0x3c0368185029a 0x2411a86db00d6 0x28a2036c4630676)))) (q (q (q (w 0xcec0078707044a 0x1b6c0368231046a 0x193420580f880db 0x8d4004806d0202) (w 0x22c26181a680db 0x20400a86d081d3 0x5619d82350012 0x152c38680450f51)) (q (w 0x541188707015a 0x3a436e86db0012 0xcec007823500da 0x20621d8a7680db) (w 0x3a61258115040d 0x209c20784170c2d 0x3a451480ad0496 0x92c2b180810f52))) (q (q (w 0x2400a8a29015a 0x8d41f6806d034a 0x1f342a586d6802b 0xfb405680090db6) (w 0x8d428783ec80db 0xc6c021836c8103 0x152c38681ad056e 0x20438583e7072a)) (q (w 0x1c1438a84f10b4a 0xfb4056806d0462 0x1b6c004806b001e 0x25941e4400f802a) (w 0x1ae0db84b08087 0x1b3a00ac0150dbd 0x9c1aa406d80da 0xb3c214819d0262))))) (q (q (q (q (w 0x1d0428284eb056a 0x1b41c885a70f52 0xa3c1928319066a 0x2b404583a90012) (w 0x8d451489930496 0x542d283ed001e 0xf40ec40098db6 0x5603988e0801f)) (q (w 0xc4a013c0cb0509 0x58201ec2e500aa 0x7fc32785cb001e 0x13641f2857b0c32) (w 0x28c2be400f8012 0x20a43d6864d0352 0x454329406d9412 0xc4c4b3832d05c6))) (q (q (w 0x119c2358415081a 0x18c00484d9062a 0x304153408180da 0x434384408b8006) (w 0x15402e869081d3 0x130c39840f381ba 0x1db434582068263 0x12b417c84ae829b)) (q (w 0x3a6074873c82df 0x4c2045c08b0245 0x154c3ae41778aa6 0xc420c2c3b90c56) (w 0x676139865f0d5a 0x10a0d2c89f0405 0x8f424b404381a2 0x155444040d18582)))) (q (q (q (w 0x26ba0d3c0490eca 0x58c0ff81fd026e 0xc3c46a843b1566 0x28c031800909b2) (w 0x190c34e41378ac6 0x6a655080e70686 0x2a4031800f034e 0x3e09b85630146)) (q (w 0x62453a8a150069 0x87c007811704ee 0x18c00484d9026e 0x2202007c0a30152) (w 0x199442285ef03ae 0x13340c38a8500e6 0xd6004847905c2 0x15141f289b50785))) (w 0xbec5618a31033a 0xd432f832d0152 0x13340c38a8500e6 0x1ce00489ef05c2)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,220453289377796),(4,983093),(5,4362502177),(6,21104030036372685446239567487525290016),(7,172884213652314369107157557236583876599829),(8,66527433515093),(10,1002769819828085233265911865414),(11,64987585124560023427915816),(12,17114521721),(13,123703179010133),(15,1026874047126208553),(16,255046176606008900353307754500),(17,1144053406526021704),(18,68725852823612),(19,127008022994984),(20,70126147101307335890804776),(21,4686031507602916499503),(22,314474553005990655443782287404),(24,36573806527532011868184583),(25,4764893191),(26,38388006922701498959175700),(27,722987208043732520057752944644),(29,314468205850118612482676523040),(30,468430991464669191),(31,633901772789241148368143065141),(32,15638011944),(33,2109618213084866758569318961815556),(34,105561505374261),(35,9445872494655468601384),(36,288265014660677676),(37,9408879935014238224577),(38,1139534415548571793),(40,53327790481415),(43,4464575976734726627335),(48,22064704196075980773801993),(51,17114497145),(52,110510717607976),(53,4095645615356193062959),(54,37782510923160764675334176),(55,2576175524320841905651567187623942),(56,4686035998007196393489),(57,314474552710811219568875872309),(58,38388006882156456922431532),(59,123703178887232),(60,53331213058065),(61,4612235524109293625421),(62,139103322161273),(63,81922609545268),(64,309515841008832474667389722665),(65,31133160611323677587709973),(66,468430992672219143),(68,3763397025106856566790),(69,48522460603633246981027934276956758022),(71,1015895),(72,2576118585728790972419823855157294),(73,37782510923156367098683433),(75,1012721998336620028675806797840),(76,2535558722512368551832727704436744),(82,142934712720450906999474150693726476083220),(83,2109620688964945342841769637093417),(85,53882311630898),(87,14647183209023503106066),(88,257516917532217056534332588038),(89,572010484829167648),(90,69827377725500),(91,4021858611570007154696),(92,38085775548871432930517065),(97,38387453479834795056046100),(98,122060287959187),(99,77077581195012451778035764),(100,38388006868658302826790956),(102,118206560108584),(104,4612154448319676448821),(105,1564844),(113,145691330953243),(114,122407576622641839549333508),(115,13429792686745225437225),(116,1013427572224737344),(117,46733606740021),(118,14905541204447678767136),(119,106110992842804),(120,454903698095988777),(121,22065110055971899555708948),(122,76473118393303623680966832),(123,38387970060725903742582828),(124,38385793088207380925267974),(129,140203236335656),(131,1040450275608436868),(132,38387859348754407243718697),(134,16980385985),(137,463926289976598566),(140,3837377684775725506565),(144,1139536064413335652),(146,37480279454750158468251680),(147,95118829191208),(148,2535571094356827459098052686889001),(149,125905692565544),(150,17114652712),(151,37782621617138756137476149),(152,1013426472713093184),(153,3763590694734844469280),(157,31435871780659586735947780),(159,88859885128368867581952006),(160,37479061875050856176795668),(161,38388006747047918009958420),(162,722987209740900535980469157892),(163,15503515688),(164,443777058048177936718159668127331791470624),(165,21104029991806843995108422639675678761),(166,2028451428307688413322483612155908),(167,1744996),(168,1116998273119723561),(169,9445746393866841956372),(170,572014334193311791),(171,84024181849908702689288210),(173,1013427027637182624),(174,1783494176009527342),(179,69827377619015),(180,572025878662881333),(181,2555883222985489329609869976092716),(182,563009333559468085),(183,272378244514564304672924205096),(184,69827377635407),(185,8560118009300832780328),(186,8560320669634796781608),(187,1139534409105047616),(188,1040432680804614184),(189,12953460776),(190,572025876515356719),(192,8560118007649551155240),(193,3837386693620959092741),(194,9371959368638165622871),(195,572025879065714767),(196,4612231009512804917256),(197,2535489386989430311594503245701140),(198,46732801024005),(201,544992186538917895),(202,4575080794195117850661),(203,127005136961576),(204,59927746158624),(205,563009331411722260),(207,534854476883351222128501760041),(208,1745020),(209,9445746381770670342309),(210,563009331076177940),(211,38388006918185253941395500),(212,2576175533691234645904442595287061),(213,123708011642932),(218,454899300049461268),(221,562979093499682836),(223,140202833707198),(225,534854476883409767271974215721),(227,97926681115943859833446450),(230,141295700901952),(231,563003285439995957),(232,2109529072635923935813531676573704),(235,468430990793498671),(236,802216581217963555740656402436),(237,128108474212392),(238,563003285842649141),(239,309515236361419189571008430121),(241,14430150752),(242,15638257704),(244,69825498669118),(245,12953526312),(246,4685941425711475925000),(248,534854476883333206077973372969),(251,1044962121573064870),(252,269892691774855360397330128900),(260,846777896022474804),(261,1026937268172398633),(268,9371954912317672185909),(269,32946918298147842523758608),(270,12415565864),(271,38388006927186405009727496),(272,127558852591656),(275,4686022491058282971183),(276,802215371738732613350342164484),(277,2535556245424434216754303077720068),(278,37782916828106975730901013),(279,2515276312908716894928926325194772),(283,4095438417333848432646),(285,216057591799814),(287,53332421566486),(296,563017027187785773),(297,37782916828106973918961705),(298,563017030409134125),(299,38388006841629008548241448),(301,106115557072948),(303,38388006891177951707627582),(309,309515235771033296773925142548),(311,4501460462632102674469),(312,140754602909886),(313,30226466282644251840389124),(316,1026944425064693846),(319,1035953272043544681),(320,4612140932571314167849),(323,436899747228942415),(324,37782769240639186508480532),(325,1148544913605656640),(328,1744948),(334,17114652897),(335,4686036000755103023157),(340,123709488177345),(343,4612140935321770827796),(348,563017579560869933),(355,140754602877100),(358,1013427027905683604),(361,8449622216635707891860),(362,14499703845221684592716),(364,572025878663061551),(366,563000535318700052),(375,38085775454292539804655656),(377,2555883222683184024679523463798788),(386,4686035998008270356532),(387,2555858464184223903072915336577042),(388,9408852909568586064073),(395,29140413759493),(398,247613700187312731283102154756),(400,486445391383175204),(403,9664208929),(406,224306412503116),(407,562985691106353184),(408,802215372033894032627111985156),(409,572025879065534511),(414,1876020),(415,1824008432324231172),(418,1751951388109856789),(422,1148524020200898612),(423,468430991934496847),(425,455599717853449881056681992244),(427,77378373754336014173110312),(432,4685941425715100115014),(434,118478567708927282362253318),(435,12349259839),(437,35738087759892),(439,29140413915141),(440,68727664648261),(444,37782953708079925550268453),(446,563003284902903825),(450,562985690569449504),(451,3557064723),(454,140203236270120),(463,1013419875441901632),(469,14429962406),(470,309510702373046261654355296300),(480,47834259382294),(481,2576175536109455283082613892792364),(485,123315045723609250320875537),(490,1153045214095122592),(498,68725651234869),(506,123708011446324),(508,8523224494210546327592),(510,563009882509713444),(514,4686036001855554265096),(515,31435797881075160681095188),(525,35738289020960),(526,12839492372788973043793),(528,125909114552404),(531,46733271146501),(533,3542180230654153236496),(543,17114587340),(546,29017724939481407440912404),(547,436896997912944672),(552,4464566958540355608614),(556,544979540276461609),(558,1148541614803296457),(560,74960780054223979448803410),(572,68723436593172),(574,123708011126856),(578,213861857525859),(580,38388006891177951573426236),(581,572013784035155975),(583,1967626491485306554722645574828038),(590,563017030140936269),(593,30527775292244086690578438),(603,558499136124125248),(604,558499136191234112),(608,9335065933273747873993),(613,255044061059634071797563301929),(616,463918595274473513),(619,127008023109833),(624,3394583760066339667988),(633,15090008645184774283296),(645,122106193817089299280568383),(646,123709421158521),(647,53332153114677),(657,138552692973661),(661,1144053407936053374),(663,3837386689776091471910),(664,22542136016901),(666,77379960255384546129690686),(679,5639163528150468691660254579073030),(682,4095636603756207259692),(695,887255859863134228),(696,3837386693624248025165),(707,4685972948162437439538),(709,13503588686185123004494),(716,12953526324),(717,31435797993673398306627605),(720,463926291520200745),(734,140203236507838),(735,213856219611140),(738,218254266122244),(740,213858904293420),(741,222652312633348),(742,3318039),(743,224851335888900),(745,21762140573662811898560516),(747,3318025),(748,292763115857379348),(753,3252501),(754,3837386691973973352455),(757,3252503),(759,3320765255823988736044),(761,3219739),(762,15101075508),(764,3350817),(767,3252517),(770,4021840609816753848364),(772,3252519),(774,20771662158012111122200733704765407252),(775,3350823),(776,216057927548972),(777,1787960941393371154),(778,217707194990636),(780,222105241501740),(781,224854020571180),(784,257517522770011703888121495556),(785,2662705),(786,3350833),(788,31133160660864922755940356),(790,213861052039244),(796,572025876515348512),(801,1002769818758124531896023425045),(802,14429986868),(806,47831507533831),(807,3318085),(810,3252551),(811,3318087),(814,14757823148216879308818),(815,217709342736460),(816,490925348289355796),(817,224307217989731),(818,572025875709927444),(823,3318097),(825,12349440150),(826,567488191557648428),(827,722987208486467894123423760388),(828,572024229395554336),(829,116556621946973),(830,3318109),(833,4649011904371877331020),(835,3318111),(839,1026930674324283433),(840,18135842856281024290144260),(841,18135842856281025699545094),(842,139103255052384),(848,32946549349750620708782124),(851,4575224926977527496773),(895,571992889958408224),(912,37480242588286357860892692),(944,463924093772251215),(945,46732801212438),(946,69827377741886),(947,35736879530001),(948,68726255427661),(950,46733271195701),(951,463922444504735766),(952,1842020078497988625),(955,1116981226327769152),(956,3542202753600629358668),(958,441397847553171506),(967,2875675),(971,15053106167432971141196),(972,4685968447862754230310),(974,2072660),(976,4685972947612547407904),(982,563003284903239712),(983,572010484829143110),(984,4686036000755103023164),(985,4095636601008770613294),(986,468412297619251205),(987,2454426608217461897916756739112964),(999,572010485164728385),(1000,8412616123095850721344),(1002,9445602264932790042685),(1003,4058752127208035762198),(1005,38387896237737305700835372),(1009,69827377856604),(1013,4575080794195117850668),(1015,53329065574417),(1021,468414496642506790),(1023,68726725247027),(1026,633893310382813228819611688980),(1028,40134926139414),(1032,46732801359908),(1034,12885696545),(1038,8560329672983143260247),(1041,29139205685253),(1044,40134926139412),(1046,454903698095939622),(1048,1040437078246555688),(1049,2039860),(1058,38387490413869084560539692),(1068,896308142047813730),(1070,15101255893),(1073,463918595878494230),(1074,2072790),(1080,544992186539229222),(1083,8523409190730717511816),(1088,69827377872958),(1096,382843355748802580),(1097,31131979875570177766735876),(1099,387322213545590788),(1114,454910296977907753),(1117,140200686092433),(1120,118210855485512),(1124,490938544308133925),(1125,1148544912331448513),(1126,563007134804615245),(1130,69827176046639),(1134,887266306096152584),(1135,3320778767723590647824),(1136,1824027674583752780),(1139,1783495277937418316),(1142,2072676),(1145,2361444477154332344336),(1146,3837283095438514462741),(1148,999917329072070806),(1151,2324523968508660645906),(1152,69825297129531),(1154,40136536653841),(1157,688378080897443153892555792402),(1158,46731995906053),(1166,3837386691975785865248),(1167,69827377872990),(1170,9408974512256620175567),(1177,468429892825489444),(1180,96114288681857373589422126),(1182,544992186538844167),(1184,3837386691975651647561),(1186,807170154911494033511581073480),(1190,468430992672694351),(1192,224853684822022),(1194,563017030878896181),(1195,218257957208073),(1196,17593729712135),(1197,9371981942711529709673),(1200,455600322464023716252833472585),(1202,224855966539780),(1206,9445746397715669524640),(1209,292763115857453076),(1217,544975691784421417),(1218,70126220946839223790018693),(1221,8707908163812835532964),(1224,139103254085719),(1225,563003285440045109),(1228,53330676531260),(1230,51133398310982),(1235,563003284097843253),(1236,88859885128367218314510342),(1240,563017029805056045),(1244,12953518246),(1249,17114456257),(1250,27204004159657838140555282),(1251,572025879535558743),(1253,69825095983126),(1254,423386198426525717),(1256,563003285440184340),(1257,88859885128365020432351272),(1259,572010484829118496),(1260,53330676514864),(1262,3726571094802407170056),(1264,544996034964398118),(1265,544994935452770340),(1268,468430988847120391),(1270,5839044627),(1271,56630687899667),(1273,4058752127208774099017),(1274,2072628),(1275,139103322218702),(1278,6308945939),(1279,3837377666631099293701),(1284,29139809861637),(1287,69826371084375),(1290,38386900045993434027507756),(1291,88859885128365020432375848),(1292,53332622811168),(1293,8412616123098266935360),(1298,2140029502325107515398),(1299,37480279499791652702765088),(1300,8322211925),(1302,454892702778335252),(1303,14227513365),(1305,572004986935435337),(1308,56631157776391),(1314,4095636594410358423596),(1316,53330676531248),(1322,4685936917166730846270),(1325,468414496642506788),(1327,69827377856572),(1330,454896551270432809),(1331,4058752127208505663561),(1338,68723436593188),(1340,572024229798355023),(1345,563005484866117705),(1346,572013783632502857),(1347,50583239565331),(1348,387355199229968388),(1350,123314012683421475182051360),(1352,4464575992130506661895),(1354,3837359658831538552840),(1356,69826370871355),(1358,68726725271643),(1360,68726724976693),(1365,1819524072808636460),(1367,21441953300487),(1370,468430992672546863),(1371,47831507435527),(1372,222656809050118),(1373,69825297096763),(1374,563009333156831302),(1376,15101280465),(1377,15089900570890291265540),(1383,572025877991931983),(1385,11953940565911451246596),(1386,1567320846489067599),(1388,29140346839060),(1391,141304223498304),(1393,1639370194458026028),(1399,12953329760),(1401,69827377356839),(1404,10805051408),(1411,1819489987679658030)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2749552 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x11e0bd85b3008d 0x36a09bc0270d99 0x5c36a419d8c42 0x1b4c00483030342) (w 0x1b4401f86d6802f 0x7dc4fb85510b62 0x217436e81e5028e 0x5e36980170db2)) (q (w 0x2401fc0190dbd 0x2426988ec835b 0x1cf200bc0170dba 0x5a0d8c75d0032) (w 0x15441054017811e 0x5e36e80170aa6 0x297a0dbc9c506f1 0x162a0dec24f09f6))) (q (q (w 0x1b4a0e0c6a511ce 0x5a409bc6d9026e 0xa7c13183aa83c3 0x1cd40a380270e16) (w 0x78600b81e10e86 0x45c0788a75034d 0x2426c8063043e 0x2354579816281e3)) (q (w 0x73c0a541e78ac6 0x87c0b481a707ca 0x2426c806303ce 0x91c3b684208297) (w 0x87c07881a70e82 0x2426c806303ce 0x5441b341cf8296 0x32c0e78293053e)))) (q (q (q (w 0x1cd400b80090aba 0x54600b81e10296 0x1b620f0caef07a9 0x237424f4027804e) (w 0x5d40958507009e 0x1c343e880d082eb 0x127a068c30302ea 0x4ac28382410ade)) (q (w 0xb6c0688a1b0052 0xc0c065819707a6 0x2b40f288310012 0x1c3c42e844d0e0e) (w 0x54400b86d3004e 0xa642e86d0804f 0xcc18840d184ae 0x12544ab84d30946))) (q (q (w 0x81c30a860503ea 0xd0c0be86650406 0x92c05a856312aa 0x943ed412b8012) (w 0x186c33f84190656 0x9942ab873704aa 0x95c0688727053e 0x255405a817d0686)) (q (w 0x5c2b180270496 0x151a012c15108c6 0x39c34b8485068a 0x69c0f9847907ca) (w 0x79c10f856301e2 0x5c00484d900c6 0xa640994027804a 0xd0c132860513ba))))) (q (q (q (q (w 0x92c4aa829f016a 0x18c10f81e7004e 0x5c2b1802509b2 0x11e40d340258012) (w 0x10d41fc40278cca 0x3460f586d50db2 0x1c2c41881e51039 0x34601280d10e1e)) (q (w 0x7940a381a302e5 0x16ec0bd81eb0db2 0x9a068c0d10d9a 0x18c0f38011001e) (w 0x73c231800909b2 0x3e012801701a2 0x1d02068c4790255 0x1ca455582550aae))) (q (q (w 0xd0c14f81690c86 0x158c4aa824b016a 0x4ce12b80d101e3 0x15144e58a330911) (w 0x2aac1978251019e 0xa7c132812b0c86 0x255412580b50686 0x4cc231812b8ac6)) (q (w 0x44095413384ae 0x3c09984d90296 0x3e00b8009004a 0x9638a80190e11) (w 0x2401fc03f0da5 0x6400786de8257 0x1b62099c6d30012 0x3c0a5c6df025a)))) (q (q (q (w 0x5ce08b809882a3 0xc0c366804b0dad 0x20407f83e502e6 0xa2c03184d900da) (w 0xee400486d90dbe 0x5c0a8800f0266 0x20614e86de8097 0x12e007804b0db2)) (q (w 0x1b52036c10100d9 0x12c36c806d0102 0x5c007813302a2 0x1b4c02386dc801f) (w 0xf404540178d9a 0x23843f1837b09f2 0x17fc4408765005a 0x186430a80490b9a))) (q (q (w 0x243328479099a 0x255c0ab80d8805b 0x89c30c86150b9a 0x13341c382050a86) (w 0x7ac155403d8012 0x150c13182030482 0xb428a82271102 0x158c2668af9007a)) (q (w 0x199423c807902f6 0xb60048017001e 0x172c3b282e50029 0x5626686190092) (w 0xdec3d6837111e9 0x75c2188082807b 0xf428a8881123e 0x11e00484cd0ac6)))))) (q (q (q (q (q (w 0xf9420681b7025d 0x12e0f98a751542 0x20c32f8273015d 0x29e40de89b1081a) (w 0xf405180a9015a 0x5400484cd0ac6 0x2b453c80470096 0x158c01e80a30152)) (q (w 0xb400ac009099a 0xb636a800f002e 0x2a7427b8ac10a69 0x1a1c289843d07e6) (w 0x12430c88810eca 0x1f5201ec4630ac6 0x2ad42a1820315de 0xf428a888104c6))) (q (q (w 0x199423c85bb08c6 0xf60bd8009099a 0xf405681e10da1 0xb423186d30b76) (w 0x4ac3668017001e 0x27842c38a48802f 0x187c33b81d30906 0x18543088a250bfe)) (q (w 0x99c524402d8012 0x274016403d82aa 0x3cc44b824303ea 0x1542ec80d7120a) (w 0xf408080dd00ba 0x212016c009099a 0x304000893d028a 0x24266895701b2)))) (q (q (q (w 0xa436a40478bfe 0x19dc09f802100db 0x11c001800503ea 0x18542e685ff0c12) (w 0x5c00784cd0c32 0x1c8403640058012 0x14ec29e85691282 0x145401585930b1e)) (q (w 0x5c007802d099a 0xdac01680050012 0x16369800f002e 0x1024193804d0db9) (w 0x1b5442e86d10762 0x1b4c1018545002e 0xb400282490bb2 0xb2a002c00f002e))) (q (q (w 0x2a540ce87b70c9e 0x266403082651556 0x28c05480ad13b2 0x24266803d0202) (w 0xb940c981d88043 0x185432785cb12ae 0x841218b07005b 0x40405180a9015a)) (q (w 0x8600484cd007a 0x26a4257830b0f41 0x15411d8607027a 0x36a023c009099a) (w 0x8042a180470276 0x92420d89d9031e 0x40405180a90042 0x8600484cd007a))))) (q (q (q (q (w 0x172c023c2e503b1 0x1843db804d8c9e 0xa9401582651556 0x1862030c4cd0542) (w 0xa8a016c4cd005a 0x133401681550056 0x1b4a040c2430012 0x84041c0ad00da)) (q (w 0x160078017000a 0x1406881690105 0x16004803f002e 0x29542a281b30281) (w 0x133421a87af0a5e 0x5e00482e1006a 0x12e2010c9910e8d 0x13340088035002e))) (q (q (w 0x144c24740178012 0x10d42458a670ede 0x2454289ef099a 0x20c03984b88107) (w 0x242668011002e 0xd601a808e802f 0x186004808100c1 0x278c2a2804310c5)) (q (w 0x664152818f0402 0x2a44f780610492 0x1334008808300e6 0x10aa030c00905c2) (w 0x1dbc18883130876 0x18407e80cf01aa 0x2a1400b80350106 0x5e00482e1099a)))) (q (q (q (w 0x16fc327805503b1 0x8da01ac5fb0c02 0x27cc25888630072 0x48c10285430a8a) (w 0xe600482e1099a 0x150c4f982370961 0x741038205049e 0x1334000805d0622)) (q (w 0x76004847905c2 0x15612786610349 0x2e400e80350072 0x133400882e108f2) (w 0x5c047800913de 0xd8c0358306803b 0x218c3eb85410746 0x27bc17084cd0ede))) (q (q (w 0x8ec1b240358012 0x2a401a80bf0086 0x441708017003a 0x3c0028009099a) (w 0x55456c87ea800b 0xdbc52d820703e6 0x20a408084cd022a 0x12943be40178012)) (q (w 0x44400ec0f70fd6 0x7d41c3809d0406 0x7b406c8017112e 0x20a408084cd00c6) (w 0x220200bc2e50012 0x23cc02481630956 0x7b400b84790376 0x40403c84cd00c6))))))) (q (q (q (q (q (q (w 0x80a00bc0091052 0x21447985431576 0xe600484cd00ae 0xe43498abb0fd5) (w 0x44456c8a5a8073 0xe423c807480bb 0x40400b845908d2 0x17406c882900f2)) (q (w 0x24266806303da 0xe62b4843c802f 0x7cc1b78a890039 0xb9434980d90fd6) (w 0x133403181ed00ba 0xe42c7401d8012 0x1a1c3fd84ab0186 0x7458382970536))) (q (q (w 0x20a417282df0d26 0x133403181ed00ba 0x21200ec0170012 0xe634982030a86) (w 0x129c082808702c5 0xfec32885470bf2 0xdbc222877915a6 0x144c0f982331576)) (q (w 0x101c41480f70fd6 0x1740f68039002e 0xce4266806301b2 0x2400e898308b2) (w 0xe0c56a8a8680c3 0x15c3da85c503b2 0x1854327866f0cfa 0x24141b58b070536)))) (q (q (q (w 0x11644c1833900c2 0x5c2038829003a 0x36402e81ed0072 0x7600484cd00c6) (w 0x10f419486051539 0x16442c786870a26 0x91c2b186190092 0x5c01c801d0496)) (q (w 0x18c06c81ed080e 0xfc00484cd00ba 0x5e002800f0012 0x64c0e3862303a9) (w 0x225c0ce837f00ae 0xb454a81f3024a 0x133403181ed1012 0x74200ec0090212))) (q (q (w 0x19742a3402d9126 0x58c25584a90b1a 0x8ec003861f03aa 0x15ac0f980ad05ca) (w 0x2a405181ed005a 0x1e00484cd00c6 0x16fc31281d500ad 0x29940ec86470ca2)) (q (w 0x1c22c84691576 0x7407f802d03e6 0x28c05480ad002a 0x24266806303da) (w 0x1864416804c800f 0x18c00484cd1126 0x5605180a9015a 0x1e00380ad096d))))) (q (q (q (q (w 0x1a742df864f008d 0xf9453280e70d2e 0x540f98007048e 0x7b405180a9015a) (w 0x1e00484cd00c6 0x14fc0ec84ab1271 0x8ec10086510c7e 0x584190819112a2)) (q (w 0x44405b8a5b13d2 0x2a4056800702fe 0x24266806303da 0x10f43c780e0800f) (w 0x266411c851307fe 0x2404132856b1532 0x296a00ec24303e6 0x7400a81110396))) (q (q (w 0x2426681ed000e 0x2401f80a300c6 0x1e002800f002e 0x4421a8073011d) (w 0xd3c26883390996 0x2417084cd08b2 0x108c14781be802b 0x7340c28131100a)) (q (w 0x72404b40178042 0x296c23c86050bf2 0x2af457188c90d3e 0xce40048011002e) (w 0xb74047401780ba 0x101c341899d002e 0x10b4414805d08d2 0xd3c26883390996)))) (q (q (q (w 0x5417084cd08b2 0xbcc02140178012 0x5401a80170152 0x4422c834f0672) (w 0x1400382e109a2 0x16004800f099a 0x2446a8af308a1 0x256406b40078ac6)) (q (w 0x562a1859a801f 0x1ca200bc0e90e69 0x4343a4401d8262 0x860d880170032) (w 0x35c06e800f0a9d 0x1d4400c8736805b 0xe6226896c806b 0x1b3c17a81e50441))) (q (q (w 0x10e00286d90da6 0x7d41c3809d0149 0x11e017818d112e 0x8a026c0230e0d) (w 0x37202bc0090032 0x4040568763008e 0x23c02140478da2 0x15e00280568087)) (q (w 0x1b3202ec0050d9d 0x8a420e405780ae 0x16242388a1908de 0x198c52485470ad2) (w 0xe1c04e8a2d02b2 0x37401780f903ea 0x193c2798a0901ae 0x28bc08080ed0cfa)))))) (q (q (q (q (q (w 0x10c02b8553000a 0x3d4046848080c3 0x138c2d8887713ee 0x1acc1ed839709ae) (w 0x28bc3b382f50daa 0x17402b855300c2 0x10e0d680430db2 0x1b7202ec0230e19)) (q (w 0x10e36e88650086 0x1b4a030c5570e6d 0x19c026405780ae 0x1402b8a290aa6) (w 0x24740a4404d8012 0x7d433b80578906 0x182401680c100b2 0x175c2e686570bfe))) (q (q (w 0x37400786190c2a 0x241b585d901ae 0xee401e8a2f0202 0x14021804d0aa6) (w 0x1341dc8553008e 0x2400c86df000a 0x19c295402d90ca 0xea023c1a1007b)) (q (w 0x23b201dc009099e 0x10c080803b022e 0x11a016c02d009a 0xb60168009035a) (w 0xee382810d0e35 0x2b418e80371021 0x2b7c01c870a806f 0x17201cc03b0046)))) (q (q (q (w 0x24263803b8aa2 0xcfc04e8330808f 0x17ec30085bf0c9e 0x164a01bc0ad006e) (w 0xd841ae81950056 0x2ac353856b108a 0xecc2b88547023a 0x2741c38a870406)) (q (w 0x120c00480ad03ea 0x3c0c68037112e 0x3e05680d701ba 0xe62c180390011) (w 0x2b4019803110e1 0x3ec01c40318012 0xee42c18047001e 0x5da007c1e3003a))) (q (q (w 0x5e34a80170036 0x1c2a007c009001e 0x242c1885d0046 0x4e401587988047) (w 0xea015c4cf0a2a 0x8ba01cc0090b06 0x45c516820703e6 0x8c00e80ad0072)) (q (w 0x3c267802b002e 0x84012400f8012 0x2400b83b9001e 0x26a428982ea801f) (w 0xc5c2a1801782de 0x173400180010182 0x184430386190cae 0x2abc258400186d6))))) (q (q (q (q (w 0x172c001c033010a 0x433b854303ea 0xdac30c85c90bf6 0x225c2e980d88003) (w 0x150c0fa811b0006 0x92407e8203040e 0x5a000c0010bb2 0x184430386190cae)) (q (w 0x10f432a86848007 0x15a4256835d128a 0x99c2c785930a76 0x6d400140178a2a) (w 0x3ac00084830062 0x5c3ce80ad0003 0x14016800f0772 0x5c00040038086))) (q (q (w 0x1a543ce801b015a 0xb400780090006 0xda000c0050086 0x35c06e818d005e) (w 0x27dc2404003815a 0xf6c2d8839502a6 0xc07d86d50d9e 0x14016879d015a)) (q (w 0x10c0048001098e 0xe03e86948003 0x601680090002 0x27dc260855104f1) (w 0xee436785b102a6 0x5e03680ad0daa 0x46401883870b95 0x186400b81170906)))) (q (q (q (w 0x1b405680eb12e6 0x2400784cf0056 0xb400080090006 0x1cca000c0050086) (w 0xe00c874910ba 0x2400185530079 0xea403386de8007 0x2401680010006)) (q (w 0x27344eb40018dba 0x242001c43502ce 0x50c00187b303ba 0xb644e38765093a) (w 0x42b18137086a 0x1c92007c00102d2 0x4aa00bc7190032 0xe343664019801e))) (q (q (w 0x7600786d90dbe 0x10fa010c0670e65 0x147c0f28533068e 0xfbc39283b70b7a) (w 0x1b7a011c4f70e3e 0x102401186d90206 0x2a8423c80a107ca 0x157423183b904c6)) (q (w 0xcbc4d381af0cea 0x92c4ec81c50202 0x143c0108005003a 0x4004800f0032) (w 0x660ed898a801f 0x120c10b8859079d 0xf5c13d81eb098e 0x1b4c36686d70196)))))))) (q (q (q (q (q (q (q (w 0x3c36785570012 0xabc306401d800a 0x19ec4e8816d07fa 0x29e451786650da2) (w 0x3c00e80010ac6 0x12a00ec009007e 0xd42638483123a 0x105408784f70032)) (q (w 0xf9453a8aa10146 0x66004802108f2 0x181c17784c700ad 0x6430c86110cae) (w 0xcbc0d78169002e 0x4044c989a713b2 0x4002801d0496 0x2d200bc009001e))) (q (q (w 0x1714196815d081a 0x12740a180a912a2 0x10d40b489fd0eca 0x158c2458a7905b2) (w 0x7620a87968033 0x159420089fd01bd 0xf12011c42f0746 0x9611f84670456)) (q (w 0xae219834f08e1 0x8141de85431351 0x199c1c0801308e2 0x18b4307877112ca) (w 0x37420a840d003a 0xb601580d7017e 0x4c10d87ff0409 0xf2c2e9401380b2)))) (q (q (q (w 0xef40b5801312ca 0xb42378473085e 0x37423c80190056 0x2406b80bd017e) (w 0xb6263814e8027 0x143c00c80210026 0x47c14440138012 0xbe00e85cf029e)) (q (w 0x181c25685170c21 0xb9c3b089d30a82 0x119c51c89fd005e 0x11e428780190042) (w 0xbe00480550026 0x27a018c11f0305 0x174c03281f501c6 0xef41dd80d90062))) (q (q (w 0x19a2018c2e9085e 0x237c1c080230be6 0x5ac018846d119a 0x2402a84790032) (w 0xc64a682868047 0xbc0a784830046 0x3fc28780190042 0xb400480550026)) (q (w 0x2428780190042 0x25444b280508027 0x7454640238152 0x36a011c37d0046) (w 0x2b0c4b285410bca 0x103400e862912a2 0xac05180a9082a 0x237c466814e805b))))) (q (q (q (q (w 0xb42378473085e 0x64010802b0046 0x8e00980090a1e 0x143c00c814f0041) (w 0x8e0048023098e 0x5ac11684f90c51 0xf9405180a9029e 0xae44d8402b8012)) (q (w 0x120c018802a805b 0x94016814f098e 0x2a401180cf047e 0x143c00c80210026) (w 0x5c00280010012 0x1dc36a400f801e 0x4e004800f000a 0x1c6a00bc47d0e0d))) (q (q (w 0x2fc1764023873e 0x10e41d189cb077e 0x190c28540258656 0x158c16986d7053e) (w 0x2d452f83430812 0x1b44015c0a10496 0xb636780090036 0x196433f80250831)) (q (w 0xb41b580550c36 0x297c1a1817d0036 0xb6004824b016a 0x1f6a017c0ad01e1) (w 0x80c50a8545159e 0xa7c132802f00aa 0x297c1a1817d0ac6 0x52c016824b016a)))) (q (q (q (w 0x14000800f0026 0x131c00a80aa805b 0xadc36b84890906 0x92c1f082d3076e) (w 0x5605084090012 0x1d94067832f1555 0x122432184391396 0x2d452f8343030e)) (q (w 0xbe004801b0496 0x17bc21c8a390d21 0x1541038605023e 0xd0c0c3833306d6) (w 0xc612580b514be 0xbe018802f0da9 0x114c19a841f0611 0x1042ab86df124a))) (q (q (w 0x15b405086cf059a 0xc6004801b0042 0x1024367845d0dbd 0x6c010803105ba) (w 0xb401786d50012 0x4009800f000a 0x1b4442e86d2805b 0x1b5401680ad005f)) (q (w 0x5f40a64031801e 0x66c4488207092a 0xbc125842700aa 0x40098031005a) (w 0xb401f800f0daa 0x70c030400f8012 0x4e1f0885d0012 0x4c384810b02b5)))))) (q (q (q (q (q (w 0x4e42e8001001e 0x14009885d0e31 0x81c0be818a8027 0x2b416e841700aa) (w 0xbe368802d8496 0xbc38382a90e4d 0x109c0fc8890805f 0x2b402a820714be)) (q (w 0x2423e80448063 0xbc0188001000a 0x14000800f0026 0x1c5c0168022805f) (w 0x142318013005e 0x4e000800f0012 0x1712011c1690da9 0x2640ae805b00a6))) (q (q (w 0x135400381f1070e 0x1b543f786d7022e 0x8c2ab86d307ae 0x69a016c00908f2) (w 0x6f453a861901ca 0x1cdc08b84d5000e 0x29d4024402f8012 0x10b408b80070eca)) (q (w 0xc606588f90dae 0xbc01881bd0dad 0x28c05480230aae 0x7a43504023805a) (w 0x12453c85a10642 0x1c0de8a75034e 0x77a016c563022e 0x1b44056841300aa)))) (q (q (q (w 0x8c36a8169005a 0x4c0008005001e 0xf0a009c0050d9e 0x29d40d380c909f2) (w 0x70c00381bd033e 0x8e004811709aa 0x1c32016c24b00dd 0x9aa017c55708fa)) (q (w 0x61c00a403180aa 0x5f41a180310056 0xbc12580b512aa 0x6c23185630046) (w 0xb200ac3e10012 0x1222011cab700aa 0x33c2a289cb159e 0x6a4015c0ed0252))) (q (q (w 0x5f41a180230c86 0x5c12580b512aa 0x2400d84630ac6 0x190c0154015802a) (w 0x25540be81a90686 0x5e2b1824b016a 0x3c00980150d9d 0x9a00ac0050002)) (q (w 0x8c36a82d90032 0x185454885c48047 0x1c0de8a75034e 0x1ca42ab8741022e) (w 0x2a40568009002e 0x195401240078146 0xc24e81c10f66 0xb644e384350032))))) (q (q (q (q (w 0x5401180070ac6 0x3c00080050026 0x22003c12b0007 0x841f081c300ee) (w 0x840a780090036 0x29a009c0090036 0x5612982810686 0x400280130d9d)) (q (w 0x4e0018007001e 0x92c00484d50029 0x92c0498740802b 0x400280150aae) (w 0xea40098007001e 0xa0449980a6802b 0x5e00484d5022e 0x208c0b287b70db1))) (q (q (w 0xcd402f80ff1196 0x16ac45d82710d66 0x1b3436a89c30506 0x93c00484d5022e) (w 0x29d436f80170482 0x3c0008117070e 0xea400980070006 0x155c36b8005002a)) (q (w 0x2403382188003 0x1400086ce8013 0xc00380130012 0x20ca001c33d0003) (w 0x40d540058002 0x2600080b0800f 0x183c3d984cd142d 0x111c16c801d081a)))) (q (q (q (w 0x10d44e3849d08de 0x17ac485400f8ac6 0x36c30a80950bc6 0x20a41c286ff0c72) (w 0x4e00080630016 0x138200ac0010be9 0x28a43694017886e 0x7600085988033)) (q (w 0x822011c00104b5 0x44fa40258002 0xae0008290804f 0x184a016c0010c89) (w 0x447f402f8002 0x7e000801e8063 0xd4a019c0010699 0x41fa40358002))) (q (q (w 0xe60008304806f 0x1fa01dc00101dd 0x4005403d8002 0x10e000821c8017) (w 0xd5a022c001024d 0x406340478002 0x12e00081808093 0x1552000c0010199)) (q (w 0x1d944408245049a 0x84397404d8f62 0x14603386da8043 0x9202ac8150165) (w 0xa840228241007a 0x4109867304c6 0x2c065801f0086 0x636a86d30006))))))) (q (q (q (q (q (q (w 0x6000802b0e0d 0xf6541876904bd 0x284237801708e5 0x9c12080250a46) (w 0x98c06982a1008a 0x7c02180cb0426 0xc00580010752 0x26c13783b28003)) (q (w 0x2ae42e280d70742 0x5e0b1815f00a6 0x1b4c36680010da9 0x1b5a000c6d3005a) (w 0x23c000401f8006 0x1c420688de804b 0x19e43e78471001e 0x421a8101093a))) (q (q (w 0x1b6c01286cd0ac6 0x2cc368400f8a9a 0x1c1a012c0010202 0x3c000802500aa) (w 0x12ac0898030801f 0x7a450780ab077e 0x9624184350746 0xb60808a29144d)) (q (w 0x70452289ff0b89 0x962b48a0f004a 0x275c3e78a19005a 0x1bfc32689fd1202) (w 0x10d43ac874f09aa 0x42a980030202 0xb42a98712805b 0x94513402d801e)))) (q (q (q (w 0x1f3c37f89d71432 0x2404080864d13fa 0x484397870709aa 0xee4514802d0dba) (w 0xc000800f086a 0xb641c2800c804b 0x421a8563093a 0x9400786cd0202)) (q (w 0x9c36e400d800a 0x96181803a801f 0x743a581471371 0xfe439640278006) (w 0x258421a8027006a 0x62416a4027803a 0x6e428d80390d46 0x4448f84050e56))) (q (q (w 0x9c34780630eca 0x9400e803b12c2 0x3c36d8003086a 0x1400680010056) (w 0x18c17640018daa 0xe944f680db0782 0x14c2006c64d017a 0x98c01e40098012)) (q (w 0x1a40258672803b 0x10c22680cb018a 0x9600083db0082 0x1b3a013c02b0da1) (w 0x10c0658213003a 0x42318025004e 0x200ec00f003e 0x103c19f40258052))))) (q (q (q (q (w 0xa63b481930786 0xf6c2718985020d 0xf4401488c0805b 0x243430c844d0196) (w 0x9400586390dfe 0x954000830307b6 0x4c38b40258ac6 0x1b3a009c00110ba)) (q (w 0xa541d68171116a 0x98c1d58135002e 0x186430a8029009a 0x2c31c86ff121a) (w 0x7401280130ed2 0x3c2b1801f04aa 0x401686d8801f 0x4e00f800f098e))) (q (q (w 0x10c0a380cb0429 0x3c26a801304fe 0x3e3668003003e 0x118c0078aef006d) (w 0x5e2007c6d30002 0x36c151804f038a 0x98c10a80bb0016 0x4e02181470422)) (q (w 0x3e00780050db5 0xbc2a34017811e 0x285430a83a313fa 0xccc00ec1870bde) (w 0x158c12a848300f6 0x1b6400f800f0c72 0x5e00b800b0026 0x5c00080070d99)))) (q (q (q (w 0x1432003c6db0086 0x3c1dc80010342 0x120c03d801c802f 0x760078563003e) (w 0x196400680090b89 0x193430d86150112 0x2c37f8639003a 0x158c12a80010036)) (q (w 0x5c007801f09aa 0x543664007800e 0x1436d80070002 0xfa003c6df0003) (w 0x19c4ad80098022 0x4250802b0042 0x19a005c6db0006 0x4c00087570056))) (q (q (w 0x4b43a9400d8016 0x4005800d0eb6 0xa0c023400b800a 0x5ec2d580410092) (w 0xb1c0118046801b 0x3e0bd85ab0506 0x82008c7770065 0x1c42009c0010056)) (q (w 0xea4033800b001e 0x1c42007c013000e 0x4c1d48067001a 0x1d3423080070016) (w 0x19c3a28413073a 0xc00980070752 0x19c007873b0032 0x3600380130752)))))) (q (q (w 0x7ac00684630021 0xea4033800b0e22 0x1e00280070026 0x43a884d50011) (w 0x1d6c0018007004e 0x1401580510002 0x0 0x0)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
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
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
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
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2825 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h14 h15 h28 h44 h58 h59 h64 h76 h78 h79 h91 h120 h122 h123 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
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
  have u17 := (R (R Z3941 u14 14) u78 78)
  have u81 := (R (R Z3942 u14 14) u78 78)
  have u33 := (R (R Z3947 u14 14) u78 78)
  have u97 := (R (R Z3948 u14 14) u78 78)
  have u53 := (R (R Z3955 u14 14) u78 78)
  have u117 := (R (R Z3956 u14 14) u78 78)
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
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
  have good : Claims4 f s2749552 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z1310 u28 28) u58 58) u154 154),(R Z2299 u173 173),Z3495⟩,⟨(R u79 Z335 79),Z1588,Z2487,Z3750⟩,⟨(R u12 Z796 12),(R Z1817 u97 97),(R (R Z2777 u53 53) u56 56),Z4048⟩,⟨(R u21 Z1050 21),(R Z2034 u56 56),(R Z3208 u125 125),(R u21 Z1050 21)⟩⟩,⟨⟨(R u65 Z62 65),(R u91 Z1425 91),Z2358,Z3548⟩,⟨Z459,(R (R (R Z1629 u28 28) u64 64) u160 160),Z2594,Z3818⟩,⟨(R Z904 u17 17),Z1868,(R u120 Z2838 120),Z4111⟩,⟨(R u85 Z1106 85),(R u57 Z2074 57),Z3293,(R u85 Z1106 85)⟩⟩,⟨⟨(R u65 Z117 65),Z1500,(R Z2408 u15 15),Z3610⟩,⟨(R (R Z538 u15 15) u27 27),Z1728,(R Z2645 u123 123),Z3910⟩,⟨(R (R Z962 u17 17) u27 27),(R u37 Z1911 37),(R u57 Z2926 57),Z4133⟩,⟨(R u85 Z1168 85),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3318,(R u85 Z1168 85)⟩⟩,⟨⟨(R u12 Z159 12),(R Z1550 u78 78),(R u79 Z2428 79),Z3666⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),Z1773,(R u120 Z2678 120),Z4017⟩,⟨(R (R Z1013 u28 28) u148 148),(R u37 Z1971 37),(R Z3103 u123 123),(R (R Z1013 u28 28) u148 148)⟩,⟨(R u120 Z1218 120),Z2260,Z3413,(R u120 Z1218 120)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R Z1335 u89 89),Z2329,Z3501⟩,⟨(R Z375 u136 136),(R u79 Z1595 79),Z2544,Z3756⟩,⟨(R u79 Z812 79),Z1822,(R u120 Z2793 120),Z4069⟩,⟨(R u85 Z1066 85),Z2044,Z3227,(R u85 Z1066 85)⟩⟩,⟨⟨(R u65 Z68 65),Z1438,(R Z2378 u78 78),Z3555⟩,⟨(R u12 Z473 12),Z1646,Z2610,Z3824⟩,⟨Z921,(R u37 Z1875 37),(R Z2858 u117 117),Z4115⟩,⟨Z1128,Z2117,(R u120 Z3298 120),Z1128⟩⟩,⟨⟨(R u65 Z129 65),Z1511,Z2413,Z3633⟩,⟨(R u79 Z556 79),(R Z1735 u33 33),Z2650,(R (R Z3943 u14 14) u78 78)⟩,⟨Z972,(R u101 Z1934 101),(R u122 (R u121 Z2973 121) 122),Z4140⟩,⟨Z1188,Z2205,Z3323,Z1188⟩⟩,⟨⟨Z177,(R (R Z1574 u15 15) u27 27),Z2444,Z3690⟩,⟨(R (R Z669 u69 69) u78 78),Z1785,Z2683,Z4024⟩,⟨Z1017,(R Z1983 u167 167),(R u57 Z3117 57),Z1017⟩,⟨Z1222,(R Z2271 u76 76),Z3422,Z1222⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R u91 (R Z1389 u89 89) 91) u123 123),Z2340,Z3517⟩,⟨Z403,(R u79 Z1599 79),Z2553,Z3773⟩,⟨Z894,(R (R Z1842 u44 44) u164 164),Z2806,Z4076⟩,⟨(R u21 Z1078 21),(R u120 Z2049 120),(R (R (R Z3234 u59 59) u64 64) u191 191),(R u21 Z1078 21)⟩⟩,⟨⟨(R u1 Z91 1),(R u21 Z1452 21),Z2385,Z3561⟩,⟨(R Z484 u14 14),Z1656,(R (R Z2618 u59 59) u179 179),Z3868⟩,⟨(R Z930 u81 81),(R u101 Z1891 101),(R u120 Z2907 120),Z4122⟩,⟨(R u21 Z1133 21),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u120 Z3304 120),(R u21 Z1133 21)⟩⟩,⟨⟨(R u12 Z146 12),(R Z1521 u14 14),(R u79 Z2417 79),Z3641⟩,⟨(R u12 Z567 12),Z1751,Z2657,(R (R Z3950 u14 14) u78 78)⟩,⟨Z989,(R u101 Z1939 101),(R u122 (R u121 Z2977 121) 122),Z4147⟩,⟨Z1199,(R Z2221 u123 123),Z3328,Z1199⟩⟩,⟨⟨(R Z191 u76 76),(R (R Z1579 u15 15) u27 27),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3696⟩,⟨(R u79 Z772 79),Z1796,(R u120 Z2690 120),Z4032⟩,⟨Z1026,(R u101 Z1997 101),Z3167,Z1026⟩,⟨(R u120 Z1228 120),(R Z2275 u76 76),Z3430,(R u120 Z1228 120)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R u91 (R Z1393 u89 89) 91) u123 123),(R Z2351 u14 14),Z3524⟩,⟨(R u1 Z415 1),Z1614,(R (R Z2563 u58 58) u178 178),Z3811⟩,⟨Z899,Z1853,(R (R Z2827 u53 53) u56 56),Z4104⟩,⟨(R u21 Z1085 21),(R u120 Z2056 120),(R (R Z3260 u123 123) u125 125),(R u21 Z1085 21)⟩⟩,⟨⟨(R u1 Z102 1),(R Z1470 u157 157),Z2394,Z3602⟩,⟨(R (R Z511 u76 76) u78 78),Z1723,Z2639,Z3906⟩,⟨Z943,(R u37 Z1906 37),(R u120 Z2911 120),Z4126⟩,⟨(R u21 Z1144 21),Z2170,(R u120 Z3308 120),(R u21 Z1144 21)⟩⟩,⟨⟨(R u12 Z152 12),Z1530,(R u79 Z2424 79),Z3651⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R Z1763 u97 97),Z2667,(R (R Z3954 u14 14) u78 78)⟩,⟨Z1001,(R u37 Z1960 37),(R u122 (R u121 Z2981 121) 122),Z4165⟩,⟨Z1214,Z2252,Z3359,Z1214⟩⟩,⟨⟨(R (R Z297 u69 69) u78 78),(R u91 Z1584 91),Z2483,Z3745⟩,⟨(R u79 Z776 79),Z1801,Z2770,Z4040⟩,⟨Z1040,Z2020,(R (R (R Z3180 u58 58) u64 64) u190 190),Z1040⟩,⟨(R (R Z1256 u17 17) u27 27),(R u37 Z2284 37),Z3475,(R (R Z1256 u17 17) u27 27)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z1311 u28 28) u58 58) u154 154),(R u101 Z2304 101),Z3496⟩,⟨(R Z349 u69 69),(R u79 Z1589 79),(R u57 Z2490 57),Z3752⟩,⟨Z797,Z1818,(R u120 Z2790 120),Z4049⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R Z2035 u56 56),Z3211,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨(R u65 Z64 65),(R u91 Z1427 91),Z2366,Z3550⟩,⟨(R u12 Z462 12),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2600,Z3820⟩,⟨(R Z906 u17 17),Z1869,(R u120 Z2839 120),Z4112⟩,⟨(R u85 Z1107 85),(R u57 Z2076 57),Z3294,(R u85 Z1107 85)⟩⟩,⟨⟨(R u65 Z118 65),Z1501,Z2409,Z3612⟩,⟨(R u91 (R u79 Z550 79) 91),Z1729,(R (R Z2646 u113 113) u123 123),Z3911⟩,⟨(R u91 Z967 91),(R u37 Z1913 37),(R u57 Z2927 57),Z4134⟩,⟨(R u85 Z1170 85),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3319,(R u85 Z1170 85)⟩⟩,⟨⟨(R u12 Z161 12),Z1553,Z2435,Z3668⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),Z1774,(R u120 Z2679 120),Z4019⟩,⟨(R (R Z1014 u28 28) u148 148),(R u37 Z1972 37),(R u57 Z3106 57),(R (R Z1014 u28 28) u148 148)⟩,⟨Z1219,Z2261,Z3415,Z1219⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u91 Z1372 91),Z2330,Z3503⟩,⟨(R Z376 u136 136),(R u91 (R u79 Z1596 79) 91),Z2547,Z3757⟩,⟨(R u79 Z813 79),Z1825,(R u120 Z2794 120),Z4070⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u120 Z2045 120),Z3231,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨Z87,(R Z1446 u76 76),(R Z2381 u78 78),Z3557⟩,⟨(R u12 Z474 12),Z1653,Z2613,Z3825⟩,⟨Z922,(R u37 Z1879 37),(R u120 Z2889 120),Z4116⟩,⟨Z1129,Z2124,(R u120 Z3299 120),Z1129⟩⟩,⟨⟨(R u65 Z130 65),Z1513,Z2414,Z3635⟩,⟨(R u91 (R u79 Z557 79) 91),(R Z1737 u33 33),Z2651,(R (R Z3944 u14 14) u78 78)⟩,⟨(R u91 Z980 91),(R u101 Z1936 101),(R u122 (R u121 Z2974 121) 122),Z4141⟩,⟨Z1193,(R (R Z2217 u105 105) u123 123),Z3325,Z1193⟩⟩,⟨⟨Z180,(R Z1575 u27 27),Z2450,Z3691⟩,⟨(R u79 Z751 79),(R Z1787 u33 33),(R u120 Z2685 120),Z4025⟩,⟨Z1020,(R u101 Z1986 101),(R u57 Z3118 57),Z1020⟩,⟨(R u120 Z1223 120),(R Z2272 u76 76),Z3425,(R u120 Z1223 120)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R u91 (R Z1390 u89 89) 91) u123 123),Z2341,Z3519⟩,⟨Z404,Z1606,Z2557,Z3774⟩,⟨Z896,(R (R Z1843 u44 44) u164 164),Z2823,Z4077⟩,⟨(R u21 Z1080 21),(R u120 Z2051 120),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u21 Z1080 21)⟩⟩,⟨⟨(R u1 Z92 1),(R u21 Z1456 21),Z2387,Z3598⟩,⟨Z495,Z1657,(R (R Z2619 u59 59) u179 179),(R (R Z3896 u14 14) u78 78)⟩,⟨(R Z934 u81 81),(R u101 Z1895 101),(R u120 Z2908 120),Z4123⟩,⟨(R u21 Z1140 21),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u120 Z3305 120),(R u21 Z1140 21)⟩⟩,⟨⟨(R u12 Z149 12),(R Z1524 u14 14),(R u79 Z2418 79),Z3644⟩,⟨(R u12 Z570 12),Z1752,Z2661,(R (R Z3951 u14 14) u78 78)⟩,⟨Z990,(R u101 Z1940 101),(R u122 (R u121 Z2978 121) 122),Z4151⟩,⟨(R Z1205 u56 56),(R (R Z2222 u105 105) u123 123),Z3351,(R Z1205 u56 56)⟩⟩,⟨⟨(R (R Z272 u5 5) u14 14),(R u91 Z1580 91),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3697⟩,⟨(R u79 Z773 79),Z1797,(R u120 Z2691 120),Z4033⟩,⟨Z1037,Z2009,Z3168,Z1037⟩,⟨(R u57 Z1242 57),Z2276,Z3443,(R u57 Z1242 57)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u91 Z1421 91),(R Z2353 u14 14),Z3525⟩,⟨(R u1 Z420 1),Z1620,(R (R Z2565 u58 58) u178 178),Z3813⟩,⟨Z900,Z1865,(R (R Z2829 u53 53) u56 56),Z4105⟩,⟨(R Z1102 u150 150),(R u120 Z2057 120),(R Z3262 u123 123),(R Z1102 u150 150)⟩⟩,⟨⟨(R u1 Z103 1),(R u85 Z1475 85),Z2399,Z3603⟩,⟨Z512,Z1724,(R (R Z2641 u113 113) u123 123),Z3907⟩,⟨Z946,(R u37 Z1907 37),(R u57 Z2923 57),Z4130⟩,⟨(R Z1154 u151 151),Z2181,(R u120 Z3310 120),(R Z1154 u151 151)⟩⟩,⟨⟨(R u12 Z155 12),Z1537,Z2425,Z3661⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),Z1765,(R Z2670 u56 56),(R (R Z3958 u14 14) u78 78)⟩,⟨Z1002,(R u37 Z1961 37),(R u122 (R u121 Z2982 121) 122),Z4166⟩,⟨(R u120 Z1215 120),Z2254,Z3372,(R u120 Z1215 120)⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),(R u91 (R u79 Z1585 79) 91),Z2484,Z3746⟩,⟨Z777,Z1808,Z2771,Z4041⟩,⟨Z1041,Z2022,(R (R (R Z3181 u58 58) u64 64) u190 190),Z1041⟩,⟨Z1288,(R u37 Z2287 37),Z3488,Z1288⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z1312 u28 28) u58 58) u154 154),(R u101 Z2311 101),Z3498⟩,⟨Z369,(R u91 (R u79 Z1591 79) 91),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3753⟩,⟨(R (R Z801 u14 14) u15 15),Z1819,(R u120 Z2791 120),Z4067⟩,⟨(R u85 Z1060 85),Z2042,Z3225,(R u85 Z1060 85)⟩⟩,⟨⟨(R u65 Z65 65),(R u91 Z1429 91),Z2369,Z3551⟩,⟨(R u12 Z463 12),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2606,Z3821⟩,⟨(R Z908 u17 17),Z1870,(R u120 Z2840 120),Z4113⟩,⟨(R u85 Z1108 85),(R u57 Z2080 57),(R u120 Z3295 120),(R u85 Z1108 85)⟩⟩,⟨⟨(R u65 Z126 65),Z1504,Z2411,Z3613⟩,⟨(R u79 Z551 79),Z1732,Z2647,Z3916⟩,⟨(R u91 Z970 91),(R u37 Z1914 37),(R u57 Z2928 57),Z4138⟩,⟨Z1182,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3321,Z1182⟩⟩,⟨⟨Z164,Z1557,Z2437,Z3670⟩,⟨(R u79 Z656 79),Z1775,(R u120 Z2680 120),Z4022⟩,⟨(R (R Z1015 u28 28) u148 148),(R u37 Z1973 37),(R u57 Z3111 57),(R (R Z1015 u28 28) u148 148)⟩,⟨Z1220,Z2263,Z3417,Z1220⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u91 Z1373 91),Z2332,Z3505⟩,⟨Z396,(R u91 Z1597 91),Z2548,Z3765⟩,⟨Z823,Z1831,(R u120 Z2795 120),Z4071⟩,⟨Z1076,Z2046,(R (R (R Z3232 u59 59) u64 64) u191 191),Z1076⟩⟩,⟨⟨Z88,Z1447,Z2382,Z3559⟩,⟨(R u12 Z475 12),Z1654,(R (R Z2615 u59 59) u179 179),Z3854⟩,⟨Z923,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u120 Z2905 120),Z4117⟩,⟨(R u21 Z1130 21),Z2135,Z3300,(R u21 Z1130 21)⟩⟩,⟨⟨Z139,Z1515,(R u79 Z2415 79),Z3637⟩,⟨(R u91 Z558 91),Z1749,Z2655,(R (R Z3946 u14 14) u78 78)⟩,⟨(R u91 Z982 91),(R u101 Z1937 101),(R u122 (R u121 Z2975 121) 122),Z4145⟩,⟨Z1194,(R (R Z2219 u105 105) u123 123),Z3326,Z1194⟩⟩,⟨⟨Z183,(R (R Z1576 u15 15) u27 27),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3692⟩,⟨(R u79 Z754 79),(R Z1788 u33 33),(R u120 Z2686 120),Z4026⟩,⟨Z1023,(R u101 Z1995 101),Z3158,Z1023⟩,⟨(R u120 Z1226 120),(R Z2273 u76 76),Z3427,(R u120 Z1226 120)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R u91 (R Z1391 u89 89) 91) u123 123),Z2343,Z3521⟩,⟨(R u1 Z408 1),Z1608,Z2560,Z3793⟩,⟨Z897,(R (R Z1844 u44 44) u164 164),Z2824,Z4078⟩,⟨(R u21 Z1081 21),(R u120 Z2054 120),(R (R Z3258 u123 123) u125 125),(R u21 Z1081 21)⟩⟩,⟨⟨(R u1 Z99 1),(R u21 Z1458 21),Z2388,Z3599⟩,⟨Z505,Z1658,Z2627,Z3901⟩,⟨Z936,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u120 Z2909 120),Z4124⟩,⟨(R u21 Z1141 21),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3306,(R u21 Z1141 21)⟩⟩,⟨⟨(R u12 Z150 12),(R Z1525 u14 14),Z2420,Z3645⟩,⟨(R u12 Z576 12),(R Z1759 u97 97),Z2662,(R (R Z3952 u14 14) u78 78)⟩,⟨Z992,Z1957,(R u122 (R u121 Z2979 121) 122),Z4152⟩,⟨(R Z1206 u56 56),Z2250,Z3352,(R Z1206 u56 56)⟩⟩,⟨⟨(R (R Z294 u69 69) u78 78),(R u79 Z1582 79),Z2468,Z3703⟩,⟨(R u79 Z774 79),Z1799,(R u120 Z2692 120),Z4035⟩,⟨Z1038,Z2011,Z3178,Z1038⟩,⟨(R u57 Z1245 57),(R u37 Z2278 37),Z3449,(R u57 Z1245 57)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u91 Z1422 91),(R Z2354 u14 14),Z3545⟩,⟨(R u1 Z421 1),(R (R Z1627 u28 28) u160 160),(R (R Z2567 u58 58) u178 178),Z3816⟩,⟨Z901,Z1866,(R (R Z2830 u53 53) u56 56),Z4106⟩,⟨(R u85 Z1103 85),(R u57 Z2067 57),(R (R Z3263 u123 123) u125 125),(R u85 Z1103 85)⟩⟩,⟨⟨(R u1 Z104 1),(R u85 Z1487 85),(R Z2404 u15 15),Z3604⟩,⟨(R u12 Z516 12),Z1726,(R (R Z2642 u113 113) u123 123),Z3908⟩,⟨(R (R Z957 u17 17) u27 27),(R u37 Z1908 37),(R u57 Z2924 57),Z4131⟩,⟨(R u85 Z1166 85),Z2188,Z3313,(R u85 Z1166 85)⟩⟩,⟨⟨(R u12 Z156 12),Z1539,(R u79 Z2426 79),Z3663⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),Z1770,(R u120 Z2674 120),(R (R Z3959 u14 14) u78 78)⟩,⟨(R (R Z1010 u28 28) u148 148),(R u37 Z1969 37),Z3052,Z4167⟩,⟨Z1216,Z2255,Z3376,Z1216⟩⟩,⟨⟨(R u79 Z331 79),(R u91 Z1586 91),Z2485,Z3747⟩,⟨(R u12 Z794 12),(R Z1813 u97 97),(R (R Z2774 u53 53) u56 56),Z4042⟩,⟨(R u21 Z1044 21),Z2026,(R (R Z3183 u58 58) u190 190),(R u21 Z1044 21)⟩,⟨Z1296,(R u37 Z2290 37),Z3489,Z1296⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R Z2325 u105 105) u125 125),Z3500⟩,⟨Z373,(R u91 Z1592 91),Z2541,Z3755⟩,⟨(R u79 Z811 79),Z1821,(R u120 Z2792 120),Z4068⟩,⟨(R u85 Z1062 85),(R u120 Z2043 120),Z3226,(R u85 Z1062 85)⟩⟩,⟨⟨(R u65 Z67 65),Z1431,(R Z2377 u78 78),Z3553⟩,⟨Z469,Z1635,Z2607,Z3823⟩,⟨Z920,(R u37 Z1873 37),(R u120 Z2841 120),Z4114⟩,⟨(R u85 Z1111 85),(R Z2086 u33 33),Z3296,(R u85 Z1111 85)⟩⟩,⟨⟨(R u65 Z127 65),Z1507,(R u79 Z2412 79),Z3632⟩,⟨(R u91 (R u79 Z555 79) 91),(R Z1734 u33 33),Z2649,Z3917⟩,⟨(R u91 Z971 91),(R u101 Z1932 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4139⟩,⟨Z1187,Z2201,Z3322,Z1187⟩⟩,⟨⟨Z174,Z1562,Z2439,Z3689⟩,⟨(R u79 Z660 79),Z1782,Z2682,Z4023⟩,⟨Z1016,(R u37 Z1974 37),(R u57 Z3112 57),Z1016⟩,⟨(R u120 Z1221 120),Z2266,Z3418,(R u120 Z1221 120)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u91 Z1375 91),Z2335,Z3506⟩,⟨Z401,(R u91 (R u79 Z1598 79) 91),Z2551,Z3769⟩,⟨Z883,(R (R Z1839 u44 44) u164 164),(R Z2804 u117 117),Z4072⟩,⟨(R u21 Z1077 21),Z2048,(R (R (R Z3233 u59 59) u64 64) u191 191),(R u21 Z1077 21)⟩⟩,⟨⟨(R u1 Z90 1),(R u21 Z1449 21),Z2383,Z3560⟩,⟨Z479,Z1655,(R (R Z2616 u59 59) u179 179),Z3866⟩,⟨Z924,(R u101 Z1889 101),(R u120 Z2906 120),Z4121⟩,⟨(R u21 Z1131 21),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u120 Z3301 120),(R u21 Z1131 21)⟩⟩,⟨⟨Z141,Z1518,Z2416,Z3639⟩,⟨(R u12 Z566 12),Z1750,Z2656,(R (R Z3949 u14 14) u78 78)⟩,⟨(R Z985 u81 81),(R u101 Z1938 101),(R u122 (R u121 Z2976 121) 122),Z4146⟩,⟨Z1196,(R (R Z2220 u105 105) u123 123),Z3327,Z1196⟩⟩,⟨⟨Z186,(R (R Z1578 u15 15) u27 27),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3694⟩,⟨(R u79 Z757 79),(R Z1791 u33 33),Z2689,Z4027⟩,⟨Z1024,(R u101 Z1996 101),Z3166,Z1024⟩,⟨(R u120 Z1227 120),(R Z2274 u76 76),Z3428,(R u120 Z1227 120)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R u91 Z1392 91) u123 123),Z2346,Z3522⟩,⟨(R u1 Z414 1),Z1609,(R (R Z2562 u58 58) u178 178),Z3810⟩,⟨Z898,Z1849,Z2825,Z4103⟩,⟨(R u21 Z1083 21),Z2055,(R (R Z3259 u123 123) u125 125),(R u21 Z1083 21)⟩⟩,⟨⟨(R u1 Z101 1),(R u21 Z1464 21),Z2390,Z3601⟩,⟨(R (R Z508 u76 76) u78 78),Z1712,Z2630,Z3903⟩,⟨Z942,Z1905,(R u120 Z2910 120),Z4125⟩,⟨(R u21 Z1142 21),(R Z2165 u105 105),(R u120 Z3307 120),(R u21 Z1142 21)⟩⟩,⟨⟨Z151,Z1527,(R u79 Z2421 79),Z3649⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),(R Z1760 u97 97),Z2663,(R (R Z3953 u14 14) u78 78)⟩,⟨Z995,(R u37 Z1959 37),(R u122 (R u121 Z2980 121) 122),Z4153⟩,⟨Z1213,Z2251,Z3357,Z1213⟩⟩,⟨⟨(R (R Z295 u69 69) u78 78),Z1583,Z2482,Z3742⟩,⟨(R u79 Z775 79),Z1800,Z2753,Z4038⟩,⟨Z1039,Z2016,(R (R (R Z3179 u58 58) u64 64) u190 190),Z1039⟩,⟨(R u57 Z1254 57),(R u37 Z2281 37),Z3470,(R u57 Z1254 57)⟩⟩⟩,⟨⟨⟨(R Z61 u130 130),(R u91 Z1424 91),Z2356,Z3546⟩,⟨(R Z429 u137 137),(R (R (R Z1628 u28 28) u64 64) u160 160),(R Z2590 u113 113),Z3817⟩,⟨Z903,Z1867,(R u120 Z2837 120),Z4107⟩,⟨(R u85 Z1105 85),(R u57 Z2070 57),(R u120 Z3292 120),(R u85 Z1105 85)⟩⟩,⟨⟨(R u65 Z116 65),(R (R Z1496 u89 89) u125 125),(R Z2406 u15 15),Z3608⟩,⟨(R u12 Z521 12),Z1727,(R (R Z2644 u113 113) u123 123),Z3909⟩,⟨(R (R Z960 u17 17) u27 27),(R u37 Z1910 37),(R u57 Z2925 57),Z4132⟩,⟨(R u85 Z1167 85),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3317,(R u85 Z1167 85)⟩⟩,⟨⟨(R u12 Z158 12),Z1541,(R u79 Z2427 79),Z3665⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),Z1771,Z2677,(R (R Z3960 u14 14) u78 78)⟩,⟨(R (R Z1011 u28 28) u148 148),(R u37 Z1970 37),(R u122 Z3094 122),(R (R Z1011 u28 28) u148 148)⟩,⟨(R u120 Z1217 120),Z2257,Z3412,(R u120 Z1217 120)⟩⟩,⟨⟨(R u79 Z334 79),(R u79 Z1587 79),Z2486,Z3749⟩,⟨(R u12 Z795 12),(R Z1814 u97 97),(R (R Z2776 u53 53) u56 56),Z4043⟩,⟨(R u21 Z1046 21),Z2029,(R (R (R Z3184 u58 58) u64 64) u190 190),(R u21 Z1046 21)⟩,⟨Z1305,(R u37 Z2291 37),Z3491,Z1305⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
