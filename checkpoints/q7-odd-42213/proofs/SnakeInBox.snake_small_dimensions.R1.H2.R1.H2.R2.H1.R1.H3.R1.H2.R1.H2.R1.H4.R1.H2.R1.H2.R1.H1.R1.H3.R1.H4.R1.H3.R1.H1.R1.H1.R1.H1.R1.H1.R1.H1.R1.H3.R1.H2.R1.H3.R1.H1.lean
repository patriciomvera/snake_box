import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
private def s2675400 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 193520556818512) (lf 141838207991812) (lf 141838207991812)) (node (lf 10773348923201055662084) (lf 1007667) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 846777897163571364) (lf 3227907) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 7449747535) (lf 3424633) (lf 7449747535) (lf 7449747535))) (node (node (lf 13355786375) (lf 131407143297191) (lf 13355786375) (lf 13355786375)) (node (lf 1384489) (lf 17114783959) (lf 1384489) (lf 1384489)) (node (lf 16845873339) (lf 3359007) (lf 16845873339) (lf 16845873339)) (node (lf 1540278906820018198) (lf 117657945423896) (lf 1540278906820018198) (lf 1540278906820018198))) (node (node (lf 29138736029701) (lf 16980484325) (lf 29138736029701) (lf 29138736029701)) (node (lf 3288703013) (lf 17114816699) (lf 3288703013) (lf 3288703013)) (node (lf 851282596235411612) (lf 3424567) (lf 851282596235411612) (lf 851282596235411612)) (node (lf 6376104027) (lf 125358687682646) (lf 6376104027) (lf 6376104027))) (node (node (lf 1253401) (lf 17114718415) (lf 1253401) (lf 1253401)) (node (lf 1450033) (lf 210015244632158) (lf 1450033) (lf 1450033)) (node (lf 117661570228358) (lf 3359063) (lf 117661570228358) (lf 117661570228358)) (lf 1826911))) (node (node (node (lf 1409359877) (lf 9445746397716005191888) (lf 1409359877) (lf 1409359877)) (node (lf 125906229469349) (lf 2023635) (lf 125906229469349) (lf 125906229469349)) (node (lf 846777897163456660) (lf 3350935) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 8781650092566125265038) (lf 3187075) (lf 8781650092566125265038) (lf 8781650092566125265038))) (node (node (lf 1677795333) (lf 1108012517094375590) (lf 1677795333) (lf 1677795333)) (node (lf 101716705222821) (lf 141303956054201) (lf 101716705222821) (lf 101716705222821)) (node (lf 8389107771) (lf 3309861) (lf 8389107771) (lf 8389107771)) (node (lf 122610110881991) (lf 1277980) (lf 122610110881991) (lf 122610110881991))) (node (node (lf 99516339626131) (lf 16980484269) (lf 99516339626131) (lf 99516339626131)) (node (lf 12684992677) (lf 1711436586065559612) (lf 12684992677) (lf 12684992677)) (node (lf 17047216302) (lf 3375425) (lf 17047216302) (lf 17047216302)) (node (lf 68725987057755) (lf 126459138850916) (lf 68725987057755) (lf 68725987057755))) (node (node (lf 1269787) (lf 131407143362735) (lf 1269787) (lf 1269787)) (node (lf 11879686313) (lf 9445881518900173848766) (lf 11879686313) (lf 11879686313)) (node (lf 1695949) (lf 3277149) (lf 1695949) (lf 1695949)) (lf 69825498701903))) (node (node (node (lf 13221666949) (lf 15504023779) (lf 13221666949) (lf 13221666949)) (node (lf 6912548903) (lf 1859795) (lf 6912548903) (lf 6912548903)) (node (lf 20804059158) (lf 3383707) (lf 20804059158) (lf 20804059158)) (node (lf 6510223377) (lf 3539325) (lf 6510223377) (lf 6510223377))) (node (node (lf 95667176464518) (lf 991335) (lf 95667176464518) (lf 95667176464518)) (node (lf 828759099802157192) (lf 140754200232120) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 8389107757) (lf 3309867) (lf 8389107757) (lf 8389107757)) (node (lf 9076798002144061571222) (lf 1474612) (lf 9076798002144061571222) (lf 9076798002144061571222))) (node (node (lf 204823) (lf 1135037413527748780) (lf 204823) (lf 204823)) (node (lf 3288719375) (lf 1153060609606910140) (lf 3288719375) (lf 3288719375)) (node (lf 2621488) (lf 3522881) (lf 2621488) (lf 2621488)) (node (lf 68725987057693) (lf 139653412798566) (lf 68725987057693) (lf 68725987057693))) (node (node (lf 51129237069845) (lf 17248919729) (lf 51129237069845) (lf 51129237069845)) (node (lf 483379) (lf 17249067257) (lf 483379) (lf 483379)) (node (lf 6241787981) (lf 3490145) (lf 6241787981) (lf 6241787981)) (lf 140202833862875))) (node (node (node (lf 4764852231) (lf 125909249589412) (lf 4764852231) (lf 4764852231)) (node (lf 127005338443943) (lf 17114800375) (lf 127005338443943) (lf 127005338443943)) (node (lf 136901614182553) (lf 3424537) (lf 136901614182553) (lf 136901614182553)) (node (lf 14698602707) (lf 3506559) (lf 14698602707) (lf 14698602707))) (node (node (lf 1220629) (lf 827433) (lf 1220629) (lf 1220629)) (node (lf 1433773) (lf 17114833147) (lf 1433773) (lf 1433773)) (node (lf 139100906021021) (lf 3375413) (lf 139100906021021) (lf 139100906021021)) (node (lf 123709622509721) (lf 1884262) (lf 123709622509721) (lf 123709622509721))) (node (node (lf 188435) (lf 1648378493358686254) (lf 188435) (lf 188435)) (node (lf 12819226791) (lf 2089087) (lf 12819226791) (lf 12819226791)) (node (lf 6912925767) (lf 3244363) (lf 6912925767) (lf 6912925767)) (lf 139103322218701)) (node (node (lf 157236471185422) (lf 1153052362329948336) (lf 157236471185422) (lf 157236471185422)) (node (lf 1482805) (lf 17249050849) (lf 1482805) (lf 1482805)) (node (lf 15906513101) (lf 3211631) (lf 15906513101) (lf 15906513101)) (lf 140202699579599)))) (node (node (node (node (lf 1106053) (lf 193520556802128) (lf 1106053) (lf 1106053)) (node (lf 99517413531813) (lf 679987) (lf 99517413531813) (lf 99517413531813)) (node (lf 846777897163571348) (lf 3252619) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 7449862223) (lf 3449251) (lf 7449862223) (lf 7449862223))) (node (node (lf 13356032135) (lf 1108016365720846534) (lf 13356032135) (lf 13356032135)) (node (lf 26940786663461) (lf 16577781975) (lf 26940786663461) (lf 26940786663461)) (node (lf 16845889723) (lf 3440927) (lf 16845889723) (lf 16845889723)) (node (lf 1540282755446259734) (lf 125354526933016) (lf 1540282755446259734) (lf 1540282755446259734))) (node (node (lf 29139004465157) (lf 15906676941) (lf 29139004465157) (lf 29139004465157)) (node (lf 4094042157) (lf 16846119099) (lf 4094042157) (lf 4094042157)) (node (lf 1135011022429847708) (lf 3506487) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 14967087323) (lf 125359358771296) (lf 14967087323) (lf 14967087323))) (node (node (lf 153933305790484) (lf 17114718383) (lf 153933305790484) (lf 153933305790484)) (node (lf 3288719401) (lf 9445881521099734106334) (lf 3288719401) (lf 3288719401)) (node (lf 126457663250566) (lf 3424599) (lf 126457663250566) (lf 126457663250566)) (lf 69825498701915))) (node (node (node (lf 2483200005) (lf 9445746397716005191840) (lf 2483200005) (lf 2483200005)) (node (lf 125906229502117) (lf 2023603) (lf 125906229502117) (lf 125906229502117)) (node (lf 20804157478) (lf 3449251) (lf 20804157478) (lf 20804157478)) (node (lf 1712209) (lf 3219847) (lf 1712209) (lf 1712209))) (node (node (lf 2751668233) (lf 1108016365720617126) (lf 2751668233) (lf 2751668233)) (node (lf 828759099802173604) (lf 140754200477912) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 4094074925) (lf 3211559) (lf 4094074925) (lf 4094074925)) (node (lf 119311441649815) (lf 1376296) (lf 119311441649815) (lf 119311441649815))) (node (node (lf 99516339658901) (lf 139104127590605) (lf 99516339658901) (lf 99516339658901)) (node (lf 15906349229) (lf 141304224522429) (lf 15906349229) (lf 15906349229)) (node (lf 21475328048) (lf 3408193) (lf 21475328048) (lf 21475328048)) (node (lf 53332555816989) (lf 138553766936676) (lf 53332555816989) (lf 53332555816989))) (node (node (lf 10404369013426366930962) (lf 17248936173) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 1466419) (lf 141304359002361) (lf 1466419) (lf 1466419)) (node (lf 1794253) (lf 3318163) (lf 1794253) (lf 1794253)) (lf 8523620447))) (node (node (node (lf 13221798021) (lf 1876069) (lf 13221798021) (lf 13221798021)) (node (lf 6912532487) (lf 1859763) (lf 6912532487) (lf 6912532487)) (node (lf 101716973658265) (lf 3178773) (lf 101716973658265) (lf 101716973658265)) (node (lf 15101206735) (lf 3359103) (lf 15101206735) (lf 15101206735))) (node (node (lf 26939175854089) (lf 8121016361) (lf 26939175854089) (lf 26939175854089)) (node (lf 385069) (lf 8523849851) (lf 385069) (lf 385069)) (node (lf 8389107741) (lf 3326251) (lf 8389107741) (lf 8389107741)) (node (lf 9076798002144061472918) (lf 1753174) (lf 9076798002144061472918) (lf 9076798002144061472918))) (node (node (lf 5838675991) (lf 1957999) (lf 5838675991) (lf 5838675991)) (node (lf 7449485359) (lf 1153060609606779068) (lf 7449485359) (lf 7449485359)) (node (lf 21475328048) (lf 3547567) (lf 21475328048) (lf 21475328048)) (node (lf 12839492372788972978204) (lf 138555109113976) (lf 12839492372788972978204) (lf 12839492372788972978204))) (node (node (lf 103914654638235) (lf 140753462198480) (lf 103914654638235) (lf 103914654638235)) (node (lf 417811) (lf 17249067233) (lf 417811) (lf 417811)) (node (lf 7315628109) (lf 3514795) (lf 7315628109) (lf 7315628109)) (lf 123710025162959))) (node (node (node (lf 2617434119) (lf 129757741613220) (lf 2617434119) (lf 2617434119)) (node (lf 127004935774343) (lf 16712130791) (lf 127004935774343) (lf 127004935774343)) (node (lf 101716906541208) (lf 3490073) (lf 101716906541208) (lf 101716906541208)) (node (lf 1761367) (lf 3539327) (lf 1761367) (lf 1761367))) (node (node (lf 29138736029715) (lf 991273) (lf 29138736029715) (lf 29138736029715)) (node (lf 1532077) (lf 16980599003) (lf 1532077) (lf 1532077)) (node (lf 103915996946589) (lf 3391797) (lf 103915996946589) (lf 103915996946589)) (node (lf 136903762043033) (lf 2031736) (lf 136903762043033) (lf 136903762043033))) (node (node (lf 188423) (lf 17114718439) (lf 188423) (lf 188423)) (node (lf 11745419407) (lf 1720444884832075870) (lf 11745419407) (lf 11745419407)) (node (lf 127008023109831) (lf 3260747) (lf 127008023109831) (lf 127008023109831)) (lf 139103322218653)) (node (node (lf 123705863905425) (lf 140753461969072) (lf 123705863905425) (lf 123705863905425)) (node (lf 1387141674136125476) (lf 17249018081) (lf 1387141674136125476) (lf 1387141674136125476)) (node (lf 14832738501) (lf 3285391) (lf 14832738501) (lf 14832738501)) (lf 1008928926708973774)))) (node (node (node (node (lf 1204359) (lf 123709890961617) (lf 1204359) (lf 1204359)) (node (lf 125905692598437) (lf 2056439) (lf 125905692598437) (lf 125905692598437)) (node (lf 828761849185206420) (lf 3293443) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 14027448519) (lf 3506553) (lf 14027448519) (lf 14027448519))) (node (node (lf 1122313) (lf 1108016365720846502) (lf 1122313) (lf 1122313)) (node (lf 3288670247) (lf 2039929) (lf 3288670247) (lf 3288670247)) (node (lf 1548349) (lf 3490079) (lf 1548349) (lf 1548349)) (node (lf 12617996332616565440534) (lf 126454038577176) (lf 12617996332616565440534) (lf 12617996332616565440534))) (node (node (lf 10182728842672787832836) (lf 15906676909) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 12685025453) (lf 2072701) (lf 12685025453) (lf 12685025453)) (node (lf 12819316910) (lf 3522871) (lf 12819316910) (lf 12819316910)) (node (lf 9224371956933029675162) (lf 138553498501216) (lf 9224371956933029675162) (lf 9224371956933029675162))) (node (node (lf 153933305790472) (lf 16040714415) (lf 153933305790472) (lf 153933305790472)) (node (lf 11215841098488869093392) (lf 9445881521099734106302) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 5436399625) (lf 3490135) (lf 5436399625) (lf 5436399625)) (lf 69825498701911))) (node (node (node (lf 11074084997) (lf 9445746397716005126304) (lf 11074084997) (lf 11074084997)) (node (lf 810742502202318980) (lf 2056419) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 20804157462) (lf 3514795) (lf 20804157462) (lf 20804157462)) (node (lf 6510223439) (lf 3391869) (lf 6510223439) (lf 6510223439))) (node (node (lf 92919001325703) (lf 9076870067985174806694) (lf 92919001325703) (lf 92919001325703)) (node (lf 828755251310133384) (lf 140754200477880) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 4094074909) (lf 3162411) (lf 4094074909) (lf 4094074909)) (node (lf 9076798002144061571270) (lf 117659019165736) (lf 9076798002144061571270) (lf 9076798002144061571270))) (node (node (lf 99516339626117) (lf 139104127590573) (lf 99516339626117) (lf 99516339626117)) (node (lf 1433647) (lf 139104127525053) (lf 1433647) (lf 1433647)) (node (lf 21475328048) (lf 3440961) (lf 21475328048) (lf 21475328048)) (node (lf 68725987057741) (lf 139653278580836) (lf 68725987057741) (lf 68725987057741))) (node (node (lf 102265051635858) (lf 16040960177) (lf 102265051635858) (lf 102265051635858)) (node (lf 434227) (lf 17249067261) (lf 434227) (lf 434227)) (node (lf 1794255) (lf 3375457) (lf 1794255) (lf 1794255)) (lf 8523604055))) (node (node (node (lf 2617319431) (lf 129757741859012) (lf 2617319431) (lf 2617319431)) (node (lf 10847144907794660253702) (lf 1728691) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 136901614280873) (lf 3375385) (lf 136901614280873) (lf 136901614280873)) (node (lf 15101206733) (lf 3383707) (lf 15101206733) (lf 15101206733))) (node (node (lf 1812127763) (lf 843817) (lf 1812127763) (lf 1812127763)) (node (lf 483373) (lf 8523833435) (lf 483373) (lf 483373)) (node (lf 103916399665309) (lf 3178801) (lf 103916399665309) (lf 103916399665309)) (node (lf 9076798001593970114710) (lf 1835104) (lf 9076798001593970114710) (lf 9076798001593970114710))) (node (node (lf 1677910023) (lf 69826438291535) (lf 1677910023) (lf 1677910023)) (node (lf 11879702695) (lf 1139548160517701820) (lf 11879702695) (lf 11879702695)) (node (lf 13691822212) (lf 3162443) (lf 13691822212) (lf 13691822212)) (lf 139103322218715)) (node (node (lf 157236471218198) (lf 140753462198448) (lf 157236471218198) (lf 157236471218198)) (node (lf 12550840499) (lf 17249050873) (lf 12550840499) (lf 12550840499)) (node (lf 14027432133) (lf 3539297) (lf 14027432133) (lf 14027432133)) (lf 140202833862863))) (node (node (node (lf 10134560903) (lf 1892455) (lf 10134560903) (lf 10134560903)) (node (lf 95668787273862) (lf 16712130775) (lf 95668787273862) (lf 95668787273862)) (node (lf 12819341499) (lf 3522841) (lf 12819341499) (lf 12819341499)) (node (lf 1540282755446358086) (lf 92369177608216) (lf 1540282755446358086) (lf 1540282755446358086))) (node (node (lf 29139004465171) (lf 1941613) (lf 29139004465171) (lf 29139004465171)) (node (lf 1532079) (lf 16980598971) (lf 1532079) (lf 1532079)) (node (lf 139100905971885) (lf 3522869) (lf 139100905971885) (lf 139100905971885)) (node (lf 136904298930329) (lf 2064508) (lf 136904298930329) (lf 136904298930329))) (node (node (lf 712727) (lf 16040911055) (lf 712727) (lf 712727)) (node (lf 16040452263) (lf 210015244730478) (lf 16040452263) (lf 16040452263)) (node (lf 118211393151111) (lf 3293515) (lf 118211393151111) (lf 118211393151111)) (lf 139103053652125)) (node (node (lf 1351717) (lf 140753327751344) (lf 1351717) (lf 1351717)) (node (lf 1387141674136125460) (lf 3162371) (lf 1387141674136125460) (lf 1387141674136125460)) (node (lf 15906480325) (lf 3375481) (lf 15906480325) (lf 15906480325)) (lf 1843297)))) (node (node (node (node (lf 9798992004) (lf 123709622460577) (lf 9798992004) (lf 9798992004)) (node (lf 99517145063557) (lf 2023651) (lf 99517145063557) (lf 99517145063557)) (node (lf 846776247694688404) (lf 3326211) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 14966972615) (lf 3539321) (lf 14966972615) (lf 14966972615))) (node (node (lf 1677795335) (lf 1071983720075411622) (lf 1677795335) (lf 1677795335)) (node (lf 101716705222823) (lf 3080313) (lf 101716705222823) (lf 101716705222823)) (node (lf 4094124085) (lf 3522847) (lf 4094124085) (lf 4094124085)) (node (lf 119311441748167) (lf 138548666662936) (lf 119311441748167) (lf 119311441748167))) (node (node (lf 99516071190675) (lf 16980484301) (lf 99516071190675) (lf 99516071190675)) (node (lf 15906250925) (lf 1711436586065690684) (lf 15906250925) (lf 15906250925)) (node (lf 17047216314) (lf 3350935) (lf 17047216314) (lf 17047216314)) (node (lf 1810525) (lf 139653010145376) (lf 1810525) (lf 1810525))) (node (node (lf 153933305774088) (lf 140203773452495) (lf 153933305774088) (lf 153933305774088)) (node (lf 11879702697) (lf 9445881521099733975230) (lf 11879702697) (lf 11879702697)) (node (lf 181425459019852) (lf 3178845) (lf 181425459019852) (lf 181425459019852)) (lf 6510338135))) (node (node (node (lf 13221568645) (lf 9445746397715736690848) (lf 13221568645) (lf 13221568645)) (node (lf 1368103) (lf 2056371) (lf 1368103) (lf 1368103)) (node (lf 170427658059798) (lf 3547567) (lf 170427658059798) (lf 170427658059798)) (node (lf 6510223437) (lf 3416479) (lf 6510223437) (lf 6510223437))) (node (node (lf 92919001325701) (lf 843877) (lf 92919001325701) (lf 92919001325701)) (node (lf 828759099802173576) (lf 136905708208312) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 8389107765) (lf 3195179) (lf 8389107765) (lf 8389107765)) (node (lf 8191327264458147414166) (lf 123156577386536) (lf 8191327264458147414166) (lf 8191327264458147414166))) (node (node (lf 1677910035) (lf 139104127393965) (lf 1677910035) (lf 1677910035)) (node (lf 3288719399) (lf 1153060609606910172) (lf 3288719399) (lf 3288719399)) (node (lf 2621500) (lf 3506497) (lf 2621500) (lf 2621500)) (node (lf 53332555702301) (lf 138553901154406) (lf 53332555702301) (lf 53332555702301))) (node (node (lf 1286173) (lf 17248936113) (lf 1286173) (lf 1286173)) (node (lf 3959857203) (lf 141304359002337) (lf 3959857203) (lf 3959857203)) (node (lf 14631420108) (lf 3408225) (lf 14631420108) (lf 14631420108)) (lf 123710025195735))) (node (node (node (lf 1543626759) (lf 129757741858980) (lf 1543626759) (lf 1543626759)) (node (lf 96218610196615) (lf 1126035161941164210) (lf 96218610196615) (lf 96218610196615)) (node (lf 136901614280857) (lf 3408153) (lf 136901614280857) (lf 136901614280857)) (node (lf 15101206673) (lf 3441023) (lf 15101206673) (lf 15101206673))) (node (node (lf 10403111059) (lf 991333) (lf 10403111059) (lf 10403111059)) (node (lf 163831125229612) (lf 8523833403) (lf 163831125229612) (lf 163831125229612)) (node (lf 139100906021045) (lf 3244337) (lf 139100906021045) (lf 139100906021045)) (node (lf 136904298930391) (lf 1867876) (lf 136904298930391) (lf 136904298930391))) (node (node (lf 5838675991) (lf 69826438291503) (lf 5838675991) (lf 5838675991)) (node (lf 12819243183) (lf 1153060608667254972) (lf 12819243183) (lf 12819243183)) (node (lf 1630279) (lf 3195211) (lf 1630279) (lf 1630279)) (lf 139103053766813)) (node (node (lf 157236471218190) (lf 130857723101360) (lf 157236471218190) (lf 157236471218190)) (node (lf 12148170899) (lf 141304224751841) (lf 12148170899) (lf 12148170899)) (node (lf 14832771277) (lf 3309933) (lf 14832771277) (lf 14832771277)) (lf 140202699612375))) (node (node (node (lf 11208302727) (lf 127008828350631) (lf 11208302727) (lf 11208302727)) (node (lf 126455515504774) (lf 17114783975) (lf 126455515504774) (lf 126455515504774)) (node (lf 12685107355) (lf 3326235) (lf 12685107355) (lf 12685107355)) (node (lf 1540282755446358038) (lf 1245208) (lf 1540282755446358038) (lf 1540282755446358038))) (node (node (lf 29139004497941) (lf 1639370194458083372) (lf 29139004497941) (lf 29139004497941)) (node (lf 12483674284) (lf 17114816731) (lf 12483674284) (lf 12483674284)) (node (lf 139100905906333) (lf 3359031) (lf 139100905906333) (lf 139100905906333)) (node (lf 123159866687640) (lf 2080894) (lf 123159866687640) (lf 123159866687640))) (node (node (lf 118207768879239) (lf 16040911023) (lf 118207768879239) (lf 118207768879239)) (node (lf 16040583343) (lf 210015244730462) (lf 16040583343) (lf 16040583343)) (node (lf 127008023044231) (lf 3342667) (lf 127008023044231) (lf 127008023044231)) (lf 1008927827197264028)) (node (node (lf 55528894308389) (lf 1007699) (lf 55528894308389) (lf 55528894308389)) (node (lf 103916265447589) (lf 3187075) (lf 103916265447589) (lf 103916265447589)) (node (lf 15906611405) (lf 3408249) (lf 15906611405) (lf 15906611405)) (lf 193520556818524)))))
set_option maxRecDepth 65536 in
private def p2675400 : Prog := (q (q (q (q (q (q (q (q (w 0x21e02680870211 0xb7a1eac2b305bd 0x79c0d143d784fe 0xf6e1ca836087b3) (w 0xc541eec395067d 0xf861c7838c87bf 0xa04086436f86de 0xe5c1a183e385be)) (q (w 0xd8c1b2830b061a 0xf9e141819e87cb 0x1741f4c0ed0219 0xfb615c82ce87d7) (w 0x6ca1f7c3950725 0x3f20d7c1af0512 0x6ce141812d007e 0xfb21ecc05307b1))) (q (q (w 0xa1416743ed85d6 0xe4c1ca837c850b 0xe3c1a543f1854e 0xd5e1c583568697) (w 0xdb21f9c2b905a5 0x8041fac393072a 0xdc61b9837087ef 0xd2c19d43f9869e)) (q (w 0xb421fec14b07f7 0xe541a443ff8572 0xfce17783f28803 0xb5a201c3dd0691) (w 0xdac1ae44058482 0x101e05b81670662 0xcca204c0f70205 0x672199c0b70612)))) (q (q (q (w 0x12c1d8440b87ae 0xcea207c3a9081b 0x10041c94411871e 0x100608a82ac8727) (w 0xe061a683830701 0x71215ac2b505bd 0x76410444138576 0x105e0eb816e882b)) (q (w 0x67a198c331016d 0x100c0a7419f87ae 0xc4419f810e8833 0x9de1288276821f) (w 0xe7c20dc1170761 0x107e20c810a883b 0x53c1a5c34b0719 0x108617883be871b))) (q (q (w 0xaaa161c2c3052d 0xd5c1bc442385ea 0x102a12cc25902ce 0xc2c186839706ca) (w 0x79408583410686 0xc3617882aa8617 0xe5c1a0c38306c5 0xa0414182df033a)) (q (w 0xb8a185c1e50616 0x4f405f43578572 0xdbc164413d826e 0xdbe07680fa86c7) (w 0x85a1bcc1e50339 0x3b4085440b8496 0x4e409f80be884b 0x4fe0ee84168273))))) (q (q (q (q (w 0x8040eec3f505bd 0xc2418343f583d6 0x85c13880b0860f 0xd92138c1150112) (w 0xd961a1830986e6 0x102220bc36d03fd 0x21c00384098092 0xd841888416810f)) (q (w 0x93c05f419d833a 0xb4c15d82bd02de 0x93e09f813905ae 0xd860ff83f9029d) (w 0xb221fcc1a90555 0xfec0a7438d871a 0x6fa20bc0fd07f7 0xd8c0ff44278336))) (q (q (w 0x9ec063827286c7 0xb0406c8144818f 0x5840c382e305d2 0xfe417444298046) (w 0x48c1fc82e285d3 0x10a417480d9028a 0x48e1b281a281b3 0x366110829b01b1)) (q (w 0x68e13980c704a1 0x94606a80a70139 0xb1a160c2c1017d 0x4bc20f42e98696) (w 0x61413d434b81da 0xec21fcc16106cb 0x10a604781150696 0x35413d818b07e9)))) (q (q (q (w 0xc721fac2b3013a 0x8c1fa431d861e 0x3641df84290442 0x21fac29b055a) (w 0xb0a180c3030602 0xc3c1a242c38332 0x10a604c80be8607 0x59a19ec30f0679)) (q (w 0x4d405f435986b2 0x2ec0a2413b8276 0x51612082168177 0xcee19d838f062d) (w 0x78416982a90361 0xa3c1018201038e 0x93410b428f852a 0xaa60288110852b))) (q (q (w 0xd14147830f06e9 0x3ac20f810b024a 0x91c0b782bb052e 0xa3e17a82ac81d7) (w 0x62c07542978536 0xa0416f40eb84ea 0x192085c10b061f 0x21a2c11107be)) (q (w 0x21a17ec2ff05fa 0xe0c18c4087822a 0xb9218cc34d05ff 0x3ac13d43838572) (w 0xd940b081ab034e 0x87c1108023011e 0x35414d82ab055a 0x107c09683a881d7)))))) (q (q (q (q (q (w 0x56c1d880ed049e 0x23c08a80a707f2 0xa6c15682210046 0x8c075809d01d6) (w 0xa0c0d040eb85ea 0xefc159838c834f 0x4cc0e883f505e2 0x21a0d5c0eb077a)) (q (w 0xaa2043c0990276 0x19210fc08f067e 0xc4418a824f80a2 0xe7c015821f843e) (w 0x6ac1d480870756 0x4bc16340878046 0xaa6047834a8357 0x3ac1de80870762))) (q (q (w 0xc4617a83bc810f 0x3ea075c0eb0779 0x3aa19fc12f07f6 0x45c15740eb8552) (w 0xa6c0dd83b10553 0x1082075c0eb010e 0xecc0ab808f0616 0x46415640eb81d6)) (q (w 0x21c011829b013a 0x7941ea434b81d6 0xaac0dd83f886cb 0x3ac1a580d50046) (w 0x21e14d8221010e 0x3ae0a884030221 0xefa110c29b0555 0x6f415440d981b2)))) (q (q (q (w 0x21c17d83c68697 0x36606c82f101b2 0x5e613d817904e9 0xab21a2c0510689) (w 0x8a21c7c29b05f6 0x101a1e3c29b0422 0xaba1efc25504ae 0xbec15843f58536)) (q (w 0xfe612082d08563 0x4021fdc28d05c9 0xa4c08244038526 0xc1e18380008527) (w 0xd421c9c39305c1 0xacc164435186a6 0x10ae10882228843 0x542193c353064d))) (q (q (w 0x21a9c2a70702 0xcb405b4001860a 0x2de19780b6860b 0x59a196c35502cd) (w 0xd740b3432f86b6 0x59e1af816686ab 0xc6a190c3950641 0xdcc192431b86e6)) (q (w 0xc161c48304864b 0x2da196c3890659 0xdec19740b78716 0x61b58000865f) (w 0xc7a1aac36b06a9 0x174086431f868e 0xe6c181810c868f 0x3d4122814286b7))))) (q (q (q (q (w 0xa4c0848105042e 0xe040a741438112 0xd7e11b83cc86bb 0x8221b5c237076d) (w 0x8dc1e542098326 0xdee1c082a686e7 0xc021c0c2b905cd 0x78c15a4389809e)) (q (w 0x13c079810c856b 0x3ce0f181fe809f 0x4321c0c2a10701 0x72c07942838506) (w 0x72e0f582e081e7 0xe220bfc17f05a5 0xfbc1f1438980aa 0xdd41b683030717))) (q (q (w 0xe5606982e086eb 0xe021e5c2ed06ad 0x33c088438185da 0xc061808336879b) (w 0xd6219bc25b04f5 0x9841ab43e3831a 0x10be12d8224885b 0x10c61a483ef05bd)) (q (w 0x53a219c351029d 0xc6403344318862 0x10d61f782e08633 0x1e21c9c39302a1) (w 0xf741c54437864a 0x10e612f822a8717 0x96c171828d0449 0xa34111443b85e2)))) (q (q (q (w 0x10ec12d808705c6 0x4cc1c6443b85e2 0xba40a7438d83a2 0x7a40f1835885d3) (w 0xd3417f824e86b3 0xd14052815105ff 0xfbc08540a58056 0x6d414882288217)) (q (w 0xe36159838c869b 0x10f61a483dd0219 0x8a411180dd0139 0x37613081a2813b) (w 0x432114c2990619 0x364112430d80a2 0xa6416c822301b3 0x6460c88200887f))) (q (q (w 0x51e0a380bd0291 0x85a0a4c241059d 0xab2122c2450116 0x21c11244418536) (w 0x79c10040878446 0x111610882168887 0x852223c2f10559 0x7740ff44498422)) (q (w 0xa6c108808683bb 0x904142828e8897 0x113602b81a0850b 0xa9c227c3dd06f9) (w 0x3b407e4451821a 0x11561be82a688a7 0x115e08980890211 0x116614f825b05c5))))))) (q (q (q (q (q (q (w 0x7fa22dc12f029d 0x53a22ec05106ea 0x3b4097843d887a 0xac60de82b088bf) (w 0x108a0aec15d035d 0xbec1554423853a 0x85a230c29d036e 0xb46168846381fe)) (q (w 0x1142185c0910615 0x1cc16942818502 0xacc1f882de88a3 0x54e1bd815287e3) (w 0x57213cc0d704f1 0x84410c415d80be 0x104e0f7841286f7 0xb82232c05707d1))) (q (q (w 0x98413d446787ee 0x6c60cc81b088d3 0x3720fac1f50859 0x37617981690326) (w 0x10b604c80e7015d 0x11ae12d829f0455 0x85406480130119 0x1014167828d042e)) (q (w 0x104a046c2f50482 0x432064c1d50332 0xf7402b819987ce 0x47405f441387b6) (w 0x32e16982cf0196 0x11b60e8813306c5 0x1112237c1eb03fd 0x22c14a44718482)))) (q (q (q (w 0xa560be81548117 0x10fa21cc0990871 0x5c40e9443f84b6 0xacc1c882c883a7) (w 0x4e00981548593 0x11ce123819504f9 0x1ee03d8197041d 0x10ea0cbc29f088d)) (q (w 0xa6c043420f853e 0xa1617a8284810f 0x89e11382870455 0xb5a115c299088d) (w 0x5ec009417d82fa 0xa1410a82170877 0xc0407244478482 0x6860ac81a08603))) (q (q (w 0x11d602e81ed033d 0x7fa140c28105b9 0xe7a23bc20102e2 0x105a23cc3b30376) (w 0xda2187c1eb061e 0xc1a197c1d3065e 0xf403a8077002e 0xd9c0e9804300e2)) (q (w 0x11dc0c08167065a 0xd2419081ff0402 0xcc200bc34f06e2 0x5c0a7403d8002) (w 0xb841ea82b5061e 0x10cc1cd401783d6 0xca200bc0170087 0xf42000c0810002))))) (q (q (q (q (w 0x9f2038c2990536 0x5ec0be40818482 0x2bc00680aa82fb 0x74e01f83a8801b) (w 0x20ffc429044d 0x607d80fd0016 0x89a07ec02102c1 0xc0c085430782ae)) (q (w 0x1132085c38706fa 0xe1c18180570506 0x542187c37d07b6 0x3840a9432181c2) (w 0xca620c846482a7 0x3ea196c3e706b5 0x95416d433180fe 0x2dc19542db83d2))) (q (q (w 0x23c0884095812a 0x6060c08406816f 0x6660f3805d0331 0x28e0a680a30849) (w 0x10ba15bc2b705bd 0x532195c29f0422 0x3ee07d80010182 0x18a1adc08906f5)) (q (w 0x39c006436780a6 0xda612f8224801b 0x85a1bdc2f90291 0x4ec0844407852a) (w 0x4414a404b8096 0x41410cc219042e 0x2fa145c2870516 0x40c08480f50106)))) (q (q (q (w 0x78422c41038276 0x70e0e181de8213 0x3ea0efc253044d 0x27a07dc351067a) (w 0xc640a7409f81aa 0x77e0ab81de852b 0x7660ea81d902dd 0x9a605f826902dd)) (q (w 0x61e0c381850419 0x55e0ab808f078d 0x9ca106c249017d 0x23c0ef424984ca) (w 0x9960ac830a83bf 0x4a185c1db07e5 0xa3410a821702fa 0xc6612082f507f2))) (q (q (w 0x7d20a0c11d0281 0xbe423941f585de 0xd36151834c85df 0x111a1e3c117052d) (w 0xb42143c28f050e 0xaf410642d18482 0x83609c82d305ae 0xc520bfc17f07fd)) (q (w 0x104c1a4410f821e 0xbd411042d782a2 0x42c0ef82e087e7 0xfbc1ed81e506f2) (w 0x8c41e4410b86fa 0xde611b83c283bf 0x7fa0efc23703bd 0x2f412f842d01fa)))))) (q (q (q (q (q (w 0x3f614682d2817b 0x2d605a81270001 0xea206bc0d7017d 0xc1c18741db83b6) (w 0xfbc14082a704a6 0x15c1ee80b700ae 0xc541ee8346816f 0xec40ffc0ed06ce)) (q (w 0xfbc1eb810a8503 0xe7a085c1e506fa 0xe6c23a42818502 0xfa41a183030612) (w 0x7ea183c3b100ae 0xca20fdc16902d6 0x802185c30b024a 0xdc403283d902ca))) (q (q (w 0xfac1a1831b0612 0x14c18583b503ce 0xfc18383bf0752 0x5961d880538502) (w 0x11617e83130089 0x11dc10080f307c5 0x42e08582a681e7 0x11520b2c165073d)) (q (w 0x7b402e82818716 0xcc217ec3bb077e 0xbdc110430787fa 0x5941da82fd037a) (w 0x18c19d845282cb 0x174091834685ef 0xf6c0cc412381da 0x2e405d419987ba)))) (q (q (q (w 0xbf614683f88177 0x118a0f8c1f108b1 0xa14202808d051a 0x80a142c2410292) (w 0x67a0e7c18f039e 0x67e02e83e5065a 0x2d2184c19906d9 0xc1419a40b581de)) (q (w 0xc2422140e581ca 0x67e0f6819e81df 0xe4a182c25d0855 0x8bc1db430984a6) (w 0x47c039806c8617 0x1ce1698037806e 0x1b40d7800502c5 0x16169811f006e))) (q (q (w 0x32201bc2370781 0x75415d820b08a2 0xa8c03981b080db 0x82c15d816d000a) (w 0x1603680c903aa 0x75415d837b06d5 0xe641eb81a480db 0x1d419183250682)) (q (w 0x1a40f6805d02b2 0xa6c0e283bf0772 0xeec15582890532 0xaec002806d0766) (w 0xa44116400583aa 0x12034c2a3035a 0x24031400583de 0xa6c215400980ca))))) (q (q (q (q (w 0x1ce0e4816680db 0xd4c153844f0799 0x3c400a803c80eb 0x434088800900ca) (w 0xc0c027831d00ea 0x882004c2a7070e 0x4bc00b401585f6 0x79c0e88360807b)) (q (w 0x32611a83b880eb 0x10441ed81b30341 0xfc0318317062a 0x47e05283ac81e3) (w 0x1fe076807f067d 0xaa20b1c18702c1 0x8d41e841678376 0x6860ad8304830f))) (q (q (w 0x9c049810f00c9 0x1c406c806c804f 0xfc20b40718422 0xbcc19b403f81da) (w 0x560de80148127 0x21a06cc1bb0235 0x58a043c29907f6 0x84403682250046)) (q (w 0x8c128406d8536 0x682087c223044a 0x14414041638546 0x6960f582008343) (w 0xf2a0d0c1eb0341 0x6b613081f90542 0xd5a079c35901e5 0xae417380cb01be)))) (q (q (q (w 0x47406280d68197 0x5a40c28276818b 0x2f60738439017a 0x96206bc1330751) (w 0xb7406981830382 0xe1c1a8814d05be 0x6ac0b9837d07de 0xf8409784210566)) (q (w 0x10ec23840d386fe 0x4ea06fc2410892 0x115c0a182250132 0x84404482190516) (w 0xa740b3411d8226 0x1c610e80708277 0xcba0a1c2f10441 0x4cc03a414d82e2))) (q (q (w 0x9e02a802680eb 0x7c202ac231079d 0x22099c2f3057e 0x35411240098262) (w 0x35614f828d0582 0x101a0b3c1930311 0x5a6108835b0112 0x85c007826d0161)) (q (w 0xd6c0448169023a 0xfd208ec1130422 0x7cc1044171822a 0xd44051418582de) (w 0x58404e40a38606 0xbc412d8086813b 0xf6c0d3810c810f 0x7ac0ee416187ba)))))))) (q (q (q (q (q (q (q (w 0xfc20d3c2b30313 0x14400441ab83ca 0x30c0c04009829e 0xad415b84770402) (w 0xdc40a781cb072a 0xdf41c2835107de 0x22061c353070e 0x26153838706a2)) (q (w 0x9120c0c2b305d1 0xbe420a41af8422 0x16402d80448363 0xcfc20b843d0016) (w 0x28c1b7400b81da 0x96c0384045867a 0x16e181828280b3 0xefa038c1d10751))) (q (q (w 0x37c14240a388de 0x43e087827a8367 0x3e408d41bd840e 0x4c60988332838b) (w 0x5a0e5c239076d 0x56c11341d5824a 0xbd40d941dd84ba 0x3f404c836883db)) (q (w 0xd6c007827081fb 0x84414d840102d2 0x4bc03a800a801f 0xa6c17884010762) (w 0x1d608c839e8017 0xd920b4c47907ea 0x4bc17d83b50086 0x10e03a844102d2)))) (q (q (q (w 0x10c0b4c197077d 0x97c05e404380ea 0x103c1d481030172 0xefc15981e508da) (w 0x66c16280750016 0xd2c1da817108f2 0xa6c02183b1073e 0xec4162839f023a)) (q (w 0xa5c1de400b8086 0xe3a005c0750016 0x8140364043822a 0x1104108829b021e) (w 0xc1c11f406d8442 0x9641bb80b301c6 0x7040b9818306aa 0x108416383d505ba))) (q (q (w 0xacc02283910736 0xed203ac12f01da 0xefa00ac39f002a 0x62c0d140b9833e) (w 0x96c10781fb01de 0x5416281fd05e2 0x84c1d080b90742 0x84421f80b8817b)) (q (w 0x2e61d080bd0746 0x5a205ec03d0761 0x117c1d88117033e 0x11e4071c0b900ba) (w 0x3be05c829b0552 0x87421f8075077d 0xf0410880ef0762 0x1d600580e3075a))))) (q (q (q (q (w 0x3be14d84790551 0x2e4077807f0761 0x38c00583ad00ea 0x1fe09d83b080eb) (w 0x4ec00582390739 0x3640cb40b980ea 0x36603a800b0286 0x4bc06c8017077d)) (q (w 0x5e00a80b90762 0x1d400a813b0179 0x6ec1d140b9873e 0x2e41df80590286) (w 0xb4200bc075002e 0xe9c220811b0422 0x9a202cc00b002e 0x112c02c82bb057a))) (q (q (w 0x110408d808b002a 0x84400b83a70016 0x112407f817c80b3 0x46c02c824b0816) (w 0x5c1d3800b0882 0xe8c1d382f50422 0x112c1db4059802e 0x23203ac01504ba)) (q (w 0x92c224817b078e 0x5c00583bd02de 0x1d61db807500b2 0xef40aa82410891) (w 0x2c14d809d0006 0x1d40b5816d002e 0x1122001c3b70422 0x88413582170026)))) (q (q (q (w 0x84422580030376 0x16403a816b076e 0xbac0654003802a 0xeac11c8002802b) (w 0x57c11340038016 0xc05283aa8017 0x1661d88171002f 0x1d61cd831d049d)) (q (w 0xd0408881570899 0xb741cd83970606 0xe6a045c00300ae 0x15c16e808b00b6) (w 0x94c15983b30006 0x16e108843f077e 0x84414d81bd00d9 0x6cc1de805b05f6))) (q (q (w 0xec41c782fb022a 0x1640018061037e 0xa6c10f822480b7 0x3c1d7802b0422) (w 0xc02c81b70762 0xacc03a82dc80db 0x1b4129843f077e 0xebc0158211077a)) (q (w 0x1640db83b1001e 0x16c00781ed0006 0x10c1d5400f8762 0xec400783b50396) (w 0x99c0fc8356801f 0x16e03084268087 0x102409282ff029d 0x340128021000e)))))) (q (q (q (q (q (w 0xa6c04c8439085a 0x5c00183b1022a 0x1c04d800a801b 0xc540f084348017) (w 0x9400e8067069a 0x1c04d815f015e 0x6fc005825304de 0x40c01c804d0092)) (q (w 0x7f402c8061001a 0xec408a829b0802 0x5c04383bf0006 0xbc40a3400b801e) (w 0xa6c1d884010016 0x14407080ea801b 0x11ac0b7808f02f2 0x47c0d481f703f2))) (q (q (w 0x340fe805900b6 0x83c12d82f10006 0x2e0058147001e 0xefc188838d0751) (w 0x454007800b032e 0x5c14d83b10802 0x36096803e8017 0xbd410680fd0235)) (q (w 0xc030829b052e 0xeca007c00b01f2 0x18400580f900a6 0x71c05140178006) (w 0x3409283a9001e 0xed416c80ed083e 0x10941a18371036e 0x7600580170006)))) (q (q (q (w 0xea409f81d5001d 0x6dc1da8003001a 0x7404781dd0016 0x341d4400f802e) (w 0xbac0218003027e 0x5c14d800f077e 0x91c0b7400d8016 0x32c010c1f7003b)) (q (w 0xbac021800d07da 0xa6c00b800f077e 0xdd40d2400d87e6 0x3600683bc801f) (w 0x2c076830d0005 0x2c22d834907ba 0x14422f4003801a 0x3608a83b08017))) (q (q (w 0x6c200bc1eb0185 0x9e41724025832a 0x3dc1d8403984c6 0x10e04183b0807f) (w 0xec2024c1010761 0x41c1d8404d820a 0x11e02383b080a7 0xec202cc1130761)) (q (w 0x4d41d8405b81ea 0x1b609b83b080c3 0xec203ac0890761 0x100c1d84083827a) (w 0x22614983b0810f 0xec2025c04b0761 0x3e40a0408b8516 0x23e07c8164811b))))) (q (q (q (q (w 0xee204dc1af0761 0x28e1dd809d8006 0x90c13e81750435 0x16c0308052814b) (w 0x186094813080a7 0xee2057c27f08d9 0xa9c1be8231016e 0x7dc17140b78766)) (q (w 0x25205cc2a1057e 0xcf405a80fb0256 0xe0c0628274812b 0x5e00b82a6816b) (w 0x2f616582490105 0xdba00ac2990029 0x6c1f440c18182 0x8d4051401b884a))) (q (q (w 0xedc11780a28187 0x34c15340c586d6 0xa41c480f281b3 0xdc40338063039e) (w 0x2c41d540638636 0x1d603a83aa80cf 0xfe023803f0099 0xeaa058c1e70769)) (q (w 0x2b41d5402d805a 0x38e1908178815b 0xfac02e84370685 0xae40bf40eb83ce) (w 0x2d617680b481df 0xeaa05ec2cd0179 0x3a41d540f38232 0x10e02183aa81d3)))) (q (q (q (w 0xeaa073c0e70755 0xbc1d540a7814e 0x25e04b83aa805f 0xeaa04cc0990755) (w 0x2a41d54085810a 0x16602c83aa8153 0xeaa006c00d0755 0x2840e240ab8156)) (q (w 0x3d607982ae8143 0xac207bc29d0376 0x7ac22e40f981e6 0x3a407380be81f7) (w 0x3d614c80f481d3 0x27e033809f0159 0xb3c04181770071 0xe615c824701de))) (q (q (w 0xa840fb81d70195 0x2fc02180668197 0xda200fc097003e 0xbbc00940438132) (w 0xa340748215028a 0x90420281490242 0x1a406d80308027 0x59c0dc807b02ba)) (q (w 0x512018c1f302b6 0x1a603a80bd05fa 0x35203dc0750435 0x24e12d8093018e) (w 0x2aa04bc19308d1 0x21410b401f803e 0xe40b74085849a 0x19c01780068133))))))) (q (q (q (q (q (q (w 0x12c02980e7003e 0x1d402c803f081a 0x14e06b835c8097 0xee2055c19906f9) (w 0x32c00e40bd8462 0x29404b816e803b 0x19a04bc2f300ea 0x241cf40a581ce)) (q (w 0x2b4011809e818f 0x2e4071816e8047 0x5ba056c1ad05da 0x6b417680390172) (w 0x2fc02d804c8073 0x26c03a80430432 0x7d404c40b98422 0x29c05c409985e6))) (q (q (w 0x4cc14f832b012e 0x2b422d83bc812f 0x96c153838706a2 0xd1c1d940a7817a) (w 0xe1c18180ed014e 0x12c1b540a7854e 0xa9c02980c7014e 0x29c12d8039077a)) (q (w 0xa9a01cc0bd053e 0xed401c83b30156 0x24c08483e680a7 0x65418183db021a) (w 0x5bc1c3837d00ba 0x25c04c80dd054e 0xa7c029813305e6 0x2f405380390766)))) (q (q (q (w 0x14e02d82c28073 0x11202ec2ed0101 0x8ec01c4045825e 0x1dc01a806a8073) (w 0x5c1df403580f2 0xf7c17040178072 0x6b400e83ec80d7 0xc9c01a401d85ea)) (q (w 0x1ac1c9839b01a2 0x119a01ac0b304ae 0x1ae0f4818d04aa 0x644095812701c9) (w 0xd441b8814f02a2 0x78c15a839b0732 0x7ac028800e80ef 0xefc0358077029a))) (q (q (w 0x11e4066801d0146 0x66c17a82ab041a 0xa7403782c5038e 0x18c1a7400f8776) (w 0x8400a401d829e 0xefa00ac1ad07da 0x4b40e98015003a 0xa3c07983a9073e)) (q (w 0x3c1dd829d038e 0x76028843c801f 0x2c1cf847901e9 0xf41dd819b077e) (w 0x2e061800f077a 0xed2007c1bb0845 0xeec005802188c2 0x9400281848017))))) (q (q (q (q (w 0xfdc16d402585f2 0x63c101403d831a 0xe241a7835906e2 0x14621e814f06c2) (w 0xc2031c2f90025 0x114164403184ba 0xa414a4045825e 0xa607683bf00a2)) (q (w 0xa40208051077d 0x4bc1de402981da 0xed401481250632 0xefa014c39f08c2) (w 0xe92028c02101f6 0x1441d18003045e 0xa600583bb0052 0x86a028c0bb0119))) (q (q (w 0x5dc0bd805d0152 0x4e402883810386 0xc6412080b504c6 0x8ac0fe829d002a) (w 0xef4097801c802b 0xee200ac01501da 0x5600a80030616 0xa400a80a10455)) (q (w 0xe7c1dd80210776 0x3c02283bc802b 0xc07b818701ee 0xeec00a81bb0452) (w 0x2bc0ce400b8016 0x15c22f400f83a2 0x860f4803c802b 0x7fc014c00b0765)))) (q (q (q (w 0xc040198064807b 0x4ac091801901a2 0x7407582d7062a 0x10401d80b10332) (w 0x15c07683b5007a 0x8bc00040198052 0x56402b81610672 0x76a000c0ed004e)) (q (w 0x3141dc801301e2 0xa402b83bb0006 0xce4060814a803b 0xec00081610692) (w 0x564097805705ee 0xc00e83bd0772 0x601480190776 0x417a80150779))) (q (q (w 0x606183bb0052 0xee200ac0030191 0x48a001c00304ca 0xeec04e81590162) (w 0x2e0fe800b0766 0x561cf801501f1 0x2c1da83bb0002 0x6c06780948003)) (q (w 0x3b42128151009e 0xa9c1c3830306a2 0x2e00082370002 0x4e17c80df0025) (w 0x2a00cc039077d 0x2005c0010476 0x8c4005401b81b2 0x152005c39f0002)))))) (q (q (q (q (q (w 0x734039401d843a 0xe406c835e804f 0x38418440298002 0x91c17781e104e6) (w 0x7640b78025032a 0xdcc17c80050062 0xd7c00581b90052 0xde400080370072)) (q (w 0x1600081df0002 0x401c801b077d 0x4e00983bc8017 0xdbc09280df05a9) (w 0x2fc03e833d057a 0x9040428471070e 0x4c1e282a70086 0x8441d982a30016))) (q (q (w 0x161dc80050002 0xa9c04780d30779 0x140008039077e 0x6ac1df40058772) (w 0x87400b80048017 0x1600080bd0002 0x6002823b0001 0x34156400580a6)) (q (w 0xac1a240138002 0x6e0f58430802f 0x4a418f803500c1 0x6c0e681c9004e) (w 0x6e15981eb0312 0xe7a00bc091002d 0xe7a012c00100b2 0x39c00f8007008e)))) (q (q (q (w 0x224041806d0022 0x9040a2807b010e 0xd8a008c00100ea 0x86414881b503c2) (w 0x16c024804d024a 0x17c033802301d2 0x22c05c8071005a 0x4159804b00ea)) (q (w 0x1c017809e803f 0x1c00f83be800f 0x1d401f808b0172 0x441de839f0002) (w 0xeea008c3b3004a 0xeea008c0110072 0x46008801f8476 0x21c01680a50105))) (q (q (w 0xfc2388145000e 0xef2011c00100ea 0xe401280230016 0x42c1dc400b8022) (w 0xe400583bf0466 0x2e1dd839f0022 0x2c01c81a1077d 0x1074143400b8776)) (q (w 0x460058001077a 0x794025800f0751 0x28c1df800302b2 0x8ac03f83b3054a) (w 0x2c00880010836 0x8d40064003873e 0xa9405183bd050e 0x6a007c00b0002))))) (q (q (q (q (w 0xacc01081a703a2 0x28c006822b077e 0x28c00b8001054a 0x2c001800f054a) (w 0xe7c119804a8007 0x54c033400b8002 0x1c1de802d01ae 0x1d402c8023007e)) (q (w 0x4005839f043a 0x8f40c040078466 0x12c10b83bd01ae 0xe7c03a80590046) (w 0xed400a83bb0032 0x84411d80010006 0x541dd80070772 0x22a003c003076a))) (q (q (w 0x404d400b8002 0x36000800c801f 0x1a2008c00100e9 0x2c00940018002) (w 0xed2005c2fb001a 0x64c00040038006 0x617c806303b2 0x1184000801d07a5)) (q (w 0x140b7400d8006 0x10c22280bf0486 0x84400781630546 0x4008800d079e) (w 0x241dd40018006 0x40018461000e 0x4230801e8003 0x2dc1df40018006)))) (w 0x600080070072 0x41dd80110015 0x31400080c30006 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2675400 : (runProg 5 (evenMask 217) (s2675400,get4 s2675400 0) p2675400).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h16 h27 h28 h32 h42 h44 h52 h58 h59 h64 h79 h100 h106 h120 h122
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u15 := (R (R (R Z3970 u42 42) u79 79) u106 106)
  have u17 := (R (R Z3995 u42 42) u106 106)
  have u81 := (R (R Z3996 u42 42) u106 106)
  have u33 := (R (R Z4081 u42 42) u106 106)
  have u97 := (R (R Z4082 u42 42) u106 106)
  have u36 := (R (R (R Z4103 u42 42) u100 100) u106 106)
  have u53 := (R (R Z4118 u42 42) u106 106)
  have u117 := (R (R Z4119 u42 42) u106 106)
  have u31 := (R u32 (R u27 (R u15 Z1559 15) 27) 32)
  have good : Claims4 f s2675400 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨(R Z906 u17 17),(R u57 Z2925 57),(R Z906 u17 17),(R Z906 u17 17)⟩,⟨(R Z1336 u122 122),Z3321,(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R u37 Z1961 37),Z3860,(R u37 Z1961 37),(R u37 Z1961 37)⟩⟩,⟨⟨(R u65 Z118 65),Z2639,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z989,(R u121 Z3037 121),Z989,Z989⟩,⟨(R u85 Z1482 85),Z3460,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨(R (R Z2194 u44 44) u59 59),Z3930,(R (R Z2194 u44 44) u59 59),(R (R Z2194 u44 44) u59 59)⟩⟩,⟨⟨Z473,(R u120 Z2790 120),Z473,Z473⟩,⟨(R u21 Z1077 21),(R u121 Z3144 121),(R u21 Z1077 21),(R u21 Z1077 21)⟩,⟨(R Z1547 u96 96),Z3575,(R Z1547 u96 96),(R Z1547 u96 96)⟩,⟨(R u37 Z2278 37),Z4125,(R u37 Z2278 37),(R u37 Z2278 37)⟩⟩,⟨⟨Z565,(R u120 Z2840 120),Z565,Z565⟩,⟨Z1182,(R (R (R Z3236 u31 31) u59 59) u64 64),Z1182,Z1182⟩,⟨(R (R Z1813 u97 97) u100 100),Z3716,(R (R Z1813 u97 97) u100 100),(R (R Z1813 u97 97) u100 100)⟩,Z2382⟩⟩,⟨⟨⟨(R u1 Z37 1),Z2482,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z924,(R u121 Z2937 121),Z924,Z924⟩,⟨(R Z1340 u122 122),Z3328,(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨Z2009,Z3866,Z2009,Z2009⟩⟩,⟨⟨(R u36 Z156 36),(R Z2644 u116 116),(R u36 Z156 36),(R u36 Z156 36)⟩,⟨Z1026,Z3097,Z1026,Z1026⟩,⟨(R u32 Z1504 32),Z3495,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2201,(R (R Z3950 u42 42) u106 106),Z2201,Z2201⟩⟩,⟨⟨Z491,(R u120 Z2794 120),Z491,Z491⟩,⟨(R u85 Z1107 85),(R (R Z3181 u58 58) u64 64),(R u85 Z1107 85),(R u85 Z1107 85)⟩,⟨(R (R (R Z1604 u79 79) u91 91) u96 96),Z3614,(R (R (R Z1604 u79 79) u91 91) u96 96),(R (R (R Z1604 u79 79) u91 91) u96 96)⟩,⟨Z2332,Z4141,Z2332,Z2332⟩⟩,⟨⟨Z618,Z2851,Z618,Z618⟩,⟨(R u120 Z1221 120),Z3262,(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨(R u101 Z1889 101),Z3746,(R u101 Z1889 101),(R u101 Z1889 101)⟩,Z2390⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u121 Z2516 121),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u27 Z945 27),(R u121 Z2942 121),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R (R (R (R u27 Z1366 27) u28 28) u31 31) u59 59),Z3341,(R (R (R (R u27 Z1366 27) u28 28) u31 31) u59 59),(R (R (R (R u27 Z1366 27) u28 28) u31 31) u59 59)⟩,⟨(R u36 Z2029 36),Z3879,(R u36 Z2029 36),(R u36 Z2029 36)⟩⟩,⟨⟨(R (R Z347 u69 69) u79 79),(R u52 (R u36 Z2655 36) 52),(R (R Z347 u69 69) u79 79),(R (R Z347 u69 69) u79 79)⟩,⟨(R Z1041 u116 116),(R (R Z3104 u116 116) u122 122),(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R u32 Z1515 32),Z3524,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2219,(R (R Z4039 u42 42) u106 106),Z2219,Z2219⟩⟩,⟨⟨(R u27 (R u15 Z518 15) 27),(R Z2804 u117 117),(R u27 (R u15 Z518 15) 27),(R u27 (R u15 Z518 15) 27)⟩,⟨(R u21 Z1132 21),(R Z3206 u122 122),(R u21 Z1132 21),(R u21 Z1132 21)⟩,⟨(R (R u32 (R (R (R Z1631 u16 16) u28 28) u31 31) 32) u64 64),Z3619,(R (R u32 (R (R (R Z1631 u16 16) u28 28) u31 31) 32) u64 64),(R (R u32 (R (R (R Z1631 u16 16) u28 28) u31 31) 32) u64 64)⟩,⟨Z2345,Z4153,Z2345,Z2345⟩⟩,⟨⟨Z678,(R u120 Z2900 120),Z678,Z678⟩,⟨(R u57 (R u27 Z1248 27) 57),(R u120 Z3295 120),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨(R u37 Z1907 37),Z3762,(R u37 Z1907 37),(R u37 Z1907 37)⟩,Z2411⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z2591 u116 116) u122 122),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z969,(R u121 Z3026 121),Z969,Z969⟩,⟨Z1440,Z3434,Z1440,Z1440⟩,⟨(R u121 Z2102 121),Z3885,(R u121 Z2102 121),(R u121 Z2102 121)⟩⟩,⟨⟨Z459,(R u52 (R u36 Z2663 36) 52),Z459,Z459⟩,⟨(R u85 Z1060 85),(R u121 Z3132 121),(R u85 Z1060 85),(R u85 Z1060 85)⟩,⟨Z1536,Z3563,Z1536,Z1536⟩,⟨Z2256,(R (R Z4117 u42 42) u106 106),Z2256,Z2256⟩⟩,⟨⟨(R u27 (R u15 Z524 15) 27),(R (R Z2829 u53 53) u56 56),(R u27 (R u15 Z524 15) 27),(R u27 (R u15 Z524 15) 27)⟩,⟨(R u85 Z1166 85),Z3211,(R u85 Z1166 85),(R u85 Z1166 85)⟩,⟨(R u36 Z1773 36),Z3665,(R u36 Z1773 36),(R u36 Z1773 36)⟩,Z2369⟩,⟨⟨(R (R (R u15 Z749 15) u16 16) u31 31),(R u120 Z2909 120),(R (R (R u15 Z749 15) u16 16) u31 31),(R (R (R u15 Z749 15) u16 16) u31 31)⟩,⟨Z1288,(R u120 Z3304 120),Z1288,Z1288⟩,⟨(R u101 Z1934 101),Z3820,(R u101 Z1934 101),(R u101 Z1934 101)⟩,Z2425⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z2461 u16 16) u44 44) u64 64),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z920,(R u57 Z2928 57),Z920,Z920⟩,⟨(R Z1337 u122 122),Z3322,(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨(R u37 Z1972 37),Z3861,(R u37 Z1972 37),(R u37 Z1972 37)⟩⟩,⟨⟨(R u65 Z130 65),(R Z2641 u116 116),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z990,(R u121 Z3039 121),Z990,Z990⟩,⟨(R u85 Z1488 85),Z3463,(R u85 Z1488 85),(R u85 Z1488 85)⟩,⟨(R (R Z2195 u44 44) u59 59),Z3932,(R (R Z2195 u44 44) u59 59),(R (R Z2195 u44 44) u59 59)⟩⟩,⟨⟨Z476,(R u120 Z2791 120),Z476,Z476⟩,⟨(R u21 Z1078 21),(R u121 Z3150 121),(R u21 Z1078 21),(R u21 Z1078 21)⟩,⟨(R Z1550 u96 96),Z3578,(R Z1550 u96 96),(R Z1550 u96 96)⟩,⟨(R u101 Z2304 101),Z4133,(R u101 Z2304 101),(R u101 Z2304 101)⟩⟩,⟨⟨(R (R (R Z588 u16 16) u28 28) u44 44),(R u120 Z2841 120),(R (R (R Z588 u16 16) u28 28) u44 44),(R (R (R Z588 u16 16) u28 28) u44 44)⟩,⟨(R u32 Z1187 32),Z3258,(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R (R Z1814 u97 97) u100 100),Z3719,(R (R Z1814 u97 97) u100 100),(R (R Z1814 u97 97) u100 100)⟩,Z2385⟩⟩,⟨⟨⟨(R u1 Z43 1),Z2484,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z927,(R u121 Z2938 121),Z927,Z927⟩,⟨(R (R (R (R u27 Z1363 27) u28 28) u31 31) u59 59),Z3333,(R (R (R (R u27 Z1363 27) u28 28) u31 31) u59 59),(R (R (R (R u27 Z1363 27) u28 28) u31 31) u59 59)⟩,⟨Z2011,Z3868,Z2011,Z2011⟩⟩,⟨⟨(R u36 Z161 36),(R Z2645 u116 116),(R u36 Z161 36),(R u36 Z161 36)⟩,⟨(R Z1037 u116 116),(R (R Z3099 u116 116) u122 122),(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u32 Z1511 32),Z3500,(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨Z2205,(R (R Z4023 u42 42) u106 106),Z2205,Z2205⟩⟩,⟨⟨Z497,Z2796,Z497,Z497⟩,⟨(R u85 Z1111 85),Z3200,(R u85 Z1111 85),(R u85 Z1111 85)⟩,⟨(R u32 (R (R (R Z1627 u16 16) u28 28) u31 31) 32),Z3615,(R u32 (R (R (R Z1627 u16 16) u28 28) u31 31) 32),(R u32 (R (R (R Z1627 u16 16) u28 28) u31 31) 32)⟩,⟨Z2333,Z4146,Z2333,Z2333⟩⟩,⟨⟨(R Z643 u5 5),(R u120 Z2887 120),(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1235,Z3291,Z1235,Z1235⟩,⟨(R u101 Z1891 101),Z3756,(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R u15 Z2392 15)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z2541,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u27 Z956 27),(R u121 Z2943 121),(R u27 Z956 27),(R u27 Z956 27)⟩,⟨Z1434,Z3412,Z1434,Z1434⟩,⟨(R u120 Z2045 120),Z3880,(R u120 Z2045 120),(R u120 Z2045 120)⟩⟩,⟨⟨Z359,(R u52 Z2656 52),Z359,Z359⟩,⟨(R u21 Z1044 21),(R u57 Z3106 57),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u32 Z1516 32),Z3525,(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨Z2221,(R (R Z4114 u42 42) u106 106),Z2221,Z2221⟩⟩,⟨⟨(R u15 Z519 15),Z2806,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u21 Z1133 21),(R Z3207 u122 122),(R u21 Z1133 21),(R u21 Z1133 21)⟩,⟨(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),Z3620,(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64)⟩,⟨(R Z2354 u42 42),Z4165,(R Z2354 u42 42),(R Z2354 u42 42)⟩⟩,⟨⟨Z700,(R u120 (R Z2906 u116 116) 120),Z700,Z700⟩,⟨(R u57 (R u27 Z1251 27) 57),(R u120 Z3298 120),(R u57 (R u27 Z1251 27) 57),(R u57 (R u27 Z1251 27) 57)⟩,⟨(R u37 Z1913 37),Z3763,(R u37 Z1913 37),(R u37 Z1913 37)⟩,Z2413⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z2593 u116 116) u122 122),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z972,(R u121 Z3027 121),Z972,Z972⟩,⟨(R (R Z1441 u91 91) u96 96),Z3437,(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨Z2170,Z3886,Z2170,Z2170⟩⟩,⟨⟨Z462,(R u52 (R u36 Z2667 36) 52),Z462,Z462⟩,⟨(R u85 Z1062 85),(R u121 Z3137 121),(R u85 Z1062 85),(R u85 Z1062 85)⟩,⟨Z1543,Z3564,Z1543,Z1543⟩,⟨Z2259,(R (R Z4121 u42 42) u106 106),Z2259,Z2259⟩⟩,⟨⟨(R u27 (R u15 Z529 15) 27),(R u120 Z2837 120),(R u27 (R u15 Z529 15) 27),(R u27 (R u15 Z529 15) 27)⟩,⟨(R u85 Z1167 85),(R (R Z3232 u59 59) u64 64),(R u85 Z1167 85),(R u85 Z1167 85)⟩,⟨Z1808,Z3666,Z1808,Z1808⟩,Z2371⟩,⟨⟨Z821,(R u120 (R Z2910 u116 116) 120),Z821,Z821⟩,⟨(R (R Z1310 u28 28) u58 58),(R u120 Z3307 120),(R (R Z1310 u28 28) u58 58),(R (R Z1310 u28 28) u58 58)⟩,⟨(R u101 Z1936 101),Z3823,(R u101 Z1936 101),(R u101 Z1936 101)⟩,(R Z2430 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2472,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z922,(R u121 Z2935 121),Z922,Z922⟩,⟨(R Z1338 u122 122),Z3325,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R u101 Z1985 101),Z3863,(R u101 Z1985 101),(R u101 Z1985 101)⟩⟩,⟨⟨Z141,(R Z2642 u116 116),Z141,Z141⟩,⟨(R u52 Z996 52),Z3052,(R u52 Z996 52),(R u52 Z996 52)⟩,⟨Z1500,Z3465,Z1500,Z1500⟩,⟨(R Z2196 u59 59),Z3933,(R Z2196 u59 59),(R Z2196 u59 59)⟩⟩,⟨⟨(R Z481 u42 42),(R u120 Z2792 120),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨(R u85 Z1104 85),Z3158,(R u85 Z1104 85),(R u85 Z1104 85)⟩,⟨(R (R (R Z1600 u79 79) u91 91) u96 96),Z3579,(R (R (R Z1600 u79 79) u91 91) u96 96),(R (R (R Z1600 u79 79) u91 91) u96 96)⟩,⟨Z2325,Z4139,Z2325,Z2325⟩⟩,⟨⟨(R (R (R Z590 u16 16) u28 28) u44 44),(R u120 Z2842 120),(R (R (R Z590 u16 16) u28 28) u44 44),(R (R (R Z590 u16 16) u28 28) u44 44)⟩,⟨(R Z1205 u56 56),Z3259,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u36 Z1825 36),Z3722,(R u36 Z1825 36),(R u36 Z1825 36)⟩,Z2388⟩⟩,⟨⟨⟨(R u65 Z64 65),Z2485,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z930 u81 81),(R u121 Z2939 121),(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R (R (R (R u27 Z1364 27) u28 28) u31 31) u59 59),Z3337,(R (R (R (R u27 Z1364 27) u28 28) u31 31) u59 59),(R (R (R (R u27 Z1364 27) u28 28) u31 31) u59 59)⟩,⟨(R u36 Z2016 36),Z3874,(R u36 Z2016 36),(R u36 Z2016 36)⟩⟩,⟨⟨Z175,Z2646,Z175,Z175⟩,⟨(R Z1039 u116 116),(R (R Z3100 u116 116) u122 122),(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R u32 Z1512 32),Z3517,(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨Z2217,Z4024,Z2217,Z2217⟩⟩,⟨⟨Z502,Z2797,Z502,Z502⟩,⟨Z1129,Z3204,Z1129,Z1129⟩,⟨(R (R u32 (R (R Z1628 u28 28) u31 31) 32) u64 64),Z3616,(R (R u32 (R (R Z1628 u28 28) u31 31) 32) u64 64),(R (R u32 (R (R Z1628 u28 28) u31 31) 32) u64 64)⟩,⟨Z2343,Z4147,Z2343,Z2343⟩⟩,⟨⟨(R (R Z665 u69 69) u79 79),(R u120 Z2889 120),(R (R Z665 u69 69) u79 79),(R (R Z665 u69 69) u79 79)⟩,⟨(R u57 (R u27 Z1239 27) 57),(R u120 Z3292 120),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨(R u101 Z1895 101),Z3758,(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u15 Z2401 15)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z2588 u116 116) u122 122),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z959 u17 17),(R u121 Z2944 121),(R Z959 u17 17),(R Z959 u17 17)⟩,⟨Z1435,Z3432,Z1435,Z1435⟩,⟨(R u120 Z2051 120),Z3881,(R u120 Z2051 120),(R u120 Z2051 120)⟩⟩,⟨⟨(R u1 Z417 1),(R u52 (R u36 Z2657 36) 52),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u21 Z1046 21),(R u57 Z3117 57),(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨Z1532,Z3545,Z1532,Z1532⟩,⟨Z2222,(R (R Z4115 u42 42) u106 106),Z2222,Z2222⟩⟩,⟨⟨(R u27 Z520 27),Z2823,(R u27 Z520 27),(R u27 Z520 27)⟩,⟨(R u85 Z1156 85),(R Z3209 u122 122),(R u85 Z1156 85),(R u85 Z1156 85)⟩,⟨(R (R (R Z1760 u97 97) u100 100) u106 106),Z3661,(R (R (R Z1760 u97 97) u100 100) u106 106),(R (R (R Z1760 u97 97) u100 100) u106 106)⟩,Z2358⟩,⟨⟨(R (R (R u15 Z747 15) u16 16) u31 31),(R u120 (R Z2907 u116 116) 120),(R (R (R u15 Z747 15) u16 16) u31 31),(R (R (R u15 Z747 15) u16 16) u31 31)⟩,⟨(R u121 Z1268 121),(R u120 Z3301 120),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u101 Z1932 101),Z3764,(R u101 Z1932 101),(R u101 Z1932 101)⟩,Z2416⟩⟩,⟨⟨⟨(R u65 Z116 65),Z2594,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z983 u81 81) u91 91),(R u121 Z3028 121),(R (R Z983 u81 81) u91 91),(R (R Z983 u81 81) u91 91)⟩,⟨(R u85 Z1475 85),Z3439,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨(R (R Z2191 u44 44) u59 59),Z3922,(R (R Z2191 u44 44) u59 59),(R (R Z2191 u44 44) u59 59)⟩⟩,⟨⟨Z465,Z2753,Z465,Z465⟩,⟨(R u85 Z1066 85),(R u121 Z3138 121),(R u85 Z1066 85),(R u85 Z1066 85)⟩,⟨Z1544,Z3570,Z1544,Z1544⟩,⟨Z2268,(R (R Z4122 u42 42) u106 106),Z2268,Z2268⟩⟩,⟨⟨(R u27 (R u15 Z531 15) 27),(R u120 Z2838 120),(R u27 (R u15 Z531 15) 27),(R u27 (R u15 Z531 15) 27)⟩,⟨(R u85 Z1168 85),(R (R (R Z3233 u31 31) u59 59) u64 64),(R u85 Z1168 85),(R u85 Z1168 85)⟩,⟨Z1809,Z3668,Z1809,Z1809⟩,Z2375⟩,⟨⟨Z883,(R u120 (R Z2911 u116 116) 120),Z883,Z883⟩,⟨(R (R Z1311 u28 28) u58 58),Z3317,(R (R Z1311 u28 28) u58 58),(R (R Z1311 u28 28) u58 58)⟩,⟨(R u101 Z1937 101),Z3858,(R u101 Z1937 101),(R u101 Z1937 101)⟩,Z2435⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z2479,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨Z923,(R u121 Z2936 121),Z923,Z923⟩,⟨(R Z1339 u122 122),Z3327,(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R u101 Z1995 101),Z3864,(R u101 Z1995 101),(R u101 Z1995 101)⟩⟩,⟨⟨(R u36 Z150 36),(R Z2643 u116 116),(R u36 Z150 36),(R u36 Z150 36)⟩,⟨Z1020,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z1020,Z1020⟩,⟨(R u32 Z1501 32),Z3467,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2198,Z3938,Z2198,Z2198⟩⟩,⟨⟨Z488,(R u120 Z2793 120),Z488,Z488⟩,⟨(R u85 Z1106 85),(R (R Z3180 u58 58) u64 64),(R u85 Z1106 85),(R u85 Z1106 85)⟩,⟨(R (R (R Z1602 u79 79) u91 91) u96 96),Z3613,(R (R (R Z1602 u79 79) u91 91) u96 96),(R (R (R Z1602 u79 79) u91 91) u96 96)⟩,⟨Z2329,Z4140,Z2329,Z2329⟩⟩,⟨⟨(R (R (R Z591 u16 16) u28 28) u44 44),Z2849,(R (R (R Z591 u16 16) u28 28) u44 44),(R (R (R Z591 u16 16) u28 28) u44 44)⟩,⟨(R u120 Z1215 120),Z3260,(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3742,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53)⟩,(R u15 Z2389 15)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z2486,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z936,(R u121 Z2941 121),Z936,Z936⟩,⟨(R (R (R u27 Z1365 27) u28 28) u59 59),Z3339,(R (R (R u27 Z1365 27) u28 28) u59 59),(R (R (R u27 Z1365 27) u28 28) u59 59)⟩,⟨(R u36 Z2022 36),Z3875,(R u36 Z2022 36),(R u36 Z2022 36)⟩⟩,⟨⟨Z181,(R u52 (R u36 Z2650 36) 52),Z181,Z181⟩,⟨(R Z1040 u116 116),(R (R Z3102 u116 116) u122 122),(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u32 Z1513 32),Z3519,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2218,Z4025,Z2218,Z2218⟩⟩,⟨⟨(R u27 Z515 27),Z2799,(R u27 Z515 27),(R u27 Z515 27)⟩,⟨(R u21 Z1130 21),(R Z3205 u122 122),(R u21 Z1130 21),(R u21 Z1130 21)⟩,⟨(R (R u32 (R (R (R Z1629 u16 16) u28 28) u31 31) 32) u64 64),Z3618,(R (R u32 (R (R (R Z1629 u16 16) u28 28) u31 31) 32) u64 64),(R (R u32 (R (R (R Z1629 u16 16) u28 28) u31 31) 32) u64 64)⟩,⟨Z2344,Z4152,Z2344,Z2344⟩⟩,⟨⟨Z671,(R u120 Z2894 120),Z671,Z671⟩,⟨(R u57 Z1242 57),Z3293,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3759,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117)⟩,Z2409⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z2589 u116 116) u122 122),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z968,(R (R u121 Z2945 121) u122 122),Z968,Z968⟩,⟨Z1436,Z3433,Z1436,Z1436⟩,⟨(R u120 Z2057 120),Z3883,(R u120 Z2057 120),(R u120 Z2057 120)⟩⟩,⟨⟨(R u65 Z443 65),(R u52 (R u36 Z2661 36) 52),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u57 Z3118 57),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨Z1533,Z3547,Z1533,Z1533⟩,⟨Z2255,(R (R Z4116 u42 42) u106 106),Z2255,Z2255⟩⟩,⟨⟨(R u27 Z522 27),Z2824,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u85 Z1157 85),(R Z3210 u122 122),(R u85 Z1157 85),(R u85 Z1157 85)⟩,⟨Z1765,Z3663,Z1765,Z1765⟩,Z2365⟩,⟨⟨(R (R (R u15 Z748 15) u16 16) u31 31),(R u120 (R Z2908 u116 116) 120),(R (R (R u15 Z748 15) u16 16) u31 31),(R (R (R u15 Z748 15) u16 16) u31 31)⟩,⟨(R u121 Z1271 121),Z3302,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u101 Z1933 101),Z3816,(R u101 Z1933 101),(R u101 Z1933 101)⟩,Z2420⟩⟩,⟨⟨⟨(R u65 Z117 65),Z2636,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z988 u81 81) u91 91),(R u121 Z3036 121),(R (R Z988 u81 81) u91 91),(R (R Z988 u81 81) u91 91)⟩,⟨(R u85 Z1481 85),Z3449,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨(R (R Z2193 u44 44) u59 59),(R (R Z3929 u42 42) u106 106),(R (R Z2193 u44 44) u59 59),(R (R Z2193 u44 44) u59 59)⟩⟩,⟨⟨Z471,(R (R Z2776 u53 53) u56 56),Z471,Z471⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u121 Z3143 121),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨Z1546,Z3572,Z1546,Z1546⟩,⟨(R (R Z2271 u100 100) u106 106),(R (R Z4123 u42 42) u106 106),(R (R Z2271 u100 100) u106 106),(R (R Z2271 u100 100) u106 106)⟩⟩,⟨⟨Z547,(R u120 Z2839 120),Z547,Z547⟩,⟨(R u85 Z1170 85),(R (R (R Z3234 u31 31) u59 59) u64 64),(R u85 Z1170 85),(R u85 Z1170 85)⟩,⟨Z1811,Z3670,Z1811,Z1811⟩,(R Z2377 u106 106)⟩,⟨⟨Z898,(R u57 Z2924 57),Z898,Z898⟩,⟨Z1325,Z3318,Z1325,Z1325⟩,⟨(R u101 Z1939 101),Z3859,(R u101 Z1939 101),(R u101 Z1939 101)⟩,(R (R (R Z2458 u16 16) u44 44) u64 64)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2675400 ok2675400)
