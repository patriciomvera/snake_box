import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s2752866 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1277980) (lf 57349) (lf 57349)) (lf 127005338427527) (lf 5839167571) (lf 13503584177088541540430)) (node (node (lf 112711552966797) (lf 136354877866086) (lf 112711552966797) (lf 112711552966797)) (lf 3288719401) (lf 6376087579) (lf 16980599003)) (node (lf 117108525670533) (lf 8254906427) (lf 140202833862863) (lf 3326211)) (node (lf 10403111055) (lf 181425459019852) (lf 128108608413863) (lf 3211601))) (node (node (node (lf 9463472261) (lf 126455112319016) (lf 9463472261) (lf 9463472261)) (lf 15637749927) (lf 46734747664404) (lf 1144045712428351662)) (node (lf 7674566190327676371080) (lf 97318390276241) (lf 53332555767885) (lf 139105067180221)) (node (lf 14429659287) (lf 851282596235411612) (lf 53332622934048) (lf 3277079)) (node (lf 6509830169) (lf 15906513101) (lf 62129454227497) (lf 3309923))) (node (node (node (lf 4765048839) (lf 1884262) (lf 4765048839) (lf 4765048839)) (lf 486415151055273996) (lf 47834259308566) (lf 9445818464107210014896)) (node (lf 1220629) (lf 12550824083) (lf 121510733455517) (lf 69826371108926)) (node (lf 14563877001) (lf 507952) (lf 15436906723) (lf 3326245)) (node (lf 29139809902597) (lf 6375989263) (lf 1117024664621449384) (lf 3219847))) (node (node (node (lf 9740061023700435124228) (lf 131955757547606) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 3154436111) (lf 136903762043033) (lf 1859763)) (node (lf 46732801122309) (lf 4228177943) (lf 53332690034775) (lf 141304358904033)) (node (lf 121508719730843) (lf 125358554259588) (lf 130307497435301) (lf 3227973)) (node (lf 125906229436549) (lf 53331750395921) (lf 139104396091565) (lf 139647641436176)))) (node (node (node (node (lf 1106053) (lf 125354795368476) (lf 1106053) (lf 1106053)) (lf 26940786663461) (lf 5839151123) (lf 140203907735783)) (node (node (lf 96216999387271) (lf 138554572243056) (lf 96216999387271) (lf 96216999387271)) (lf 3288703017) (lf 16846135515) (lf 16846119099)) (node (lf 1237015) (lf 12819325083) (lf 14967070935) (lf 3227913)) (node (lf 999887088542466190) (lf 14631420108) (lf 1071984270166999206) (lf 3178845))) (node (node (node (lf 11074117765) (lf 1474612) (lf 11074117765) (lf 11074117765)) (lf 483373) (lf 121510599237829) (lf 62129722499121)) (node (lf 7674638256168252833928) (lf 797232803100295312) (lf 53332555702301) (lf 139104127525053)) (node (lf 1253401) (lf 516155) (lf 141302345441489) (lf 3244315)) (node (lf 10805813393) (lf 13758931085) (lf 136904835916005) (lf 3244397))) (node (node (node (lf 11208351879) (lf 2080894) (lf 11208351879) (lf 11208351879)) (lf 12684992677) (lf 119311441649815) (lf 9445818463007429755056)) (node (lf 29139004465171) (lf 3557179412) (lf 123709890928797) (lf 140204578824415)) (node (lf 1270064576834273307) (lf 393248) (lf 59930162520101) (lf 3326247)) (node (lf 55528894275589) (lf 14966989007) (lf 62129722662957) (lf 83572547584016))) (node (node (node (lf 92919001325703) (lf 125359358771296) (lf 92919001325703) (lf 92919001325703)) (lf 4058562945784431820814) (lf 136904298930329) (lf 17249018089)) (node (lf 86321931657363) (lf 4161060886) (lf 69825498701903) (lf 141303956250849)) (node (lf 6936696433977169445004) (lf 56630687883271) (lf 1062975421309026468) (lf 3162439)) (node (lf 3154452519) (lf 132506252353743) (lf 130307497500845) (lf 1245208)))) (node (node (node (node (lf 1089541) (lf 138548935098396) (lf 1089541) (lf 1089541)) (lf 216195324652584968) (lf 14295916691) (lf 140203907735727)) (node (node (lf 11745222791) (lf 139654889193596) (lf 11745222791) (lf 11745222791)) (lf 7583703085) (lf 16846119067) (lf 68727664902236)) (node (lf 47830433718279) (lf 9224227824150620029082) (lf 17114587351) (lf 3178773)) (node (lf 999903581216882830) (lf 7315529805) (lf 1908841) (lf 3342685))) (node (node (node (lf 13221798021) (lf 126455917625396) (lf 13221798021) (lf 13221798021)) (lf 1532077) (lf 972894631594852500) (lf 508966138500743216)) (node (lf 3422740499) (lf 1466419) (lf 68725718556701) (lf 1139548160517701820)) (node (lf 17593863946260) (lf 8523341871) (lf 9445746397716005191840) (lf 3211553)) (node (lf 15100813457) (lf 1695823) (lf 136904835915945) (lf 3244399))) (node (node (node (lf 13356032135) (lf 126458065109076) (lf 13356032135) (lf 13356032135)) (lf 15906349229) (lf 972895731106496662) (lf 811091)) (node (lf 29139004497941) (lf 12148170901) (lf 139103053717709) (lf 1153061709118423230)) (node (lf 14698127515) (lf 1459212463857246212) (lf 59930162274341) (lf 3260715)) (node (lf 99517413531813) (lf 16040714439) (lf 68726792429613) (lf 1179664))) (node (node (node (lf 92919001391241) (lf 138553498501216) (lf 92919001391241) (lf 92919001391241)) (lf 12819226791) (lf 1117015867454570648) (lf 8523849851)) (node (lf 117110136283283) (lf 16711491737) (lf 12913288357932669026382) (lf 1157563659344281824)) (node (lf 8117414155484147122316) (lf 118211393151111) (lf 61029808365639) (lf 3293511)) (node (lf 6912548903) (lf 123709085556881) (lf 1135037413527748780) (lf 125354526933016)))) (node (node (node (node (lf 4630585349) (lf 116559507521576) (lf 4630585349) (lf 4630585349)) (lf 468400752277356552) (lf 1744981) (lf 131407143362735)) (node (lf 44532435656713) (lf 91882494582086001678942224) (lf 68725987057755) (lf 141304224768237)) (node (lf 10256777027746147745798) (lf 103915996946589) (lf 53332690051153) (lf 3293461)) (node (lf 53328528777241) (lf 7315628109) (lf 66528037642343) (lf 3318163))) (node (node (node (lf 2617319431) (lf 1736788) (lf 2617319431) (lf 2617319431)) (lf 3288703013) (lf 52232641470535) (lf 132507057856689)) (node (lf 12013723795) (lf 483379) (lf 123709890978005) (lf 69826438225983)) (node (lf 10268893333) (lf 17114325167) (lf 1859683) (lf 3178789)) (node (lf 123705863905425) (lf 6375989319) (lf 136905372803241) (lf 3342703))) (node (node (node (lf 22541666164743) (lf 139652204838996) (lf 22541666164743) (lf 22541666164743)) (lf 3288719399) (lf 136903762043093) (lf 2056419)) (node (lf 46732801155093) (lf 846776247694688404) (lf 8265136760400524181660) (lf 141304359002353)) (node (lf 18143888236565) (lf 125907840311429) (lf 486445941139210276) (lf 3211569)) (node (lf 125905424130181) (lf 8781650092566125265038) (lf 139104396091621) (lf 125353990062096))) (node (node (node (lf 86321394720901) (lf 136354743648356) (lf 86321394720901) (lf 86321394720901)) (lf 16040583343) (lf 6241869907) (lf 8523833403)) (node (lf 99516071190661) (lf 16644374680) (lf 15101321435) (lf 3227907)) (node (lf 12819112091) (lf 126457663250566) (lf 495453140528414758) (lf 3244363)) (node (lf 10847144907794660253702) (lf 1080978823360118928) (lf 62129856897071) (lf 138548666662936))))) (node (node (node (node (node (lf 155653) (lf 116558702215196) (lf 155653) (lf 155653)) (lf 95668787273862) (lf 6107603027) (lf 13503521126143398363182)) (node (node (lf 918828891648401540) (lf 138553901154406) (lf 918828891648401540) (lf 918828891648401540)) (lf 26941189333009) (lf 4501428942933745877018) (lf 16980598971)) (node (lf 117110136348821) (lf 549473243359494170) (lf 15101321423) (lf 3350935)) (node (lf 14966546575) (lf 1695949) (lf 127008828350631) (lf 3293521))) (node (node (node (lf 10000343173) (lf 131952670539816) (lf 10000343173) (lf 10000343173)) (lf 15637749925) (lf 50583239688212) (lf 1974385)) (node (lf 7674638247921714299016) (lf 132503030833321) (lf 68725987057749) (lf 141304224653533)) (node (lf 118207768879239) (lf 1135011022429913260) (lf 53332622835744) (lf 3326231)) (node (lf 6509830161) (lf 14027432077) (lf 66527500738601) (lf 3342691))) (node (node (node (lf 10134560903) (lf 1966192) (lf 10134560903) (lf 10134560903)) (lf 11879686309) (lf 51682885550102) (lf 8892402629997261095088)) (node (lf 15944596496403) (lf 102266662445202) (lf 139103053766813) (lf 141304358985967)) (node (lf 7969714099905612644488) (lf 507936) (lf 1876069) (lf 3211559)) (node (lf 55528894308389) (lf 7449731087) (lf 1941613) (lf 3277179))) (node (node (node (lf 9740061028098481635332) (lf 136353804124246) (lf 9740061028098481635332) (lf 9740061028098481635332)) (lf 7449468967) (lf 136904298930389) (lf 1728691)) (node (lf 83417800140907063963435012) (lf 4161159206) (lf 69825498701915) (lf 141304224751857)) (node (lf 103914654638229) (lf 1630279) (lf 1062977070778040516) (lf 3260741)) (node (lf 810742502202318980) (lf 62128917192721) (lf 132507057627309) (lf 85772107743256)))) (node (node (node (node (lf 1204357) (lf 126454307012636) (lf 1204357) (lf 1204357)) (lf 26940786663433) (lf 12470404365078758055954) (lf 132507192058063)) (node (node (lf 113809185431687) (lf 139654083887216) (lf 113809185431687) (lf 113809185431687)) (lf 26941055115281) (lf 16846151899) (lf 1144052860663316666)) (node (lf 1677910035) (lf 16845889723) (lf 17114587355) (lf 3326217)) (node (lf 999903581619568790) (lf 1679437) (lf 1044962122311188646) (lf 3244381))) (node (node (node (lf 13221601413) (lf 116560312827956) (lf 13221601413) (lf 13221601413)) (lf 483375) (lf 121510330671253) (lf 508967238281003088)) (node (lf 1543675923) (lf 1080961229026328744) (lf 68725987057693) (lf 1153060609606910172)) (node (lf 18143619768341) (lf 8523341883) (lf 123709622460577) (lf 3293467)) (node (lf 15100813469) (lf 15906611405) (lf 128108608659625) (lf 3309933))) (node (node (node (lf 13355835527) (lf 117661971955796) (lf 13355835527) (lf 13355835527)) (lf 11611185293) (lf 118211661586583) (lf 1007715)) (node (lf 46731190509587) (lf 29140413874196) (lf 139103322218701) (lf 140204578824383)) (node (lf 1270064576834265106) (lf 1613893) (lf 55531981545509) (lf 3162411)) (node (lf 10773132750418941878276) (lf 16040730831) (lf 68727060930637) (lf 85771570872336))) (node (node (node (lf 84122371432581) (lf 126458870415456) (lf 84122371432581) (lf 84122371432581)) (lf 11879702695) (lf 1117015867454570708) (lf 17249018073)) (node (lf 117108257235091) (lf 12148088985) (lf 69825364451415) (lf 1157564759124410608)) (node (lf 8117288054694580748428) (lf 1468220762757849094) (lf 1062977070777794724) (lf 3211591)) (node (lf 25841275035655) (lf 123709085573265) (lf 139104127393965) (lf 116558433779736)))) (node (node (node (node (lf 872488965) (lf 139648446742556) (lf 872488965) (lf 872488965)) (lf 468400752277372964) (lf 14698602707) (lf 132507191861423)) (node (lf 13892706439) (lf 3288670225) (lf 9224371956933029675162) (lf 8389607532)) (node (lf 5838675991) (lf 103916399665309) (lf 17114587343) (lf 3195157)) (node (lf 1318945) (lf 6241755205) (lf 62129454243941) (lf 3211615))) (node (node (node (lf 7231862348606289805445) (lf 131953475846196) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1532079) (lf 990909030104334484) (lf 141303419363565)) (node (lf 3025491222364862709779) (lf 434227) (lf 105180088500219139439820828) (lf 1153060608667254972)) (node (lf 13745371906056) (lf 8523341883) (lf 9445746397716005126304) (lf 3244321)) (node (lf 88521223381137) (lf 5436465223) (lf 136905372803301) (lf 3260783))) (node (node (node (lf 7305658333200028598407) (lf 131955623329876) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 15906218125) (lf 999917878962077846) (lf 811059)) (node (lf 46731190542357) (lf 12685058213) (lf 121510330736797) (lf 1153061708313116862)) (node (lf 12550627475) (lf 1459221259950268420) (lf 486445941139456068) (lf 3309867)) (node (lf 125905692598437) (lf 13893165199) (lf 13429734148748914294828) (lf 116557896908816))) (node (node (node (lf 756688309476966532) (lf 139653010145376) (lf 756688309476966532) (lf 756688309476966532)) (lf 11745419407) (lf 1117015867454554264) (lf 8389615707)) (node (lf 86321931657349) (lf 12080971928) (lf 12913288357382577635406) (lf 3162371)) (node (lf 8117414157133615890572) (lf 127007486173319) (lf 56631493189671) (lf 3342663)) (node (lf 56627600613383) (lf 132505178579089) (lf 1957999) (lf 126454038577176)))) (node (node (node (node (lf 2483200005) (lf 117659019165736) (lf 2483200005) (lf 2483200005)) (lf 11342766245) (lf 51132995510293) (lf 140203773255855)) (node (lf 44533509398537) (lf 97318524493969) (lf 53332555816989) (lf 141304224768221)) (node (lf 10268893331) (lf 139100905971885) (lf 53332690051105) (lf 3326229)) (node (lf 2214830097) (lf 6241755149) (lf 62129454243881) (lf 3342687))) (node (node (node (lf 4764803079) (lf 1753174) (lf 4764803079) (lf 4764803079)) (lf 7315267629) (lf 52232641372183) (lf 141303419347153)) (node (lf 12013756563) (lf 417811) (lf 139103322218715) (lf 69827176546398)) (node (lf 10805780631) (lf 139650796044462) (lf 6913040483) (lf 3195173)) (node (lf 1351717) (lf 7449731143) (lf 1080992019110461608) (lf 3252619))) (node (node (node (lf 22541666164741) (lf 123159664394326) (lf 22541666164741) (lf 22541666164741)) (lf 4228259887) (lf 119311441764505) (lf 2056403)) (node (lf 29139004465157) (lf 4228276263) (lf 9298167940976811278492) (lf 141304359002337)) (node (lf 51129505521685) (lf 125908377182341) (lf 130307766132933) (lf 3350935)) (node (lf 99517413499013) (lf 1712209) (lf 132507057823949) (lf 126453501706256))) (node (node (node (lf 95117487743109) (lf 138553766936676) (lf 95117487743109) (lf 95117487743109)) (lf 16040452239) (lf 8255152219) (lf 8255135803)) (node (lf 117108257235077) (lf 136351522816152) (lf 123710025162959) (lf 3252619)) (node (lf 14966595739) (lf 647245) (lf 468430992672604198) (lf 3260747)) (node (lf 96218610196615) (lf 1080987069898670224) (lf 69826572574799) (lf 139648178307096))))) (node (node (node (node (node (lf 155655) (lf 117658213859356) (lf 155655) (lf 155655)) (lf 126455515504774) (lf 5704933395) (lf 13503584177088541343790)) (node (node (lf 918828892453707908) (lf 139653412798566) (lf 918828892453707908) (lf 918828892453707908)) (lf 3288719377) (lf 14967087323) (lf 17114816731)) (node (lf 117110136283269) (lf 12819341499) (lf 17114603743) (lf 3178761)) (node (lf 12819030159) (lf 1794253) (lf 131407143297191) (lf 3342673))) (node (node (node (lf 11074084997) (lf 138549740404776) (lf 11074084997) (lf 11074084997)) (lf 15637749897) (lf 121510330785989) (lf 62129856946225)) (node (lf 7674638256168252850316) (lf 132503030833297) (lf 53332555767837) (lf 141304224653501)) (node (lf 14429642899) (lf 1135011022429847708) (lf 53332488618016) (lf 3162395)) (node (lf 10625756950164750401552) (lf 14832738501) (lf 66528037642281) (lf 3178861))) (node (node (node (lf 11208302727) (lf 2031736) (lf 11208302727) (lf 11208302727)) (lf 12685025453) (lf 119311441748167) (lf 9445818464107209818288)) (node (lf 29138736029715) (lf 1482805) (lf 123709890928845) (lf 141304358887647)) (node (lf 1270046982634954770) (lf 4161142816) (lf 57731139264581) (lf 3227943)) (node (lf 55528088969221) (lf 4058707078566841466894) (lf 68727060930661) (lf 3309947))) (node (node (node (lf 84122371432583) (lf 138552827412566) (lf 84122371432583) (lf 84122371432583)) (lf 4228243471) (lf 123709622493337) (lf 137454121795762)) (node (lf 83418980732527781374738436) (lf 4161159190) (lf 53332690001999) (lf 141304224751841)) (node (lf 121506840682637) (lf 56630687948871) (lf 1062977070778040484) (lf 3293509)) (node (lf 1026915284316102788) (lf 12396644407632502292496) (lf 139104127590605) (lf 92369177608216)))) (node (node (node (node (lf 1204359) (lf 131951865233436) (lf 1204359) (lf 1204359)) (lf 26940786647049) (lf 14430150867) (lf 132507192058031)) (node (node (lf 11745239183) (lf 138555109113976) (lf 11745239183) (lf 11745239183)) (lf 62125695672361) (lf 14967070875) (lf 2072701)) (node (lf 47830433718291) (lf 12550824091) (lf 140202699579599) (lf 3244301)) (node (lf 999903581619568782) (lf 5436448837) (lf 1071984270166769830) (lf 3277149))) (node (node (node (lf 11074183301) (lf 123157382692916) (lf 11074183301) (lf 11074183301)) (lf 163831125229612) (lf 990910679573217476) (lf 508967238281003056)) (node (lf 3422724115) (lf 1080961229026295952) (lf 68725718556749) (lf 1153060609606910140)) (node (lf 13745439023113) (lf 516143) (lf 9445746397716005191888) (lf 3326235)) (node (lf 10805780625) (lf 15906480269) (lf 136905372803303) (lf 3342701))) (node (node (node (lf 11208417415) (lf 123159530176596) (lf 11208417415) (lf 11208417415)) (lf 15906218149) (lf 999917878962176198) (lf 1007699)) (node (lf 46732801122323) (lf 3557064724) (lf 123709890863261) (lf 1153061709118554334)) (node (lf 10537361555) (lf 55531042086981) (lf 59930430971973) (lf 3195179)) (node (lf 10773348923201055662084) (lf 14027448463) (lf 68727060930605) (lf 92368640737296))) (node (node (node (lf 92918464454789) (lf 131956428636256) (lf 92918464454789) (lf 92918464454789)) (lf 12819243183) (lf 1008925627905638552) (lf 140754200363224)) (node (lf 99516339626131) (lf 16711590057) (lf 69825364418639) (lf 1157564759124345056)) (node (lf 8117414157133615939732) (lf 1468229558850871302) (lf 1892455) (lf 3227975)) (node (lf 56628003282983) (lf 132505178595473) (lf 1080994217999302828) (lf 117657945423896)))) (node (node (node (node (lf 1409359877) (lf 98967321215016) (lf 1409359877) (lf 1409359877)) (lf 468396903785332744) (lf 14430134419) (lf 140203773452495)) (node (lf 13892968591) (lf 7583703081) (lf 1810525) (lf 8389607516)) (node (lf 5838659603) (lf 139100906021045) (lf 9371954918371161194702) (lf 3227925)) (node (lf 18143888220177) (lf 7315497029) (lf 66527500755045) (lf 3277151))) (node (node (node (lf 1105927) (lf 138550545711156) (lf 1105927) (lf 1105927)) (lf 12483674284) (lf 990910679573102740) (lf 132507192107217)) (node (lf 10134659219) (lf 3959857203) (lf 105181121531399715726917660) (lf 2089087)) (node (lf 17593863946248) (lf 8523341871) (lf 9445746397715736690848) (lf 3277089)) (node (lf 123705863938201) (lf 6376005711) (lf 132506789388457) (lf 3285391))) (node (node (node (lf 1122313) (lf 136353669906516) (lf 1122313) (lf 1122313)) (lf 8707709976289488437388) (lf 999917328870719638) (lf 679987)) (node (lf 29138736029701) (lf 12685058197) (lf 139103053717661) (lf 1148555359906676926)) (node (lf 981886983818403986) (lf 125908377247941) (lf 486445941139456036) (lf 3326251)) (node (lf 99517145063557) (lf 16040845519) (lf 13429788193594314162220) (lf 117657408552976))) (node (node (node (lf 9887797112474236461060) (lf 126459138850916) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 16040452263) (lf 1794139) (lf 8389615675)) (node (lf 99516339658901) (lf 16644473000) (lf 123710025195735) (lf 3187075)) (node (lf 10805797015) (lf 127008023044231) (lf 61029808136231) (lf 3162443)) (node (lf 6912598055) (lf 132506252353681) (lf 69826572574823) (lf 131951596797976)))) (node (node (node (node (lf 4630683653) (lf 123156577386536) (lf 4630683653) (lf 4630683653)) (lf 11879653543) (lf 50583239802948) (lf 1080995317645164718)) (node (lf 2951695233922430500872) (lf 132503030849705) (lf 68725718605909) (lf 141304224768189)) (node (lf 118207768879251) (lf 139100905971869) (lf 53332689952801) (lf 3211543)) (node (lf 6509830173) (lf 14027432133) (lf 66527500754985) (lf 3195235))) (node (node (node (lf 2617434119) (lf 1835104) (lf 2617434119) (lf 2617434119)) (lf 3020201997) (lf 51682885648454) (lf 141303419347121)) (node (lf 14161240211) (lf 12550840499) (lf 123709890977949) (lf 69827176546366)) (node (lf 10268893321) (lf 4228259873) (lf 194620404039779) (lf 3227941)) (node (lf 29140078370853) (lf 5302181903) (lf 1117020816129425576) (lf 3187075))) (node (node (node (lf 22541666230281) (lf 125358687682646) (lf 22541666230281) (lf 22541666230281)) (lf 7449485359) (lf 136904298930391) (lf 2056371)) (node (lf 46731190509573) (lf 4228276247) (lf 9298154428528259072156) (lf 141304358969585)) (node (lf 144131132739452940) (lf 116561924366468) (lf 130307766132901) (lf 3178821)) (node (lf 125906229502117) (lf 62128917192783) (lf 132507057823917) (lf 131951059927056))) (node (node (node (lf 95118293082253) (lf 139653278580836) (lf 95118293082253) (lf 95118293082253)) (lf 8781505959783715618958) (lf 6376087635) (lf 13946306041455445753914)) (node (lf 117110136316053) (lf 4228341811) (lf 140202833862871) (lf 3260675)) (node (lf 10805764239) (lf 745549) (lf 495453140528185382) (lf 3293515)) (node (lf 127005338443943) (lf 1080987069898653840) (lf 69826438291535) (lf 92369446043676))))) (node (node (node (node (node (lf 141838207991812) (lf 123155772080156) (lf 141838207991812) (lf 141838207991812)) (lf 1384489) (lf 6107619411) (lf 13503584176538181550126)) (node (node (lf 9731956871) (lf 136355548954736) (lf 9731956871) (lf 9731956871)) (lf 7583703087) (lf 14832853203) (lf 17114816699)) (node (lf 6641530511650192507012) (lf 12685107355) (lf 140202699612375) (lf 3211529)) (node (lf 855771900466610318) (lf 1794255) (lf 1071984270166999238) (lf 3162451))) (node (node (node (lf 13221568645) (lf 139649252048936) (lf 13221568645) (lf 13221568645)) (lf 8560081976655523119240) (lf 117112149942421) (lf 62129856716849)) (node (lf 7674638256168252850312) (lf 132503030800529) (lf 68725987057741) (lf 141304224522429)) (node (lf 14429642887) (lf 1564735) (lf 123709890961617) (lf 3195163)) (node (lf 10805813401) (lf 15906480325) (lf 132506789404901) (lf 3195245))) (node (node (node (lf 13355786375) (lf 2064508) (lf 13355786375) (lf 13355786375)) (lf 15906250925) (lf 122610110881991) (lf 9445818464106941382832)) (node (lf 46730922074131) (lf 3557179428) (lf 139103322218709) (lf 141304358887615)) (node (lf 1270064574820999186) (lf 4161142816) (lf 59930162520133) (lf 3309863)) (node (lf 55528894341157) (lf 14027448519) (lf 62129722662989) (lf 3342715))) (node (node (node (lf 92918464454791) (lf 139652339056726) (lf 92918464454791) (lf 92918464454791)) (lf 7449600047) (lf 136903762026649) (lf 2039929)) (node (lf 83418980840616371454885892) (lf 3355754518) (lf 69825498701911) (lf 141304224686305)) (node (lf 121508719763613) (lf 56630151012359) (lf 1044961022799544484) (lf 3342661)) (node (lf 1368103) (lf 12396716465226540220432) (lf 139104127590573) (lf 98966247473176)))) (node (node (node (node (lf 9798992004) (lf 136349911810076) (lf 9798992004) (lf 9798992004)) (lf 57727649128485) (lf 14698586323) (lf 140203907735759)) (node (node (lf 13892722831) (lf 139654620758136) (lf 13892722831) (lf 13892722831)) (lf 3288702993) (lf 14698569883) (lf 68727732019293)) (node (lf 1677910023) (lf 16845856923) (lf 14967038159) (lf 3293453)) (node (lf 999903581619536014) (lf 6241787981) (lf 1071983720075411622) (lf 3293533))) (node (node (node (lf 13221666949) (lf 125356405981236) (lf 13221666949) (lf 13221666949)) (lf 1433773) (lf 990910679573217428) (lf 508967238012370992)) (node (lf 1812127763) (lf 1080961228892078224) (lf 51132995575837) (lf 1153060609606779068)) (node (lf 18143619751945) (lf 1040447) (lf 8302034753247350751392) (lf 3178785)) (node (lf 15100813465) (lf 8707854109071898083468) (lf 132506789404841) (lf 3211631))) (node (node (node (lf 13355901063) (lf 125358553464916) (lf 13355901063) (lf 13355901063)) (lf 12684992653) (lf 999917878962176150) (lf 1007667)) (node (lf 15944596496389) (lf 12148170917) (lf 139103322218653) (lf 1153061709118554302)) (node (lf 12550643867) (lf 55531042021381) (lf 57731139018789) (lf 3244331)) (node (lf 10773348927599370608644) (lf 14966972615) (lf 68726792429645) (lf 98965710602256))) (node (node (node (lf 92919001325701) (lf 136354475212896) (lf 92919001325701) (lf 92919001325701)) (lf 16040468655) (lf 1117012018962530456) (lf 2056315)) (node (lf 117108525670547) (lf 16711590041) (lf 12913153249393756520526) (lf 1157564758855909600)) (node (lf 8117414157133615939724) (lf 127008023109831) (lf 57731273252903) (lf 3260743)) (node (lf 2751782919) (lf 132506252353741) (lf 1135039063399170220) (lf 123155503644696)))) (node (node (node (node (lf 2483101701) (lf 1376296) (lf 2483101701) (lf 2483101701)) (lf 468400752277372936) (lf 981902380739747986) (lf 140203773452463)) (node (lf 927837190414786694) (lf 7583703057) (lf 53332555817045) (lf 8389492828)) (node (lf 5838659591) (lf 139100906021021) (lf 1843297) (lf 3277077)) (node (lf 2214830105) (lf 5167947789) (lf 57731273498665) (lf 3293535))) (node (node (node (lf 1543577607) (lf 139650057355316) (lf 1543577607) (lf 1543577607)) (lf 1417261) (lf 1761367) (lf 132507057856721)) (node (lf 12013707411) (lf 3557187603) (lf 105181121517887267174711324) (lf 69827243532351)) (node (lf 17593863929864) (lf 17114325179) (lf 9445746396616225063072) (lf 3293473)) (node (lf 123705863938193) (lf 7449747535) (lf 136904835899561) (lf 3309935))) (node (node (node (lf 13745036271623) (lf 138552693194836) (lf 13745036271623) (lf 13745036271623)) (lf 1433647) (lf 123709622509781) (lf 67076786634802)) (node (lf 46730922074117) (lf 12148056213) (lf 139103053652125) (lf 141304359002361)) (node (lf 1286173) (lf 117111747289221) (lf 468429893160960036) (lf 3178801)) (node (lf 125906229469349) (lf 16040714383) (lf 13429788191944442740780) (lf 123154966773776))) (node (node (node (lf 9887797121270329483268) (lf 131956697071716) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 12819226767) (lf 6376104027) (lf 8523833435)) (node (lf 117108525703317) (lf 16644472984) (lf 140202833862875) (lf 3195139)) (node (lf 10805797007) (lf 117661570228358) (lf 495453140528414790) (lf 3195211)) (node (lf 6912532487) (lf 1080987069898670284) (lf 62129856897103) (lf 136349643374616)))) (node (node (node (node (lf 4630814725) (lf 125355600674856) (lf 4630814725) (lf 4630814725)) (lf 11342766217) (lf 50583239802900) (lf 1144046262788145326)) (node (lf 6493974569610265067656) (lf 132503030849681) (lf 51133398294557) (lf 139105067180253)) (node (lf 10268893319) (lf 139100905906333) (lf 53332622934096) (lf 3227927)) (node (lf 2214797329) (lf 14832771277) (lf 66528037642341) (lf 3228003))) (node (node (node (lf 4764917767) (lf 1867876) (lf 4764917767) (lf 4764917767)) (lf 7315234853) (lf 51682885648406) (lf 9445818464107210014928)) (node (lf 7748434236364146507923) (lf 12148170899) (lf 139103053766869) (lf 69827176415294)) (node (lf 10805780629) (lf 4161142816) (lf 15504023779) (lf 3309861)) (node (lf 55528357437477) (lf 7449862223) (lf 1117024664621465768) (lf 3195259))) (node (node (node (lf 9739988966106397196292) (lf 126458199326806) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 4228243495) (lf 123709622509721) (lf 1859795)) (node (lf 46732801187861) (lf 3422871575) (lf 1826911) (lf 141304358969569)) (node (lf 414348759850500108) (lf 125358017388676) (lf 128108474179749) (lf 3195205)) (node (lf 125905692565637) (lf 62128917192781) (lf 139104396091597) (lf 138548129792016))) (node (node (node (lf 112710479126669) (lf 131956831289446) (lf 112710479126669) (lf 112710479126669)) (lf 1450033) (lf 8255168603) (lf 17114833147)) (node (lf 99516339626117) (lf 4228341787) (lf 15101321431) (lf 3293443)) (node (lf 12819112087) (lf 745551) (lf 131407277777095) (lf 3342667)) (node (lf 127004935774343) (lf 1728595) (lf 69826438291503) (lf 98966515908636))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x224e1b284e50879 0x10fa44ac6710d7d 0x193420e48978802 0x193435f48998d22) (w 0x227606c82c89137 0x1434226489f8566 0x15ec32982e69143 0xea41d281709147)) (q (w 0x16402d8006914b 0xcd40f482e2914f 0x1ce43a781cd045a 0x1bcc37c86f50df6) (w 0x9ec04b48a9800e 0x22b608981309157 0x17b2457c5f50d79 0xe9c16c81d703a2))) (q (q (w 0x1b32458c663084e 0xbc1af48b38cb6 0x1aac216842f0bb2 0xb9245ac40f0d02) (w 0x22e635f88b78c9e 0x22ee28184f90711 0x3a45ec655087d 0x10bc01788bf81de)) (q (w 0x196c21748c1885a 0xacc17248c38d56 0x231e33f86aa918b 0x113a464c401083d) (w 0x47c00748cb8242 0xb22467c11b119b 0x9c410248d181a2 0x235636b88c691a7)))) (q (q (q (w 0x20cc41a85d9105d 0x236629d857691af 0x1fa442284671071 0x2376234883c91b7) (w 0x10ba46fc7e9108a 0x184413e48e181fa 0x23963e0877691c7 0x50a473c67f0d5d)) (q (w 0xc6c35748e9835e 0x8d2475c6db0cfe 0x1b5c33648ed8672 0x20f422f883a91df) (w 0x23ce27f844e91e3 0x10f447ac64d0d75 0x23e633f86ac91ef 0x239a47dc32f0d7d))) (q (q (w 0x165443448fd8db6 0x1c9e3e0872691ff 0x24063ff80fd1005 0xb8a38ec71d0231) (w 0x622130c26504c2 0xacc1654265834e 0x24162e186b09207 0x1b5c4244907892a)) (q (w 0x20a2485c8471213 0x1764359490d81fa 0x24460f382e2921f 0xe043a987990ef9) (w 0x3c40074913845a 0xef41e188f6922b 0x8b438187548787 0x23de206842e8eab))))) (q (q (q (q (w 0x1aba48bc6530aad 0x1a0c11a4919863a 0x247619383469237 0x1c7a465c5111195) (w 0x3dc415471f8f76 0x10ba415c90101ea 0x134c1c4490189aa 0x1c0c391491f8982)) (q (w 0x24862ef86b28e47 0xbc4422492389ae 0x118441d4925902e 0x10ca494c845124f) (w 0x1fe2495c2d90cc6 0x1004210492d8946 0x24c627f8452925f 0x124a499c6770d7d))) (q (q (w 0x132c29649358d02 0x24e62618388926f 0x8b249dc6550841 0x141429a47538ea6) (w 0x133c48c493d835e 0x25060a88188927f 0x10fa4a1c3a50711 0x47400749459136)) (q (w 0xdbc41d49478246 0x199415882e69293 0x10c41d283890912 0x252e08481e7085e) (w 0x20a44a6c2b30591 0x2d40078105129f 0x1034227894b0182 0x254625586949297)))) (q (q (q (w 0x2122460c91f1181 0x254433889538a22 0x255e0e182cc92ab 0x20a448ac1051229) (w 0x13444aa884692b3 0x230440084850712 0x95411a495b881a 0x205c0fe821d0436)) (q (w 0x211c341869d12ae 0xe9c1d4883f12aa 0x1994245838906aa 0x3c07880b71052) (w 0x10bc21680c1005e 0x252c460880112b6 0xddc41c840d0cda 0x1a762c1858100a2))) (q (q (w 0x252e2f886430dd9 0x255607d80eb001d 0x256e43086dd10cd 0xcbc4aec295068d) (w 0x258603c809e92bf 0x1a5c33885c512b5 0x64c1a4495b8d2a 0x29c09e818e92c7)) (q (w 0x4f60c981a30faa 0x1444465865b0da9 0x259e338869492cb 0xb8a4b4c32f068d) (w 0xe9c2f7496b865e 0xf3c246851492db 0x19920c3c18f030e 0x1954164448d8d12)))))) (q (q (q (q (q (w 0x25c605a800e92df 0x25ce1c088e50f5d 0x103446049758c06 0x23ea4bbc05106ee) (w 0x139c4bcc96b0c9e 0x25f633f86cc92f7 0x1d3c4bfc7bb0df1 0x9342f74981800e)) (q (w 0x8d24c1c5630ace 0x1de24c2c3150636 0x25fe1c0800712fe 0x261e35d83310c05) (w 0x147a4c4c01f0429 0xacc163498b894e 0x263e3dd8778931b 0x10f24c8c64b0aa9))) (q (q (w 0x130c249499389ce 0xaf411a499582a2 0x26662f28564932f 0xb8a4cdc65305c5) (w 0xc7c11a499d8566 0x135c49c499f862e 0x26860e185569273 0x63c0c483090675)) (q (w 0x1c0638187008677 0x1c0e20e86510aa5 0x268e07f80ed001d 0x158a4d2c6030d79) (w 0x84a4d3c41d0696 0x26ae2d089a98386 0x1a424d6c4010879 0xcbc4ce49af8ce2)))) (q (q (q (w 0x26ce34086649363 0x26d625280df083d 0x14824dbc46d0cd9 0x128c34a49b98342) (w 0xf1c2f183889377 0x26ea4dec6470c82 0x91c31f49bf8cde 0x111c36649c18c8e)) (q (w 0x1b4c223866c9387 0x271e22c866c938b 0xc9c4e4c1a10685 0x1b4a4e6c9c51397) (w 0x27341bb83cf1396 0x272e2c0858500a2 0x273631f89c10be1 0x80a4e7c3cf06ed))) (q (q (w 0x1b4a4e8c26b043a 0x272c3f449d3939e 0x275634382349397 0x139c4ebc1130885) (w 0x276e0f3897a93b3 0xd244eec295102d 0x27862e6869293bf 0xd224f1c1a113bd)) (q (w 0x1a4a4f2c64704fe 0x25ec42449e78c4a 0x27ae0f3883b13d3 0x16044f589c71071) (w 0x27b6284844e93d7 0x20ca4f5c9cb13d5 0x27be2e185c50c82 0x14924f8c0d30ffd))))) (q (q (q (q (w 0x27bc4d749f387b6 0x1604176821d106e 0x1a424f7c4a30b0a 0x86c2b289f58b86) (w 0x160441b882f0ce2 0x227c4f784a30b06 0x1be400349ef85da 0x195420f49f78df6)) (q (w 0x2fa4fdc2cb13f3 0x1994007868b0922 0x8cc16782d703c2 0x1246346820305e6) (w 0x190432383a10be1 0x170c248856493fb 0x62a248c6710d22 0x139c4d649ff829e))) (q (q (w 0x106428b846c935b 0x20fc2e288429403 0x8bc13589fd1407 0x272c4f589ef0406) (w 0x161434680510fd2 0x6844af49fd8b02 0xcbc4ae881a940b 0x1a42503c1a112f6)) (q (w 0x27ac251867113fa 0x12424fec9cb1092 0x21245008449088a 0x128c4f7866d13fa) (w 0x160402889cb13d6 0xd72224c7e90b06 0x104c2464491873a 0x272e01881e2891b)))) (q (q (q (w 0x26ea4f5c7550f71 0xbb441449ef8ce2 0x28061ca869093fb 0x20a2504c0c10845) (w 0x7f411a4a0b81b2 0x283e0a78234941b 0x8b2508c34f107d 0xe9c1ae49819302)) (q (w 0x1a2c11982029427 0x105415f83850cca 0x1594018800f06ba 0x84250ac0510ac6) (w 0x210c3e8829500ba 0x9ac05188170423 0x1b7411a8a1784e6 0xea43328a150d0e))) (q (q (w 0x1cc20a82bf073a 0x75c0ee800f06ba 0x158c2b280310376 0x285a50ac05103ce) (w 0x17bc11a83ad0742 0x21240f386dd0d0e 0x1cc20a82bf0cca 0x6ec0ee81e1001e)) (q (w 0x212250bc68d00a2 0x8bc2f78a198dba 0x285c2b383a70406 0x1a340288a1505da) (w 0x6ec1a58566942b 0x286e32782c8942f 0x20a450ec69501b2 0x128c50e4a1f8946))))))) (q (q (q (q (q (q (w 0x27bc50a8a1e9443 0x10643f485830b02 0x28743f44a158892 0x1d3c1164a1f8946) (w 0x107c32686908e9f 0x289632786909447 0x1714511c4a31445 0x154a513c843107e)) (q (w 0x28645134a298c96 0x289e3bc83809433 0x285422489ef1431 0xc6418982349433) (w 0x28b632686949457 0x19cc3484a2f883a 0xf741ef83811463 0x1be637c86fb0ef2))) (q (q (w 0x149437c88a7042d 0x280c0d085a1052a 0x1b7441f8843102e 0xbb442484a303ce) (w 0x28644f78829018e 0x1fa42248a15143e 0x19fc4e1866c8df3 0x1de642488470df7)) (q (w 0x142c453c1510925 0x16043bc49c38d0a 0x15923bcc90b0b0a 0x86c1c482350bd2) (w 0x1b3410186850d0e 0x19b44e2844704e2 0x1294211421b80a2 0x242e018835c888f)))) (q (q (q (w 0x148a4d5c2951355 0x6a40544a158342 0x287e06988009433 0x26c2039c02500e5) (w 0x20a437c877903ce 0x3644f84a3385da 0x2ee05d82c293e3 0x1bcc37a870500c1)) (q (w 0xf8c3e84a35800e 0x28e62848388946f 0x1592188c14f0621 0x6841a44a3b8bce) (w 0x1fa451fc295147b 0x290e51988171483 0x25aa522c0d912ad 0xe2434086650562))) (q (q (w 0x80c13586410bbe 0x19b422286e303ce 0x160402888430dc6 0x11161b785830b0a) (w 0x25ac523c64f0d7d 0x28cc52184449493 0x1a222c6f90ef2 0x211a379c6f50de6)) (q (w 0x4d2222c6f9088a 0x129420f46f58342 0x1de625285208df3 0x1004519c1130881) (w 0x1b52525c3631487 0xd22526c6850a16 0x28b420f4a4f852a 0x1072529c4a314a3))))) (q (q (q (q (w 0x19344d34a558696 0x1a5c34a885d0b86 0x43c09a495b92b6 0x292c251895a94af) (w 0x11143f485830b02 0x22b2224c8470892 0x292e06c895b8342 0x20ea52cc1510711)) (q (w 0xd8c4c94a4b9496 0x100422486d71092 0x21841768a0694b7 0x292c4148a5b10ce) (w 0x11240f386d70dc6 0x1b3a224c7e9088a 0xc9c1744a078cfe 0x160422489b69497))) (q (q (w 0x111628b8419088a 0x27aa224c9db1091 0x1afc13386030656 0x35409b49b78d76) (w 0xf3c4be89e894b7 0x1440f3843706ee 0x116441d49e98b0a 0x11144f48a5d9072)) (q (w 0xb9a4f4c5810cda 0x111441c4a5f8566 0x298e273883a94c3 0x29960608495085d) (w 0xe94533c4bf0711 0x299a534c431085e 0xbc2168a6b89a2 0x113c53480b5001e)))) (q (q (q (w 0x1441b78459081a 0x113a531c4df14c6 0x298c4bc4a6d881a 0x20ea4bcca6103ce) (w 0x25e44844a6392f6 0x1034534497993d2 0x205a4f4c37708b2 0x10440074a6985da)) (q (w 0x110432a82e694df 0x29ce1ad856694e3 0xafc36a800f1296 0x29d632a84409297) (w 0x29de1a482951085 0x20ec53cc11314e1 0x29ee3f481e706c6 0x116420688c10649))) (q (q (w 0x25e40288a7b06de 0x1a72460c233045e 0x1a76222836f08b2 0x19ac36984491291) (w 0x1441bb83cf0b0a 0x29f6018800e8893 0x10d4331841105b2 0x1442248915085e)) (q (w 0x29fe34e88c104e2 0x252e32e82cf1295 0x196c32186d50dd9 0xc40f084310be2) (w 0x29c0b280a29503 0x10c42b086430422 0x2a0400781e50822 0x252c16c81bb00e6)))))) (q (q (q (q (q (w 0x29fc26d84490cda 0x160c2c2858103ce 0x25e417689150fd2 0x9cc1178a690a2e) (w 0xe0c460826b04e2 0xddc1e783c7070e 0xbb410180510d3a 0x1ce222883900a2)) (q (w 0xdda0b2c14d02d9 0x1f4052421180a2 0x11263278694888b 0x1ef4392469d8592) (w 0x84422c89768e4b 0x8441b78a7a8423 0xacc468880114c2 0xa9405242118fd2))) (q (q (w 0x23461ad84349183 0x209a48ac4950d29 0x21224a5c81b09ce 0x53405f497789ce) (w 0x1cc108882892f3 0x84619b86d480e7 0x27c053807f07ed 0xbbc4144a618366)) (q (w 0x105a53dc07314d3 0x12944644a7f817a 0x1ac0504a8181be 0x2a164e585629507) (w 0x79c543c9b11091 0x118433686d71513 0x2a2e53d80730b02 0x298a546c6e30c8d)))) (q (q (q (w 0x2122531ca8b03ce 0xf3c531890912fa 0x16140288a8b06ee 0x2a2e0a8816c94c7) (w 0xb22531ca63108d 0x17143484a8f81be 0x1a2c53f86649523 0x61c0c483090176)) (q (w 0x2a4e4f5860294ff 0x2a56255819d0a41 0x199254bc67111f5 0x29fa187c30f061a) (w 0x2a3c0848813034e 0xb1434683630882 0xacc42c88670802 0xe04472879294ff))) (q (q (w 0x2a0a54cc4f311cb 0xc1c1914a8380f2 0x84634382108647 0x62254dc1a30fa1) (w 0x2a0c00788cf029a 0x2a761e783c707a6 0x14454d83771002 0x2a7e0ce819300e6)) (q (w 0x2a0440080511539 0x20ec0288377035a 0xa5c1a24a8180e6 0x1f441f18524868b) (w 0x2a864218a630946 0x2a82551c2930691 0x2a2436e8a9f1502 0x2a7e26d842e9503))))) (q (q (q (q (w 0x1f4a550c64d0879 0x6740d18803153a 0x4245384a9d8326 0xd2454e8376954b) (w 0x1444298819052a 0x69c09f8a9e953b 0x2a941bb8383031e 0x1b5432d8685153a)) (q (w 0x19ac101827304e2 0x1441b181e705e2 0x1a3403985170b0a 0x298c5408a890dba) (w 0xf1c09e83489503 0xa54139827106ee 0xbc44e8881b0406 0x1cc0288a8110c2))) (q (q (w 0x1444e78a890dba 0x80c1388964827b 0x4f4028846105e2 0x29ec03985851512) (w 0x63408d8154827b 0x273e2e1869692cb 0x80a53dc66f0d29 0x1cc0288a8185e2)) (q (w 0x2a762738a969513 0x19b254fc4670cd9 0x2a7c4ed884b08c2 0x27164e289d293b7) (w 0x274e54f89db10b1 0xd8c33389ad1251 0x9c44e289d30cda 0x1cc09e8a8900a2)))) (q (q (q (w 0x20da494c5810b0a 0xe1c1e782ef14fe 0x24a4336846106ee 0x9cc1388a9f138a) (w 0x1cc531813d1512 0x160c2c080510a2e 0x11a433640738b0a 0x9c4540413d90e6)) (q (w 0x4f6028813d138a 0x14410182711389 0x1fbc53c885a9253 0x64c48a8532938b) (w 0x1b4c1938343122b 0x27141bb83cf078e 0x100442b49c586c6 0x21c443284631466))) (q (q (w 0x19fc33689c50ff2 0x1441b181e70cde 0x271428286cc938b 0x274e2c2858100e6) (w 0x274c3f789d710b5 0xd8c4e286cd09be 0x27162c0858500e6 0x21a44e9c5c50d25)) (q (w 0x26f422e886d10e2 0x1a144ea821b0cda 0x1bec28886cd0cde 0x24a40fe89c506de) (w 0x160c2c0805113a2 0x4f442480730b0a 0x4f62c0858500e6 0x63c0c583d314b1)))))))) (q (q (q (q (q (q (q (w 0xe9c2b2421b9176 0x160e1a584348b03 0x4f442486df1079 0x1034218413d80e6) (w 0x24a60cb83488df7 0x19024e2c6530aa9 0x15da4edc6470742 0x2322531c4410ca2)) (q (w 0x2a060698a7f8962 0x29a544c0950319 0x17d435d4aa5811a 0x2aa6258841e954f) (w 0x2aae2d4853f0b15 0x8d2556c07d02e5 0x13ec2264aaf8c2e 0x104c27a844c9563))) (q (q (w 0x2ad602e87d09567 0x15e255bc5050da1 0x1f043af4ab98a76 0x2aee26e852c8ebf) (w 0x5ca55ec3d10c3d 0x19442bd4abf8496 0x2b0e33886ba9583 0x14d2562c3e90a69)) (q (w 0x13ec29a4ac789fe 0x133429b4ac987d2 0x13d425e85309597 0x2b065608440959b) (w 0x5b2567c45714d9 0x16744204ad1829e 0x2b562ec86ac95a7 0x10c256bc0470b15)))) (q (q (q (w 0x19643674ad981fa 0x2b662068ad895b7 0x21256ec3a10a6d 0x1c040034adf875a) (w 0x16942d188768e03 0xc96119832495c3 0x113a571c4b10d2d 0x17d43164ae589fa)) (q (w 0x2ba62f986d495cf 0x2bae14a82930fb9 0x1ac2576c53b0af5 0x131c2174aef8cde) (w 0x2bce26f853095e3 0x161a57ac0df1551 0x156c3554af78a7e 0x2bee33886bc95f3))) (q (q (w 0x1b4c368861113a9 0x1b34342838895fb 0xe044c7876095ff 0x17142e5898f86a6) (w 0x2c0e2d288429603 0x844582c8ed15f9 0x19642b44b078c12 0x8d419b86d09613)) (q (w 0x246c3574b0b93aa 0xa412581e4961b 0x22ae1eb88aa8053 0x2b6205dc30d0175) (w 0x6cc541430d88b6 0x86e0d5821a9507 0x1a1e1c4ed0785 0x1bdc00346ff8dfe))))) (q (q (q (q (w 0x1e37e80068def 0x8b237ec74b0459 0x1d44116474b8e9a 0x1d363ba8380845b) (w 0xe023a8c7770701 0x1df41c047758ef6 0xe063bf83808eef 0x14f2205c7870815)) (q (w 0x1e8c29e477b8f3e 0x1dfe3ce853c8efb 0x19f229ec7a10a79 0x1f1c33e47878f86) (w 0x1e7e3df867c8f3b 0x1da233ec7c50cf9 0x1ef437e47698f7a 0x1d363de874c8dfb))) (q (q (w 0x1c4a205c7bd0815 0x1f0439d47138f82 0x1e863e087a68e77 0x1d2a37bc7c10ded) (w 0x1f043a8474b8f82 0x1dfe3e0877e8ea3 0x1c223cfc7c10f3d 0x1eec38a47098f76)) (q (w 0x1cf63dd873c8e2b 0x1d823a2c7bb0e89 0x1eec3b647618f76 0x1dee3dd877a8edb) (w 0x1d8a3d1c7b50f65 0x1ed43b747638f6a 0x1e3da80068edf 0x1dd2116c7b50459)))) (q (q (q (w 0x1e6438747758f6a 0x1c663cc87188e1f 0x1cda395c7990e55 0x1e643b247378f32) (w 0x1dc63cc87708ecb 0x1e3a3c1c7990f05 0x1e643cb478f8f32 0x1bfe3cc86fe8f2f)) (q (w 0x1d023bbc7990eed 0x1d6c39647418eb6 0x1d263ad87488e5b 0x1c6a385c75b0e15) (w 0xe1445a471b8eb6 0x1e660e185588eb7 0x1e9e0e18917058d 0x20fa3d9c5010711))) (q (q (w 0xad44c047b58b46 0xb240e087bb856e 0xa8c19047bd859a 0x1acc35586490d06) (w 0x18fa3dfc5b50bb2 0x1eca3e0c5db07de 0x94435747b389ee 0x196c3e2c5ed0f87)) (q (w 0x10bc21a87c7874e 0x190245ac4c71186 0x2b662d789178c12 0x21fa587c59f107d) (w 0x1aaa588c5950b3e 0x29bc47047c58f8a 0x10b41d387c494df 0x2c560e182c69627)))))) (q (q (q (q (q (w 0x2c5258bc34b0865 0x1af258cc9d30c9e 0x19e447d4b1b8be6 0x2c7e288897c963b) (w 0x2c862aa864b0d21 0x2c8e202840312fd 0x1492592c0d3026d 0x9342f64b2787be)) (q (w 0xb22594c4d7049b 0x91c48d493b9276 0x1b42595c6b30d5e 0x17cc3164b2d8cfe) (w 0x42c4fb4b2f8b86 0x2cce0f885789663 0xe02499c4e31265 0x51a59ac3dd07be))) (q (q (w 0x33c09b40af815e 0x2ce60f88ab8966f 0x241e29289070c61 0x2652188c2bd0621) (w 0x265634085090826 0x2fe20a8125017d 0x2cee076814d057e 0x175a045c08b0711)) (q (w 0x1c0259ec7770f56 0x4d406b80c7021e 0x31c0984b3f826e 0x1643804b418216) (w 0x2d0459f8b4380b6 0xae408582e49683 0x7bc0f487550e02 0x86410b81c5037e)))) (q (q (q (w 0x2d1e15d82e4968b 0x2d0c5a24b498216 0x168443c4b439692 0x125c20e48798b4a) (w 0x2d2e2718520968b 0xe225a6c5111659 0x19541724b4f8a0e 0x2d4e2508b2696a3)) (q (w 0x2d2a5aac0070e2d 0x7141a84b4b8936 0xd7a5abc5530aaa 0x20025acc3a70062) (w 0x7c42bd4b5b89aa 0x2d7e081842e96bb 0xeac3574b6189aa 0x2d96082842e96c7))) (q (q (w 0x1bfa51cc50f1471 0x17d42bb4b678186 0x193c1714b698a76 0x2db60f782e696d7) (w 0x18aa5b7c495083d 0xefc3154b718b86 0x2cc60878b3096e7 0x274a5bac4a30a49)) (q (w 0xac1af4b778ce2 0x40c0b984330752 0x2dee287845296f3 0x3a5bec6750d29) (w 0x1af25bfc125024e 0x1bca5c0c25b04ba 0x154409a8215007a 0x107402e80d7018e))))) (q (q (q (q (w 0x1e0c20183e7083e 0x17543d287ab0e9a 0x14942908391076a 0x2e163a887809707) (w 0x16409a803d0429 0x2e165c283e6970f 0x2e263a687a50ba9 0x2e0a5c5c23b0722)) (q (w 0x2d043c24b838476 0xed41a6829307ce 0x2e0c38185250a42 0x8525c1ca3f0342) (w 0x8ec5c44b8d80b6 0x9645b58b809713 0x742ac4b6b84b6 0x194c10482e2971f))) (q (q (w 0x17525c8c5530ab2 0x1c043b34b938476 0x2e5e00e8b9586a2 0xb9a5ccc6d912f9) (w 0x4da5cdc1350416 0x16c2ac8b9d803a 0x42c08786f7038a 0x2e4c5ab86531736)) (q (w 0xf9c3c0875f0f42 0xcbc1c68b90973f 0xed451f8b851716 0x1b645964b8b89c6) (w 0x1b441938b909743 0x1b6433f838d0722 0x2e2c4218849173e 0x137c5c18a3f0526)))) (q (q (q (w 0x6842928521076a 0x2e2e329857a9707 0xba25c1cb83108d 0x1a5a5c8c25b04b2) (w 0xd343814ba38ba2 0x1e0c1f34ba58b9e 0x1a425d4c753174f 0x2eae2e7838d1452)) (q (w 0x14945d583b51751 0x6845d1828116fa 0x2d565aa80e69753 0x2e0c51f82931751) (w 0xfc2bd4b839372 0x97412c8ab89753 0x16c06b81369757 0x2ebe29d8554975b))) (q (q (w 0x107c211834d1645 0xee41df85769763 0x2e7602d8b9c9767 0x4dc09a80ab0e01) (w 0x2ea25dac20d038a 0x14444484ba9807a 0x2ee619382e2976f 0x154a5ddc6090c8d)) (q (w 0x7145c74bbd8a76 0x1bcc5da8b8c971f 0xf9a5c6c7a50f5a 0x15625dfc37f06fa) (w 0x12da5e0c3930732 0x1e345e1c0c70186 0x2f16513877513ee 0x2d5e5ab841b0aa5))))))) (q (q (q (q (q (q (w 0x2f1e16c865d0d5d 0x39a5e4c3991711 0x8b425084a90e2e 0x2ac1a1832b1226) (w 0x8340e28135026e 0xa2414081a1058a 0x26925e5c4e908ee 0x244c3a8832b0f5e)) (q (w 0x2f042aa8baf0c96 0x11dc2748bc91796 0xa241408b83147e 0x2e4c3aa87ac934b) (w 0x125c24d80e69797 0x2d5c32586ba979b 0x1d9c5e68913076e 0x2f2c11687550e2e))) (q (q (w 0x4dc05583430656 0xb1410681c5026a 0x148c1c782890502 0xcac4994b578342) (w 0x26da5e4cbcb1792 0x2f242aa8baf0c96 0x192c5e58554936f 0xedc36086bb0656)) (q (w 0x148c5ab838f136e 0x6845c18a3f134a 0x1afa4d2c2890502 0x11dc54c49b78cf2) (w 0x2f2620d8b9696af 0x12da5e7c3990aa5 0xd4406187610f16 0x155a5e8c41b1792)))) (q (q (q (w 0x4c432982bb1792 0x2e6e5e08b871736 0x1d425e4c53b1751 0xf9c3c08713179a) (w 0x2f3620684328e27 0x15625abcbc116ad 0x1d7c3d083511726 0x1c4c1f380c70f02)) (q (w 0x4c45e08b570a46 0x2f0a389c13500b6 0x2e4c3d58b8d0f1e 0x1c4c1bf8bd10ab2) (w 0x4d4098805b0416 0x210a389cbc1170e 0x19fc424475f8db2 0x2d5e19383428f43))) (q (q (w 0x1b645a64b8d965a 0x2f46194874e9787 0x42c08789f70686 0xa0410681c5026a) (w 0x106c09b4bd38512 0xca4171820b172a 0x15642aa86530ea6 0x1c0437f87ad1726)) (q (w 0x2f565e082890502 0xdfc23b8b9f0a45 0x2e4c3d5878f096e 0x2e7409b8559019e) (w 0x42c5ea805b175a 0x2f4c5c38bc10e26 0x26945c18a3f058a 0x1aaa389c2930342))))) (q (q (q (q (w 0xedc35d49a58b86 0x1a4a5cec4e90a46 0xcac1a14b9f8ba2 0x2f4e5ce8913175b) (w 0x152634785490cad 0x15225eaca290d25 0x1bf41a18bd505fa 0x1d8c25184a706a2)) (q (w 0x39c38887170816 0xa0409a81370156 0x8e410681c50342 0x128c2558499058a) (w 0x8360558b5481cf 0x82c329832905c5 0x1bfc09b85570ea6 0xa24140820d172a))) (q (q (w 0xb841a1420b8216 0x2e6c105805b042a 0x129c16281a1170e 0x1c4c07384a30956) (w 0x295a073c83f1706 0x6c10a420b80b2 0xbf611d8696841b 0x1b4436a86090de1)) (q (w 0x39e07383488817 0x1c4e20681030865 0x1562073c1a101cd 0xe4438147178376) (w 0x154434b4703871a 0x295e27486be8ec7 0x136a5c1c6790d79 0x25f25c3c431074a)))) (q (q (q (w 0x178447c4b958c1e 0x2925ebc31b1737 0xf625ecc08f07da 0x23c1f6860b06de) (w 0x13543ef4bdb8a1e 0x1b6447347df8f96 0xe341c8889897bb 0x2f861c8891297bf)) (q (w 0x1d4a073c7b501cd 0xd1a5f1c2810512 0x1b645eb4be58662 0x39e073884497cf) (w 0x2fa622a865f0b0d 0xa2448985cf0d21 0x13a427183470502 0x2fae5be832f0ce2))) (q (q (w 0x10725f6c6590da9 0x1a0c3584bef8806 0x16c02c8bb097e3 0x1a041c44bf381a6) (w 0x2ce41dd857a97eb 0x2fde0f8853b0b2e 0x1e145df87031709 0x5f405147039682)) (q (w 0xd8c229417d8152 0xe941af4bbf8212 0x3c45fcc42f0862 0x6a40504bfb8016) (w 0xe1c04783ed09b6 0x1b744b3884897fb 0x2ff41bc85ad138e 0x2ff624a85170d1a)))))) (q (q (q (q (q (w 0x26145ffc6830d59 0xa9414f8639046a 0x271c04783ed0146 0x2ff442386e313d2) (w 0x10bc21883a50056 0x13c5fd800f020a 0x103422c844f089a 0xcbc5f588948c73)) (q (w 0x26f42c349e98946 0xa9436686590d0a 0x1b742d68b070c12 0x1c0e2cb870297f7) (w 0x149438183b50a41 0x27a44248bfb1082 0x2ad402e86230946 0x25f413c8b0a97f7))) (q (q (w 0x2f5e5eb8bfd965a 0xe225a0cb410701 0x1c0c2924c01932a 0x300e6008bdb1082) (w 0xe2c2508bf31002 0x188c27484e31682 0x30025f9cab500ba 0xec43598c058bbe)) (q (w 0x12844008b41063a 0x24cc2908495094a 0x21241978bf3180f 0x2fec42386e317ae) (w 0x15407386391072 0x2e1231cc83f156a 0x17f4290849b0952 0x16b44208b39142a)))) (q (q (q (w 0x2d844e388010b22 0x174311840d08b2 0x2e1654b88470dc6 0x1b8c5c28c071071) (w 0x21241978a97108e 0x39c31c84df0a22 0x17843564639907e 0x10c25c2c235130a)) (q (w 0x4d24a1c42f1286 0x103422c844f0212 0x1b3432c858897e7 0x2fee2d686dd0c12) (w 0x301e36686590b0d 0x16b45fd860900e6 0xce457e4bfb8dba 0x82c5da82149813))) (q (q (w 0x138c27483811686 0x39c5f988389687 0x17cc55c4bb58c72 0x7c42cb83270da6) (w 0xd1c149870297e7 0x128c2908525076a 0x21045f98bd7108e 0x1c0e31186dd17f6)) (q (w 0x300a5f5c4a317d5 0x211c5a1838b0942 0x200431184e917d6 0xd1c14987d1164a) (w 0x193c4b54b43865e 0xcbc5a18a4897d7 0x1a442e78b409687 0x2fce49984a30ce2))))) (q (q (q (q (w 0x2fa6305894917d1 0x2004600838b1681 0x2fcc59288471683 0xedc3604bf39266) (w 0x2fa45f984e9142a 0x2d0c2c885971082 0x212419782e90212 0x25242c64a158e06)) (q (w 0x2c945a04b438c16 0x248c6004b2589d2 0x1de44008b41863a 0xcbc49986e3164a) (w 0x2c944f48846964b 0x7c442085ad1686 0x1c0c4248a1503ce 0x13ce23b84f28e07))) (q (q (w 0x20fa4f4c4031689 0x18e45da80e70e06 0x1c0e19789528c73 0x28562068459085d) (w 0x137c3818a4912a5 0x2c9636e89c68e07 0x2d0e400867112a1 0x250c3718103108e)) (q (w 0x16b4284850f138e 0x39c22c840d1082 0x1c0c0f889531072 0x1b8c5a047038c72) (w 0x250e42388010a1e 0x250c5a0c4a30a41 0x1c0c07384df0ef2 0x1b5c47c40e78c72)))) (q (q (q (w 0x1c0e36b8b2c8c73 0x18c24a1ca3f1085 0x39c4a14b458b8a 0x2ed61f0852481cf) (w 0x22e2073c1a101cd 0x9d410148b9865e 0x18725f4c58b0b0e 0x2cb44be8bf384f2)) (q (w 0x18e65b186389807 0x1b3a605c415001d 0xa7c4ea8235066e 0x183c4e64c0d854a) (w 0x303e03f8172939b 0x30462ef84d1118d 0x1844609c3390d9d 0x39e073883a982b))) (q (q (w 0x19b2606cc0d0c8d 0x10ac16c4c178dba 0x30662a6841c8857 0x8d260dcbab068d) (w 0xd7a60ec2a3053a 0x2ecc2914c1f874e 0x3086020836a9767 0x174c1a987650f55)) (q (w 0x173c1a688989847 0xcb40fa82e2984b 0x30a60fb82e6984f 0x1d4c3a786ff1662) (w 0xedc1d985769857 0x840524bb39766 0xa3c1a44c2d814e 0x30be283844c851f))))))))) (q (q (q (q (q (q (q (q (w 0x30c61a780d70845 0x1ad42c3813d0b11 0x30ce1e88378827b 0x12e41c4457f8afe) (w 0x174a61bc4c5186b 0x7e261cc6fd0f4a 0x840424c3b822e 0x1de261ec0a5014e)) (q (w 0x9dc04b4c3f833a 0x2b0a620c18b0312 0x1b9c3554c438bea 0x311e2638434988b) (w 0x1f12624c5d90d55 0x5340074c4b8ab6 0x313e2bf86cc989b 0x314622f812111e5))) (q (q (w 0x15aa56bc04515ad 0x167c4114c538bb6 0x1940074c55903e 0x113c1e7837898af) (w 0x316e2fa86c098b3 0x3176018855f03c9 0x317e379875d06a5 0xdb2630c07d0151)) (q (w 0x7742b24c638776 0x1cc2c44c658bba 0x14fc2b240738b0e 0x16a429f856298cf) (w 0x31ae206845098d3 0x31b62d4853f00e5 0xf12637c5fb0d75 0xe0c26c43c38786)))) (q (q (q (w 0x31c622b88f6878b 0x1552639c4c70d65 0x148263ac53b0b26 0xd2263bc49909c2) (w 0x11f420f4c7985fa 0x14fc332447d88ee 0x10b4017842e98f7 0x31fe068813098fb)) (q (w 0x111a640c1a10261 0x279c35e444781a6 0x320e2738c3e93cf 0x63a642c6110da5) (w 0x2382643c6d304f6 0xfd429948e188ca 0x1b32645c6e71913 0x116c4654c8d8c12))) (q (q (w 0x14043694c8f881a 0x10ca649c60f1923 0x14143694c958ac2 0x183c28986d2992f) (w 0x326e26a86b09933 0x50a64ec67f127d 0x327e07981730042 0x24fa650c67f1829)) (q (w 0xf3c2284ca38dca 0x11642274ca5889e 0x32a606988ac994f 0x32ae21783a50861) (w 0x22825c3cb87085d 0xa4c1a34cad86de 0x32c62d6866c995f 0x19b2659c32f0d79))))) (q (q (q (q (w 0x131421a4cb58b52 0x32e60d88534996f 0x32ee226804f089d 0x114a65ec3a70bd9) (w 0x32ea65fc12706e2 0x1152660c40d08b2 0x1ba43364cc3824e 0x17642b24cc588ba)) (q (w 0x33260268450998f 0xb92665c1ab0a61 0x333e1598ccd865e 0x14b2668c2d30ac9) (w 0x156c3364cd38a06 0xd7a66ac8c3188e 0x63a66bc5d90bbe 0x2fcc3684cd9823e))) (q (q (w 0x7c44bd4bf38d9a 0x336e06082c892f7 0x24021b8c37108a9 0x103422d8cdd81ee) (w 0x338632d86ae99bf 0x1aca671c65b1975 0xacc32b4add95ba 0x339e0cb834299cb)) (q (w 0x14b2674c1af0a6d 0x17645ff4ceb89fa 0x33b6136864497ff 0x159a677c2530bdd) (w 0x65c0984cf18a7e 0x33d6281852e99e7 0xd0249ac4f51269 0x1a142494cf7865e)))) (q (q (q (w 0xf2c3694cf989ee 0x196c3554cfb8792 0xe741d0842d19fb 0x34060898cce99ff) (w 0x32ea65cc5051971 0xa543174d038826 0x341e07b8a149a0b 0x34261f9807f0151)) (q (w 0x2b52685c31d121d 0x3282686c67f063a 0x1b645eb4ca18db2 0x343e060894c97af) (w 0x1902688c1bb0ad5 0x6741a44d138c26 0x345e0ce83429a2b 0x50a68cc60f0c8d))) (q (q (w 0xde42264d1b8242 0x347e67d86449a3b 0x23da690c4a30839 0x27b2691c0fd08b6) (w 0x104c22749ed8826 0x349e2e186309a4b 0x1aaa694c1a30691 0x34ae33f85d90db2)) (q (w 0x10b2696c2630c09 0x1b6c4634d2f898e 0x12543584d31898e 0x2e562808b949a67) (w 0x1b841c183e91399 0x34d645e82e6939b 0x275451583370621 0xa9414f8311846a)))))) (q (q (q (q (q (w 0x113c1ba8c0a9a6f 0x2ac4c04c0b88a6 0xb8c61382e70652 0x183414e86409a73) (w 0x110269dc6b3133e 0xcd44894d3d8802 0x118c3364d3f8666 0x158c12489ca9a83)) (q (w 0x1aac32c85651397 0x350e37185d9121e 0x351606680e10e01 0x2926a3c4a3145d) (w 0x24d26a4c24704a6 0x55249ac4bb0826 0x1b6c55b4d4b8612 0x44c45e82e49a9b))) (q (q (w 0x353e1828234917b 0x354635786ab04a2 0x30ba3ddc7bb0591 0x352c0c44c2f8826) (w 0x354e20d894c9a97 0x7326aac5e90ad1 0x1bfc39e811716da 0x1e726abc7530e9e)) (q (w 0xb2444b8d4508fe 0x356620085730cae 0x12b46adc23f0d2d 0x351437f83810ea6) (w 0xb2416380e1019a 0x195c23f83b91ab2 0x225c2008d3d0ae6 0x9ec1eb861c9ab3)))) (q (q (q (w 0x357e6ad82c69abb 0x45c17380410881 0xcbc27389449ac3 0x358e3bb867c928b) (w 0x10fa6b2c49512cd 0x170c2aa4d6789be 0x35ae3b687b09ad3 0x348a47ac8f5087d)) (q (w 0x7841ae4d6d898e 0x35c60ee8a3a9adf 0x2d326b9c20705f1 0x18245034d75864e) (w 0x34a614b8d289aef 0x35e62f984df0da5 0x1b546bdc65b08a9 0x35fe25188c89afb))) (q (q (w 0xdda6c0c5d30d25 0x182409e4d8387a2 0xeb412985ec9b0b 0x1843858b349b0f) (w 0x362e32d84329b13 0x2a922c1c0c10b05 0x14da6c6c0710536 0xe3c25b4d8f8792)) (q (w 0x364e27389b89b23 0x2e741d9864d1325 0x36561ed8522973b 0x2b726c2c5ad1b09) (w 0xfd429a4add8996 0x115c57841b98372 0xeb46774d97881a 0x329e2068ca699df))))) (q (q (q (q (w 0x2bb26bbc6d91aed 0x165455c4aed8b2a 0x2f262ca8bc89b33 0x343267fc39f19fd) (w 0x12fc3ad4d0d8db2 0x2da62c98b688eb7 0x30926cdc595175d 0x19fc31c4c25895a)) (q (w 0x36760cf8cae8c73 0x34ea6cfc2910691 0x8bc1574d3b8b5e 0xe0c1fd42ad855a) (w 0x165c59c42af87fa 0xff636b863887f7 0x350a31cc4ad1749 0x12b45ef4b398b66))) (q (q (w 0x16742d18874974b 0x125c250838097bf 0x268629d89a09a87 0x342a5b3c0cf16cd) (w 0x196c64a4d0b899e 0x135435786b3178e 0x10ca64ac103063a 0x2f1c359865b16b2)) (q (w 0x1354081831d1232 0x3686569881696b3 0x1acc6d1cd8702e5 0x1d3c2e486049b4b) (w 0x1b6c4be4da78f62 0x32263708c889b53 0x1aaa6d5c2a50c91 0x6ac0b94b6f96de)))) (q (q (q (w 0x130c48c40298052 0x1e0c3d54dad8d02 0x36c61d386b29b5f 0x15946d9c3a51215) (w 0x102408684409b6b 0x11be23785309b6f 0x96c4cdc99b0af1 0x157c1af4db984ba)) (q (w 0x44c099455f8062 0x178418d86b29b77 0x36fe26583889b7b 0x117c0dc4dc18976) (w 0xd944bf41b989fa 0x1d443c984f09b87 0x371e20984549b8b 0x63c0c881a702a9))) (q (q (w 0xe0424e841c9b93 0xb9a6e5c70118be 0x10726e6c1150576 0x181a500c4ad1402) (w 0x1c440714dcf84c6 0x8e40e74dd18de6 0x375639c81ce9ba7 0x210a6ebc1131a69)) (q (w 0x1b0c3324dd9961e 0x376e30b86d48d87 0x163a4c8c99113a5 0xf8c4214aaf955e) (w 0x363e6c785309bbb 0x37426efc6d712f9 0x37860898115022e 0x14ca6f1c4fd08a9))))))) (q (q (q (q (q (q (w 0x31ba6f2c3ef099a 0x115c6974c6f8c9a 0x37a60cf828e9bcf 0x353a544c3391511) (w 0x5ac0b68277049e 0x462132c18b04ca 0x9de17282e3007a 0x10e021804708a5)) (q (w 0x2c27f81251815 0x19dc27586ba9a9f 0x22de45b86bc8d77 0x244a6f5c77306d9) (w 0x22726f6c4eb09da 0xfac1c44def856a 0x14826f9c3f11be3 0x19b26fac523071e))) (q (q (w 0x1d1c0fc4df78dc6 0x1dd43c64df98dfe 0x37f66a283809bf7 0x1cfa6ffc6f30e09) (w 0x380e0e68e018dfe 0x358a702c4ed0d81 0x358e32b8bb108f6 0x25fa703c4e70d81)) (q (w 0xca45f14e098766 0x15e2705c3430692 0x5ca706c2e70ca6 0x36c20bdc17102f6) (w 0x70c1654db1874a 0x36406888029c1f 0x94c12881729c23 0x3856506858c9c27)))) (q (q (q (w 0x55605e848f02a9 0x10e09180430285 0x385e3a687890965 0xb1c164801b1c05) (w 0x8bc11983209c07 0x386e0558dd09c33 0x387627284e1144d 0x1a7270fc25d0c05)) (q (w 0x10ca710c4b101be 0x44c1724e23820a 0x11c1bb4e258566 0x38a606089029c4f) (w 0x161a715c5a70b11 0xdb2716c58900a2 0x330a717ca270eda 0x7c44ce4cc386ea))) (q (q (w 0x38ce08b897e9c63 0x375a71ac671115d 0x7c410b4e3783e2 0x1ae635c82e89c73) (w 0x163271dc1c30431 0x1c046f54e3d86c6 0x38fe017835c9bd7 0x390617386551465)) (q (w 0x10fa542ca850ac9 0x12c6e44e43822a 0x3722722c00d009e 0x391e006804d0092) (w 0xcea724c1930675 0x25a2725c04f0096 0xed44bf4e4d8342 0x44c5a88a329c9f))))) (q (q (q (q (w 0x379e2068de696a3 0x3946263840d18f9 0xba2729c32d1225 0x395e5768e558876) (w 0x2e2e0f88b8b12d5 0x17a38ec6f70e39 0x45c5604dff9bfe 0x6841a34ac186d2)) (q (w 0x396e39e874e9cb3 0x3976339849d0d21 0x38de0f88e571c6d 0x292272fc193068d) (w 0x39545244e6189be 0x39560f8832f1716 0x244a664c0511991 0x19c43494e638bf2))) (q (q (w 0x399e19786c09ccb 0xb3271ac32f1c69 0x100420e4e698376 0x39b602583789cd7) (w 0x354737c0c51855 0x39ce01681e29ce3 0x14ba73ac2b5058d 0x1bfa73bc4ff08ae)) (q (w 0x132473b4e799792 0x39ee24e8bee9cef 0x39f60df82890431 0x155a73fc0c70265) (w 0x2bb2740c1c5069e 0x24ea0f9c1f306d2 0xcac5c14e8381b2 0x3a1e13187549d0b)))) (q (q (q (w 0x31be1d98c6f0879 0x3a263a781ef13ed 0xd02745c2950c61 0x11dc3484e8d852a) (w 0x126459a46918ce6 0x1c02747c5210a46 0x1a4a748c10d0222 0xc9c3694e938cea)) (q (w 0x3a5e2a882c69d2b 0xd0274cc3910bad 0x8ec3154e9b8522 0xd2c4974e9d8c5e) (w 0x3a8608988969d3f 0x3902751c1470605 0x3906089803b0072 0x1d0a0a4c2ff0291))) (q (q (w 0xe3c31842ff8e96 0x3a9e2e2862a9d4b 0x1d4a17fc2ff03f1 0x2802754c3310656) (w 0x4044684eab8802 0x3abe0f382e89d5b 0x3ac67018239058d 0x244a759c64b0af1)) (q (w 0x129c5da4eb589c2 0x3ade104899c976b 0x7dc5604eb98682 0x97c13385789d77) (w 0x9dc00387209d7b 0x9de0e1898c800f 0x26d2390c1a3195d 0x85a75fca8f0caa)))))) (q (q (q (q (q (w 0xdb401d8ec18082 0xefc1da862e9d87 0x10f401f8e1a9d8b 0x862763c401112e) (w 0x8620e2c015038a 0x45c3804ec9803e 0x3b3636d8b2c9d97 0x1102767cc5f0839)) (q (w 0x3b46748870106d2 0xd4c769c47717dd 0x107276ac7670702 0x15e25e7c34d179e) (w 0x11ec32b4ed78c0a 0x3b6e1dd8ac29db3 0x12d276ec4ed087a 0x12d276fc7750f1a))) (q (q (w 0x14146444ee186fe 0x110402c8ec09dc7 0x2e0a760ce910e02 0x3aa42768ee59c3e) (w 0x1d3a774c74f1dcf 0x1af23d8c7b11dca 0xe0470f8bcf0c96 0x2f3c3a84ee58f72)) (q (w 0x180c18187af0ca6 0x1d540a38b830cf2 0x1a520a3cee50e5a 0x3712772c49d0ce6) (w 0x125c5134147828e 0x10f46fa85210766 0x25fa775c4010a46 0x38bc776c1f11b9a)))) (q (q (q (w 0x11f41c9834f1c82 0xee420f84211b76 0x44c44b84011466 0x1d3c0df8d9a9ddf) (w 0xca4196832f1b4e 0x7cc71b83fb13ee 0x35c1dc8dea9b4f 0xcf410b4e37818e)) (q (w 0x82c0f7805905d2 0x35c0638da71c6e 0x100451983b91dde 0x369e40b8113112e) (w 0x13940988e911a85 0x38de200841f0a36 0x1104777c0410429 0x2ca778c11100b2))) (q (q (w 0x2d2415d81950292 0x1cb4385870100c2 0xe4c1a78e410702 0x10844568dbb08fa) (w 0x100451983b9083e 0x12d20cac113112e 0x1b9c6854ef38f12 0x21f4439888b1a17)) (q (w 0x1e9433a8d809deb 0x3bcc24e874d1226 0x2bc1814d818e9a 0xee402d898e9de7) (w 0xe4c08984410266 0x100420f842108fa 0x3bc277bcea11b4e 0x1d0476087011ba6))))) (q (q (q (q (w 0x3bc62b986569d83 0x395417481ef1bd5 0x11dc2788ef9865e 0x1e6c75084410772) (w 0x35c06381131d82 0x10041628da71dee 0x35c0638ec11a86 0xee41628da71dee)) (q (w 0x3a8420081130882 0x3bf618e88fc9df7 0x3bfe278837d1da9 0x100422083b91df1) (w 0x11041dc8eff1df3 0x44c760879b1d42 0x369c77b80d7018e 0x85277fc401058a))) (q (q (w 0x1cfc0f88e391ba6 0xd4a780c6ff1bd6 0x3bfc0d08525071a 0x35c0638ec10ece) (w 0x10741628da71dee 0x204a6d3c4011df6 0x85a760c8911dea 0x317a6e9c2151ba6)) (q (w 0x369c40b4ef78726 0x3bee00c8c5e9b4f 0x4cc1dc8019131d 0x6409b4eff8882) (w 0x108420f8e370a36 0x11f477f4e378802 0x107c2108393112e 0x15d41744eff8802)))) (q (q (q (w 0x2f8c1a44f03916e 0xbea783cb1d1e0b 0x369e33381291b4e 0x3c2656183bb1225) (w 0xe02785c1ab08dd 0x13ac27686711d56 0xbee09482fa9e1b 0xb32787c1a10a49)) (q (w 0x99c7844f11803e 0x23ea133cac3112a 0x4543794f0988f6 0xfc1c984b50f12) (w 0x39f47544f13887a 0x3c1c0cd805f0682 0xe043bb870b17c6 0xcbc7024f07963a))) (q (q (w 0xe4c7898f070776 0x225c21e803f083e 0x3c1e2008421069e 0x3c1c3388b9f04cd) (w 0x10841c9843d163a 0x84a133c401083e 0x3c241334f07837e 0x99e200841f1b4e)) (q (w 0x1f8c3fc86db1939 0x32763f387ef0ff6 0xb7415c8be30681 0x1bfc6f5853b0cae) (w 0x11ec21e803f022a 0xd3c44b840106fe 0x185c19c8a0688f7 0x3c4e370846e9e13)))))))) (q (q (q (q (q (q (q (w 0x2ae278acda70fd1 0x2e243028d9b0412 0x8ac1808341052a 0xdb429d86571ac6) (w 0x1c043b687af0162 0xe4c1c08a270ea2 0x10841a7803f083e 0x14144be4b898802)) (q (w 0x1b6c42088430c12 0x1aac2e1862b1ac7 0x3c5e42486db0cfe 0xeec1d98495108e) (w 0x108423d8b8906ca 0x10f444b8267083e 0x30544c24f198802 0x341443686d917ba))) (q (q (w 0x3c6443988710cfe 0x225c5c483b30776 0x99c23d8495087a 0x2e26200841f0842) (w 0x20a278ccd051065 0x379457f4b899712 0x21040da86090a0a 0x212442186e11002)) (q (w 0xeec1b28ea715ff 0x1c041c083b10766 0x10f401f8393022a 0x11ec1a788970802) (w 0x3c545c48a7f107a 0x1004210841f04ce 0xe4c08a8c5e84cf 0x100421e847b807e)))) (q (q (q (w 0x13dc1c44b89912e 0x395463186c09d4f 0x2c745f18771065e 0x2e2400c801f0432) (w 0x225c200843d007e 0x318e33f8c489713 0x20dc41788330db6 0x358a78ac82d106a)) (q (w 0x20f44248847052a 0x7c10c821503e2 0x10f444b847b0032 0x360223dcb890802) (w 0x262462f4d63893a 0x20f24c4cefb03e2 0xecc1dd8d0515fe 0x4544c48e2f0762))) (q (q (w 0x2e2423d8a7f093a 0xfc20f84210726 0x1fa444b8401087a 0x244a133cda704ce) (w 0x1d3a0f6c36503da 0x8242aa447b9e0e 0xae418182e30c96 0xd02181cbe3067a)) (q (w 0xc0c57fc21705c2 0x37fc181ce7d0baa 0x2bc7758d050346 0x350c39483b30776) (w 0x1c044fb86ff0f5a 0x10f401f8393022a 0x128c24b88970802 0x2be6d3834f094a))))) (q (q (q (q (w 0xeec10a82e11c09 0x3bec62f8e2f003e 0x175601f81151312 0x17525c4c0191d91) (w 0x100421e8393092e 0x246440445d5912e 0x211c33f86d918c6 0x3414631c8491086)) (q (w 0x262471783b30776 0xfc1c98495022a 0x20a425284a3092e 0x100421e80af0baa) (w 0x107c2108267112e 0x170c38b40af8802 0x25fa133c6b3178e 0x175606e849f095e))) (q (q (w 0x862106c0150419 0x387a38bc0150036 0x1c5c14a828913d6 0xeec13185d51d8e) (w 0x395419786c11492 0x100421e803f0156 0x369c4bfcb1d112e 0x1b9c1334989815e)) (q (w 0x204c4458ef5063a 0x6bc771426790e6 0x360640387cb101a 0xc7447e8bdd10d9) (w 0x1a3464e82671b02 0x1fd40db8ee284cf 0x1fbc3fd87e30f92 0x210c77187d09c0b)))) (q (q (q (w 0x360441e8ec9836a 0xa4c14a8e051092 0x360624a8ec70e2e 0x1bfc702c15b1c15) (w 0xd943be4ee381ba 0x195c2ea874f037e 0xb74170867d0426 0x100419f8329065a)) (q (w 0x1c04258849f02b6 0x2ac06e86ff13ee 0x2ac77142dd807e 0x225c200843d007e) (w 0x2bc6d389891b02 0x1fd436c8918867f 0x18aa24fc67f0fc6 0x1d3a4c4c3b30776))) (q (q (w 0x6f416642838506 0x1bfc5f18cf69dc7 0x3bee00e8dea9deb 0x25fc360841d0776) (w 0x2bc055832f1caa 0x100421e803f1b4e 0x70c62f497f912e 0x10f401f81151206)) (q (w 0x107c2108393112e 0x2c7477a4f078802 0x225c200843d007e 0x3bd64bf80cd01c2) (w 0x3c1e48181c11e0d 0x70c15981bd1151 0x25fc77a8f069153 0x14e043805292ff)))))) (q (q (q (q (q (w 0x3bd62d3860915ed 0x289a78dc7770a79 0xa0a78ec4ad093a 0x133c40042838516) (w 0x37fc10a428b907a 0x27dc3a7828304b2 0x3b861bd8ee08507 0x3c7e10981e90e9d)) (q (w 0x3bde20f8ef70841 0x3b3a69cc1f11a71 0x240a767c37b1dc2 0x3bda790c0e10382) (w 0x3c8e790840112ae 0x3b3e38087911d9d 0xd04180832d0e9d 0x69429e82930cae))) (q (q (w 0x26340de8e0b1a72 0x1a5a792c7330566 0x3ca620e8f27872a 0x27dc37f84011e49) (w 0x3c84791827701be 0x3c8e08b81151b4e 0x21dc43a8505160d 0x66c0af4f2b90fa)) (q (w 0xdf4780814b1bfe 0xb7420e8c5f06f6 0x4544fb87290802 0x18141fd414b822e) (w 0x1ca638087b91bd6 0x3cb617183010cad 0xca462f83970295 0x100416e8341083a)))) (q (q (q (w 0x100421e8117022a 0x317a0a5c8971d8e 0xcfc780841d06f6 0x45c08a82931bfe) (w 0x10f479180af0296 0x369c4bf88970802 0xcb4194847a8297 0xb764fb834105c2)) (q (w 0x225c08a81170296 0xd0c0ac8302867f 0xa545f18dff0652 0x1c043d686ff0526) (w 0x2bc763814b069a 0x225c08a81171e46 0x10720acc33f1b4e 0x3b1c37f81591c0a))) (q (q (w 0x45c2008f23015e 0x5666d38897022a 0x225c08a811705b9 0x5642588b7d17c6) (w 0x369c76386ff0296 0x3c8c0578117022a 0x369c6c0414b912e 0x52c00e841d01ba)) (q (w 0x25fc44b8f23015e 0x106c783414b8802 0x68c6ff8afe82b3 0x2ac07089f71dd6) (w 0x225c200843d007e 0xcf475b82c685bb 0x27dc5f18eeb056a 0xfc05580e10dfe))))) (q (q (q (q (w 0x225c16e8401087a 0x56620081590842 0x38462f838d0a3d 0x56420f841d0156) (w 0x225c200843d007e 0x20ca0accda70296 0x20dc41788351a56 0x86414a8c6305bb)) (q (w 0x369c76380150036 0x1294251849512fe 0xc0e0ac80af0296 0x148400e819d1d8d) (w 0x369c19fc401083a 0x5640578303072f 0xc0e13b81598296 0x1e9439282e11de5))) (q (q (w 0x8ec12c8b931796 0x854329864b052a 0x6c0e28e81171e 0x12842528ec7002a) (w 0x5640a58da7092e 0x11ee44b8303015e 0x2bc23d83970295 0x3b9470443978606)) (q (w 0x309420e851f069e 0x10f401f83970946 0x52c20088970156 0x2be18180af02b2) (w 0x52e36d86d910d9 0xe220acc2b517c5 0xec7774303811e 0xf401b8214872f)))) (q (q (q (w 0xd021cbc3970882 0x1e3425a8a8f02b2 0x5663bb87751d52 0xd041a182930349) (w 0x13c223dc1bd1d52 0x18c43c9851902b2 0x3b8c1c98b3d0ea2 0x3b1420f842108fa)) (q (w 0xe543184159852a 0x3b7c1cc8ea4896b 0xe02392cec508ee 0x2cf225acb35096a) (w 0xd2428e8631072a 0x12d46a28397037a 0x10040ac82951d8a 0x146c1a4415989c2))) (q (q (w 0x100414a8159083a 0x2ce08a80b282b3 0x11fc3cd8ecf09e1 0x34e43be865708f6) (w 0x351406f898d037a 0x334379872f0dfe 0x10041598d61129a 0xc043ce447b9e42)) (q (w 0x26742be877d0cae 0x11ec05743018566 0x8241a0447b9b4e 0x1804220830105c2) (w 0x26340de8d3906da 0x139c3dc877302b2 0x25346a284e509c2 0x10041598d611e42))))))) (q (q (q (q (q (q (w 0xc0630486ce82b3 0x9dc057815908f5 0xe0476285d282b3 0x3b946af8697072a) (w 0x11ee3d68b7d17c6 0x38aa300c47f0cad 0x1ea2397c53f0c12 0x195c34985d30ef6)) (q (w 0x15f60f8857c8eeb 0x1bfc57a84a31e49 0x35844a680cd13ee 0x1e3679084010566) (w 0x1bfc3c6847b0839 0x369c4a680cd1a8a 0x35847908159015e 0xacc58a84010566))) (q (q (w 0x11be23787ee82b3 0xa4c23dc19b0691 0xd4c3b2873e8f1b 0x110401b803d1ba6) (w 0x263c3d4c0010772 0x12bc392497f8002 0x2f2e00e898e95ff 0x1752631c6590ac5)) (q (w 0xf6c69345d58196 0x1b6c14a85330d56 0x20b441b8f150cfe 0x34e614a8cf69a4f) (w 0x1e343e78c8b1066 0x6bc69384ed1dbe 0x11f4416849509be 0x100420f84210726)))) (q (q (q (w 0x322e35b86568f9f 0x36a23e7c7cf0fcd 0x21fc4c28d278c2e 0x1aac1288f2b1892) (w 0x21b26c0c67f0d5e 0x52c6c088691892 0x169c2b14d818cfe 0x222c29f85d91c0b)) (q (w 0x38266c0887d110a 0x15f470482951d89 0x371426f83b9077e 0x2d1e08a8b469c13) (w 0xa2414a8ee717c5 0x1c0400f80190432 0x25fc3bb83810f6e 0xcbc72a8b4709da))) (q (q (w 0x2d1a704c34b1c12 0x1102645c2bb1916 0x6410a836d05be 0x322c32b8701003e) (w 0x38ae27684010a7a 0x1c0400f80190429 0x38243e74ea59b9a 0x10841c9849508fa)) (q (w 0x1f3e4238401083e 0x7bc704c03b1ba5 0x7bc70484409d6f 0x1cee39d86f7022e) (w 0x20a2704c5e703c5 0x7c41b64ec782b2 0x3adc75287691d9f 0x3b541a987410eba))))) (q (q (q (q (w 0x1b4a3b4c01d06fa 0x15ec2f986531772 0x317a75bc1f10afa 0x1da422080ab022e) (w 0x564057840106fa 0x3b3c2204769803a 0x1dbc00281151b9a 0x13c43c987950e76)) (q (w 0x56405784010ed2 0x2ac62f4769803a 0xdec1dc87a90882 0x1f3c200801d0ed2) (w 0x1da66d380af02b2 0x11dc14a8aff1b89 0x194c1968ed68edf 0x1ea60f882e705d2))) (q (q (w 0x36046e284af1d81 0x1e543d1876f0f52 0x137c1dc843b09e2 0x99a3d4c477092a) (w 0x1cec06e87170526 0x304278876f0f26 0x11040558477092a 0x1f3c200841d0f52)) (q (w 0x34146c0884884cf 0x99c1da83bf0afa 0x1da420e84950f52 0x2bc0ac84df0802) (w 0x3be2133cec71b4e 0x3ba23b4c32f168e 0x1bfc1a082810512 0x1da408b8e8d13ee)))) (q (q (q (w 0x100400e873b0f5e 0x1dbe72a832f168e 0x1ebc38b82890e95 0x3a342ea86031ba2) (w 0x22dc15c81ef03d2 0x175619782e505d2 0xd0a3d4c15b0685 0x19e41168735034a)) (q (w 0xb7c3d8877b0cae 0x85414082890526 0x378400a801b0e2e 0x10742ea8e8d0f52) (w 0xcbc5a38e550ede 0x19e63e7840109da 0x56433c8267108d 0xe22133cda7015e))) (q (q (w 0x1cd66d486798c2a 0x195a3d8c53f1c09 0x1a3413347cf8572 0xae47964267840e) (w 0x373410680e295ff 0xe041c685249b03 0x746e88701033a 0x149419e8ec29c0b)) (q (w 0x25fc22082e9071a 0x1dac702811703de 0x369c0ac84010e76 0x81c05784e109ca) (w 0x381600e841b04ce 0x1dfe3bf879f0cad 0xca43bf876b06d9 0x4540568b470882)))))) (q (q (q (q (q (w 0x1a342008e05000a 0x99c27084e709ca 0x382a3bfc207015e 0x146c250879f8eee) (w 0x10043bf841d1c0b 0x2bc13384e109ca 0x381420f477f840e 0x138427284010efe)) (q (w 0x1dfe1338207015e 0x1074292838d18bd 0x8346e884a5033a 0x128475283809c0b) (w 0x2b04702841f0842 0x13843bf81f11b9a 0x2bc200826709ca 0x99e1038da702b2))) (q (q (w 0x11020e7c23f039d 0xee4717477f86da 0x1af41468e1e9583 0xae416d87171bda) (w 0x1edc64586571ba2 0x1ddc3bd81ef03d2 0x12b478e871b1b02 0x100478686710962)) (q (w 0x2bc23b8da702b2 0x19d43e7428d840e 0x1db40f88e2a85b7 0x3c743bb897f1d4a) (w 0x13ac0ac84011e1a 0x19c410380af09da 0x3c9c5e547cf895a 0x128c05784e109ca)))) (q (q (q (w 0x322e2008d21040e 0x1a526f6cf271b89 0xee46e24e0588fe 0x84a752c4411c57) (w 0x2f8c0e7834105c2 0x1bcc37f84410e72 0x193c2788d610772 0x3b9434a86970f26)) (q (w 0x3742588b7d0e76 0x56405784010196 0x37b239dcc8b040e 0x11041dc8c8b1dca) (w 0x56420e801d1bc2 0x81c05784010e76 0x10046f08ea48f27 0x11dc39d8c8b02b2))) (q (q (w 0x1e4c2568207015e 0x69439b8be29bdb 0xb843ba83430cea 0xee422082df85be) (w 0xa4c14a81f11ac6 0x1c5c10682810512 0x1cec3c984ad1bda 0x81c6d380af0802)) (q (w 0xa3420e47379916 0x1cdc276876f1caa 0x81c0ac80af0802 0x1cde0d28348851b) (w 0x3bda39dc32d0ea5 0x110408a815912fe 0x10843e78dc50772 0x107c2568d7f08fa))))) (q (q (q (q (w 0x100410380af051a 0xa2414982de8edf 0x7c00c8219042a 0x11042be8d050ede) (w 0x37141dc83b5077e 0x35fc23e84210f9e 0x100420f84ad14fe 0x81c6d380af051a)) (q (w 0x107c5e5841c842b 0x8541338846851b 0x85c01b8440842b 0x7b45d5821284cf) (w 0x11041dc8e2f1226 0x15442e883971c36 0x3b9434a86970cea 0x81c6d38159015e))) (q (q (w 0x100420e834f0c72 0xdc10b42df842a 0x7ac133476f807a 0x1d3437e8be30772) (w 0x38c6e887110e32 0x99e16f88c883d7 0xb7e2aa864b0d25 0x1fec3fa86e108dd)) (q (w 0x1d3669f8dc488df 0x373422081f11581 0x18e42008005022a 0x81c0578477042a) (w 0x10043a681468eeb 0x85431c8207015e 0xa0e1418f1e828f 0x27dc2a385d105b6)))) (q (q (q (w 0xa0e4fb82828a8f 0x1d8c1cb85471641 0x107413380cb01ba 0x81c6d38401083e) (w 0xe5c2a34267842a 0xcb413445478aa2 0x2f8c1e083bf03d2 0x27dc37f8f1d0e9e)) (q (w 0x45c3b48ea484d3 0x6fc2a582db04d2 0x10041a7854705be 0x128c10a86391b4e) (w 0x1dd410380af08ee 0x3a8c3a5426984ce 0xd0c0d287310e4e 0x51c1dc844105c2))) (q (q (w 0x71410682810526 0xe5c329853b1ba2 0x128c6d381590aae 0x12c410380af08ee) (w 0x100413484210eea 0x8542e285d10d1e 0xae40f5414784ce 0x17440a3801b0a92)) (q (w 0x11dc31c81591b4e 0x1dd42588207015e 0x1004134842104ce 0x8541348bd5042a) (w 0x454776877e828f 0x96c3a941eb800a 0xae417481bf1d86 0x7bc1cb81f30882)))))))))) (q (q (q (q (w 0x7ac4fb81171ac2 0x138470e87770eda 0x3a0477641eb89ca 0x14ec5fb81f3179e) (w 0x17b2133c2150802 0x2f7435883ad1c26 0x9a633f831d02e6 0x10741a7834d03d5)) (q (w 0x81c10a80af0802 0x10041a781ea85b7 0x128410a8207015e 0x2e4c5c742df85b6) (w 0x373c68281eb038a 0x1edc16f84211b02 0x350c3bb871b0f56 0xb6c25285190942))) (q (q (w 0x139427384e104ce 0x369c0ac80af0802 0x7161038147042a 0xbe20f5c147108d) (w 0xb7e10382db8cce 0x21b40a58be7160d 0x37141da83bf1a0a 0x137c133886b05c3)) (q (w 0x10741a681eb015e 0x56441682150802 0xbe60e28873040e 0x7c40f98dcd1ba1) (w 0xc9c746814a8a8f 0x21ac30a897d0daa 0x9a426b83890a8e 0x3042a18807034e)))) (w 0x2a3c67f105a 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,25994192743172843956649988),(20,564568668108900889777277214868),(33,67103352950413652806238343),(41,7305658333200229924999),(57,9187550532977523703905),(69,981896878684758151),(87,50779349004306307181355049),(89,3210102791484442050579),(93,12081062043),(95,968371786755506323),(115,8412530502476195242009),(158,9408961004756541432034),(163,4612231011162743545897),(164,1270064577169817627),(165,1157565308946219104),(170,116010960257179),(172,50779349004302458756177961),(178,8117414157133615890579),(189,8228238752157111845004),(190,7674638251220450508936),(195,628941247698974383220416757902),(202,3726634162788839399444),(220,77380661380305078736593041),(226,4464580493531111137321),(231,10773389486384832880644),(245,9297704005884969656361),(246,2089311044680134223620899460161575),(249,4464575992130506661895),(261,22542136057863),(262,468396903785209861),(264,140203706269883),(266,4464580495180378578985),(269,8301953676907440742550),(278,220455974060076),(294,1080994217999302821),(304,3355828239),(306,549711874266452900061037904020),(307,36573843430030109603176489),(308,631425893006340754539971584148),(315,6778429481),(321,2109514213124027639120149470035972),(325,139103052759068),(326,30226540096645993136242764),(327,3020161041),(342,131953274978448),(343,131956429430928),(365,11275534457),(366,66497561474192870334038068),(367,10201538601),(368,23295503703687009304670853564269509309889537212457),(380,4543571748681717471283972569473065),(381,136351522816025),(382,68725651152941),(383,30829748429675369062522886),(384,9445881521099398504638),(385,119860458823823),(390,968391031027835033),(391,124258908332187),(392,1148517422460141725),(401,1135011022027194523),(402,1135011021691650204),(413,9371945884229978734734),(415,240188780772717486578908463125),(418,62126567981073),(440,8191322758109539254407),(448,224306412503116),(459,3837314625581896466439),(481,38387453479846891496267846),(482,8265136760400524206236),(509,60480052568105),(510,1148557009912176828),(517,631425591586668718407550746814),(533,66801010733996155004666020),(546,62870636653085369849487502),(547,436895897662758937),(548,8389361715),(567,2765598695638565657214180729754052746445324312),(573,3221463057),(574,52232909922324),(582,1017933926738911410),(584,116562259910788),(591,631425892711017193029010423832),(602,1010193228048634083570570797104),(633,12913288357382778961998),(670,222108194734179),(675,12806838593313165586163728786485131917999504032893313652793348),(676,37782953708079925550268453),(687,128106796458149),(702,495453140528185385),(703,131407277514886),(704,8560320698774472663204),(705,990910679572062229),(746,1416238894520877100712518509666006132039262226),(768,441404996392206386),(828,1148549312122929356),(830,14905536733288342437946),(840,68726725271643),(846,68725651185684),(860,572018181947047958),(861,69826371084375),(865,9482775003198496850098),(889,213856219611140),(890,53327991848968),(891,216055242866692),(892,436895898602283028),(893,972895731307806868),(894,213858904293420),(895,222652312633348),(896,224851335888900),(897,1148557009912316094),(900,3252489),(901,3350793),(903,3318029),(905,8117535783463230546077),(906,3252501),(907,468400752277233669),(908,3318037),(909,3350805),(910,3172948079714691497988),(911,3252503),(912,53330475032593),(913,3350807),(914,307043285734533586578026397724),(916,20937612813575498594096590680901074948),(917,3318043),(918,3350811),(919,1148550411634647206),(922,77078356093389130801299660),(923,10625756958411087609872),(925,222105577144364),(926,3252517),(928,3350821),(930,3252519),(932,3350823),(933,216057927548972),(935,217707194990636),(936,216060075294796),(937,222105241501740),(938,224854020571180),(941,9445872508950864920789),(943,141304359002224),(944,3252549),(946,3318085),(948,314468205555069804087311777796),(950,3252551),(951,468400752277250055),(952,3318087),(955,222657145061452),(956,436900846605959197),(957,218259904036963),(958,224307217989731),(961,3318097),(963,14757962780698666025018),(966,2751701009),(967,3318109),(971,3318111),(972,3984965149812410720297),(974,15053110685878018850874),(975,405366852517437472),(976,16980598910),(977,3285359),(979,468429891147571241),(980,51131451678741),(984,1085497268072390852),(985,140202833862860),(986,125352446599209),(989,1955562061586669551620),(990,1955562061588078952454),(991,5192923329040936262423041348542620),(992,77380144857964065217847501),(993,9445872513899875238061),(994,77380587633869427754893516),(995,633901773527709959895014596805),(1007,8154420226473410658320),(1045,689132662241525788),(1084,1117018059497611305),(1097,463924093772251215),(1098,69827377741886),(1099,51682885672982),(1100,563009333223923780),(1101,69825297276990),(1102,46732801359897),(1103,5704687641),(1104,9408812373322977894598),(1105,468430990793293846),(1106,7564052382712138514580),(1107,9224371956933029675165),(1108,314454301358410541687518576644),(1109,131401304367238),(1110,47830903496724),(1111,572024230469492798),(1112,594282855571058041966338416809),(1113,1153061708313116883),(1114,633901773527669425848832401556),(1115,69826370846742),(1116,8523595798),(1117,15101321420),(1118,51682885484569),(1119,959353042293014660),(1120,72845455256526777146785932),(1121,77380587570808037050065044),(1122,4161183766),(1123,1153061709319864540),(1124,50583374045204),(1125,1148536666665402521),(1126,84122774159492),(1127,10268893316),(1128,8449599696438547349637),(1129,126456656355462),(1130,1148557009912430812),(1131,8744567407048492089396),(1132,495453140528439366),(1133,119305065365528),(1134,136903761535072),(1135,119305065463832),(1136,8302025742199402438809),(1137,77077913186856835860447374),(1138,192970331111500),(1139,1153061709319733436),(1140,8302007694811517321352),(1141,9408979012007419617453),(1142,140200551858348),(1143,1148557009912398040),(1144,119307280056406),(1145,1013428677844287638),(1146,572017632124526614),(1147,990910679707459732),(1148,1153061709319864508),(1149,8523825246),(1150,1148557008301686972),(1151,8412724170455587283040),(1152,9335025395928627650708),(1153,3557064724),(1154,1139548159443697773),(1155,5132068656567198261872026636910624),(1156,141304224751742),(1157,116561924366501),(1158,117108257234996),(1159,9445872508951536042172),(1160,11207688242),(1161,3320765255823988736044),(1162,77379554490082911354568737),(1163,77380661380311127192035504),(1164,9445872513898734067869),(1165,139105066664108),(1166,12818186272),(1167,121510330744989),(1168,9445872508950931939516),(1169,9445872508949925167261),(1170,10268639272),(1171,136903761535062),(1172,3221463065),(1173,66498779274588898083504276),(1174,9297843613625530097688),(1175,47834460618772),(1176,1013428677844189334),(1177,69825498669118),(1178,1139534415481462938),(1179,77380587521269540660576461),(1180,139103053660317),(1181,46733808017428),(1182,9445881507353825247385),(1183,9445872513899069612189),(1184,8191340745016902598798),(1185,131947905228825),(1186,69825498636310),(1187,118207768879236),(1188,127007486173270),(1189,9371909852130196578344),(1190,434196),(1191,1474580),(1192,68727664812061),(1193,14967038078),(1194,117108257235078),(1195,55528894308372),(1196,117107988676660),(1197,53332152623124),(1198,62126568054816),(1199,69826572001312),(1200,53198639728292136364343429),(1201,1318960),(1202,4503234731298638601068164110540942),(1203,8523849820),(1204,8523218976),(1205,8523235366),(1206,1135039063399112876),(1207,5570469908),(1208,83023128215684),(1209,201766424133708),(1210,33854018585810625662386222),(1211,139644487065687),(1212,7748434238013413949587),(1213,572013784035156009),(1214,1153061709319880926),(1216,2140029502323630850052),(1217,76171182117838041390874820),(1218,139100905971886),(1219,906210496653181138927253831743),(1220,508966138500735047),(1221,563003286044147789),(1222,434212),(1223,3689754181594427990020),(1224,4612194984565888819236),(1225,572010484829143110),(1226,139102919516317),(1227,99517816225964),(1228,9335097462319832735908),(1229,495453140528119846),(1230,4161183782),(1231,139100905914525),(1232,3837386693623106936873),(1233,99516339626118),(1234,1153060609606778989),(1235,71335183677961888196108370),(1236,3837377660034230853670),(1237,508962286787174438),(1238,572010484829167686),(1239,69827377856604),(1240,8523259942),(1241,1139534965237235890),(1242,436895898602479645),(1243,69825297104955),(1244,53332622934041),(1245,68727664812117),(1246,633898146676441616215547707565),(1247,137997098688597),(1248,9445818464106941382829),(1249,1148538865957093533),(1250,486445941139071012),(1251,1153058409375523029),(1252,6510067737),(1253,584377824689863841435209760933),(1254,77078319244940828349309135),(1255,15905824860),(1256,11879637126),(1257,68727664943205),(1258,140204578291884),(1259,51682885550105),(1260,572010484829044761),(1261,9445818464106941358256),(1262,11275214897),(1263,11275214880),(1264,68727664943149),(1265,92366560829465),(1266,9445818464106941382688),(1267,4686036011753440526385),(1268,53332421550148),(1269,201764276387884),(1270,120411020517526),(1271,69827377766485),(1272,810733700538114069),(1273,114905475416096),(1274,130300517498972),(1275,218254266122244),(1276,50583239548948),(1277,414377898519330836),(1278,16711491636),(1279,8191210155471317213334),(1280,563017029335531597),(1281,131956697178221),(1282,572019281592918041),(1283,1153061709319880894),(1284,81919790981188),(1285,98961750958101),(1286,1040433780048076967),(1287,95669055627419),(1288,125350030385157),(1289,130306356584580),(1290,1121517267924459668),(1291,1044961022798503973),(1292,7674638254518985392264),(1293,8254824468),(1294,563000536660877337),(1295,85767611424789),(1296,563003285439946777),(1297,563009333559468052),(1298,68726725247027),(1299,217709342736460),(1300,554002134774620228),(1301,103915996954781),(1302,8389361747),(1303,68725651447876),(1304,68726725247067),(1305,47834259308569),(1306,1475820599486753849348),(1307,79172421296209),(1308,14967038156),(1309,9335097462319832473764),(1310,6509953049),(1311,62128916865049),(1312,83570467807273),(1313,47834460635161),(1314,454910295165706265),(1315,69825297104947),(1316,69825297104934),(1317,12818104342),(1318,140203706245310),(1319,7583637536),(1320,68725651447828),(1321,68725986992148),(1322,108308070047826),(1323,572024229395554366),(1324,113263389155483),(1325,238708374114467845),(1326,136903760986196),(1327,3557081110),(1328,4868332964280174423327107244474504),(1329,4058752127208035762198),(1330,972894631594008597),(1331,1139532216055480524),(1332,16711360564),(1333,139103053717710),(1334,999917878962200726),(1335,66498890031610683836121220),(1336,47833453740054),(1337,8560320698775009263749),(1338,47833453846550),(1339,16106463264),(1340,47833453740057),(1341,16845348956),(1342,108312969494662),(1344,562997787881611289),(1345,7674552683927042113669),(1346,71335183677961894102401192),(1347,17046085670),(1348,9408839390520346411162),(1349,8117553784115428565140),(1350,76473745654672370307825840),(1351,46732801359901),(1352,563017031214735452),(1353,33854018585804027250196524),(1354,68725987065885),(1355,8523849822),(1356,4649007398023202455628),(1357,9664471073),(1358,69827377766487),(1359,1153058409375506585),(1360,67626274054214),(1361,2751725585),(1362,7674638264415596716168),(1363,572024230469492830),(1364,562996688168656916),(1365,1121523316177813670),(1366,66497856833787026402869393),(1367,77077544414117043620905126),(1368,8302007728900404797638),(1369,1013430327178879174),(1370,79167588868105),(1371,1153061709118447806),(1372,495453140528439334),(1373,42540407589477549259031706479166587036),(1374,1144046262788087982),(1375,66497856833789775383339156),(1376,3763563682484472832006),(1377,69827377872990),(1378,77380144799411771631329440),(1379,9445746394417134698656),(1380,77380144799408473029337248),(1381,77379554463061318959366301),(1382,77379554476576516559077533),(1383,1013431976379195542),(1384,8117414171977224265876),(1385,126451958226985),(1386,9445872513900143747260),(1387,1044962122310688903),(1388,77380661380311127124476073),(1389,1153061708313157822),(1390,77380587521266241387331744),(1391,1067447680156934276),(1392,1080989263015518249),(1393,68726725189661),(1394,9408852906269715611798),(1395,4685981960860727042096),(1396,1148555358832672879),(1397,131951059410985),(1398,544992186539229222),(1399,1139540462862303355),(1400,9335065929974743187604),(1401,9445746396616224669791),(1402,562996688168853533),(1403,1071984270167023814),(1404,77380587633865579531305157),(1405,69827377872958),(1406,9445881516150320775340),(1407,53881573171238),(1408,37783101318059662709923844),(1409,131949516365865),(1410,9445881516150320742572),(1411,9445881516150925017260),(1412,1130533264211607716),(1413,1153061707238981804),(1414,9445872497403912110252),(1415,125352446664809),(1416,1080990362527146085),(1417,42540427933789595742189732397735125202),(1418,55528894382121),(1419,990909030103941189),(1420,563012082606710825),(1421,131400163344446),(1422,8523595835),(1423,1153061709319880919),(1425,3136320334185749331972),(1426,9408961006405808742613),(1427,508960090381459488),(1428,76473413595259146729726109),(1429,9445872497403912134830),(1430,1153061709319749822),(1431,1076490610653593648),(1432,218254736023556),(1433,495453140528414761),(1434,1837530776884428881),(1435,144131132672245765),(1436,76473745654667421699965096),(1437,118209647976595),(1438,37480722248671019093557292),(1439,1842018978986401800),(1440,563003286044188704),(1441,85770430816353),(1442,4612194982366664065072),(1443,5838979091),(1444,4160954387),(1445,572010485097168925),(1446,1153061709319692478),(1447,1148540514956067020),(1448,47833453936665),(1449,508960089911697440),(1450,25389360799403214108672004),(1451,1564704),(1452,9445872501803636400285),(1453,139103053717532),(1454,468430992672604201),(1455,8117540287063797440669),(1456,9335025395928627847325),(1457,9445872513899875115196),(1458,8117540287063797440645),(1459,1823973793681547270),(1460,572019281996062790),(1461,8523227183),(1462,27490542338055),(1463,77380587633867219133939732),(1464,1067415241476603984),(1465,4169450606599095320655),(1466,563003285440167968),(1467,69827377897573),(1468,564567156693471044646867304605),(1469,972895730905170070),(1470,8389361723),(1471,14429642884),(1472,69827176046639),(1473,69826370846779),(1474,77380587633869974691815598),(1475,623989487689483388551901184148),(1476,468412297619251205),(1477,572014334193483817),(1478,1153061709319749664),(1480,3288719382),(1482,9445881522748665897167),(1483,3099395315889445421062),(1484,1148557009375576286),(1485,9445881522748665594029),(1486,4685909891720273322016),(1487,68727664844845),(1488,1148557009375445182),(1489,68726255484973),(1490,68725181653069),(1491,14942367147398458343440),(1492,468430992672219143),(1494,8523309088),(1495,486445941273698340),(1496,30528771529027799841030148),(1497,3837386691975785865248),(1498,563003284902903825),(1499,1135029716073300092),(1500,12818202662),(1501,77380661380308928101482672),(1502,486445941273698372),(1503,999917878961037335),(1504,468429892825489444),(1505,1148557009375387838),(1506,2515249074903823188992562502352900),(1507,77380587498732848476881044),(1508,544992186538844167),(1509,3689754181594427990037),(1510,990910129817288852),(1511,3837377684775725842509),(1512,217707530534956),(1513,314473645795058552064851673120),(1514,563009334029361220),(1515,1148557009375445173),(1516,8892262985418631422092),(1517,1085494518219399313),(1518,1148557009375428796),(1519,1035953266741813289),(1520,32946549363266367393218604),(1521,222105241526313),(1522,69822209974304),(1523,1148557009375109293),(1524,8560329705973257404550),(1525,8523833382),(1526,1148548762098712766),(1527,50583642480708),(1528,1139540462862303419),(1529,77380661420845722727334094),(1530,139105066926284),(1531,56631627472937),(1532,8412688192243149996164),(1533,9408961006405741690977),(1534,1153061709319749804),(1535,9445872508951535780027),(1536,1139528917050818717),(1537,77380661434356521609445582),(1538,9335137999113787392157),(1539,77380661366798129219485894),(1540,9445881516150320652460),(1541,8523395679932774531204),(1542,77380661380312226703474833),(1543,66498484090639526938181777),(1544,9445881522748665798861),(1545,1153061709118554287),(1546,1153061709118578863),(1547,1148554810352271576),(1548,4021863141561068068946),(1549,3837386693622704234528),(1550,132503634845865),(1551,130307430326404),(1552,1468220762757849127),(1553,33853944789819434383802372),(1554,68726255427661),(1555,6912622639),(1556,56628204453895),(1557,255033179362054345897000714244),(1558,7674638256168252850309),(1559,1148538315999994054),(1560,454914145603756037),(1561,131407076188294),(1562,1013431426489106636),(1563,123709890928846),(1564,33853944789819433645621292),(1565,88859811269304740122779671),(1566,515044718053547161499015979150),(1567,53332622876701),(1568,67102983767830900373586054),(1569,572025879736934494),(1570,9335178533710866424028),(1571,9335065929974743072916),(1572,9445872513900143747292),(1573,5192923331761425261500518847054021),(1574,86322065752196),(1575,77380661420841873899577478),(1576,123709488251033),(1577,8892375604549394137252),(1578,8855464068462723014696),(1579,689131017068421252),(1580,69521204589670402033369222),(1581,572019281996005438),(1582,1049447026616762533),(1583,3689691126247949647876),(1584,62870636653085369849487496),(1585,1130533264413204676),(1586,8892375604550803300525),(1587,1062977070912282788),(1588,1121526065091354820),(1589,972895731307823254),(1590,1121527164602982497),(1591,4685981953163004616783),(1592,1013430876867567764),(1593,9445872506202488479932),(1594,508966138433806372),(1595,563003285842878496),(1596,68725651120160),(1597,1126026915805282482),(1598,990910679573217413),(1599,238708374383042582),(1600,53327991848980),(1601,572010484829167645),(1602,9445881516150320775343),(1603,77380661294717441678770326),(1604,77077913344508114605703313),(1606,9445881521099398504670),(1607,140202162692249),(1608,9445881514501254799550),(1609,9445881516150522241214),(1610,9445872502353392214173),(1611,1153061708313141438),(1612,1153061708514320574),(1613,9335178530960543547549),(1614,45943830283361617287807000),(1615,544758906216522944908151144581),(1616,140204713058479),(1617,9335178538108174377117),(1618,972895731106570390),(1619,1121518367436087446),(1620,391859898973134873),(1621,972894631594926228),(1622,9408879927867479834831),(1623,34087612186641),(1624,1153058409979633880),(1625,8523825262),(1626,1153058409308528856),(1627,8302007727800557535380),(1628,9445881507353825247377),(1629,999917878962176135),(1630,1080994217999245484),(1631,999917878962151559),(1632,1121518367436087431),(1633,1040453574143393927),(1634,1121528813937500375),(1635,9335137996365948010660),(1636,972895731106242695),(1637,9445746397716005191837),(1638,8523235350),(1639,8523259926),(1640,8707908163813707849909),(1641,9445746396616225063119),(1642,5192923331458787924176897320853652),(1643,1139543212782297220),(1644,8191210140627440353415),(1645,9999654962),(1646,9335025395928627650713),(1647,1139528917520195737),(1648,1153060607593439420),(1649,1130525566757953671),(1650,67076786634805),(1651,4160987161),(1652,9445746396616225063065),(1653,77380661308244735987212496),(1654,77380144857966262831538351),(1655,138554573168781),(1656,1044962122512498852),(1657,15944596504596),(1658,8302025743848535875744),(1659,1040432),(1660,9408852908469007302810),(1661,1153061706366836926),(1662,1153060608667254995),(1663,9445872495206566863053),(1664,69824827269145),(1665,999919528296767623),(1666,508967238012370985),(1667,9187469458837173674137),(1668,72845344589573134576918664),(1669,9335137994716411764893),(1670,9408979020804116619421),(1671,1220661),(1672,1062977070777794597),(1673,77380144848956864486310063),(1674,6509953053),(1675,6510067741),(1676,77380661380308926557970608),(1677,7969961801733610045576),(1678,69521425955105635693084806),(1679,633902378027517763353822347440),(1680,563003285440184388),(1681,990910129817165977),(1682,999919528296767638),(1683,9408979015306290380975),(1684,7584096273),(1685,1148557009375502556),(1686,13503584177088541343783),(1687,9335065929974743187652),(1688,1148557009039925461),(1689,1139548160517439581),(1690,51682885287958),(1691,9408924944619749482641),(1692,8523751465),(1693,633901773564598946092073427101),(1694,47834460635158),(1696,1153058409375604949),(1697,1837521980522930254),(1698,1842018980395655174),(1699,68725986992196),(1700,8744693534779314937998),(1701,549711270947254737214635131022),(1702,1148557009979449534),(1703,1040455223477985427),(1704,9445872513898734149806),(1705,51132995510325),(1706,8449626711987856973988),(1707,2028456379463271964571826162647044),(1708,171519428503378819233158244680865000112134),(1709,68725651120165),(1710,131957436235919),(1711,563000534513369133),(1712,47834259144711),(1714,14832099453),(1715,122601385639958),(1716,1067410293070250020),(1717,3006791),(1718,9335065929424987136153),(1719,8449563661043385147557),(1720,9335097462319832539309),(1721,16644243497),(1722,1153061709319692351),(1723,1148557009375518910),(1724,1153061705090981983),(1725,1130525566690705558),(1726,77077802650529023699435670),(1727,563003285574426644),(1729,131406002446470),(1730,1148554810352263394),(1731,131957302001805),(1732,2292152472784079615701248995540996),(1733,1130524467044843668),(1734,7674633757517434527889),(1735,9445746396616225054880),(1736,105181121517887267174752284),(1737,572010485164728345),(1738,114905475432480),(1739,1139534415213011092),(1740,544996034964398118),(1741,544994935452770340),(1742,34087612129297),(1743,7583670304),(1744,126455112474729),(1745,594282856124500891624589729940),(1746,5192923328738667914020240177209492),(1747,6198651001501764984857),(1748,1148557009174143198),(1749,77380144848956864553394321),(1750,1153060607526084765),(1751,2990417),(1752,1153060606586691772),(1753,121510263562405),(1754,71335183677961896854192325),(1755,47833453633555),(1756,468430989384081446),(1757,47830433693704),(1758,9445872508950931742893),(1759,1139534415615705294),(1760,139103322218702),(1761,255042852133805447216663412740),(1762,4649011904371877331020),(1763,999919528229519510),(1764,549711270910478341008260219022),(1765,2535548814157015163209898149330948),(1766,5838782483),(1767,13503584176538181550119),(1769,722988418703555085364703068164),(1770,14315123789751604518916),(1771,51682885287961),(1772,131956697145449),(1773,9408965504507206680751),(1774,131947905556497),(1775,1148557009912447198),(1776,3209967671400791711748),(1777,9408852905719624155286),(1778,77380144799411770892746909),(1779,1139534415213011140),(1780,3020103697),(1781,3763487110841554223108),(1783,46733204037657),(1784,1013429776953213073),(1785,123709689569425),(1786,53332622811168),(1787,1139547611097530584),(1788,30829305680793252013326340),(1789,191870819483724),(1790,27203967239144242988359686),(1791,885524789128048197636),(1792,161079661477892),(1793,30225101070441715888963590),(1794,68725852831835),(1795,572017632325853246),(1796,76473302878739515617616004),(1797,27112316960),(1798,495453140527923222),(1799,454892702778335252),(1800,954848886466486293),(1801,8744747577974843482260),(1802,71939646596761015184359593),(1803,29017651170518961356374044),(1804,103915929854108),(1805,15717068780757343856017412),(1806,1783478785128718412),(1807,13503521126143398363185),(1808,68725181423645),(1809,8117526774614708363397),(1810,47832916992025),(1811,117661570228361),(1812,9999654948),(1813,4649011904371877314631),(1814,1071984270166999175),(1815,3763541157889266212870),(1816,56629010014249),(1817,27204041026120535813275652),(1818,69827377897575),(1819,3579096240098713477140),(1820,468430989316923400),(1821,3837377660034230853640),(1822,1071984270166507591),(1823,116561924366485),(1824,47830433603591),(1825,51682885648403),(1826,67103426665348848495566983),(1827,67103426624814251550908551),(1828,9371945884229307580449),(1829,9371945897974813687943),(1830,69825498316825),(1831,28715308994614063085436932),(1832,9335065929974877429893),(1833,3320765255824324378668),(1834,572014334193623081),(1835,36573806527537511708213286),(1836,53330475089945),(1837,161082346160172),(1838,68726725238869),(1839,10805035056),(1840,122604069830694),(1841,279808000370424894123485380652),(1842,8523849836),(1843,8523726942),(1844,11073396756),(1845,50583374045252),(1846,126457663250575),(1847,2089231806240791149269436493635588),(1848,255033179472752825838554259477),(1849,810742502202318997),(1850,3959857188),(1851,8302003224201131196573),(1852,122408203811973330150506500),(1853,68725584339012),(1854,468429889603969032),(1855,382819713698390024),(1856,3837377684775725506565),(1857,46733808017433),(1858,8523726907),(1859,1842033274382549031),(1860,17531121683047830522052612),(1861,508966138500743209),(1862,7583809577),(1863,15053106176229332729888),(1864,1842020078028251140),(1865,8389492795),(1866,1153061708313116735),(1867,490947889351532594),(1868,13429788191944442781740),(1869,7583809581),(1870,508967238012370989),(1871,108307734503444),(1872,51682885672985),(1875,1148541615004565708),(1876,222109872152620),(1877,563017029469773901),(1878,8449599696438547423365),(1879,11207688214),(1880,30225101070444464668033030),(1881,554003234286264358),(1882,240189082819664412155060797484),(1883,77380661294670157846200361),(1884,34088417566757),(1885,57181517570055),(1886,468430992672546863),(1887,53332018634781),(1890,508963938873499696),(1892,77077323026144019138609168),(1893,1842020077893992452),(1894,1148557008301703358),(1895,12027628455864977121286),(1896,123616465476733266517180420),(1897,52232909922372),(1900,441403896880578610),(1901,572025878461669447),(1902,572025877991931983),(1903,37480242601799905253621788),(1904,12839492374438441771036),(1905,29140078370836),(1906,8389353557),(1909,14610258207224705490976),(1912,4501469469831491633191),(1914,1148550411634647238),(1915,30226281806164425760096260),(1917,30830486412042050748956678),(1918,9408979012007419617437),(1919,3689740674640413638676),(1921,572013782290120726),(1922,222105241460768),(1924,1153061709319823535),(1925,5192910944804581875748044407021720),(1927,53332488618009),(1928,37936708091909),(1929,42374172999981008267325882664245002392),(1931,626465670072890648455405158480),(1932,72542190500197424905486377),(1933,3763586205431351590988),(1934,1783494178157273166),(1936,46732801286149),(1939,68725651382341),(1940,563000536661114957)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2752866,get4 s2752866 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2752866 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x155e0f98dff1c71 0x185c31689851209 0x155c43586d50be6 0xd0419383490336) (w 0x155e439867f052a 0x95c0f987291d6d 0x7ce583898510d6 0x21b40a58be717ba)) (q (w 0xa0a2abc8730aae 0x18b42a885c9072e 0xc9c19486d50be6 0x23e2141c2950682) (w 0x21b40a58be703e6 0x155c26c83ab0506 0x11d42a381570196 0x21cc33f82f906fe))) (q (q (w 0x369c0ac8419105a 0x7ac0e280af09be 0x81c20e834f083e 0x7ce16f82150802) (w 0x3c5a141c93f1001 0x37141da83bf04ce 0x854200841d069a 0x7ac10380af038a)) (q (w 0x7cc0f58dc103e6 0x10741a68dc50762 0x2bc0e282150802 0x3a5472b42f9840e) (w 0x137c1fd81f10be6 0x151e39a884086ff 0x1b6c35585330742 0x132c2a345578cfe)))) (q (q (q (w 0x1b6c1bf81af0aae 0xbe423a884909be 0xb7c10a81eb015e 0x9a20f9c20703e6) (w 0xb8217cc0f5034e 0x137c17c8807095e 0x21ac4398477092a 0x2ff2170c7ef105a)) (q (w 0x1f9c3fd86db11d6 0x1b4c19c898486ff 0x14cc1d087c50c6a 0x1b6c35588fd035e) (w 0xb841bf88490cfe 0x99c6d38159038a 0x7ac0f9849508ee 0x2bc26f82150a86))) (q (q (w 0x182478c4475840e 0x14cc6d483db0be6 0x20dc41886db035e 0x99c170837f08ea) (w 0x7ac0f9849508ee 0x2bc26f81591b4e 0x71410382150a86 0xd34719876883d7)) (q (w 0x13b42758215069e 0x7ac1978b47015e 0x6c5e041f3840e 0x17543d48edf1bc2) (w 0x2d1c0f9841d0842 0x13ac276832f1caa 0x2bc20081c503d6 0x8541038da702b2))))) (q (q (q (q (w 0x35846fe40af828e 0x34846bf82b3069a 0x51e20087f90fce 0x20dc3fd80d9083d) (w 0x7161598d6082b3 0x1a446e283b516e5 0x7146a241eb8b8a 0x8566af8e0283e7)) (q (w 0x351470182390969 0x100415981c5058e 0x15aa133c0cd015e 0xb862da81d30bba) (w 0xdfe1bd837d09e1 0x321223acc151615 0x151e4c284b58672 0x47c0498d4b031d))) (q (q (w 0x7ce20081f28127 0x2cc409a8e4113ed 0x155e0f987e7018e 0xd1c4fb81171721) (w 0x1d4a2eac32d168e 0x155c1c0463598f2 0x13941c6851d1c3a 0x8522abc01d09c2)) (q (w 0x1f9c0e280cd0566 0x155c78787f9028e 0x232427084e5015e 0x18d20a3c401083a) (w 0x155e2ea821596fa 0x2e8c33e4635904a 0x15cc3a98bcb0cae 0x3734196832903f2)))) (q (q (q (w 0x38c00282bb168e 0x38743bb87150e8a 0x67400e84e109ca 0x1a3e1a6883e8c73) (w 0x7cc2ea82151069 0x2324200841d003a 0x378431c8440842b 0x211a31cc1f30bab)) (q (w 0x1752348c3950d2e 0x1ddc31a85d5833a 0x7427084e51c3a 0xb1417588251e4e) (w 0x18d60948401083a 0x1ddc10a819d0c71 0x13842728e1d0702 0x232400e86350252))) (q (q (w 0x8560578401083a 0x4d4380803b0881 0x10040d080c71d22 0x1fe42ea85568c73) (w 0x38741c087770c72 0x107400e84e109ca 0x100479445578802 0x1c9e32782c68bab)) (q (w 0x3bec19683291ab1 0x1ca622088c505ce 0x1fe239ac6950ff1 0x155c1c68f0f0baa) (w 0x107405782c50c6a 0x51a2abc8c90802 0x1ca20a3c557042a 0x85615980cd0802)))))) (q (q (q (q (q (w 0x100420e8691028d 0x18e41c68380828f 0x100420e801d1e1e 0x28cc3f445579192) (w 0x51c6e283b90c6b 0x205a0a3ce050802 0x1ca61758691815e 0x33c20a3c5d5028e)) (q (w 0x51c42345d58b56 0xb1c2a88e02828f 0x71415986971abe 0x100420e841f019a) (w 0x51c05788290e9b 0x380c11c8340828f 0x15cc0fc4763858e 0xb94173832d0ed3))) (q (q (w 0x51c42347758876 0x1fbc06c882c828f 0x193c74b86968eff 0x1a5239ac7350fce) (w 0x1ea62a887938e4e 0x155e27284e10aad 0x37ac0208a4b156d 0x20f436d82828f57)) (q (w 0x107c06981470cfe 0x21243f485570802 0x1f3e0cf87ca8507 0x23ae2da85d90ad5) (w 0x1eaa482c5e50711 0x19f432b497f9da2 0x2d1c22087750652 0x38c6f08005015a)))) (q (q (q (w 0x14941c6898e815b 0x1ca41414775833a 0x29fe19c8c868507 0x1fa2590c5e70d59) (w 0x37c3f345578aae 0x3c2a4f8c9f10fc6 0x10dc20c84cf0db6 0x1dfc4f884df0cce)) (q (w 0xa0c20f81590aae 0x17b20acc1470802 0x5cc358807d00fe 0x2dce19c8dda8aaf) (w 0x19fc36a8339133d 0x1d140f980ac971f 0x38743bb83810e2a 0x2e4e27084e50802))) (q (q (w 0x1a3405781570d1e 0x100420f841d003a 0x1a3e0a381590252 0xd341c081f31051) (w 0x1004141841f083a 0x20225d5c4e109ca 0x1a3c5d5882f1d7e 0x199c17a468f8506)) (q (w 0x29fc18b82349757 0x210c36c8ad505c2 0x99c10a81090cfe 0x64c5d58829038a) (w 0x55c5c9838d0a4a 0xd2c34684df015e 0x100420f841d003a 0x56427084e50252))))) (q (q (q (q (w 0x1a3c2a181470506 0x743ba87fe82b3 0x85475f8800842b 0x1384347854302b2) (w 0xa0c20f841d09ca 0x23640fc41598802 0x8ac57f83b9077e 0x195c23f867d1b8a)) (q (w 0x152c16342158e8e 0x51c34680af042a 0x1bfc0f9879b06fe 0x33420e801d038a) (w 0x5641598401083e 0x1d9c3cd837f06a6 0x107400e882903e6 0x5642008283083e))) (q (q (w 0x56606f8800828f 0xa1c30342159052 0x6bc403422b8c56 0x51c4244267834e) (w 0x69c0d687ca828f 0xdfe4cf88e68507 0x18e223fc6db099e 0x13946a187e901ae)) (q (w 0xbac412454b828e 0x1a3e0d387fc8c73 0xa0c6948bd71019 0xce466c4775834e) (w 0x4411a808d001e 0x2b40a7814d0f9a 0xbac2f388231a52 0x9a45ee86b102da)))) (q (q (q (w 0x1dd433f8129063a 0x3a056c4df0182 0xbac3fe40118022 0x152c31c80ad0eeb) (w 0x128c24a80af0802 0x128423b8777094a 0x51c6a1871b0e92 0x38dc3fc40ad89ca)) (q (w 0x2e4e19483428a97 0x241c14382910eaa 0x38dc3f1849f063a 0x128c24a854b0cfe) (w 0x350c28d8519094a 0x9f224fc14709ca 0x23415c83291222 0x1f343aa85f30672))) (q (q (w 0x18ac11a827f050e 0x53c4838d290522 0x170c70982eb1046 0x69c5ee86b102da) (w 0x152e33f831d01ea 0x151e36c854717b9 0x127c31c854b0ee9 0x12540578d43015a)) (q (w 0x146425284a309ca 0x18d2056c1470a36 0x11dc6e283b90802 0x1c9224fc147095a) (w 0x1e8c76888890456 0x6ac3ca879b1e26 0x137c333843709e2 0x204443887f9092a))))))) (q (q (q (q (q (q (w 0x11dc76f838f0732 0xe4c21080d7018e 0x1fe452183b91dbe 0x11dc2008419093e) (w 0x38ac521422b828e 0x8ac25884af0ff2 0x181a115c14708ee 0x97406b80c71da2)) (q (w 0x18ac39284210f46 0xe3c1c987950f36 0x170c1dc8edf09e2 0x3274358814b1486) (w 0x10040ab831d1232 0x2b40a38477092a 0x25fa0a5c67f0d1a 0x1e6c21080d7018e))) (q (q (w 0xee476f84f10726 0x201c52181130db6 0x51c23b8401193a 0x1aaa24fc67f0d1a) (w 0x151c36d87f516e2 0xed41df8a430fde 0x127c2578dc50772 0x11dc24a84df0296)) (q (w 0x2b4115867f028e 0x75c2ea40ad8e52 0x128c2568dc48297 0x290c1dc814708ee) (w 0x2b605688288457 0xdfa24fc08d013d 0x15c09a437f8db6 0x51c251883c80af)))) (q (q (q (w 0x2d1c0a480b2895f 0xb2c210801f13ee 0x10040e282b303e6 0x38746a180b38e5a) (w 0x11dc27284a50942 0x3bfa0a4c0ad028e 0x283a0cac1950226 0x267c0b9816d00fa)) (q (w 0x1e6c6a284208a33 0x11dc6e284f10726 0x1e44059878a89e3 0x71423b84f11dc2) (w 0xacc54780b38802 0x2b40a384af0292 0x12be39c81cc8293 0x380a278c0cd1c05))) (q (q (w 0x7ae0f58ec50522 0x10643f181ab08dd 0x125426f8667086e 0x110408a81eb0456) (w 0x12b423b8dc50772 0x10040e282b3028e 0x2bc05681490a2e 0x15262a48bd48a97)) (q (w 0x380c11e82390139 0x152c4008ec90a92 0x1bcc382806303d6 0xb1c6a9811501c2) (w 0xed41e08441129a 0x12b41158dc50772 0x51c23b8495015e 0x10040e281490a2e))))) (q (q (q (q (w 0x195a0f5c0ad0566 0x7ac059422b8ed2 0x2b40a48517028e 0x212405682b3151e) (w 0x2ce1c98420815b 0x51e200833f083d 0x2b40a4cea10fd1 0x3074308864483d7)) (q (w 0x1ab41cf8315130a 0xcfe33f85df0d56 0x17240e382910481 0x1d432b867b0e9e) (w 0x1c341f38c270a76 0x1e146f583810566 0xe341d989f718be 0x68c055801d1a8a))) (q (q (w 0x147c20e8147033a 0x10f401f85211192 0x20d203ac8970802 0xe220a3c82505d6) (w 0x2346e482418a26 0x8d469483390f9a 0x208c0a7814d02a2 0x1b640b685e51c26)) (q (w 0xc7407a82f90d62 0x1ff440a868f1232 0xbac414414f8cfe 0x12940a3814f02db) (w 0x1d424a80af0946 0x2b444b81090252 0x142c120407583d6 0xcfc0a7c547028f)))) (q (q (q (w 0x1c40a142418db2 0x64c0d1846b0fa2 0x30407089f71dd6 0x10dc20c8115129a) (w 0xfc08485170cce 0x1d4200843d112e 0x1d634881eb015a 0x1aba17cc14d04c9)) (q (w 0x9fc48e43c1930a 0x20a439481ea88d7 0x152e24a824083d7 0x3bda31ac0751079) (w 0xadc00f86930aa2 0xb2416684210c9e 0x27439b46398802 0x380c031823d0472))) (q (q (w 0x3c742a483b3077a 0xacc3a682c71aa6 0x1bdc4fb87070e62 0x2bd431c80ab01c2) (w 0xfc09480af0802 0xef60e382c6847b 0x1cd434b839506a5 0x1a341628401083a)) (q (w 0x7342e689888c73 0x106c78e854908de 0x106431c82c7092a 0x1d40578667086e) (w 0x2a3c3f181ab0a0a 0x27dc75086350566 0x1bcc39c8d450ece 0x100421e803f01c2)))))) (q (q (q (q (q (w 0x2b40f58897022a 0x133c53f837e88df 0x11bc3fc86db06ff 0x1f8c0d585050212) (w 0x225c31a82b3151e 0xb240568ea103d6 0x692237c1eb0566 0x14141bf409d813a)) (q (w 0xcb44ce41a58db6 0x211a1bfc6071b9e 0x99c084823d034a 0x225c31a8401087a) (w 0x1d40f580df015a 0x7ac06f880108de 0x1d642481eb129a 0x2b61968287068d))) (q (q (w 0x7ae4cf8ad10469 0x97c0fc423d84ae 0x15266e68b4708df 0xb9c35b83350455) (w 0xc9c0c7422b85ca 0x46e08d82f8866b 0x20bc46b85b50c81 0x98c0fc42f99066)) (q (w 0x1d1c3b8836c8c6b 0x98c020863983f2 0x110445b82e90aea 0x1d419784ed0802) (w 0x98c31c467b815e 0x1b0452483bb0aea 0x10f401f80af065e 0x18e603a88970802)))) (q (q (q (w 0x1a3e06380d70e01 0x1fa2348ca2b05b1 0x19ee394867b0226 0x18e2386c53b179d) (w 0xd0233dc8290cf6 0x14ca392c6bd1c3e 0x1cb6373872987d2 0x3c72398cb810681)) (q (w 0x107406680e113ee 0x176463147358842 0x3bda39bcc490b6a 0x15cc1b6474d9e22) (w 0x1d1c35b87710cae 0x10ec11582e705ca 0x2741a3422b89da 0x2761978b6b04c2))) (q (q (w 0x2740fc870d0ec5 0x1ccc382874300c6 0x1bcc37b838f0736 0x1cd40708edf13ee) (w 0x2a3c19789b10842 0x13b42758d530566 0x7141158441022a 0x19ec05780750566)) (q (w 0x18d436040638802 0x290c031409d933a 0xacc05784e70456 0x19ec03a8401038a) (w 0xcbc3b140638c72 0x13b41c0834d0566 0x107403a80af09d6 0x107c06681c503e6))))) (q (q (q (q (w 0x18e433d840100c6 0x1d655e858880c7 0xce2b58cef0065 0x2be40980d30ff5) (w 0x8ae40380d30fdd 0x239a130c109112d 0x8dc489439b8dae 0x18e60e98a3a8c6b)) (q (w 0x162233dc4e7112d 0xe8429946b78c1a 0x1b6c28287c50d56 0x184c322470d8cfe) (w 0x1cce4c286a9053a 0x159239ac6e71891 0x8d23b4c5d90b6a 0x9b40c747758bce))) (q (q (w 0x1e2e5148a908f0b 0x1e462518a030d2d 0x15923cac96d0ac9 0x128c20f479b9426) (w 0x1aac1d08ce88f47 0x139c29048158f8a 0x235e19382e4906b 0x1a5a473c1130cf5)) (q (w 0x1046f549078946 0x24761748a331223 0x22b24b6c32f1635 0x2626400897f832e) (w 0x19ec4244a299946 0x15940178a129523 0x95c11a4a138ace 0x2c6e720813495a3)))) (q (q (q (w 0xe225c0c3631465 0x20a5d5c4bd099a 0x65c654408387d6 0x18c41db862c9797) (w 0x2ff630d86d4979f 0x260a631c6df0cd9 0x30245854c8786ba 0x1cce1f487329813)) (q (w 0xbe2645c6151b51 0xc5c4cf8c1d0c22 0x1cc217cc6230d1a 0x106c16447318662) (w 0x286c3494c9d8d2e 0x274c33888489437 0x336644f87f49953 0xdda674c5f30b19))) (q (q (w 0x357436a4cf18c2a 0x7c49d4d21831e 0x352e71a88409a7f 0x225c17383b91221) (w 0x394a488c4010882 0x2a744244d538652 0x358e20b8c7a9ab3 0x1fa26c0c1e705cd)) (q (w 0x12744894da785e2 0xcdc4ff4dd1895a 0x376e1f7853693ff 0x5aa665c5051995) (w 0xda46e14de182a2 0x37b60fb89809b87 0x18ba674c36319d1 0x68c1a2462f87c6)))))))) (q (q (q (q (q (q (q (w 0x1b042ba809c868b 0x73204ec9b1135a 0xf7429149ad9cb6 0xca419689809bfb) (w 0x38ae1bb858e9c0b 0x1cea0d2c1090349 0x19643b4473b8652 0x179c47c4e338e6a)) (q (w 0x27fc4cf82351c6f 0xfbc1c44a7f94fe 0x1a0472bc3e91ca7 0x24ea3dfc7350f7e) (w 0x5c166474d8e9a 0x3a561598a8e9277 0x1aba74bc4690a69 0x11fc4f84ea3933e))) (q (q (w 0x37c409447f8efe 0x144c30a8dde8eff 0x3b06004835c9d4b 0x14ca454c1c11151) (w 0x38c2761c3cf078e 0x12c1bb4ec7865e 0xf541eb833a9d93 0xf545964ed58c32)) (q (w 0x2fa276bc67f0d9e 0x3b8c3de4d839b06 0x3b7e24283888f7b 0xe02770c11314bd) (w 0x38dc5854ee789d6 0x38de5968339130a 0x159a774c117087d 0x162a704c5631c12)))) (q (q (q (w 0x2b8462a4eeb809a 0x3bb6581881698ab 0x269a777c6170b11 0x243c56a84950cb2) (w 0x1d42c549a78bb2 0x3b860f88ee080eb 0x18c481854f125d 0x21dc2cc88748a9f)) (q (w 0x3bce06c854e9207 0x3bbe11a8a0d1ddd 0x8d277bc5df0c91 0x178411a4ef98c1a) (w 0x3c0619b82349df7 0x20fa783c29f1549 0x3c364148f0b84ee 0xe22787c26b0c81))) (q (q (w 0x23741794f118bbe 0x37c4ab48dd8cda 0x165c5d74f139002 0x3c56309863e975f) (w 0xd0a787c2751e1d 0x68c02f4f17865e 0x14fc6da8c6880bf 0x30544cf4db58b66)) (q (w 0x3c662ec867f11f2 0x7c44da8801150e 0x36d420088dd1082 0x1b8c20c85d91672) (w 0x23764148f0d0b66 0x26d654282430ac9 0x33a2543c26b0c85 0x23744224db583ce))))) (q (q (q (q (w 0xcdc47648dd902e 0x15946d8890a91db 0x1b8c56a86590ac6 0x319a485c5b30bb2) (w 0x1e843574c678b4e 0x3c364ab883e8f43 0x205a78fc61d140d 0x1a0c3ba4f239e16)) (q (w 0x179426b86aa8eeb 0x51c1308a7e9e4b 0x1fa440081a71e4a 0x98633f80df01b2) (w 0x20044cf8b211615 0x137c6ef870304f2 0x37c424867f04c2 0x29fe753853084c3))) (q (q (w 0x24244a682611e45 0x1aac32c8a8484c3 0x2c8669c88429213 0x22a41634ea7902e) (w 0x3ca626f86c09e4f 0x98613088dd1d4d 0x1aba46ec3911679 0x20a2753c3fd1dbe)) (q (w 0x246c1426184c2 0x3cae1938e309dbf 0x14da796c3a10f89 0x1aca797c469036a) (w 0x1dd64cf86af0eea 0xc8278fced71e3d 0x3cb43554f31860a 0x8d42f586b29e5b)))) (q (q (q (w 0xd747044f33933e 0x398a79bc00b1e6b 0x6f41634e638bee 0x3cee13088449e73) (w 0x105a79ec6151165 0x162a05ec0bd091e 0x9ec715448f86e6 0x371a048c0950122)) (q (w 0x115c728427b8a0e 0x2e5636d8b949b8f 0x2a224d0c5971341 0x1b840dc4a898a26) (w 0x38ae0d58e768373 0x2b9a5ebc51117ad 0x167471c4ae78b32 0xcfe36c833e9c73))) (q (q (w 0x3b52049c00d0125 0x1b6478c4e518c2a 0x24613980909cef 0x36e2132c1a704c9) (w 0x142a4427383ea 0xbe636c82f88a93 0x31ba399c6e70e65 0x2c8c6e54c6f876a)) (q (w 0x2d6664a8b589b73 0x46a049c3870125 0xc7417c411b81d2 0x2cb46938d5085f3) (w 0x11d60a38474992b 0x125448c897f100d 0x1b5c4ad867f1192 0x25fe26f8e369193)))))) (q (q (q (q (q (w 0x232633f8a291191 0x125425289190fc5 0x212446487e89453 0xcdc5c248c984c2) (w 0x98417788c89b97 0x19fc19c8dca9193 0x38de2828e369dab 0x3c662ec8cd115a9)) (q (w 0x37c2579c19315e5 0x1f4426f85330742 0x6ac3598d9d112e 0x2004145831d1b5a) (w 0x19ec41e86e5065e 0x1fa233dcbcb0226 0x232433d8d9d85de 0x72a33dc81704c2))) (q (q (w 0x1a0c77d41cb9c02 0x23264cf86af0d66 0x20a26f8c35d0ad5 0xbb44a74e019a02) (w 0xe94355467b8cf6 0x19ee33d8844929f 0x17ee2fd85f51bd5 0x151a6b5cd6b0c05)) (q (w 0x372c6bb4efb8a0a 0x3cfe36c867f1e12 0x84a5b1cb6311f1 0x27ac3034f418b36) (w 0x3d160a8818a9e87 0x3d1e0ce81a10fc5 0x14927a4c1130269 0x3d227a5cd43166a)))) (q (q (q (w 0x3d363478f4980b2 0x225c27284e11e95 0x44c0d08f4d1e97 0x1740cf81349e9b) (w 0x1fa40898a909e9f 0xbbc1304a91907a 0xc42548c8451522 0x1fa27a8cbe71942)) (q (w 0x3d4e7a88a1f943e 0x148426f867912f9 0x16ec3f486d70342 0xff424a846d0cda) (w 0x10dc18e8dad1232 0x3d4c36b867f0832 0x67437f8e0a8cf3 0x44c08b87e301ba))) (q (q (w 0x3d344064f558156 0x7bc5254f4d81a6 0x3d2c26f87010e06 0x374065819d0a42) (w 0x19fc51487e30fea 0x19e47aa8f4d0dae 0x1b5c4bf40cb9ea6 0x19ec065814901bb)) (q (w 0x3cec1778a911e76 0x2ca447c40cb902e 0x52618e867f1232 0x2ff2065c0cb1089) (w 0x50a33cc5130672 0x3d44115470180d6 0xac446b491985de 0xff41c482d91dae))))) (q (q (q (q (w 0x44c18e8dad0292 0x1b5c06087ef0456 0x21bc33d891905de 0x5265488f3b0196) (w 0x14fc2d486150279 0x44c06e843e91af 0x52417784010fde 0x2a44065886f1e76)) (q (w 0xc740148bc68197 0x287a014c6e5099e 0x19ec060802905de 0x14ca014c2610196) (w 0x6ac28181730106 0x7740f085e50712 0xc746d68bc70d66 0x30450f86e5099e))) (q (q (w 0xa413080cb0cf6 0x202a014c26105de 0xa4422408381be 0x32e3c2833a8053) (w 0x247206ec26d0da5 0x2d1c20080d70226 0x19ec50587e88293 0x19ee3718cb084c3)) (q (w 0xbb401482f104c1 0x26c2014c8450052 0x8cc77742619bf2 0x21be3da88168f0b) (w 0x2f7c40f85951041 0xa443780629043 0x29246da86c09233 0x25fe2738993123b)))) (q (q (q (w 0x176435884950839 0x24bc50b82cc9417 0x285e031859101be 0x28a625d84f90a61) (w 0x2122548c32f12fd 0x18c2c889b5122e 0x246429f85d90052 0x1ada48bc8490db2)) (q (w 0x14fc4d389851e1e 0x1b6442449b58bb2 0x100448b89b51653 0x246401480630b22) (w 0x245e01480631b42 0x100403185911521 0x245c5fec83d0052 0x245e01480631b42))) (q (q (w 0x272e29f89cb18cd 0x3c3e2ec85911b42 0x269c78789b51b41 0x100448c89170dce) (w 0x245e01480630b22 0x3bfc48cc4ed0291 0x3bb24d3cea10226 0x245e0148063122e)) (q (w 0x142c60e89bd1ddd 0x182464683370b0e 0x26d633f86d91aee 0x307411a85e115b1) (w 0x1b646bb8ca1066e 0x221256cc9171092 0x210277fc87d0b2a 0xa40318f0f8b2a))))))) (q (q (q (q (q (q (w 0x3d2e56c883f1e77 0x33da47fc8ff10d5 0x2d1c0708df916d6 0xcbc4d8854f038a) (w 0x20b27a6c56d0802 0x2a444344f519522 0x16442008f511e9a 0x3d2c48b820700c6)) (q (w 0x6ac11e4f4d8052 0x95c2f081ea847b 0x37e40d7828b1a76 0x30406f80e1042a) (w 0x153c0e28b470fd2 0x10041978ef31362 0x145c2b68917040e 0xa47a58f4d0dce))) (q (q (w 0x20fc79d883f1052 0x3bce12b82608a9f 0x319c79dc1bb1319 0x20da7a6c5d91e97) (w 0x10044da8f4d1ea2 0x16442a789170a7e 0x34ea4dac02900c6 0x34ee37385d9099e)) (q (w 0x34ec3df84cb06b9 0x158c0ec89b50dce 0x164420c853f18ce 0x176448b802900c6) (w 0x7cc6a147bf8a9e 0x125469588851126 0x153c200892f083a 0x3cec47547bf8f7e)))) (q (q (q (w 0x153c48b87bf0696 0x39dc54788068f7f 0x153c3df88730566 0x9fc4f986488f7f) (w 0x1ffc0ce89b58692 0x1b6447c82f9092a 0x1efc41b82dd105a 0xa403185910d1a)) (q (w 0x188c2a785d90a86 0x6ec47542dd922e 0x1004210834b059a 0x7143b142f9922e) (w 0x3343b1c32f0566 0x81c20082f985f2 0xb742a78543122e 0x2e541c442dd9052))) (q (q (w 0x2dba3dfc4bb0996 0x85437385d90cfe 0x10044248d2b099e 0x100417c82dd0a9e) (w 0x153c2a18917040e 0x39046f542dd9052 0x44c519813509ca 0x31c06b81a11d42)) (q (w 0x165462f42f98802 0x149401d82f9071a 0x6840898a33026a 0x107400e8063018e) (w 0x1fca2a7c401083e 0xbac547c7f10b2a 0x23fc2a5854f16df 0xa40318ad91dfe))))) (q (q (q (q (w 0x3a822a5c2dd122e 0x2ff42a549199232 0x23fc4738b6e95b3 0xa4031854b15b2) (w 0x2ba2a5c2dd122e 0x261418e892f1942 0x23ac1a582eb1416 0x10040eb87690cb2)) (q (w 0x23fe48b854b05ba 0x8ac4738c830fc5 0x282c18e88ff125e 0x1da447586590696) (w 0x10042a582eb03ae 0x2c32115c2dd122e 0x3c3c41f454b930a 0x18345c08e1491d7))) (q (q (w 0x18c2a585910466 0x107c24a8dbd122e 0x1b9c16e80290802 0x1eca47fc7e90456) (w 0x212433f8c8d067e 0xcbc48c433f8dce 0x23fc48b833f0ada 0x23ac3f482dd0456)) (q (w 0x245c175802900c6 0x1ccc1c4433f85ba 0x12ec265865915aa 0xcfc0eb8e330ed2) (w 0x245c16e822b0dce 0xb7658889028457 0x8ac0148dd900c5 0x20cc2cc8830867f)))) (q (q (q (w 0x1da611588428e67 0x1da43d9c5991081 0x21ac2cc886c8ed3 0x240e17c87e891ff) (w 0xd2c48b8e690ba9 0x20a42eac33f125e 0x8a61148e029233 0xdf424b835317dd)) (q (w 0x33941148a0b8f3a 0x7140f987670efa 0x3340708a910566 0x18c2c884010d1a) (w 0xcfc2a18917040e 0x20f448c856d0052 0x14e467249199052 0x6ec1be85670f3a))) (q (q (w 0x1d8c163834b18be 0x10044498d43083a 0xacc11480630b22 0x253406680e10a86) (w 0xcbc273809c86fb 0xdf43be8ce51416 0x8a437b87670e86 0x253406680e103e6)) (q (w 0x100415981c50a86 0x1a3448c873311fe 0x245c103802900c6 0x210a04ec33f0456) (w 0x8f413042298f66 0x27c43fd81c5099e 0x15b404e82070802 0xcfc48b853f0c72)))))) (q (q (q (q (q (w 0x30401480630b22 0x175407080cd01b2 0x99c77981ea847b 0x71410a828b1092) (w 0x145c1038401047a 0x245c31c856d013a 0xcfc29f8a170b22 0x175407080cd0182)) (q (w 0x11fa11ec02900c6 0x69410a42618f0a 0x984159891104ce 0x175406680e1047a) (w 0x15b404e8517142e 0xcfc48b853f0c72 0x20a401480630b22 0x6962cc8842813b))) (q (q (w 0x8ac031809d0451 0x3a7c0a5409d8052 0x85648b833f013a 0x8f601480630ed2) (w 0x8f42b689031079 0x98604e891705d6 0x31c06b8ed11a85 0x21fc3fa88930a9e)) (q (w 0x1fca133c40110da 0x99c2cc886b05f2 0x8f413082eb00c6 0x245c04e822b0052) (w 0x1a843d580ae8457 0xb64197831d0d4a 0x24441dc82b10292 0x31c08980d71466)))) (q (q (q (w 0x15942b684011d42 0x3040eb85910a7e 0x85448b833f013a 0x1fa401480630456) (w 0x1da404e891705d6 0x205a014c02900c6 0x4c204ec8291e1a 0x10444bc40af821a)) (q (w 0x526088843e821b 0x1f1210ac6e51a81 0x14dc6c78cff17ea 0x28a41c4422b898e) (w 0x8f629b8d8f19fe 0x98607784111201 0x10d2133c60d0c8d 0x1f0c46342f9805a))) (q (q (w 0xa045f2433f8cfe 0x1b9c36c887286fb 0x14e6014883888ff 0x153e03c810102e5) (w 0x5440c08df30141 0x7060e086fe8303 0x140c2eac08f031d 0x8fc11c86308d43)) (q (w 0x9b613682348e67 0x29ca3b1c2911d51 0x200a3b4c53f03b2 0x6023bec4c7099e) (w 0xd220c0c0790356 0x120a3b1c3430ec6 0x120e27584070cee 0x51a33bc39d06bd))))) (q (q (q (q (w 0x141464a478589a2 0x14a3cec67f0db6 0xad416447ab80ce 0x17cc71e8b508f67) (w 0x44c7578113116e 0x1df63be879c8f87 0x44c6408cf3105a 0x38044a688370052)) (q (w 0x34d46da88f49127 0x3bc0b248f593b2 0x139c08988f482cb 0x9f4507818c91eb) (w 0x2a4247fc3cb0792 0x139c377889b0b5e 0x1fa2481c6b5065e 0x226c4bf48939126))) (q (q (w 0x104221491789ce 0x26c248cc11705ce 0x3a8a4bccccf1876 0x37cc1fc497f89aa) (w 0x230a505c39d078e 0x135448084350f8e 0x24061aa83888f8f 0x3a507c35f1b15)) (q (w 0x3d245b34a1786b6 0x1a0420788a69453 0x44c4a248a789aa 0x70c0de8d569523) (w 0x118c65a88b495b3 0x118c41e4b0d8dca 0x2dbe2d0883e9623 0x19ec5864b819086)))) (q (q (q (w 0x1fc5074b0d88c6 0x13540b9854f0aae 0x155e1598ad88a9f 0x283e33f8f0912fd) (w 0x1e7626a879d1091 0x23440e829b04f9 0xb1c28c85570c2e 0xc9c0c9819f0fae)) (q (w 0x79c712832d0652 0x155e159811305ce 0x390437f8e0b1bf1 0xb9c1968557026a) (w 0xacc3ce88731c4a 0x31406a856d0226 0x3804068880109aa 0x21322abc8930182))) (q (q (w 0xa42ab88590efa 0x155e44980d11c02 0x9f23bece411bf1 0x7f414d808d0672) (w 0x1e760d485190c2e 0x28d256ccd290fa1 0x390437a4be59c82 0x68470546f58226)) (q (w 0x97c37a86ff1bf2 0x44c1598e2505ce 0x224c06280d50ada 0x137c45e45578aae) (w 0x144c6ef46f5864e 0x22f62ab88289127 0x323460a87851aa1 0x2fbe33f86d91aee))))))))) (q (q (q (q (q (q (q (q (w 0x2825fec3070641 0x30ee1af802b004e 0x45c14a82871bf1 0x317e6678cf71362) (w 0x8862c782210b0d 0x13ac641c407087d 0x1d3c3a28978992b 0x34ee45e87e892f3)) (q (w 0xb1c5b5820903f1 0xacc37b87430682 0x3926a1c9b1065e 0xb1a6abc6f30e22) (w 0x390a6dacd570036 0x6a428c4deb8812 0x38ce19789169c2b 0x1b040f38ce91325))) (q (q (w 0xcbc273896b1136 0x1e7626a879c9c7b 0x3a2a721c2951a29 0x1aac29b85c307b6) (w 0xa5414b87cc9cd3 0x3a8e06486fe9cef 0x2824eec9dd0681 0x1bc4744ed1810e)) (q (w 0x1a44744ef388ca 0x2bc42088ef3001e 0xbd46878d3b08ca 0x3ec46648e99052) (w 0x88417a4ef381d6 0x14bc1ce83890796 0x10fc22084df06c6 0x311c08484c7035e)))) (q (q (q (w 0x2bc4207865f07fe 0x88669d84651de6 0x3bce1ce83cb0711 0x317a110c22111d1) (w 0xacc4a682c70036 0x23a62b68ccf022a 0x2db262fc87310da 0x317c4164b6d822e)) (q (w 0x1d6c72942218442 0x119426385371b1e 0x3c360d78c5f8dce 0x2c5279dcd3b0442) (w 0x3d360e189c5938a 0x255c3d380c1162d 0x1e9c2c182cc962f 0x6c6a145838386))) (q (q (w 0x45c159894d058e 0x15b41978ccf168e 0x34ea6a1cf3b10e6 0x8846a1882d1e1a) (w 0x350e1af8d2e8443 0x14dc40a8cff0cb6 0x1b9407d813f0b52 0x19ec5868215098e)) (q (w 0x88441e881588ce 0x3cee29c82219a76 0x369607b84d51b49 0x95c15983bd12f1) (w 0x2c742b68da5133e 0x67478b497990ee 0x23a44bc880d1ea3 0x25e628b86ef09ce))))) (q (q (q (q (w 0x23a441185ab1c65 0xadc5cb48e992f2 0x103c2164979859a 0x19027a9c4bf172f) (w 0x17642da8a6b0c1e 0x2344714f559a56 0xacc0f882e691c7 0x17642d389ca9eaf)) (q (w 0x34408887bc9397 0x15a23dec0d10262 0xcdc64c442b8856 0x3d6e20786649eb3) (w 0x3d762f082450c89 0x3542449c60f1125 0x2b527afc67f0672 0x1a044804f618cb2))) (q (q (w 0x312239bcc490e6e 0x182c21489010d02 0x19ec2ec8c6d18d2 0x2f9c33f84748853) (w 0xe9c21a44759822 0x3d8e33f88c70f8a 0x292e0f88a4b0e05 0x196c3298d691889)) (q (w 0x70c2638b17162a 0x3d9632d842c9ad3 0xfa439683d50c89 0x15a473984329ecf) (w 0x3da67af8d769ce7 0x21227b5c4f71919 0x12d27b6c4c71a56 0x131c77d4f6f8a26)))) (q (q (q (w 0x344c11a4efb9092 0x19643418639183a 0x230a689c5b50bb2 0x343c3adc75b1e22) (w 0x2c127b8c4c708ca 0x103c27b8cf9060e 0x23f419f8389160b 0x131c7b887fb1822)) (q (w 0x103c1838cf89ee3 0x23f419f83890642 0x20dc62f81b51822 0x3dc67b884c70fce) (w 0x131c19f8b0511f9 0x2c164248c110712 0x131c23280fd0eb5 0x3d7e7af86d29ee7))) (q (q (w 0x350a7bacb951091 0x1cda6a1c4c718fa 0x3f47b147379a26 0x2ff2689c4c708ca) (w 0x103c67c88e119ba 0x2ff623284c711fa 0x33ec45988e11e61 0x363c29681b50796)) (q (w 0x163a66ec50108ca 0x33e630c820106e6 0x19fc79684651279 0x359c5964cfb898e) (w 0xc9c060843307fe 0x10ce0898e25129a 0x3864798861d0da5 0x359e05a81068c3b)))))) (q (q (q (q (q (w 0x16ea7bbcf090a95 0x3a961788a9f1d4a 0x243c59c865919a1 0x243e2d985d91892) (w 0x34ba668c65b1a85 0x1abc60f8d438cb6 0xb540828c1f98e6 0x1d6c1f48cd29ef3)) (q (w 0x131c7bc475b898e 0x3cb467f8cd099a7 0x131c66a4cff898e 0x2be47a94cd588c6) (w 0x156c6a14af98d02 0x156e2638c730d5e 0x24044828cfd1a5d 0x156c10a4905898e))) (q (q (w 0x166c420455b88c6 0x386478f4cfd9086 0x23f419f81631e62 0x14046454d2f898e) (w 0x350e6de854a9917 0x3c0664c8f6f1e01 0x745f183970dfd 0xb3432a82b5056e)) (q (w 0x168c0e18b150f4e 0x1b4c25a8dca856b 0xfec41481470be6 0xe5e608867f102e) (w 0x12fc5c28f590711 0x20c40a38547096a 0xe5c5f78c110cfe 0x12fc2858546872f)))) (q (q (q (w 0x20bc76a8c990712 0xe5e7918c11072e 0x151e117829f1879 0x3c125c2c4a90a49) (w 0x2e745a5cb4b0eee 0x6746fa8be38a46 0x2d642738b1d1002 0xe5c40b88291092)) (q (w 0x27121cbc83d1e46 0x27160e188c70b86 0x19fc64c8f6f1b95 0xfec5fb860497df) (w 0x2fbc5354dcb8f5e 0x2ebc1048d9897df 0xeec6b5836c8413 0xb8c4c9857504c6))) (q (q (w 0x45c44d86c1148e 0x25162738945065e 0x2db46f583331e4d 0x26dc4544d6b8566) (w 0x37ac6b582c716da 0x93c61e48a98566 0x139c47d424f814a 0x31243378d2b1092)) (q (w 0x6745ab8c98936f 0x13544138a6b0ffa 0x1ef40d687fa9ad7 0xf5c40987e1049e) (w 0xf6c32283890c1e 0x149413f82810526 0x3cac64c47bd8692 0x13544098a6b1016))))) (q (q (q (q (w 0x36640ce87bc9b33 0x13542ec89cb1ad6 0x125416284d1097e 0x23e442447bd936e) (w 0x1ef62ec87bd1397 0x14840ce88a90ff9 0x135424a87bd09ce 0xc9c68f47bd936e)) (q (w 0x183c1a4834304fe 0x347e2ec88370712 0x19126b5c6131309 0x35ac1a4827f13e6) (w 0x12542ec8d1f0712 0x26dc3de84d1097e 0x204c5f787fe93e7 0x272a5f7c4d5033a))) (q (q (w 0x26dc2ec8bef13e6 0xa7c12749cb8f7a 0x1f7c4c2809507da 0x6740d187ff14d6) (w 0x125434688350326 0x8d204ac4d109aa 0xfb404781dd0a8e 0x1ffc53587df0856)) (q (w 0x20d40c9819d0346 0x2b545ff86590cba 0x13443de89cb012a 0x1a344db849509aa) (w 0x8d204ac3970bb2 0x25441e424f853e 0x209c58b8836812b 0x17d4104429f90fa)))) (q (q (q (w 0x186c369439795ce 0x151e6d287fc8857 0x20ca3dec1991159 0xad614a8877056a) (w 0x354a41ac349102e 0x1ff414883dd0936 0x37d453b8b591046 0xd241a185210a46)) (q (w 0x354a4dbc095106a 0xa4433f87c50716 0x21fa4e5c823104e 0x3c242e185f30412) (w 0x222c4c288c70da6 0x13844e5829510ee 0x20d44db84df09ca 0x2541a48343064e))) (q (q (w 0x20cc4e2888a8413 0x3d3441b483590ee 0x18b42f98a0710fa 0xa7a41ac8350b86) (w 0x20d446386ab0cb6 0x315415a8341064e 0xa7c5ac8800853f 0x254104819d102e)) (q (w 0xf7c19489128413 0xa7e12d88230522 0x222c1c4842b1309 0x138414f8295056a) (w 0x149419384df09ca 0xa7e1a483430a42 0xa541a083271dad 0x29ac3fe8813101a))))))) (q (q (q (q (q (q (w 0x12fc268829f033a 0x254104849509aa 0x189c35d87768413 0x203214fc3490ec6) (w 0x208c15a8b4b16b2 0x148c6fa8b9d053e 0xa7e2738b1d0692 0x20344548b591065)) (q (w 0xa7c0ce88171a72 0x82604a820909ce 0xf7c3bb873b0685 0x674290852509c2) (w 0x17b43fe83b1046e 0xeac24a84d514d6 0x208c33f88f90d5e 0x1abc33788fa856b))) (q (q (w 0x189e29084950857 0x6840ce85470fc9 0x209c4a586270326 0x1b4215ac437056a) (w 0x125429084df16ae 0x293c445867f0d5e 0x36944064547856a 0x36943fd46278fea)) (q (w 0xf6c6a448359026 0x29ac74585ed011e 0x1abc2e183ab0fbe 0x189c41a867f11f2) (w 0x64c0d0819d0346 0xad462a868d0a8e 0x10aa14fc29f056b 0x10ae0ce8b5b09ce)))) (q (q (q (w 0x25410482b5053e 0xa7e6f58d568413 0x1aba15ac66f1349 0x70416345479eca) (w 0x1cec6f582b31232 0x189e04a88428383 0x2e9a41ac1f11c19 0x148c6fa8ea9173a)) (q (w 0xd2414482930686 0x277c31348a989ce 0x27161598f38936f 0x51c36941c18382) (w 0x170c2f2862d0be6 0x7041a048c7918e 0x135446349cb852a 0x272c41b87ff118f))) (q (q (w 0xa542d28341064e 0x47c50b8e729397 0x2346e486590cb6 0xc5c08d88a70d56) (w 0x1f8426a831f0eea 0x17cc2e186d31026 0x137c28e8d050c62 0x68c0ce81931396)) (q (w 0xa542d28341064e 0x1fec46387e28eeb 0xc9c0ce81a10eea 0x1dd614a85a50682) (w 0x1f866e680171bfd 0x7c471c8ebb0426 0x204c11a8f091016 0x1dd45ac831b062a))))) (q (q (q (q (w 0xa540d081a3033a 0xa541048cf70b4a 0x1dd631389b7102e 0x376155826f01b9) (w 0x4d406780c317c9 0x6b43f281130f7a 0x14941ed80dd187a 0x1ff40ce8513011e)) (q (w 0x125426a8a6b0f9a 0x1abc69485e70bca 0x9be413867f11f2 0x12543168d790a41) (w 0x19fc47c86af0b86 0xd1c14a83271092 0xf6c61e42ab852a 0x170c2f380dd1d16))) (q (q (w 0x204c04788f90a26 0x13542688a6b0fbe 0x6740d187a10d1a 0x25413782ab0326) (w 0x3bb431387750412 0x10ac5274095812a 0x1dd43138095102e 0xad45734095907a)) (q (w 0x16fc48440dd954e 0x199c2b68ae70b86 0x3d3432d89a48413 0xa4439d426f962e) (w 0x572155c3490686 0x4e06781370026 0x9a2067c3df1709 0x12da0aec4d50206)))) (q (q (q (w 0x10ae5e082b59bf6 0x70c58a89790f4d 0x13546d18c9a896f 0x1dd66f58eca8c4f) (w 0x23623d0c05b166d 0x2f8a3dec5f706ca 0x231e0ce8df5163a 0x231c28b8b290129)) (q (w 0x6745278843102e 0xfb41c448c7902e 0x212431189449213 0x25e628b80950db2) (w 0x20ac41482691001 0x10fc01f84b704d3 0x1a3415a8407087a 0x148c0c985a30052))) (q (q (w 0x20ca4d2c51f092a 0x1e6440689b782ba 0x64c1cc83931d16 0x168c291851f134a) (w 0x86401c84b6934b 0xa5401489ab0386 0x2d6c0e1c02904d2 0x168c42183e30506)) (q (w 0x25433386ef134a 0x205c46389790a2e 0x64c3cc89b684d3 0x37d41c8838d101a) (w 0x168c4d2826907be 0x25e437788c7102e 0x9a628b80950cce 0x64c24a81c31085)))))) (q (q (q (q (q (w 0xdec2d185230a3e 0x70c1ee88428387 0x231c4bc86ef04d2 0x205c28b80950cce) (w 0x9a62738b288387 0xdee3bb873b0681 0x210c14a8e8b0b92 0x70c13484e109ca)) (q (w 0x205c28b80950b46 0x210c2e38e8a896f 0x168c0e18269096e 0x12de28b8095102e) (w 0x25440b826914ed 0x70c25b851d0a2e 0x44c21f41c385b6 0x70e0e1883e896f))) (q (q (w 0x38ba3ccc2890691 0x231e21e843f007e 0x14824d2c0b10cad 0x2524dbc4e10936) (w 0x21223afc5170ebe 0x277c3af88171152 0x22a6466818e8ebf 0x1b64466c9451091)) (q (w 0x272e4218517012a 0x1ac418e81c11051 0x3a2c2e181c18682 0x51c45449df852a) (w 0x70435285e502ca 0xce44ef83db1506 0x64c3e88e15011a 0x1bbc33f82950346)))) (q (q (q (w 0x3dc33385170c46 0x145c04a819d1002 0x70c3af88171396 0x5963af819d16b6) (w 0x1fa20e0c1a10fd1 0x5963af81a102ca 0x17cc2e18b8f1935 0x205c4218d051d16)) (q (w 0x9a4377867f1002 0x67428b80950cce 0x1d7c0b2851d09be 0x2544bc8eec812b) (w 0x5960ad894c812b 0x70e4098f691015 0x96c11c83291301 0xb1c1a483430036))) (q (q (w 0xacc48c82b3129a 0x53c41442699bd6 0x9a44248c11029f 0x14765948521092a) (w 0xb1c00d819d1aad 0x4a41598029129a 0x246428e8deb0d4b 0x2fbc0a7475f8566)) (q (w 0x2ca43af88491822 0x363428c414f8a3a 0x25140a7451d81ee 0x1474400414f8c46) (w 0x1ddc155451d8fa2 0x26dc42183dd0ebf 0x5b2454cdf50a46 0x36d2134c09504d2))))) (q (q (q (q (w 0x20a4159894d1232 0x1f44400854f063a 0x153e0948deb0052 0x153c060894d1055) (w 0x53c014819d0346 0x25320a7c2690326 0x34ac466426981b6 0x22a4415c6230a9f)) (q (w 0x6740a78521092a 0x1f440d9851c9153 0x1254400882b1bba 0x254291852107b6) (w 0x1f7c1538f54919b 0x25144248b291a56 0x25434686230346 0x1f7e0a788a9119a))) (q (q (w 0x3c08f81fb0f55 0xf241e380790236 0x23414d8a61013e 0x14743e880711c2a) (w 0x2d6c0d1880101ee 0x22a446681930fbe 0x47e0a780950a2e 0x26d20a7c6d91719)) (q (w 0x176469586d9092a 0x1eae194874a83f7 0x202a3efc5b503f5 0x323425a819d12fe) (w 0x3602454c67f0db2 0x26d613e89798212 0xcb419482390ea9 0x12a41a182c70702)))) (q (q (q (w 0x1522254c2b30692 0x1ebc3dc86f70e92 0x194429d81c506fe 0xe6421585530392) (w 0x18ac41f82b50726 0x12a442182b50732 0x81c014868d029e 0x139427384df012a)) (q (w 0xdfe292811f09c2 0x23c19c89b5031d 0x9fc3e883890a32 0x18c407b88a70be6) (w 0xe6414188010c56 0x210c15a8d290716 0x12541bf87df0952 0x254014868d0a4a))) (q (q (w 0x47c27084e509be 0x137c0a7437f8566 0xf7c3af414f823e 0x13941bf814f1086) (w 0x20fa0a7c11f09c2 0x195c3c3822d077a 0x2d1c22083290ae6 0x1a9420481151b9a)) (q (w 0x3aec27084e70d1a 0x137c0a788a9184e 0x34aa08ac2b3023e 0x53c0ce811516b6) (w 0x63c4bc88fe822b 0xce4046829b14c2 0x147428c8071045e 0x200426a80f70fa2)))))))) (q (q (q (q (q (q (w 0x64c0ce81a3022a 0x25428b82b3029e 0x1d7a08ac11f09be 0x5b404a414f819e) (w 0x47c2738849022a 0x47e0898c7e822b 0x8b631583990569 0x110c1d9849b1789)) (q (w 0xad629185211bea 0xad470e83e11709 0x27dc37b870700c2 0x10d215ac0150186) (w 0x40c26a8b611162 0x3aec4c0437f88e2 0x32419683290472 0x25341a182c70fe6))) (q (q (w 0x6741a48269023e 0x4543f442698566 0x10fc2038d908727 0x3bc21f0c5230a42) (w 0x34a43028a630872 0x1394270867d146a 0x1bfc3d7878907c2 0x39046fc86f70de6)) (q (w 0x354062832d0652 0x3204712813505ce 0xa434683930226 0xacc35a8095040e) (w 0x4541628d3b04d2 0x53a134c1150382 0xdfc64d414f936e 0xd221f0c31d06ff)))) (q (q (q (w 0x37ac2918a350136 0x1a3415a409b802a 0x10ae09a8095040e 0x90221cc97f0ffd) (w 0x12d464c843914d6 0x2032120c67f0db2 0xc9c120883307c2 0x10dc2158b551692)) (q (w 0x5433f85170cce 0x4d4720809b09be 0x9a41c981131902 0xa404a8207022a) (w 0x362411685248483 0x2d545a4832715d2 0x13841208d29056a 0x5404d84df09ca))) (q (q (w 0x44c64081351c82 0x81c014868d0726 0x26e134867f012a 0x135418e8d2b06fd) (w 0x6743f387e302ba 0x9a404d81930342 0x145c33384370cfe 0x1d1a04dc115012a)) (q (w 0x2a4442441158ee2 0x26e04d839302bb 0x24aa116c0d11299 0x366c2a981bb0696) (w 0x90629d86b10b86 0x9a600b80190ab1 0xd2215acd3b0fe5 0xacc6f589191d62))))) (q (q (q (q (w 0x15b4475437f8b2a 0x8a404d859103f6 0x23aa1c9c09b0ada 0xf8604d859103f6) (w 0xd1c13f8d950c8d 0x35dc646832709be 0x164436c83e10c12 0x26a1f0c67f0136)) (q (w 0x53c466442b8452 0x3764291884307ba 0x376404d44398136 0xe841ce856288e3) (w 0x7aa28cc3f70953 0x200407b81a709aa 0x210c33f814f16e6 0x1394238853f0c72))) (q (q (w 0x164404a843909be 0xad41f0842b0136 0x251477f414f8726 0x20aa0f5c5990ada) (w 0x7ac4bb8521092a 0x53c04d81a50136 0xacc71e8848834b 0x23ac0f5c09b0b22)) (q (w 0x221215ac14f0136 0xad42ec8f4b128a 0xad631181a5029e 0xad441b8e331061) (w 0x6940a7809b0b22 0x10ac0a781ea834b 0x20220a7c829034a 0x137c08f84b512fe)))) (q (q (q (w 0x254103837f03f6 0x26c2ca814f0b22 0x69641486d90cfe 0x6960d2815d029d) (w 0xcb4173877d0269 0x253446280d5018a 0x7ae41881130566 0x7ac2cc81a51085)) (q (w 0x81c0a78129117a 0x1fa20a7c09b012a 0x7ae04a81a585d6 0x7aa0fdc6d908e9) (w 0x5760a781fb02ba 0xc5415e88b10cc9 0x21240f5c67f1dde 0x35c42b281a511ea))) (q (q (w 0x75c215814b0a7e 0x26c2c8809508e2 0x153a0a7c14f02ba 0x674311880109aa) (w 0x57604d814f11d6 0x22a450787850385 0xacc71e88490db2 0x67404d85911052)) (q (w 0x70e0ae814f0ada 0x1fec28b86671205 0xbac3f18f3f16b2 0x6840ce815d0386) (w 0x1f420aec14f012a 0x23a441441c38f3a 0x200407b81c31092 0x64c1038667034a)))))) (q (q (q (q (q (w 0x68411481a3033a 0x25404d815d029e 0x70c0d28d3a8387 0x53c0ae81a10452) (w 0x99a04ac09b012a 0x20b204dcd43053a 0x53e40e886904ee 0x20a440b8d69107d)) (q (w 0x53e4108095029e 0x27920aec0951079 0x317c1f486130326 0x202a0e1c6e71ee6) (w 0x205c72a832f19ce 0x2d640e187e91df6 0x53c410815d0dce 0x57426386e71a86))) (q (q (w 0x53e33385bd029e 0x14ca0e1c1930685 0x9fc26f8f671ca6 0xd0c0c98cf711f6) (w 0x1a0433786e7065e 0x3db426385d9188a 0x20fa0a7c15d029e 0x205c263882904de)) (q (w 0x7ee0ae814f1dda 0x99e07e84651169 0x9be40082951251 0x205c13387e91086) (w 0x5740a781fb16b2 0x19fc4b18e6883f7 0x8dc46e42b5852a 0x2b9c68286bb09da)))) (q (q (q (w 0x21242fa80dd0412 0x1fa414a8465056a 0x3bb434688171086 0x199c17d8543098e) (w 0x3760fd815d029e 0x103c48081af1b1d 0x3f423288e1188e 0x24a43f44209898e)) (q (w 0x210c40082950412 0x7ec06e8b59102e 0x7b206ec15d029e 0x2da42bc86bb1d0a) (w 0x17d41cb85c90b8e 0x210c41f88490a76 0x1b6c0a78eed102e 0x8620f6c15d01ba))) (q (q (w 0x8fc1f283490132 0x31bc3a88b3d0f02 0x1aec5738d050722 0x210c42485f5052a) (w 0x1b6c0f68543102e 0x3bb404a868d01ba 0x266420815d029e 0x344c7968d2f0a6d)) (q (w 0x131c33f86db1ec6 0x53e20789c281bb 0x21220f6c43b116d 0x7b462d41fb865e) (w 0x212442185f516d2 0x119478680dd03f6 0x10ec2bb41ed82ba 0x1af436082098c96))))) (q (q (q (q (w 0x21f42fa832f116e 0x7b478680dd10ee 0x3dc206ec15d08ca 0x18720f6c6e71eea) (w 0x14143e281ab0706 0x1b6c47e833f0e1a 0x72a15ac4c70cfe 0x2ef41a08239003e)) (q (w 0x72e69885c318ea 0x7b206ec0dd0fd1 0x3c3454741ed9df6 0x3760ae80dd05ba) (w 0xcbc175cf0316a1 0x3dd458242fb8226 0x37417d815d0dce 0x31406a86fe86ff))) (q (q (w 0xacc1de82c90e76 0xda422143939d76 0x2d9c15543978222 0x9021f0c19719e6) (w 0x90626a831d0206 0xf960898ebb07c1 0x10ae4168241100e 0x254439867f0726)) (q (w 0x254712842a8873 0x21b4439867f0872 0xb741c9442b812a 0x37121c9c0dd06fe) (w 0x10246f582bb0c02 0x7c1a8875d0de6 0x1f1463a8bbd0716 0xa469886db0b86)))) (q (q (q (w 0x3aec263853b012a 0x904409401f8f7a 0x210c00f883707ca 0x7c33f81fa803f) (w 0xb7406e842b0726 0xdfc15a401f86fe 0xb742158849058a 0x210a120c0dd06fe)) (q (w 0x21245a48ebb0396 0x81c215801f0482 0xdfc16e80dd0132 0x21f436d8432803f) (w 0x72e04a8869098e 0x20bc5ac83e51011 0x9442f683a70396 0x131c69886db11fa))) (q (q (w 0x7c434887710fa 0x3741bf82dd012a 0x1cd200fc0dd05f6 0x311a06ec4c70e6e) (w 0x119466e8bfd1202 0x179c26388fd0db6 0x253406087e91a62 0x33745fe83888397)) (q (w 0x179426388fd0db6 0x2122120cd310bce 0x72e00f815d0396 0x316a06ec6e701b9) (w 0x210c2fa88af0412 0x3740e5832f199e 0x72e04c801f02ba 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,25994192743172843956649988),(8,9798991877),(9,144131132739493893),(15,76473044619837022843756631),(20,16979255381),(25,5111761501465224958596606862622853),(33,67103352950413652806238343),(41,7305658333200229924999),(43,144128933447737351),(47,79792682911547807630409732),(49,66527433515093),(57,9187550532977523703905),(58,76775645027646455489609894),(65,8486204891529061244949),(69,981896878684758151),(72,1040455773099253903),(73,8191286701821307068551),(74,1139527811834060887),(76,9335088446320591970391),(77,5192923329041046992433678455840937),(78,125356406538260),(86,7583686688),(87,391830761445163027),(89,418881500093194260),(93,12081062043),(94,117661972979867),(95,968371786755506323),(101,9371945885879246176398),(103,508960089374457885),(110,9335137994716412027049),(115,8412530502476195242009),(134,7859114702455671259283),(138,2679079),(141,8191345248616529993875),(143,391842306787090457),(158,9408961004756541432034),(163,17114587340),(164,423386199231766535),(165,1040457421158785193),(167,1148538865957118109),(170,116010960257179),(172,85767611654165),(174,1139533865322225751),(178,51130847731741),(182,11342651444),(189,8228238752157111845004),(190,7674638251220450508936),(192,68007870329103000978653317),(195,628941247698974383220416757902),(202,391859899509973012),(210,12148088856),(220,9408924968811555397777),(224,10201341985),(225,1318974),(226,47834259169287),(229,5132019146521708367160941371367448),(231,10773389486384832880644),(245,2843689418449625819368372681256963087831236777),(246,9335137992516582752280),(249,1842020082055028757),(253,2080831),(261,22542136057863),(262,468396903785209861),(264,140203706269883),(266,1139547610493493461),(269,8301953676907440742550),(272,76776124638478873618284631),(276,131956831363177),(277,633901773527669425848832401568),(278,3557007385),(286,77380587521268441148989600),(288,9408979014206778679449),(294,1080994217999302821),(295,1085469776657350801),(304,1139529467276009619),(306,67103500263154165560295572),(307,633901773527669425848630812825),(308,486445941138726917),(310,105015844151468),(311,85769490604057),(313,57181517258799),(315,6778429481),(317,1148538315932745878),(321,88520953921552),(325,139103052759068),(326,30226540096645993136242764),(327,3020161041),(335,232759024621407228233905127428),(341,27112906784),(342,131953274978448),(343,131956429430928),(365,11275534457),(367,10201538601),(368,1085493417432424617),(373,4685936913316762034198),(380,8117540287062857785477),(381,69825901289497),(382,68725651152941),(383,30829748429675369062522886),(384,9445881521099398504638),(385,119860458823823),(390,968391031027835033),(391,124258908332187),(392,1148517422460141725),(401,1135011022027194523),(402,1135011021691650204),(410,999887088273965119),(413,9371945884229978734734),(415,1153061709319733421),(418,62128917037073),(440,8191322758109539254407),(445,405366852517494828),(446,69822142816288),(448,224306412503116),(459,463922444504342535),(461,1148557009912299708),(478,55528894382125),(480,9445872513898734067886),(481,38387453479846891496267846),(482,8265136760400524206236),(496,508922702489370630),(498,4169432591650292736025),(509,60480052568105),(510,1148557009912176828),(517,631425591586668718407550746814),(532,633901773859769369270167445601),(546,62870636653085369849487502),(547,436895897662758937),(548,8389361715),(565,12819243040),(567,10847144917140509089798),(570,9445881522748665798837),(573,3221463057),(574,52232909922324),(575,1157564208629399648),(577,572007736318550042),(582,1017933926738911410),(583,8560329705973861367943),(584,116562259910788),(591,6494042131851214160008),(596,1044961022799651021),(599,14315123785353289572356),(602,1153061708514443439),(603,51682885648409),(632,247613699486322941836308684806),(633,12913288357382778961998),(652,72544109497576526230200526),(668,16980279383),(670,222108194734179),(675,77380587498748243787415740),(676,1324114371378741267),(677,9445872497403442348204),(683,76473081297118850762317849),(685,77380587629359780612186300),(687,128106796458149),(702,495453140528185385),(703,131407277514886),(704,8560320698774472663204),(705,66498890031568349148127273),(746,8191286718314249896081),(765,38387564236863727164506116),(787,5132068672287477158941551637012628),(791,4169459613798484017169),(794,6382978816356022435886),(796,9335097462319832473769),(827,125358352932996),(828,140204511453359),(829,1139547611097522392),(839,1842018978516606982),(840,6678523091085048389780),(846,68725651185684),(848,8301967182756507205777),(859,8892375605650314879142),(860,572018181947047958),(865,9482775003198496850098),(889,213856219611140),(890,122608365002777),(891,216055242866692),(892,436895898602283028),(893,972895731307806868),(894,213858904293420),(895,222652312633348),(896,65287897906426778783719557),(897,1148557009912316094),(900,3252489),(901,3350793),(902,77078356133923176916418720),(903,3318029),(905,8117535783463230546077),(906,3252501),(907,468400752277233669),(908,3318037),(909,3350805),(910,3172948079714691497988),(911,3252503),(912,53330475032593),(913,3350807),(914,110621398517234025747824702),(915,8254824484),(916,77380144799411771899764896),(917,3318043),(918,76473450434700800018735264),(919,1148550411634647206),(920,8523825199),(921,508963937866588197),(925,27112497196),(926,3252517),(928,3350821),(930,3252519),(932,3350823),(933,216057927548972),(934,30226281806182567836270598),(935,217707194990636),(937,222105241501740),(938,224854020571180),(941,77380587593328783965986964),(943,508956241151229984),(944,3252549),(945,222109872562208),(946,3318085),(948,8560329707623531487365),(950,3252551),(951,468400752277250055),(952,3318087),(954,1842023930479697924),(955,222657145061452),(956,436900846605959197),(957,218259904036963),(959,9371648620261259255829),(961,3318097),(965,37783101313563761207640132),(966,2751701009),(967,3318109),(968,1080989263283888213),(969,68725651185700),(970,623994323909329235073576566948),(971,3318111),(972,3020234784),(973,70126147164364328347664516),(975,405366852517437472),(976,184665178854596613),(977,563003285440184340),(979,468429891147571241),(980,4612176966318283071541),(981,216058263093292),(984,1085497268072390852),(985,3959857172),(986,125352446599209),(989,1955562061586669551620),(991,1148557009375469789),(992,77380144857964065217847501),(993,8560329651539981877273),(995,633901773527669420900828291220),(999,702640708921819161),(1008,26295538695814167901839366),(1034,9335174024612942618777),(1050,495453140527947798),(1079,125355600846953),(1084,1117018059497611305),(1097,1148557009912471759),(1098,69827377741886),(1099,51682885672982),(1100,563009333223923780),(1101,69825297276990),(1102,46732801359897),(1103,5704687641),(1104,9408812373322977894598),(1105,468430990793293846),(1106,7564052382712138514580),(1109,131401304367238),(1110,47830903496724),(1113,1153061708313116883),(1114,633901773527669425848832401556),(1115,69826370846742),(1116,8523595798),(1117,15101321420),(1119,959353042293014660),(1120,72845455256526777146785932),(1121,77380587570808037050065044),(1122,4161183766),(1123,30831076793430702073430092),(1124,9445872508950931685533),(1125,1148536666665402521),(1127,10268893316),(1128,8449599696438547349637),(1129,126456656355462),(1130,1148557009912430812),(1131,1148554809681158351),(1132,495453140528439366),(1133,119305065365528),(1135,119305065463832),(1136,8302025742199402438809),(1137,77077913186856835860447377),(1138,192970331111500),(1139,572010484829167641),(1141,126459139006569),(1142,17114325164),(1143,1148557009912398040),(1144,119307280056406),(1145,1013428677844287638),(1146,8560329651540653170713),(1147,990910679707459732),(1148,1153061709319864508),(1150,1148557008301686972),(1152,1031444175731146949),(1154,633901773121827541580049457358),(1155,68726725288021),(1156,1085487370991141009),(1157,9335174030110769184956),(1158,117108257234996),(1159,77380587629366377950445736),(1160,30830818516475327010717700),(1161,3320765255823988736044),(1162,77379554490082911354568737),(1163,8560329651540653170750),(1164,51682885386247),(1165,139105066664108),(1166,8560329651540451713086),(1167,121510330744989),(1168,9445872508950931939516),(1169,9445872508949925167261),(1170,10268639272),(1171,136903761535062),(1172,3221463065),(1174,9297843613625530097688),(1175,47834460618772),(1176,1013428677844189334),(1177,69825498669118),(1178,1139534415481462938),(1179,77380587521269540660576461),(1180,139103053660317),(1181,29138400387077),(1182,9445881507353825247385),(1183,9445872513899069612189),(1184,8191340745016902598798),(1185,131947905228825),(1187,118207768879236),(1188,127007486173270),(1189,9371909852130196578344),(1190,434196),(1191,9445872513899808006341),(1192,68727664812061),(1193,14967038078),(1194,117108257235078),(1195,55528894308372),(1196,117107988676660),(1197,53332152623124),(1198,62126568054816),(1199,69826572001312),(1200,53198639728292136364343429),(1202,4503234731298638601068164110540942),(1203,8523849820),(1204,8523218976),(1205,8523235366),(1206,16040059002),(1207,5570469908),(1208,83023128215684),(1209,201766424133708),(1210,33854018585810625662386222),(1213,572013784035156009),(1214,1153061709319880926),(1215,9445872513898264248477),(1217,76171182117838041390874820),(1218,139100905971886),(1219,906210496653181138927253831743),(1220,85767745642516),(1221,563003286044147789),(1222,434212),(1223,3689754181594427990020),(1224,4612194984565888819236),(1225,572010484829143110),(1226,139102919516317),(1227,99517816225964),(1228,9335097462319832735908),(1229,495453140528119846),(1230,4161183782),(1231,139100905914525),(1232,463926291520200745),(1233,99516339626118),(1234,549493036112076819),(1235,38387158358963310243069977),(1236,3837377660034230853670),(1237,508962286787174438),(1238,30225285519868054475153412),(1239,69827377856604),(1240,8523259942),(1241,1139534965237235890),(1244,53332622934041),(1245,68727664812117),(1246,633898146676441616215547707565),(1247,137997098688597),(1248,9445818464106941382829),(1250,3557138473),(1251,1153058409375523029),(1252,6510067737),(1254,77078319244940828349309135),(1255,15905824860),(1256,11879637126),(1257,68727664943205),(1258,140204578291884),(1259,51682885550105),(1260,572010484829044761),(1261,9445818464106941358256),(1262,11275214910),(1264,68727664943149),(1265,92366560829465),(1267,4686036011753440526385),(1268,53332421550148),(1269,201764276387884),(1270,120411020517526),(1271,69827377766485),(1272,810733705034899477),(1274,130300517498972),(1275,218254266122244),(1276,50583239548948),(1277,414377898519330836),(1278,16711491636),(1279,9408839379524223475862),(1280,563017029335531597),(1281,131956697178221),(1282,572019281592918041),(1283,1153061709319880894),(1284,81919790981188),(1285,8855450585157537947845),(1286,1040433780048076967),(1288,125350030385157),(1289,8560320698774942154901),(1290,1121517267924459668),(1292,7674638254518985392264),(1293,68726724927508),(1294,563000536660877337),(1295,85772108210197),(1296,563003285439946777),(1297,563009333559468052),(1298,68726725247027),(1299,217709342736460),(1300,122406949154115208255578133),(1301,103915996954781),(1302,8389361747),(1303,68725651447876),(1304,68726725247067),(1305,47834259308569),(1306,1475820599486753849348),(1307,79172421296209),(1308,14967038156),(1309,9335097462319832473764),(1310,6509953049),(1311,62128916865049),(1312,83570467807273),(1313,47834460635161),(1314,454910295165706265),(1315,69825297104947),(1316,69825297104934),(1317,77078356174452266839121942),(1318,140203706245310),(1319,7583637536),(1320,68725651447828),(1321,68725986992148),(1322,108308070047826),(1323,572024229395554366),(1324,113263389155483),(1325,238708374114467845),(1326,136903760986196),(1327,3557081110),(1330,972894631594008597),(1331,1139532216055480524),(1332,16711360564),(1333,139103053717710),(1334,999917878962200726),(1335,66498890031610683836121220),(1336,47833453740054),(1337,8560320698775009263749),(1338,47833453846550),(1340,47833453740057),(1341,16845348956),(1342,108312969494662),(1343,633902377437140877206640754848),(1344,562997787881611289),(1346,71335183677961894102401192),(1347,72846562344937562890952871),(1348,1148531716178313370),(1349,8117553784115428565140),(1350,76473745654672370307825840),(1352,69825498636313),(1353,33854018585804027250196524),(1354,68725987065885),(1355,8523849822),(1356,4649007398023202455628),(1357,9664471073),(1358,69827377766487),(1359,1153058409375506585),(1360,67626274054214),(1361,2751725585),(1362,7674638264415596716168),(1364,562996688168656916),(1365,1121523316177813670),(1366,66497856833787026402869393),(1367,77077544414117043620905126),(1368,8302007728900404797638),(1369,1013430327178879174),(1370,79167588868105),(1371,1153061709118447806),(1372,495453140528439334),(1373,42540407589477549259031706479166587036),(1374,1144046262788087982),(1375,66497856833789775383339156),(1376,3763563682484472832006),(1377,69827377872990),(1378,77380144799411771631329440),(1379,9445746394417134698656),(1380,77380144799408473029337248),(1381,77379554463061318959366301),(1382,77379554476576516559077533),(1383,1013431976379195542),(1384,12483657775),(1385,126451958226985),(1386,9445872513900143747260),(1387,1044962122310688903),(1388,9664602209),(1389,1153061708313157822),(1390,77380587521266241387331744),(1391,1067447680156934276),(1392,1080989263015518249),(1393,68726725189661),(1394,9408852906269715611798),(1396,1148555358832672879),(1397,131951059410985),(1398,544992186539229222),(1399,1139540462862303355),(1400,9335065929974743187604),(1401,9445746396616224137249),(1402,562996688168853533),(1403,1071984270167023814),(1404,633901773269419509667948331221),(1405,69827377872958),(1406,9445881516150320775340),(1407,53881573171238),(1408,37783101318059662709923844),(1409,131949516365865),(1411,9445881516150925017260),(1412,1130533264211607716),(1413,1153061707238981804),(1414,9335174024612942618772),(1415,125352446664809),(1416,136903762026592),(1417,42540427933789595742189732397735125202),(1418,55528894382121),(1420,563012082606710825),(1421,391830761445179399),(1423,1153061709319880919),(1424,16107167785),(1425,3136320334185749331972),(1426,9408961006405808742613),(1427,508960090381459488),(1429,9445872497403912134830),(1430,1153061709319749822),(1431,1076490610653593648),(1432,218254736023556),(1433,495453140528414761),(1434,1837530776884428881),(1436,76473745654667421699965096),(1437,118209647976595),(1439,1842018978986401800),(1440,563003286044188704),(1441,85770430816353),(1442,4612194982366664065072),(1443,5838979091),(1444,4160954387),(1446,1153061709319692478),(1447,1148540514956067020),(1448,47833453936665),(1449,508960089911697440),(1450,25389360799403214108672004),(1452,1153060607123431581),(1454,468430992672604201),(1455,8117540287063797440669),(1456,9335025395928627847325),(1457,9445881522749269713084),(1458,8117540287063797440645),(1459,1823973793681547270),(1460,572019281996062790),(1461,8523227183),(1462,47832111587335),(1463,125351909728297),(1464,1067415241476603984),(1465,1148555359436914863),(1466,563003285440167968),(1467,69827377897573),(1468,564567156693471044646867304605),(1469,972895730905170070),(1470,8389361723),(1471,14429642884),(1472,131956697014313),(1473,69826370846779),(1475,623989487689483388551901184148),(1476,468412297619251205),(1477,572014334193483817),(1480,3288719382),(1481,483360),(1482,1148557009375469775),(1483,990912329042010308),(1484,1148557009375576286),(1485,9445881522748665594029),(1487,68727664844845),(1488,1148557009375445182),(1489,68726255484973),(1490,68725181653069),(1492,468430992672219143),(1493,123709890871453),(1494,8523309088),(1495,486445391383175204),(1496,30528771529027799841030148),(1497,3837386691975785865248),(1498,563003284902903825),(1499,1135029716073300092),(1500,12818202662),(1501,77380661380308928101482672),(1502,486445941273698372),(1503,999917878961037335),(1505,1148557009375387838),(1507,77380587498732848476881044),(1508,544992186538844167),(1509,47834460299289),(1510,990910129817288852),(1511,508966138500735024),(1512,217707530534956),(1513,314473645795058552064851673120),(1514,563009334029361220),(1515,1148557009375387829),(1516,8892262985418631422092),(1517,1085494518219399313),(1518,1148557009375428796),(1519,1035953266741813289),(1520,32946549363266367393218604),(1523,1148557009375109293),(1524,8560329705973257404550),(1525,8523833382),(1526,1148548762098712766),(1528,1139540462862303419),(1529,77380661420845722727334094),(1530,139105066926284),(1531,56631627472937),(1532,8412688192243149996164),(1533,9408961006405741690977),(1535,9445872508951535780027),(1536,1139528917050818717),(1537,77380661434356521609445582),(1538,9335137999113787392157),(1539,77380661366798129219485894),(1540,1153061708514443436),(1541,8523395679932774531204),(1542,77380661380312226703474833),(1543,66498484090639526938181777),(1544,9445881522748665798861),(1545,1153061709118554287),(1546,1153061709118578863),(1547,1148554810352271576),(1548,4021863141561068068946),(1549,3837386693622704234528),(1550,132503634845865),(1551,5192923325111779774727307115593860),(1552,1468220762757849127),(1553,33853944789819434383802372),(1554,68726255427661),(1555,6912622639),(1556,56628204453895),(1557,255033179362054345897000714244),(1558,7674638256168252850309),(1559,1148538315999994054),(1560,454914145603756037),(1561,131407076188294),(1562,1013431426489106636),(1563,123709890928846),(1564,33853944789819433645621292),(1565,68916446482411162749247630),(1567,53332622876701),(1568,67102983767830900373586054),(1569,572025879736934494),(1570,9335178533710866424028),(1571,9335065929974743072916),(1572,9445872513900143747292),(1573,5192923331761425261500518847054021),(1574,86322065752196),(1575,77380661420841873899577478),(1576,123709488251033),(1577,8892375604549394137252),(1579,689131017068421252),(1580,69521204589670402033369222),(1582,1049447026616762533),(1584,62870636653085369849487496),(1585,1148554809748234456),(1586,8892375604550803300525),(1587,1085497268072390820),(1588,1121526065091354820),(1589,972895731307823254),(1590,1121527164602982497),(1592,1013430876867567764),(1593,9445872506202488479932),(1595,563003285842878496),(1596,68725651120160),(1597,1126026915805282482),(1598,990910679573217413),(1600,53327991848980),(1601,51683154124822),(1602,9445881516150320775343),(1603,623994323909329235074583462020),(1604,77077913344508114605703313),(1605,1148557008704381135),(1606,9445881521099398504670),(1607,140202162692249),(1608,9445881514501254799550),(1609,9445881516150522241214),(1610,69825095983126),(1611,1153061708313141438),(1612,1153061708514320574),(1613,9335178530960543547549),(1614,4612172453921019043890),(1615,544758906216522944908151144581),(1616,140204713058479),(1617,9335178538108174377117),(1618,972895731106570390),(1619,1121518367436087446),(1620,139646366261349),(1621,972894631594926228),(1622,9408879927867479834831),(1623,34087612186641),(1624,1153058409979633880),(1625,8523825262),(1626,1153058409308528856),(1627,8302007727800557535380),(1628,9445881507353825247377),(1629,999917878962176135),(1630,1080994217999245484),(1631,999917878962151559),(1632,1121518367436087431),(1633,1040453574143393927),(1634,1121528813937500375),(1635,9335137996365948010660),(1636,972895731106242695),(1637,9445881507354093748381),(1638,8523235350),(1639,8523259926),(1640,76473819383094722090934476),(1641,633901773084934052332917137557),(1642,77380587629359780612186260),(1643,1139543212782297220),(1644,1080947480969519157),(1645,9999654962),(1647,1139528917520195737),(1648,1153060607593439420),(1649,1130525566757953671),(1650,67076786634805),(1651,4160987161),(1652,1044962118283944007),(1653,77380661308244735987212496),(1654,77380144857966262831538351),(1655,138554573168781),(1656,9408915964910768808070),(1657,15944596504596),(1658,8302025743848535875744),(1659,1040432),(1660,1040455772629491847),(1661,633902378470248623925267964057),(1662,131956831232041),(1663,633901773527669425848832401617),(1664,69824827269145),(1665,999919528296767623),(1666,508967238012370985),(1667,9187469458837173674137),(1668,72845344589573134576918664),(1669,9335137994716411764893),(1670,9408979020804116619421),(1671,1220661),(1672,1062977070777794597),(1674,6509953053),(1675,6510067741),(1676,77380661380308926557970608),(1677,7969961801733610045576),(1678,69521425955105635693084806),(1680,631424986754742959875395158166),(1681,990910129817165977),(1682,999919528296767638),(1683,9408979015306290380975),(1684,7584096273),(1685,1148557009375502556),(1686,13503584177088541343783),(1688,1148557009039925461),(1689,1139548160517439581),(1690,51682885287958),(1691,9408924944619749482641),(1692,8523751465),(1693,1139537711398584407),(1694,47834460635158),(1695,382835107867820037),(1696,1153058409375604949),(1697,9445872508950931742894),(1698,1842018980395655174),(1699,68725986992196),(1701,126452361044081),(1702,1148557009979449534),(1703,1040455223477985427),(1704,9445872513898734149806),(1706,8449626711987856973988),(1707,25388475337673277540712452),(1708,139646366130263),(1709,68725651120165),(1710,131957436235919),(1711,563000534513369133),(1712,47834259144711),(1713,619039843558363570424115511442),(1714,14832099453),(1715,6641530511650326749316),(1718,9335065929424987136153),(1719,8449563661043385147557),(1720,9335097462319832539309),(1721,16644243497),(1722,1153061709319692351),(1723,1148557009375518910),(1725,1130525566690705558),(1726,77077802650529023699435670),(1727,563003285574426644),(1729,72241878051680067519840390),(1730,1148554810352263394),(1731,131957302001805),(1733,1130524467044843668),(1735,9445746396616225054880),(1737,572010485164728345),(1739,1139534415213011092),(1742,16711589912),(1743,7583670304),(1744,126455112474729),(1745,594282856124500891624589729940),(1747,16711491608),(1748,1148557009174143198),(1749,77380144848956864553394321),(1750,1153060607526084765),(1751,2990417),(1752,1153060606586691772),(1753,121510263562405),(1755,47833453633555),(1756,309515236103133249538357248004),(1757,47830433693704),(1758,9445872508950931742893),(1759,1139534415615705294),(1760,139103322218702),(1761,31133160660864922755940356),(1762,4649011904371877331020),(1763,1139534415213011077),(1765,118479379406200023820910633),(1766,5838782483),(1767,13503584176538181550119),(1768,37782363340203724858834988),(1769,722988418703555085364703068164),(1770,14315123789751604518916),(1771,51682885287961),(1772,131956697145449),(1773,77380144799410672119685280),(1774,131947905556497),(1775,1148557009912447198),(1776,8117553768722064375948),(1777,9408852905719624155286),(1778,77380144799411770892746909),(1779,1139534415213011140),(1780,3020103697),(1781,6308945939),(1782,31131979884579026288918532),(1783,46733204037657),(1784,71335183677954199131553924),(1785,123709689569425),(1787,1139547611097530584),(1788,30829305680793252013326340),(1790,508960090515693600),(1792,98964570038297),(1793,30225101070441715888963590),(1794,283750966988161028),(1795,572017632325853246),(1796,626467786025566774630070681732),(1797,27112316960),(1798,495453140527923222),(1799,454892702778335252),(1800,954848886466486293),(1801,8744747577974843482260),(1802,9335043388883103547537),(1803,29017651170518961356374044),(1804,103915929854108),(1805,15717068780757343856017412),(1806,1783478785128718412),(1807,13503521126143398363185),(1808,68725181423645),(1809,8117526774614708363397),(1810,47832916992025),(1811,117661570228361),(1812,9999654948),(1813,1013428127954239645),(1814,1071984270166999175),(1815,3763541157889266212870),(1816,56629010014249),(1818,69827377897575),(1819,9445881522747860590773),(1820,544992182982221832),(1821,3837377660034230853640),(1823,116561924366485),(1824,47830433603591),(1825,62128916865053),(1826,67103426665348848495566983),(1827,67103426624814251550908551),(1828,9371945884229307580449),(1829,9371945897974813687943),(1830,69825498316825),(1831,28715308994614063085436932),(1832,1076487318427402390),(1833,1085491219885859022),(1834,572014334193623081),(1835,132506252427473),(1836,53330475089945),(1837,161082346160172),(1838,68726725238869),(1839,10805035056),(1840,122604069830694),(1841,34156250045217882449068076),(1842,8523849836),(1843,8523726942),(1845,50583374045252),(1846,126457663250575),(1847,2089231806240791149269436493635588),(1848,255033179472752825838554259477),(1850,3959857188),(1851,92368641335345),(1852,122408203811973330150506500),(1853,68725584339012),(1854,468429889603969032),(1855,382819713698390024),(1856,3837377684775725506565),(1857,46733808017433),(1859,1842033274382549031),(1860,17531121683047830522052612),(1861,508966138500743209),(1862,7583809577),(1863,15053106176229332729888),(1864,1842020078028251140),(1865,8389492795),(1866,5704687645),(1867,77380439947316950446899353),(1868,13429788191944442781740),(1869,7583809581),(1870,508967238012370989),(1871,108307734503444),(1872,51682885672985),(1873,14942101406429315383300),(1874,5192928284428608822633966729814169),(1875,633902378470293671466279485628),(1876,222109872152620),(1877,563017029469773901),(1878,8449599696438547423365),(1879,11207688214),(1881,554003234286264358),(1882,240189082819664412155060797484),(1883,77380661294670157846200361),(1884,34088417566757),(1885,57181517570055),(1886,468430992672546863),(1887,53332018634781),(1888,116561924366471),(1889,9445746396615621009568),(1890,508963938873499696),(1891,69825901010985),(1892,117661570228367),(1894,1148557008301703358),(1895,12027628455864977121286),(1896,7674566190327542120583),(1897,52232909922372),(1899,1153061709319626942),(1900,441403896880578610),(1901,572025878461669447),(1902,572025877991931983),(1903,72241878051680067519840389),(1904,463918593932075033),(1905,29140078370836),(1906,8389353557),(1907,15053115173532311601228),(1908,51682885648391),(1909,8560329705973257265287),(1910,131952670613609),(1911,77077581330138582339649705),(1913,131406270963909),(1914,1148550411634647238),(1915,77380587593332631719747760),(1916,1085498917339480236),(1918,9408979012007419617437),(1920,1153061708514320556),(1923,8892267488468502978696),(1925,15301255209),(1926,1139543211977121945),(1927,126451958227045),(1928,1139543212782469326),(1929,702617072911687721),(1930,77380144848956864553672879),(1931,1040416),(1932,633901773896662857967342469301),(1933,3763586205431351590988),(1934,1783494178157273166),(1935,77380661434356521609183406),(1936,46732801286149),(1938,9445872513899338244253),(1940,122604070223934),(1941,105010273099817),(1942,77380587633869427754893521),(1943,77380439947315850935247001),(1944,860291444757594268),(1945,77380587498742194661343389),(1946,5132024103121443089840328007811204),(1947,5132024103121443089840328007811219),(1948,29140413947945),(1949,9372085527155850346583),(1950,9445881510652762808527),(1951,1148557009375518901),(1952,4169428057811008667684),(1953,38085258954455229361668140),(1954,8191340761509778399382),(1955,85772108308513),(1956,391835709717291015),(1959,22541666271249),(1960,8523620381),(1963,56628405936150),(1965,1126024166355148978),(1966,77380587593335930254500013),(1967,9445881522748464546012),(1968,9445872508951536099516),(1969,5192928284428276727193046584303764),(1973,77380661420846272550281435),(1979,77380661434351573135696044),(1980,5192923325111779774727307115536533)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2752866 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x82611480dd1079 0x25410481cb02d9 0x72e3f48099003e 0x14147af8291165d) (w 0x21243a78d310db6 0x31406a89f71086 0x253475d8c270652 0x37426382b31c4a)) (q (w 0x7c04c81cb02ba 0x2002104c1cb1a02 0xf9441488491dfa 0x57426380dd1086) (w 0x26400f820905f6 0x57406e82290396 0x33ea00fc099003e 0x7c42040998db6))) (q (q (w 0x189c32d8b78803f 0x2c6c1f041cb8356 0xad619787c28413 0x4a435a81ed0131) (w 0x34ec04a8f3b02ba 0x3c340ae4099803e 0x99c36d884883db 0x99e0ae809903da)) (q (w 0x282c1e781c30a5d 0x241ab8be90712 0x2384207865f08ca 0xb7619786670b82) (w 0x14bc26f891d0879 0xe7419783430326 0x7c13382dd06be 0xffc23280fd188e)))) (q (q (q (w 0x57404c84c711c2 0x7b633381ed0b82 0x936358824d05b1 0x350a0f6c1ed05b5) (w 0xb4c11342678466 0x18341f4858d1c4e 0x1abc6a1809b183a 0x36f41338a0d0b5e)) (q (w 0x152a04dc6e7098e 0x16bc04d86590d6e 0x131c6de8267141a 0x57400f84370dce) (w 0x26204dc1ed0132 0x210a0d2c1ed034a 0x65c10442678136 0xb7608988130413))) (q (q (w 0xc9c16e867f1a99 0x65c386881285f7 0xc7417d83430326 0xb7426381ca85f7) (w 0x131c13382fb11fa 0x69404d809902ba 0x1ee414886028137 0x1d0c3a48cf70e96)) (q (w 0x10415c826303f2 0xba417288b709da 0x26c19788b916a2 0x81c00f856d0226) (w 0x262204dc1a503da 0x69404d80c10206 0x2ac6ab40998132 0x6962b082d88137))))) (q (q (q (q (w 0x90411041cb8d62 0x26400f80951a76 0x3c67c8984812b 0x103c1ad89010396) (w 0x311c32d86630822 0x14fc23280fd11c2 0x257c42441cb898e 0x2540e582da83db)) (q (w 0x72e0ae8099003e 0x123a04ac09502b9 0x103c007890103fe 0x14fc5788c470822) (w 0x119407e85ab0ed2 0x3f415a87e881fb 0x75c2b281eb1092 0x16ac31c815d01ba))) (q (q (w 0x14fc0e580950296 0x211400fc01f0132 0x205c13b8828812b 0x3b1c4244099907e) (w 0x3f637e875681bb 0x212452584df1a69 0x1fa40f881131522 0x7c422809905de)) (q (w 0x57640b8841107a 0x118c669875b1169 0x2660ae8099012a 0x57404c86e51089) (w 0x23d43f44099803e 0x1b8c04c85ad153e 0x21220aec095107a 0x2a7c69d815d08ea)))) (q (q (q (w 0x26404a86e30b5a 0x72e19f8f7682bb 0xe2476b83271cb1 0xa540e584bf09a2) (w 0x205c3f488491086 0x20f404c8d3b02ba 0x6740d187ca8397 0x3d8c060809c83d7)) (q (w 0x25423382ef02ba 0x13447528388813b 0x2540ae809d097e 0x7e607b87c6813b) (w 0x222c14a8d151026 0x119c04e8873104e 0x2760ae80950396 0x2d6469d846703f1))) (q (q (w 0x7e668a88008397 0x9dc4194221852a 0x72c40b822110ee 0x72e04c809502ba) (w 0x210c14a8e4d0fd1 0x72c17788170443 0x20f404a815d013a 0x72e1978826813b)) (q (w 0x198c64d83a70499 0x19ac5b084350cb6 0x90626a8103063a 0x8860e582211091) (w 0x3d1c40b895d1085 0x26469d82410442 0x1e9c41f42218dae 0x135421a834b1702)))))) (q (q (q (q (q (w 0xa540fc846701ee 0xbbc40b88291086 0x57404e883d0442 0x205469d409d812a) (w 0x1b942318b0d19a6 0x26604a809d0132 0x113204ec45d18c5 0x2bda0aec40d08ae)) (q (w 0x25bc20f41f98c16 0x93637184288443 0x1a4a133c1e91d11 0xe542e942db8b86) (w 0x17142d0862c85bb 0x99c59882e685f7 0xcfe15980c501aa 0x80a1a8c1f51571))) (q (q (w 0xdfe2c4858700a2 0x37da1c9c6db1805 0xe141c383f90c6e 0x211434084bb0d56) (w 0x12ec29881b10a5a 0xf9600f883887c3 0x349441d44298052 0x14c41f0842902ea)) (q (w 0x24d441d41758976 0x5d61f0842902ea 0xf8632a82b70e99 0xe22214ceb30d79) (w 0x13d40ba442b878e 0x53e260814e82eb 0x10ce30a836f0b0d 0x10e65618ce90879)))) (q (q (q (w 0x5609a80150261 0x7de0fb836914f1 0xda663c8b7d0e9d 0x2ec221dc4fd1d99) (w 0x30c40988137006e 0x1ac433f86ee8887 0x16a42c344718d66 0x14439744758a7e)) (q (w 0x12641c0448f9dea 0xdc00c8b228a3b 0x4c409b8423083e 0xe401d857a8a67) (w 0x31c22a7cbc9026a 0x2e441a345538206 0x1d543d685d68ab3 0x15ee2d485668ac3))) (q (q (w 0x6ec32782db0ad5 0x206a2dec2cd0592 0x14345a745c781ce 0x175e3748cb08b93) (w 0x17b61b5876d0e9d 0x1dac300caff0e95 0x84a301c36b1646 0x18760df8baf0476)) (q (w 0x1ebc17382b90e95 0x18c30186051752 0x189e36b8f1e8c07 0x385a31bc5d918cd) (w 0x239427746398732 0x19f627e8da889df 0x1a5a352c32f116d 0xd2c2a88435092a))))) (q (q (q (q (w 0x15a62f285688d77 0x1c1e33f86d915a9 0x2f7435885e51b45 0x384003470d89ae) (w 0x35f239ac2b3019a 0x9ea39bc3d307ae 0x1cdc0c7474786f2 0x1d26202841e8e6f)) (q (w 0x15da3a6c3c706f1 0x28c23a8c5791842 0x132421a47578932 0x1da627e8ace8eb7) (w 0x2aac2c48c631579 0xe7c298477d8b52 0x14dc0b18c1e8f03 0x131c45a8cff020e))) (q (q (w 0x13d425c85308f0b 0x12c45168aa88f0f 0xa5c0cf83488f13 0x154e26485528f3b) (w 0x19c419789e719ed 0x101c27581488f4f 0x34406284b30dfe 0x5263c780d501b2)) (q (w 0x1e12259cec306ed 0x1174226478588ae 0x117c09089308f1f 0x1f0e28884548f7b) (w 0x1f1606380d70dfd 0x162c2c382750c3d 0x1f1e22b842c84eb 0x5a23c7c4fd0f1d)))) (q (q (q (w 0x71c39347cb80fa 0x1b7c66547df93c2 0x9261248abe8fcf 0x1d6a3ffc1bb058d) (w 0x6bc049475b88ca 0x13d465d40938a06 0x20863428f5a902b 0x209e29d8ebd1835)) (q (w 0x20ae5a38e2516a9 0x157e655855f0861 0x2a8a224c4491629 0x128c448482d8346) (w 0x335445a482f8052 0x312c336483188c6 0x10d4461865b074e 0x129c2924833885e))) (q (q (w 0x229e1b781f8906f 0x27a17cc03105f1 0x158a1e6c0a9079a 0x3d02454c5b30bb6) (w 0x193c4e948af852a 0x22d6117861e9163 0x14d425c84c50855 0xf3c48048b98a62)) (q (w 0x10346058451090a 0x22f67758be8890b 0x10b2461c36f1561 0x13146ed48cd86be) (w 0x239611d834891bb 0x3f614c832901f9 0x1d6408880570531 0x96c3a9874b0dfe))))))) (q (q (q (q (q (q (w 0xf9a02bc3490686 0xa662928521076a 0x5ca08dc1a70235 0x23ca191c16b0646) (w 0x13d46924759881a 0xfa4374852c91d3 0x15ee29f857a91e7 0x1d6a47dc4c1085d)) (q (w 0x3c4217475b81ee 0x1b845dd44118822 0x128c5d2852491fb 0x240e08e845091ff) (w 0x136e1c1838709b5 0x30d248ec355196d 0x22ec74b853107d2 0x1ba40d7846911ba))) (q (q (w 0x4ec1e384529177 0x4ee27d8d8f0a5a 0x2fa2495c0f30285 0x196c628493186ee) (w 0x251636f8f3c926b 0x8d24b1c46105e5 0xfcc77b496f84f2 0x25e65bf8c0a92ef)) (q (w 0x359a083c009020d 0x1d64418878501de 0x3be22e86e51b8e 0x1e3a3acc4ff0a61) (w 0x15fe32d8ce30afe 0x1924323825112dd 0x164c5de4785860a 0x2b6c03945938b8a)))) (q (q (q (w 0x2f605e830e8f1f 0xe224b7c2b904cd 0x144259498187e6 0x16a429f84750b12) (w 0x162402889d08967 0x122c33249898b0e 0x2de05a80b7089e 0x122424280b90cc9)) (q (w 0x103405b842f0862 0x2e00580b78a7e 0x2e66178d0306f1 0x2282242c1211a49) (w 0xf2c1e384899166 0x121623084848917 0x26d622c840d0899 0xe4a4dbcba91851))) (q (q (w 0x14345cc439389fa 0x169c45349c38c1e 0x261e4c386be914f 0x11424e5c0651da1) (w 0x40445f445186ea 0x33044b88ca6917f 0x27461aa8a3892e3 0x10344efc12708a1)) (q (w 0x279e262838893cb 0x41a05fc153017d 0xcbc4e44107801a 0x27ce2608de082a7) (w 0x2fca505c0870149 0x1b646084a0d8d0a 0x354413c897c941f 0x285250bc67f0da2))))) (q (q (q (q (w 0x103422c8c7d12e2 0x28c636c8a16945b 0x1c821b8c12706e1 0x17d42144a39865e) (w 0x212525c32f0853 0x21605180a70366 0x298601583a906b9 0x20a440080f50fd1)) (q (w 0x209417887f894c7 0xc14122826c904b 0x296c06a893a84db 0x296e16b8a129277) (w 0x7742b2825105b1 0x29e6539800e94ef 0x29e653c81e1001d 0x15a24d9c4131365))) (q (q (w 0x15a60f0838906b2 0x1ff2541c0631075 0xc6c16c4a8f99ce 0x7746aa431b83ba) (w 0x2a9e00f883a9547 0x208630a88210711 0x2ac63f580290fd9 0x20e455cc0291075)) (q (w 0x2064014881a957f 0x2b564808562959f 0x1a2a573ceed1089 0x25d257bcabd0466) (w 0x97431283bf08ee 0xe641a086bf0d7a 0x9764b386710d26 0xd0c34b825b17c1)))) (q (q (q (w 0x189663c8b7d0692 0xee01d803914e1 0x4561b6811508dd 0x14561c183850a29) (w 0x17643d88db30c6d 0x1c941cc89728c6f 0x11dc33889670d26 0x22541df86710d2a)) (q (w 0x34b446c46bf95f6 0x6dc644472595da 0x54020882a92e7 0x44c5a888ad05d2) (w 0x2d442b782e89057 0x4ac1a149758226 0xb9423782e694e3 0x387c5b589ea88df))) (q (q (w 0xd0411d869293d7 0x2c1636e8cb095ff 0x2fa242c5090909 0x6c435040bf8582) (w 0x14263728cd48583 0x2e6a2adc6e50ab5 0x169c0fc46a18db2 0x2056209881483f3)) (q (w 0x240a418c6e51061 0x14044a24903882a 0x122e286848a928b 0x2be2586c4d71e65) (w 0x144c39b4af9897e 0x4ee22f813a8e6f 0x12223c2c26d0f09 0x10408a44898a1a)))))) (q (q (q (q (q (w 0x1df629f877c822b 0x1872386c67f0e19 0xcb42ac461d8b2e 0x153e2ca854e8ab3) (w 0x18c2c88e9f0b79 0x1e4c2e18d108b7b 0x2c561a5841b0d2e 0xc8e6778e130645)) (q (w 0x190c2c4826b06fd 0x1b843428f6a962f 0xcbc4ba89a69637 0x193c500497580c6) (w 0x35c06382e71b86 0x3b9469e81950ade 0x269e089840100c6 0x97434985d11d51))) (q (q (w 0x30644d745d18ce2 0xd3c4974b1d851a 0x4460888e910d1e 0x19644ea826b0b11) (w 0x2c6c72b89c084d7 0xd3e37085910c12 0x13dc11388d30da1 0x241c480270d0a)) (q (w 0x19241f483ef06ba 0xa8c2ee82e103a6 0x16441a78da111d6 0x106447682e18dc2) (w 0x14143708afd00c6 0xb86031841905c2 0x15ac06f81bb13f5 0x125426683ab1002)))) (q (q (q (w 0x8a40a588290b22 0x37e3338ae71bb2 0xd3e4008af5108d 0x16f2347c7ff0ad5) (w 0x6d406f83230182 0xd3c423889f0fd2 0x3764114814b1052 0x1004170866715ce)) (q (w 0xacc34780630052 0x3764114814b1052 0xb842c8866715ce 0x71427840df80c6) (w 0x8dc18c88290566 0x5ac0b983071dde 0x107425888010356 0x1644200892f0182))) (q (q (w 0x150c581866715ce 0x211c1148dd90a7e 0xe9403182e10052 0x106406f834b14c2) (w 0x20a452a814a81bf 0x37643338ae71c42 0x992183c4b10452 0x1fa40a884bd1426)) (q (w 0x185477781d30712 0xd8c084858713fe 0x20040d5843d112e 0x14fc20c8ea1060e) (w 0x8a428280df108e 0x10042c88ae71bb2 0x18c17080290cce 0xd3e0048c8684cb))))) (q (q (q (q (w 0xddc1c4804b1281 0xac407f8690887b 0x2674171800f1052 0x16240c481e7029a) (w 0x10f430a83d306e6 0xc9c476833903a6 0x34f408481ab0436 0xc1c400853f06c6)) (q (w 0x99426f8401108e 0x2b9c6ec822901be 0x199c21b80290b22 0x1a4210dc06305c2) (w 0x20a4158843d9346 0x62c193899d05c6 0x27fc77781d314b2 0x14fc3338ae70b22))) (q (q (w 0x10f2278c2291bb2 0xac4159882903ae 0x10f66ec866715ce 0xb9c0d5810909e1) (w 0x7fc0fe8615087a 0x86c2c5858703ce 0x99426f83071002 0x8a429f884701be)) (q (w 0xa41708ae71bb2 0x18c2c884010cce 0x3c740a2848281bf 0x14f43bd872b0eee) (w 0x10f417186570666 0x10040f381fd1b9a 0x2004338856d0a86 0x8a46ec866715ce)))) (q (q (q (w 0x5160318029108e 0x1e5210dcf1b0cad 0x20a4117814b03ae 0x13ac10d82b3087a) (w 0x2b9c2c881450872 0x15b46ec853f0a86 0x199c18388010452 0x211c76e86711d56)) (q (w 0x51620080630052 0x14fc0a581d70f35 0x20a4159821a8297 0x7fc21c84eb0296) (w 0x3aac76e81450012 0x21242a1856d0ce2 0x2b9c6ec8229108e 0x100433380290832))) (q (q (w 0x211a0a2c0630b22 0x64c725414b8052 0x27ac2c68257068e 0x32cc57f85f31526) (w 0xae4338856d065e 0x3aac26f84eb0436 0x100433884391dba 0x188c2b680630b22)) (q (w 0x37c0148847028a 0x39241a342578a86 0x25ac26f82b913d6 0xcbc54b8cb315fe) (w 0x79c02680490402 0x37c0a2862304ae 0x100476e86710ada 0x261a12bc029108e)))))))) (q (q (q (q (q (q (q (w 0x2122132c7b91dce 0x5b212bc0df04ae 0xb8643780351a8a 0x28442a289a513ed) (w 0x4443f482e1125e 0x38bc51383811a7a 0x10e476e84eb107e 0x21240ff86711d56)) (q (w 0xd412b886f108e 0x18c2c884010052 0x34f201ac56d01be 0x289c71789f70162) (w 0x1ddc2e8883e8163 0x3b943388eab0ada 0x100401488471dba 0x42088c0df1092))) (q (q (w 0x339407140118236 0x1c6c258892f0ca6 0x994146898f0436 0x3b943388edd1d56) (w 0x51431184011092 0x4442a1856d01be 0x2122000c001000a 0x150c06f800112ea)) (q (w 0x38bc51940018222 0x3b943388edd1d56 0x15b406f84011092 0x44400411b8002) (w 0x125425884df0162 0x3aac58e88c70436 0x3b943f486711dba 0x18c000811b1092)))) (q (q (q (w 0xd42b680df0802 0xa442381110a86 0x210456989a68003 0x18c0008029108e) (w 0xacc0f982c88023 0xe0400887e902da 0x19c47558edd1dca 0x46d08849108e)) (q (w 0x18c014840101be 0x4611783248003 0xd633984770d29 0x2c627e86db142d) (w 0x37e42e8029109d 0x5ca088c2390aa9 0x3a08dc4cf063a 0xdcc0fc41458246))) (q (q (w 0x7ce29f88a90712 0x7e626484630fcd 0x32ea10dc6711965 0x1b9c639425789fa) (w 0x75c2488b1684cb 0x1ec4633853f03c2 0x16cc662428d8b4e 0x66e0cd8cae85c3)) (q (w 0x44c5198ac1087d 0x1004183c4ad093a 0x107a192c029108e 0x275411b873b0f8a) (w 0x1b7c3698ab70c2e 0x100419788490a0a 0xb945b68325064e 0x44c17381f11082))))) (q (q (q (q (w 0x367c1334325908a 0x2c1406b80c71086 0xca40d088490f46 0xc9441e846d11ce) (w 0x100421b8419108a 0x21040948029108e 0x44c17282e703e2 0x1cbc47a8848864b)) (q (w 0x20f42c88ae710de 0xc94333800100c6 0x79c10381f11082 0x2442192c11305ce) (w 0x34f406b80c70ade 0x44c1738063032a 0x227c4144195864a 0x654422833385da))) (q (q (w 0x21120cac325102e 0x654159800113fa 0x22b43e28e0a832b 0x35c09943259e92) (w 0x7c4174443980b6 0x2104241c327087b 0x141440b8c8d156e 0x120c64c44918dc2)) (q (w 0x1a146c283891082 0x6ac6f284910cb2 0x44c42486e10a0a 0x120e0008845102e) (w 0x120c4008a1f1551 0xa442384010252 0x13fc3c08ac68907 0xa400f88508923)))) (q (q (q (w 0x14f623e84ee89e3 0x1b9426781ab0eb1 0x6ac56e454588ba 0xe0c6718d1c8aab) (w 0xee476d456f8cb6 0xedc1da8ac28b7b 0x17e0d0805e876f 0x174628581a71e89)) (q (w 0x14d232bc48b0a69 0x3312347c531073e 0xa5c4b446918b72 0x185c4ea472b833e) (w 0x12442158ac68eb3 0x1dee0f88a4a8923 0x17d41fd459b8b36 0x17602e82168f2b))) (q (q (w 0x1e6e0a884bd0925 0x1f1632f85a917d1 0x9e41bb804f030d 0x24655e83d10122) (w 0x9d45f48383069d 0x18243c741878a7e 0x142c368434f8dba 0xdc01d478f8d0a)) (q (w 0x103c25c88e08077 0x47420a8ae48fff 0x1cbc441486f88be 0x1c4a44bc1e703e2) (w 0x2cd441b48c789aa 0x3a3c27284e10702 0x94c1d685f0906f 0x1ee674387b8875b)))))) (q (q (q (q (q (w 0x2dd223dc29708f5 0x1d5c59a48d38342 0x29d417248f58b8a 0x24be1ab84349223) (w 0x2b2a127c2a5049d 0x13fc29642a58356 0x25d63348c4e9283 0x2fa24c3c5b3182d)) (q (w 0x39aa4d2ce2715ae 0x17746d549a78946 0xe042e98e5c93d7 0x239473243818f5a) (w 0x230603e88c08f5b 0x161622a85850da9 0x1c024fdc67f0de1 0x18942924a1181e6))) (q (q (w 0x287e3aa83808c4b 0xd4a37ec32d0df9 0x94c56f4a4b803a 0x2e2c5df82e884a7) (w 0x295619781f10b3a 0x25e417a806f1255 0xe1c506492b8242 0x44c35c8dd6941b)) (q (w 0xf4e1e98e6c8d73 0x296642d8c3f1009 0x1ca253ac5011589 0x35dc42f47298a02) (w 0x2ade1dc85769553 0xcbc0f88beb0d79 0x9a6134805e957b 0x3192560c10b1855)))) (q (q (q (w 0x1e1a561c53f0b4e 0x1a14368478788ae 0x24de3738936958b 0x3945a3832d17a1) (w 0x73439f873d0e32 0x246414f47198036 0x38ac0a78df2853f 0x1cfe2608a8a8e7b)) (q (w 0x2eaa48cceb91319 0x177c1d74a8b87d6 0x114400743af87e6 0x2b2e262892e958f) (w 0x25ba091c12308a1 0x1dc41b5496f8576 0x2b7e2838a0c95bb 0x38a2573c34b1341))) (q (q (w 0x13e43cd4af58376 0x1e6e49d8b3089f3 0x2c5e00f802910a5 0x154458ec3951845) (w 0x10746af87930d2e 0x26ec34e864d01c2 0x37b23c9c2b30946 0xacc46282e704be)) (q (w 0x2c8e2838d2484bf 0x641c6810f1c9d 0x149409b84050806 0x1be422387790262) (w 0x660cc84a501a6 0x22221c6c3b50a49 0xeac2f84447962e 0x219c00088588be3))))) (q (q (q (q (w 0x201400088028df3 0x2ca611f82cc8ef3 0xe441f38daf0ba5 0xf9e278885e8723) (w 0x15ec2b283550bdd 0x78c278c5a90a7e 0xdd445e84508ba7 0x187c1178a84965f)) (q (w 0x243e31b890e9663 0x14ac323c9890c8d 0x15940f08a848a57 0xe0c4c185ef06ba) (w 0x161c117820106ee 0xdfe29f837f0b12 0x236a4c4c34b1a8d 0xf2c1fb4b378832))) (q (q (w 0x2d1e22e883c967b 0x2d2e372845d02e9 0x2b125abc3590711 0x121c63d4ac589ee) (w 0x175c41e44878d12 0x18541b784888d13 0x2d6e16282f28913 0x20025b0ca690fd1)) (q (w 0x2dae501883915c6 0x11225bacb191011 0x2852224c583092a 0x39c414458389aa) (w 0x2004255869696f3 0x2e1641f85c516ff 0x2b6a4c8c5c51321 0x31f256dcd850c12)))) (q (q (q (w 0xdbc2c64b8d923e 0x28845bc4b8f8c16 0x2e6651088469723 0x159405e88a51add) (w 0x18cc11a8a2b0ac6 0x2f629f8c650c1a 0x244a17dc29505f5 0x35fc42348a5974a)) (q (w 0x1b943364b9b8052 0xafc07882d8973b 0x50c5088c56974b 0x2ec62708c82974f) (w 0x2eee1b7850f1369 0x10b23c5c5c50f15 0x2b1a5dec40d08b2 0x2e345fc4947928e))) (q (q (w 0xe2448f892e958f 0x37e401c8134925f 0x44c712832d05ce 0x35406282b30342) (w 0x5c201cc56d040e 0x134c040817302f2 0x44c01c8c808103 0x404007403993fa)) (q (w 0x25e20b8c58304c2 0x32ac61a41798a22 0x45c00d86fe8b07 0xb1c16483bd0e76) (w 0xacc4ce82e71b9a 0x1cd601e8734977f 0x2f061978f290899 0xb8a5e2c7e71091))))))) (q (q (q (q (q (q (w 0x1cd615982e50e6a 0x14fc32385270965 0xbca259ccb50b52 0x131c4188cb51ef2) (w 0x149e23185d70dca 0x191e197832d1e85 0x25be172896f05d1 0x1e0623487811d2d)) (q (w 0xe225e4c6151921 0x2f2428281af0f02 0x1e0619386df158a 0x2b167228e471555) (w 0x1fa40fd87811079 0x1e0673b834683f7 0x208a5e4c1fb1231 0x20f42348bc90bae))) (q (q (w 0x302a5e4cda70fd2 0x2bac67b4145828a 0x1fa45e48a6897a3 0x7ee6d381fb13ba) (w 0x11a4418813f0455 0x31f4075894693bb 0xb0a075c40d142a 0x47460549478462)) (q (w 0x4845bd4145828a 0x2a361f68a8c96f7 0x28aa47dc40f11f5 0x1aec4c84bc98cf2) (w 0x2b1a35dc5c517aa 0x1984331813d0c2a 0x2f764e088ec9323 0x20824e5c1ad1395)))) (q (q (q (w 0x18cc37685d3128e 0x15941ae82ef153e 0x14fc28b8da70af6 0x340fd8c6d0b52) (w 0x7744c688288ba7 0xbbc0f149478376 0x369c2e98947153f 0x265c36145d38d1a)) (q (w 0x369c54f49478c2e 0x1b2c3648ac4932f 0x2b5420b8c7b0d16 0x8c42f481dd0586) (w 0x31b42d4853f132e 0xe141c1800d03f6 0x16062c0857a8d93 0x369c6c185d30d92))) (q (q (w 0x16a429f87e90d1a 0x31b476f81fb18da 0x7ec6d3853f0b52 0x1b266c1813c8ba7) (w 0x38122e9c5d3107d 0x1b2e159891916da 0x21224cbc50b17f5 0x7ec193832f069e)) (q (w 0x369c40b4a9f8b5a 0x20a42e98b19158b 0x174e42187e905de 0x2db62e98a9f0685) (w 0x265c28989811819 0x1b742d681a30fa6 0x1f4e30481fb17f6 0x128c28f83db17b9))))) (q (q (q (q (w 0xd3c30484df0fa6 0x2db40fd86dd17f6 0x1f4e3f484670b5a 0x24644b384a31031) (w 0x369c23387d31092 0x2c1454f87e903f6 0x20ec0fd8a9d1092 0x174e2e987e914d2)) (q (w 0x137c3e9ca971091 0x174c230814502f2 0xb42bd8b749033 0x28440a187fd005e) (w 0x6740c98da700d6 0xb62e9846103f6 0x50c01380250af5 0x7ac58c80f30fb2))) (q (q (w 0x48440c802d0f9a 0x64c2e98da708c2 0x20a43f481fb0346 0x2464414402d9b3a) (w 0x5e4424832f05de 0x1f7423081211422 0xb43fa8823101a 0x369c0c9819d0346)) (q (w 0xd22016c5d303f6 0x50a017c1ad1cee 0x63c455806b19b6 0x19a409e86c7005e) (w 0x2415981211b4e 0x1184465865f0a22 0x25d4336402f8ba6 0x196c0048829005e)))) (q (q (q (w 0x118428884531196 0x2122017c5d30242 0x206401781eb9e2e 0x1fa401682ef1086) (w 0x3a46b2816a805b 0x272c052800f0306 0x28441f9807f1816 0x118424281210712)) (q (w 0x1f943e687fd171e 0x174c4d8891903ce 0x68c0c98d170b5a 0x7ec1a0827f0686) (w 0xb454f8d9d1052 0x258c582402f9b4e 0xb601685d31b4e 0x3674016802f1091))) (q (q (w 0xbe4778846805b 0xb4230883f0b52 0x16a4016802e8307 0x38242f2894e805f) (w 0x19fc36b82ef1e6a 0x119c36488470012 0x369c29f85a9005e 0x264427402f805a)) (q (w 0x174e42e83f38052 0x369c0c1802f10f6 0x121c1c4402f805a 0xf0411a83fd057a) (w 0x185c1798d71130a 0x31b446b867f0dae 0x1fc43fc853f0b52 0xb40fd8da7005e)))))) (q (q (q (q (q (w 0x60e72f8e50805f 0x20fc29f85a9117a 0x21241978da7052a 0x1e02179c3d1005e) (w 0xcbc7288193035a 0x22f43f4802f1092 0x207c2d483d10a7e 0x28ea179c2f31b4e)) (q (w 0x2bac05180850496 0x240c1808584fe 0x2aac45e8be9008a 0x208c43b853f0b52) (w 0xf441e582f31112 0xb46d3860b07ae 0x1fa40178849065e 0x119c06f40458706))) (q (q (w 0xdbc5bd418388c2 0x60c1f9885d0497 0x369c0228c6d10f6 0x1163f481fb005a) (w 0x14fc177867b1661 0x2ce445a41838b52 0x31a41d282ef150a 0x369c42383890bca)) (q (w 0x1143f4802f005a 0x20fc63685a90a7e 0x1fa4242804583f6 0xb46d3887b0ba6) (w 0x8cc1618c7a85e7 0x1a0479a861f081e 0x14fc1c283870cf6 0x381c43243a58b52)))) (q (q (q (w 0xcbc01682ef074a 0x17cc3f4802f1092 0x2400681fb18da 0xbcc29f85a91262) (w 0xe966d38045070e 0x2141a381930121 0x176413a8b3d0096 0x211c567835d18d2)) (q (w 0x269400483a508ce 0xb46d385171262 0x1fa40178849065e 0x14fc0228385070e) (w 0x7ec1798c6d0b52 0x3ac79b82c28097 0x26cc30f86a30466 0xe1c017867b0306))) (q (q (w 0x31b429f8045070a 0x16a41778da703f6 0x1fa40258461196a 0x2dc1ae408585e6) (w 0x1594634803114fa 0x2cbc04286ed0c66 0x12c2308413196a 0xbcc29f85a918da)) (q (w 0xbc3f48045070a 0xbe0fd85171b4e 0x2aba022c02d108d 0xc7c18b804b8402) (w 0xe2432f83fd133e 0x216591837508a2 0x210a048c6d7142d 0x38ea05bc0450cf6))))) (q (q (q (q (w 0x2dc40b8b81052a 0xbbc0a1882900aa 0x150c6d38121034e 0x3ae022867b005e) (w 0x2dc6d38e43102d 0x3ae0fd80eb1002 0x7ec4af819d1001 0x255c4144183816e)) (q (w 0x3ac060818301ea 0x2140074183805e 0x122409c80e901e6 0x212468a88010dae) (w 0x3ac02282950306 0x369c40b81fb016e 0x20ec29c8044810b 0x26441d40b7810a))) (q (q (w 0x369c0228085016e 0x249c017c02f0a86 0xbc23388470a72 0x14e4423402d805a) (w 0xb601687e8805f 0x632022cbbb0711 0x1f2a042c08d0672 0x53404283111456)) (q (w 0x1f418840b781da 0x86a074c08502d2 0x259c42340eb8be6 0x3ce0d0802c81db) (w 0x197c2078ef30b0d 0x63a09cc42f086a 0x27642e3414d8d8e 0x20f403989751092)))) (q (q (q (w 0xddc1ad83cf07a2 0x196c32f840d086a 0xd8c0078b65020a 0x1ce20882ed005a) (w 0x1b3c2c782710405 0x139c21f41698c2a 0x205c0c1c0e70226 0x21b45bb8846831b)) (q (w 0x5a4424818d10d2 0x16b433483891066 0x1f1421a8be906ae 0x196c1ff865f081e) (w 0xbb40168b65020a 0x1ce208800f00e6 0x60c40d894b096d 0xb41ff840d107a))) (q (q (w 0x5a642485a905da 0x13402485150321 0xc2c30f858f1992 0x36c43458233061e) (w 0xd7c3328383070a 0x2fe421682d105aa 0x16b4039800902d2 0x2e1442141698b52)) (q (w 0x63641e8183908e 0xb54081835f07fa 0x1cc0048bf9085a 0x6460b485a90b5a) (w 0x28ac18c83130095 0x2040bd86d08097 0xea402582d918ba 0x24081843506be))))))))) (q (q (q (q (q (q (q (q (w 0x60c04c85c68097 0x103441e804b02f7 0x5a40c8865b0cc6 0x16b403982ed005a) (w 0x5ec016404b8b52 0x20f42d485ad05da 0x12e334804a82d3 0x2fe408189df02d1)) (q (w 0x1cc004804b0cbe 0x2a74423404b8b52 0x2124582817a82d3 0xbb42e3809902d2) (w 0x2ad409a417b805a 0x90c05188170307 0x5cc16c819303ca 0x2b5c10080491456))) (q (q (w 0x197c1af83a90b16 0x2fe421a81390cc6 0x171c089817b0206 0x24176802d107a) (w 0x1cc4f2804b00e6 0x1a6431986ec8093 0xb5c3618c7b0aca 0x14fc336842f05a2)) (q (w 0x182c48081f28273 0x198c21381a48323 0x10d416b857a834b 0xc540d286b083cb) (w 0x29dc41082350dda 0x6440f2842706aa 0x4e432d8663081e 0x14fc23a8aab0402)))) (q (q (q (w 0x1cc025866d0092 0x12e48081e48093 0xb441e8a330b8d 0xffc1ba836305da) (w 0x1241b9840f0096 0x5ec41e404b80e6 0x40c039804906ea 0x16220bdc04b085e)) (q (w 0x5ec29f85a90272 0x1cc02480510096 0x10bc16b84f08093 0x24043be840f045e) (w 0x14fc53c837300a2 0x2e740f285d70822 0x3ac23a404b8b52 0x318c42388490096))) (q (q (w 0x12e02485a9173a 0x9d4028896d0b11 0xe7415288490cd2 0x10d432f835f0706) (w 0x12c2eb810317f2 0x149c42388490ce2 0x124176802d0252 0x65c78b40518012)) (q (w 0x2004016884900e7 0x42028c82900a2 0x19a410185310356 0xf241e585870b1e) (w 0x4e641482ed078e 0x212478b819319e9 0x2b2c16c83890272 0xbe4331865f081e))))) (q (q (q (q (w 0x1440078b65020a 0xb409485270822 0x146414804905da 0xe0c4a28c7d1199) (w 0x2c2a09cc04b0092 0xe8c1d082ad04aa 0xb5c16a861707e2 0x2e5c21a88b30712)) (q (w 0xbb42968677085a 0x175c09c86df0096 0x12e02485050092 0x4142078acb0711) (w 0x14409c804b16ca 0x2a3a024c8290092 0x3594424404b8396 0x14626388470dbe))) (q (q (w 0x17cc30a821b1091 0xfac5e84139908e 0x211c53d86cc82f7 0x2bac4b441398272) (w 0x5ec29a81930362 0xb409c88490096 0x1f4a025c5d705da 0x125402584df0a02)) (q (w 0x14426388470992 0x12e26284b90712 0x114028c5c710b5 0x63404c84bf09a2) (w 0x116176802d0096 0x31ea09cc04b1079 0x31a42b28425059e 0x16a429f869b0d46)))) (q (q (q (w 0x103c1d58ad482f7 0x77416789471042 0x2dfc423418d8a7e 0x6342b285c30323) (w 0x31b40bd85a90a7e 0x12c37684db0272 0x1160228cb502f6 0x1b74424849501d9)) (q (w 0x5ee07688488273 0x11433d8cb10dba 0x1164148049092a 0x240209cc1391961) (w 0x32d44c186ed11ae 0xb620c6c53f0b52 0x2fe421880311792 0x185409e86590cbe))) (q (q (w 0x40c33686ed1322 0x6341c48669034b 0x135426084d30272 0x59c54441cb8096) (w 0x19742af82d902c2 0xe240d286790cb6 0x134c0818139031a 0x58602584d50982)) (q (w 0x22cc32e855f05b1 0x58451585130d9a 0xe240e58615034a 0x134c0818139031a) (w 0x58602584d50982 0xb40288d931079 0xe240b088491776 0x13042698139031a)))))) (q (q (q (q (q (w 0x1254025804509aa 0x11641482ed0092 0x10dc024c0e7102d 0x12441e404b907a) (w 0xbb42d484371052 0xc9209cc02d1052 0x59e41c81618342 0x4e40288817107a)) (q (w 0x11441482ed005a 0x3a4c13341398b52 0x10e473e82171cfe 0x2a2c65c418d8226) (w 0x21220d2c6df0fce 0x63455a81a519ee 0xa44238b6b1406 0x20fc4218839052a))) (q (q (w 0x16a42c8802d008a 0x37cc29a41a58272 0x1f9a0e5c1b7159a 0x14b20f2c3f9099a) (w 0x13f40e581e51756 0x2dac65486df0912 0xe220e5c843107e 0x328c32d88c30aaa)) (q (w 0x7965a586e5063a 0x794400819712d1 0x210c14a802d1092 0x13f46df8a1683cb) (w 0x1b945a581e51916 0x72e41d81cb108e 0x20a402281a50b52 0x20a417688170272)))) (q (q (q (w 0xdfc76f8c868273 0x59c41d41a58a7e 0x11440b802d107a 0x21220b3c82905da) (w 0x59c63181e59642 0x20a409c82ed102e 0x39c0e5883c82cf 0x39e1768817005a)) (q (w 0x6420e5c8bd08a5 0x33bc12380271432 0x15942bd800f0b86 0x251c36181dd057e) (w 0xdd429f813d0896 0x7845ab857a8323 0x7ee5918c0b03e7 0x7ea0f2c1e5102d))) (q (q (w 0x6440c141fb91ae 0x6840e581fb0212 0x4f441e85190d8a 0x14fc0f286df11ae) (w 0xbb4016881701ce 0x4e402284370cda 0x20f2073c1671052 0xb440b8843140a)) (q (w 0x39c37288ef1092 0x20a417681390cda 0x14454e883c81cf 0x13ba028c829108e) (w 0x12c0284139877e 0xbb4016867b0bae 0x39c65886dd1092 0x7844bc404b9052))))) (q (q (q (q (w 0x32c4636863318ce 0x3d3c3eb405189be 0x2984013810902fa 0x15ec692863b0c7a) (w 0x25e40f081f30aca 0x207426f88a70a7e 0x16b401685d700a2 0x399a028ccb105da)) (q (w 0x1443448c6d0be6 0x14665886dd1092 0x1b7442480eb18d9 0x19ec02588471962) (w 0x296c05e413d81ce 0x2a041b1880708ea 0x4f442d884d1486 0x12c29f8051108e))) (q (q (w 0x16b42eb867b1962 0x20a4016804501ce 0x36140758848808b 0x12ca028c53f0097) (w 0x1ba42d4853f0a56 0xbb4487884700a2 0x4a423688290dd2 0x1602028c045005a)) (q (w 0x61a05ec5a90a7e 0xb3c63d875915ee 0xe1420b80bd03ba 0xbb46c1800d034a) (w 0x1aca05ec5a90a7e 0x26642f284cb05a6 0x1abc30c8bf481cf 0x1a7c6b140eb8a96)))) (q (q (q (w 0xb3c16980eb0976 0x39c1ae857b18d2 0x3400480bd1ae2 0xbb42d4853f1b06) (w 0x2f455f837e817b 0x16a441482ed0cd6 0x114016812908da 0x1460228b4700a2)) (q (w 0xc9205ecb470089 0xc1c20f40e7825e 0xa540c6805901ce 0x39e20085c50b42) (w 0xcbc2f98eaf0b19 0x3ae5218cb306c6 0x114016812908d9 0x65440b412f817a))) (q (q (w 0x15b4016884301ce 0x120c33880ea81cf 0x20a407385ad05da 0x39e41d802d0226) (w 0x39c075cab9108d 0x2f4028812f107e 0xcbc56d884880a3 0x14441c40bd864e)) (q (w 0x1854286897c80a3 0x114588805081cf 0x4be6ee87dc80a3 0x2fea04cc24d0131) (w 0x5a4424834f0dea 0x20e422c883b0132 0x27f42d6802d00a2 0xb2022c0451086))))))) (q (q (q (q (q (q (w 0x12602888290092 0x2b0c78c860d1235 0xbb4024853f18da 0xa442185ad0dc6) (w 0x26602280511052 0x137c5fd83251045 0x239c4dc88490072 0x211c01681a10946)) (q (w 0x11602880450132 0x12429f804b18d9 0x210c0288099108e 0x11641482ed008a) (w 0xb944b785cd1449 0x1444f180448093 0x11641482ed005a 0x114159889d0059))) (q (q (w 0x19fc36b8ea68097 0x26644f804480a3 0xb142ab804b14b9 0x12e0168129008a) (w 0x103463e89df001d 0xb142ab883b0096 0x9840168129008a 0x12e41c84d50096)) (q (w 0x12c09ec22d1001 0x112025c02d008a 0x12a0b3c02d045a 0x12e423802d0132) (w 0x10344618c371459 0x2eec5c6409989fe 0xb20b4c40d08b2 0x5f602580451442)))) (q (q (q (w 0x2124400816902f1 0x20e44e48459065e 0x59e0b3802d02fa 0xacc0b4c89d1071) (w 0x264016804502fb 0x20ec0b3883d08ba 0x118c63181ea8133 0x36445641678b62)) (q (w 0xb402281671072 0xe441e41678132 0x264527881702ce 0x7e44244039805a) (w 0x65c68088391002 0xb4079883d113e 0xe601c8099008a 0x12e0258a9d0131))) (q (q (w 0x3ce44a6833f0e9d 0x35040be40f38566 0x210c41e85ad0dd2 0xe4022802d0096) (w 0x2f4712404b9092 0xe402588430dba 0xb601680450132 0x1b7c368857f0da5)) (q (w 0x5a201cc4fd08ba 0xacc116880103f2 0x2aea022c9fd1b4e 0x2fcc36683830796) (w 0x56c164404b941a 0x2661598f1712ce 0x2f5205ec4ff10b9 0x17d4733415b993a))))) (q (q (q (q (w 0xb442088431092 0x38020b3c4df008a 0x16e44e3883b05da 0x1fa402288490dd2) (w 0x1fa20b3c16705e2 0x5a641c82f10666 0x6d426e416782ce 0xe1c1c1852d0a6a)) (q (w 0x1a44712883a82fb 0xb44208e351086 0x212419782ed1052 0x340441d4183808a) (w 0x60c42384c7145a 0x21240b382ed1052 0x1166d38169008a 0x56e2e288b102b5))) (q (q (w 0x59e20a8125089d 0x22ba0b4c1970f9d 0xca437e418383e2 0x6365eb8828830f) (w 0x26d20c8c9010859 0x28320cac45d1172 0x2ef20d2c02d09ee 0x25f20e5ca6b1202)) (q (w 0x79628688a107a2 0x27dc70185cf144d 0x19cc06480db1ac2 0x1a544a686970c9a) (w 0x2a820f9c2b31abe 0x7ee0f986950766 0x1b34322866f13e9 0x86e28985d48403)))) (q (q (q (w 0x14d429b8501186d 0x9365b387528487 0x90c1f48c3714fd 0x11c3a6424391ba) (w 0xf4c03e8445013e 0x9d63d68ea8808f 0x2f341ab89f30711 0xab60d4891f00f2)) (q (w 0x20a2167c5531051 0x13ec47941038206 0xb4e0d7824285a3 0x1b3a16bc3ef126d) (w 0x3022176c61119da 0x3d441442ef8a22 0xbce2e5869681eb 0x2e217cc1ad0e01))) (q (q (w 0x20a205cc3870a0e 0x126429042bf857e 0xc2e2e78696860f 0x1c9a187c6dd1931) (w 0x23941a486930472 0xc5e18c88288473 0x20a20edc1db1051 0xb1416141d183a2)) (q (w 0xb6616c88288587 0x20a207fc0ff1051 0x3e441440f181e2 0xb5616a882881f3) (w 0x20a2082c1051051 0xb1419041d583aa 0xaf615e88288633 0x20a2189c3131051)))))) (q (q (q (q (q (w 0x75c4144315862a 0x7760ee882883af 0xbda0f0c1e11051 0xb1417a42f7858a) (w 0x78e16281e285eb 0x20a218ec31d1051 0xb1405d43219456 0xc3618688288177)) (q (w 0x20a2192c9851051 0x29bc41443339676 0xd3e5f38828867f 0x20a21b9c7131051) (w 0x24fc4144377978e 0xe16470882886ff 0x20a21d1cd6d1051 0x348c41443a59a1a))) (q (q (w 0xeae69b88288753 0x20a21d9cd0b1051 0x2d6441443c19b5a 0xf5e71188288793) (w 0x27c21f8c2c51c31 0xc4441443f3858a 0xff671b88288623 0x3cc21ffcf3f1051)) (q (w 0xb1479d440f858a 0x10561628d668823 0x3ba120c2411051 0x2a8c41440ef858a) (w 0x10962b48828882f 0x20a2213ca771051 0xc6c414442d98ca 0x10c64d188288637)))) (q (q (q (w 0xc8a083c2c5020d 0x1ffc4144323858a 0xa3614688288873 0x20a208dc11b1051) (w 0xb144954445918e 0x112e5d28828858b 0x20a2228cac31051 0x3a441440b7816e)) (q (w 0x11b65af882881d3 0x11d642a802d10a1 0x2252241c45f0171 0x4e633886bd0272) (w 0xb32243cb891601 0x15aa244c0e11a7e 0x12ce2ed8649073a 0x1b4a25bc08f12c1))) (q (q (w 0x7ca25cc6d513f6 0x7ec28f41f38956 0x7ce25581f309ca 0x7ee34382bd0cc9) (w 0x3744489834d0f15 0xc421a6c5c51cba 0xb6225dc321155a 0x642189c2bd0626)) (q (w 0x3a0c8c457081a 0x371c57880b51976 0x115c3b484fd081a 0x3a40428320816b) (w 0x173472d81ce810b 0x129c17940e98b8a 0x13dc25e8972839f 0x12f607d88d085e7))))) (q (q (q (q (w 0x3d244fb8b67015d 0x1e841958ea90e9e 0x67468b879906fa 0xcae2fa86a4815f) (w 0x383225fc1ab1bc9 0x194c5ae44c18d72 0x8ec08844cd85c6 0x1a1428386cc8223)) (q (w 0x371c66b8de689a3 0x13fc162426584ca 0x195a162c45f005a 0x26dc38e44db89fa) (w 0x13be32a840505ce 0x203a266c1f10999 0x48422a44f18ef2 0x145649c8e148a1b))) (q (q (w 0x12ba28cc49515e5 0x1cd44c684af830e 0x9b4320452781c2 0x2c546a3426d940e) (w 0x26b2295c4a30d3a 0x357c34b86750b8a 0xafc08645358d2a 0xfc15d8118821b)) (q (w 0x1674266896b05d2 0x1d3c549871f03e2 0x7c4451403f865e 0x17740ee856a857f) (w 0x16740f884c08a6f 0x273c2b544c18226 0x152e2ba89928a73 0x154e3538f150649)))) (q (q (q (w 0x387208fc199023d 0x15564fb8523176a 0xe2213ac2750685 0x1b84649455791ba) (w 0xc5c0ed82d88abf 0x15a60ee82d883b7 0x15ee1d5807917b1 0x129c24c823b17a5)) (q (w 0x1a4c0d087310692 0xc1a11dc67112ce 0x134c60744e389c6 0x72e0f281ca8aff) (w 0x18b20cac17f0329 0x79614882c7047e 0x104e342841309f1 0x13e603c80ff02e5))) (q (q (w 0x2c6c37087c10711 0x1cd22c0c5a70c12 0x20541bc458d81b2 0x16a622e85a19566) (w 0x1134296856f0855 0x1dac3a8442b8cb6 0x2e0c35e874b0c96 0xb41c385a88adf)) (q (w 0x267401e88c48b53 0xacc6af8526807b 0x193c6af45278d3a 0x16c654e814a8b5b) (w 0x351a2e3ca0905b1 0x173e25186970f52 0x1a822e9c0c105b1 0x175e65082ef133e)))))))) (q (q (q (q (q (q (q (w 0x2b7c60183c50121 0x24821e2c02d0dae 0x291440b44cb8996 0x1faa022c839008a) (w 0x285a305ce1107e6 0xcb43d546199b82 0x2ac23788c50e86 0x3342237c2b3000a)) (q (w 0x131c2a386af1b62 0x3c7c1f886ae8a8f 0x19c007461f8cfe 0xab231dc81700da) (w 0x13b41e142ad8202 0x1bea1dbc3b70bfa 0x299434a40238046 0x80624a82008787))) (q (q (w 0x1bca12ec32f04b9 0x219a31ec10b021e 0x162a32bc8590052 0x314a2c4c58919e2) (w 0xb12332c38916ae 0x3c9418c42c5836a 0x8bc11980510712 0x189c76b87030f1e)) (q (w 0x14636b867f005a 0x2ed4271877704e9 0x280450f42338346 0x75e0eb881684eb) (w 0x2002097ca37025d 0x52a18cc839094a 0x318418844e3934e 0x18a313cf070756)))) (q (q (q (w 0x1664031466b8b4a 0x1a603488168cef 0x253233ccb130d55 0x34241c443c38786) (w 0x1b3c23589da8cf7 0x42c0878a3488d7 0x2a4a085c131026e 0x291c087ccb3077e)) (q (w 0x34c3c446818c9e 0x26e00d809a81a7 0x5ca343c8c5007a 0x2dcc25d41738862) (w 0x274c34b866f092a 0x6843eb46898b8a 0x68c3f7468b8f92 0x441d4691833e))) (q (q (w 0xeba34dc8390d33 0x371c41e436186c2 0xebe2068cbb001e 0x2d8a265c6e70995) (w 0xe3c70b469d8cfe 0x1a863708cea8d3f 0x1f0a183c035060d 0x1b7c0d246a38242)) (q (w 0x1a9e2878cbe834b 0x1ca2345c6910d15 0x40449746918dc2 0x1abe0168bf28203) (w 0x102a120c2410791 0x1b6c1fe440b805a 0xd462ff835087fb 0x12e2358cee50295))))) (q (q (q (q (w 0x165439244b9805a 0x1ae60d98ba68d67 0x12ea042c1a90109 0x1b6413644bb8352) (w 0x154e354855284db 0x153a1b2c365076d 0xbc440b43b78a76 0x153e2dc881685e3)) (q (w 0x205a150c2a1102d 0x74440b42a38546 0x16de2db881683a3 0x205a2dac5b5102d) (w 0x16bc40b45ab8b56 0xa9e15388168b5f 0x205a14ec29d102d 0x87440b429b8536))) (q (q (w 0x1c60388816843b 0x205a037c06f102d 0x19c40b406d80da 0x7560ea881680cf) (w 0x205a112c225102d 0x7f440b42238446 0x7fe0ff881683fb 0x205a0e9c1d3102d)) (q (w 0x87c40b41d983b2 0x5b60b68816843f 0x205a2dcc9fd102d 0x81c1014227844e) (w 0x78e10381e28407 0x1702154c2070551 0x81c2df45c1840e 0x16ee10385ba8b7f)))) (q (q (q (w 0xbd2354c20716b5 0xae401f4207840e 0xbd60eb8566807f 0x1a02361c2710405) (w 0xb9417482b904c6 0xed401a862484c7 0x27dc1b440358a4a 0x98a312c3b7104e)) (q (w 0x19c41978cb3173e 0x4cc00b82ca84c7 0x74c113413381aa 0x1b405442cb8546) (w 0x16ba340c07b0542 0x19642c3858f0406 0x76a101cc8d0c12 0x12e207fc65d01fe))) (q (q (w 0x8d20edc3390c2e 0xb2219cc2a3053a 0x1432362c2b30b1a 0x34840c7865b07a6) (w 0x1b1e0d381210a22 0xb42364c54f1989 0x13fc42542d188ba 0x20ec20687c68d9f)) (q (w 0x297a262c4c506aa 0x19440898a330ae6 0x73600d81cc8ae7 0xbc2224c5a30891) (w 0x1946016866d0b76 0x1bb62e28e930699 0x1a5c33985cb06f5 0xd5421a46f38d2a)))))) (q (q (q (q (q (w 0x10340e546f589a6 0x1bf6193840a8397 0x17cc3298bb90da9 0x15f60f8857d16ba) (w 0x1c064a680c10d75 0x29ca389cc5918d5 0x1c7e2d5853f03b2 0xc32392c35b0df5)) (q (w 0x81c07c472786b6 0xd8c5b447298286 0x1aa42a7473198d6 0x1c4a3a6cdf70e87) (w 0x13c5e04713881a 0x8e0138022809f 0x10fa1c7c38f1b89 0x2bea220c4410772))) (q (q (w 0xbb2198c3310bfe 0x1a743558325073e 0x1ada176c67f0bbe 0x266a0fec5af03fa) (w 0xaa4322469d83e2 0x1862154c6211eba 0x331a073c4fd01ce 0x16d40eb85531ec2)) (q (w 0xc601881e28aa7 0x192235bc5d90519 0x1d462da85dd0546 0x15aa0bec3e902f9) (w 0x34723acc5b503ae 0x1d623bcc4fd04ae 0x1aca3bec9010bb6 0x1ace57688d90f72)))) (q (q (q (w 0x182447e89c104d5 0x77c1ac8b0884d7 0xf443bc41df8bd2 0x103422b815d0da6) (w 0x160c217435989fa 0x1346f1458392b2 0x182445982030b1e 0x13627e8c8d0cb2)) (q (w 0x80e1f785e30c89 0x136026836f0712 0x115c56487870aad 0x179c0e985648aaf) (w 0x1a4037800e8bc7 0x8a4541883880df 0x1e0619386c48bd3 0x3afc21b88010d8e))) (q (q (w 0xc9c2c646c79072 0x173c25185268b1b 0x4a43c3c8470a4f 0x17a4363883c8f13) (w 0x1b1e01a85208bd3 0x1fa22f4c5e902d9 0x17a441c878b913e 0x11e02388ec8f43)) (q (w 0x1ea628884531a42 0x3c15881d505b1 0x42409382e50862 0x2cf405042e58666) (w 0x3c02a870d00f2 0x42409381350862 0x19fc36a8d211aba 0x6a42888333063a))))) (q (q (q (q (w 0xc9c4df86d080f3 0xb9415087a88143 0x1e40d4832711da 0x19fc18e8d290fa2) (w 0x39ea03cc1a11086 0x2a6437680d706a6 0x31e41da87610a66 0x128c5a088d306d2)) (q (w 0x2d4c0568079108e 0x20ec00c81a11002 0x1ad403188430fd2 0x17a43d0866708e6) (w 0xee446c40798452 0x3a741cc85611226 0xcb436a85f30c56 0x11dc26f83270652))) (q (q (w 0x1e603c883885cb 0x196c6718c330899 0x20f21dcc6d10da6 0x128c363407980f2) (w 0xc7c1774477908e 0x20044ca83891246 0x20ec74a86d91386 0x63441d431f80c6)) (q (w 0xc7e031831f0ac3 0x1c615380710cf5 0xc7e03c831f08ed 0x1f444e1899500e1) (w 0x18c03c883b1002 0xc7c0ce81a30326 0x1c4031878880e3 0x3b5c1c4407182da)))) (q (q (q (w 0x1cd479284c3064e 0x19fc74a894d1002 0x23ac69586d90052 0xc7e09480290ac2) (w 0xc7c423852b02d9 0x1e4038859111d6 0xe2218fc78b00e3 0x270c05c847785da)) (q (w 0xc7c41d84c38db2 0x18c333847300f2 0x189458e431f80e2 0x39ec72e80c701ae) (w 0x21043f48a990a66 0x31e42928521076a 0x128c031862311fe 0x23b431986d48a67))) (q (q (w 0x1d6429b865905de 0x15862da851105ea 0x1ad442381c10a65 0xc7e0388079063e) (w 0x1e1461f84df15f9 0x3c941cf88010ea2 0x34ac38389c30712 0x23ac2c8867f0db2)) (q (w 0x211c0a5883b0172 0x14ce47585910a56 0x130c42389890ac1 0x23ac33384730a66) (w 0xb8c1c88a248987 0xcb41a3828504b2 0x14941da83810eaa 0x2df429088ff18f2))))))) (q (q (q (q (q (w 0x2ae442381c10946 0x1c418f8f0f0986 0x3b62038c0790c46 0x1c441c407988f2) (w 0x12bc73c825e80e3 0x8e41a183290e76 0x1c441e41c1931a 0x25340608d1a80e3)) (q (w 0xa2a12cc06f08be 0x211c28b80b11d2a 0x962058c0011076 0x441d886f036a) (w 0x15da12cce211002 0x194c1f08e6306ce 0xb34256823f1602 0x28747418a1b0592))) (q (q (w 0x9643f480d91bde 0x3b94421815b0912 0x1c405888410452 0x29461682528163) (w 0x64c0b4827f0d5a 0xf2c1a18341064a 0xdfc1938d5d04f2 0x19fc1c9843b0cfa)) (q (w 0x1fc04541698db6 0x37cc045ca0b014e 0x196c1e98de284a7 0x96627e8d21031e) (w 0x29c03e80890469 0x2b7c2d085291416 0x2260338253070e 0x3c042806d0301)))) (q (q (q (w 0x21619984fd024e 0x10c40d5812704b1 0x60404282588303 0xfac34040858356) (w 0x1f40b9800f1756 0x5cc150808882e7 0xccc04288ed066e 0xc5c47640898356)) (q (w 0x34c4008089010a 0x1e740b487d1108e 0x210c058816d0fd2 0x20e403880011076) (w 0x2263df8a16810b 0x21437084fd108e 0x1c4000883b00e2 0x6d434783888163))) (q (q (w 0x1b8422f848302fa 0x564164416989fa 0xacc44f87e902d2 0x2c43468071010a) (w 0x2c603880011076 0x2140acc18d108d 0x70c34740b18162 0xee40be83270712)) (q (w 0x214370845f0906 0x2c4346807109fa 0x5ce18188c082d3 0x12cc1c483e91a31) (w 0x5f637085b503ae 0xfa430782010d21 0x6ac25f84130712 0x20020c0c4fd0dc2))))) (q (q (q (q (w 0xbbc151818101a6 0x1c404286e10fd2 0x441d81690162 0x1b84044407180e2) (w 0x1c441c408589fa 0x2262ee8df080e3 0x18ba058c65b0899 0x1e6c0984169852e)) (q (w 0xca41488e6e831b 0xacc4e48a3d129a 0x684100c93b015a 0x174410d838884a7) (w 0x146c6af421b835a 0xacc38c829f0472 0x9664a6898d0036 0xca439d8add0d65))) (q (q (w 0x3f212fc9c91bd2 0xd244e4825f0222 0xefc5b8847081fb 0x97e24a84971532) (w 0x39745e788a50c61 0xd2c33085c684f3 0x13c2142c56b0aca 0x14e2145c66715c6)) (q (w 0x1da18fca2f0696 0x28f4009815f0522 0xaac387819d019e 0x209c07e4013833a) (w 0x68429d8bb3076e 0x148c12f852480ef 0x10dc54d866716a6 0xe841fb40fd825e)))) (q (q (q (w 0x1f405483cd04aa 0x3b14194864680fb 0xa5c1a281690a46 0x4bc42187d10346) (w 0x27fc11a823700fa 0x144409081a7133e 0x3afc2888b731002 0x1a8a054c67f0ada)) (q (w 0x2a441e412f8cbe 0x199c3788223044a 0x1e045a640a98b22 0x10dc3c3415f886e) (w 0x57c438416982be 0x5a4434886d02b6 0x2a62d585910152 0x27fc07e82a10469))) (q (q (w 0x48435a81a7133e 0x14440ed86670de2 0x210c75f87e91002 0x16443f480a902d2) (w 0x17ac23840a9907a 0x265433389390712 0x69c4ff8235133e 0x14440ed87e90242)) (q (w 0x10cc4a4812e81fb 0x211c07e812f886e 0x1fa475f85271002 0x1c40548071086e) (w 0x54c89f107a 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,123703179010133),(3,25994192743172843956649988),(5,69823915677937673894011027),(8,138551150108828),(9,34155733486810684220186640),(10,17593863946245),(12,53332018438169),(15,139102516093015),(17,972895731307323525),(20,16979255381),(22,2040039),(23,14228095063),(24,887303695665373225),(25,5111761501465224958596606862622853),(26,563003286111354912),(28,9408961002007292469438),(29,5838544903),(30,4161183751),(31,172883549241177710584463456059143403937816),(33,67103352950413652806238343),(34,9187491975178526040089),(35,631418940612836207009090216081),(36,37783101241483073398423556),(37,348491517981192893463843736415967293112476),(38,348491517758056674542464919523248844423341),(39,65289927304980614477766766),(40,77078356174462170900709429),(41,7305658333200229924999),(43,2271845294706870621702113024163844),(46,3837138962656239230993),(47,9740317738225044078596),(49,66527433515093),(51,79723788034088),(52,84121834545192),(54,79723788017704),(55,84122438541352),(56,1148544363044741160),(57,8523063321),(58,76775645027646455489609894),(59,20937795382504471522075616831384911897),(60,53882311630898),(62,39881383598817348051967330852317307016),(64,64382863919840119001161876),(65,8486204891529061244949),(66,1148557009375469783),(68,596757225082654602035285229700),(69,539804727765020336780639010951),(72,1148557009912316124),(73,1013423726082072711),(74,139104865656919),(76,69827377405981),(77,25388807397082652425232390),(78,1148554809748234455),(80,77380661294681702315761727),(84,5172608727857811893839076709015592),(86,7583686688),(87,4685909891717588557849),(88,1130525566757953734),(89,418881500093194260),(90,1148557008301646037),(91,77077212075463598836686900),(92,1148544363515281623),(93,12013756469),(94,1026944425064693846),(95,118210050556051),(101,9371945885879246176398),(103,508960089374457885),(105,68725181227033),(110,139644889374761),(111,1139536064413335652),(115,9445881522747994808535),(116,309519165997400627436425879556),(117,14362312789),(118,16912474204),(119,5132066196407398642239044330913845),(120,117107988783156),(121,261237918532968473),(122,86321931657268),(124,84122639835188),(127,1130498624762978356),(128,8043753310768690602117),(129,117108525670452),(130,117107988668468),(131,702645114753835061),(133,1475883654830077640708),(134,7859020123015071555636),(135,314473646348514927917832454188),(136,468429893160804397),(138,3763487110844574400551),(141,76472859846120726573711412),(143,436896996167753753),(145,8523368657784918974599),(151,9408884439713444389017),(153,238718269719232517),(156,38388006891177951707627582),(157,9445746396616157946009),(158,10469416985),(162,8523395679932774555780),(163,17114587340),(164,8214690355266556165292223898001429),(165,8322211925),(166,77682892826199883817074830),(167,140202431127709),(169,8523620377),(170,116010960257179),(172,1148550410560045108),(173,4612194982366664106037),(174,1013431976379195590),(176,436896998315335705),(178,51130847731741),(179,122060287959187),(182,10268082216),(184,76473745542069733964357766),(185,596752993067486653897050923153),(186,9445872500154771898583),(188,1148544913069760644),(189,17047715932),(190,631422266265797937140041416744),(192,77077913344504263362191485),(193,62129319518244),(195,26105864236),(198,1787958191271911444),(200,69219305198682468769243342),(202,633900564048420461912847278231),(205,34087612162065),(210,1148554810285105371),(220,9408924968811555397777),(224,309521583627656403214114373636),(225,1318974),(226,47834259169287),(229,5192928284428608773088873471992021),(230,10773348923201055662101),(231,68727060832333),(232,95118829191208),(233,125905692565544),(234,90718635196456),(235,125905154768936),(236,125905155432488),(237,9408920468511067455663),(238,125905692565556),(239,1130529414310109317),(240,125905155432500),(241,774709854475821097),(242,4169459613795531243565),(245,2080800),(246,139645560365088),(249,4612122915423555747869),(251,56630687506439),(252,1148554809278374045),(253,1148542163887808564),(254,1085494518957334568),(255,127004801294376),(256,4169428084749848805401),(257,77380144857960215316136109),(259,16643432489),(260,508954588595036182),(261,22542136057863),(262,468396903785209861),(264,140203706269883),(266,1139547610493493461),(269,77076548127784934516637841),(270,11879637032),(271,11208302632),(272,50583239565332),(275,8560081975006121230376),(276,131956831363177),(277,633901773527669425848832401568),(278,3557007385),(281,572025878662987793),(284,68723033874464),(285,69827377766425),(286,77380587521268441148989600),(288,76473745650163271846830132),(289,77380661380305078804193440),(292,8117346605888185802900),(293,1040450275608486041),(294,17531121683041232512786438),(295,132503634845841),(297,508963389251690521),(299,9408852906269715611783),(300,2535548817783977116503477626044440),(302,8523849830),(304,1139529467276009619),(305,4686036006255144509462),(306,9335137992516717682876),(307,2140020493476518051844),(308,653664985577188064356934426630),(309,633902378396466153429483135184),(310,77078356138432274840223933),(311,85769490604057),(313,57181517258799),(314,20771662165439751099645084773223088172),(315,6778429481),(316,2535581007550171734135710301929516),(317,1148538315932745878),(321,88520953921552),(322,584377824689692690899568074804),(325,557137703031892623887770157141),(326,72846562344937014544728116),(327,3020161041),(332,101553901355201108105232400),(333,97318524297256),(334,132503030849576),(335,232759024621506309624931983364),(336,97318390079528),(337,132503030833192),(338,9445746394416664912029),(339,132503030603816),(340,2854841154338435447385114712755921550065139753),(342,7933059331675972051077),(343,131956429430928),(346,1044962115666501657),(350,12550823988),(351,468430990793318422),(352,1013423728363749521),(353,102266595065909),(354,8523409190178008539189),(357,72846340952451042572828712),(359,1013428127953821748),(360,9187564039927376830671),(361,77380661380305078804193433),(362,12684795956),(363,9335137992517187469517),(364,846774597487591476),(365,15905824890),(366,13429734148748914237484),(367,10201538601),(368,1121528813736173783),(370,42374213275088392100979948634675740735),(373,4685936913316762034198),(374,9445881522748665733172),(375,1153061708514386092),(376,16711360552),(377,9408924968811823866001),(378,8560320698773867495464),(379,16644243509),(380,7969682573058819367045),(381,563012083211083817),(382,68725651152941),(383,30829748429675369062522886),(384,9445881521099398504638),(385,119860458823823),(387,68725987041312),(389,68726255485005),(390,968391031027605556),(391,1148554810352066750),(392,1148513574035103796),(393,842263300809064500),(394,139100906020916),(395,103915459944500),(396,116558702321757),(397,9335083923479846879284),(398,139100905775156),(399,8560320664684242632789),(400,103915527053364),(401,623994324093756107127457480757),(402,139100905914420),(405,69826572509206),(408,69827377815599),(409,118208037281844),(410,999887088273965119),(412,132503634845736),(413,9371945884229978734734),(415,66498890031595289398247476),(418,62128917037073),(422,2535581006341135234067634657280044),(423,1148557009375043636),(424,572014334193737775),(428,77380661330765482836009150),(432,5132046385739697410853281790525572),(434,572025879065714767),(436,1783494178089844768),(440,999917328870793351),(441,8117535783463230349364),(443,77380587498732847335899188),(445,405366852517494828),(446,69822142816288),(450,8302025742199402209332),(454,436901396831920160),(455,38084705520616069168504910),(457,77078356133924276428005582),(459,463922444504342535),(461,1148557009912299708),(465,9335065929424986906676),(466,9408979020804116422708),(468,990910129816936500),(469,9408924942419383951412),(470,138554371768461),(471,76472749417889753648480352),(473,9335137994716411568180),(476,77380661330763833635692734),(478,55528894382125),(480,1153060607525888052),(481,7969952822020266737717),(482,5172640921855542077620071496843420),(484,1153060607123234868),(489,15436669071),(491,8117526774614707970100),(498,139096341798996),(499,1139537163924217958),(504,103915594154037),(505,702645110458195989),(509,60480052568105),(510,1148557008570163252),(511,1148557009375518772),(517,77078319285472674971369662),(519,860291444220592181),(520,9372085527150213128245),(521,1148541614736203933),(522,5756068781163868618805),(523,8449626711987856973876),(530,76473007717344430653481012),(531,70126147164345635039248436),(532,4685981958661636341798),(533,5192918373956085552022920720220375),(534,8892375604550803234868),(536,86321663098932),(537,9408884439714182652111),(540,1013430326977044532),(541,1148557008301646014),(542,56629009915926),(544,47834259382294),(545,30528771529027800646492180),(546,9335020892328060756020),(547,1080932088410931287),(548,65289853135181856356343849),(549,959370085729984564),(552,1085494519158644788),(565,633902378359572668580665860128),(566,8117540287063797243956),(567,3763374506008939503635),(568,76473708756679523212951740),(570,116556286443604),(571,77380661434357070559821876),(573,7583539217),(574,52232909922324),(575,1157564208629399648),(578,136903896260761),(579,2535581007852403211568362258038825),(581,9445881502405955821775),(582,1017933926738911410),(583,1148550411634647175),(584,77379554472072916932026528),(591,6494042131851214160008),(596,1044961022799651021),(599,3689632565710375133188),(601,77380144830940816575168676),(602,1153061708514443439),(603,62568405139633267327172741),(604,77077876509571710413684926),(605,77077138351537698848776244),(606,8449599696438547390597),(607,9445818456959444689053),(608,4686017986907825578009),(610,1031448024021835862),(613,1139543211977056444),(614,468430990793490473),(616,1153061708313092311),(621,77380661308242536896782496),(625,53332153114692),(631,2109625644049722315817836785893380),(633,12913288357382778961998),(636,66497856775238581174181940),(644,9335174023513430990996),(646,999917328870719641),(650,9334980338488320360593),(652,9445746394409080692769),(654,15053106167432971141196),(659,37782510918663762117722136),(661,8560320643241886785589),(666,2535581002712586730149090664161284),(667,8892375604548789968948),(670,29017724939481407440912404),(674,1139547610023649437),(675,77380587534781988810170556),(676,1324114371378741267),(677,38387490413872933589631015),(679,136905372803112),(681,5192923329040936266926642786893864),(682,2535541387121168366561799740375044),(683,9445818456958974992544),(684,3154378774),(685,9335174023513430991036),(687,1148550411231813822),(688,77077913362518663212990504),(692,8449455560357066211380),(695,2576138397908276654113774499119148),(697,463925193283641369),(701,631422265453848430383857705012),(702,77078245372325763457007657),(703,64382863906313925882445969),(704,9408924972111030395086),(705,68010047306144916779876404),(706,5172633488774476053746941877870742),(708,77077581330138584218648710),(710,860234813532446741),(713,563012082741321796),(717,69826572509225),(724,136904298946775),(725,128108608659496),(726,563017579560869933),(727,132506789404712),(728,69825498636373),(730,132506789388328),(731,136904835899432),(732,16710533160),(733,1080992019110461481),(734,69827377619015),(735,1117024664621465641),(736,1117024664621449257),(740,140202699579596),(743,563005485268770869),(744,9408825870374407446678),(745,846774597486805013),(746,8191286718314249896081),(747,9445881522748665815197),(753,9335097462319832473640),(758,25994783133577488414113798),(760,1135037413527888044),(765,38387564236863727164506116),(768,14499582239782253985830),(769,772468305777593202959614770819407463114988129986732670980),(773,954848893110493205),(780,9445881522747592130766),(782,463926289976598566),(783,5192928284428276736200244093747253),(787,631422265490741918531276832820),(794,6382978816356022435886),(795,9335137995816192155860),(796,32946770778245046251143196),(797,80274080735272),(798,213856689512452),(808,9445854494003203604633),(811,1144053407936053374),(818,72846340952475784269037701),(821,544997683157966889),(827,544997684231725141),(828,5192923331761425220960975106777298),(829,596752992993573569665619337352),(832,7674624745369370665000),(835,25389729846883475748225045),(836,347126400220826642457513662024212839964724),(837,123155504037921),(840,9408924968811891384480),(844,123709420413013),(845,123709421158521),(846,495453140528119849),(847,29017651170518961557717020),(848,77077913344507014826090704),(849,1148536116573946009),(850,8523726870),(851,118761685901447),(852,10200981545),(855,77380661420850671200747726),(856,6107619413),(859,76473450493252543580897332),(860,65287787225962336526418065),(861,65289853238766847614845029),(863,572025879669817406),(865,105014568730665),(866,47284704755765),(868,1121528813467656232),(869,3209972183797720039428),(871,1013432525932642388),(889,4612194975768050532396),(890,8449581680390233628820),(891,216055242866692),(892,9371959417022582866041),(893,972895731307806868),(894,77078319285472674971369535),(895,222652312633348),(896,65289853135177458511552565),(897,1148557009912316094),(899,1148557009375502524),(900,3252489),(901,3350793),(905,8486475169637701173382),(906,3252501),(907,468400752277233669),(908,2028456387321068404112584624766997),(909,3350805),(910,3172948079714691497988),(911,1040457422299242536),(912,53330475032593),(913,3350807),(914,8449581681490282053765),(915,8449577176787116400692),(916,614083547383455043127943929897),(917,69826571870225),(918,76473450434700800018735264),(919,1148550411634647206),(920,534855084593077150245509193829),(921,508963937866588197),(923,9408807865323961450646),(925,27112497196),(926,9408852905719825146001),(927,8080633274370245238932),(928,3350821),(929,1121528814004011061),(930,3252519),(931,77077507489113046001041542),(932,50583239294995),(933,216057927548972),(934,9335174030109896278069),(935,217707194990636),(937,222105241501740),(938,224854020571180),(939,68726725288027),(941,1013427027301343385),(943,508956241151229984),(945,222109872562208),(946,3318085),(948,1148541614467752086),(950,3252551),(951,468400752277250055),(952,3318087),(954,1842023930479697924),(955,222657145061452),(956,77077507516135194125549774),(957,572019282063188009),(958,596756317982466026143079628840),(959,9371648620261259255829),(961,3318097),(965,10201243701),(966,2751701009),(967,140754602909886),(968,1080989263283888213),(969,563011532582723637),(970,572019281996062761),(971,3318111),(972,3020234784),(974,7583506449),(975,405366852517437472),(977,563003285440184340),(979,8523849841),(984,1085497268072390852),(985,3959857172),(986,125352446599209),(989,1955562061586669551620),(990,123709488152729),(1007,563012082606710829),(1008,26295538695814167901839366),(1011,9408960997608910422173),(1042,1135044003616849944),(1043,468430992873742368),(1045,3210111805281169276953),(1046,6509895697),(1047,9371513496330056687701),(1048,9335174029560744943764),(1049,633901773859764859622353707156),(1050,495453140527947798),(1051,15053106176229332672544),(1079,1148541614467260563),(1084,1117018059497611305),(1097,1148557009912471759),(1098,69827377741886),(1099,77078319244939172101038119),(1100,563009333223923780),(1101,69825297276990),(1103,5704687641),(1107,1085494519158989007),(1108,9187564042126802657476),(1110,47830903496724),(1113,1153061708313116883),(1115,69826370846742),(1117,1121528813467639961),(1119,117108525670534),(1120,72845455256526777952116878),(1121,8523409190731657134287),(1122,4161183766),(1124,9445872508950931685533),(1127,10268893316),(1129,563003285440167961),(1130,1148557009912430812),(1133,119305065365528),(1135,119305065463832),(1137,77077913186856835860447377),(1140,1013430327178879126),(1141,126459139006569),(1142,17114325164),(1144,119307280056406),(1145,75264524615086170844102863),(1146,15053106176229601189969),(1147,990910679707459732),(1148,1153061709319864508),(1149,986407079945412756),(1151,563003285440143392),(1152,1031444175731146949),(1153,972895730300821651),(1154,633901773121827541580049457358),(1155,68726725288021),(1156,1085487370991141009),(1157,9335174030110769184956),(1158,117108257234996),(1160,47833453936662),(1161,3320765255823988736044),(1162,77379554490082911354568737),(1163,8560329651540653170750),(1164,4161183785),(1166,8449622214436684669076),(1167,121510330744989),(1170,10268639272),(1172,3221463065),(1174,9297843613625530097688),(1177,69825498669118),(1178,138003810541721),(1180,139103053660317),(1181,29139205824517),(1182,9445881507353825247385),(1184,9445746396616225120464),(1185,131947905228825),(1190,434196),(1192,68727664812061),(1193,14967038078),(1194,117108257235078),(1195,55528894308372),(1196,117107988676660),(1197,53332152623124),(1198,62126568054816),(1199,69826572001312),(1202,4503234731298638601068164110540942),(1203,8523849820),(1204,8523218976),(1205,8523235366),(1207,279247368904425476),(1208,9187478466036428349572),(1211,77380587593332631518183569),(1212,1040453574210543748),(1213,572013784035156009),(1215,9445872513898264248477),(1217,76171182117838041390874820),(1219,1148554810352247000),(1221,563003286044147789),(1222,434212),(1223,3689754181594427990020),(1226,139102919516317),(1230,4161183782),(1231,139100905914525),(1232,463926291520200745),(1236,3837377660034230853670),(1237,508962286787174438),(1239,69827377856604),(1241,1139534965237276850),(1244,53332622934041),(1245,68727664812117),(1246,633898146676441616215547707565),(1248,9445818464106941382829),(1249,1148557009375387855),(1250,3557138473),(1251,1153058409375523029),(1252,6510067737),(1254,77078319244940828349309135),(1255,15905824860),(1256,1031446924644491461),(1257,68727664943205),(1258,140204578291884),(1259,51682885550105),(1261,9445818464106941358256),(1262,633901773859764864021004198041),(1264,68727664943149),(1267,1013431426824708302),(1268,53332421550148),(1269,77380144830940816776470673),(1270,120411020517526),(1271,69827377766485),(1275,218254266122244),(1276,50583239548948),(1280,563017029335531597),(1281,131956697178221),(1287,1148557009375371469),(1289,8560320698774942154901),(1290,1121517267924459668),(1291,1153061709319749852),(1293,68726724927508),(1294,563000536660877337),(1297,563009333559468052),(1298,68726725247027),(1300,122406949154115208255578133),(1302,1121518367771648213),(1304,1148557009375445212),(1305,47834259308569),(1306,1475820599486753849348),(1308,69825498259473),(1310,6509953049),(1311,62128916865049),(1312,83570467807273),(1316,69825297104934),(1317,1459221259950268437),(1318,140203706245310),(1319,7583637536),(1320,68725651447828),(1321,68725986992148),(1322,67103352950395508716527657),(1323,572024229395554366),(1324,8265105201110352314453),(1326,136903760986196),(1327,3557081110),(1328,14228693133),(1329,81917106159640),(1331,1139532216055480524),(1332,16711360564),(1333,139103053717710),(1334,999917878962200726),(1336,34086538371093),(1338,77380661380305078804144288),(1345,117655865196629),(1347,72846562344937562890952871),(1350,626472924403076057561642172561),(1352,69825498636313),(1354,68725987065885),(1355,8523849822),(1356,4649007398023202455628),(1358,69827377766487),(1362,7674638264415596716168),(1363,139102583955577),(1364,77078356138419077612617814),(1368,1139528367697231896),(1370,79167588868105),(1371,4058752127208774164559),(1374,69826371182633),(1376,255033179362054345897000755204),(1378,16710434840),(1379,68916741670855888661094548),(1384,12483657775),(1385,126451958226985),(1388,9664602209),(1391,9445881515601102069975),(1392,1080989263015518249),(1394,9408852906269715611798),(1395,887265758219247657),(1396,1148555358832672879),(1398,544992186539229222),(1399,1139540462862303355),(1402,11074183221),(1404,77380587557302186171629781),(1405,69827377872958),(1406,9445881516150320775340),(1407,68727664525357),(1409,131949516365865),(1411,9445881516150925017260),(1413,1153061707238981804),(1414,9445872489157440684189),(1415,125352446664809),(1419,1139542655241158743),(1420,563012082606710825),(1421,1148550411634614491),(1423,1153061709319880919),(1425,1148538315999994006),(1426,9408961006405808742613),(1427,508960090381459488),(1428,59926940852244),(1429,9445872497403912134830),(1430,1153061709319749822),(1433,495453140528414761),(1434,1837530776884428881),(1435,119311306784792),(1439,1842018978986401800),(1440,563003286044188704),(1441,85770430816353),(1442,4612194982366664065072),(1443,136903762042976),(1444,4160954387),(1445,1139547610023682263),(1447,1148540514956067020),(1448,47833453936665),(1449,508960089911697440),(1450,25389360799403214108672004),(1451,1031444175261311109),(1456,16710533144),(1463,125351909728297),(1465,1148555359436914863),(1467,69827377897573),(1468,8412152194057900466201),(1469,972895730905170073),(1470,8389361723),(1475,623989487689483388551901184148),(1477,572014334193483817),(1480,68913383840948738905677849),(1481,483360),(1482,1148557009375469775),(1484,1134960438115999769),(1485,53332153114644),(1486,1139547610493493464),(1487,68727664844845),(1488,1148557009375445182),(1489,68726255484973),(1491,534838459797035636284502196369),(1492,468430992672219143),(1493,123709890871453),(1494,8523309088),(1495,486445391383175204),(1496,53332421566486),(1497,3837386691975785865248),(1498,563003284902903825),(1499,1135029716073300092),(1502,1121517267924459716),(1503,55531176108070),(1504,7969961829224420466798),(1505,1148557009375387838),(1506,9187491979584290922622),(1509,47834460299289),(1510,990910129817288852),(1511,508966138500735024),(1512,131951060049961),(1517,1085494518219399313),(1519,1035953266741813289),(1526,1148548762098712766),(1528,1139540462862303419),(1531,56631627472937),(1535,9445872508951535780027),(1536,1139528917050818717),(1538,9335137999113787392157),(1539,77380661366798129219485894),(1543,66498484090639526938181777),(1545,1153061709118554287),(1546,1153061709118578863),(1547,1148554810352271576),(1554,68726255427661),(1555,6912622639),(1563,123709890928846),(1564,33853944789819433645621292),(1565,68916446482411162749247630),(1567,53332622876701),(1568,67102983767830900373586054),(1569,572025879736934494),(1570,9335178533710866424028),(1572,9445872513900143747292),(1574,86322065752196),(1576,123709488251033),(1587,1085497268072390820),(1595,563003285842878496),(1596,68725651120160),(1597,1126026915805282482),(1598,990910679573217413),(1600,53327991848980),(1602,9445881516150320775343),(1605,1148557008704381135),(1606,9445881521099398504670),(1607,140202162692249),(1610,69825095983126),(1611,1153061708313141438),(1613,9335178530960543547549),(1615,544758906216522944908151144581),(1616,140204713058479),(1618,972895731106570390),(1621,972894631594926228),(1622,9408879927867479834831),(1625,8523825262),(1629,999917878962176135),(1630,1080994217999245484),(1632,1121518367436087431),(1633,1040453574143393927),(1634,1121528813937500375),(1635,9335137996365948010660),(1638,8523235350),(1639,8523259926),(1644,1080947480969519157),(1647,1139528917520195737),(1648,1153060607593439420),(1649,1130525566757953671),(1651,4160987161),(1657,15944596504596),(1660,1040455772629491847),(1662,131956831232041),(1664,69824827269145),(1666,508967238012370985),(1667,9187469458837173674137),(1668,72845344589573134576918664),(1671,1220661),(1675,6510067741),(1680,631424986754742959875395158166),(1683,9408979015306290380975),(1684,7584096273),(1685,1148557009375502556),(1689,1139548160517439581),(1692,8523751465),(1696,1153058409375604949),(1699,68725986992196),(1701,126452361044081),(1703,1040455223477985427),(1708,139646366130263),(1709,68725651120165),(1712,47834259144711),(1714,14832099453),(1721,16644243497),(1722,1153061709319692351),(1723,1148557009375518910),(1725,1130525566690705558),(1731,131957302001805),(1733,1130524467044843668),(1735,9445746396616225054880),(1739,1139534415213011092),(1748,1148557009174143198),(1755,47833453633555),(1756,309515236103133249538357248004),(1757,47830433693704),(1760,139103322218702),(1761,31133160660864922755940356),(1763,1139534415213011077),(1765,118479379406200023820910633),(1766,5838782483),(1767,13503584176538181550119),(1768,37782363340203724858834988),(1769,722988418703555085364703068164),(1770,14315123789751604518916),(1772,131956697145449),(1775,1148557009912447198),(1780,3020103697),(1781,6308945939),(1785,123709689569425),(1787,1139547611097530584),(1788,30829305680793252013326340),(1790,508960090515693600),(1793,30225101070441715888963590),(1797,27112316960),(1798,495453140527923222),(1799,454892702778335252),(1800,954848886466486293),(1802,9335043388883103547537),(1803,29017651170518961356374044),(1805,15717068780757343856017412),(1810,47832916992025),(1813,1013428127954239645),(1814,1071984270166999175),(1816,56629010014249),(1818,69827377897575),(1820,544992182982221832),(1823,116561924366485),(1824,47830433603591),(1825,62128916865053),(1832,1076487318427402390),(1833,1085491219885859022),(1834,572014334193623081),(1836,53330475089945),(1838,68726725238869),(1840,122604069830694),(1842,8523849836),(1848,255033179472752825838554259477),(1850,3959857188),(1856,3837377684775725506565),(1861,508966138500743209),(1862,7583809577),(1865,8389492795),(1866,5704687645),(1868,13429788191944442781740),(1869,7583809581),(1873,14942101406429315383300),(1876,222109872152620),(1878,8449599696438547423365),(1882,240189082819664412155060797484),(1883,77380661294670157846200361),(1885,57181517570055),(1888,116561924366471),(1890,508963938873499696),(1891,69825901010985),(1892,117661570228367),(1895,12027628455864977121286),(1897,52232909922372),(1899,1153061709319626942),(1904,463918593932075033),(1905,29140078370836),(1906,8389353557),(1908,51682885648391),(1916,1085498917339480236),(1920,1153061708514320556),(1923,8892267488468502978696),(1925,15301255209),(1928,1139543212782469326),(1929,702617072911687721),(1931,1040416),(1936,46732801286149),(1938,9445872513899338244253),(1941,105010273099817),(1942,77380587633869427754893521),(1943,77380439947315850935247001),(1948,29140413947945),(1953,38085258954455229361668140),(1955,85772108308513),(1956,391835709717291015),(1960,8523620381),(1963,56628405936150)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2752866 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c42d5852b01d5 0x376454140fd8152 0x2a6054883d01fa 0x159a03ec2a100f9) (w 0x39a07ecb2316ae 0x48407e40e78db6 0x1fa4478814503b2 0x2a427e80010a2e)) (q (w 0x1c429f85ab0866 0x20240ad881081fb 0x57e0738e95058a 0x104c19b8b0d0711) (w 0x1b6c21d8c8b1a4e 0x3a540ad87e30ff2 0x376427e815f0fe2 0x2a403880fd1086))) (q (q (w 0x2a4000883b113e 0x3f60c6874e8153 0x31320adc6371a55 0x27541c4818b03be) (w 0x204420585d1034e 0x3a540848327176e 0x57e35a8a5f133a 0x182442386d9163d)) (q (w 0x149c41e416980e2 0x227c21b80a902d2 0x3ac3c9883c82d3 0x5a60b480a90c46) (w 0x196413584331ca5 0x2c6c37084fd191a 0x16bc0b486990317 0x2262054c0710152)))) (q (q (q (w 0x15942b385c30696 0xe220b4c53f03ae 0x270c36c82ed09a2 0x766054816c831b) (w 0x754036807d0621 0xc740d4817903b6 0x1f4400c880112a6 0x210c35a8d290fd2)) (q (w 0x7643338473107a 0x6642380710152 0x129461f838d0ebd 0x16ac0b4407d96a6) (w 0x2a4038879102d3 0x6641e80190946 0x756304818d108d 0x7660fe865916e5))) (q (q (w 0xa7472c89d50df9 0x170c321827f0546 0x137c1da8a991cba 0x234c29088ff07b6) (w 0x16bc30486b50342 0x5b43f442238946 0x63421b8223044b 0x6405481d50c12)) (q (w 0x3ac00cc83d00e2 0x20fc2a6869683ab 0x20ec251806309c6 0x6405484a302d2) (w 0x6641e81d500e2 0x75627e86db0c31 0x7fc033812700a5 0x39c423405386ea))))) (q (q (q (q (w 0x1612111c0710032 0xb8c17383270212 0xac432e866303ce 0xd7401382d9044e) (w 0xe9c2f7824704a2 0x75c2b285671426 0x946038853f0b56 0x37a40cf80ad04f1)) (q (w 0x1a2212ace93052e 0x9543e880530862 0x280c06988010356 0x5b442187e9107e) (w 0x88c1288dd909fa 0x2a403884fd01ce 0x64000883b0032 0x1b845ca847680a7))) (q (q (w 0x1cbc10e817c8447 0x5bc145417d9636 0x18fc2e1846b0326 0xc2418286e107de) (w 0xce42f88301075a 0x276c4e0826b0c7e 0x5f44e6838907de 0x1b840c58223108e)) (q (w 0x14c30485af1636 0x6600c80a900e2 0x39434381870e21 0x6441c40538036) (w 0x1ecc2e281cc8033 0x1d043aa8e931cea 0x28f441b8239050e 0x11bc02940a98342)))) (q (q (q (w 0x27da072c259038e 0x25320b7c7450a92 0x3960f9898d01ca 0x3a4c32681c505fd) (w 0x17143ef89d3177e 0x5f615982c7095e 0x2c1c60383391379 0x16bc30485050422)) (q (w 0x5ba0e2c6e11636 0x4d400a874f0076 0x67c6f480ad1726 0x35ec368416f8226) (w 0x3adc193810906c6 0x81a0e3ce311eae 0x81e00c81cd8cce 0x114c32d83630af9))) (q (q (w 0x3343a4421d889e 0x946084821c8447 0x95636d84db0725 0x1e946828e990c59) (w 0x6cc607425f8be6 0xa2e33a89ba850f 0xa4600c866b1075 0x3a340c983271a41)) (q (w 0x14440908297949e 0xaae423867f0032 0xdbc18d86630d45 0x200470a89390622) (w 0x292a17fc12914c6 0x33c4f4847d0eca 0x67461f807d1c16 0x81c00c854305fe)))))) (q (q (q (q (q (w 0x298c28a880085ff 0xbfc2e0812f1c86 0x34a428881db0fa2 0xaac00c81290cce) (w 0x1b52097c207108e 0x1e64193818704be 0x20f212fc295068e 0xc9c574412f825e)) (q (w 0xaae0f882e9106a 0x620fdc1fb0469 0xb7c00c42ff949e 0x3a413c412f825e) (w 0x60c71c85f9002e 0x169474d82950d3a 0x2842518b7d1082 0x4bc34686670de2))) (q (q (w 0x3a62888019040e 0x288c2118629090d 0x386a13cc5a50946 0x83410b82e9006e) (w 0x172c54c81e908fa 0x3a2c28f83bf1e86 0x7a614a84a31a0a 0xf743d1840304f1)) (q (w 0x1243b78e1a84f3 0x3a6c0f482790e2e 0xa540ce8b7d0142 0x128c2d284370d6a) (w 0x1a3433381a10de2 0xbfc00c812f0ada 0x20f4288820701d2 0x28607382548093)))) (q (q (q (w 0x1694090821d1081 0x12427e845f0032 0xb645b9832081cf 0x50c32d8663004a) (w 0x3d4021800f15ca 0x48443784fd08be 0x10e024820701ce 0x13f4572865b052d)) (q (w 0xcd2073c45f0242 0xb640088e8d012e 0x198c1b7806b004a 0x199c57284530e52) (w 0x3e4004845f09fa 0x10c07381450242 0x117c27e80190142 0x1240d782070092))) (q (q (w 0x10e18b85688023 0x199c00c80111ae5 0x12615e848c8023 0x25e2ce82510555) (w 0x3adc04b83630161 0x48417c40978b3a 0x4600888428143 0x1dd43b340b18522)) (q (w 0x263c1a984e50882 0x2e6c4c1801d0716 0x14fc358841d0696 0x168c57084a310fe) (w 0xa443685910b3a 0x4031814b0802 0x6400880b110c2 0xa62538b268023))))) (q (q (q (q (w 0x374a058c65d0085 0x83431e812d0e72 0x46008883881cf 0x3aec0c187e11c71) (w 0x3a62d2829503e2 0x5c0d183e30aa9 0x60c71c80e91b9a 0x169414a81f11d76)) (q (w 0x1a5c1c7843e81d3 0x19343398e8b179e 0x4b614a89e10b9a 0x16e02d87171b75) (w 0x37ac6db8ec506d9 0xa540f881ef04ce 0x4b439d87710652 0xec37f412f8226))) (q (q (w 0x1cec0978dcd042e 0xa5402d8113025a 0x4b402d896f0b4a 0x4b608985a5052a) (w 0x108470784a106a5 0x3342028223056e 0x2aa442340038006 0x2b4c6bb8846825f)) (q (w 0x3a0f4c0190022 0x1d7400141df83be 0x84c0de81870e3a 0x38e47ab81f1006e) (w 0x2f0c44140039e42 0x57c2ed8a86806f 0x1cbc2d383890952 0x2fb444b88a7091e)))) (q (q (q (w 0x2edc43d87f9149a 0xc01b86091aee 0xc9c00880190d6a 0x334133415f886e) (w 0x3c844ab89a9077a 0x3b8c07e41ef8566 0x7bc0af80d90342 0x3f619683290032)) (q (w 0x2e844e182ed169d 0x7a407e88470db2 0x30e207ec3270022 0x351c79c815f872a) (w 0x7a615985cf120e 0x356c0f7c1871ba9 0x38e40f88213002e 0x351c16e8696841b))) (q (q (w 0x9460c387a50946 0x4841d58d090435 0x86e3f987db1016 0x15410d85110815) (w 0x674337823f0432 0x1a5441686970326 0xc9c106825118f2 0x3f40f4868d0946)) (q (w 0x443118329065a 0x3a04301420d8032 0x2fdc29d8aed0c3a 0x17a10dc1f107f6) (w 0x15440718219000a 0x351c34b8717033a 0x1c142518a510692 0x2e8c002c1870e22))))))) (q (q (q (q (q (q (w 0x3f40f484a3041a 0x443118329065a 0x102a02fca3d0032 0x19bc35a884112a6) (w 0x128c02f859d0d2a 0x6419380fd0d1a 0xc0de8ac080bf 0xcb419482b31eae)) (q (w 0x16740f88213002e 0x372c0f740039c72 0x3f619683290e96 0x21740ce83a51009) (w 0xc07e861d0692 0x38e40f88213002e 0x52c09788470b3a 0xc9c00886230d6a))) (q (q (w 0x12001c05f0032 0x7a4128854316f2 0x160318329065a 0x84c18881e711c5) (w 0x1f5411f88050756 0x31e44168697033a 0xc9c0318005046e 0xc0f484a300be)) (q (w 0x443118329065a 0x1cbc42e40058032 0xb9c22081e710be 0x1d9c38d80e30156) (w 0x741ca898f06a6 0x1a5c0ce864f0c9a 0x28f45298d471dca 0x168c1288c790d2a)))) (q (q (q (w 0x128c0f480050b3a 0xca4196805f0006 0xe00c80110c46 0x16529801d1a8d) (w 0x102c2f98b3310d5 0x5e337864b0daa 0x1a5434984ad1871 0xe001883c803b)) (q (w 0x211c1f789150691 0x1b4433786850712 0x157c370843b09fa 0x4193883b0022) (w 0x62c56940038006 0xe001834080bf 0x2674145822304cd 0x123c36140fd8946))) (q (q (w 0x56c42341878e5e 0x56e00c80110f6a 0x6f65128a011871 0xa2c483815f1a8d) (w 0x634308832482bf 0x81c42381ef8e0e 0x14440e342078022 0xdc2c68956838f)) (q (w 0x18c00881c710ea 0x9dc43d40378032 0x6400880370db2 0xde008820702b2) (w 0x345c26f83271909 0xe94192880514b2 0x18c00c8707039a 0x18020acc0110db2))))) (q (q (q (q (w 0x181474087af09de 0x9dc1fd853b16f2 0x7c40ac885d17ee 0x20f401b885f108e) (w 0x188c35a82810512 0x18c00c80030022 0x3f412d81e8806f 0x128c17e8f210516)) (q (w 0x309410d884081fb 0x128c17e828102be 0x6400886230006 0xae40de41598d6a) (w 0x5a0dec64f0caa 0xc9c194801d0a22 0x6f200bc2890d1a 0xb8c1dd82b91ba2))) (q (q (w 0x7c400b869d099a 0x86a00bc28904e6 0x216c1398017184a 0x18c01b815910d6) (w 0xc00886230d6a 0x26340f740178032 0x760a5888310be 0x128c17e828102bd)) (q (w 0x2f7c41e801d006f 0x5c2ce85a3041e 0xc00886230032 0x6341938918802f) (w 0x4442386091aee 0xffa00ec019002e 0x211c0c380df04ee 0x15b4008801d025e)))) (q (q (q (w 0x7600c8063002e 0x1407180ab12dd 0xa6419e819d14a6 0x309438a87831722) (w 0x2df43a787530a86 0x18c1498281006e 0x6407e84a305fa 0x7400180110c46)) (q (w 0x56c00b4005907a 0x443118037000a 0x6400180050b46 0x2140084005907a) (w 0x441d8847000a 0x2c6c0264017800a 0x7611786e10c12 0xc13f81811001))) (q (q (w 0xde00280170022 0x5c01b80d30fd1 0x117c04b87da806f 0x6400886e10372) (w 0xc149803709fa 0x191200cc019000a 0xdbc1c483ef05b6 0x19bc4ea82710b1e)) (q (w 0x323400e86d30cb2 0x9fc00c86091636 0xc00b80110dc2 0x1434c800509fa) (w 0xca407940039072 0x1ac33d4005865a 0x1a1c4c640118af6 0x666478002802f)))))) (q (q (q (q (q (w 0x1fa200ec0c11c29 0x210c41e884104a6 0xe22026c019006f 0x53c64d83a70c36) (w 0x1114081831d0976 0x1492035c4d50cfe 0x4a04bc52305ca 0x1d7c24d85210902)) (q (w 0x2004067809707ba 0x1a3419386d500d6 0x19fc69487d10342 0x2724009c8430006) (w 0x1bc402688410fd2 0x144411480190cce 0x5c4a6404d907a 0x21040098342802f))) (q (q (w 0x1ad411489530342 0xec448083728027 0x12ac2798a031002 0x1494291862b092a) (w 0x210c21b80030d6a 0x1ac1838b3480d7 0x278439d87550f2e 0x1b44369866f0be6)) (q (w 0x1ad44a983270652 0x27244218847015a 0x1fa401b81a10026 0x8a400c804d15be) (w 0x299c5184013907a 0x5aa01bca0f1386 0x1fc033806d189a 0x1361538d0909a6)))) (q (q (q (w 0xd2035c0190fd1 0x210201aca950956 0x253449d80c50382 0x275204bc1a1108e) (w 0x23c13e86d51182 0xc9c0f3860f07da 0x1344628a5f0712 0x64c345812b054e)) (q (w 0x31406a814f0382 0x8b44a688070182 0xdc04b886b10e2 0x1ac09480130006) (w 0x25e01b8002809b 0x211a055c35b0ac1 0x89a04bc013012e 0x20fa067c1d70b6a))) (q (q (w 0x1df403bc8eb00ee 0x188c21b86b50712 0x1da069c003029e 0x34c1b8800f0156) (w 0x10dc35a88010666 0xd43118003081a 0x4c04b88410342 0x13641e804d00d6)) (q (w 0x204203bc06d096d 0xf0a04bc22d1c56 0x231419386d50cde 0x36a404b87690212) (w 0x1de40ae83c707a2 0x1ac0098457081a 0x6c461d406b8006 0x494007835b0fb2))))) (q (q (q (q (w 0x211c400859308f6 0x1bec1a582cf1082 0x1ac4ac884308ae 0xf4c1e383d11b52) (w 0x1de412b815d0706 0x1034009876908ae 0x29ac63e40138006 0x103422d8145195a)) (q (w 0x1f445b9801c80d7 0x684694893b0216 0x29ac00988430cfe 0x424462401d8006) (w 0xdbc25c8455064e 0x103409e801d0c2a 0x4c001806b0fd2 0x67401a401d907a))) (q (q (w 0x8dc2378053006b 0x26344a681db1616 0xc20c87f90fde 0x14e33386f10ada) (w 0x102c257866f13a5 0xc9c06a823900d7 0x26344e4894d0342 0x4c0298843108e)) (q (w 0x231204bc01d0032 0x1aa055c3430256 0x2c2c11b80ab064e 0x26344a680d503b6) (w 0x14c04b886d10e2 0x7437880130032 0x2bd42b3401d8cce 0x14e2d58901179a)))) (q (q (q (w 0x1a1424980bb18f5 0x14fc001840d00a6 0x14c38087f080a7 0x7543fc87f5186e) (w 0x4c20684571186 0x14e00c8003003a 0x20440bc814f0201 0x1cf41fc406b8006)) (q (w 0x132421a852f073a 0x103400e84571186 0x202204bc0130006 0x20340bc87010e3e) (w 0x6ac04b40ab8006 0x1ac4a680c10156 0x230c0ea8053045a 0x74009840d08ae))) (q (q (w 0x2c00740538006 0x3764262871f0712 0x115c12b88c300a6 0x4c2068437003a) (w 0x74411a400b8006 0x7607880bf0896 0x14e34081770145 0x14c4218ad91079)) (q (w 0xe241fb82470926 0xd5c0158027197a 0x74007871f07ae 0x76c661832508e2) (w 0x2c009840d0cce 0x760018a6b0cfe 0xdcc00783570711 0xae199814f123e)))))))) (q (q (q (q (q (q (q (w 0x20f442380351001 0x4c2068cc30056 0x7600e80030016 0x1b403d82a1013d) (w 0x4941ec800f055e 0xdc40bf818511da 0x12e41b784550c2a 0x1034009801d0c2a)) (q (w 0x230c2c1401d8006 0x74206845704ae 0x2e00180130016 0xbda009c037108d) (w 0x760018667191e 0x102c21980810711 0x3c16c80ff0cc2 0x330c199814f0642))) (q (q (w 0xd44ac8801081a 0x8d40e8840d1986 0x16bc0ec86090422 0x211c001800b006e) (w 0x2c01b801d009a 0x20f200ec83d0006 0xd62015c801006a 0x16bc0c5404d82fe)) (q (w 0x1b843b48557009a 0x2e001800b003a 0x210c00580191481 0x2462026c83d003b) (w 0x4c0264005800a 0x112441f40138006 0x47400780fb0e4a 0x1fa422d844f1976)))) (q (q (q (w 0x4c0058003081a 0x4c002800a8027 0x6842a1825e8027 0x210c64787e916f2) (w 0x211c33f80371606 0x4c0058003086e 0x14fc20b81fa806f 0xf4c04689010712)) (q (w 0x103422a818f0e6e 0x6a42bd82ac809b 0x1154023804c80a7 0x14c0078cc3024e) (w 0xccc20683ab0352 0x20b43e84047829e 0xd44008047009b 0x1fa45bc801d0006))) (q (q (w 0xdc0098019086e 0x2c0a009c83d0016 0x4c005859100be 0x230c15f8840803b) (w 0x144ac842f186e 0x95c00580190fd2 0x1da40848457081a 0xc009815d06c6)) (q (w 0x3422002c511003a 0x2434655400b8366 0x1d8a009c40d08b6 0xc0c05340198eee) (w 0x342448481a91a12 0xcbc362401d854e 0x20e40028849086e 0x11e0028848806f))))) (q (q (q (q (w 0x14e2c782710675 0x24202fc5110121 0x1254422884912a6 0x642748dfc80d7) (w 0x660d084a1092e 0x64036cac51089 0x235200cc84300d6 0x72035c9c3180a)) (q (w 0x184c546401d8352 0x3c5c34589770712 0x37dc2308517132a 0x1ac42486e31192) (w 0x153c37188c9053a 0x6624a8019108a 0x196430984a90711 0x1722035c6490c82))) (q (q (w 0x19b203dca31141e 0x10dc371854f14ba 0x20e2040c8450032 0x235442440198032) (w 0x17244244097874e 0x25e5168bbd012e 0x49c4208731107d 0x27e22c802d06aa)) (q (w 0x17d45e083cf1801 0x1034016809f1082 0x5c4421809708b2 0x645168bbd08b2) (w 0x6624a88450102 0x235404885071e21 0x17ac20740819386 0xe6c36b85c90c3e)))) (q (q (q (w 0x25e01688d50122 0x25a04fc0190631 0x153c6fb40978102 0x105408387128147) (w 0x285463e82f1014f 0xb404f840d08b2 0x6624a8019108a 0x125441c8d0f1429)) (q (w 0x211c04fc4a3108a 0x3dc3f940198032 0x3c942e440ab9016 0x24633f80910dae) (w 0x211405dc02d1081 0x1b5c0488678817f 0x34e22c840d0cfe 0x20e44238cdf0d51))) (q (q (w 0x125404b80dc81bf 0x27c00c80df108e 0x268206fc0bf108a 0x17c43e40e38836) (w 0x17c048884880bf 0x211c24a80e300bf 0x255c25288011d8e 0x24402f88468123)) (q (w 0x12944008ec7092a 0x211404f801901be 0xc42b14019817e 0xc66248659198e) (w 0x20e202fcae71779 0x16cc6fb40919a0e 0x285463e80a6813f 0x29e016840d08b2)))))) (q (q (q (q (q (w 0x1b8c2d985d90061 0x155c0b182648063 0x37e434884f1b2e 0xb441c486cf05ad) (w 0x17c42685a908ba 0x8bc01880df086e 0x2132018c6e31192 0xc42a789c7198a)) (q (w 0xc601688410dc6 0x1aa202fc9d110d1 0x3bc43440918122 0x17d4027873081bf) (w 0x3bc06f887310da 0x285445f80d313a2 0x10345168bbd08b2 0xbc441c802d1082))) (q (q (w 0x6424a80310122 0x17c17080bc8063 0x2684420404f886e 0x28b45de834b009e) (w 0xfbc152404f805a 0xb4437485a90712 0x213405ec45d0123 0x394a027c04f01a7)) (q (w 0x2a5c43940df8b52 0x28b459284df198a 0x13e02780d30a9e 0x17e43589a100bd) (w 0x20f2069c9a110f9 0x1aba071ca2d09fe 0x13f4296848b0856 0x2164079c6df034a)))) (q (q (q (w 0x214c426845d1c6a 0x13c01680e308ea 0x6424a8031108e 0x13e00c883c8063) (w 0x125404840e38a8a 0x37cc5e8409188ba 0x13fc22e852f0b52 0x11743f381ab1092)) (q (w 0x24602784950122 0x2f605e8e3519b1 0xb405e889f0fe5 0x1f9c44f87fa817b) (w 0xb407940fb88ba 0x2f407d40f388ba 0x211c027809105e2 0xc624a803101c6))) (q (q (w 0x1a84027cf1710b1 0xb442d4838907de 0x3cc027409188ba 0x200c3f581970122) (w 0x80a027c0a7109a 0x1a0c11a8621049e 0x132c62283f10552 0xb441c485df07de)) (q (w 0x2d2c3728097005a 0x14b447980de8123 0x117436f84fd01e6 0x13c1f9894c812f) (w 0x13e0188019092a 0xbc41a5802d00bd 0x17e4268a2d177a 0x2d2c5de890113b9))))) (q (q (q (q (w 0x11d2053c6e50276 0x24604880a71d8e 0x16a41c483ef1281 0x29e23082d10dd2) (w 0x13ec27a890110e9 0x21fc5168bbd1632 0x211c0538ec710a2 0x24602f802d0122)) (q (w 0x13d41a5890101a5 0x22145168bbd09f6 0x25c016809110b2 0x253202fc2f100be) (w 0x20e0168ec70106 0x21f42f289350d55 0x2d2c09d838912ae 0x1dfc25888470dca))) (q (q (w 0x20f404b80831026 0x13c02f82f1092a 0x211400c84950062 0x12fc39683888033) (w 0xc637384ff0356 0x1a4437084bf0711 0x38c423a404f8356 0x31242ec806a80bf)) (q (w 0x20e14d849e80d7 0x24644484a310a5 0x642053c92d0fd5 0x143205ec4f509f6) (w 0x34e1b7858707aa 0x37e14d899f1655 0x1ee4e18a6b00f5 0x1a071c9f91c1d)))) (q (q (q (w 0x1e15980c901b6 0x1e2c42284591071 0x3ce2f388ec81b7 0x3a07dc5b70cd9) (w 0x1b5c0e540fd8d4e 0x80442040ff8172 0x210c3f481a1005a 0x16dc0774101908a)) (q (w 0x6ac26d40ef973a 0x38d442341079756 0xb442080ef0217 0x20fa077c8491086) (w 0x42c5ce85b7008a 0x21043f4884901de 0x1da2077c843005a 0x3ec41f8045032a))) (q (q (w 0x3bc27e86df0772 0x211401687e9107a 0x25c2022c10101b6 0x36e6e384c7017a) (w 0x3be27d89e70179 0x37601680dd1081 0x2494022c6a90089 0x6bc24887bc8203)) (q (w 0x16a423086e50217 0x254c090821c823b 0xb44208cfd08c2 0x11408080dd0d6a) (w 0x182c4a64045908a 0x7c44d5887c8203 0x3b4439412f9d8e 0x1164051817a8277))))))) (q (q (q (q (q (q (w 0x20f40d081ea827b 0x259c412415985c2 0x24e20adc4590146 0x1ac345864907da) (w 0x17644cf8f17053a 0x1fe44ca86e31216 0x1fbc2d989ef0202 0x1fec0ad87eb05c2)) (q (w 0x110a035c6a902b2 0x20e406c852109d2 0x1ac09e81a1107e 0x2e6441c41019092) (w 0x28c662813a827b 0x28a09dc54f08b2 0x2132051c101168e 0x28c4238a1d0d92))) (q (q (w 0x28e3f481010276 0x211422c874d0089 0x3b6424801901da 0x20fc41c80d901c5) (w 0x211402280a300d6 0x1ae3f480ed0032 0xde2051c7431649 0xd74084827b0012)) (q (w 0x12cc2b5813109b2 0x270c17782a303a6 0x18444cf860b0bb2 0x20448585d904da) (w 0x68428b86dd005a 0x28c09e854f0146 0x3409287468013 0xe7c26c89b30586)))) (q (q (q (w 0x8c415185e10c92 0x2044e182ef0bae 0x15042a785170dba 0x28c004813d005a) (w 0x1b746ba805e8013 0x882006c045108a 0x24051800d01b2 0x211400c804500d6)) (q (w 0x11403580a3027a 0x117460b4009908a 0x24354854f107a 0x1fa4422804500d6) (w 0x3606e82f08013 0x121423086e90215 0x144479583b88033 0x3417886dd005a))) (q (q (w 0x11400480bb08c2 0x53c0274009908a 0x18e4349400d8992 0x15aa022c67112ce) (w 0x74c2ee82051d82 0x222027c5b50596 0x3b1c178405f8966 0xb44208849108a)) (q (w 0x1fa408f880080d7 0xbc2040c0091076 0x210c400819d149e 0x20641e88450102) (w 0x22b4044c0091075 0x8f2051c19701a2 0x131c41886a9027e 0x20e417886e508c6))))) (q (q (q (q (w 0x37642288470296 0xbc46f9878d0fa1 0x212436f81a5127a 0x1fa446f80dd1c6a) (w 0x145c422802d1082 0x24051883b0102 0x20f2040c8011086 0x3cb405240a39522)) (q (w 0x6a406f808d1b0e 0xd0c3e8832700a2 0x1b5c46a897f1a52 0x28c26a88490cfe) (w 0x24422883b0102 0x1b4423883d0342 0x23641e8a3f00a3 0x1ae43e8832f0689))) (q (q (w 0x1b5c4428ccf0212 0x2ac233883304c2 0x55c422802d0fe6 0x3b1c04084d5107a) (w 0x20ca028c08d00a2 0x1fa442480f70dae 0x52c46d805109aa 0x211441d808d0102)) (q (w 0x20ea028c8470012 0x144004808d805e 0x58c11540519086 0x118c37280fb0a8e) (w 0x363c48240a59062 0x133c2ad8af902c6 0x8542dd84630dca 0x211c0168831014a)))) (q (q (q (w 0x20ec0a580511072 0x14604088450012 0x210c41e8253017d 0x1b2055cb37014b) (w 0x73c3cf406d814a 0x37428d86f281bb 0x37614a84e1138a 0x37e774809b087d)) (q (w 0x101c1bd83df1315 0x27144a6898d01be 0x1bd41c483b101ba 0x2c6414a8157107e) (w 0x20ec3f480f711f6 0x294004883d00a2 0x20403680ab0832 0x7e4433406d9086))) (q (q (w 0xb4004885f1c6a 0x144040806d108a 0x1f9c6808884814b 0x38d45e240ab805a) (w 0x29426484630156 0x144422808100da 0x38d40fc87fa814b 0x2b12055c02d0fe6)) (q (w 0x1f4206ec845014a 0x9240f140df8f3a 0x24046c786690aca 0x10bc32f88fb1d5a) (w 0x1942071c4630992 0x38c43a812f0dbe 0x3dc0da875b0646 0x1324231868d0156)))))) (q (q (q (q (q (w 0x374052802d1632 0x204036884500a2 0x227c41c80519086 0x1b2a036c845158a) (w 0x27144a680cd01c2 0x1b4004883b1072 0x3404044405180a2 0xc9c0a38ba080db)) (q (w 0x331a040ca0f1c4a 0x211a052cc490cb2 0x22402888490102 0x2ae4ad80888103) (w 0x224c65089391191 0x213442c80ab1c22 0x1b4028808110ae 0x18d457e4081908a))) (q (q (w 0x275c055c4df09ca 0x3361c4838b1b86 0xc9c196830f029e 0x6841a18b9318ee) (w 0x31441e88411002 0x21244a680d501a2 0x224422802d00a2 0xc3c3c780cc81bb)) (q (w 0x3540628327065a 0x32041a18b9318ee 0x214442688590342 0x44c028808101ba) (w 0x2114016808900da 0x285c3078a668103 0x2122066ca0f1bbe 0x2242318c171a02)))) (q (q (q (w 0x20e442280510a9e 0x2122040c89f0102 0x211404086dd00da 0x2404454406d80a2) (w 0x3b8404440818712 0x3502036c0bf00da 0x2262d9883d0dd2 0x356422806d1589)) (q (w 0x212206ec06d0fd1 0x354004883b12f6 0x261c78540bf817e 0x236c4228051017e) (w 0x372036c0d500da 0x20f402888451176 0x394a036c83900da 0x11a43748f2f1b1e))) (q (q (w 0x11a4374853109ee 0x6d453a8bab036a 0x20f43118792817f 0x2441d814b00a2) (w 0x1ac06e400980da 0x1ba405f406b908a 0x3c4c41f40bf88d2 0x11a44c3806d05e2)) (q (w 0x374004806b017e 0xb22004c84500a2 0xf9c441405194e2 0xc64ca803080d7) (w 0x1b6442800510bd 0x2fe448800510c9 0x333206ac2b31ce1 0x146159832f00a2))))) (q (q (q (q (w 0x222a06ecb291435 0x1752070c861000a 0xa6c55240e38a1e 0x3ee001865681db) (w 0x15bc360864b156d 0x20ea080c32f1966 0x7c046411f87ca 0x24023811e824b)) (q (w 0x4c60018848825f 0x24028812f0832 0x4be11d8051908e 0x201209dc0471075) (w 0x4ea09ec813000a 0x2162097c009025e 0x2a402b413f8006 0x253449d8329018a))) (q (q (w 0x4bc0d082391392 0x129c28e405780a2 0x4be2d686948153 0x37e44f0864d1ac1) (w 0x56619682b302fa 0x1ccc03c85f70d3d 0x16642b980d503ca 0x4cc29a80c502b2)) (q (w 0x2534194832d14be 0x8b47128113113e 0x1e600482b3131a 0x210442481c51085) (w 0x1e4680883d018b 0x3aa206ac05100ae 0x325444a812b0472 0x344022814909d6)))) (q (q (q (w 0x259c732839906ca 0x1eea022c0090002 0x72448984eb072e 0x1ecc06e82cd1872) (w 0x39941cc83650662 0x11441e40dd92ce 0x32022c07901ba 0x210c400800d8a0a)) (q (w 0x409f80d11092 0x11441e894d0012 0x14402b807901aa 0x115c26488f6808b) (w 0x30441d88011072 0x20f402280d901a2 0x116354894d00ae 0x1fa2028ca3f1079))) (q (q (w 0x2c3c0044045808a 0x1e61358c8c80af 0x6bc6a7806f0285 0x1be022845f0242) (w 0xb22068c1750215 0xacc0228129000e 0x1ba003c32f007a 0x2002037c94d0182)) (q (w 0x11442082c5000e 0x1bc03640d59076 0x20f441d80d50012 0xfa4280807880df) (w 0x35612e884680f3 0x36612e8411108d 0x31406ec6b500de 0x1c0441f410b907a))))))))) (q (q (q (q (q (q (q (q (w 0x24000813f08ca 0x4ae022806f107a 0x211a099c21f0b11 0x7c08580570256) (w 0x20f400080dd027e 0x35202bc00900de 0x3560378009003e 0x1e637080790b01)) (q (w 0x162c2988ec90299 0x24c0ff8e2d186e 0x6bc23280f712aa 0x1a409940938a0a) (w 0x119442480930286 0x16ac21b88cf035e 0x15c06a871f0a7e 0x15e0378045107a))) (q (q (w 0x15c00180d910b1 0x1bc41e80090002 0x4a407240579082 0x211c034c057008a) (w 0x2420c856d003e 0xb22037c0090276 0x11409482c70136 0x26e22d8a6c8127)) (q (w 0x3d4401ec03d0125 0x10642b68057118a 0x1be037832f0566 0x24a06ac59f0e01) (w 0xa7a049c2b3022e 0xb1c00d80450252 0x356206cc2b30592 0x219a06ec0090006)))) (q (q (q (w 0x15c00180dd04ba 0x234004806f0ada 0x24037803700de 0x1ddc054830a80df) (w 0x1cec27284e10eaa 0xef400b80d90652 0x1140948c2704b2 0x106403481f30566)) (q (w 0x2400f8847002f 0x380c064871880d3 0x1b8442180d50e66 0x4a4297853107b6) (w 0x119415980090832 0x141402281af129a 0x200475187528193 0x1254264812f16fa))) (q (q (w 0xacc6138ebb0192 0x6e4c6894d0036 0x1b8453a8c370a61 0x6bc282801b0452) (w 0x119402b806f1092 0x7c4238009008a 0x1194169401b8012 0x6c41e40458dc2)) (q (w 0x6e004813b00d2 0x13b427581651c2d 0x259c44a83430732 0x5c20c832f1cca) (w 0x2400f88470036 0x26404940179076 0x2a7441e8001199e 0x1bc00b80711092))))) (q (q (q (q (w 0x5e00b808d0012 0x2924360889b0a95 0x5e00b883a8037 0x333a02bc009008e) (w 0xacc1978007007a 0x15c00b84370832 0x1c01b8016800f 0x127409c40078012)) (q (w 0x7340034017895a 0x3d4440040078012 0x106408f88468013 0x1cfc2bf8388806f) (w 0x15e00f8846807b 0x2dea034c4df14a9 0x116c4208b8b06c6 0x1c42383a914d6))) (q (q (w 0x1be002884915a6 0x3a038c00702d9 0x24e091836f1206 0x29ac049806f00e1) (w 0x103439388470752 0x29a2037c00708b6 0x2664228093800e 0xde04c803700de)) (q (w 0x17ea024c0070091 0x2d445a482e90082 0x16c089832f0d4a 0xc42020c5a5052a) (w 0xdc3f4405b8086 0x1be0a9883c806f 0x35600f80c98276 0x115c07880bd075d)))) (q (q (q (w 0x35428b8d97098e 0x2a9c01b8847000e 0x1c2dc40bd908e 0x366082872481ab) (w 0x37659680f311f1 0x2f4072c0d51089 0x3ce01680fe81e3 0x211206dc0db1b2d)) (q (w 0x257c42140bd817a 0x116404f80f31092 0x36c41e409f8342 0x211c01b80bd013e) (w 0x16d4052409f81e2 0x29600381d70dce 0x1c28482d50ab5 0x9b41ea8a6a81b7))) (q (q (w 0x16cc3838d2b019a 0x2ffa066c6d70bb2 0x28a078c007062a 0x27c41d803701b6) (w 0x212204fc847017a 0x179446a40a3819a 0x1c0c76b814714d6 0x66436b895d064e)) (q (w 0x210c36b83c91002 0x1c06a80a31092 0x28c06d883c8147 0x2f44238037013e) (w 0x27e0038224806f 0x26a051ca9d006d 0xdc44a84df0242 0x43204dc83b065e)))))) (q (q (q (q (q (w 0x395435f40bd800e 0x359429740cd865e 0xe241f481af0a06 0x1194486891d0872) (w 0x33206dc007006e 0x20f406d8b031a72 0x26c42280370146 0x242204dc7e9013e)) (q (w 0x3c03286270016 0xeac00888cf017a 0x1c0a781a7121a 0xd4400804d0017) (w 0x185c6094011806e 0x240448f83211b16 0xf6003814f007a 0x12e436680b111d9))) (q (q (w 0x210401e85130c2a 0x210c41680e90fa2 0x20040d380110de2 0x24343468849006a) (w 0x26c038813b0a2e 0xca008c007006e 0x6bc0a188cf06b6 0x38e42df81bb00aa)) (q (w 0x2434346856d0306 0xdc421829508ca 0x33e402d4033800e 0xe1425e833f0cc6) (w 0x119448e83890992 0x1c29f8439121a 0x23c4b282c0807b 0x1e3474687d1064e)))) (q (q (q (w 0x6bc108803d1002 0x210c01988410c2a 0xe244248501008a 0x10e44868465123a) (w 0x1c4008883d000e 0x463f488450136 0x2dc25d863b01d9 0x6c428281030992)) (q (w 0x3240084033800e 0x20041898338807b 0x210c00381d7019e 0x39045aa8dcd03ce) (w 0x4d400a80c100aa 0x10640d080351902 0x4401e8113006e 0x1d7a026c83d000e))) (q (q (w 0x39045aa84090882 0x32040148135002a 0x44c5d881a1006a 0xf401b8419000e) (w 0xa641e804d0022 0xcbc01acce71001 0x1c41d813b059e 0x136330842c807b)) (q (w 0x156008803d0051 0x210202dc00701b1 0xad448882e90aea 0x44c338832f1966) (w 0x1d4c6f48a3480cb 0x15640618e410dfe 0x33cc09a80151726 0x21240068801032e))))) (q (q (q (q (w 0xdc08985b500ca 0xa400880551086 0x1942d5884080ab 0xca04dc1130656) (w 0x37c019c14f1be6 0x44c10488491002 0xdc01e809b0147 0x2114008802900aa)) (q (w 0x2eb42de85ec8053 0x4ec4208b8b06fa 0xf6105879915a6 0xdf45d6810f152d) (w 0x15b43cc813b0ce2 0x38aa01ec037007a 0x1f4441e880107ea 0x65c0d0819f1076))) (q (q (w 0x21b4167880c80ab 0x6840cb805510c2 0x4ea01ec007007a 0x15601e829512d2) (w 0x26e09d859b1081 0x200441e82cf1075 0x1540d080b1800e 0xa401e82951252)) (q (w 0x1104767403d8022 0x27dc2048dcd1b6e 0x1e643a781130eda 0x15645c980151e92) (w 0x210205bc11300ab 0x212426080650b4e 0xdc41e8801001a 0x19605b81970342)))) (q (q (q (w 0x210c020c0410259 0x2dc0d0803700ca 0x21140148011007a 0x1c08180428023) (w 0x33040b3800e8053 0x247a01ec5a901de 0x1034236833301fa 0x20f45a18065800e)) (q (w 0xdc008845900b6 0x4422c805b007a 0x1944b88b86816f 0x1a3442480b90a22) (w 0xf422c840d005a 0xdc22c805b016e 0xa201ec83b0022 0x1c00885b3009a))) (q (q (w 0x305432c80808053 0x53c01483111e02 0xa600380110dba 0x13600385b90021) (w 0x10f202dc00716c1 0x20642080658226 0x134016803d00b6 0x20205bc011065e)) (q (w 0x16c0084081805a 0xe2c05589b88173 0x12ac187878f0712 0x1944008327065a) (w 0x68463b8b930052 0x212436e80370112 0xf402680b70172 0xa600880bb0022))))))) (q (q (q (q (q (q (w 0xde02680b91286 0x210c41e81f904dd 0x2dc00880371092 0x4602680b90052) (w 0xa60038d330509 0xc7401bcf470685 0x176466386590052 0x29c18f4029800e)) (q (w 0x1fec1978029108e 0x5b43fb87eb0006 0x1c2da81d70022 0xf600188448053) (w 0x210c400819d00f9 0x259c3d38090809b 0x1a444a407d8d1a 0x259c09d4069865e))) (q (q (w 0x4442388390946 0x7c47308a548113 0x4441c4091865e 0x4643918772814f) (w 0x15c415d8ba906d6 0x2e2c4b582e90bfa 0x2ae19781f1157a 0x385414389091e0d)) (q (w 0x1c18e80f5035a 0x2e65f88234816f 0x2f656980ab0275 0x319c42085d918ce) (w 0x2f442040c18bb2 0x183419280b8817b 0x77405e86370d6e 0x4404485d90182)))) (q (q (q (w 0x22604f8845000e 0x202a01bc32f006d 0x1f442340b9833a 0xe2203ec13b0022) (w 0xa1c670855d01a6 0xc7407a847106ee 0x2f6003853f0782 0xdbc728805301c5)) (q (w 0x2f449c808f0a1e 0x1f7443f80538a7e 0x145c00186ef0156 0x28e40ab828300fa) (w 0x27c04480111606 0x14c04d408f8242 0xa0c090808f0fa2 0x1bbc03e8a3902ae))) (q (q (w 0x22400880030a2e 0x24cc053804d013e 0x4ec3f48089065e 0x4403e868d011a) (w 0x232026c8450112 0x14e21b8011153a 0xd2c44289cf0f61 0x1004031841d0b3a)) (q (w 0x3ec42c882f108e 0xc21b802900a6 0x2212014c04d0022 0x20bc423867702d2) (w 0x14c07d88591116 0x1c0088003086e 0x2164335888a80fb 0x134014807d00a6))))) (q (q (q (q (w 0xa642280110006 0x1c21686610085 0x54c00881308087 0x218a014c8450052) (w 0x21540a5888d03de 0xa2026c0070022 0x14e3f4800714d2 0x7bc18e80091091)) (q (w 0x20ec00888471216 0xa405380070296 0x9142e981368013 0x27ac3248661156a) (w 0xbbc0ee85dd085a 0x1b74469883b07b6 0x6842d9884902c2 0x1c05380d513de))) (q (q (w 0x210c01480530012 0x1c2dc80288013 0x1a9c67186ae80fb 0x6840f640898a22) (w 0xc7428880dc811b 0x3ac04688470dae 0x4403e80291072 0x236003800900a6)) (q (w 0x36e43b38059167d 0x3b4c06b80c706a6 0x14941ee8a9908fa 0x128c0b08b4116a6) (w 0xf1202cc1a112be 0x3ac04688470a22 0x257c41c884900b2 0xa428b854300fa)))) (q (q (q (w 0x14c00481a10c46 0xfa42a940098022 0x1fbc37380a51b82 0xa6003800900e2) (w 0x3e2029c00705b1 0x1c16a4059800e 0x23600382bc80fb 0x782047c0070629)) (q (w 0x1c18e409b800e 0x306003830c817b 0xcca063c0070649 0x1c1a740c9800e) (w 0x34e0038b54819f 0xea206bc00716f1 0x1c1d940d9800e 0x37600383c881b7))) (q (q (w 0xff206fc0070621 0x1c12040e3800e 0x3be003842481db 0xa32079c007084d) (w 0x1c08d40f7800e 0x3ee003845081f3 0x3d207ec0070745 0x1c48640f5800e)) (q (w 0x40e00384f881ff 0x14da082c0070625 0x1c17a410b800e 0x43e00381d6821b) (w 0x158208bc0070d6d 0x1c2a94119800e 0x48e00381688237 0x39a095c00703dd)))))) (q (q (q (q (q (w 0x1c00940e7800e 0x211c0148842800f 0xa622f80d08027 0x20ec41e80d18dce) (w 0x211c00480a70296 0x474443412d8fd2 0x1fd4430845f0122 0x24009812d10da)) (q (w 0x4e053814b108e 0x20ec095802910e5 0xa6004847f0296 0x1fbc55880850ff5) (w 0x211c00480110052 0x221a014c013014e 0xa407087f50126 0x4e053814b0026))) (q (q (w 0x2e9a014c0091079 0x24409d408581ea 0x64422845f086e 0x25ac57f803e8033) (w 0xcbc55e85ff0bfa 0xc00086f90ce2 0x4404c80f583e2 0x4c04f80290032)) (q (w 0xae413a4013814e 0xcc42de8aff0caa 0x7c45c5832f12d6 0x1fa200cc59d0ce2) (w 0x2bba009c8430026 0x17cc30686bd018e 0x442ec81170c6e 0x4760248ad0822f)))) (q (q (q (w 0x3da095c0d1108d 0x4b600880fb1df2 0x3c4096812b0fe5 0x52c2ec86e71076) (w 0xcbc35f40f1908e 0x25e404d86648257 0x117c09084ff13da 0x3c204dc8a70b4e)) (q (w 0x29c00980290256 0x4b404d806c825b 0xa405380010026 0x29c01480011076) (w 0x474489409b8132 0x39747498389095a 0x170c2ed83bf135e 0x17cc07b8aff152e))) (q (q (w 0x14fc008832f15f6 0x3de453867101f6 0x1e400087fb0fda 0x1fcc01685a70fee) (w 0x4c05380f10136 0x327c0a240798052 0x6d422f812109fe 0x51204dc4cf017a)) (q (w 0x48427f88e901de 0x117c125845f0a7e 0x1fd4014800110c2 0x21fc0168887014e) (w 0x211a077c0790026 0x407080ef0256 0x1e443f802d110e 0x4e05380130052))))) (q (q (q (q (w 0x1e629e80b3083d 0x2946e083e90235 0x36c42340a58dce 0x2fc19780350052) (w 0x2944468013086e 0xe22052c02905c2 0x319c11a85db0092 0x14fc07d88a703fa)) (q (w 0x20e400b831e8093 0x5e19780090022 0x10dc08785b5014a 0x12cc013804e8167) (w 0x46425a82a300be 0x16d4087801105de 0x11c44786e109fa 0xa4170856d0166))) (q (q (w 0x43c0248880809f 0x12c4082813c8093 0x7f40918a13046a 0x2164036853f01f6) (w 0x13c0248003002e 0x4408785b5014a 0x5e01482e1086e 0x39c32a80791071)) (q (w 0x17f452482e912d6 0x442a18abd0b3a 0x7c419784370012 0x211a024c2e1108a) (w 0x1241978841022e 0x4ec026888e8093 0x12617084370092 0x20e407b80191081)))) (q (q (q (w 0x5c02480110a86 0xb8442280130052 0xb8442280470052 0x4434d40178052) (w 0x12600b80198052 0x19441d404d81ca 0xb4420832f0026 0x5c024804d108a)) (q (w 0x13e25a80de809b 0x13c0858e3f0085 0x20042828011097e 0x212400888391796) (w 0x21142d986e91076 0x4c00b8049009a 0x402009c8430052 0xcbc2148e9b03ea))) (q (q (w 0x8a421b80130bea 0x5e42080130c46 0x2112021c0870195 0x14a00bc0d5002e) (w 0x20c0638235011a 0x178c39587d10362 0x284c0148013108e 0xe9c1ae802714c2)) (q (w 0x44086810f0aca 0x5c29f85ab013e 0xac40f3896a804f 0x17bc11780f300ea) (w 0x4341d380270d1a 0x14fc2d58a130aca 0x188c008810f002e 0x1fa200bc6b50026)))))))) (q (q (q (q (q (q (w 0x34e400940278132 0x211400c8017802e 0x640168d4a8033 0x5c00980a701d6) (w 0x6609f8854802f 0x12642280170275 0x2114001800110e5 0x5c00c80090092)) (q (w 0x2606a80018022 0x1264bc80590141 0x23b402581df09b9 0x12e071808902ce) (w 0x41a00bc0171091 0x12c04b86df08ba 0x1b7c22e802d0022 0x25c0098623034a))) (q (q (w 0xa404e803909fa 0x2008c0170002 0x17cc706403980b6 0x44c0328327192e) (w 0x188c67e81f11076 0xb400880390dbe 0xa400b80130012 0x401688410002)) (q (w 0x49c021808a8003 0x133c6f98103001e 0x32431d8995017a 0x72004c1b109fe) (w 0x21c033818902a2 0xab2008c1a9024e 0x6a4008800f00ee 0x137c11987c9054e)))) (q (q (q (w 0x1f8c0648a9714ae 0xcbc4a880710fea 0x2b1a007c8470ce2 0x103442088010496) (w 0x46000845b01fe 0x1c8401182830e51 0x1c22d812106be 0x25440078d730182)) (q (w 0x419788470ce2 0x4846528a6a800f 0x3e20680d908b6 0x20ec41c80070fd2) (w 0x4e000883e800f 0x1e41e8153000d 0x19c44a88e350021 0x1c3f4800f108e))) (q (q (w 0x20f441d883902a6 0x3e055812a800f 0x5041c484d7016d 0x1f44420808517b6) (w 0x265406482830242 0x210c4008a39108e 0x40c1b040119ea2 0x2f6c1c4893900fe)) (q (w 0x1fcc05e89950352 0x443fa80370f92 0x28e4055800f108e 0x404f80070832) (w 0x1c3da809e800f 0x1c2003c83d0002 0x1fa419780071d1a 0x1e41d884500de))))) (q (q (q (q (w 0x35c02d400f81aa 0x1e0008007001e 0x7c4227810905d1 0x1e003883c801f) (w 0xcbc00d4011812a 0x1a00bc00709ce 0x16bc48b401b953a 0x440038851065e)) (q (w 0x1c0a58847002e 0x4458b88868023 0x4600d8007108e 0x5e42384370249) (w 0x20e2008c0d50021 0x211a00ec0070b62 0x1c0178007012a 0xa602d80238036))) (q (q (w 0x1b8c06e80af1001 0x1c01488471086 0x7400d80230022 0x6e22388868023) (w 0xa63ca80b912bd 0x4a01bc0d50045 0x188c42380ed0052 0xdc011802d0022)) (q (w 0x139c62140298002 0x8c014802d1082 0x20f400e80070022 0x46220836c800f) (w 0x1b9c41d81c30aad 0x218407e87f4803b 0xfc4b5401d803a 0x2bec1df81f106a2)))) (q (q (q (w 0x168c5cf832f112a 0x27c35f80130ce2 0x1c197801d108e 0x1f7427f8048803b) (w 0x21fc04d880d0336 0x1c22f809101a2 0x133c0184023865e 0x27c01187e88053)) (q (w 0x1afa011c83b108e 0x117c011832f00d2 0x972018c071000e 0x1c4011800701ea) (w 0x1fa400e80311096 0xa4400401d804e 0x740038073108e 0x309477281388047))) (q (q (w 0xcbc00980070a2e 0x20e467380b08053 0x145c19780230052 0x210c41d801d000e) (w 0x1ac2d782b4803b 0x22dc1748b510aea 0x8e21b8113065e 0x44c19782eb04c5)) (q (w 0x72014c013003a 0x211404f80290046 0xa600b801c8047 0x7400985a30199) (w 0x8e42280230052 0x354011402980b6 0xc404080228063 0x76014832f003a)))))) (q (q (w 0x210a011c07d0a8d 0xa63bd801d803a 0x3e4029808f02a9 0x31043318021004a) (w 0x314402c80a10e52 0x2104125897906ea 0x4843de88790052 0x740d7845f00e2)) (q (w 0x1fa4000800709fe 0xd0a010c8471076 0x1c44a89670a32 0x1bac003845f065e) (w 0x1ad400e86230d1a 0x12c0211076 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,229),(1,17114497145),(2,17114521721),(3,1835135),(4,76776124611458373822586920),(5,9408924962210593317009),(6,1148550411231862941),(7,67103352950441137240784937),(8,98531217826241566809964550),(9,100),(10,17593863946245),(11,8322490455),(12,136353669955668),(13,1117024657305632855),(14,1040496),(15,139102516093015),(16,1116962534898450456),(17,77380587534781988810170517),(18,1116976828750938136),(19,983064),(21,15033663613),(22,2040039),(23,14228095063),(25,9408852904616555323432),(26,10469490713),(29,5838544903),(30,17114792148),(32,37783396483982539710865433),(34,1148550411231862937),(35,14429438073),(39,9445881516150320627869),(40,123152885948441),(42,391835709717291030),(43,117106310848599),(45,2039832),(46,3837138962656239230993),(49,66527433515093),(61,1148557009375387861),(73,2039961),(79,327704),(81,68009936233813972640661529),(84,1837537373954220110),(86,7583686688),(90,1148557008301646037),(93,2039910),(98,1013379192907939880),(103,140204713058477),(105,3099179116718851145732),(106,2039848),(107,1026874047126118425),(114,983080),(116,309521583996816496009446498328),(117,14362312789),(127,14295441557),(136,468429893160804397),(138,3763487110844574400551),(143,139102583201876),(157,8456708182),(165,8322211925),(183,4169423575651790823441),(185,596752993067486653897050923153),(251,56630687506439),(289,77380661380305078804193440),(294,17531121683041232512786438),(308,653664985577188064356934426630),(327,3020161041),(377,9408924968811823866001),(381,563012083211083817),(422,2535581006341135234067634657280044),(436,1783494178089844768),(509,60480052568105),(544,47834259382294),(607,9445818456959444689053),(684,3154378774),(733,1080992019110461481),(861,65289853238766847614845029),(891,216055242866692),(900,3252489),(901,3350793),(917,69826571870225),(939,68726725288027),(955,222657145061452),(979,8523849841),(1043,468430992873742368),(1045,3210111805281169276953),(1046,6509895697),(1048,9335174029560744943764),(1113,1153061708313116883),(1146,15053106176229601189969),(1161,3320765255823988736044),(1172,3221463065),(1281,131956697178221),(1287,1148557009375371469),(1300,122406949154115208255578133),(1304,1148557009375445212),(1305,47834259308569),(1333,139103053717710),(1363,139102583955577),(1442,4612194982366664065072),(1463,125351909728297),(1467,69827377897573),(1481,483360),(1495,486445391383175204),(1497,3837386691975785865248),(1498,563003284902903825),(1509,47834460299289),(1511,508966138500735024),(1596,68725651120160),(1600,53327991848980),(1657,15944596504596),(1692,8523751465),(1696,1153058409375604949),(1721,16644243497),(1755,47833453633555),(1766,5838782483),(1767,13503584176538181550119),(1788,30829305680793252013326340),(1797,27112316960),(1865,8389492795),(1882,240189082819664412155060797484),(1920,1153061708514320556)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2752866 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (w 0x840128b770fe1 0x72010c001003a 0x24c010402596ee 0x2401a40218fd2) (w 0xcbc00386b50fa2 0x84423801d0e56 0x2469c801c8013 0x863d3801c8013)) (q (w 0x5c004c83b0012 0x5e000883f004a 0x5c013402981ca 0x20c43728022802f) (w 0x743118d7308c6 0x4a40148001000e 0x944234007802e 0x22003c0070026))) (q (q (w 0x1e0038021005e 0x20ec443807b111d 0x1c09d4009800e 0xe242858a30802f) (w 0x1b640678f0114d6 0x15c00b401d941e 0x640a5813a8043 0x8642280070042)) (q (w 0x244a011c0171089 0x3ad2012c499051e 0x2ed4012852118f2 0x14ec5c988271766) (w 0xda2012c1a30b2a 0x18438587090152 0x209c09a8015004a 0x44c29d81a11766)))) (q (q (q (w 0x210a012c59503ee 0x212441e800d0146 0x932012c007004a 0x33cc4138b930222) (w 0x165429d81971252 0x44c0fb80251002 0x16540318019013e 0x1c01180130042)) (q (w 0x1c4244021908a 0x373422081148047 0xec06984091b6e 0x320409a80151056) (w 0x1f42012c1130342 0xc062803302de 0x9441e8801000e 0x8c00184190042))) (q (q (w 0x28ca001c09f002e 0x1dac17386550022 0x30c01d86f71bf2 0x33cc09a8559002a) (w 0x840898003032e 0x354422809f002e 0x10dc00280088007 0x2600e8860800b)) (q (w 0x14004801d0035 0x1602d8023108e 0xa004c00b0fa1 0x1fa441c8009105a) (w 0x20e4002802b1086 0x210a002c83d0046 0x1fa40118005008a 0x68402a40059072))))) (q (q (q (q (w 0x400180d70226 0xc149805c8013 0x382c5148cf28017 0x20f400480048023) (w 0x20040cb8010802b 0xc09d8113001a 0x1b84121400d800e 0x6c400587d08023)) (q (w 0x2ec2cb81f10022 0x14006884508c6 0x540118843107e 0x1641c80010006) (w 0x1c00c80930fd5 0x1b7c2dd8d40801b 0x460018001005a 0x2b410b803b04d1))) (q (q (w 0x1c2c3db86071b9e 0x2f3c1ef88f50eee 0x280c5a282fb0eae 0xa5431180e9107e) (w 0x20f400b801f108e 0x400380030b4a 0xa00ac027000a 0x20e200bc00116de)) (q (w 0x1aec4234015802a 0x1fa408f80ff08ca 0x11c0028017107e 0x9c0038001002a) (w 0x144002400d801a 0x2a9a00ac003001a 0x444238845016a 0x1400386231092)))) (q (q (q (w 0x10409d4019802a 0x644248011108a 0x1431180150a2e 0x20e40018007001a) (w 0x8a006c419000b 0xd32006c00d007a 0x17e42fb8baf037e 0x171429d81f10af2)) (q (w 0x3a4c0028003002e 0x35c3f440118b8a 0x24c0008003107a 0x3a000c00d086e) (w 0xc36988b3064e 0x3c2f983fa801f 0x4c05d800309fa 0x8c000845d0dbe))) (q (q (w 0x16c0064001801a 0x3c004883c801f 0x3e000883a8013 0x141402784bf02e5) (w 0x1f440db83f505e6 0x9c5e5800b1002 0x2433386e91092 0x3c009859703e2)) (q (w 0xc0038005001a 0x400880ea8007 0xc42180050026 0x6802d1082) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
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
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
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
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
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
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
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
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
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
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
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
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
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
  intro h27 h28 h30 h32 h36 h44 h58 h59 h64 h79 h92 h100 h122 h123 h188
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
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
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2752866 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z3949 u36 36) u100 100),(R u1 Z3 1),(R u1 Z3 1)⟩,Z981,(R u57 Z2067 57),(R Z2827 u53 53)⟩,⟨⟨Z293,Z4151,Z293,Z293⟩,(R u32 Z1187 32),(R u37 Z2291 37),(R u121 Z3137 121)⟩,⟨Z503,(R u21 Z1462 21),Z2416,Z3327⟩,⟨(R u79 Z761 79),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2630,Z3690⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4027,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u92 Z1024 92),(R (R (R Z2141 u44 44) u58 58) u170 170),(R Z2858 u117 117)⟩,⟨Z401,Z1220,Z2340,Z3193⟩,⟨(R u79 Z545 79),(R Z1547 u96 96),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3427⟩,⟨(R u32 Z796 32),(R u101 Z1934 101),Z2660,Z3773⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4107 u36 36) u100 100),(R u1 Z104 1),(R u1 Z104 1)⟩,(R (R Z1102 u30 30) u150 150),(R (R (R Z2194 u44 44) u59 59) u171 171),Z2907⟩,⟨Z459,(R u121 Z1280 121),Z2362,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u92 Z611 92),(R (R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64) u160 160),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3496⟩,⟨Z897,(R u37 Z1973 37),(R Z2699 u100 100),Z3868⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4129,(R Z164 u36 36),(R Z164 u36 36)⟩,(R u21 Z1141 21),Z2259,(R u121 Z2943 121)⟩,⟨Z479,(R u27 Z1358 27),Z2383,Z3298⟩,⟨Z707,(R (R Z1762 u97 97) u100 100),Z2586,Z3635⟩,⟨Z929,Z2026,Z2794,Z3917⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3953,(R u65 Z19 65),(R u65 Z19 65)⟩,Z990,(R u57 Z2080 57),Z2837⟩,⟨⟨Z332,Z4163,Z332,Z332⟩,(R u32 Z1193 32),(R u101 Z2310 101),(R u121 Z3150 121)⟩,⟨Z512,(R u85 Z1487 85),(R u79 Z2421 79),Z3353⟩,⟨(R u79 Z772 79),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R Z2642 u123 123),Z3742⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4038 u36 36) u100 100),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1046 21),Z2154,Z2875⟩,⟨Z405,(R Z1229 u96 96),Z2344,Z3204⟩,⟨Z565,(R u32 (R u27 Z1554 27) 32),Z2478,Z3445⟩,⟨(R u79 Z805 79),(R u101 Z1938 101),Z2675,Z3813⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4113 u36 36) u100 100),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1107 85),Z2205,Z2911⟩,⟨Z465,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z2368,Z3251⟩,⟨(R (R Z642 u5 5) u15 15),(R (R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64) u160 160),Z2548,Z3506⟩,⟨Z903,(R u101 Z1986 101),Z2766,Z3895⟩⟩,⟨⟨⟨Z175,Z4133,Z175,Z175⟩,(R Z1154 u151 151),Z2268,(R u92 Z3096 92)⟩,⟨Z486,(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),Z2390,Z3307⟩,⟨Z718,Z1785,(R Z2592 u122 122),Z3642⟩,⟨(R u27 Z941 27),Z2045,Z2798,(R (R Z3928 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3959,Z35,Z35⟩,(R (R Z1010 u28 28) u148 148),(R u121 Z2100 121),Z2841⟩,⟨⟨(R u79 Z343 79),Z4167,(R u79 Z343 79),(R u79 Z343 79)⟩,(R u32 Z1197 32),(R u101 Z2322 101),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z521,Z1496,(R u79 Z2427 79),Z3412⟩,⟨(R u79 Z776 79),(R u37 Z1908 37),Z2647,Z3749⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4043,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1062 85),(R Z2167 u122 122),(R (R Z2885 u64 64) u184 184)⟩,⟨(R u1 Z420 1),Z1235,Z2348,(R Z3209 u122 122)⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R u32 Z1562 32),Z2484,Z3470⟩,⟨(R u79 Z812 79),Z1958,Z2682,Z3821⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4117,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1111 85),(R Z2220 u123 123),(R u57 Z2926 57)⟩,⟨Z471,(R u92 Z1317 92),Z2372,(R Z3260 u123 123)⟩,⟨(R u79 Z648 79),(R (R Z1734 u33 33) u36 36),Z2560,Z3522⟩,⟨Z920,(R u101 Z1996 101),Z2771,(R (R Z3906 u36 36) u100 100)⟩⟩,⟨⟨⟨Z184,Z4139,Z184,Z184⟩,(R u85 Z1166 85),(R Z2274 u100 100),(R u57 Z3106 57)⟩,⟨Z495,(R u92 Z1440 92),(R Z2406 u15 15),(R Z3316 u96 96)⟩,⟨Z722,Z1809,Z2606,Z3649⟩,⟨(R u27 Z945 27),Z2052,(R Z2804 u117 117),Z3932⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4023,(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R Z1015 u28 28) u148 148),Z2117,Z2851⟩,⟨Z371,Z1205,Z2332,Z3186⟩,⟨(R Z534 u15 15),Z1543,Z2437,Z3418⟩,⟨Z790,(R u37 Z1913 37),Z2652,Z3756⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4103 u36 36) u100 100),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1077 21),Z2181,Z2898⟩,⟨(R u65 Z446 65),(R u57 (R u27 Z1248 27) 57),Z2356,Z3231⟩,⟨(R u92 Z594 92),(R u79 Z1599 79),Z2488,Z3488⟩,⟨Z821,(R u37 Z1969 37),Z2691,Z3825⟩⟩,⟨⟨⟨Z149,Z4123,Z149,Z149⟩,(R u21 Z1130 21),Z2252,(R u121 Z2939 121)⟩,⟨Z475,(R Z1339 u122 122),Z2377,Z3292⟩,⟨Z672,Z1757,(R (R Z2567 u58 58) u178 178),Z3546⟩,⟨Z925,Z2009,Z2790,Z3910⟩⟩,⟨⟨⟨Z284,Z4145,Z284,Z284⟩,(R u85 Z1170 85),(R u37 Z2281 37),(R u57 Z3118 57)⟩,⟨Z499,(R (R u92 (R Z1445 u91 91) 92) u96 96),(R u79 Z2412 79),Z3321⟩,⟨(R u79 Z753 79),(R (R Z1814 u97 97) u100 100),(R (R Z2616 u59 59) u179 179),Z3665⟩,⟨(R Z959 u17 17),(R Z2060 u100 100),Z2813,Z3938⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3950,(R u1 Z5 1),(R u1 Z5 1)⟩,(R (R Z983 u81 81) u91 91),(R u57 Z2070 57),(R Z2829 u53 53)⟩,⟨⟨(R Z296 u69 69),Z4152,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1188,(R Z2299 u173 173),(R u121 Z3138 121)⟩,⟨Z504,(R (R Z1470 u30 30) u157 157),(R u79 Z2417 79),Z3328⟩,⟨(R u79 Z765 79),(R u101 Z1889 101),Z2636,Z3694⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4030,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u92 Z1030 92),(R (R (R Z2143 u44 44) u58 58) u170 170),Z2859⟩,⟨Z402,Z1221,Z2341,Z3198⟩,⟨Z547,(R Z1548 u96 96),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3430⟩,⟨(R u32 Z797 32),(R u101 Z1935 101),Z2662,Z3774⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4110 u36 36) u100 100),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1103 85),(R (R (R Z2195 u44 44) u59 59) u171 171),Z2908⟩,⟨Z460,(R (R Z1282 u81 81) u91 91),Z2365,Z3239⟩,⟨Z613,(R (R (R u32 (R (R Z1629 u28 28) u30 30) 32) u64 64) u160 160),Z2541,Z3500⟩,⟨Z898,(R u37 Z1974 37),Z2753,Z3870⟩⟩,⟨⟨⟨(R Z165 u36 36),Z4130,(R Z165 u36 36),(R Z165 u36 36)⟩,(R u21 Z1142 21),Z2261,(R u121 Z2944 121)⟩,⟨Z480,(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),Z2385,Z3301⟩,⟨Z709,Z1765,(R Z2588 u122 122),Z3637⟩,⟨(R Z930 u81 81),Z2031,Z2795,Z3918⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3954,(R u65 Z21 65),(R u65 Z21 65)⟩,Z995,(R Z2086 u33 33),Z2838⟩,⟨⟨Z333,Z4164,Z333,Z333⟩,Z1194,(R u101 Z2316 101),(R Z3155 u117 117)⟩,⟨(R u27 Z515 27),(R u85 Z1488 85),(R u79 Z2424 79),Z3359⟩,⟨(R u79 Z773 79),Z1905,(R Z2644 u123 123),Z3745⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4039,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1050 21),Z2161,(R (R Z2880 u64 64) u184 184)⟩,⟨(R u1 Z408 1),(R Z1230 u96 96),Z2345,(R Z3205 u122 122)⟩,⟨Z566,(R u32 Z1557 32),Z2479,Z3447⟩,⟨(R u79 Z807 79),(R u101 Z1939 101),Z2677,Z3816⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4114,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1108 85),Z2211,(R u57 Z2923 57)⟩,⟨Z466,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2369,Z3252⟩,⟨(R (R Z644 u5 5) u15 15),Z1712,Z2551,Z3517⟩,⟨(R Z904 u17 17),(R u101 Z1987 101),Z2767,Z3896⟩⟩,⟨⟨⟨Z178,Z4134,Z178,Z178⟩,(R u85 Z1156 85),(R Z2270 u100 100),(R u92 Z3097 92)⟩,⟨Z489,(R u92 Z1434 92),Z2394,(R Z3312 u96 96)⟩,⟨Z719,(R (R Z1787 u33 33) u36 36),(R Z2593 u122 122),Z3644⟩,⟨Z942,Z2046,Z2799,Z3929⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3960,(R u1 Z36 1),(R u1 Z36 1)⟩,(R (R Z1011 u28 28) u148 148),(R u121 Z2102 121),Z2842⟩,⟨(R u79 Z344 79),(R u32 Z1199 32),Z2325,(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R u27 Z522 27),Z1532,(R u79 Z2428 79),Z3413⟩,⟨Z777,(R u37 Z1910 37),Z2648,Z3752⟩⟩,⟨⟨⟨Z87,Z4046,Z87,Z87⟩,(R u85 Z1066 85),(R Z2168 u122 122),Z2887⟩,⟨(R Z429 u137 137),(R u57 (R u27 Z1239 27) 57),Z2351,(R Z3210 u122 122)⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u27 Z1566 27),Z2485,Z3471⟩,⟨Z814,(R u37 Z1959 37),Z2684,Z3822⟩⟩,⟨⟨⟨Z139,Z4120,Z139,Z139⟩,(R u85 Z1112 85),(R Z2221 u123 123),(R u57 Z2927 57)⟩,⟨Z472,(R u92 Z1325 92),Z2373,(R Z3262 u123 123)⟩,⟨(R u79 Z656 79),(R (R Z1735 u33 33) u36 36),(R (R Z2562 u58 58) u178 178),Z3524⟩,⟨Z922,(R u101 Z1997 101),(R Z2776 u53 53),Z3907⟩⟩,⟨⟨⟨(R Z191 u100 100),Z4140,(R Z191 u100 100),(R Z191 u100 100)⟩,(R u85 Z1167 85),(R Z2275 u100 100),(R u57 Z3111 57)⟩,⟨Z496,(R (R u92 (R Z1441 u91 91) 92) u96 96),(R Z2408 u15 15),Z3317⟩,⟨Z723,Z1810,Z2610,Z3651⟩,⟨Z946,Z2053,Z2806,Z3933⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4024,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u92 Z1017 92),Z2135,Z2852⟩,⟨Z372,Z1214,Z2333,Z3187⟩,⟨(R u79 Z539 79),Z1544,Z2439,Z3420⟩,⟨(R u32 Z791 32),(R u37 Z1914 37),Z2654,Z3757⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4104 u36 36) u100 100),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1080 21),Z2188,Z2899⟩,⟨(R u65 Z449 65),(R u57 (R u27 Z1251 27) 57),Z2358,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u92 Z597 92),(R (R Z1601 u91 91) u96 96),(R u57 Z2490 57),Z3489⟩,⟨Z883,(R u37 Z1970 37),(R Z2696 u100 100),Z3854⟩⟩,⟨⟨⟨Z155,Z4124,Z155,Z155⟩,(R u21 Z1131 21),Z2253,(R u121 Z2940 121)⟩,⟨Z476,(R u27 Z1352 27),Z2379,Z3293⟩,⟨Z684,Z1758,Z2579,Z3613⟩,⟨Z926,Z2011,Z2791,Z3911⟩⟩,⟨⟨⟨Z285,Z4146,Z285,Z285⟩,(R u85 Z1171 85),(R u37 Z2284 37),(R u57 Z3124 57)⟩,⟨Z500,(R (R u92 Z1446 92) u96 96),Z2413,Z3322⟩,⟨(R u79 Z754 79),(R u37 Z1873 37),(R (R Z2618 u59 59) u179 179),Z3666⟩,⟨Z968,(R Z2062 u100 100),Z2814,Z3939⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3951,(R u1 Z9 1),(R u1 Z9 1)⟩,(R (R Z988 u81 81) u91 91),(R u57 Z2074 57),(R Z2830 u53 53)⟩,⟨⟨(R Z298 u69 69),Z4153,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u32 Z1190 32),(R u101 Z2304 101),(R u121 Z3143 121)⟩,⟨Z505,(R u85 Z1475 85),(R u79 Z2418 79),Z3351⟩,⟨(R u79 Z767 79),(R u101 Z1891 101),Z2639,Z3696⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4032,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u92 Z1035 92),Z2148,Z2863⟩,⟨Z403,Z1224,Z2342,Z3199⟩,⟨(R u79 Z551 79),(R Z1550 u96 96),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3441⟩,⟨(R Z799 u15 15),(R u101 Z1936 101),Z2665,Z3810⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4111 u36 36) u100 100),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1104 85),Z2198,Z2909⟩,⟨Z462,Z1288,Z2366,Z3245⟩,⟨(R (R Z639 u5 5) u15 15),(R (R (R u32 (R Z1630 u30 30) 32) u64 64) u160 160),Z2544,Z3501⟩,⟨Z899,(R Z1983 u167 167),Z2764,Z3871⟩⟩,⟨⟨⟨Z172,Z4131,Z172,Z172⟩,(R u21 Z1143 21),Z2262,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨Z481,(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),Z2387,Z3302⟩,⟨Z712,Z1782,(R Z2589 u122 122),Z3639⟩,⟨(R Z932 u81 81),(R Z2033 u36 36),Z2796,Z3922⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3957,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1001,(R u121 Z2093 121),Z2839⟩,⟨⟨(R u79 Z334 79),Z4165,(R u79 Z334 79),(R u79 Z334 79)⟩,Z1195,(R u101 Z2317 101),Z3158⟩,⟨Z516,(R u85 Z1490 85),Z2425,Z3375⟩,⟨(R u79 Z774 79),(R u37 Z1906 37),(R Z2645 u123 123),Z3746⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4041,(R u65 Z69 65),(R u65 Z69 65)⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R Z2164 u122 122),(R (R Z2881 u64 64) u184 184)⟩,⟨(R u1 Z414 1),(R Z1233 u96 96),Z2346,(R Z3206 u122 122)⟩,⟨Z567,(R u32 (R u27 Z1558 27) 32),Z2482,Z3449⟩,⟨(R u79 Z808 79),(R u101 Z1941 101),Z2678,Z3817⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4115,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1109 85),(R Z2217 u123 123),(R u57 Z2924 57)⟩,⟨Z469,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z2370,(R Z3258 u123 123)⟩,⟨(R u79 Z645 79),Z1729,Z2553,Z3519⟩,⟨(R Z906 u17 17),(R u101 Z1988 101),Z2768,Z3900⟩⟩,⟨⟨⟨Z179,Z4137,Z179,Z179⟩,(R u85 Z1157 85),(R Z2271 u100 100),(R (R Z3099 u122 122) u123 123)⟩,⟨Z491,(R u92 Z1435 92),Z2399,(R Z3314 u96 96)⟩,⟨Z720,(R (R Z1788 u33 33) u36 36),Z2594,Z3645⟩,⟨Z943,Z2047,(R Z2802 u117 117),Z3930⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4017,(R u1 Z37 1),(R u1 Z37 1)⟩,(R (R Z1013 u28 28) u148 148),(R u121 Z2106 121),Z2849⟩,⟨(R u79 Z346 79),(R u32 Z1200 32),Z2329,(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R u27 Z528 27),Z1533,Z2429,Z3415⟩,⟨Z788,(R u37 Z1911 37),Z2649,Z3754⟩⟩,⟨⟨⟨Z88,Z4048,Z88,Z88⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R Z2169 u122 122),Z2888⟩,⟨(R u65 Z434 65),(R u57 Z1242 57),Z2353,Z3211⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u27 Z1571 27),Z2486,Z3472⟩,⟨Z816,(R u37 Z1960 37),Z2686,Z3823⟩⟩,⟨⟨⟨Z141,Z4121,Z141,Z141⟩,Z1128,(R Z2222 u123 123),(R u57 Z2928 57)⟩,⟨Z473,(R u92 Z1326 92),Z2374,(R Z3263 u123 123)⟩,⟨(R Z669 u69 69),Z1755,(R (R Z2563 u58 58) u178 178),Z3525⟩,⟨Z923,(R u101 Z1998 101),(R Z2777 u53 53),Z3908⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4141,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u85 Z1168 85),Z2276,(R u57 Z3112 57)⟩,⟨Z497,(R (R u92 (R Z1442 u91 91) 92) u96 96),Z2409,Z3318⟩,⟨(R u79 Z751 79),Z1811,Z2613,Z3661⟩,⟨(R u27 Z954 27),Z2057,Z2811,Z3936⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4025,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u92 Z1020 92),(R (R (R Z2138 u44 44) u58 58) u170 170),(R Z2855 u117 117)⟩,⟨(R Z376 u136 136),Z1215,Z2335,Z3188⟩,⟨Z542,Z1545,Z2444,Z3424⟩,⟨(R u32 Z793 32),(R u101 Z1932 101),Z2656,Z3767⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4105 u36 36) u100 100),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1082 21),(R (R (R Z2191 u44 44) u59 59) u171 171),Z2900⟩,⟨(R u65 Z450 65),(R u121 Z1268 121),Z2359,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u92 Z599 92),(R u32 Z1614 32),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3491⟩,⟨Z894,(R u37 Z1971 37),(R Z2697 u100 100),Z3866⟩⟩,⟨⟨⟨Z158,Z4125,Z158,Z158⟩,(R u21 Z1133 21),Z2255,(R u121 Z2941 121)⟩,⟨Z477,(R u27 Z1353 27),Z2380,Z3295⟩,⟨(R (R Z692 u30 30) u142 142),(R (R Z1760 u97 97) u100 100),Z2580,Z3632⟩,⟨Z927,Z2019,Z2792,Z3914⟩⟩,⟨⟨⟨Z287,Z4147,Z287,Z287⟩,Z1180,(R u37 Z2287 37),(R Z3129 u53 53)⟩,⟨Z501,(R u21 Z1458 21),Z2414,Z3323⟩,⟨(R u79 Z755 79),(R u37 Z1875 37),(R (R Z2619 u59 59) u179 179),Z3668⟩,⟨Z969,(R Z2063 u100 100),Z2823,Z3943⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3952,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,Z989,(R u57 Z2076 57),(R Z2832 u53 53)⟩,⟨⟨(R u79 Z331 79),Z4162,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u32 Z1191 32),(R u101 Z2307 101),(R u121 Z3144 121)⟩,⟨Z506,(R u85 Z1481 85),Z2420,Z3352⟩,⟨(R u79 Z771 79),(R u101 Z1895 101),(R Z2641 u123 123),Z3697⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4033,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1038,Z2152,Z2869⟩,⟨Z404,Z1227,Z2343,Z3200⟩,⟨(R u79 Z556 79),Z1553,Z2472,Z3443⟩,⟨(R u79 Z804 79),(R u101 Z1937 101),Z2674,Z3811⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4112 u36 36) u100 100),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1106 85),Z2201,Z2910⟩,⟨Z463,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z2367,Z3246⟩,⟨(R (R Z640 u5 5) u15 15),(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),Z2547,Z3505⟩,⟨Z901,(R u101 Z1985 101),Z2765,Z3872⟩⟩,⟨⟨⟨Z173,Z4132,Z173,Z173⟩,(R u21 Z1144 21),Z2265,Z3052⟩,⟨Z484,(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),Z2388,Z3304⟩,⟨Z713,Z1784,(R Z2591 u122 122),Z3641⟩,⟨Z936,(R Z2034 u36 36),Z2797,Z3923⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3958,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,Z1002,(R u121 Z2096 121),Z2840⟩,⟨⟨(R u79 Z335 79),Z4166,(R u79 Z335 79),(R u79 Z335 79)⟩,(R u32 Z1196 32),(R u101 Z2320 101),Z3166⟩,⟨(R u27 Z520 27),(R u85 Z1493 85),(R u79 Z2426 79),Z3378⟩,⟨(R u79 Z775 79),(R u37 Z1907 37),(R Z2646 u123 123),Z3747⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4042,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1060 85),(R Z2166 u122 122),(R (R Z2884 u64 64) u184 184)⟩,⟨(R u1 Z417 1),(R Z1234 u96 96),Z2347,(R Z3207 u122 122)⟩,⟨Z576,(R u32 (R u27 Z1560 27) 32),Z2483,Z3469⟩,⟨(R u79 Z810 79),Z1957,Z2680,Z3820⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4116,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1110 85),(R Z2219 u123 123),(R u57 Z2925 57)⟩,⟨Z470,(R u92 Z1316 92),Z2371,(R Z3259 u123 123)⟩,⟨(R u79 Z647 79),Z1732,Z2557,Z3521⟩,⟨(R Z908 u17 17),(R u101 Z1995 101),Z2770,Z3901⟩⟩,⟨⟨⟨Z181,Z4138,Z181,Z181⟩,(R u85 Z1159 85),(R Z2273 u100 100),Z3105⟩,⟨Z492,(R u92 Z1436 92),(R Z2404 u15 15),(R Z3315 u96 96)⟩,⟨Z721,Z1808,Z2604,Z3647⟩,⟨(R u27 Z944 27),Z2051,(R Z2803 u117 117),Z3931⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z4022 u36 36) u100 100),(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R Z1014 u28 28) u148 148),(R Z2112 u97 97),Z2850⟩,⟨(R Z349 u69 69),(R u32 Z1202 32),Z2330,(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R u27 Z532 27),Z1536,Z2435,Z3417⟩,⟨(R u32 Z789 32),(R u37 Z1912 37),Z2651,Z3755⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4049,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1076,Z2170,Z2897⟩,⟨(R u65 Z440 65),(R u57 Z1245 57),Z2354,Z3227⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u79 Z1595 79),Z2487,Z3473⟩,⟨Z818,(R u37 Z1961 37),Z2688,Z3824⟩⟩,⟨⟨⟨Z146,Z4122,Z146,Z146⟩,Z1129,Z2250,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨Z474,(R u92 Z1328 92),Z2375,Z3291⟩,⟨Z671,Z1756,(R (R Z2565 u58 58) u178 178),Z3545⟩,⟨Z924,(R u101 Z2000 101),(R Z2778 u53 53),Z3909⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4144,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u85 Z1169 85),(R u37 Z2278 37),(R u57 Z3117 57)⟩,⟨Z498,(R (R u92 (R Z1443 u91 91) 92) u96 96),Z2411,Z3319⟩,⟨(R u79 Z752 79),(R (R Z1813 u97 97) u100 100),(R (R Z2615 u59 59) u179 179),Z3663⟩,⟨(R u27 Z956 27),(R Z2058 u100 100),Z2812,Z3937⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4026,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u92 Z1023 92),(R (R (R Z2140 u44 44) u58 58) u170 170),(R Z2856 u117 117)⟩,⟨Z400,Z1218,Z2336,Z3192⟩,⟨(R u79 Z543 79),Z1546,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3425⟩,⟨(R u32 Z794 32),(R u101 Z1933 101),Z2658,Z3769⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4106 u36 36) u100 100),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1083 21),(R (R (R Z2193 u44 44) u59 59) u171 171),Z2906⟩,⟨Z455,(R u121 Z1271 121),Z2361,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u92 Z603 92),(R (R u32 (R (R Z1627 u28 28) u30 30) 32) u160 160),(R u121 Z2516 121),Z3495⟩,⟨Z896,(R u37 Z1972 37),(R Z2698 u100 100),Z3867⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4126,(R Z163 u36 36),(R Z163 u36 36)⟩,(R u21 Z1140 21),Z2256,(R u121 Z2942 121)⟩,⟨Z478,(R u27 Z1355 27),Z2382,Z3296⟩,⟨(R (R Z695 u30 30) u142 142),(R (R Z1761 u97 97) u100 100),Z2583,Z3633⟩,⟨Z928,Z2025,Z2793,Z3916⟩⟩,⟨⟨⟨Z288,Z4150,Z288,Z288⟩,Z1182,(R u37 Z2290 37),(R u121 Z3132 121)⟩,⟨Z502,(R u21 Z1461 21),(R u79 Z2415 79),Z3325⟩,⟨(R u79 Z756 79),(R u37 Z1879 37),Z2626,Z3670⟩,⟨Z972,Z2064,Z2824,Z3944⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
