import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1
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
private def s2713198 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 1564735) (lf 3522869) (lf 141838207991812)) (node (lf 5838659603) (lf 14966972615) (lf 126454307012636) (lf 5838659603)) (node (lf 12148056197) (lf 1585320401457250336) (lf 12148056197) (lf 12148056197)) (node (lf 12953460909) (lf 17181909236) (lf 12953460909) (lf 12953460909))) (node (node (lf 9597689991) (lf 140200551866551) (lf 3359063) (lf 9597689991)) (node (lf 88520954929289) (lf 1540282755446358086) (lf 136352327729216) (lf 88520954929289)) (node (lf 127005338427527) (lf 843877) (lf 127005338427527) (lf 127005338427527)) (node (lf 12282388627) (lf 1720444884832075870) (lf 12282388627) (lf 12282388627))) (node (node (lf 113261375774854) (lf 1153027620231151792) (lf 3424633) (lf 113261375774854)) (node (lf 10551960982613844508686) (lf 123159866687640) (lf 136354743648356) (lf 10551960982613844508686)) (node (lf 4094009381) (lf 16040911023) (lf 4094009381) (lf 4094009381)) (node (lf 1396146124410372118) (lf 3162371) (lf 1396146124410372118) (lf 1396146124410372118))) (node (node (lf 29139004465157) (lf 14631420108) (lf 1179664) (lf 29139004465157)) (node (lf 53330676293649) (lf 69825498701903) (lf 53330676293649) (lf 53330676293649)) (node (lf 7449468967) (lf 2056437) (lf 7449468967) (lf 7449468967)) (node (lf 4094124085) (lf 3424537) (lf 4094124085) (lf 4094124085)))) (node (node (node (lf 9798992004) (lf 4362592311) (lf 3522871) (lf 9798992004)) (node (lf 100615582834835) (lf 6510223439) (lf 105565330604086) (lf 100615582834835)) (node (lf 125906229436549) (lf 1859683) (lf 125906229436549) (lf 125906229436549)) (node (lf 1581233) (lf 1040507) (lf 1581233) (lf 1581233))) (node (node (lf 13355901063) (lf 1144019871287656622) (lf 3375457) (lf 13355901063)) (node (lf 119307817394325) (lf 122610110881991) (lf 1884262) (lf 119307817394325)) (node (lf 11812520100) (lf 7315693645) (lf 11812520100) (lf 11812520100)) (node (lf 1387137825643986964) (lf 141304358887615) (lf 1387137825643986964) (lf 1387137825643986964))) (node (node (lf 7674638256168252833928) (lf 13691822212) (lf 3219847) (lf 7674638256168252833928)) (node (lf 2214830097) (lf 1810525) (lf 139654620758136) (lf 2214830097)) (node (lf 12685025453) (lf 16040960177) (lf 12685025453) (lf 12685025453)) (node (lf 104465887019174) (lf 3252619) (lf 104465887019174) (lf 104465887019174))) (node (node (lf 99516339626131) (lf 15906513101) (lf 105563317338136) (lf 99516339626131)) (node (lf 123708011454621) (lf 8523604047) (lf 123708011454621) (lf 123708011454621)) (node (lf 12819226791) (lf 2056419) (lf 12819226791) (lf 12819226791)) (node (lf 4362575917) (lf 3522847) (lf 4362575917) (lf 4362575917)))) (node (node (node (lf 10000343173) (lf 69823216672815) (lf 3440961) (lf 10000343173)) (node (lf 118209782161559) (lf 15101206735) (lf 125356540198966) (lf 118209782161559)) (node (lf 1324114368627269638) (lf 1099004218327990436) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 3959857203) (lf 8523833403) (lf 3959857203) (lf 3959857203))) (node (node (lf 1677795335) (lf 1441187619047702576) (lf 3309933) (lf 1677795335)) (node (lf 972861642219094152) (lf 972895731106496662) (lf 125358687682646) (lf 972861642219094152)) (node (lf 385069) (lf 15906480301) (lf 385069) (lf 385069)) (node (lf 1098981675319574692) (lf 17249067257) (lf 1098981675319574692) (lf 1098981675319574692))) (node (node (lf 14161191059) (lf 56630687948871) (lf 3441021) (lf 14161191059)) (node (lf 6509830169) (lf 6510321693) (lf 6509830169) (lf 6509830169)) (node (lf 15906218149) (lf 130857723101360) (lf 15906218149) (lf 15906218149)) (node (lf 4228358203) (lf 3416479) (lf 4228358203) (lf 4228358203))) (node (node (lf 99516339626117) (lf 6376005711) (lf 126454038577176) (lf 99516339626117)) (node (lf 123708011454609) (lf 140202833862871) (lf 123708011454609) (lf 123708011454609)) (node (lf 16040452239) (lf 1728691) (lf 16040452239) (lf 16040452239)) (node (lf 106115557187765) (lf 3309863) (lf 106115557187765) (lf 106115557187765)))) (node (node (node (lf 2617319431) (lf 140200686117051) (lf 3244363) (lf 2617319431)) (node (lf 1261025489527685140) (lf 5839151123) (lf 117660629778496) (lf 1261025489527685140)) (node (lf 12282290311) (lf 130857387704486) (lf 12282290311) (lf 12282290311)) (node (lf 12282405043) (lf 208915397443644) (lf 12282405043) (lf 12282405043))) (node (node (lf 10268778629) (lf 106115691421857) (lf 3424627) (lf 10268778629)) (node (lf 102814874558611) (lf 123709622509721) (lf 126458870415456) (lf 102814874558611)) (node (lf 12483674284) (lf 69826438291503) (lf 12483674284) (lf 12483674284)) (node (lf 1098981675319459988) (lf 17249018081) (lf 1098981675319459988) (lf 1098981675319459988))) (node (node (lf 29138736029715) (lf 117661570228358) (lf 3441023) (lf 29138736029715)) (node (lf 18143888220177) (lf 69825498701915) (lf 18143888220177) (lf 18143888220177)) (node (lf 4228259887) (lf 1007699) (lf 4228259887) (lf 4228259887)) (node (lf 16845889723) (lf 3383707) (lf 16845889723) (lf 16845889723))) (node (node (lf 5838675991) (lf 7449862223) (lf 1277980) (lf 5838675991)) (node (lf 1315106069726666756) (lf 1843297) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 11879702673) (lf 16443547829) (lf 11879702673) (lf 11879702673)) (node (lf 106115557138589) (lf 3326251) (lf 106115557138589) (lf 106115557138589))))) (node (node (node (node (lf 1106053) (lf 35738356244535) (lf 3359031) (lf 1106053)) (node (lf 5838659591) (lf 16040714439) (lf 136349911810076) (lf 5838659591)) (node (lf 15369412773) (lf 1585320401323032608) (lf 15369412773) (lf 15369412773)) (node (lf 1450157) (lf 140754200461528) (lf 1450157) (lf 1450157))) (node (node (lf 10134560903) (lf 140200551833775) (lf 3424599) (lf 10134560903)) (node (lf 119307817394327) (lf 1540282755446358038) (lf 1753174) (lf 119307817394327)) (node (lf 127005875298439) (lf 991335) (lf 127005875298439) (lf 127005875298439)) (node (lf 1482805) (lf 1720444884832075838) (lf 1482805) (lf 1482805))) (node (node (lf 6493974569610265067656) (lf 1153027620231151776) (lf 3449251) (lf 6493974569610265067656)) (node (lf 10551960982613844475918) (lf 6376104027) (lf 139653278580836) (lf 10551960982613844475918)) (node (lf 7315234853) (lf 17114718415) (lf 7315234853) (lf 7315234853)) (node (lf 1396149973036613654) (lf 3187075) (lf 1396149973036613654) (lf 1396149973036613654))) (node (node (lf 10182728842672787832836) (lf 6241787981) (lf 123154966773776) (lf 10182728842672787832836)) (node (lf 88521223381137) (lf 8523620447) (lf 88521223381137) (lf 88521223381137)) (node (lf 7449600047) (lf 2007267) (lf 7449600047) (lf 7449600047)) (node (lf 35738221977645) (lf 3490073) (lf 35738221977645) (lf 35738221977645)))) (node (node (node (lf 1089541) (lf 69823350956087) (lf 3350935) (lf 1089541)) (node (lf 118207768879251) (lf 53331750412305) (lf 1490998) (lf 118207768879251)) (node (lf 1026919682631049348) (lf 15504023779) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 1450129) (lf 1007707) (lf 1450129) (lf 1450129))) (node (node (lf 13356032135) (lf 1144019321196298414) (lf 3408225) (lf 13356032135)) (node (lf 119307817394313) (lf 119311441649815) (lf 2031736) (lf 119307817394313)) (node (lf 11141415048) (lf 1639370194458083372) (lf 11141415048) (lf 11141415048)) (node (lf 1387141674136010772) (lf 1153061709118554334) (lf 1387141674136010772) (lf 1387141674136010772))) (node (node (lf 1543675923) (lf 1630279) (lf 3375485) (lf 1543675923)) (node (lf 4362346525) (lf 6510321755) (lf 4362346525) (lf 4362346525)) (node (lf 15906250925) (lf 17248936113) (lf 15906250925) (lf 15906250925)) (node (lf 104465887019158) (lf 3293443) (lf 104465887019158) (lf 104465887019158))) (node (node (lf 86321931657349) (lf 15906480325) (lf 1245208) (lf 86321931657349)) (node (lf 106113677861009) (lf 123710025195735) (lf 106113677861009) (lf 106113677861009)) (node (lf 11745419407) (lf 2056403) (lf 11745419407) (lf 11745419407)) (node (lf 4362575901) (lf 3178789) (lf 4362575901) (lf 4362575901)))) (node (node (node (lf 11074084997) (lf 8523341879) (lf 3522881) (lf 11074084997)) (node (lf 118209782145171) (lf 15101206733) (lf 136351656640566) (lf 118209782145171)) (node (lf 12282355879) (lf 1892455) (lf 12282355879) (lf 12282355879)) (node (lf 3557187603) (lf 17114816731) (lf 3557187603) (lf 3557187603))) (node (node (lf 1677795333) (lf 1441187619047702560) (lf 3211631) (lf 1677795333)) (node (lf 972865490711134344) (lf 999917878962077846) (lf 126458199326806) (lf 972865490711134344)) (node (lf 163831125229612) (lf 130307430383788) (lf 163831125229612) (lf 163831125229612)) (node (lf 1098981675319574676) (lf 141304358969537) (lf 1098981675319574676) (lf 1098981675319574676))) (node (node (lf 14161207443) (lf 127008023109831) (lf 3506557) (lf 14161207443)) (node (lf 4362346513) (lf 6241755165) (lf 4362346513) (lf 4362346513)) (node (lf 12684992653) (lf 1153052362329948336) (lf 12684992653) (lf 12684992653)) (node (lf 12819341499) (lf 3449251) (lf 12819341499) (lf 12819341499))) (node (node (lf 1237015) (lf 7449747535) (lf 136349643374616) (lf 1237015)) (node (lf 1351717) (lf 140202699612375) (lf 1351717) (lf 1351717)) (node (lf 1450033) (lf 1126034062429536434) (lf 1450033) (lf 1450033)) (node (lf 106115557187741) (lf 3195179) (lf 106115557187741) (lf 106115557187741)))) (node (node (node (lf 4764803079) (lf 106115691372719) (lf 3293515) (lf 4764803079)) (node (lf 1261021641035644936) (lf 14698602707) (lf 123158187999296) (lf 1261021641035644936)) (node (lf 15503646887) (lf 127008761233574) (lf 15503646887) (lf 15503646887)) (node (lf 12550840499) (lf 208915397312572) (lf 12550840499) (lf 12550840499))) (node (node (lf 10268844169) (lf 106115557105825) (lf 3252619) (lf 10268844169)) (node (lf 119857237680274) (lf 136903762043033) (lf 136354475212896) (lf 119857237680274)) (node (lf 3288703013) (lf 1648378493358686254) (lf 3288703013) (lf 3288703013)) (node (lf 1499191) (lf 17249018049) (lf 1499191) (lf 1499191))) (node (node (lf 29139004465171) (lf 126457663250566) (lf 3506559) (lf 29139004465171)) (node (lf 35736342732817) (lf 53332690001999) (lf 35736342732817) (lf 35736342732817)) (node (lf 3288719375) (lf 1007667) (lf 3288719375) (lf 3288719375)) (node (lf 9224227824150620029082) (lf 3178773) (lf 9224227824150620029082) (lf 9224227824150620029082))) (node (node (lf 30238247673863) (lf 7449731087) (lf 117658213859356) (lf 30238247673863)) (node (lf 12148121765) (lf 53332690051105) (lf 12148121765) (lf 12148121765)) (node (lf 1450159) (lf 2039929) (lf 1450159) (lf 1450159)) (node (lf 106115557073053) (lf 3211569) (lf 106115557073053) (lf 106115557073053))))) (node (node (node (node (lf 1204357) (lf 69823350956091) (lf 3424567) (lf 1204357)) (node (lf 5838921751) (lf 16040714383) (lf 139648446742556) (lf 5838921751)) (node (lf 15369281669) (lf 123709622460577) (lf 15369281669) (lf 15369281669)) (node (lf 106114751766673) (lf 16712106200) (lf 106114751766673) (lf 106114751766673))) (node (node (lf 11208302727) (lf 1144019871287689398) (lf 3490135) (lf 11208302727)) (node (lf 119307280507017) (lf 1540278906820018198) (lf 1835104) (lf 119307280507017)) (node (lf 1035927981531652230) (lf 991333) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1387141674136125476) (lf 1720444884831944766) (lf 1387141674136125476) (lf 1387141674136125476))) (node (node (lf 7674638247921714299016) (lf 1153027620231053472) (lf 3506553) (lf 7674638247921714299016)) (node (lf 1318945) (lf 14967070931) (lf 136354877866086) (lf 1318945)) (node (lf 7315365933) (lf 140203773452495) (lf 7315365933) (lf 7315365933)) (node (lf 11437260579116744491030) (lf 3195139) (lf 11437260579116744491030) (lf 11437260579116744491030))) (node (node (lf 86321931657363) (lf 7315529805) (lf 126453501706256) (lf 86321931657363)) (node (lf 106113677893785) (lf 69825364418639) (lf 106113677893785) (lf 106113677893785)) (node (lf 11879702695) (lf 2007251) (lf 11879702695) (lf 11879702695)) (node (lf 35738221977629) (lf 3522841) (lf 35738221977629) (lf 35738221977629)))) (node (node (node (lf 1409359877) (lf 8523358271) (lf 3375425) (lf 1409359877)) (node (lf 100615582834823) (lf 6510223437) (lf 117659958689846) (lf 100615582834823)) (node (lf 1368103) (lf 1876069) (lf 1368103) (lf 1368103)) (node (lf 12953460881) (lf 1007675) (lf 12953460881) (lf 12953460881))) (node (node (lf 7305658333200028598407) (lf 1581121) (lf 3490145) (lf 7305658333200028598407)) (node (lf 720660063086346376) (lf 999917878962176198) (lf 2080894) (lf 720660063086346376)) (node (lf 11812520072) (lf 15906676941) (lf 11812520072) (lf 11812520072)) (node (lf 103915996881045) (lf 1153061709118554302) (lf 103915996881045) (lf 103915996881045))) (node (node (lf 1812127763) (lf 6912925767) (lf 3391869) (lf 1812127763)) (node (lf 6509830173) (lf 6241869853) (lf 6509830173) (lf 6509830173)) (node (lf 12684992677) (lf 140753462198480) (lf 12684992677) (lf 12684992677)) (node (lf 100617260679318) (lf 3326211) (lf 100617260679318) (lf 100617260679318))) (node (node (lf 99516339658901) (lf 1695823) (lf 123155503644696) (lf 99516339658901)) (node (lf 123705863905425) (lf 140202833862875) (lf 123705863905425) (lf 123705863905425)) (node (lf 16040452263) (lf 1859795) (lf 16040452263) (lf 16040452263)) (node (lf 4094074925) (lf 3195173) (lf 4094074925) (lf 4094074925)))) (node (node (node (lf 13221568645) (lf 8523341871) (lf 3547567) (lf 13221568645)) (node (lf 118209782145159) (lf 15101206673) (lf 139650191573046) (lf 118209782145159)) (node (lf 11745419399) (lf 131407143297191) (lf 11745419399) (lf 11745419399)) (node (lf 3959873587) (lf 17114816699) (lf 3959873587) (lf 3959873587))) (node (node (lf 1677860873) (lf 1441187619047604256) (lf 3244399) (lf 1677860873)) (node (lf 972865490711117960) (lf 999917328870719638) (lf 139652339056726) (lf 972865490711117960)) (node (lf 1433773) (lf 1957999) (lf 1433773) (lf 1433773)) (node (lf 1098977826827436180) (lf 17249067233) (lf 1098977826827436180) (lf 1098977826827436180))) (node (node (lf 7748434236364146507923) (lf 118211393151111) (lf 3359103) (lf 7748434236364146507923)) (node (lf 6509830161) (lf 1826911) (lf 6509830161) (lf 6509830161)) (node (lf 15906349229) (lf 140753461969072) (lf 15906349229) (lf 15906349229)) (node (lf 16845873339) (lf 3514795) (lf 16845873339) (lf 16845873339))) (node (node (lf 30238247673875) (lf 7449731143) (lf 139648178307096) (lf 30238247673875)) (node (lf 55528894341157) (lf 140202699579599) (lf 55528894341157) (lf 55528894341157)) (node (lf 1369121227842879504) (lf 16712114405) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 103916399665309) (lf 3244331) (lf 103916399665309) (lf 103916399665309)))) (node (node (node (lf 2617434119) (lf 140200686117047) (lf 3342667) (lf 2617434119)) (node (lf 1261025489527685128) (lf 14430134419) (lf 125357211287616) (lf 1261025489527685128)) (node (lf 15503515783) (lf 130857387475110) (lf 15503515783) (lf 15503515783)) (node (lf 12148170899) (lf 208914457788476) (lf 12148170899) (lf 12148170899))) (node (node (lf 684626317392527492) (lf 141300197728417) (lf 3375481) (lf 684626317392527492)) (node (lf 119859250954395) (lf 136904298930329) (lf 139653010145376) (lf 119859250954395)) (node (lf 4094042157) (lf 17114718439) (lf 4094042157) (lf 4094042157)) (node (lf 1396149973036711974) (lf 141303956119745) (lf 1396149973036711974) (lf 1396149973036711974))) (node (node (lf 29139004497941) (lf 181425459019852) (lf 3539327) (lf 29139004497941)) (node (lf 53330676293661) (lf 69825498701911) (lf 53330676293661) (lf 53330676293661)) (node (lf 7449485359) (lf 679987) (lf 7449485359) (lf 7449485359)) (node (lf 1548349) (lf 3375385) (lf 1548349) (lf 1548349))) (node (node (lf 47830433718279) (lf 100949364644900102929432590) (lf 123155772080156) (lf 47830433718279)) (node (lf 11611185285) (lf 1585320401457348688) (lf 11611185285) (lf 11611185285)) (node (lf 106114751783057) (lf 3080313) (lf 106114751783057) (lf 106114751783057)) (node (lf 103915996946589) (lf 3375413) (lf 103915996946589) (lf 103915996946589))))) (node (node (node (node (lf 1204359) (lf 35738356211759) (lf 3506487) (lf 1204359)) (node (lf 47832446984199) (lf 1712209) (lf 1474612) (lf 47832446984199)) (node (lf 125906229502117) (lf 9445746397716005191840) (lf 125906229502117) (lf 125906229502117)) (node (lf 12953460909) (lf 17181909208) (lf 12953460909) (lf 12953460909))) (node (node (lf 13355786375) (lf 1144019871287689390) (lf 3318163) (lf 13355786375)) (node (lf 88520954912905) (lf 1540282755446259734) (lf 1867876) (lf 88520954912905)) (node (lf 96768164659336) (lf 1941613) (lf 96768164659336) (lf 96768164659336)) (node (lf 1387141674136125460) (lf 1720444884026638398) (lf 1387141674136125460) (lf 1387141674136125460))) (node (node (lf 7674638256168252850316) (lf 1153027620096835744) (lf 3539321) (lf 7674638256168252850316)) (node (lf 2214830105) (lf 14967070875) (lf 139653412798566) (lf 2214830105)) (node (lf 11879686309) (lf 140203773452463) (lf 11879686309) (lf 11879686309)) (node (lf 105015642841255) (lf 3227907) (lf 105015642841255) (lf 105015642841255))) (node (node (lf 99516071190675) (lf 7315628109) (lf 100065759117336) (lf 99516071190675)) (node (lf 123705863938201) (lf 8523604055) (lf 123705863938201) (lf 123705863938201)) (node (lf 12819243183) (lf 2007219) (lf 12819243183) (lf 12819243183)) (node (lf 4362575925) (lf 3326235) (lf 4362575925) (lf 4362575925)))) (node (node (node (lf 2483200005) (lf 8523341883) (lf 3408193) (lf 2483200005)) (node (lf 118207768879239) (lf 6510223377) (lf 123157516910646) (lf 118207768879239)) (node (lf 56628540137479) (lf 1099008066820260004) (lf 56628540137479) (lf 56628540137479)) (node (lf 3691421747) (lf 8523833435) (lf 3691421747) (lf 3691421747))) (node (node (lf 1122313) (lf 11806208975238779502624) (lf 3514795) (lf 1122313)) (node (lf 972865490711134356) (lf 999917878962176150) (lf 123159664394326) (lf 972865490711134356)) (node (lf 11812503688) (lf 15906676909) (lf 11812503688) (lf 11812503688)) (node (lf 846776247694688404) (lf 1148555359906676926) (lf 846776247694688404) (lf 846776247694688404))) (node (node (lf 10134659219) (lf 5839052807) (lf 3416479) (lf 10134659219)) (node (lf 4362346521) (lf 6510321741) (lf 4362346521) (lf 4362346521)) (node (lf 11611185293) (lf 140753462198448) (lf 11611185293) (lf 11611185293)) (node (lf 104465886920854) (lf 3350935) (lf 104465886920854) (lf 104465886920854))) (node (node (lf 99516071190661) (lf 5436465223) (lf 125354526933016) (lf 99516071190661)) (node (lf 123708011454617) (lf 123710025162959) (lf 123708011454617) (lf 123708011454617)) (node (lf 16040583343) (lf 1859763) (lf 16040583343) (lf 16040583343)) (node (lf 4094074909) (lf 3211559) (lf 4094074909) (lf 4094074909)))) (node (node (node (lf 13221666949) (lf 106115691405495) (lf 3195211) (lf 13221666949)) (node (lf 1253401) (lf 6107619411) (lf 1572928) (lf 1253401)) (node (lf 15503581351) (lf 130857387704518) (lf 15503581351) (lf 15503581351)) (node (lf 3691405331) (lf 208915397443676) (lf 3691405331) (lf 3691405331))) (node (node (lf 10268778631) (lf 1441187618913386528) (lf 3342703) (lf 10268778631)) (node (lf 10404369013426366930962) (lf 136904298930391) (lf 125359358771296) (lf 10404369013426366930962)) (node (lf 1532079) (lf 69826438291535) (lf 1532079) (lf 1532079)) (node (lf 9002857884217955877012) (lf 17249067201) (lf 9002857884217955877012) (lf 9002857884217955877012))) (node (node (lf 1220629) (lf 127008023044231) (lf 3383707) (lf 1220629)) (node (lf 6510092321) (lf 53332690034775) (lf 6510092321) (lf 6510092321)) (node (lf 3288719399) (lf 140753327751344) (lf 3288719399) (lf 3288719399)) (node (lf 12819325083) (lf 3547567) (lf 12819325083) (lf 12819325083))) (node (node (lf 3691192343) (lf 5302181903) (lf 100066027552796) (lf 3691192343)) (node (lf 55528894275589) (lf 1144037465621479630) (lf 55528894275589) (lf 55528894275589)) (node (lf 12953460911) (lf 16712114357) (lf 12953460911) (lf 12953460911)) (node (lf 106115557138605) (lf 3309867) (lf 106115557138605) (lf 106115557138605)))) (node (node (node (lf 4765048839) (lf 140200686117039) (lf 3359055) (lf 4765048839)) (node (lf 1261025489527668744) (lf 1761367) (lf 126456722931776) (lf 1261025489527668744)) (node (lf 127005875364007) (lf 1071983720075411622) (lf 127005875364007) (lf 127005875364007)) (node (lf 12550856883) (lf 2089087) (lf 12550856883) (lf 12550856883))) (node (node (lf 86321394720901) (lf 869299194305052832) (lf 3408249) (lf 86321394720901)) (node (lf 1286173) (lf 136354476007638) (lf 126459138850916) (lf 1286173)) (node (lf 7315267629) (lf 16040911055) (lf 7315267629) (lf 7315267629)) (node (lf 1396149973036711958) (lf 17248821441) (lf 1396149973036711958) (lf 1396149973036711958))) (node (node (lf 29138736029701) (lf 1695949) (lf 85771570872336) (lf 29138736029701)) (node (lf 53330676293657) (lf 6510338135) (lf 53330676293657) (lf 53330676293657)) (node (lf 4228243495) (lf 1666398938913718322) (lf 4228243495) (lf 4228243495)) (node (lf 4362575931) (lf 3408153) (lf 4362575931) (lf 4362575931))) (node (node (lf 47832447000599) (lf 14027448519) (lf 125354795368476) (lf 47832447000599)) (node (lf 15369347237) (lf 1585320401457348640) (lf 15369347237) (lf 15369347237)) (node (lf 12953460911) (lf 140754200461528) (lf 12953460911) (lf 12953460911)) (node (lf 864795044787617948) (lf 3391797) (lf 864795044787617948) (lf 864795044787617948))))))
set_option maxRecDepth 65536 in
private def p2713198 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6e2265c24d0541 0x72a0d7c1af06ce 0x4040d744cd8332 0xe241d244cf80e2) (w 0x4e2269c21309a3 0xe9226ac219043e 0x115c21044d786b2 0x136e22b840289b3)) (q (w 0x113226ec2e309a5 0x10ae21584df889e 0xf041e183eb01f1 0xdbc18c43eb8002) (w 0xe941ad81be89c3 0xf4c1ea8459080e 0xa8a1eac423084a 0x63c0df44e386ba))) (q (q (w 0x22273c08509cb 0x1152274c06700de 0x115c21e44eb88ae 0x103a276c37d08aa) (w 0x112420b440f889e 0x13c622b842889df 0x13d618084f388aa 0xdf227bc4db07f9)) (q (w 0x10821e9c3d30882 0x13c6150842189e2 0x13e61ec8455074d 0xe8227dc42f0859) (w 0xd641d044fd8712 0xe92280c2a109ff 0x10fc1be450389ea 0xe241d143d187a2)))) (q (q (q (w 0x141e10583a48a0b 0x1042284c4570819 0x143611a850b87a6 0x11541ec840d0469) (w 0x144626d840c8a1f 0xffa289c1810271 0x63c0d483d187a2 0x8d610082348353)) (q (w 0x9741fb84270835 0x4640e645158266 0x14660ce81b28a2f 0x9de13b827b0a01) (w 0xfe213dc1890481 0x73a1fcc133079e 0x1b424345018232 0x6ca28ec4790a37))) (q (q (w 0x51c09c451f8332 0x148e22783fe8a43 0xc72163c2c705ed 0x88409c45258236) (w 0x142628484548a4f 0x4ba287c50f074d 0x110c22045298312 0xe3c1d2452b8822)) (q (w 0xfde1fb8132871f 0xa8a296c3bf06a9 0x224004452f89ae 0x14441194531811a) (w 0xf6420181c08a23 0x14ce22184508807 0x112a29ac2d10735 0x82c1cd81bd09b6))))) (q (q (q (q (w 0xeec24b45378712 0x125c1d984ac8a73 0x82c28881bc8a77 0x103e207844c8a23) (w 0x1ac05a444d8466 0x14fe1d884ac8a7b 0xcec12e84ef0865 0x108e221842289df)) (q (w 0x101622c84430809 0xf1a2a0c3a5037a 0x10ee00083f50876 0xf661ec845509b9) (w 0x692215c42b0735 0x6640da4455831e 0x15160c781bc8a87 0x140a2a3c4f30749))) (q (q (w 0x140e10680d705c6 0x10921e6c3cf0799 0x101e20383cf885e 0x24212c0690a31) (w 0x67c09c4519899e 0x152e1c483968a93 0xe6a2a6c3770701 0x84c2a0454f8712)) (q (w 0x90a2a8c38905c6 0xaa41c34553842e 0x13c627882fe8553 0xac154828104b1) (w 0x1136226839a8553 0xd3c13f833104c1 0xd841c0433186aa 0xaa618a82a90756)))) (q (q (q (w 0xd3218ac42b05fd 0xa9a0a5c3550296 0x52c1994361880e 0xe5409c434d869a) (w 0x103e2078398880f 0x63c06f81e70a21 0xf961eb83e48857 0x122c2a8c18f0aa1)) (q (w 0xddc243810d0236 0x155615484ad0702 0x22abc3750701 0x15421e3c3c9078e) (w 0xfe421b43c9821a 0x15460cc81b0886f 0x22204c3d70811 0x45c09c4559833a))) (q (q (w 0xf5e1eb84008ab7 0x4ca200c43b0265 0x106412e43f587ea 0x10ee0f881388833) (w 0x7f60fe81f50271 0x6e40d981010ab1 0xffc22783de8373 0x5360a681b287bf)) (q (w 0x21ffc35b0749 0xf821e0c3c30782 0x81421b43c38886 0xe841d281630676) (w 0xf860c781c0840b 0xa9221bc2df0969 0x82c226444f86ba 0x46c245853f0712)))))) (q (q (q (q (q (w 0x37c2aa82d103d6 0x7f428c44b588d6 0x12d423c8377022e 0x12d62aa85390056) (w 0xec424b842b0959 0x155408d848b0776 0x12d4235810d090e 0x7a422d82048857)) (q (w 0xbfc2168315085e 0x1222102c2dd0712 0xaec1c2442d8236 0x122c1e484ac896b) (w 0x7bc06683148793 0xf2608d83c88a33 0xa82021c16b0085 0xdd41c2416b86b2))) (q (q (w 0xf261d883c88ab3 0x121c2aec3770709 0x10ac2b0c2bb0abf 0xf2424345638792) (w 0x10ee0fb843a8793 0xb4406e82050a7d 0xc4c08b81fd08f2 0x14e4015825904da)) (q (w 0x8161e485630946 0x13a410283770371 0x6e6215802b0792 0xe24102c2d10a31) (w 0x6e60dc855484db 0x69a1e4c2bd070d 0xaa4256442b89ee 0x6e41dc84bc8553)))) (q (q (q (w 0xaf42ae44f78552 0xaa41d884f68a33 0xb9c10683a48553 0xd54134834e89ef) (w 0xd3e185831a84d3 0x7ce0f981fb0271 0x7320fdc0e9048d 0x145229fc0290056)) (q (w 0x134a2aac3370672 0x5fc122456385ce 0x91c10d81f28acb 0x7cc2a94567848a) (w 0x159c0c3817f0272 0x159e125831e8aa7 0x9122b4c3b9070d 0x86c289456b82ca))) (q (q (w 0x144e1218247042e 0x11061cd85330881 0x1482299c2170271 0x9c18d452182ce) (w 0x15be1b483ac8adb 0x15c61b1836f0361 0x15ce1b1836f0369 0x10ea1e6c3cd0001)) (q (w 0x48c0e6457582fe 0x91410d843a8aef 0x74c1134579848e 0x88e1118526844f) (w 0x149e1bc81090369 0x7322bdc16d0391 0x89c0cc84cd02d2 0x5340da4227899a))))) (q (q (q (q (w 0x104e20a8412829b 0x89e0cc82270365 0xc5a2bec4070759 0x10541f4457f8616) (w 0x10561c484f687d3 0x13de2bc85750a25 0x144e0fb8187048d 0x9da2a1c3770a85)) (q (w 0xf2c000427785ca 0x61e280008797 0x972099c3f30265 0x106c12e43c5882e) (w 0x97620e825c87e7 0xd7a13ec41f04f9 0x115c13e435f8872 0xd7e221835e84fb))) (q (q (w 0xfb21f1c42f07c5 0x112400043ed8892 0x4ce22481328003 0xf2a1e2c4490789) (w 0x109c1f943cb884e 0xf9e20583e687e7 0x64e0c981910801 0x102e1048085037d)) (q (w 0x6fa20bc11b0635 0x158c20dc45d0812 0x1076042818f0426 0xc3c0cd832f03fd) (w 0xde42b981af036a 0x51c08541ff8206 0x6740da441f8256 0x88c0e544278206)))) (q (q (q (w 0xdf42958232885f 0xa6412783c68873 0x1252127c2a3054e 0x102a14cc20d0412) (w 0xc942614443831e 0x115e19284908893 0xc62248c325094d 0x87c122452b8236)) (q (w 0x5f40c285328ae7 0xf1a0bec2470486 0xb641c7418580ea 0xdae1b582b085b3) (w 0x6fa1c7c4f305fd 0x6fa03ac075032e 0xb8c1d3419786ba 0x83c1d244f38426))) (q (q (w 0x14ce1428040841f 0x6fa0c2c07b0309 0xe341cd457580ee 0x5640ae83a6871b) (w 0x5640ab81c28af3 0x160609e839c82af 0xd521c6c1df0719 0x4fc2c04355867a)) (q (w 0x160e19e831c8b03 0xcaa21ac4350675 0xc62195c3f30862 0xeba1f9c341023e) (w 0x13542be43af86d2 0x10c61db818702fe 0x13722bec4eb0749 0xe3c2684585880a))))))) (q (q (q (q (q (q (w 0x161e1a0831c871f 0xb8c2c4c3890629 0xb440f5844c8b17 0x103e2078232889b) (w 0x4e22c6c2d105fd 0xc6a0bfc18702fe 0x6fa0c3c2b506da 0xd322c7c40d09b6)) (q (w 0x44c0e443438686 0xc5c1548318869b 0x79c1cc42a9873e 0x164e15d83828b23) (w 0x8a22cac3bb070d 0x10c2112c225026e 0x942b64229867a 0xe0e1d983828863))) (q (q (w 0xbfc21484d90545 0x9b6171826c8767 0x90a2b6c3b1070d 0xeca2cbc51309aa) (w 0xc3a2ccc31506b2 0xc622cdc32f020e 0xe020dcc3170372 0x5bc2bd459d8762)) (q (w 0x151e2a382fe8af7 0xe1a13bc27704f9 0x160411b427d8582 0x1fc152458183d2) (w 0x168626d843c8b3f 0x63c2d1c1bf06fa 0x169e0c781a68b4b 0x6ba29ec0390a79)))) (q (q (q (w 0xcf41d545a98206 0x16b6223837c8b57 0xdf2213c379084d 0x39405d45af888a) (w 0xabc14082b08177 0x15d60c785748b63 0x163e0f3858f0465 0x6ca2d9c0d105fd)) (q (w 0xdd42ce45b586ee 0x16e615e85688b6f 0x16ee15e83bd070d 0x10242bac2130ae9) (w 0x95612a82b28b7b 0xadc2dfc3b906fd 0xd8c19e82a88b83 0x4b22e2c3810b87))) (q (q (w 0xf6421e45c7806e 0xd6c2d143d986fa 0xf8e1f185ae8b47 0x8242d7c0cf0465) (w 0xe2427685068b93 0x67414e805489db 0x8da02ac08b00ce 0x142e06d85078a16)) (q (w 0xc4212ac08f04a9 0xb5418045cb8616 0xa6e14d82ae8b9b 0x4aa2e7c1e70465) (w 0xec42e245d18236 0x174e08d81cc8b8b 0x175600a80170161 0x40c0cc83790369))))) (q (q (q (q (w 0x97c14883428baf 0x1ac0044343876a 0xbec2a0406b80ca 0x82c1c485110a6e) (w 0x40c0cd81b085f7 0x45c0bd812c8a23 0x176618584168a83 0x14d20c9c193034d)) (q (w 0x2ba29ac38903de 0x50c1ce45db857e 0x137c29181ed034a 0x70400f82a48a47) (w 0x111c21e840909b2 0x10cc19d42a5810e 0xb440f583148bbb 0x178608d81c88bbf))) (q (q (w 0x149a2f1c24b054d 0xee42a645e580de 0xd3610d834c8bcf 0x145a2f4c3b10a99) (w 0x440954517812a 0xf8c04c45eb8202 0x17b6065823287c7 0x6d227fc4ff0545)) (q (w 0xddc2c945ef86e2 0x92613582488b27 0x9ae1bb83bb0701 0xe822f8c0ef0489) (w 0x161a2f9c38905ba 0x7c42884587822e 0x36404f451186f2 0x10ec26a856481b3)))) (q (q (q (w 0x962289c5970a26 0x4ba2cbc3190506 0xc022fac03901fa 0x67c0e445f781a2) (w 0xf461e881a48bf3 0xe1a2fdc20d0465 0xe405a45fd856e 0x113606e844c8bff)) (q (w 0x26a300c3b70a25 0xa04163460380fe 0x2ba140c2b1055e 0x10da163c08b00ce) (w 0x1084153443785c6 0x181619284b68843 0xc8c25c46078976 0x33406a845e8c13))) (q (q (w 0x63c0f382fa81ab 0x1106220837c85f7 0xbfa305c0cf0139 0x16ba131c30104c6) (w 0x46409645af841a 0xaec235460d806e 0xfc4088460f8946 0xb8c26843f18796)) (q (w 0x13840e64611841a 0x14ae185852a8c27 0x184422e84130465 0xd42308c0d7041a) (w 0x16320a8c151028e 0x7cc0fd458d81ba 0xa7404982ae83f7 0x4b400981288c2b)))))) (q (q (q (q (q (w 0x186602e84788c2f 0xfaa30dc55b0639 0xfae0d281a7001e 0x187608e82570635) (w 0xb5e16d82d70831 0x72c2a4c1130a91 0x1524217461f839e 0x1fc0df442f839e)) (q (w 0x43418c4549831e 0x188e01382588c43 0x2ba312c0910399 0xef42fe46278116) (w 0x7041ae859e8bfb 0x18a6046825886bb 0x102427583ff0379 0x167a0dec447087a))) (q (q (w 0x111c204807f032e 0x132a0cbc43d09b2 0xffe26c84eb09ae 0xe62265c1e70a0d) (w 0x79c308459f8712 0x18b616e82fc8c57 0x106a317c20d074d 0x6440d2441b89c6)) (q (w 0xb8419b83a08c63 0x18ce0f385ae8743 0xd722e7c0df0b9d 0x6e03f801b0032) (w 0x8ca1f7c13307dd 0xfbc08846358402 0xd4e14a83528223 0x102a1f7c2730a29)))) (q (q (q (w 0x136416f808509c6 0x18de223843d0812 0x6aa31cc20b0745 0xc6a07ac1e301ea) (w 0x86c09c463b8246 0x18f60e5821b842e 0x18c2107c391041d 0xcf41d6439183c2)) (q (w 0xc2c19e83188c63 0xfde10383f68c7f 0x90c123818109a9 0x3fc197830e8c83) (w 0x6961ad81a481ff 0xcbe1bc81030b95 0x4e21adc08d0a01 0x1542280c17b0306))) (q (q (w 0x10ba2e5c3790206 0x1c4004442f8446 0x5cc11a464380d2 0x19160d085d2846b) (w 0x191e2e9836f082d 0x19260c781e7034d 0xc6a325c3bf0aa5 0x14fc18d45978b2e)) (q (w 0x53431e82268c9b 0x5ec30b42278332 0x60c311812c8c7b 0x105c0b782830272) (w 0x67c1b781cf09c2 0xd0418c416f839a 0x1946124830e8c9f 0x194e03681fd035d))))) (q (q (q (q (w 0xc4418780170491 0x66c07d8138802f 0x9260fe81b3035e 0x51c2cb80030215) (w 0x42e1b1812b025a 0xe8a0a3c41f0259 0xb542d5416182c2 0x16a42b88016883f)) (q (w 0x4e42ad864e8cab 0x5be08d816e8caf 0x49232cc11b0b2d 0x4340e0465b82ca) (w 0x1964218810a8cbb 0xe04085c3630236 0x7cc32044318aae 0x3940f982468c83))) (q (q (w 0x190607286408cbf 0x394320821f0ac9 0xfde10183f68acb 0x4b2320c04f0399) (w 0xd1c18c466182fe 0x19560818654868f 0xd1e09c855b068d 0x1792145c28b0601)) (q (w 0x3a432545e58332 0x19561bc86548c97 0x11ca085c3750215 0xc842604663819e) (w 0x100e20183dc8ccb 0x199e2808331068d 0x12fa31bc63706f9 0x186a334c3250646)))) (q (q (q (w 0x4dc1a085410c46 0xdbc0cf8346826f 0xd1e08d82230392 0x3d40d580f70325) (w 0x1964014841681eb 0x3de0b381388053 0x72207ec0fd0ba1 0xcd4100831f06de)) (q (w 0xa9c27f84d70496 0x59e26c84eb0546 0x135c19a85670541 0x7440884193874e) (w 0x169c0af801b0282 0x13642a481c10c06 0x10f420483e507ae 0x63c0d4837d088e))) (q (q (w 0x7c153401b80fe 0x10d200fc0870382 0xa9c27f824f04ea 0xa8c0b184d6810f) (w 0x1364275808709fe 0x4460af83f0810f 0x18a0a0c18f0cb9 0x93a031c3c107b6)) (q (w 0x1912041c3c70106 0xf7c2d3415f8112 0xd8427341a98132 0x102a0d5c213010a) (w 0x7060c7808506c2 0x16aa0e8c0fb0361 0x1fc0d4427585da 0x6ae17381aa8543)))))))) (q (q (q (q (q (q (q (w 0x4b2151c42b0a91 0xb5415342ed8316 0xf5420d852e863f 0x12121b0c213010a) (w 0x20404143c1819a 0x3141224081849e 0x85610a83a68107 0x127a127c32508fd)) (q (w 0xc8c23843a78646 0x198410b85f887ab 0xd861738360842f 0x2720f2c1e50bd9) (w 0x15f421e40c7818e 0x12e025806287b7 0x117a031c0370011 0x49a070c0dd01c2))) (q (q (w 0x40432981790086 0xfe01d80e3007e 0xfcc18b83310271 0xeb41b48393072a) (w 0x8741db833d0452 0x38e1e984508087 0x15a20bcc33f0afd 0x76c0bf4229856e)) (q (w 0xffc25441db8482 0x183c15d82dd02de 0x129a120c0970956 0xf4e2ac83318642) (w 0xcfc155853f04b1 0x96618c831b039a 0x49a0b4c1690ad5 0xb1417b412782ee)))) (q (q (q (w 0xc5a159c2b30562 0x262162c34504a6 0xfd2006c09d001a 0x97204cc581071a) (w 0x16840ab42f78596 0x10020abc50d06fa 0x3404e81950032 0xf940ab81bf0386)) (q (w 0xdf4223840900ea 0x661b882ac801b 0x2440e6811909d1 0x88c11340758332) (w 0x2442668075029a 0x1d61bb81990946 0x53605180a9044d 0x220abc3bb09ed))) (q (q (w 0x20404680890016 0xb2c28e8419044e 0x108c27d82ff0b1a 0x116422d8289051a) (w 0xe2406b84150a06 0xb740d18157092e 0x1d42568519094a 0xddc2ae85e9029a)) (q (w 0x1d62be840c8017 0xd9c1c282bb02dd 0xea42f040818ba6 0xe1c1b183670552) (w 0x220a6c4ad070a 0xd1c04680a501fa 0xaec256816f02be 0x18ac24b40a5829a))))) (q (q (q (q (w 0x2c243859501fb 0x5362dc84a5014a 0x3f40abc3bb0aa5 0x204051826d08f2) (w 0x2942dc84a5029a 0x1052040c00b090e 0xb7c15383cf08b6 0x12b42db83308147)) (q (w 0x129412680a3014b 0x2442518073057a 0x22051c0810952 0x23423c80890a7a) (w 0x15b4256414d8146 0x53407384a50c22 0x121c23c80a303ce 0x10842c640a38016))) (q (q (w 0xaf4252824d05be 0x1cc04084a90ada 0x39e05180910946 0x105422e841303c9) (w 0x28c07384ad041a 0x244251800b090e 0x39e07281568147 0xe242dc82050949)) (q (w 0x128c005848705ce 0x125c07384790122 0x20425480a50146 0x60c2fa80088147) (w 0xd6c0e5861f0342 0x185c00440a58146 0x71c280860d029b 0x12b20abc1a1033e)))) (q (q (q (w 0x10a425382410b6e 0x12a41bd83010642 0x29410080a30102 0x20604084a907a6) (w 0x5440a785330089 0xa3c230803b025e 0xb7c0404045850e 0x73408c8113008a)) (q (w 0x11605180a502ae 0x20621786110959 0x20406b81830089 0x28c005848703ce) (w 0x11e413684ac808b 0x11424b80e7043a 0x12940058487014a 0x3f425640458b72))) (q (q (w 0x114307856d0b2a 0x121c04b85b9094a 0x7cc121400b8016 0x1534218404581d2) (w 0xa7c1bb810a8103 0xb0419883850952 0x28e005829f05f2 0x202052c3210951)) (q (w 0x1294052829f0772 0xa8a040c4a70146 0xe400440a3831e 0x18e01c8062814b) (w 0xd42073c1e707a1 0x9fc12d40fd8666 0x53e0c481288217 0x111a0a8c4fb0b99)))))) (q (q (q (q (q (w 0x63c2c741578b7a 0xe54333831682bf 0x16ac19e83690726 0x1640004183876a) (w 0x5e612981788003 0x2720cac3bb0aad 0xc6018810f0806 0x2760a2813f0a0d)) (q (w 0xa6a073c18f01cd 0xed41aa410f85d6 0x68e04582b0828b 0x1020e3c2dd0b11) (w 0x74c115404182e2 0x7ce2e1837e83cb 0x6e2102c2d50629 0x15cc32f421d8ade))) (q (q (w 0xd8c1c2422781ca 0x10614280408483 0x16aa121c3890881 0x168c1ed4253876e) (w 0xa16109807706fa 0x17da147c2e30c5d 0xb8c14242a385c6 0xb8414482fc850b)) (q (w 0x68404981cc8553 0x6341df83528127 0xc6e17185b2855b 0x3da000c05f0001) (w 0x150a07bc1d30292 0x526080811b0bd6 0x177a040c0810945 0x9fc07e433381ba)))) (q (q (q (w 0x5ec2c3813704be 0x4de01d82ec81fb 0x165c0018037028d 0xaec1c0854d06c6) (w 0x51e0e9851e8007 0x1440a380530999 0x13c266405186f2 0xdcc0ea81d90a3e)) (q (w 0xde40cc830b00a2 0x125c0f58478809f 0xc3c0aa855080a3 0xc2c08f8139020e) (w 0x1902029c04f06f2 0x6da08fc0530332 0xde4083830f02aa 0x41c2bd8138820f))) (q (q (w 0x13c0298319023e 0x149a027c1990616 0x14e1bc8109002e 0x66418581230c99) (w 0xc2c029804f0012 0xde42cd404f8332 0x41e12b863a80a7 0x118a08fc0950aed)) (q (w 0xb0c277412381a6 0xe941d1815d04f2 0x13ac22384130462 0xe242c88267087a) (w 0x10fc26f81e70a9e 0x5760cf8520828f 0xe740ac82650a29 0x16041c682370466))))) (q (q (q (q (w 0x17602e80d883a7 0x7fc18c811703f9 0xde408180170b52 0x58c27e40d98616) (w 0xec40f941d589a2 0x7460fb81d083b3 0xc20d1c29d0345 0x156c0a7403180f6)) (q (w 0xc2c02981030a22 0xed41c9827480f7 0x33c0f4800c829f 0x7ae069850c801b) (w 0xda420381650631 0xcbc081865082cb 0x4ba0f9c30b06f2 0x36418780150692))) (q (q (w 0xde4197810303e6 0x115200ac07b0616 0xf5c0f6859f0286 0x1ee21f84df088e) (w 0x3661c582c30735 0x50e20a85090b5d 0xf14167828d0c59 0x114c27d833b0866)) (q (w 0x112c27581d50be6 0x9ea0f6c29705ba 0x17ea0f9c3b709aa 0x13f203ac20d00ea) (w 0xdf20fec27304e2 0x3fc09c407b80f6 0x79c069843881ff 0xdbc0cf80fe83ff)))) (q (q (q (w 0x14440bf812881ff 0x46c12c42318206 0xec419e821c84b3 0x97e1db8354843b) (w 0x85a133c3650bdd 0xb740ea42178236 0x136422781be83ab 0xdd42e0427389b6)) (q (w 0x35c171854684eb 0x9ee1c48279841a 0x2404a82570c8d 0x46c0c480930c2e) (w 0x3fe1b380fe812b 0xc0a13fc2890601 0x9941cb41d383a6 0x712132c2cf05fa))) (q (q (w 0x1164204842309c6 0xb74276428d88ba 0xb0e1db8564852f 0x362e480770019) (w 0x4a409780250249 0x67403385b4824b 0xc0409e83ee85db 0x15e416c820f04c6)) (q (w 0x13ac27d85fb051e 0x111c21e84450826 0x4f610680d70a1a 0x121a107c601090d) (w 0x104c00642638876 0x14a006c37d088e 0xb4423c40538616 0xb6606f8506851f))))))) (q (q (q (q (q (q (w 0xdf2180c5850ae9 0x1014269415782ae 0xbcc14d432f8aea 0x97416b828a8537) (w 0x9401181ce84bb 0xb5e1dc85568517 0xc2c1f980ff04b1 0xfe207fc48b0ab2)) (q (w 0x7742c541e983d2 0xd8c1b382588677 0x116421182a684b3 0x50e0f38142854f) (w 0x3fc2b482b70101 0x11da1a2c48b094a 0x9641c343478666 0x11ea12cc48b0702))) (q (q (w 0x904014426d84da 0xd1417c816f0582 0xd2c0a640298916 0x9641a281b9020e) (w 0x185a0a6c48b0126 0xaac00485250696 0xdbc1c285d30a2e 0xa4049814d06c6)) (q (w 0x9641dd848b085a 0x2c2344029812e 0x9641dd848b0052 0x52408f80088053) (w 0x122c08d80930332 0x122c07f84870102 0xa601483450c56 0x12b207fc64308f1)))) (q (q (q (w 0xa612c83b10052 0x193a08fc00b0915 0x17142564149822e 0xc6419a8638829b) (w 0x14dc225810d09d6 0x12920b7c3890a9e 0xbea120c3b90c56 0xf2400184a5021a)) (q (w 0xa41208557070e 0x3f20a6c14d08d6 0x11e412481350682 0xe2416e83330a3a) (w 0xa7c1bb85c5095a 0x1464252855d0c1e 0x540a6848708d6 0xd3a00ac14d090e))) (q (q (w 0xeec00140fd8bc6 0x71408680fd0b2a 0x117422c84090846 0xb7426980850426) (w 0x129425185c5095a 0x11ac00a84970b76 0xe0148487031e 0x1874004806b0c4d)) (q (w 0xaec25a853d06c6 0x5dc2e3800880d7 0x92421284cf022e 0xc1bb806d03f2) (w 0x125c23580e500d6 0xaa40f64003802a 0xcd40dc830906be 0x114c27584fb0be6))))) (q (q (q (q (w 0x63c29a844b08a2 0x12b41c4826b090e 0xa418984a30b8a 0x1294001828f08f2) (w 0x11ac00a84970b76 0xc15d85948007 0xe00a846b092e 0xb8c10980cd0a8d)) (q (w 0x1ae1b08028802b 0x182a036c2570639 0x179c24340cd80ee 0x157c15b84a481fb) (w 0xc04b82c0826b 0x4d607e81350abe 0x125c0a6c26b090d 0x10441e180cc8373))) (q (q (w 0x2421281dd0466 0x150431e802f004e 0x121c1bb81170b0e 0x6e4105800301be) (w 0x4d410e84ad0052 0x2408e806c804f 0xf7416a84f880db 0xbc011809f030e)) (q (w 0x2408e8257025a 0xb0403683350696 0x92402b807100d2 0x157c1bb8097004e) (w 0x37c243854d05f2 0xa40dc820b0006 0x8e09a821d095a 0xa40dd83b10449)))) (q (q (q (w 0x121c2a68023029a 0x82c1c4844c8047 0x1714256849708f2 0x4d40a680230052) (w 0x8c18084ac8047 0x9e2e280290006 0xc1a034c5fd0949 0x5bc0af82c9018a)) (q (w 0x125c0c781e70416 0xcba036c2af00e6 0xd8c1b2806d05aa 0xc01485bf0772) (w 0xe03482b70046 0xadc00181d90959 0x8e08685828007 0x128c01380030949))) (q (q (w 0xc04252400380d6 0x171400184ac804f 0xa60fc84868007 0xf1c1f583290831) (w 0xe2c02d8061054a 0x11042d3839d06b2 0xf5c0c781ef0a46 0x16e21f84df088e)) (q (w 0x16c220826f02d5 0x18621e84d903de 0xce019805f0135 0x32034c2e30279) (w 0xb6c13f400d8412 0x1b6266848680d7 0xc52038c19d090d 0x69204dc38b0596)))))) (q (q (q (q (q (w 0x27411b85910276 0x3ec243409d83c6 0x3360d88486813f 0x121a07dc1b5090d) (w 0x7c424341178366 0x4f60fb8486826b 0x121a0afc1b7090d 0x19c243416b835e)) (q (w 0x1be037848680cf 0x121a0b7c377090d 0x404243418786f2 0x6660cc84868203) (w 0x121a0cdc19b090d 0x40c243419d83ea 0x42608484868207 0x121a0d2c1ad090d))) (q (q (w 0x153424341ad8aa2 0x6c62938486835f 0x121a0d9c571090d 0x16a424341b5884e) (w 0x15602a8486836f 0x121a0dcc593090d 0x175c24341bb89d2 0x7661638486838b)) (q (w 0x121a0f1c5e5090d 0x144c24341ed8b96 0x7d6329848683e3 0x121a0fbc655090d) (w 0xfc24341d183a2 0x13e0278486807f 0x121a0fcc231090d 0x3fc243421d84ce)))) (q (q (q (w 0x896176848681ff 0x12a2029c053090d 0x8de25582318006 0x172120c3250961) (w 0x16c1be4035806a 0x18417e405b85a2 0x111427d805b05b6 0x57a02dc2d106fa)) (q (w 0x7a202ec19b033a 0xd64199406183be 0x6761b084a282bf 0x7a61c982f30755) (w 0x8dc1db85570661 0x183a124c4ab095a 0x9241148387004e 0xa7c1dd837b029a))) (q (q (w 0x1a6034837c804f 0x1152071c0e30a95 0x74272413b8276 0xa40b5401d8a8a) (w 0x92617582608453 0x151212cc1f70921 0x84426d84eb02c2 0x13c192846e82c3)) (q (w 0xcdc17282768423 0x99e27584d903fa 0x60a108c21107a9 0x3bc2ff418385e2) (w 0x104c0e9426b8572 0x13ec21f84df088e 0xc9425d41d3888a 0x2d40b5823d0372))))) (q (q (q (q (w 0x9be25b810100de 0x4240b5823b025d 0x18c03780b504de 0x4243024005800a) (w 0x4ba11dc06f02d6 0x12dc084803902ee 0x12ec11d8263064a 0x9ac25180050576)) (q (w 0x22002c4a300de 0x42615c80ef03b2 0x19c19281b5096d 0x128c00281090012) (w 0x89411e81d88477 0x8ec25d82bb0372 0x128c00281090012 0x42601b80b2800b))) (q (q (w 0x95c15981790c09 0x12ec0478609073e 0x5c401641798ac2 0x8f411c83ad02da) (w 0x87406680a704c6 0x2c2016c37106ca 0x1352053c1a5006e 0x29c1db81db03a2)) (q (w 0xac41b28371005a 0x12f414d80bb06d6 0x1e003808f02f2 0x12ec00382570c11) (w 0x1e25180050ac2 0xb619281f7096d 0x29e2b086090975 0x2c61b1836f022d)))) (q (q (q (w 0x29c016854104c5 0x158425d80070156 0xdc05640078946 0x158401684ba814f) (w 0x48401b8126805b 0x29c0168263034a 0x158425d8609011e 0x1e2518005000e)) (q (w 0x1c07782b90211 0x162518005011e 0x3ea003c51b0451 0x19a2016c06700e2) (w 0x40c0f982630a82 0x18c2038c529013e 0x2f412d8219072a 0x2ac0d1829b0b62))) (q (q (w 0xa7402a820f0586 0x1c401b80090116 0x14a2038c4a3076e 0x1c603881010072) (w 0x93a053c1010a51 0x85c1c48457002a 0x4bc08186690892 0x140c48071051e)) (q (w 0x22c04780088177 0x2ec28d80e5015a 0x152045c4a3014e 0x2ac004829d0502) (w 0xe401b82f90142 0x29e32b86688143 0x2c411f809f03ae 0x6d402a818902d6))))))))) (q (q (q (q (q (q (q (w 0xcec22440ab80ce 0x19c0da80a10156 0x29e04f80a68143 0xe401b80a10011) (w 0x1403884a30116 0x2e405880a680e3 0x1540da8029000e 0x1c400480d500ce)) (q (w 0x22c01d8039006e 0x962003c4a3000a 0x14003828f0052 0x140a684aa800b) (w 0x1e16f84a4800b 0x1560db84910955 0x124c24182d10029 0x152038c4c90712))) (q (q (w 0x2141464055829a 0x22e24584dd0426 0x98c0b481f90921 0x16ec07780550956) (w 0x2142cc40a1877e 0x122c003828f014f 0xa40ee8005094a 0x13540508245018a)) (q (w 0x118a055c055027a 0x2c606a847d0192 0x154055813502fd 0x8ac0b481368157) (w 0x15409a818d048a 0x71a05cc0eb0156 0x1401481dd051e 0x121416880a68177)))) (q (q (q (w 0xa7c21b80bb092a 0x129401481dd000a 0x28405c80b10156 0x1292053c0550052) (w 0xedc05340ab8142 0x561c480148163 0x15401483bb00e1 0x1c605880ab014e)) (q (w 0x35409b810d0115 0xa3c03985990782 0x10dc038837b0bb6 0x1414f80ab0162) (w 0x8f4050802903ba 0x98a002c055014e 0x140cc8055069a 0xc8c2dd84aa800b))) (q (q (w 0x1c619184aa80ab 0x147428d828f0029 0x2c2458055094a 0x7c200ac00500e2) (w 0x12b429d83830152 0x8b4038816f002a 0x47425f4015800a 0x624294812d0206)) (q (w 0xc940048037002a 0x8dc002806700de 0xcc411b4005802a 0x9c251401586f6) (w 0x52013c00b0916 0xa9c2b14055861a 0x16ec25282dd010a 0x15425385b7095a))))) (q (q (q (q (w 0xdec11b8027049a 0x94a005c00b0916 0x9e17a82c506d2 0xc64125810d06b9) (w 0x8a02ac07f062e 0x8040cb81c30496 0xcf403f8055075e 0x10f426c84470812)) (q (w 0xeb411a82688047 0x74007804a80ab 0x27c097401d8b4a 0xfe01f84788097) (w 0x19e06b80cf08d9 0x1182037c0cb08f1 0x14c2038c03b01a6 0x1c4056849103c6))) (q (q (w 0x12ac037851b018a 0x146c03880b5057a 0x48a037c0c500de 0x32c01f407181ae) (w 0x234044800900e2 0xec056403f80de 0x35c038847d0a36 0x314037803f0196)) (q (w 0x1be0678211007f 0x19a038c1990a2d 0x3f43314067807e 0xfe033806f007e) (w 0x99a033c0d90135 0x4fc195406f84a2 0x2360c4812c8117 0x2640ba82cf04b9)))) (q (q (q (w 0x41e383cd07f6 0x19c07a805f00b2 0x173c0ac80df03ce 0x137c06c81d28003) (w 0x13ec1818271087e 0x24c0044067888a 0x262009c0130133 0x46c09640998072)) (q (w 0x28617782488137 0xcb40c483bf06ad 0x8402340a78526 0xdbc0c940218092) (w 0x1cc0e781cd0402 0x13ac26c811b02ce 0x69c00780f88093 0x4cc0f081910722))) (q (q (w 0x8340a340a987da 0x2b601d80b28157 0x2c600183210971 0x1894096819f0a01) (w 0x26608d8098816b 0x2e6097865b0255 0x73c0e6815d0259 0x2f6055837c8177)) (q (w 0x4a205dc0bb0255 0x4e2064c1c901ee 0x12e08a80250096 0x59204fc09f0251) (w 0x32e19e81450296 0x4a2069c0ef048d 0xa44130404b8096 0x53c0c4825f04d2)))))) (q (q (q (q (q (w 0x68403140d5867a 0x62c01d812e81af 0x12c052812e8077 0x146c0fa805d02f6) (w 0x12e0818187005a 0xa3c028806705fd 0x12a202ec44509f6 0x3fc0b540678646)) (q (w 0x11e406e805c814b 0x34235405d892e 0x4ac01580b881b3 0x9140bb80448057) (w 0x26405d404581d2 0xc2c083811b0122 0x18c280809a8133 0x184c0e480890442))) (q (q (w 0x3a619e811b09c2 0xedc0f4802704c1 0x66c07d4027867a 0x61c0a480170272) (w 0x14e18580530206 0xd8c08080c90359 0x24c03883190012 0x9a038c1990236)) (q (w 0x6241db833d04d2 0x46c31f8490804f 0x82400e40c980ce 0x19240738409012e) (w 0x111c02e80bf07ae 0x1294064848b06fa 0x760338027092e 0xfd409481850281)))) (q (q (q (w 0x274103820302e6 0x11ac06f85cf05b2 0x1924079800f003a 0xf5c26f81e701ce) (w 0x111c21f84130812 0x125c064848b06fa 0x3e03384a5004e 0x41d7807d063d)) (q (w 0x13ec119809d0402 0x104c1eb84df09b2 0x10f422284cb03ce 0x92c06f8447087e) (w 0xc64235837d094e 0x3a424b863f0b06 0xcf425280430236 0x600784a300ce))) (q (q (w 0x63c007840b0945 0x122c1be84470812 0x16c23c401d8002 0x125c0c483b7044e) (w 0x3c25184a5003a 0x44200ec0010916 0x17c02c83e1003e 0x6c03f854905aa)) (q (w 0x136400e846b0046 0xdf4223843d0812 0x128c000848b031e 0x60338313001e) (w 0xda4067805504c1 0x18fc18c846b0686 0x110c245811b01d2 0x53c19e84130812))))) (q (q (q (q (w 0x35424b81830946 0x16b40338001076a 0x402584908003 0x125c1be805d01b2) (w 0x129401380710916 0x19c000833d0306 0x88c280809e801f 0x66408d81c90442)) (q (w 0x3c31b84a28037 0x19c000801b0916 0x107c271401d894a 0x102426c81bf0196) (w 0x10f404282090526 0xd0c1be8261088e 0x740a783b500a6 0x6c245800f0946))) (q (q (w 0x8a00ec0670002 0x12941be844502a2 0x97c06a80c5050e 0x6241db846b041e) (w 0x128c00e8497000a 0x400d848b001e 0x6cc00b400180ce 0x6e0458398801f)) (q (w 0x2da00ec077018d 0x7e06180c1009a 0x46c05a809300c5 0x4e00981288047) (w 0x84c19a86210379 0x10f427582e309e6 0x403484ac804f 0x624009808c8087)))) (q (q (q (w 0x46c0838043092e 0x9c1be40138616 0x12a418580130916 0x425684910646) (w 0x155410a85148027 0x56c1f4801e804f 0xce4013850f08ba 0x3b4056401f8262)) (q (w 0x10e05884b6804f 0x13614484f50741 0x8402380410559 0x91410d815302aa) (w 0xefc14a80f102fa 0x175408283108043 0x1854004836506da 0x24417782550b62))) (q (q (w 0x19403140418572 0x125a023c0b3015e 0x12ac02ac015032a 0x129431584ac80b7) (w 0x16c255801504ea 0x562db801480b7 0x2ea02dc4ab00b6 0x17608d81cd01ae)) (q (w 0x374168815f09e1 0x18e044806280cb 0x2e235800b092d 0x7ea022c3bd0089) (w 0x1c626a821f0302 0x11203bc11f08d5 0x132022c3bd00e2 0x16c251404d85c2))))))) (q (q (q (q (q (q (w 0x1f612681aa80e3 0x28c15082010105 0x12ac04b827c8107 0x216255853900b6) (w 0x1c4001807d0951 0x654040407d8956 0x11e40f780828113 0x1f425680450c32)) (q (w 0x16c0c480890916 0x125c25583b900e2 0x1c40a18045810a 0xff419083ea80fb) (w 0x93403f83f704e6 0x8ba041c18f0062 0x9cc20683fd0276 0x1641e580830412))) (q (q (w 0x63c01881a900be 0x33c12681e700fe 0x12ac00180450952 0x202018c48b00e2) (w 0x12ac02d80310aae 0xec403e84ac8063 0x702018c4ab0062 0x8c41268077000e)) (q (w 0xc425184ab0016 0x11aa003c2f900b6 0x1c25280458b72 0x55c003c0310956) (w 0x120401a84648063 0x129400984a2806b 0x424a4059800e 0x17e00084c680b7)))) (q (q (q (w 0x13ba019c033010d 0x134416581fd02c6 0xc6c151826509fa 0x10fc26f838905c6) (w 0x111427d843d09d6 0x123c038c00706fa 0x2ac24d40778062 0x1c425c84af012a)) (q (w 0x1c6003837d00ee 0xd2018c0310915 0x62432580950042 0x111c1f284a3092e) (w 0xc4038800706fa 0xdf422384130c66 0xb9c0194021800e 0x111c1f2843d00f2))) (q (q (w 0x86010800706fa 0x1c018c0010959 0x1c19180210067 0xb3c17b402188d6) (w 0x1c60c4852c806b 0x8400380230481 0x172011c0070cd2 0x176404c82830c52)) (q (w 0x7fa03bc0210a56 0x98405383a7041a 0x104013810f08ca 0x17c25980910572) (w 0x1c01180770972 0x124400340238042 0xdf414c8146804f 0x34a020c0070002))))) (q (q (q (q (w 0x6241df85f103ca 0x8402d80410912 0x1772020c0070002 0x134c28280a905d2) (w 0xf5c27581610426 0xdf403d8447087a 0x10425680070712 0x4185830d0292)) (q (w 0x8c0138059000e 0x14f429840238952 0x1182013c021008e 0x8340b9818b03d6) (w 0x17429880390136 0x10600380210916 0x46c02e80630119 0x84020848b092e))) (q (q (w 0xcc0118041883a 0xc4c1ec80238952 0xa5c24b4047800e 0x11e023803280b3) (w 0x12621e80490915 0xca02ec0bd0931 0x1c189805d0082 0xcfc31140338066)) (q (w 0x11242ec852b011a 0x1c00084950236 0xdf2020c033008e 0xb7400380470092) (w 0x12618980230082 0x9b401080e5004d 0x104024848d057e 0x8c17c837b0066)))) (q (q (q (w 0x4c02380070626 0x19c00383130046 0x6cc1874007800e 0x72009c1dd064e) (w 0xc8c277401d805e 0xbfc03581d50596 0x137c16e85f304ca 0x13ec21e84eb087e)) (q (w 0xa2a010c389088a 0x464094812b01ee 0x9e17180748047 0x77c1f3801f00c1) (w 0x9c16782cb006a 0xe24171820d04f2 0xdb410282b4803f 0x33407d81dd002e))) (q (q (w 0x62c28080e10336 0xdc047812f0056 0x40c029828f030e 0x5e00383890096) (w 0x2600480390171 0x14c00480170959 0x1c0818187005a 0x12aa00bc4a308d6)) (q (w 0xe9a00bc0170002 0xf540038053000a 0x9e00b800700a6 0x9c23980050941) (w 0xd1a00bc007002e 0x12b416e82970712 0x1c00b80010096 0x119c14b8474804f)))))) (q (q (q (q (q (w 0x12ac00b8001004e 0x1c0028496802f 0x12b200bc01708d6 0x16a013c001050a) (w 0x5e00b802700d2 0xa3c16880290149 0x4c0714027800e 0x4bc01280270486)) (q (w 0x61c08181890252 0x125c0038001095a 0x3c0b54013802e 0x1c08181870052) (w 0x4e00984aa801f 0xb74025806508f1 0x8dc00584ad049a 0x16dc2b084a306f6))) (q (q (w 0x2e2358013000e 0x13413d82d1003d 0x61c2ce84ad0712 0x1c1bd823701be) (w 0x9e003814c802f 0x2c00b80550025 0x12c235400b8026 0x142c2304013800e)) (q (w 0x14409781730316 0x40c0168009006e 0x1424b8313030e 0x1c009847908d6) (w 0x36c01d84608013 0x1441938389081e 0x40c025830f08f2 0x11ac0028497030e)))) (q (q (q (w 0x129402284ab0062 0x12a418580070016 0x12ac01880090416 0x12940028497008a) (w 0x16003800b08d6 0x1b2004c0070331 0x1c1314013800e 0xa600381ae802f)) (q (w 0x1582015c0070361 0x1c027402d800e 0xce00380fe805f 0x40a01ac0070375) (w 0x1c0804037800e 0xfe003803e8077 0x712020c00703d9 0x1c0294045800e))) (q (q (w 0x2e00584a4800f 0x12003c0070989 0xb5c255400d801a 0x36005800d008f) (w 0x1c4092816d0251 0x7423c40498312 0x125c0c4800f025e 0xdf422383e5006e)) (q (w 0xaa007c005001a 0xf418280190022 0x940b482950216 0x4bc09280a10092) (w 0x62405383130252 0x3c2508007077e 0x340028097006e 0x12b2002c00b04ea))))) (q (q (q (q (w 0x140238001033a 0xd2000c48b0016 0x10401b846b0046 0x72a002c001008a) (w 0x111c03984130c6a 0x774004837d07c6 0xfc02280570082 0xa3c13d40078002)) (q (w 0x16dc25284ad0017 0x2fc00384ab04ea 0x11401b80230066 0x6a003c0010082) (w 0x10fc21e84df00de 0xdf428382d3059a 0xc3401883890486 0xbc25484a3007e))) (q (q (w 0x1cc009400d8002 0xe3c0af82010766 0x1294256828f05ba 0x3425582d70b6e) (w 0xcc05f80070946 0x77402280370046 0x14000803f0082 0x5c0898128800b)) (q (w 0x10401b84970312 0x1244000c0050002 0x11aa003c4ab000b 0xe24026400d805a) (w 0xdec24b8237003e 0x127a007c00701a2 0x2fc00740118642 0x362518007001a)))) (q (q (q (w 0xc00580110939 0x2e000800d000e 0x2c0008043000d 0x1272005c007004e) (w 0xc8400084c1052e 0x164005400d8016 0x1992006c00d046e 0xe4095400f8002)) (q (w 0x46c0e685310076 0x124c004800f098a 0x16006800508e6 0x2c06f802106f9) (w 0x162558005092e 0x122a004c3610015 0x4005829f0102 0x1a002c0050012))) (q (w 0x10c002c005004e 0x400286068013 0xa2002c0010012 0x1600280070772) (w 0x1c0018321098d 0x5400080050986 0xe 0x0))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2713198 : (runProg 5 (evenMask 217) (s2713198,get4 s2713198 0) p2713198).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h15 h20 h28 h36 h42 h44 h52 h58 h59 h62 h64 h79 h92 h106 h120 h123
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u126 := (R u62 Z3158 62)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3995 u42 42) u106 106)
  have u81 := (R (R Z3996 u42 42) u106 106)
  have u84 := (R (R (R Z4023 u20 20) u42 42) u106 106)
  have u33 := (R (R Z4081 u42 42) u106 106)
  have u97 := (R (R Z4082 u42 42) u106 106)
  have u53 := (R (R Z4118 u42 42) u106 106)
  have u117 := (R (R Z4119 u42 42) u106 106)
  have good : Claims4 f s2713198 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1553,Z3570,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨(R u15 Z525 15),(R u101 Z1995 101),Z3954,(R u15 Z525 15)⟩,⟨(R u84 Z923 84),(R (R Z2460 u44 44) u64 64),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u84 Z1219 84),(R (R (R Z3100 u92 92) u116 116) u123 123),(R u84 Z1219 84),(R u84 Z1219 84)⟩⟩,⟨⟨(R u65 Z115 65),Z1592,Z3716,(R u65 Z115 65)⟩,⟨Z596,(R (R Z2191 u44 44) u59 59),Z4076,Z596⟩,⟨Z981,(R u52 (R u36 Z2650 36) 52),Z981,Z981⟩,⟨(R u121 Z1277 121),(R (R Z3232 u59 59) u64 64),(R u121 Z1277 121),(R u121 Z1277 121)⟩⟩,⟨⟨(R (R Z352 u69 69) u79 79),(R Z1654 u92 92),Z3860,(R (R Z352 u69 69) u79 79)⟩,⟨(R u15 Z748 15),(R (R Z2271 u100 100) u106 106),Z4145,(R u15 Z748 15)⟩,⟨(R u21 Z1081 21),(R u120 Z2839 120),(R u21 Z1081 21),(R u21 Z1081 21)⟩,⟨(R (R Z1365 u28 28) u59 59),Z3317,(R (R Z1365 u28 28) u59 59),(R (R Z1365 u28 28) u59 59)⟩⟩,⟨⟨Z476,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R Z3907 u42 42) u106 106),Z476⟩,⟨Z797,Z2390,Z797,Z797⟩,⟨(R u21 Z1142 21),(R u121 Z2931 121),(R u21 Z1142 21),(R u21 Z1142 21)⟩,⟨(R u62 Z1507 62),Z3434,(R u62 Z1507 62),(R u62 Z1507 62)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u15 Z1559 15),Z3579,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨Z541,(R u36 Z2016 36),Z4050,Z541⟩,⟨Z929,Z2488,Z929,Z929⟩,⟨(R u120 (R u84 Z1226 84) 120),(R u62 (R u57 Z3106 57) 62),(R u120 (R u84 Z1226 84) 120),(R u120 (R u84 Z1226 84) 120)⟩⟩,⟨⟨(R u65 Z129 65),(R Z1604 u79 79),Z3758,(R u65 Z129 65)⟩,⟨Z604,Z2201,(R (R Z4117 u42 42) u106 106),Z604⟩,⟨(R (R (R u84 Z1037 84) u92 92) u116 116),(R u62 Z2770 62),(R (R (R u84 Z1037 84) u92 92) u116 116),(R (R (R u84 Z1037 84) u92 92) u116 116)⟩,⟨(R (R Z1312 u28 28) u58 58),Z3246,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩⟩,⟨⟨Z405,(R (R (R Z1760 u97 97) u100 100) u106 106),Z3868,Z405⟩,⟨(R u15 Z779 15),Z2329,Z4166,(R u15 Z779 15)⟩,⟨(R u85 Z1104 85),(R u120 Z2889 120),(R u85 Z1104 85),(R u85 Z1104 85)⟩,⟨(R (R Z1389 u92 92) u123 123),Z3322,(R (R Z1389 u92 92) u123 123),(R (R Z1389 u92 92) u123 123)⟩⟩,⟨⟨Z491,(R u101 Z1934 101),Z3925,Z491⟩,⟨Z819,(R u15 Z2402 15),Z819,Z819⟩,⟨(R u85 Z1166 85),(R u121 Z2939 121),(R u85 Z1166 85),(R u85 Z1166 85)⟩,⟨(R u62 Z1515 62),Z3467,(R u62 Z1515 62),(R u62 Z1515 62)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1571,Z3616,(R u65 Z63 65)⟩,⟨Z548,(R u120 Z2045 120),Z4057,Z548⟩,⟨(R (R Z959 u17 17) u20 20),(R Z2591 u116 116),(R (R Z959 u17 17) u20 20),(R (R Z959 u17 17) u20 20)⟩,⟨(R u57 Z1242 57),(R u57 Z3118 57),(R u57 Z1242 57),(R u57 Z1242 57)⟩⟩,⟨⟨(R u36 Z150 36),(R (R Z1628 u28 28) u64 64),Z3816,(R u36 Z150 36)⟩,⟨(R Z615 u92 92),(R Z2220 u123 123),Z4125,(R Z615 u92 92)⟩,⟨(R u21 Z1044 21),(R u120 Z2795 120),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R Z1336 u92 92),(R u120 Z3295 120),(R Z1336 u92 92),(R Z1336 u92 92)⟩⟩,⟨⟨(R u65 Z441 65),Z1782,Z3876,(R u65 Z441 65)⟩,⟨(R u15 Z784 15),(R u62 Z2345 62),(R u15 Z784 15),(R u15 Z784 15)⟩,⟨(R u85 Z1109 85),(R u120 (R Z2908 u116 116) 120),(R u85 Z1109 85),(R u85 Z1109 85)⟩,⟨(R u21 Z1449 21),Z3331,(R u21 Z1449 21),(R u21 Z1449 21)⟩⟩,⟨⟨Z502,(R u37 Z1960 37),Z3933,Z502⟩,⟨Z823,Z2414,Z823,Z823⟩,⟨(R u85 Z1171 85),(R u121 Z2944 121),(R u85 Z1171 85),(R u85 Z1171 85)⟩,⟨Z1527,Z3505,Z1527,Z1527⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z1583,Z3665,(R u1 Z91 1)⟩,⟨(R (R Z588 u28 28) u44 44),(R u57 Z2080 57),Z4069,(R (R Z588 u28 28) u44 44)⟩,⟨(R u84 Z970 84),(R (R Z2642 u116 116) u123 123),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u121 Z1265 121),(R (R u62 (R Z3180 u58 58) 62) u64 64),(R u121 Z1265 121),(R u121 Z1265 121)⟩⟩,⟨⟨(R u84 Z181 84),Z1635,Z3837,(R u84 Z181 84)⟩,⟨Z650,Z2256,Z4134,Z650⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2824,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨(R Z1340 u92 92),(R u120 Z3307 120),(R Z1340 u92 92),(R Z1340 u92 92)⟩⟩,⟨⟨Z462,(R (R Z1813 u97 97) u100 100),Z3883,Z462⟩,⟨Z788,Z2385,Z788,Z788⟩,⟨(R u21 Z1131 21),(R u57 Z2924 57),(R u21 Z1131 21),(R u21 Z1131 21)⟩,⟨(R u85 Z1488 85),Z3341,(R u85 Z1488 85),(R u85 Z1488 85)⟩⟩,⟨⟨(R u15 Z519 15),(R u37 Z1972 37),(R (R Z3950 u42 42) u106 106),(R u15 Z519 15)⟩,⟨(R (R Z906 u17 17) u20 20),Z2435,(R (R Z906 u17 17) u20 20),(R (R Z906 u17 17) u20 20)⟩,⟨(R u84 Z1214 84),(R u121 Z2981 121),(R u84 Z1214 84),(R u84 Z1214 84)⟩,⟨Z1538,Z3525,Z1538,Z1538⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1554,Z3572,(R u65 Z19 65)⟩,⟨(R u15 Z530 15),(R u101 Z1996 101),Z3958,(R u15 Z530 15)⟩,⟨(R u84 Z924 84),(R (R Z2461 u44 44) u64 64),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u120 (R u84 Z1221 84) 120),(R (R Z3101 u92 92) u123 123),(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩⟩,⟨⟨(R u65 Z116 65),Z1597,Z3719,(R u65 Z116 65)⟩,⟨Z598,(R (R Z2193 u44 44) u59 59),(R (R Z4114 u42 42) u106 106),Z598⟩,⟨Z982,(R u52 (R u36 Z2655 36) 52),Z982,Z982⟩,⟨Z1288,(R (R Z3233 u59 59) u64 64),Z1288,Z1288⟩⟩,⟨⟨Z400,(R Z1655 u92 92),Z3861,Z400⟩,⟨(R u15 Z749 15),(R u37 Z2278 37),Z4147,(R u15 Z749 15)⟩,⟨(R u21 Z1083 21),(R u120 Z2840 120),(R u21 Z1083 21),(R u21 Z1083 21)⟩,⟨(R (R Z1366 u28 28) u59 59),Z3318,(R (R Z1366 u28 28) u59 59),(R (R Z1366 u28 28) u59 59)⟩⟩,⟨⟨(R Z481 u42 42),(R u37 Z1907 37),Z3909,(R Z481 u42 42)⟩,⟨Z814,(R u15 Z2392 15),Z814,Z814⟩,⟨(R u21 Z1144 21),(R u121 Z2932 121),(R u21 Z1144 21),(R u21 Z1144 21)⟩,⟨Z1511,Z3437,Z1511,Z1511⟩⟩⟩,⟨⟨⟨Z35,Z1560,Z3613,Z35⟩,⟨Z542,Z2020,(R (R Z4054 u42 42) u106 106),Z542⟩,⟨(R Z934 u81 81),(R u121 Z2516 121),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u120 (R u84 Z1227 84) 120),(R u62 (R u57 Z3111 57) 62),(R u120 (R u84 Z1227 84) 120),(R u120 (R u84 Z1227 84) 120)⟩⟩,⟨⟨(R u65 Z130 65),(R Z1605 u79 79),Z3759,(R u65 Z130 65)⟩,⟨Z609,Z2205,(R (R Z4121 u42 42) u106 106),Z609⟩,⟨(R (R (R u84 Z1039 84) u92 92) u116 116),(R (R Z2776 u53 53) u56 56),(R (R (R u84 Z1039 84) u92 92) u116 116),(R (R (R u84 Z1039 84) u92 92) u116 116)⟩,⟨(R (R Z1314 u28 28) u58 58),(R Z3258 u123 123),(R (R Z1314 u28 28) u58 58),(R (R Z1314 u28 28) u58 58)⟩⟩,⟨⟨(R u1 Z408 1),Z1765,Z3873,(R u1 Z408 1)⟩,⟨(R u15 Z780 15),(R u62 Z2332 62),(R u15 Z780 15),(R u15 Z780 15)⟩,⟨(R u85 Z1106 85),(R u120 Z2894 120),(R u85 Z1106 85),(R u85 Z1106 85)⟩,⟨(R (R Z1390 u92 92) u123 123),Z3325,(R (R Z1390 u92 92) u123 123),(R (R Z1390 u92 92) u123 123)⟩⟩,⟨⟨Z496,(R u101 Z1937 101),(R (R Z3929 u42 42) u106 106),Z496⟩,⟨Z820,Z2409,Z820,Z820⟩,⟨(R u85 Z1167 85),(R u121 Z2940 121),(R u85 Z1167 85),(R u85 Z1167 85)⟩,⟨(R u62 Z1516 62),Z3488,(R u62 Z1516 62),(R u62 Z1516 62)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u15 Z1572 15),Z3619,(R u65 Z64 65)⟩,⟨Z554,(R u120 Z2051 120),Z4062,Z554⟩,⟨(R u84 Z967 84),Z2594,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u57 Z1245 57),(R u121 Z3143 121),(R u57 Z1245 57),(R u57 Z1245 57)⟩⟩,⟨⟨(R u36 Z156 36),(R (R Z1629 u28 28) u64 64),Z3820,(R u36 Z156 36)⟩,⟨(R Z616 u92 92),(R Z2221 u123 123),Z4126,(R Z616 u92 92)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R Z2804 u117 117) u126 126),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R Z1337 u92 92),Z3297,(R Z1337 u92 92),(R Z1337 u92 92)⟩⟩,⟨⟨(R u65 Z447 65),Z1808,Z3878,(R u65 Z447 65)⟩,⟨(R u15 Z785 15),(R u62 Z2349 62),(R u15 Z785 15),(R u15 Z785 15)⟩,⟨(R u85 Z1110 85),(R u120 Z2909 120),(R u85 Z1110 85),(R u85 Z1110 85)⟩,⟨(R u85 Z1475 85),Z3333,(R u85 Z1475 85),(R u85 Z1475 85)⟩⟩,⟨⟨Z512,(R u37 Z1961 37),Z3937,Z512⟩,⟨Z883,Z2420,Z883,Z883⟩,⟨Z1182,(R (R u121 Z2945 121) u123 123),Z1182,Z1182⟩,⟨Z1529,Z3519,Z1529,Z1529⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z1584,Z3668,(R u1 Z92 1)⟩,⟨(R (R Z589 u28 28) u44 44),(R u121 Z2102 121),Z4070,(R (R Z589 u28 28) u44 44)⟩,⟨(R u84 Z971 84),(R (R Z2644 u116 116) u123 123),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u121 Z1268 121),(R (R u62 (R Z3181 u58 58) 62) u64 64),(R u121 Z1268 121),(R u121 Z1268 121)⟩⟩,⟨⟨(R u84 Z184 84),Z1646,Z3854,(R u84 Z184 84)⟩,⟨(R (R Z666 u69 69) u79 79),Z2259,Z4138,(R (R Z666 u69 69) u79 79)⟩,⟨(R u21 Z1077 21),(R (R Z2829 u53 53) u56 56),(R u21 Z1077 21),(R u21 Z1077 21)⟩,⟨Z1341,(R u120 Z3308 120),Z1341,Z1341⟩⟩,⟨⟨Z465,(R (R Z1814 u97 97) u100 100),Z3885,Z465⟩,⟨Z791,Z2387,Z791,Z791⟩,⟨(R u21 Z1132 21),(R u57 Z2925 57),(R u21 Z1132 21),(R u21 Z1132 21)⟩,⟨Z1496,Z3412,Z1496,Z1496⟩⟩,⟨⟨Z520,(R u37 Z1974 37),Z3951,Z520⟩,⟨(R u84 Z920 84),Z2439,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u120 (R u84 Z1215 84) 120),Z3052,(R u120 (R u84 Z1215 84) 120),(R u120 (R u84 Z1215 84) 120)⟩,⟨Z1540,Z3546,Z1540,Z1540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1557,Z3575,(R u65 Z21 65)⟩,⟨(R u15 Z531 15),(R u101 Z2000 101),Z3960,(R u15 Z531 15)⟩,⟨(R u84 Z925 84),Z2479,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨Z1222,(R (R (R Z3102 u92 92) u116 116) u123 123),Z1222,Z1222⟩⟩,⟨⟨(R u65 Z117 65),(R Z1602 u79 79),Z3722,(R u65 Z117 65)⟩,⟨Z600,(R (R Z2194 u44 44) u59 59),(R (R Z4115 u42 42) u106 106),Z600⟩,⟨(R Z988 u81 81),(R u52 (R u36 Z2661 36) 52),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R (R Z1310 u28 28) u58 58),(R (R Z3234 u59 59) u64 64),(R (R Z1310 u28 28) u58 58),(R (R Z1310 u28 28) u58 58)⟩⟩,⟨⟨Z402,(R Z1657 u92 92),Z3863,Z402⟩,⟨Z777,(R u101 Z2313 101),Z4151,Z777⟩,⟨(R u21 Z1085 21),Z2849,(R u21 Z1085 21),(R u21 Z1085 21)⟩,⟨(R Z1367 u59 59),Z3319,(R Z1367 u59 59),(R Z1367 u59 59)⟩⟩,⟨⟨Z486,(R u37 Z1908 37),Z3911,Z486⟩,⟨Z815,Z2399,Z815,Z815⟩,⟨(R u85 Z1156 85),(R u121 Z2933 121),(R u85 Z1156 85),(R u85 Z1156 85)⟩,⟨Z1512,Z3439,Z1512,Z1512⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u15 Z1563 15),Z3614,(R u1 Z37 1)⟩,⟨Z546,(R u36 Z2022 36),Z4055,Z546⟩,⟨Z936,Z2541,Z936,Z936⟩,⟨(R u120 Z1228 120),(R u62 (R u57 Z3112 57) 62),(R u120 Z1228 120),(R u120 Z1228 120)⟩⟩,⟨⟨Z139,Z1606,Z3762,Z139⟩,⟨(R Z612 u92 92),(R Z2217 u123 123),(R (R Z4123 u42 42) u106 106),(R Z612 u92 92)⟩,⟨(R (R (R u84 Z1040 84) u92 92) u116 116),(R u120 Z2791 120),(R (R (R u84 Z1040 84) u92 92) u116 116),(R (R (R u84 Z1040 84) u92 92) u116 116)⟩,⟨Z1331,(R Z3259 u123 123),Z1331,Z1331⟩⟩,⟨⟨(R u1 Z417 1),(R u36 Z1773 36),Z3874,(R u1 Z417 1)⟩,⟨(R u15 Z781 15),(R u62 Z2339 62),(R u15 Z781 15),(R u15 Z781 15)⟩,⟨(R u85 Z1107 85),(R u120 (R Z2906 u116 116) 120),(R u85 Z1107 85),(R u85 Z1107 85)⟩,⟨(R (R Z1391 u92 92) u123 123),Z3327,(R (R Z1391 u92 92) u123 123),(R (R Z1391 u92 92) u123 123)⟩⟩,⟨⟨Z497,Z1958,Z3931,Z497⟩,⟨Z821,Z2411,Z821,Z821⟩,⟨(R u85 Z1168 85),(R u121 Z2942 121),(R u85 Z1168 85),(R u85 Z1168 85)⟩,⟨(R u62 Z1518 62),Z3489,(R u62 Z1518 62),(R u62 Z1518 62)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u15 Z1573 15),Z3620,(R u65 Z65 65)⟩,⟨Z558,(R u120 Z2057 120),Z4064,Z558⟩,⟨(R u84 Z968 84),Z2639,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u57 Z1248 57),(R u121 Z3144 121),(R u57 Z1248 57),(R u57 Z1248 57)⟩⟩,⟨⟨(R u36 Z159 36),(R (R Z1631 u28 28) u64 64),Z3821,(R u36 Z159 36)⟩,⟨(R Z617 u92 92),(R Z2222 u123 123),Z4132,(R Z617 u92 92)⟩,⟨(R u85 Z1060 85),Z2806,(R u85 Z1060 85),(R u85 Z1060 85)⟩,⟨(R Z1338 u92 92),(R u120 Z3298 120),(R Z1338 u92 92),(R Z1338 u92 92)⟩⟩,⟨⟨Z455,Z1809,Z3880,Z455⟩,⟨(R u15 Z786 15),Z2382,(R u15 Z786 15),(R u15 Z786 15)⟩,⟨(R u85 Z1111 85),(R u120 (R Z2910 u116 116) 120),(R u85 Z1111 85),(R u85 Z1111 85)⟩,⟨(R u85 Z1482 85),Z3337,(R u85 Z1482 85),(R u85 Z1482 85)⟩⟩,⟨⟨Z515,(R u37 Z1970 37),Z3939,Z515⟩,⟨Z901,Z2425,Z901,Z901⟩,⟨(R (R Z1205 u20 20) u56 56),(R u121 Z2974 121),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨Z1532,Z3521,Z1532,Z1532⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1586,Z3670,(R u1 Z102 1)⟩,⟨(R (R Z590 u28 28) u44 44),(R u121 Z2106 121),Z4071,(R (R Z590 u28 28) u44 44)⟩,⟨(R u84 Z972 84),(R (R Z2645 u116 116) u123 123),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R u121 Z1271 121),(R (R u62 (R Z3184 u58 58) 62) u64 64),(R u121 Z1271 121),(R u121 Z1271 121)⟩⟩,⟨⟨(R Z189 u100 100),Z1648,Z3858,(R Z189 u100 100)⟩,⟨(R (R Z668 u69 69) u79 79),Z2268,Z4140,(R (R Z668 u69 69) u79 79)⟩,⟨(R u21 Z1078 21),(R u120 Z2837 120),(R u21 Z1078 21),(R u21 Z1078 21)⟩,⟨(R (R Z1363 u28 28) u59 59),Z3309,(R (R Z1363 u28 28) u59 59),(R (R Z1363 u28 28) u59 59)⟩⟩,⟨⟨Z471,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3886,Z471⟩,⟨Z793,Z2388,Z793,Z793⟩,⟨(R u21 Z1133 21),(R u57 Z2928 57),(R u21 Z1133 21),(R u21 Z1133 21)⟩,⟨Z1500,Z3432,Z1500,Z1500⟩⟩,⟨⟨Z521,Z1983,Z3952,Z521⟩,⟨(R u84 Z921 84),(R (R Z2456 u44 44) u64 64),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1216,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z1216,Z1216⟩,⟨Z1543,Z3563,Z1543,Z1543⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1558,Z3578,(R u65 Z25 65)⟩,⟨Z532,Z2011,(R (R Z4039 u42 42) u106 106),Z532⟩,⟨Z927,Z2484,Z927,Z927⟩,⟨(R u120 Z1223 120),(R (R (R Z3103 u92 92) u116 116) u123 123),(R u120 Z1223 120),(R u120 Z1223 120)⟩⟩,⟨⟨(R u65 Z118 65),(R Z1603 u79 79),Z3756,(R u65 Z118 65)⟩,⟨Z602,(R (R Z2195 u44 44) u59 59),(R (R Z4116 u42 42) u106 106),Z602⟩,⟨(R (R u84 Z1036 84) u92 92),Z2753,(R (R u84 Z1036 84) u92 92),(R (R u84 Z1036 84) u92 92)⟩,⟨(R (R Z1311 u28 28) u58 58),(R (R Z3236 u59 59) u64 64),(R (R Z1311 u28 28) u58 58),(R (R Z1311 u28 28) u58 58)⟩⟩,⟨⟨Z403,(R Z1658 u92 92),Z3864,Z403⟩,⟨(R u15 Z778 15),(R u101 Z2317 101),Z4153,(R u15 Z778 15)⟩,⟨(R u85 Z1103 85),Z2850,(R u85 Z1103 85),(R u85 Z1103 85)⟩,⟨Z1378,Z3321,Z1378,Z1378⟩⟩,⟨⟨Z488,(R u37 Z1913 37),Z3924,Z488⟩,⟨Z816,(R u15 Z2401 15),Z816,Z816⟩,⟨(R u85 Z1157 85),(R u121 Z2934 121),(R u85 Z1157 85),(R u85 Z1157 85)⟩,⟨(R u62 Z1513 62),Z3449,(R u62 Z1513 62),(R u62 Z1513 62)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u15 Z1569 15),Z3615,(R u1 Z43 1)⟩,⟨Z547,(R u36 Z2029 36),Z4056,Z547⟩,⟨Z956,(R Z2589 u116 116),Z956,Z956⟩,⟨(R u57 Z1239 57),(R u57 Z3117 57),(R u57 Z1239 57),(R u57 Z1239 57)⟩⟩,⟨⟨Z141,(R Z1627 u28 28),Z3763,Z141⟩,⟨(R Z614 u92 92),(R Z2219 u123 123),Z4124,(R Z614 u92 92)⟩,⟨(R (R (R u84 Z1041 84) u92 92) u116 116),(R u120 Z2792 120),(R (R (R u84 Z1041 84) u92 92) u116 116),(R (R (R u84 Z1041 84) u92 92) u116 116)⟩,⟨(R Z1335 u92 92),(R Z3263 u123 123),(R Z1335 u92 92),(R Z1335 u92 92)⟩⟩,⟨⟨(R u65 Z434 65),(R u36 Z1774 36),Z3875,(R u65 Z434 65)⟩,⟨(R u15 Z783 15),(R u62 Z2343 62),(R u15 Z783 15),(R u15 Z783 15)⟩,⟨(R u85 Z1108 85),(R u120 (R Z2907 u116 116) 120),(R u85 Z1108 85),(R u85 Z1108 85)⟩,⟨(R (R Z1392 u92 92) u123 123),Z3328,(R (R Z1392 u92 92) u123 123),(R (R Z1392 u92 92) u123 123)⟩⟩,⟨⟨Z499,(R u37 Z1959 37),Z3932,Z499⟩,⟨Z822,Z2413,Z822,Z822⟩,⟨(R u85 Z1170 85),(R u121 Z2943 121),(R u85 Z1170 85),(R u85 Z1170 85)⟩,⟨(R u62 Z1519 62),Z3500,(R u62 Z1519 62),(R u62 Z1519 62)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z1580,Z3663,(R u65 Z70 65)⟩,⟨Z565,(R u57 Z2076 57),(R (R Z4068 u42 42) u106 106),Z565⟩,⟨(R u84 Z969 84),(R (R Z2641 u116 116) u123 123),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R u57 Z1251 57),(R (R u62 (R Z3179 u58 58) 62) u64 64),(R u57 Z1251 57),(R u57 Z1251 57)⟩⟩,⟨⟨(R u84 Z175 84),(R (R Z1632 u28 28) u64 64),Z3825,(R u84 Z175 84)⟩,⟨(R Z643 u5 5),Z2255,Z4133,(R Z643 u5 5)⟩,⟨(R u85 Z1066 85),Z2823,(R u85 Z1066 85),(R u85 Z1066 85)⟩,⟨Z1339,(R u120 Z3299 120),Z1339,Z1339⟩⟩,⟨⟨Z459,Z1811,Z3881,Z459⟩,⟨(R u15 Z787 15),Z2383,(R u15 Z787 15),(R u15 Z787 15)⟩,⟨(R u21 Z1130 21),(R u120 (R Z2911 u116 116) 120),(R u21 Z1130 21),(R u21 Z1130 21)⟩,⟨(R u85 Z1487 85),Z3339,(R u85 Z1487 85),(R u85 Z1487 85)⟩⟩,⟨⟨(R u15 Z518 15),(R u37 Z1971 37),Z3945,(R u15 Z518 15)⟩,⟨Z903,(R Z2432 u79 79),Z903,Z903⟩,⟨(R u84 Z1213 84),(R u121 Z2976 121),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z1537,Z3524,Z1537,Z1537⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1588,Z3680,(R u1 Z104 1)⟩,⟨(R (R Z591 u28 28) u44 44),Z2170,Z4072,(R (R Z591 u28 28) u44 44)⟩,⟨Z980,(R Z2646 u123 123),Z980,Z980⟩,⟨(R u121 Z1274 121),Z3211,(R u121 Z1274 121),(R u121 Z1274 121)⟩⟩,⟨⟨Z284,(R Z1653 u92 92),Z3859,Z284⟩,⟨Z671,(R (R Z2270 u100 100) u106 106),Z4141,Z671⟩,⟨(R u21 Z1080 21),(R u120 Z2838 120),(R u21 Z1080 21),(R u21 Z1080 21)⟩,⟨(R (R Z1364 u28 28) u59 59),(R u120 Z3310 120),(R (R Z1364 u28 28) u59 59),(R (R Z1364 u28 28) u59 59)⟩⟩,⟨⟨Z473,(R u101 Z1889 101),Z3896,Z473⟩,⟨Z796,(R u15 Z2389 15),Z796,Z796⟩,⟨(R u21 Z1140 21),(R (R (R u57 Z2929 57) u58 58) u59 59),(R u21 Z1140 21),(R u21 Z1140 21)⟩,⟨(R u62 Z1504 62),Z3433,(R u62 Z1504 62),(R u62 Z1504 62)⟩⟩,⟨⟨Z522,(R u101 Z1985 101),Z3953,Z522⟩,⟨(R u84 Z922 84),(R (R Z2458 u44 44) u64 64),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u120 Z1217 120),(R (R Z3099 u116 116) u123 123),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R Z1550 u126 126),Z3564,(R Z1550 u126 126),(R Z1550 u126 126)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2713198 ok2713198)
