import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1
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
private def s2735175 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 138550679928886) (lf 57349) (lf 57349)) (lf 30239321546759) (lf 14966989007) (lf 3260675)) (node (node (lf 110512261111943) (lf 139653412798566) (lf 110512261111943) (lf 110512261111943)) (lf 106114751733905) (lf 1843357) (lf 3211591)) (node (lf 12147925125) (lf 12550824091) (lf 127008828350631) (lf 100065222246416)) (node (lf 6936696433977169445004) (lf 15369576645) (lf 2056403) (lf 12080930868))) (node (node (node (lf 872488965) (lf 14362001475) (lf 872488965) (lf 872488965)) (lf 92919941079177) (lf 5436416017) (lf 3178773)) (node (lf 918828892453707908) (lf 1387141674136010772) (lf 69825364451415) (lf 3408215)) (node (lf 87421443301511) (lf 106115557073053) (lf 827465) (lf 12886147096)) (node (lf 18144022470681) (lf 113812943986823) (lf 16980598971) (lf 1925155))) (node (node (node (lf 1006706695) (lf 123158724870216) (lf 1006706695) (lf 1006706695)) (lf 7315234853) (lf 14430134419) (lf 3277089)) (node (lf 7674638256168252850312) (lf 12282405033) (lf 140202699612319) (lf 3285391)) (node (lf 10330320810210796666888) (lf 106115691405471) (lf 2056427) (lf 92369446043676)) (node (lf 123708011454623) (lf 110514207752328) (lf 69827243532351) (lf 125355600674856))) (node (node (node (lf 7305658333200028598407) (lf 125359358771296) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 7449468967) (lf 6376087635) (lf 3424565)) (node (lf 29139004465171) (lf 16711688345) (lf 1859683) (lf 3391869)) (node (lf 87421711769747) (lf 17248559265) (lf 69826438291503) (lf 98966650126366)) (node (lf 1351717) (lf 12249124497688531337228) (lf 141304358969569) (lf 12080472116)))) (node (node (node (node (lf 9518817198302440767492) (lf 13423345736) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 88859811084653856798556166) (lf 16040714439) (lf 3416479)) (node (node (lf 110512261111941) (lf 16913358972) (lf 110512261111941) (lf 110512261111941)) (lf 3691405331) (lf 2072733) (lf 3424585)) (node (lf 47830433718291) (lf 33539064504349) (lf 127008761233574) (lf 117657408552976)) (node (lf 52231030448159) (lf 15369543813) (lf 137454121795762) (lf 1573027))) (node (node (node (lf 2483200005) (lf 15301640259) (lf 2483200005) (lf 2483200005)) (lf 792726454291169416) (lf 123709085556937) (lf 3424537)) (node (lf 87420906365063) (lf 846776247694688404) (lf 69825364418591) (lf 3359067)) (node (lf 100615985488019) (lf 9298023808194401697948) (lf 6778593321) (lf 117657945423896)) (node (lf 53328528793617) (lf 127008023109831) (lf 9372081034554964132026) (lf 16912449571))) (node (node (node (lf 2617434119) (lf 15772221512) (lf 2617434119) (lf 2617434119)) (lf 11879686285) (lf 1613973) (lf 3309861)) (node (lf 10403094675) (lf 16711688375) (lf 140202699514015) (lf 3391859)) (node (lf 1261025489527668744) (lf 106115691307167) (lf 8389500973) (lf 10469531676)) (node (lf 123708011454617) (lf 745551) (lf 1720444884026638398) (lf 136350717116456))) (node (node (node (lf 40133852209159) (lf 136354475212896) (lf 40133852209159) (lf 40133852209159)) (lf 11879702671) (lf 1827035) (lf 3408183)) (node (lf 29139004465157) (lf 1116992775226982552) (lf 1876069) (lf 3506557)) (node (lf 981871590655615122) (lf 581699) (lf 1144045712696983758) (lf 109961766567966)) (node (lf 29140078338053) (lf 1679557) (lf 141304224751809) (lf 139650057355316)))) (node (node (node (node (lf 1597573) (lf 15436611686) (lf 1597573) (lf 1597573)) (lf 127005875364007) (lf 16040714383) (lf 3383707)) (node (node (lf 6198790635083801870468) (lf 139654620758136) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 12282388627) (lf 69825498701915) (lf 3260747)) (node (lf 47830433718279) (lf 68723570810909) (lf 8121016421) (lf 138548129792016)) (node (lf 86441664369572614550765582) (lf 56630687899719) (lf 2056315) (lf 13423108168))) (node (node (node (lf 11074084997) (lf 1925187) (lf 11074084997) (lf 11074084997)) (lf 1925293) (lf 1728595) (lf 3244315)) (node (lf 927837190414786694) (lf 1396149973036711958) (lf 123710025162959) (lf 3440993)) (node (lf 118208171532423) (lf 69823216705591) (lf 8120770601) (lf 10201423896)) (node (lf 53328528744465) (lf 8486466157489704943750) (lf 208915598884924) (lf 98967321215016))) (node (node (node (lf 10134560903) (lf 123159664394326) (lf 10134560903) (lf 10134560903)) (lf 15906218149) (lf 1540282755446358038) (lf 3309863)) (node (lf 12013723795) (lf 12953493673) (lf 53332689952801) (lf 3408249)) (node (lf 17044376608787) (lf 140200551833775) (lf 130307497500845) (lf 123155772080156)) (node (lf 303139) (lf 1794253) (lf 140204578824383) (lf 12886376500))) (node (node (node (lf 22541666230281) (lf 15301697636) (lf 22541666230281) (lf 22541666230281)) (lf 16040452239) (lf 14967070875) (lf 3522875)) (node (lf 10537312403) (lf 4094124083) (lf 129757741858980) (lf 3408255)) (node (lf 10477894764999764770828) (lf 1630403) (lf 7449976881) (lf 126454441230366)) (node (lf 125905692598437) (lf 15906480269) (lf 1157564759124410560) (lf 109963377180726)))) (node (node (node (node (lf 1335443) (lf 16913006716) (lf 1335443) (lf 1335443)) (lf 8486322024707295297670) (lf 6510223439) (lf 3293455)) (node (lf 86321394720901) (lf 1387141674136125476) (lf 53332690001951) (lf 3359055)) (node (lf 47832446984199) (lf 139101174472891) (lf 8121016393) (lf 10939990040)) (node (lf 8191210140627843104918) (lf 56630687883271) (lf 8523833435) (lf 15301640227))) (node (node (node (lf 11074183301) (lf 16913031292) (lf 11074183301) (lf 11074183301)) (lf 1925307) (lf 1761491) (lf 3522845)) (node (lf 82209907429028706310520840) (lf 12819292327) (lf 123710025097375) (lf 3539297)) (node (lf 7896026202252887867526) (lf 69823216672799) (lf 1007723) (lf 139648178307096)) (node (lf 123705863954589) (lf 110514274869385) (lf 17249050861) (lf 13087604776))) (node (node (node (lf 13355835527) (lf 15772336214) (lf 13355835527) (lf 13355835527)) (lf 4228259887) (lf 122060220809366) (lf 3309867)) (node (lf 7748434236364146507923) (lf 16711590057) (lf 1585320401457250336) (lf 3539321)) (node (lf 10404368998033204142098) (lf 12953575585) (lf 1957999) (lf 138548935098396)) (node (lf 1351843) (lf 1053962173398220994) (lf 1153061708313116862) (lf 117659824472116))) (node (node (node (lf 92918464454791) (lf 139653278580836) (lf 92918464454791) (lf 92918464454791)) (lf 106114751783057) (lf 2072795) (lf 3309887)) (node (lf 10268876933) (lf 94905178124558541550665754) (lf 1892455) (lf 85771570872336)) (node (lf 10537361549) (lf 11953940561512599404548) (lf 1007667) (lf 139648580960286)) (node (lf 125906229436549) (lf 5302181903) (lf 3187075) (lf 126456051843126))))) (node (node (node (node (node (lf 155653) (lf 139650191573046) (lf 155653) (lf 155653)) (lf 56628540153895) (lf 16040730831) (lf 3293443)) (node (node (lf 92918464454789) (lf 16643981419) (lf 92918464454789) (lf 92918464454789)) (lf 3691421747) (lf 16980385997) (lf 3227975)) (node (lf 6641530511650192507012) (lf 16845856923) (lf 131407143297191) (lf 12886081552)) (node (lf 1302559) (lf 13490495621) (lf 1859795) (lf 12214255651))) (node (node (node (lf 1409359877) (lf 14362894422) (lf 1409359877) (lf 1409359877)) (lf 11342766217) (lf 6510223377) (lf 3277079)) (node (lf 17043571204103) (lf 12148170917) (lf 52232909938719) (lf 3424599)) (node (lf 100615985504407) (lf 139101174472877) (lf 827433) (lf 10201096216)) (node (lf 18144022470673) (lf 127008023060679) (lf 17114816731) (lf 1925283))) (node (node (node (lf 1543577607) (lf 125357748158536) (lf 1543577607) (lf 1543577607)) (lf 7315365933) (lf 14698569875) (lf 3293473)) (node (lf 7674638256168252833928) (lf 16711606453) (lf 140202699579599) (lf 3457393)) (node (lf 1261025489527685140) (lf 140200686117051) (lf 1941613) (lf 98966515908636)) (node (lf 106113677893785) (lf 114362699792520) (lf 1720444884832075870) (lf 126455112319016))) (node (node (node (lf 1122313) (lf 126458870415456) (lf 1122313) (lf 1122313)) (lf 4228243471) (lf 6376087579) (lf 3506485)) (node (lf 15944596496389) (lf 16711491737) (lf 106993846205060452603936802) (lf 3416479)) (node (lf 102815008792731) (lf 9445602264933595480224) (lf 140203773452495) (lf 100066161770526)) (node (lf 29140078370853) (lf 14027432133) (lf 141304358969537) (lf 15772057652)))) (node (node (node (node (lf 1106053) (lf 14362869846) (lf 1106053) (lf 1106053)) (lf 127005338443943) (lf 13893165199) (lf 3449251)) (node (node (lf 110511187435657) (lf 17046683755) (lf 110511187435657) (lf 110511187435657)) (lf 12282405043) (lf 1135030266031079580) (lf 3162443)) (node (lf 30238650343447) (lf 68723570860085) (lf 130857387475110) (lf 125353990062096)) (node (lf 52231030431771) (lf 8412634141899923931268) (lf 2039929) (lf 1335363))) (node (node (node (lf 4630814725) (lf 15302418532) (lf 4630814725) (lf 4630814725)) (lf 10994736881380318609442) (lf 114912724066449) (lf 3490073)) (node (lf 96217938927759) (lf 1499191) (lf 123710025195735) (lf 3318163)) (node (lf 118208171532435) (lf 9298023808194401632412) (lf 991305) (lf 123155503644696)) (node (lf 18143888220177) (lf 127008023044231) (lf 2072701) (lf 16912769148))) (node (node (node (lf 4764917767) (lf 136352864600136) (lf 4764917767) (lf 4764917767)) (lf 15906250925) (lf 14094467220) (lf 3211559)) (node (lf 12013707411) (lf 12282306713) (lf 9371954918371161194702) (lf 3506547)) (node (lf 10805780629) (lf 140200686117039) (lf 68726792429645) (lf 13087506460)) (node (lf 123708011454609) (lf 12175328519692063703106) (lf 141304358985967) (lf 138549740404776))) (node (node (node (lf 13745036271621) (lf 138553498501216) (lf 13745036271621) (lf 13745036271621)) (lf 12819226791) (lf 2056411) (lf 3424567)) (node (lf 10182728842672787832836) (lf 1116998272919339160) (lf 7315693605) (lf 3539325)) (node (lf 981886983818403986) (lf 680003) (lf 1076488969238724782) (lf 117658348077086)) (node (lf 55528894275589) (lf 15906480325) (lf 141304224555201) (lf 12886392886)))) (node (node (node (node (lf 1204359) (lf 1572971) (lf 1204359) (lf 1204359)) (lf 127005338427527) (lf 8781650092566125265038) (lf 3178761)) (node (node (lf 24740957921293) (lf 139654889193596) (lf 24740957921293) (lf 24740957921293)) (lf 12550824083) (lf 53332690034719) (lf 3293515)) (node (lf 47832447000599) (lf 68723570745373) (lf 991335) (lf 85772107743256)) (node (lf 122606218076311) (lf 47833655336967) (lf 8523849851) (lf 14362001443))) (node (node (node (lf 13221568645) (lf 16643981379) (lf 13221568645) (lf 13221568645)) (lf 1433763) (lf 6107619411) (lf 3277083)) (node (lf 927837191354310790) (lf 1396146124410372118) (lf 140202833862871) (lf 3473761)) (node (lf 118209782210711) (lf 69823216705567) (lf 893035) (lf 15771828248)) (node (lf 10625756950164884652048) (lf 1646665) (lf 208915598770236) (lf 100066832859176))) (node (node (node (lf 11208302727) (lf 125358687682646) (lf 11208302727) (lf 11208302727)) (lf 15906349229) (lf 1540278906820018198) (lf 3195179)) (node (lf 14161207443) (lf 12953493657) (lf 193520556818512) (lf 3424633)) (node (lf 32437673631771) (lf 140200551833759) (lf 1135037413930598604) (lf 125354795368476)) (node (lf 319523) (lf 1695939) (lf 1153061709118554334) (lf 12080144436))) (node (node (node (lf 40133852274697) (lf 15772450916) (lf 40133852274697) (lf 40133852274697)) (lf 8781505959783715618958) (lf 16846119067) (lf 3178813)) (node (lf 12147925139) (lf 4228341787) (lf 125909249589412) (lf 3441023)) (node (lf 10478020867438799962132) (lf 1728707) (lf 893009) (lf 10604077086)) (node (lf 125906229469349) (lf 1695823) (lf 1157564759124213952) (lf 117659958689846)))) (node (node (node (node (lf 1597587) (lf 17047224446) (lf 1597587) (lf 1597587)) (lf 1384489) (lf 5436448841) (lf 3522833)) (node (lf 95118293082253) (lf 1387141674136125460) (lf 69825498701903) (lf 3227987)) (node (lf 84023517546408279781031942) (lf 106115557138605) (lf 8121016361) (lf 92369177608216)) (node (lf 8191210140627843104910) (lf 98531217785703672605851654) (lf 8523833403) (lf 15302156388))) (node (node (node (lf 13221798021) (lf 17046683715) (lf 13221798021) (lf 13221798021)) (lf 1053944579064430754) (lf 1794259) (lf 3440927)) (node (lf 6493974569610265067656) (lf 12282290327) (lf 140202833862815) (lf 3228003)) (node (lf 1253401) (lf 69823216607263) (lf 1941739) (lf 86871887822876)) (node (lf 88521357598865) (lf 114362699792580) (lf 16980484285) (lf 109962437656616))) (node (node (node (lf 11208417415) (lf 136353804124246) (lf 11208417415) (lf 11208417415)) (lf 7449485359) (lf 118211594469526) (lf 3326251)) (node (lf 1220629) (lf 16711590041) (lf 193520556703776) (lf 3187075)) (node (lf 10404369013426501156891) (lf 17248559295) (lf 8523735143) (lf 139648446742556)) (node (lf 1368227) (lf 1679437) (lf 1148555359906676926) (lf 123157382692916))) (node (node (node (lf 110510650499207) (lf 15435915366) (lf 110510650499207) (lf 110510650499207)) (lf 106114751766697) (lf 1794205) (lf 3350935)) (node (lf 12147957909) (lf 12819341499) (lf 6912794663) (lf 86871082516496)) (node (lf 10805813397) (lf 13758963909) (lf 679987) (lf 11274616867)) (node (lf 6641602578041397330052) (lf 7449731087) (lf 3195139) (lf 12214689846))))) (node (node (node (node (node (lf 548869) (lf 1572931) (lf 548869) (lf 548869)) (lf 30239724199943) (lf 14027448463) (lf 3326211)) (node (node (lf 110510650499205) (lf 16644923512) (lf 110510650499205) (lf 110510650499205)) (lf 3959857203) (lf 2072781) (lf 3293511)) (node (lf 1237015) (lf 9224227824150620029082) (lf 130857387704518) (lf 9664225296)) (node (lf 34636831121435) (lf 125907571875973) (lf 1859763) (lf 12215148598))) (node (node (node (lf 2483101701) (lf 15033172035) (lf 2483101701) (lf 2483101701)) (lf 11879653541) (lf 123709085573321) (lf 3375385)) (node (lf 25840603766799) (lf 12148170901) (lf 69825364451359) (lf 3490135)) (node (lf 118208171548823) (lf 139101174472861) (lf 8121000009) (lf 13087473688)) (node (lf 53328528793629) (lf 118210990497927) (lf 17114816699) (lf 16643981347))) (node (node (node (lf 2617319431) (lf 126457259802696) (lf 2617319431) (lf 2617319431)) (lf 11879686309) (lf 1728709) (lf 3178789)) (node (lf 82814444134824463330082835) (lf 12953510057) (lf 122609976598687) (lf 3482023)) (node (lf 1261021641035644936) (lf 106115691372703) (lf 8389501029) (lf 100066027552796)) (node (lf 106113677893777) (lf 114362699776136) (lf 1720444884832075838) (lf 11275165736))) (node (node (node (lf 13745036271623) (lf 15033262176) (lf 13745036271623) (lf 13745036271623)) (lf 7449600047) (lf 8255135771) (lf 3522869)) (node (lf 29139004497941) (lf 864791196094234776) (lf 15504023779) (lf 3441021)) (node (lf 120407194837147) (lf 1597507) (lf 140203773452463) (lf 12886196254)) (node (lf 29139809902597) (lf 1712333) (lf 141304358772929) (lf 136351522422836)))) (node (node (node (node (lf 1204357) (lf 15033958496) (lf 1204357) (lf 1204357)) (lf 127005875314855) (lf 16040845519) (lf 3514795)) (node (node (lf 110512261177481) (lf 17047576702) (lf 110512261177481) (lf 110512261177481)) (lf 12148170899) (lf 1826911) (lf 3195211)) (node (lf 47830836387863) (lf 33538661785629) (lf 1071983720075411622) (lf 126453501706256)) (node (lf 86440483642843358226989070) (lf 1630279) (lf 3080313) (lf 1597603))) (node (node (node (lf 9463472261) (lf 15435874371) (lf 9463472261) (lf 9463472261)) (lf 1433773) (lf 1008921229322191048) (lf 3522841)) (node (lf 113810124972175) (lf 34638307680279) (lf 140202833862875) (lf 3375457)) (node (lf 118209782145171) (lf 9298023808193998979228) (lf 991273) (lf 125354526933016)) (node (lf 53328528777241) (lf 7896134315035445444742) (lf 208915598884972) (lf 17046683683))) (node (node (node (lf 4765048839) (lf 138551887888456) (lf 4765048839) (lf 4765048839)) (lf 12684992677) (lf 1761367) (lf 3227943)) (node (lf 14161191059) (lf 16711606441) (lf 9371954918371161129118) (lf 3252619)) (node (lf 720660063086346376) (lf 140200686117023) (lf 139104127590605) (lf 109961632350236)) (node (lf 8265006124671490523280) (lf 1695949) (lf 141304358887647) (lf 139649252048936))) (node (node (node (lf 22541666164741) (lf 139653010145376) (lf 22541666164741) (lf 22541666164741)) (lf 16040452263) (lf 1794203) (lf 3506487)) (node (lf 99516071190675) (lf 1531963) (lf 13134568224772871192612) (lf 3359103)) (node (lf 1286173) (lf 811075) (lf 1144045712696787118) (lf 123155906297886)) (node (lf 88255274378863047984037892) (lf 1941709) (lf 141303956119745) (lf 12214362166)))) (node (node (node (node (lf 1335431) (lf 1925312) (lf 1335431) (lf 1335431)) (lf 127005875298439) (lf 1712209) (lf 3326217)) (node (lf 42333143965709) (lf 6863008549520194945170) (lf 53332690001999) (lf 3342667)) (node (lf 47832446984211) (lf 11658617006051033448476) (lf 843849) (lf 86871619387416)) (node (lf 7010483411371519295630) (lf 56630687948871) (lf 8389615707) (lf 14362632278))) (node (node (node (lf 10000375941) (lf 16644595832) (lf 10000375941) (lf 10000375941)) (lf 1532079) (lf 5839151123) (lf 3293467)) (node (lf 1187857) (lf 1396149973036613654) (lf 123710025162911) (lf 3490145)) (node (lf 118209782145159) (lf 34638307647519) (lf 909419) (lf 136349643374616)) (node (lf 88521357631633) (lf 12101424440460528091144) (lf 17249050875) (lf 12886278184))) (node (node (node (lf 13355786375) (lf 126458199326806) (lf 13355786375) (lf 13355786375)) (lf 15906218125) (lf 1540282755446259734) (lf 3244331)) (node (lf 12013756563) (lf 16711688373) (lf 193520556818464) (lf 3449251)) (node (lf 50029859676187) (lf 9371810785588751548574) (lf 1067481769849749676) (lf 126454307012636)) (node (lf 417827) (lf 1794255) (lf 1153061709118554302) (lf 13087703092))) (node (node (node (lf 40134926082057) (lf 136354743648356) (lf 40134926082057) (lf 40134926082057)) (lf 106114751783081) (lf 1843419) (lf 3211583)) (node (lf 86321931657349) (lf 8254906427) (lf 1062975421309026468) (lf 3506559)) (node (lf 10478020867438799912972) (lf 1859779) (lf 1657385143260282928) (lf 136350046027806)) (node (lf 125905424130181) (lf 5436465223) (lf 1157563659344150720) (lf 123157516910646)))) (node (node (node (node (lf 873787397950718084) (lf 13422362691) (lf 873787397950718084) (lf 873787397950718084)) (lf 22542605918217) (lf 6510223437) (lf 3358995)) (node (lf 112710479126669) (lf 1387137825643986964) (lf 53332689936415) (lf 3277139)) (node (lf 87421443301523) (lf 106115557138589) (lf 6912811049) (lf 98966247473176)) (node (lf 8191210140627843072142) (lf 118211393167559) (lf 17114833147) (lf 15435874339))) (node (node (node (lf 7231862348606289805445) (lf 17047249022) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 4094009381) (lf 1728659) (lf 3490079)) (node (lf 7674566190327676371080) (lf 855784546461073558) (lf 140202699612375) (lf 3342691)) (node (lf 18143619768341) (lf 11732412989545260630046) (lf 1958123) (lf 10469269532)) (node (lf 106113677910169) (lf 936859236700815496) (lf 1153060609606910140) (lf 117659019165736))) (node (node (node (lf 13355901063) (lf 138552827412566) (lf 13355901063) (lf 13355901063)) (lf 4228243495) (lf 122060220711062) (lf 3375413)) (node (lf 15944596496403) (lf 12953395353) (lf 17248821457) (lf 3219847)) (node (lf 10404369013426366930962) (lf 12953559217) (lf 8523735119) (lf 10603487262)) (node (lf 1466531) (lf 7315529805) (lf 141304359002361) (lf 125356405981236))) (node (node (node (lf 92919001325703) (lf 136354877866086) (lf 92919001325703) (lf 92919001325703)) (lf 97318390276241) (lf 1843405) (lf 3547567)) (node (lf 10537312389) (lf 12685107355) (lf 61029808136231) (lf 92368640737296)) (node (lf 10537312397) (lf 125907840344261) (lf 1666398938913718322) (lf 11275624488)) (node (lf 1368103) (lf 100949364644900102929432590) (lf 3227907) (lf 15772074038))))) (node (node (node (node (node (lf 155655) (lf 1597632) (lf 155655) (lf 155655)) (lf 56628540203047) (lf 14966972615) (lf 3350935)) (node (node (lf 110511187370117) (lf 16912449643) (lf 110511187370117) (lf 110511187370117)) (lf 3557187603) (lf 1679517) (lf 3375433)) (node (lf 30238247673875) (lf 1548349) (lf 130857387704486) (lf 109960827043856)) (node (lf 34636831121431) (lf 15369609413) (lf 1728691) (lf 1572899))) (node (node (node (lf 2483134469) (lf 15033983072) (lf 2483134469) (lf 2483134469)) (lf 11342749833) (lf 114912858284177) (lf 3408153)) (node (lf 9961593105864873598982) (lf 12148056213) (lf 69825364418639) (lf 3539287)) (node (lf 118207768879239) (lf 139100905971869) (lf 8120999977) (lf 109961363914776)) (node (lf 53328528793625) (lf 127007083520135) (lf 16846119099) (lf 16644333688))) (node (node (node (lf 4764803079) (lf 13422649416) (lf 4764803079) (lf 4764803079)) (lf 12685025453) (lf 14161584277) (lf 3227941)) (node (lf 10134659219) (lf 12953510041) (lf 140202699579551) (lf 3359091)) (node (lf 1261025489527685128) (lf 140200686117047) (lf 8389501005) (lf 12886179868)) (node (lf 123708011454621) (lf 630851) (lf 1720444884831944766) (lf 15771959336))) (node (node (node (lf 22541666164743) (lf 15772418144) (lf 22541666164743) (lf 22541666164743)) (lf 12819243183) (lf 12765696389844703002650) (lf 3359031)) (node (lf 29138736029701) (lf 1116998272919437464) (lf 8634112179769926238370) (lf 3473789)) (node (lf 837756402579759250) (lf 565315) (lf 131407143362735) (lf 10603749406)) (node (lf 55528894308389) (lf 15906513101) (lf 141304224751841) (lf 138550545711156)))) (node (node (node (node (lf 1335429) (lf 15302393956) (lf 1335429) (lf 1335429)) (lf 127004935774343) (lf 14966972559) (lf 3547567)) (node (node (lf 110512261243017) (lf 138555109113976) (lf 110512261243017) (lf 110512261243017)) (lf 12550856883) (lf 53332690034775) (lf 3244363)) (node (lf 30238247673863) (lf 68723570810925) (lf 843877) (lf 136349106503696)) (node (lf 86441664369572614550798358) (lf 47834058006599) (lf 2097401) (lf 13422362659))) (node (node (node (lf 10000343173) (lf 15436636262) (lf 10000343173) (lf 10000343173)) (lf 1532077) (lf 1008921229322190992) (lf 3195163)) (node (lf 113810124955783) (lf 1396149973036711974) (lf 123710025195679) (lf 3408225)) (node (lf 100615985488007) (lf 1564735) (lf 598057) (lf 126454038577176)) (node (lf 53328528777233) (lf 8486430125394151096454) (lf 1711436586065690684) (lf 17046986878))) (node (node (node (lf 9597689991) (lf 139651399532616) (lf 9597689991) (lf 9597689991)) (lf 11611185293) (lf 1540282755446358086) (lf 3260711)) (node (lf 10403111059) (lf 16711606425) (lf 1843297) (lf 3375481)) (node (lf 1269787) (lf 140200551866551) (lf 139104127590573) (lf 117658213859356)) (node (lf 1335331) (lf 1679555) (lf 141304358887615) (lf 100067638165556))) (node (node (node (lf 40133852209157) (lf 126459138850916) (lf 40133852209157) (lf 40133852209157)) (lf 16040583343) (lf 16846151899) (lf 3522871)) (node (lf 10268876947) (lf 4228358203) (lf 129757741859012) (lf 3383707)) (node (lf 33537319477275) (lf 1614019) (lf 7449976913) (lf 125354929586206)) (node (lf 95119098552453) (lf 1679501) (lf 1157564759124410592) (lf 13087719478)))) (node (node (node (node (lf 1597575) (lf 16644571256) (lf 1597575) (lf 1597575)) (lf 6715398561535624495238) (lf 5436465225) (lf 3244301)) (node (lf 9887797121270329483268) (lf 1482805) (lf 69825498701911) (lf 3457357)) (node (lf 47832447049751) (lf 106115557187741) (lf 843817) (lf 10200834072)) (node (lf 8191075032088930599054) (lf 47834057990151) (lf 8389615675) (lf 15033720928))) (node (node (node (lf 11074117765) (lf 16912449603) (lf 11074117765) (lf 11074117765)) (lf 1925295) (lf 12470404365078690807826) (lf 3490077)) (node (lf 44531361882121) (lf 12282388647) (lf 140202833862863) (lf 3514795)) (node (lf 6715326495144419672198) (lf 69823216672815) (lf 876643) (lf 138548666662936)) (node (lf 106113677910173) (lf 114912455614661) (lf 139105067180221) (lf 11274838056))) (node (node (node (lf 11208351879) (lf 14362173526) (lf 11208351879) (lf 11208351879)) (lf 1433647) (lf 122060220809414) (lf 3260715)) (node (lf 14161240211) (lf 12148088985) (lf 1585320401457250336) (lf 3506553)) (node (lf 10404224882845128286226) (lf 9371810785588483047582) (lf 1135037413930401964) (lf 136349911810076)) (node (lf 811043) (lf 1794243) (lf 1153061709118423230) (lf 109963242962996))) (node (node (node (lf 79791760605864921497911300) (lf 138553766936676) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 97318524493969) (lf 16980386011) (lf 3277119)) (node (lf 10537345173) (lf 8254873627) (lf 129757741613220) (lf 3539327)) (node (lf 10537361557) (lf 1613893) (lf 1007699) (lf 138549069316126)) (node (lf 125906229502117) (lf 7449731143) (lf 3162371) (lf 125356540198966)))) (node (node (node (node (lf 1089541) (lf 13423370312) (lf 1089541) (lf 1089541)) (lf 11342766245) (lf 6510223433) (lf 3490067)) (node (lf 918828891648401540) (lf 11363464594523139899412) (lf 69825498701855) (lf 3359063)) (node (lf 118207768879251) (lf 139101174472885) (lf 991333) (lf 100065759117336)) (node (lf 1318945) (lf 127007486189767) (lf 16980599003) (lf 15436374118))) (node (node (node (lf 1105927) (lf 117661166649416) (lf 1105927) (lf 1105927)) (lf 3020201997) (lf 14698602707) (lf 3522847)) (node (lf 7674638256168252850316) (lf 12953510069) (lf 122610245099679) (lf 3424613)) (node (lf 18143619751945) (lf 11732696719070832476190) (lf 1925347) (lf 10940022812)) (node (lf 106113677910161) (lf 936859236700815496) (lf 2089087) (lf 123156577386536))) (node (node (node (lf 13356032135) (lf 139652339056726) (lf 13356032135) (lf 13356032135)) (lf 3154436111) (lf 999917328870719638) (lf 3391797)) (node (lf 29138736029715) (lf 16711688361) (lf 1153045214564843680) (lf 3375485)) (node (lf 10404369013426501148690) (lf 17248559281) (lf 8523735087) (lf 92369580261406)) (node (lf 1859747) (lf 7315496973) (lf 141304359002305) (lf 126455917625396))) (node (node (node (lf 110511187370119) (lf 138553901154406) (lf 110511187370119) (lf 110511187370119)) (lf 106114751766673) (lf 2072801) (lf 3227973)) (node (lf 12147990677) (lf 12819325083) (lf 131407143526599) (lf 98965710602256)) (node (lf 12684861581) (lf 112713432342661) (lf 2056419) (lf 12080021539)) (node (lf 30239724216359) (lf 14027448519) (lf 3252619) (lf 136351656640566))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x113a44ac391089d 0x1fe244bc395092a 0x12243ab48998a26 0x18a436a86b09137) (w 0x171a44fc4d5113b 0x228e19c88a18b26 0x936126824f0301 0xd0e1a1834b0475)) (q (w 0x721a5c5770b8d 0x1152452c07f010e 0x229e31286110d3e 0x1152454c499028e) (w 0x130c22b48ab8932 0x22be377869e915b 0x1894458c6ef0ccd 0xa0c0a182b11167))) (q (q (w 0x22de24f88a2916b 0x1abc45cc6e30dc1 0xaba45ec5ad1177 0x7b4115833703fe) (w 0x17e42ff86450caa 0x191600485f70bfa 0x141a058c2710161 0x16042e948bf8b0a)) (q (w 0x171c2bc82b09183 0x1834379866d1187 0x231635186a50c16 0xac2463c57b08a1) (w 0x232e08b88c98506 0x1bb2466c12508b1 0x234636f88cf8dde 0x1172469c11708a5)))) (q (q (q (w 0x112a46ac4b1073a 0x236608088d78706 0x22aa46dc0e50535 0x1b0432748ab821a) (w 0x205c17187b48c9f 0x17a42f3880c91bb 0x21ac2f6881891bf 0xb4c3da48df91be)) (q (w 0xd2411d48e185ae 0x1bbc36748e38682 0x2372472c58d0dda 0x177440c48e785c2) (w 0x17a440d48e98bc6 0x1f22475c8e91126 0x237646e88e705ba 0x1bb4476c6ef0d59))) (q (q (w 0x1844363857c91df 0xb5c16d87c88d8f 0x23ce2ee858e91e3 0x205a47ac6d50cc1) (w 0x23ac44788910bbe 0x23e6458865c91ef 0x23ee3da82cb0fd5 0x23ec16382dd0f65)) (q (w 0x1c6c162872091f7 0x1a7a47dc8fb0e3e 0x83428448ed91da 0x142247fc3a311fb) (w 0x1adc35a49018746 0x119417b815e9207 0xbde35784d682bf 0x1cd2232c3a308b5))))) (q (q (q (q (w 0x237438d872105be 0x241e25a8458920b 0x113c484c5770b85 0x243637186ae9217) (w 0x238438d82d10e41 0x1ec417187e4921f 0x16742de48f191e2 0x244e1d2845c9223)) (q (w 0x1b743174915898e 0x245e13d823a8c5f 0x1ec248cc2830539 0x183431b491b81f6) (w 0xc34184822a8c6f 0x247e07d87e8923b 0x1ad42c6860d0dad 0x1ad635684d88c1b))) (q (q (w 0xf2c32c86ab0d25 0x3cc00e49218456 0xfe41fd890a9247 0xfee1d2801c87f3) (w 0x196e11586070cb5 0x1b42485c0f70299 0x1634492c65f0dc6 0x2332494c919124f)) (q (w 0x121c1ec48cd898e 0xf8c1e1492b88f6 0x1b8c32f492d8782 0x1e9c41a801c925f) (w 0x24c635b8662906b 0x1cb2499c3a508b5 0xd3c11d49358a3e 0xfee1b883fa869f)))) (q (q (q (w 0x244a49bc6d50da5 0x196411549398956 0x11a41f483d88cb3 0x24f61a584509277) (w 0x24fe1d4839f107d 0xb5410b82350529 0x20244a0c1db05be 0xf64235858901a2)) (q (w 0xaec424844b07d2 0x184433382b29287 0x16a24a3c65d128b 0x85c2c4823508d6) (w 0xb7c2f185e91282 0xaec4a180c71012 0x10e442481db08b2 0x23d437249438b1e))) (q (q (w 0xc442d8829b11eb 0x178c404494981ca 0xa0c4a48593109e 0x253636a86e49297) (w 0xa844a7c8f50b61 0x1eec2c481e70b22 0x252c3f882cd056e 0x404491494b8622)) (q (w 0x36c4a587d71247 0x2134277844b1086 0xf6424283ed07d2 0x24ac3a6858f08d2) (w 0x250c0ed88490872 0x140402f8371075a 0x252e16f880a9287 0x217c42e85930b61)))))) (q (q (q (q (q (w 0x1b9440585e30bd2 0x79c15086610c16 0x202a4a8c94b0f7a 0x254e188885d0bd2) (w 0x112c21d83ed07b1 0x87c12881fb0072 0x214c1c084ef09e6 0x1f64072895312a2)) (q (w 0x25462c7885903b6 0xcac1e280310551 0x741bd848507ca 0x161c21d843d07b2) (w 0x161e23585888657 0xdec00e83d9051a 0x248c195844b0706 0x85c11682350657))) (q (q (w 0x254416a82d90586 0x254642c81db02da 0x254e4a8892b0e9d 0x25561bd83e50789) (w 0x10ec21e83d9114a 0x11ac2ed85f2914b 0xdec1ec846908f2 0x22961b888a50896)) (q (w 0x229407c80ef0039 0x6bc26b48a586e2 0x255e03183c489af 0xe242254959882a) (w 0x257621c845892b7 0x162249dc93b0895 0x24ec22c495f8b6a 0x258e2c5890492c3)))) (q (q (q (w 0x65420384710995 0xe7c45244cb833a 0x2296281805f03b6 0x1cb44b2c38109e5) (w 0xf624b3c1e103ce 0x169c2c449698876 0x8d4495832a8b4f 0xa62195c217045a)) (q (w 0x1ce24b5c311129e 0xb944b585e30b26 0xa0c155821b12ce 0x88c4aa49678e3a) (w 0x1c824b5c9670e36 0x25ac39b896d8bd2 0xb64161832a92d7 0x1c82195c1db05aa))) (q (q (w 0x25c638f896f8592 0xa6a4b5c58f12d6 0x259c48249738af6 0x163c2c584790e6e) (w 0x11ac2c482b70e3e 0xcac4b583d90876 0xdc41cf892b0e26 0x259e399850100be)) (q (w 0x25824b5c65f0541 0xb944a080d10196 0x16a24a0c439056e 0xb9410b85e3046a) (w 0x14bc38d496183b6 0x25de1b8892a92eb 0x259c4bcc52f0e4d 0x1c6a4b3c58b120a))))) (q (q (q (q (w 0x1b54351497992f2 0x1a224bdc6f30d47 0x16742e946898daa 0x1bcc36a866a92fb) (w 0x195436685fc8cd7 0x9442ab497f8012 0x134a4c0c4ef09e6 0x16c245ec547117a)) (q (w 0x16c24c1c6090dc2 0x261e26d89859176 0xa624c4c3891301 0x1b842d7498b8506) (w 0x263e24b844e931b 0xaba4c8c54d09dd 0x181c30249938506 0x181e14680d88c0b))) (q (q (w 0x134a4cac28f0b11 0x266637a89979206 0x19b4352c6b70d49 0x267606781389337) (w 0x197a4cfc59f0b11 0x243614d84db121a 0x136a4d0c1e10539 0x15143fb49a39176)) (q (w 0x269e20f84da934b 0x150c2a284ef101d 0x261426a49a98b5a 0x26ae47684d4930b) (w 0x8ea4d6c1a71156 0x266c15949af8b4a 0x44c14184551337 0x26ce297884e9363)))) (q (q (q (w 0x26c24dac52f0f61 0x14bc3da49b7892e 0x22a608688a89373 0x26362a186091319) (w 0x26c63f589b10fa1 0x524316c60f0c59 0x26f621184d89377 0x224dfc41509b5)) (q (w 0x13ba4e0c5ff0bfa 0x14bc3e049c387da 0x271e0388146938b 0x8ea337c60f0cdd) (w 0x183c332420b8416 0x19964bf822a8c1f 0x8aa4bfc5430b59 0x15dc2d649c98caa))) (q (q (w 0x1a3e34783ca9397 0x522361c6c50d85 0x154427849cd80c6 0x197c3718626939f) (w 0x274e291884293a3 0xa524eac9b91011 0x108c38340d581aa 0x14bc3d949d7883e)) (q (w 0x276e2a784f093b3 0x1d1a4eec10b0569 0x17dc00449df835a 0x5840cc45f78bf2) (w 0x27860d684d48bf3 0x44c141899b08a5 0x2796082845493c7 0x26ba4d6c4991359))))))) (q (q (q (q (q (q (w 0x13042ed49af8a82 0x79c279880e93cf 0x69c45449e983c2 0x41406d81429153) (w 0x125c4d5898e93d7 0x27be2ce85d493db 0xa724f8c5790b85 0x27d60a489f393a2)) (q (w 0x27de3de852f107d 0x202a4fcc2830565 0x1ab426d49fb892e 0xa5411c83d893fb) (w 0xfa406884790473 0x16224ffc44b12be 0x16d424284790472 0x10e422c89ff018e))) (q (q (w 0x14040ed83710752 0x16d64a8874e8473 0x12342f4823913f5 0x24fc4a9883e8473) (w 0xdc442c87bd0a5e 0xaec4ae850100be 0x123424b8239041a 0x24fe24487408473)) (q (w 0x27124a8c52f1011 0x17a44ea49538a42 0x257a4e2c20d0b1e 0x148c439495f92d2) (w 0x257c29d84ef12d3 0x25a44af49fb890a 0x1ed44fd837b0702 0x83415b89c5073e)))) (q (q (q (w 0x163c2f4850106e2 0x16d41c689b092bf 0xe8c1cf88151256 0x140402f81fd06e2) (w 0xa6a2dac5e90472 0x17f42ff8655123a 0x43c19b806f0012 0xacc1578149020e)) (q (w 0x182c333865f0c52 0x1abc35886110c12 0x39420f84d90d5a 0x1fac3e888090506) (w 0x1d1c3c388051026 0x17a411c81fd13be 0x1d1211cc5b50912 0x257c11c45b58912))) (q (q (w 0x1d6a11cc9670b1e 0x8e447545fd8912 0xcaa11cc58f0b56 0x140402f8371073e) (w 0x8e42f489510657 0xb0c10b45ff8b1e 0x86c2ff82370c53 0x17fe11c805f03b6)) (q (w 0x8e42ff82d90f69 0x135211cc58f0bd2 0x15ec15945ff8d5a 0xe24279465588a6) (w 0x2476297884c8d63 0x199e333869f0ca9 0xcac4afc2d913a9 0xb6431482d5046e))))) (q (q (q (q (w 0x176a195c05f03b6 0x39c0a4462986a6 0x205449587469363 0x24ac2978740938b) (w 0x271416f8217046e 0x27ee02f81db06e2 0x206416f852f0f95 0xa0c4fd894913ff)) (q (w 0x1624235896093f7 0x1fac4b0c2df1282 0x17c1b889fb0ffa 0xb7c40c49fb8872) (w 0x164c2c488891282 0x10e44a189fb0b22 0x17c1b883a30752 0xcac11c89670a02))) (q (q (w 0x21744db88009113 0x27ee42c89769283 0x27ec1cf82df13ed 0x26dc4a4880b0e9e) (w 0x22244a085930506 0xe340fe89670472 0x1c0414080c0936f 0x18c039819f0f66)) (q (w 0x107c1da84d90a5e 0xe7c4c087f106ee 0xe341e6840b07fe 0x27ee35686870ffa) (w 0x1d142a183110b5d 0xeb41c0892b09de 0x17c1b886df13f6 0x1ff411c89670a02)))) (q (q (q (w 0x132c205892a93f7 0xcbc4a48745036e 0x22843b1857b020a 0x1bb4455898f08aa) (w 0x133c1c683710d3e 0x125c3fe85930b7e 0x14843f844cb8fe6 0xc443a28977073e)) (q (w 0x27ec3fb89a50b5e 0x17cc26586110dbe 0x25042c985bf099e 0xe340fe89670472) (w 0x26dc3f984970ffa 0x15e42d844cb9112 0x197c370869f8536 0x1bb635786e18c12))) (q (q (w 0x132c40185e30fd5 0x199c30889fc8ffb 0xa6a444c113083e 0x13c2495c62b1262) (w 0xed4407813f1342 0x16b41bb85430a8a 0x202420f84db1352 0x1ab436f8977073e)) (q (w 0x18443a3865d0d0e 0x44c2bb86671292 0x14040fe838d13c6 0x206440a828312ce) (w 0xc4448649318472 0x271420f89df01ca 0xe8c1d4880912ee 0x206440a89311016)))))) (q (q (q (q (q (w 0xa0c11c896706e2 0x107c427490d8ffa 0x217c35783a309b6 0x15dc32f89e30c12) (w 0x39418889490536 0x213a32fc283071a 0xea41cf885f1112 0xe3432f875b12ee)) (q (w 0x197e446896703fa 0x7841da813f0539 0x21e44c084f106ee 0x1b7c2d685430a8a) (w 0x199c308865d0d0e 0x278c089841f0aee 0xea41cf885f109e 0x6b43ad8977079a))) (q (q (w 0x178c475888d0cbe 0x132c3fe8283121a 0x259c28081fd071a 0x23b426c413f8472) (w 0x14bc3e644cb88aa 0x132e24b84ca8c23 0x17ca32fc2c9027d 0x197c11c8687899e)) (q (w 0x22261cf89d48ffb 0x20544b389df12ee 0x1984150490d841a 0x1b941bd860b13d2) (w 0x16442d185b107b2 0x27a44b5460b902a 0xf64357837b0c12 0x176c24684c109aa)))) (q (q (q (w 0xc444d687650c16 0x25dc1d6874701ca 0x1ff448682b91112 0x17c1c683711016) (w 0x20544b385010a06 0x4fc106865f0f6a 0x189c2c889828573 0x39418881490b12)) (q (w 0x271403a89df056e 0xea421c880912ee 0x20543da82b90746 0x259c28083710cbe) (w 0x206215cc13f041a 0x4fc11c82b90592 0x1ef424b87cc8573 0x10f414885888a07))) (q (q (w 0x3c40b080d88c13 0xae44da87d681b3 0x672305c39f0656 0xcbc3b0819b133a) (w 0x132c462819f034e 0x1fa424b841f08aa 0x1f643e781130bc6 0x83409f87d70fa2)) (q (w 0x259c02f838d0c16 0xea420584070656 0x1ae2205c58f073e 0x24ec26a80db1376) (w 0x1ec422c8075091a 0xeb421c82cd0576 0x182e3f1805f06e2 0x6b430589610fa1))))) (q (q (q (q (w 0xae43f189770e86 0xdc41d684391286 0xcac11c89670a02 0x8e602f840b0b1e) (w 0x125c3f485e30fa1 0x1bbc0d686ad09aa 0x44c4bb86670e86 0x4fc3e787d90fc6)) (q (w 0xcac4b3838d03fa 0x8e41d1840b0b1e 0xb2419587d0827f 0x198c34f413f827e) (w 0xae409f42398dd2 0xb843e8413f8b1e 0xb3c09f42b985b6 0x102e29787f08657))) (q (q (w 0x239c2c785e912a1 0x213a280c13f0b16 0x9ac452460b8c22 0xb8c1708217046e) (w 0x17c0ed85010b1e 0x8de195813f099e 0x16fc195c2e10be5 0xf542454501899e)) (q (w 0x1404475465f879a 0x8de2c78237027e 0x16b2280c0c9032d 0x133c19546618a8a) (w 0x8de11b85ab027e 0xcae18183010b11 0x199e2a4830f0b5d 0x1d1a34fc8ed09a5)))) (q (q (q (w 0x22944a847e38622 0xb8c473821704d6 0x162c0ed8815059e 0x178c09f84cf00be) (w 0x15dc227413f846e 0xca4117832c846f 0x4fe09f858e84d7 0x206a194c8f90535)) (q (w 0x163c09f886d0bda 0x1ff61f584f0865b 0x2032444c0870789 0x178409f88a58bc6) (w 0x2102196c58f065a 0xc41e248e78a5e 0x2436291886091f3 0x112a498c29705c9))) (q (q (w 0x156c2e1493b8872 0x54c0aa89209283 0x250e272850882ab 0x116a4b0c4b108ad) (w 0x25ae09689678882 0x8ea4bbc43908b5 0x175a18bc3170642 0x10242b643218976)) (q (w 0x248e1b88922933b 0x1afa4d0c4e50a0d 0x29433246bf8daa 0x6440a981510146) (w 0x1d82051c1a3031e 0x15142d740a5869a 0x7f41c6850882a7 0x16c44a686d28ccb)))))))) (q (q (q (q (q (q (q (w 0x1b5645786ce8da7 0x14224a6c1630609 0x3ec22549a580aa 0x224d6c4391353) (w 0x24c0aa46058c0a 0x24e0d1817302ea 0xd3a0aac0a90181 0xe9c1e1434f86a2)) (q (w 0x104e056841286a3 0xc6619183190475 0x14124dbc51710f9 0x92c27849bb89ca) (w 0x18fe33e863e938b 0x175a4eac5930b89 0x15e42c882b1065e 0x27a625488a093c7))) (q (q (w 0xa52058c4110161 0x15042d4429583ba 0x15a629e85688a83 0x15aa1d8c3710761) (w 0xdc41d7456b8a7a 0x139e1ba84e6875f 0xe2a1d6c3710759 0x76c10b438b86de)) (q (w 0x8660ed8218842f 0x154a2b6c53d0ad9 0x14ec2aa45538a76 0x155e29d85568aab) (w 0x3520fdc1d903f5 0x14f44ce40d58602 0x8260e982088603 0xde221bc36b086d)))) (q (q (q (w 0xda41cd436786ce 0xe6e29b84e286f3 0x24520f6c1d103d9 0x129c1fc44e38262) (w 0x14f60e8864487f3 0x222d4c6030011 0x180400445fb8bf6 0x180630e80c48013)) (q (w 0x8aa062c61f0189 0x195c11546038ca6 0xbe633882f88457 0xf2a30ec68b0795) (w 0x1a441e5461f8d1a 0x194e34983ca8c8b 0xf821e5c6950795 0x1a641fe43e18d2e))) (q (q (w 0x195e34d843687fb 0x119a21bc69d086d 0x1aec1cd44678d52 0xe6e35e839a8ce3) (w 0x15f2345c6c90af9 0x1bbc300457d8d96 0xff637783fc8c03 0x1a2a233c6ef08cd)) (q (w 0x1b141f0468b8dc6 0x18ae35b862a87c3 0x31231ec6b70c79 0x19f431c40c58d6e) (w 0x186e33e861a8c73 0x187217cc67d05f1 0x1b742fd461d8db6 0x180e36e86028bf7))))) (q (q (q (q (w 0x191a30fc6dd0c3d 0x1b3432646478d9a 0x19f6366867e8c9b 0x195a33fc6cd0d05) (w 0x1b3433846578d9a 0x2636080088ce3 0x1912115c6c10455 0x1aac30c46458d82)) (q (w 0x18d635586348c33 0x1a12321c6ab0c85 0x1aac2d446838d56 0x194e35586528b53) (w 0x7230ac67b0c29 0xdcc00e43d387a6 0xdbe1b7801c86e7 0x721b2c3650039))) (q (q (w 0xdd400e437186e2 0xf3e1e7801c86eb 0x721ebc3d70039 0x20ac00e467b8f72) (w 0x1a3640f801c8d0b 0x72348c8070039 0x20f400e46939072 0x1a5e411801c8d2b)) (q (w 0x7234cc7ef0039 0x1c9400e469b905e 0x1aa6413801c8d3b 0x72355c7d50039) (w 0x6c1ec401d8e96 0x1ade3c683d88037 0xf62008c01107b1 0x1e8c35b4017802e)))) (q (q (q (w 0x139e0ef84e687b3 0xd9206ac1dd01a9 0x77c1ba43658f16 0xe6e0eb839a86eb) (w 0x19ea338c1d70ce1 0x1e6c342467b8efa 0x1a363c8868c8d0b 0x1a4a348c7890d21)) (q (w 0x1ebc34a46938f56 0x1a5e3ca86968d2b 0x1a6a34cc7850d31 0x1c6434e469b8f3e) (w 0x1aa63cb86a88d3b 0x72355c7810d55 0x150c27a401d8e7e 0x1ade22585830b66))) (q (q (w 0x20d235dc3810789 0x221400880170036 0x1bdc33782b08d7b 0x3bc07c867a8d83) (w 0x10d41c989c08d8b 0x1f7a364c45108aa 0x147c3ee46cb8ab6 0x1b6e28f88788d9b)) (q (w 0x210a36ec51f0fed 0x21da371c51f0a56 0x16742eb46ef8a3e 0x9fc13c823a8e33) (w 0x1cfe08389c08e4b 0x1d2e20c841d0795 0x13523c2c58108b5 0x1c94387478d8926)))))) (q (q (q (q (q (w 0x188a3cac7a7110a 0xac208dc11b0012 0x148c43a46238512 0x1d8a3dcc52d0f47) (w 0x1de23eac803069a 0x1f563ea8345068e 0x15562de83ed0aa9 0x1c623f7c4bd0d79)) (q (w 0x201e2ef84c7069a 0x207e38181b50e8d 0x208e19c849f0b91 0x209e079810106c9) (w 0x22b2415c3a10779 0x11e435e482f873a 0x12fc35e4839890a 0x6c348483d898a))) (q (q (w 0xaca48ac011002e 0x5c34a499d8402 0x30a4fdc88d0022 0x1c624fec099010a) (w 0x1ec0aa4a018bbe 0x4421380c282ab 0x2ea501c099010a 0x107426d4a058136)) (q (w 0x282619985c6940f 0x1d9239fc10f0e7d 0x6dc37d4a0b8266 0x42c1584a0d838a) (w 0x244e0988912941f 0x1ab433788cf1185 0x164c0a948c38d72 0x187433983149423)))) (q (q (q (w 0xcfc1158676862b 0x14e42d6461d85de 0x24ce09889328ce7 0x16c2509c4c508b9) (w 0x55441a4a158b2e 0x4c441a415593fa 0x96c2e449fd8256 0x26c471425984b2)) (q (w 0x285e1d1845684b7 0x257250cc3530e31 0x14cc3394a1b8266 0x1d94263881a8ce7) (w 0x287e31686d8943b 0x288629c85350b85 0xdba511c3a30a09 0x5c3424a258076))) (q (q (w 0x1192513c0110036 0x7645124a298872 0x414246845c944b 0x245640a89149457) (w 0xaca516c59b0b89 0xfa42454a2f8216 0x5e405f4a318896 0x28d600d83709467)) (q (w 0x1a5a51bc89d028d 0x216400d8011002e 0x28e646785c690b3 0x1dd20aac1b502a9) (w 0x15fc2ed4a1b9436 0xe9409a845a9477 0x28fe1a685d8947b 0x22da50bc439142d))))) (q (q (q (q (w 0xfa41c54a418cd6 0x164c4c24a438896 0xe2e008838a948b 0x291e24d84910ca5) (w 0x2236446801b13f5 0x27ee42784c70ed1 0x292641d84c70ecd 0x292e25f84c51229)) (q (w 0x2936336862b0281 0x13624e9c52f13a5 0x29460a48a4f913a 0x28d61ce83a51469) (w 0xe8c50b85cd0a15 0x2956291886e94a7 0x21e252bc523101d 0x10e446c4a598a46))) (q (q (w 0x10ac1bf83c494b7 0xe74262845686ff 0x297e03d83c294bb 0x85a530c0850785) (w 0x298e284850504da 0x139a1bfc08506fd 0xcc1dd44e78a7e 0x3cc2254a658786)) (q (w 0x29a6137856a94cf 0x1502535c0510779 0x11041b94a6d88d6 0x135447785c294df) (w 0x1ee416a8a5691df 0x29ce2c985c294e3 0x135253ac4030ad9 0xb405f460d8c1a)))) (q (q (q (w 0x127426c402d8182 0x29de25e8456893b 0x1414196c32d0a0d 0x441b84a798b7e) (w 0x112c23e8475018e 0x109426f4a7b80ba 0x8d41ab4a7d8972 0x5f4050435586aa)) (q (w 0x304124803507de 0x14c4d24035817a 0x1354476845086af 0x23b628f87c087df) (w 0x22842c989830de1 0x177c4f749a58622 0x29fe02a867a93df 0xfba540c07f06e5))) (q (q (w 0x156c2e44a838932 0x2a1e2bb83ee950b 0x268c2d94a89930a 0x141409f85069347) (w 0x2a2e27284f0827f 0x19ea546c4e509dd 0x19ea547c129025e 0x250a548c10101e6)) (q (w 0x139409f4a93842a 0x4240888604952b 0x2a5e34783cb0d92 0x15741c783f907f9) (w 0xeea1fcc8cf115e 0x178c2eb43fd8746 0x123c21983ee9533 0x109453588d49537))))))) (q (q (q (q (q (q (w 0x11d4224847d002e 0x75415748d5874a 0x44c22942af83a6 0x2a7636a858c94d7) (w 0xdac1b48a9f94d6 0x2a8e28f88289543 0x2a962c688b10d9d 0x13942c44aa78562)) (q (w 0x18fc19c818e9553 0x2aae45b849f0dee 0x1d9a556c1ad09b5 0x50a557c74902ca) (w 0x2ace0d68ab181ca 0x2abe0d381ad155d 0x201255ac0c906c9 0x156454a4ab78bd2))) (q (q (w 0x2ad607c8ab49573 0x1b1c55dc6cf0b19 0x2afe5508820957b 0x278c1a6810b0ecd) (w 0x278e2c9883b0bae 0x1632560c3811039 0x14ac40e4937926e 0xdac1b488d29587)) (q (w 0x2b16045870491a7 0x2b1e2b1839f0a09 0x263a564c4850035 0x2a761b58369153a) (w 0x1edc565c5311039 0x233621c88cc959b 0x2b3e1b5836908a5 0xd92568c4b70bb1)))) (q (q (q (w 0x2b0a569c01b0022 0x2b5e2258ad58702 0x5ae17e831d02d5 0x234a17ec6d70b19) (w 0x5a218ec58d0daa 0x2b2a36ac1c3037a 0xd9436a814d010e 0xe8c2728a629597)) (q (w 0x149c40e882d1052 0x2b663db85310a36 0x1eda56dc80505ba 0x14c45604add8a5a) (w 0x41456580d70896 0x22bc29384531052 0x2ad41b583690d9e 0x11b456d88210b1a))) (q (q (w 0x2b0640282dd0f6e 0x2b62565c3810895 0x2b043918abf05a2 0xe8c1e04ad98fda) (w 0x33c0c9813695b7 0x20744168a1708ca 0x10e456085250a22 0x2b043918aa11042)) (q (w 0x16f2292c8290fda 0xc8e2a7859d0646 0x131c2618ac902d1 0xc8c24483430e32) (w 0x16f6418878b0bbe 0x7b2564c6d10b19 0x185c10e8adf8c8e 0x2dc2e080971326))))) (q (q (q (q (w 0x5c426a84db061a 0x1a2c48181490536 0x19bc316860f0c72 0x24a436c86d10dae) (w 0x11fc41281ad0b1a 0xf1c1b6800506d6 0x16f441d84e9029e 0x1d240728aa11042)) (q (w 0x3f41b240058506 0x1205bc0c9012f 0x10e456b40058912 0x3265508821016e) (w 0x39418889270535 0x1441b80c90e92 0x2b643e982830a4a 0x1fb4560872308da))) (q (q (w 0x13944b24005900a 0x13da10ec1f30193 0x18dc0b943c78702 0x1496072829b0cc6) (w 0x1eda2dec105120d 0x20a440e82e30a52 0x163a30bc3890706 0x20cc40289078bd2)) (q (w 0x101c22d4ac1800a 0xa0c5074ad788b2 0x2b862ee871895b3 0x1492571c2e11009) (w 0x112a292c2830622 0xb544024ae587d2 0x20dc0a785250fa6 0x14963a48825035a)))) (q (q (q (w 0x20a44c483891385 0xb8c3db88310a46 0x160c06b83731387 0x14943918ab51462) (w 0x2b044e145258f16 0x160c002883306ca 0x270c30b844a9387 0xd9405b80051066)) (q (w 0x2a6420685d48c2f 0xac441d832f0bc6 0x1a84345866f0b26 0x1f4c53582830d4e) (w 0x208416a80110226 0x112c2c08439090e 0xdb41b5883106d2 0x14a416f87b68d4f))) (q (q (w 0xea445649c39052 0xe0c4e1881c9533 0x20dc40286a70712 0x185c3918365016e) (w 0x144198ac10a4a 0x116230bc7ed08da 0x2a0c41046a78986 0x69c555883b0d4e)) (q (w 0x1c8a353c36b0216 0x33c0a786a715c6 0x1d9c572801b01ae 0x2dc30b80d702c2) (w 0x11b43f688310a4a 0x2b0441b80051066 0xe8c49640b7904a 0xc0c17f85d681af)))))) (q (q (q (q (q (w 0xc0e19c8ad885ff 0xdb41b582830af9 0x17b42c745258b26 0x1441988050afb) (w 0x17842c74005816e 0x185e21c8456816f 0x1a9e22b805d08b1 0x18f433649c38872)) (q (w 0xb7c28b87b69507 0x10342b64aab900a 0x2ad628485050426 0xf0c4968401002d) (w 0x14843db881d0102 0x2ad427288290a46 0x2ad61d5883108e2 0x163a560c5830d4d))) (q (q (w 0x2b0455a8ad98b9a 0x2ad61d585090a16 0x163c22e85cd14e9 0x207427283c30a0a) (w 0x1edc291852f1052 0x16c1098053041e 0x5a109c3ab156a 0x116c22e8401087e)) (q (w 0x14c02d83c3125a 0x2b06098845e956b 0x1455582131059 0x2aae02d845a8427) (w 0x2012571c55103f5 0x1eda573c58f0bc6 0x1f4a574c2df0a5e 0x17a416a88370a4a)))) (q (q (q (w 0xda44c786a5100a 0x148c414452586d6 0x2bb653a83c295d7 0x2094577c5ed1009) (w 0x2b9c2c7883b0a4a 0x84c41085258fda 0x1ce03981468427 0x29a62e98a690bad)) (q (w 0x20da573c38109dd 0xa0c14d4ab7956e 0xc440d7817295e3 0x3dc3e987050e92) (w 0x53416980a901b6 0x12341a681bd033a 0x2b3c2278767020a 0x1b3c31c88af11a6))) (q (q (w 0xdac1b4858d0db2 0x20dc550872300fe 0x201454e883b0bbe 0x20cc0028ac3029e) (w 0x1d9a54ec7ed0426 0x20bc489883b093e 0x11b426a8017091a 0x2bce21c883115ca)) (q (w 0x26f257ac4c5002d 0x121400b4af78362 0x244c4188471098a 0x177c41d83390ece) (w 0x11c40bb816895f3 0x10e427186a71596 0x4c57c85ef1546 0xeea57cc833099e))))) (q (q (q (q (w 0x2be44024afb86f6 0x1d9a57cc8331586 0x228445b848d1226 0x12340d3818e95fb) (w 0x20ec27186a70ece 0x10e431f88cf15fa 0x138e2c686d90d9e 0x127c0c789370c75)) (q (w 0x15e4553463b834e 0x171c2468912954f 0x18ec3b388e5154e 0x138c41b85df1076) (w 0x201457c852b103a 0x2a744108005029e 0x84c41987230fda 0x2bf4156868a829f))) (q (q (w 0x5c24288370b26 0x20c44898471098a 0x1d9c156c36d06d6 0x1b3c46786d10216) (w 0x138e295881d0b1a 0x4142718a4912b9 0x2084391814f0216 0x1fb41098833153a)) (q (w 0x1464416414f800a 0x11c457a816889c7 0x4c1d2848508ba 0x49c41884891586) (w 0xdac1418abc8c77 0xb4c3e948e586da 0x18ec41b859311ca 0xeac271881c8c77)))) (q (q (q (w 0x49c21c845b074a 0x1454e8821029e 0x5a20a7c2131066 0x15423886d51216) (w 0x10e4466845b08b2 0x20ea271c1270026 0x1440284e30c76 0x138e3f682131066)) (q (w 0x1f603f807d1599 0x11b424280af002d 0x20dc402834d033a 0x1d24141829b0622) (w 0x36c07d80f70fa6 0x18ee0908831029a 0x183c31d81bd1009 0x263c41d807d0db2))) (q (q (w 0x1b3c457844f091a 0x1f62c6836b06d2 0x208403e831d0ecd 0x84c419800509c6) (w 0x96c1b1407d8fda 0x58c392807b0176 0x5ac3a487050152 0x2abc0d681b10ece)) (q (w 0x20c43c5819f034e 0x2074306816b8026 0x5dc08141bd8a56 0x10e4224825b8896) (w 0xc763918aa11042 0x1d9c271c4c51225 0x11b45798017034e 0x20c412d837b063a))))))))) (q (q (q (q (q (q (q (q (w 0x163436b89030872 0x1c8c0de8aa11042 0x13520dec0130016 0x6f4561425b834e) (w 0xbfc1a68166837b 0x2b0a0b3c4890e32 0x127c1588767055a 0x20dc0b3883b0b82)) (q (w 0x1b3c33788cf13c6 0x16342c886d90da2 0x1234009828311ca 0x2b0c0b58af282cf) (w 0x27ac22e416b81fe 0x14ac40e83a515e6 0x240c0b58749035a 0x163436c86d70c5a))) (q (q (w 0x2afc24681670fa6 0x144028723037a 0x84c419814f00fa 0xe9c1e0407d8fda) (w 0x13941078508829f 0x5a20b5c3a702cf 0xac20dec471096a 0x2b2a0c7c18f1506)) (q (w 0xeac0b342ad81b6 0xbfe16e8adc82cf 0x14009846d02d1 0x64c4898abe863b) (w 0x201417f8723063a 0x1fb400282131066 0xc7649c8abe8327 0x2a8441081bd1225)))) (q (q (q (w 0x4c0c9831d02d2 0x209440282ff0e46 0x14109883300fa 0x1f441284810fda) (w 0x51c31582fc800b 0x20cc0028ac280fb 0x197414c40058426 0x20c400b8ad282d3)) (q (w 0x64c212882a8327 0x1fc23a847d0702 0x84e12a8556837b 0xdcc0fc803d09ea) (w 0x11fc4d48583087a 0x1e2c23e838101f6 0x10f456540fb837a 0x21c1b280ed05fb))) (q (q (w 0x13ca076c1bd01f6 0x2a7c41040fb89ca 0x20c41b4882711aa 0x160c4c041bd86d6) (w 0x6f4565847f08fa 0x20c407687230702 0x3b65618aa30fda 0x6f620084030bb1)) (q (w 0x7845518ad50d6d 0xc4414d829901b6 0x183c45c847f106e 0x1d242c686d90da2) (w 0x1f4c3f682830902 0x163c41940ed81da 0x94c2ab42ff81da 0x20cc57782fe863b))))) (q (q (q (q (w 0x3bc1b240ed81da 0x11c62f3858e85ff 0x20122e0c3ed1301 0x25a31dc81d15d2) (w 0x24cc5758acb01e2 0x1bc421c88b70ece 0xa0c4a4868b0e92 0x1c8c3db87d30b26)) (q (w 0xb8416f82d51076 0x1fb41b6836b0bc6 0x20842c780ed104a 0x25e31d88050a4a) (w 0xe8c5318ab50a11 0x163c04b8ab68a4b 0x18ee2728524812f 0x236a35bc09d0185))) (q (q (w 0x256426d46d58506 0x138c0c948278292 0x3f4243847b06ca 0x6b43b3874901e2) (w 0x2b2c06d8827034e 0xe0421c862d1206 0x163441086d90dae 0x1fb4295881d1542)) (q (w 0x25c41980ed104a 0x138e04b88331546 0x209e04b851f1065 0x3bc1e9807f0781) (w 0x20a41c08acb01f2 0x14ac40e839d104e 0x1c8c04b88330f16 0xeea3c5c43909c6)))) (q (q (q (w 0x1e2c0c948318702 0x2b2a3c5c48508f2 0xe8401888b785fe 0x13dc1dd83c50b06) (w 0xbfa46ac38109de 0xf04565803100fe 0x13bc27b83ff0b06 0x22da17fc38111aa)) (q (w 0x100c03f80871182 0xe041dd83c10802 0x101c20485d2916f 0xf1245bc59d116e) (w 0x6bc382808b084e 0x16e445b883b13da 0x209c414838105fe 0x14ac40e836b06d2))) (q (q (w 0x12243a4878b1042 0x209424284790326 0x1c8c04b883301da 0x10041de419389c6) (w 0x49c22e807f05ff 0x49c08f83648e93 0xd9407c895a86cb 0x20121b2c43908b2)) (q (w 0x108c382478b869a 0x6640cf81bb09b6 0x2b3c3b381050f16 0x12341b2882111a6) (w 0x1c8c0768825000a 0x240c36788af09c6 0x164c41d858d0dae 0x1fb404b883311ca)))))) (q (q (q (q (q (w 0x108c56283c4800b 0xe0400284d3082a 0x209c414852b103a 0x138c39180ed104a) (w 0x20dc2c686d71206 0x1604b88330326 0x138c39182d31009 0x1352002c0050fa6)) (q (w 0xebc22b40978932 0x64e21f845881db 0x6ee00282c71009 0xf12077c0ef05f9) (w 0xf442664365811e 0x93e12781fa875f 0xaca271c3530579 0xeac5374705918e))) (q (q (w 0x245a3b3c45d08b2 0xcdc490427584ea 0xec0fd478b8662 0xc9e19387468fdb) (w 0x104a413c4e511f9 0x164c4774413884e 0x5c00d869c9077 0x1402399c7330022)) (q (w 0x10a400b4501818e 0x231c15848b7884a 0x234e45788b10226 0xa9606582a50529) (w 0x29da46ac1a11561 0xc442d848e5887e 0x9f411448fd8b26 0x9d20f7c08303de)))) (q (q (q (w 0x15fc0db8363129a 0x26740f642758b0a 0x27242d486470232 0x9042d9490b8cb2) (w 0x9c4208856a922f 0xc3c48b82988823 0x114a48bc8b9125e 0x19bc45782b3009a)) (q (w 0x24ce08c86d90d9e 0x1dea49cc3f506f1 0x5224a6c2d90a46 0x8444d04959943e) (w 0x26861d1894292b7 0x1dea4bfc97f09dd 0x242422849e38a5a 0x27ae03881489213))) (q (q (w 0x285a4f6c9e30f49 0x8743cc4a49891a 0x144c28f878f0f3a 0x14b410ec77b0a56) (w 0x14c43bd4a6f8f4a 0x2a0e295878e94ef 0x2b2a54ec1130565 0x16343d24a9f8872)) (q (w 0x2abe28f87989547 0x163c55ac52d0f49 0x8762c787a5043a 0x2ade2c484ff08bd) (w 0x1dea55ec4e51445 0xb443bd4abf85b2 0x8742f487a50a5a 0x19ac2e2421d8f0e))))) (q (q (q (q (w 0x164c24b85c29587 0x2a3427285c0958b 0x1e6428b83810f3a 0x1e8416c894d0ef6) (w 0x14bc55f421d843a 0x170410e878e8b83 0x17061d18a82843b 0x1cf210ec21d14dd)) (q (w 0x36c07b829f0622 0x8743bf81d103aa 0x149c17087a4853f 0x253416e877a929b) (w 0x1e3c56587990f0e 0xeb214fc92f053e 0x29be283894d8812 0xb8416e8a770f49))) (q (q (w 0x1a2c218829f0f0e 0x1e7214fc1d503ae 0x13944bf4a778a26 0x1e3c3ce87990702) (w 0x1e94298851b0a4e 0x22e416282c90ef6 0xb7c551497f8f0e 0x2afc297877a957f)) (q (w 0x2b2c2918798959b 0x2b3c55f877a959f 0x22c43678acd0f1e 0x44c14e82b301b6) (w 0x1c5c3c3897f0f06 0x74c3458431053e 0x1dfc0eb81d103aa 0x25a0ebc92f043a)))) (q (q (q (w 0x121c4c0429f834e 0x1e743cc838109ca 0x1cf43d085130a3e 0x7440ea82990622) (w 0x8743bf85ab12ff 0x2b3616f8786957f 0x163a55fcabf0f4a 0x1e1c55a8acf8bc6)) (q (w 0x164c3d68abf0ef6 0x1e945678786956b 0x1eb455a878f0a56 0x75e49781d70b26) (w 0x1b443c382c91545 0x2a743c14aa383ae 0x19a40ea81d31546 0xb844f641d783ae))) (q (q (w 0x1c5c4f6c78705ba 0xf120ebc1d7153b 0xf9c2774aa387ce 0x1634492829c956b) (w 0x8743bf81d103aa 0x2b4e244873c957f 0x1e1c0eb89070f51 0x1e9416e89e295ab)) (q (w 0x278e3c3871715aa 0x2b4a56ec49709a9 0x1ea4574cabf01ca 0x278c10e877f03ae) (w 0x1e920ebcad50f4a 0x105426c49e3924e 0xaec4a14ad5891a 0x1e7451483a30c76))))))) (q (q (q (q (q (q (w 0x14bc28b87990f1e 0x1e4c3d0821b0a46 0x2b343bd479d83ae 0x139447f4acd8f3a) (w 0x2b3455f87a491ff 0x27b4574871695d7 0x2b343d2821d0efe 0x170441349ed8f52)) (q (w 0x2b343d281d70f26 0x2abc3ce877b14ee 0x155a2e0cacd0f4a 0x9ec11284f107da) (w 0xcbc0db827506c6 0x1e0c51782af0eba 0x2abc3c383070b82 0x19bc307877b0532))) (q (q (w 0x39436c879d0e7a 0x7540e98abf0b1a 0x1dfc0e887a1039e 0x1e944f685ab043a) (w 0x2baa0e7ca9d159a 0x74610e877f01ca 0x8965668aa50f49 0x28bc15985bd0eb9)) (q (w 0x10e40ea81d3044a 0x2b4a0e9c1d70f26 0x73c0e985ef03a2 0xb7438b8acd0b7e) (w 0x7463c382c50f06 0x1eb40e785df0f0d 0x2b344f141cf83a2 0x8744bf877e83a3)))) (q (q (q (w 0x1ea456687a503a2 0x2b343d28a83039e 0x2afc21c82ac839f 0x14c4293878f0f32) (w 0x2b343d281cf0ef6 0x1c8a0e7c1d70f26 0xdb433841bb8376 0x74e1b6839a83a3)) (q (w 0xc8a0eac3f10425 0x2a840dd41d78bbe 0x105c25383f88427 0x1f24046870e843b) (w 0x1f240408834844b 0xab6063896684eb 0xa72157ca0b0fd5 0x22bc38241eb83d6))) (q (q (w 0x15144d143239162 0x44c0a2436d883e 0xfc64398a268737 0x11421fcc59d0b11) (w 0x149c3e644178212 0x45414482b28a4f 0x127c24c885e8b7b 0x1dac24b87788b83)) (q (w 0x14ac42645c18b82 0x1c5e2e585888ce3 0x45c25483391279 0x1bec0d7873a8e47) (w 0x6940d486f8835f 0xd3419041a9835e 0xc862308436835f 0x117221bc6d30b19))))) (q (q (q (q (w 0x170a230c05100aa 0x24222ccc5990942 0x1142369c10d0952 0x2482251c10d0946) (w 0x1bee0e784a1094e 0x24a051c1cf0145 0x73c2fb4093839e 0x260e780088bef)) (q (w 0x18122fdc1cf0bf5 0x73c4e04605839e 0x16a60e785a88e7b 0x196a32cc1cf0cb1) (w 0x73c4e4465b839e 0x180e0e786028ebb 0x1b22115c1cf0455 0x73c08d46c9839e))) (q (q (w 0x1dee0e789208237 0x1cfa30ec1cf0c39 0x73c54b473f839e 0x1e0e0e7878a8eff) (w 0xf020e7c1cf1215 0x194410447878706 0x11a4266478b8b52 0x214c0648854899b)) (q (w 0x79c3de478f907e 0x17dc309479390a6 0x16a4324461380ee 0x5c354464983da) (w 0x1e66433801b0022 0x1c523cec6050795 0xd1c1a6871f1196 0x2b0c4c947a1865e)))) (q (q (q (w 0x81e1038561066e 0x82a2b0c1e70539 0x11840a6420b83b6 0xa432447a5824e) (w 0x1422324c2990536 0x123c34747a98756 0x161418247ad892a 0x44c158457f8afe)) (q (w 0x43422848278506 0x14ec57348678952 0x19fc1bc48cb8a7e 0xeac560467f8d1e) (w 0x248610189dc9217 0x3b2424c8cb1091 0x1dea465c9c30872 0x212443949678a92))) (q (q (w 0x21ce08983229093 0x16b24bfc11308a9 0xe344f249c18b26 0x15ec53549c9857a) (w 0x1fb427749dd8566 0x14ec11887ed89e2 0x74434542318a7e 0x14ee08a845083a3)) (q (w 0x25a229fc05f1555 0xb5416f87c70462 0x1f1e2c985ae8463 0x134a118c2311029) (w 0x25a620f8815892e 0x2314360c8c70d81 0x2796197882693c7 0xa624bfc49712fd)))))) (q (q (q (q (q (w 0x4a406c49ed850a 0x1cf206cc43d0522 0xa72094c75d0402 0x4443024a0b918e) (w 0x164c4a04a278212 0x147c295884894d7 0x11c02289dc9093 0x180c3254a778226)) (q (w 0x21244424a838412 0x2a9c21b42318462 0x17dc31080ea9093 0x17de20a83bc81d7) (w 0x113a310c41f09a5 0xc7c19348859272 0xc9e33a833e863f 0x206a49cc34d1401))) (q (q (w 0x2a5e3f587651432 0x2a760db81c70ed9 0x1422550c1630329 0x14dc3634aa5842a) (w 0x166c50445378a72 0xa0c0f1853c8a73 0x2a403046c783ce 0x166c17785c680c3)) (q (w 0x27b618589ec9413 0x93a053c263014d 0xd1c500424f806e 0x2aae3fb880f04c7) (w 0x188a062c1150189 0x153c0fd4115822a 0xd0e11883428a9f 0x238a11dc2310475)))) (q (q (q (w 0x8c44c446238462 0x2606118898091c7 0xd3a18bc231062d 0x8c418c434f8462) (w 0x4611880108633 0x5a392c2310e49 0x8c400d40178462 0x26261188a028037)) (q (w 0x29ea1c5c2310715 0x8c451a4a038462 0x14961188524946b 0x22da31dc2310c75) (w 0x8c410548b78462 0x1f4449c87e88417 0x4435542318ec2 0x4400d86989273))) (q (q (w 0x29ee00d86928d33 0x207c0df81b70df1 0x1d440e0873a903f 0x5c49c4a9d953a) (w 0x6c33d49398036 0x15e414c4aaf8022 0x4400b8a7a957f 0x2afe55f85b094f7)) (q (w 0x51a560c1f301f5 0x43446a406580ca 0x2b0e0b1823a91ab 0x6e60dc81c70ec9) (w 0x52426c80630bed 0x6c00b801c8bef 0x5c557401d8022 0x1a6600b8698955f))))) (q (q (q (q (w 0x454566c25d0411 0x157c2e24ad38b7a 0x2bae120829895d3 0x1422577c64d0d1d) (w 0xc042834a6f94de 0xf60ea803c95e7 0x10440cd4af589ee 0x170c55c87de95f3)) (q (w 0x7c44ed4ab99282 0x2bf6089814293b7 0x1af257fc4b90d79 0x3043874b018982) (w 0x1a1408e876e9607 0x2c161f58556823b 0x94c5824b0789e2 0x20442f18880960b))) (q (q (w 0xfbe0d383ee9613 0xfba4b3c54712cd 0xc943e843ef8932 0x9842e243258e86) (w 0x1716022878a84c3 0x2c2e25684b70d79 0x24e2580c4c91601 0xec223bc4770906)) (q (w 0x120e1e083c507fe 0x13da586c5590a15 0x8a2587c1f5070a 0x2c3a4e2c1f1138a) (w 0xf60fa8385007a 0x50a588c5831301 0x97430e4b1393a2 0x225258ac8270566)))) (q (q (q (w 0x136a34fc41f0d3e 0x134a44ac1b10846 0x168c0d74885910a 0x137c1f281bd0d7a) (w 0x6be1a684bb0382 0x6f61cc83950f39 0x8ea25dc38d1619 0x21a213bc27d04ee)) (q (w 0x205c47b85eb092e 0x1ac513427d8b56 0x125c50c889080d7 0x1e7624c8775091a) (w 0x286626084c90d31 0x1142363c1e50d8d 0x75c1a1499b9336 0x17542068718961b))) (q (q (w 0x253453145d58b3a 0x2c5e1368942929b 0x15524e3c1b1138d 0xd8c392827f0b42) (w 0x27ae0d889ea8aab 0x26f60d889bd113a 0x1f3a58cc3070541 0xa7258dc2d50592)) (q (w 0x27440a246c78d8e 0xfb423486bc963b 0x17542b283191222 0xd0c38cc71913de) (w 0x13ca0ebc7a703ae 0x21d22a7c4ef0a9e 0x7e427949ef8a42 0x16c2844385870a)))))))) (q (q (q (q (q (q (q (w 0x23b629688ec963f 0x1d02590c52d0f75 0x149c43c4b238a5a 0x2c9629687cc8a4f) (w 0x141a593c51f10c1 0x14b438d4b298aca 0x2cb629687b09657 0x24a597c52d0f85)) (q (w 0x1422049c175012a 0xe7c285409595e6 0x4400b868c95e7 0x144c4374b318036) (w 0x8ec1058b289667 0x26461be89908417 0x13c2594c00b03f5 0x12ea122c7ed048a))) (q (q (w 0x9540c044bb83fa 0x2cd621380bc84ab 0x11da033c067028d 0x118c0ad447794fa) (w 0x2cde2b2895a94fb 0x128a59cc1e30531 0xa2406244a38866 0xf6044803c818b)) (q (w 0x259a144c3690cfd 0xda40de45338a66 0x6be2f281ae837b 0x31233fc00715a5) (w 0x4341f740c5886a 0x259e03a839a87df 0x104a569c4af15fd 0x1892209c4c90ac6)))) (q (q (q (w 0x5940cc4945928a 0x51c03183be82cb 0x2cd60568b3495ff 0x2cee272856314f1) (w 0x220259ec52d0f7d 0x2c8228dc7cd0a36 0x14b43e24b218a56 0x2d061d38370967f)) (q (w 0x144643c85111101 0x156415e832f0b91 0x414284850b0b0a 0x233c4c78451071a) (w 0x50a2e4c497115e 0xdd250fc58d143e 0x2d0e00b801b0022 0x1e6a599c51f1665))) (q (q (w 0x144c3ef4b458a3e 0x2d262898844968f 0x27d25a5c3f70511 0x1f224fac07503ce) (w 0x229c0a14b4d8f72 0x2d3e29187dc914f 0x13ba5a8c4890e99 0xe042c78b538b72)) (q (w 0x1af25abc4e516ab 0xe7c2d089950876 0x1e9c4ad85050476 0x13bc4b282511322) (w 0x212a5acc4e50702 0x11fc4344b5b8a5e 0x2d7e2428aae96bb 0x27c414e4b6188f2))))) (q (q (q (q (w 0x1ae4356860f119e 0x4bc03d806093e3 0x295a030c215074e 0x17525b1c58f0bd2) (w 0x12641184b65868e 0x163a118c48d092e 0x2d9e2d588df91be 0x13645b4c89d0285)) (q (w 0x2db624c810d16d7 0x2dbe24682630a05 0x1ecc5b8c2c90f69 0x123424b8a9696e7) (w 0x277a54bcb6d14a2 0x107c54b8b758912 0x294254bcb671012 0x2a5c475849716ea))) (q (q (w 0x16ac4048075083e 0x2d9c2728b5516e6 0x200c3ea8ae0952f 0x2db4528848d092e) (w 0x2dde0d685b495c3 0x1fc403a841f15c2 0x2d9c5aa8a970592 0x25c45b98b6309ca)) (q (w 0x6fc58c855492e3 0x1c435c870f0c1e 0x79c3d38a5109b2 0x18ac4e6407190ea) (w 0xa8405586630182 0x1554183831906ba 0x1054211870f037e 0x79c3d3834500e2)))) (q (q (q (w 0x22bc505407190ea 0x50c3138625125e 0x79c0388775021a 0xc02038c79d10ea) (w 0x10541df80bd04e2 0xc401b89f109b2 0x25942a7855903c2 0x13943f2838116b2)) (q (w 0x107c52840379122 0xa7c3ba431980ea 0x15640f081bf13e2 0x212c5ac8965006e) (w 0x22444de870f0632 0x1f9403884e503ae 0x1c63ce87350f92 0x1c40dfc1ad1135))) (q (q (w 0xd8401b40718e6a 0x177c18c884b0f72 0x1f2413e89bd0e1e 0x1cd440b87ff00e2) (w 0x25c439a81bf12e2 0x287a01bc97116ba 0x14b401b4071821a 0x1ed45b7860c83af)) (q (w 0xba401b844d03ae 0x24fa0ebc0370b16 0xdc0eb81ad0a5a 0x9f61a9881a83af) (w 0x134c44284330e95 0xda41b5898e8633 0xd760d6893e868b 0x1dea2a7c4890e25)))))) (q (q (q (q (q (w 0x121439945558866 0x2cac01b471388f2 0x11fc3df41d783ae 0xdc0eb879d8a5a) (w 0x75e2918752806f 0x205a3a9c0ad0339 0x8ea442c037059a 0x22143f5426784ce)) (q (w 0x24fe16f87fe910b 0x221601b8885058a 0x1b3c30789730b91 0x203440d858d0db2) (w 0x12243a849718fa2 0x26f6242893892e7 0x157c32d874b09a5 0x10cc14e85c3047a))) (q (q (w 0x1724504857b0aee 0x201440d8971092e 0x1b64307880d1026 0x1b5c48186cf119e) (w 0x1d924e6c7d10b1a 0x245414f85d504fa 0x24441f6847904fb 0x240c40689cd0b7e)) (q (w 0x9f2488c58d0dae 0x25c42df8479090a 0x1b5c4818911060e 0x9f6106880d0b1a) (w 0x244627281f50d61 0x156428588bf1391 0x15dc1a585c3065e 0x233c45784970b92)))) (q (q (q (w 0x276c28f8aaa8697 0xa3c45f820b0b9a 0x1d9408284e30b0a 0x18b43c480710286) (w 0x1b3c1a5881b0db2 0x20345ba820d0b1a 0x82e01b888504fa 0x203a13ec51f0edd)) (q (w 0x11fc105428f8a3e 0x2862105c037058a 0x200c3ea8a01090a 0x172623c869889c7) (w 0x1fc234cc20b0fd5 0x2ddc0a148bf8a56 0x11fc5bb87f492e3 0x1b5c4818adc9393))) (q (q (w 0x138c3b149cd8b1a 0x138c4e489cc89c7 0x11fc3fa8971021a 0x163436c862d0d32) (w 0x56a105c8850416 0xd2a0adc4630c5e 0xa1414d4463841a 0x5ac304869c89c7)) (q (w 0x1c9c49a84e51222 0x118c39c859d0a56 0x1cac2c686cf0e3e 0x5ae105803708fe) (w 0x1cd234cc52b0e4d 0x82c38f816b059a 0xaac1734037806e 0x56a0b5c0370b16))))) (q (q (q (q (w 0x192c228818502de 0x1e2c1048435018a 0x974034806f05de 0xacc1cd814315e2) (w 0x18b430788af104e 0x1b6436786d70cde 0xaac00282830b1a 0x10d43c540c58226)) (q (w 0x11fc0d687da82b7 0x18b40a184890e86 0x13e4062858d0db2 0x31610d80370226) (w 0x192c21a85370c05 0x8f417782090f16 0x2bc412e802514ee 0x22bc41382b30736))) (q (q (w 0x1b3c337862d0c1e 0xa0c494858d0db2 0x5be08982ab000a 0x24220c2c5eb08ed) (w 0x25fc191820b8976 0x6143ed823105cf 0x50c391819f0ec2 0x1b3c31688af119e)) (q (w 0x5ac2c681130db2 0xdc10d816f0fae 0x292062c0c509f2 0x24e40d685d500e2) (w 0x11fc23c84850fb6 0x1fa42ef84890e86 0x86c0b5816f018a 0x162c174803709f2)))) (q (q (q (w 0x205a038c0370556 0xcdc0ad40a588e2 0x22bc469832308a2 0x31608982ab000a) (w 0xb9a0adc48d09a9 0x125c08988af119e 0x18945ba814282d7 0x20342c788f702d6)) (q (w 0x44c2d58817014a 0x171a052c03700e2 0x66a118c66f0dee 0x100c20082731586) (w 0x6fe0df814285cf 0xe6e23f88690226 0x21a41cd816b0c49 0x22cc413439b88fe))) (q (q (w 0x17540d6832f0286 0x1d5c23f883910d2 0xe6c47b88910912 0x44c2d580a505be) (w 0x1fa21cdc03700e2 0xb7c3e8447791e6 0xe6c29bc7e50977 0x10d4363439b80e2)) (q (w 0x1424b833108a2 0xa0c15982010556 0x23dc38c88908403 0x22bc413832f0402) (w 0x189c312892f1162 0x1e9c44181130b56 0x1f2423f8869037e 0xdc1cd80710226))))))) (q (q (q (q (q (q (w 0x6fe0528907014a 0x6fc3f289070149 0x32449a407180e2 0x78439a852b0e4e) (w 0x1c7401b87351252 0x1754389403780e2 0x13422a40a58f42 0x80608c82b3037f)) (q (w 0xdc48380710e41 0x1c60dc8746806f 0x3940dcc47f12e5 0x6c1b7439b806e) (w 0xe241c383d9002e 0x3942448746870f 0x1d3234ec0370bd7 0xdac22746c78a56))) (q (q (w 0x14ac3b4436986d2 0x1c4e4f7884a889f 0x16d238ccb5b0f91 0xdc072879d058a) (w 0x118c2da47438d3a 0x12240728b228b6b 0x163436787430b6a 0x39444d803701ca)) (q (w 0x14ac3eb45b5806e 0x1e762da87d08e87 0x2cb2033c11100cd 0x1e743f287cf058a) (w 0x14ac40445b58b6a 0xdc2f587d08f3b 0x1344bf81b88bd7 0xaac002821b0f16)))) (q (q (q (w 0x44c15986cf115e 0x19bc41383370506 0x78c0e741b98db2 0x6e417441e383ce) (w 0x39c07282ab0b1a 0x16d427c889b01be 0x3120dcc03701ca 0x22bc0898323037e)) (q (w 0x7040c28742818b 0x22bc46787230ec2 0x1b3a0c2c58d0d9e 0x1f6c0dfc58d02d6) (w 0x17ac0dc87e5030a 0x125c2ff41858b6a 0x75e0eb87408373 0x1a7209ec13d09a9))) (q (q (w 0x16d60c281e7920e 0x6142c785e90fa1 0xa0c0f141858b6a 0x17f20f1c2ab000a) (w 0x16d601b80e5030a 0x18a42ed89e50e89 0x7439d85630992 0x240c23c8485053e)) (q (w 0x163436c86d70cde 0x12242ce80e50eae 0x762da80370736 0x51a1cdc52d0f69) (w 0x79c00e45b5949e 0x2b1c27286cc803b 0x121449c852b0fae 0x1f940c287e908f2))))) (q (q (q (q (w 0x11e44de41e7803a 0x79c0c284768bd7 0x14ac39a4185803a 0x11de219845083cf) (w 0x11fc39546298942 0x6ec075469d830a 0x1b3c2318b2a81d7 0x1ce434e87350b1a)) (q (w 0x10d429d4463830a 0x153e0c2854e8a77 0x17ec30286810631 0x80429d854f01d2) (w 0x1b5c33788af1206 0xa0c2c686d90d9e 0x6ec27c84630e3e 0x79c24b87350e62))) (q (q (w 0xdc38e87390d3a 0x25b42c74037830a 0xde0c280370377 0x79e19b81ff1325) (w 0x19bc39085df0149 0x1c7439a858d0db2 0xda052c037030a 0x5a01bc0a511e6)) (q (w 0x2672052c3e30806 0x3a40f543198232 0x153e101832288c7 0x1a060a189d115e1) (w 0x6b4072892b0285 0x212a34ec2830226 0x45c2a747238a3a 0x153c1c887ba8a9f)))) (q (q (q (w 0x153e457811708aa 0x271a28cc519109d 0x10ec2c4472b8226 0x6b458985608e63) (w 0x14c1e147a181ca 0x1a060898680910b 0x40a459c52b1691 0xca441348f7818e)) (q (w 0x24ae4f989668653 0x21121ecc3d906e5 0x1f0a4b6c52f0a2e 0x25c64b687bb0a2a) (w 0x25ce40485151021 0x26763aa81ad0e5d 0x45c46286c11279 0x6b457e46c18672))) (q (q (w 0x24f608987f0918b 0xc924dec5130f85 0x17545b0431f863e 0x1df43da87cd161a) (w 0xcf2192c8ed0a5a 0xbd6542894105ea 0x263a4e4c9cd0649 0xd41c68acb0862)) (q (w 0x1bf404580ad077a 0x2d8426984150846 0x1d7c29587bb0702 0x125c16387b30d82) (w 0x240c36788af033e 0x22e2c6852d0dae 0x22c296835d0e35 0xe6c4e4832511da)))))) (q (q (q (q (q (w 0xe841e0408b967a 0xd7625486c0864b 0x289a1cdc52b0f75 0x13945a9406d80da) (w 0x1b065908b2f0702 0x1b0227ac58309e9 0x23b4267808b0a26 0x1394573884e8d83)) (q (w 0x166228dc51b0a62 0xe041b2498f8ab6 0x27262ef8a3e86cb 0x6b44e6c4890e75) (w 0x44c55847158e2a 0x39c06f860493a3 0xd8c14086f893cb 0x1be61a685df0912))) (q (q (w 0xefa341c6830ca1 0xdc39749ef8702 0xe045a083c093e3 0x27ce488808f01de) (w 0x144c4f882dd0d81 0x282e295884e9403 0x14ac40789f31011 0x204450cc7890a3e)) (q (w 0x1b0428989f11402 0x1d5431689d09403 0x22642c685130db2 0x4ec0c28489168e) (w 0x144c40841859402 0xf9c1f184ee9133 0x7644f943e3885a 0xb4440849f38192)))) (q (q (q (w 0xb444074a018a26 0x6fc36d4a3f8a3e 0x28fe51f86c0837f 0x32429582d11011) (w 0x28fc500ca0103e6 0x1cba0c2c1850d82 0x121400b4a3f8a26 0x11e41e083ff0762)) (q (w 0xec61c0808f06ca 0x1224528c5130ea9 0x22cc1d88a3f035a 0x614360844d1666) (w 0x286616e8a18950b 0x277a54bca850d82 0x67c24487150df2 0xa5c18f81b1034e))) (q (q (w 0xdc49a81bf035a 0x61436086dd152e 0x12243634185950a 0x280450c8036837f) (w 0x6163608a85030a 0x61218fc5191101 0x259228cc6c1058a 0x226236ec1d903be)) (q (w 0xb2c36045198a32 0xb0401b46f9830a 0x1b040c285190df2 0x27cc0f98036830b) (w 0x247c39c45198192 0x1be62898b2e8d83 0x218a20bc435082d 0x1c560c2851308fe))))) (q (q (q (q (w 0x1b3a48fc185164d 0x11fc48f4a019472 0x6142958840923f 0x16e4045418588fe) (w 0x13941c084ef08fe 0x61448f87150a32 0x166c19885c68117 0x211c47f8870830b)) (q (w 0x146659f852b0a3e 0x1fec38ac2c91025 0x23fc28c888291ff 0x14663fd885710f6) (w 0x1fec38a85131105 0xffc30b45198a32 0x23fe18889848e2b 0x16ca094c1ff0251))) (q (q (w 0xe0454645498a92 0x286628b8880923f 0x1cfc1594a39951a 0xa0c06f80e70252) (w 0x141402f82168253 0xe7422b4a858a0e 0xcec5744a978962 0x24fe49f87b29557)) (q (w 0xab44ae84691469 0x1a76188869c855b 0x2ac62b183a90a09 0x2b0e09a812d06dd) (w 0x50a36ac3110da9 0x2ce2011c1470046 0xdcc22b4ae1861e 0xa0c1944ae786e2)))) (q (q (q (w 0x76c0ef85088653 0x2bf604587d895d3 0x19ea589c52f0cf5 0x14ac3464b198a2e) (w 0x1a3600c8015001e 0x77c0ed801514dd 0x7640648b449647 0x766289868d0f3e)) (q (w 0x1a6a346c52b1069 0x76c2834b2b8a2a 0x1c5c18041db83be 0x2c8c574858f0872) (w 0x1e9c28a879f03b6 0x8cc0ef81dd0a56 0xcc451641db8766 0x8ce2068a1683bb))) (q (q (w 0x20d238bc5130d35 0x54007801903b2 0x148c16f877c83b3 0x7643c486dd0d0a) (w 0x3c00c81db0f22 0x12c430b400f802a 0x7660078ae6802b 0x76e22b8ad50779)) (q (w 0x259448082210781 0x2cc433d869b07e2 0x14ac29685130a3e 0xdc41b783d706ea) (w 0x88600783cf07a6 0xfc2258c4c7026d 0xa2c1fc47919302 0x1e7e28f879087f3)))))))))) (q (q (q (q (w 0x15b2110c2211069 0x28b6284850504da 0x3c1e9837106ea 0x1c5e38b8ad58b7e) (w 0x1c5c35e82df1229 0x3c1e783d707a6 0x1c5e56a869b1632 0xb2457384b108b5)) (q (w 0x1a5409d837306e2 0xf5c1e989150e2e 0x1cca258c00f079e 0xf4c48a84b105c2) (w 0x88400783cf07ae 0x51c03181da8443 0x1b5c082862d1206 0x1e420edc45b0db2))) (q (q (w 0xdbc1eb83750a46 0x16ac00783cf07a6 0xf3c17089148963 0x40c00783d707a6) (w 0x112c25886930912 0x3c14b837306de 0x12c429688348963 0xf04046842e8963)) (q (w 0xdc41b787178776 0xf3c1e983d71662 0x1cce258867b001e 0x1204081808f0781) (w 0xdc41b7844b0e66 0x19ec14b8b3106e6 0xf5c1e783d30962 0xb6435544b1801e)))) (q (q (w 0x22c3cf47338962 0xdbc1ba8733106a 0xf4c1eb822110b2 0x28b2399c00f079e) (w 0x1a6c4c08a6307f2 0x19ec291851707e2 0xdd425886ab0e66 0xf4c1b8836f07ae)) (w 0xfe60078373079e 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1491011),(4,1805979735667294212),(7,163),(8,119860593524869),(10,123709488226502),(11,119860593524871),(13,119860593524883),(14,76473081297118850762317849),(17,1261025489527685125),(22,7674638256168252850309),(26,7674566192526900969608),(27,1139537711398584407),(30,9298190447976543060101),(48,8523301086194899755143),(50,10330320810210796642311),(51,10330568516987066195975),(53,123615875086315979421130761),(54,123615875086324775648419849),(56,1013415480079400988),(57,10330505461644010897425),(62,544953148775776264),(69,16979533911),(73,386578382675321619935310031556661039235089),(74,1144041314113142950),(75,1585320400987095071),(81,389300641935207681905832873525591345864708),(82,1076480171736342663),(83,9961593115210722435078),(88,131401304367238),(91,17114800353),(98,8376949633909195151582347344945156),(100,127008962584740),(106,100067639189659),(107,1040449725181534344),(108,100615985537171),(117,1033125766064871882756),(118,69521425950599287018160262),(119,125907571515539),(125,127008962543780),(138,1396163717401862163),(141,212945636025492529259076435972),(142,68914417101837637952241694),(148,540419908405385789073630399235132445892629),(158,12986944728734103691285),(159,1121527164602957921),(167,1040442027995627655),(169,1711436586065633340),(170,5030552625516973389041000359534712),(173,193529012559904),(175,1270082716897075218),(178,67103463518288104782012566),(179,1040457422433755271),(180,1855516035382657060),(181,124830113842983000930181145),(183,299612320325443395514253123604),(194,1720444882952609847),(199,232751467765222564116929134614),(201,122060489285782),(212,711654512695975969),(215,9408956494007470645368),(220,1855552871975280672),(221,139104932266008),(222,262474421489161483201370275844),(223,139101643677724),(231,28317776298909169624835092882556359134184931999748),(232,126045163959114853190877234),(233,224307217989731),(234,16913375373),(235,125355601133596),(236,999917324575228036),(237,7647000798269594476052468138770457),(238,1720444884026351671),(241,421967749017621098016838501415330152333316),(243,11437553313092724973609),(245,11363649242107861958661),(246,10773348923201055662084),(247,779215655408902277),(253,810742502202318980),(256,103374594981762691779411975),(259,4686022490505305563183),(260,10847144907794660253702),(261,7748727289401961281181636551303190),(265,66526292500535),(267,819750800968704134),(268,1035927981531652230),(270,1860056470931497033),(272,118207298977924),(274,9150490359409638965264),(277,1806001728584532012),(280,1400689311288639550),(281,1076487318964658377),(283,1540298698834763846),(284,1927609364018274324),(285,102266259734690),(290,8707894651362471190696),(294,6383316631413488566420),(295,98967322140813),(298,71635791567149200395419796),(300,1720444882952527919),(301,1585320401456848921),(304,14093884496541143916583),(305,1148557008100139191),(307,860289795288826018),(309,1135012671898681500),(314,74960817064825511073480744),(315,837766848812695697),(318,125354929758238),(324,262474119257666047147497807878),(327,15302393977),(330,837769598330101906),(335,1585320400987086873),(338,102266796662933),(342,532375879525834647538779709572),(343,968379483134803998),(348,16711360564),(371,284510456374389121731173684360022534103182),(378,945882304302626810206836080670),(379,1873550777608962080),(380,130870721258093759498174490),(382,125907571474579),(383,8228180212511533465736),(384,139654017376430),(385,11437553313092724842521),(394,17614096554156082120650568836170743836),(395,869298643609600157),(396,11437373169107428777991),(398,138554371571901),(399,1144040762612105337),(400,1801492083522560018),(401,15237433991081509568534),(402,932355636938735751),(403,14462814841979846115358),(404,26296424243129542303227924),(405,124258908332187),(406,9187550532427432124542),(417,1148524020670759074),(418,1540300898059345987),(421,124830114095222515898785879),(423,1148522920622260386),(424,1040445876621869191),(426,1144019871287656606),(427,127008760733831),(430,69824827285535),(434,1031438677367398553),(435,1459221259950268420),(436,188022797295683),(438,4612140935320965709856),(439,887298196832829572),(440,896305396087570564),(441,950348591616016516),(442,124804368744580),(444,12027736546106405347334),(447,112713431916677),(450,1031448572972146821),(451,125908712800453),(453,8412697195593711812805),(461,109962438058024),(470,963883583378350214),(471,9371954918370355814558),(472,76473044624341177596190873),(483,129757741654180),(485,15053020595190753755202),(487,923326993851793540),(489,932334193106534532),(491,986377388634980484),(492,65894242622850078675615876),(496,15680218895398507937804),(497,8449626722434090123464),(503,436896998113927193),(504,1026940575633997924),(508,80273342496840),(509,7933005284632488460420),(510,1040449725382860996),(517,109963377033257),(520,16040902799),(521,77077544328550300773507217),(523,1540282755445891091),(539,68727665008700),(551,109961766969374),(560,122060220211335),(561,11363649242107862032389),(562,1040449725517078678),(563,15237560095721782919194),(568,16980582625),(571,1540282755714834454),(577,8486466154740724072582),(590,12986944721041146249247),(593,1540281106178498585),(605,136901278638132),(613,38386973832971928694161430),(614,1144037465621381278),(619,12986944728737794727953),(625,1387141674538803220),(627,15436906723),(634,1062975420302393508),(640,8191075032088595030158),(641,9371909852130196578344),(648,1144040764491153529),(652,7181353014),(653,76775497440148425603489833),(658,8523413693780588937384),(659,1144039660952993913),(665,37782953658532082238308398),(667,98967388880948),(668,1720444882952609823),(669,1540282755446136851),(670,28318010464902690997973752619012672195767316824068),(671,118211594215559),(672,1144052860663316666),(676,208915598377005),(679,1022598924939274769736325849119),(681,138554371768524),(682,2150150844642001512495154605703212),(683,138554371571884),(688,11363649242107862130708),(692,139654017630414),(693,131407076245678),(694,139654017433774),(702,16711950529),(703,1022421581635739802),(707,124259512500402),(716,1720444884026613847),(723,1017933926403367090),(724,1823994134176776196),(730,29319919473846178935914504),(734,1396163716931960851),(736,1144031963700273247),(738,252559716987521837668862337028),(740,1139523969114095670),(746,1153061709319626942),(757,139102046814260),(763,58491711386937065727840588273484505108),(764,67102393472023290916814995),(765,1769950938648330244),(766,139654956302364),(767,226505905651744),(768,124824616366432827151122451),(769,1769972931565568044),(770,1842008532686258180),(771,7748447747163028619411),(772,137454121574547),(773,139651399876734),(774,66526963810336),(775,3547445),(776,139649252048969),(777,178283314408939000453610389508),(778,3350793),(779,14899929286),(780,3318031),(781,3547409),(782,38085074311364760144543774),(783,14499618272979467206722),(784,193520556818505),(785,869299742987010207),(788,1540300897656692758),(789,3514649),(790,3547417),(791,3219739),(794,3318043),(795,3514653),(796,3547421),(797,8523427204579471048872),(798,3514655),(799,3547423),(801,3318049),(802,14794766178158820032578),(803,3252517),(804,51177306242105847302383458256748167174),(806,3252519),(807,3285287),(809,14942340130748496445506),(810,103374594950228148538884118),(811,1787978535861379090),(812,1819512527466643500),(813,1842030525603495980),(815,138553499181212),(816,208915598884965),(818,127008760193063),(819,1711436586065240109),(821,3137847),(823,3547447),(824,138551887888505),(825,25502392427),(829,756685010740740136),(830,3252549),(831,93702598165064096694992915),(832,26296350433634148407255060),(833,2679079),(834,1026900988382969956),(835,1157564759123951713),(836,3449161),(837,1878068121400131634),(838,1116972980930379849),(839,14610298737421724516418),(840,105562915258500),(841,1134987379439861884),(842,1143994578694602878),(843,963850593599782998),(844,109961364316184),(845,1035908187637710950),(846,37782510923150869070585881),(847,3800466180030908219465),(849,3449175),(850,3514711),(851,122060220809351),(852,1008886589873487968),(853,810728206269186100),(856,125909249327237),(858,1855536379099480096),(859,62871706577752443885592712),(861,125908041670792),(862,1117012568181407864),(863,3449189),(864,1143996227424518168),(865,3481969),(866,756688860038086696),(867,109961632751644),(868,983027757818548728225922727940),(869,1035926878865449012),(870,125356406153268),(873,115465033918161135172050969),(874,11363757329598631878681),(877,139653278580857),(878,15369576611),(880,1878069768117198868),(881,15302459513),(886,1589839391965487124),(887,138553766936697),(892,15436415097),(893,2576128491667288936085707345477676),(898,103374594981762691779313686),(905,136354744303736),(906,122060220801231),(907,67707446875822440310145193),(908,136352864993400),(913,1117002666804568105),(914,869296994543485073),(917,84628386433217748785111057),(920,137454121869490),(926,1787965337157812228),(927,14647012062339038109700),(929,109963243364404),(932,64987400661665223802036359),(933,15053020599039849799746),(937,67103020796430335752716433),(942,1783483730447679532),(947,8523395679379461947524),(957,262470492037476332793191841836),(959,465523892125557326400555437718122614956036),(961,2576128490155799620174094440783916),(962,138003139313814),(963,110514207260805),(965,252559716987521837668862312452),(966,1585320401255530527),(967,7895945109968381460552),(969,8412679160296561352741),(970,9150454357554480742416),(972,1008926177124515936),(974,13423345785),(976,250093206342352544623625445398),(977,136354743648297),(978,8191322730618124664967),(980,1040455773166289031),(982,119687567288493311217205314),(988,16644866089),(995,1711437685778645052),(1002,869299739899117598),(1009,864776898751209525),(1014,8707894651362471149736),(1015,77078171589914098054824056),(1022,1031448573240713380),(1027,1148557007630377119),(1034,1585336894333050960),(1039,88521356574736),(1041,14093884489946423025695),(1043,11437373172956055117849),(1045,7674777890300112208007),(1047,1148536116574019785),(1048,125908041670854),(1050,1116972980930379896),(1052,139104865599608),(1053,4686036005155297280032),(1054,9150589481488032718968),(1060,4612230988071187177494),(1068,981902380337037398),(1075,12618144951404268347417),(1081,15237433991081509568537),(1090,936859236700577927),(1092,936859236566245509),(1094,1144034165945630846),(1098,193520556253201),(1099,12618036870511105556559),(1100,15436611705),(1101,139104864895004),(1102,2892057),(1103,154487894032416),(1104,1720444885033271358),(1105,14093884498192558907423),(1106,1157565308678701152),(1107,28412966809682178847457300),(1108,3579060201952221798408),(1109,12618009843414641926169),(1110,1148536116574019782),(1111,3383639),(1112,3383607),(1113,15436677241),(1114,18740379584583234373206036),(1115,1013429776953188487),(1116,3416445),(1117,3121505),(1118,4612235510914549940301),(1119,109963377582134),(1120,1153061708313116883),(1121,13023973324872827199510),(1122,84628386433217747979804692),(1123,1540282755446104086),(1124,1396149973036736534),(1125,1035949974515990728),(1126,140202162249881),(1127,3383679),(1128,3137917),(1129,15237433991081979469849),(1130,10330568523584068886553),(1131,115462211010693),(1132,115462211281029),(1133,11363464594523139842073),(1134,10268639272),(1135,16711123040),(1136,12147957800),(1137,1135033015347019909),(1138,140202431144134),(1139,123158724870185),(1140,141304358969468),(1141,141303955308668),(1142,15302197369),(1143,4686022494356415168544),(1144,84120693014568),(1145,17114833145),(1146,3121461),(1147,6641530511650326749316),(1148,936859236566343813),(1149,3624206360),(1150,1711437685778194461),(1151,37783433305411991298637853),(1152,1040455773166575782),(1153,3514721),(1154,8053391384),(1155,16980582593),(1156,115465033918161135642271766),(1157,8523395679382683246727),(1158,125359358738473),(1159,12147032088),(1160,127008962322565),(1161,999917328266420359),(1162,119860593524928),(1163,1878069767647412269),(1164,1387138925356941332),(1165,756688860037414952),(1166,138551887888425),(1167,129757876101321),(1168,93695551328666361425813529),(1169,896315842521899142),(1170,3088693),(1171,2531449),(1172,544965795038658580),(1173,1764750391388116592179034271719444),(1174,112713432350856),(1175,3416373),(1176,864791195288797237),(1177,13909236889828251287559),(1178,125354527105048),(1179,3448953),(1180,981897982156111924),(1181,14430011540),(1182,7379517332449589927959),(1183,869294791694139432),(1184,1720444884832018526),(1185,127008962560166),(1186,1265541735216627734),(1187,1391642524783001622),(1188,4612235486722340921369),(1189,136903560339542),(1190,591805162583386717836973244550),(1191,169882936098876),(1192,13423345705),(1193,15302197321),(1194,13758963848),(1195,114362699776009),(1196,1697874653382606856),(1197,1071983720276615343),(1198,14899929238),(1199,136902621003957),(1200,1013428127752904902),(1201,16710434840),(1202,125909249630372),(1203,84628017435285879810891796),(1204,1585336894333050953),(1205,118210789040275),(1206,15436677161),(1207,136901479825432),(1208,15436677288),(1209,15436677312),(1210,92369177878552),(1211,14430027926),(1212,109962438311960),(1213,3137879),(1214,1153061709319880926),(1215,103367843486942513972305945),(1216,1135033015347019972),(1217,229256563998780),(1218,4612235510914549776416),(1219,4612235510913610252320),(1220,539803519761609985081052635269),(1221,1387141674270367780),(1222,1878131345130995772),(1223,1720444883556851799),(1224,1139536614974398665),(1225,1396149973036736550),(1226,1126024165750956215),(1227,235851754487888),(1228,210562987049040),(1229,28412966863738020437475350),(1230,8486204919017993150497),(1231,1139534965237235890),(1232,1040457422434017446),(1233,4612172460518827065376),(1234,4686035996356855111709),(1235,193520556646432),(1236,115461875736729),(1237,188572754493472),(1238,118210654806169),(1239,1148555905367113890),(1240,10330415389651463372805),(1241,139651399532585),(1242,98967321387060),(1243,136354877866025),(1244,12886278217),(1245,130857387729094),(1246,126455112474664),(1247,193528073035808),(1248,208915733127276),(1249,14899929223),(1250,8449626694393858932872),(1251,10330613552982870114321),(1252,9408979019154379514015),(1253,208915598770259),(1254,139098824359964),(1255,1031448573240516772),(1256,84628017354219986402648089),(1257,15302459433),(1258,1720444885033402430),(1259,109960827248721),(1260,100066833014838),(1261,1139536614974136489),(1262,846844681832268992830538719254),(1263,864776896871931929),(1264,1585320401456832537),(1265,115759333124481663594061846),(1266,15089733919008555704326),(1267,9408965508355296051359),(1268,14093884498192089202719),(1269,10330613552982870097937),(1270,1387177408666705956),(1271,1031438677367636104),(1272,9334863232799689334808),(1273,1040457421494231193),(1274,250085952787434856848778534932),(1275,117661167321174),(1276,1396146124611698710),(1277,8228216240753963761694),(1278,9150553421901131186296),(1279,138555176222793),(1280,1697926886695092286),(1281,68009825913684786888851607),(1282,53199119357155448965939336),(1283,193520556679200),(1284,1720444882952626235),(1285,139651399532665),(1286,869283249304879120),(1287,11437260579116744433689),(1288,1711437685778587708),(1289,968387732626989206),(1290,208915598377019),(1291,127008492937417),(1292,139653412798505),(1293,9150584977886995742750),(1294,1004420927289540638),(1295,544953148775776276),(1296,210015244607582),(1297,1071983720075550921),(1298,108312969494662),(1299,15089828501747556081668),(1300,127008023060630),(1301,118210788319255),(1302,1144041314113405126),(1303,11437229051169768464409),(1304,9298167939327006572692),(1305,62870636594536925292011662),(1306,65894390187793823386845316),(1307,1589788262325731336),(1308,9372008964863747407913),(1309,1148548762098712766),(1310,968389382095954055),(1311,126454038732824),(1312,11474446839726003904543),(1313,1026936177184374916),(1314,4686035998008270094368),(1315,122408425186410819356295234),(1316,127008023060575),(1317,1004420928095387807),(1318,11474018942780788867080),(1319,1265564827913945120),(1320,126454307168284),(1321,9482774998799712067750),(1322,126459138850857),(1323,15302393897),(1324,139653278580777),(1325,118210990350469),(1326,968389382498754719),(1327,936859236700397703),(1328,936859236700397701),(1329,8523413684433464918150),(1330,114362699792517),(1331,115461875736723),(1332,9445881521098660233422),(1333,1720444885033345118),(1334,139654890217658),(1335,8523413693230765883526),(1336,15302303785),(1337,1720444885033402462),(1338,139654017458350),(1339,103374594950219900188172295),(1340,1148554810150936802),(1341,1135026966690889852),(1342,10404391531424638009371),(1343,7342560826347343609896),(1344,63778253305456582278062212),(1345,262474118076930293647676858374),(1346,8781690634856698331304),(1347,4538335942979289874454),(1348,37782510954693659118010390),(1349,129757876101284),(1350,129757876101316),(1351,6752265023136403062824),(1352,815243901531111464),(1353,1040457421293019271),(1354,1121527164602982497),(1355,1013428127752904905),(1356,1148544913002610895),(1357,436899197472735254),(1358,869283245211238428),(1359,125908511432852),(1360,57430876234641815261855886),(1361,1067465825119142024),(1362,1040455772025577607),(1363,554009278781251606),(1364,1126026915805282482),(1365,1720444884831559711),(1366,1585320400517308441),(1367,981897982156013608),(1368,1148544913740849359),(1369,10330613559580208341014),(1370,1031448573509214404),(1371,619042261483807790925434208406),(1372,7748497031952146794153034841309236),(1373,3375225),(1374,1071983720276877513),(1375,14020912673427993042980),(1376,1040457421158785193),(1377,7932987261437885997188),(1378,14093884498193632993367),(1379,1148544913740783817),(1380,3407993),(1381,125908175888532),(1382,10847144917140509089798),(1383,17114800321),(1384,9445881514501254799550),(1385,9150598493085333971064),(1387,118211594543254),(1388,140204444606687),(1389,1040449724913057928),(1390,1585336894333050912),(1391,14647165178680061501444),(1392,11363757328498919055401),(1393,71637304344289428509073540),(1394,14094540948),(1395,8191322731717166416004),(1396,15503769763),(1397,11363685274753373192237),(1398,9372022460269601341576),(1399,10884056434532395089986),(1400,1387141674270367764),(1401,1071983718800367782),(1402,76170776127303093832450181),(1403,1585320401456799761),(1404,72241804224151581202047130),(1405,114362968252614),(1406,1139528365549494324),(1407,693309293558915852772340604950),(1408,9408956492908697215096),(1409,614081130122143145027645145104),(1410,138554371514557),(1411,9298190461722317652132),(1412,1157562008867946598),(1413,9408956494009484279928),(1414,9408979014204631015586),(1415,1062975419631083653),(1416,1135033014340387012),(1417,756685010740740169),(1418,3456787025699210404754584362781139278877630486),(1419,1076487319904108719),(1421,136902150111284),(1422,1391626030229389320),(1423,1040455772025315463),(1424,13423149177),(1425,127007955943587),(1426,139649252049017),(1427,125359358943328),(1428,810742502202318983),(1429,1035908187637710921),(1430,98967321780276),(1433,15436906617),(1434,62569327476838052316414088),(1435,1148544913941913775),(1437,1148554809681158351),(1441,124809201172684),(1443,126455917781044),(1445,274854729019115365490221441030),(1446,136354744041592),(1447,125356405588009),(1448,139101643276316),(1450,1139547610292175049),(1451,1139547610426417353),(1453,136352864600105),(1454,139104864895072),(1455,1139530566317965352),(1456,139102046715944),(1458,9445881522746383933623),(1460,1589788262325731348),(1461,29319919473846178935914516),(1462,29319661219429147404869652),(1464,136901479956520)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2735175,get4 s2735175 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2735175 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a6c1f88ac10cf5 0xf5c28a85210a5e 0x3c1e783d306de 0x14841fc44b187f2) (w 0xf3c2d589810d0a 0x1a6e1ba800f06de 0x12c459582e3006d 0xf3c1e9822110b2)) (q (w 0x1a4c1fc800f07ae 0x8861fc8b130d36 0x8221e7c579086d 0x1a321c7c38f15de) (w 0x114a110c3f90442 0x168c39843d78aee 0xeec55a898087f3 0x3e607c844a88a7))) (q (q (w 0x1f32258c0df0bf5 0x22341cf88810a2e 0x2afa346c47508fa 0xc7a34dc92f1172) (w 0x1a6c0f08511078e 0x22e418885b30a86 0x21e218fc58d0da2 0x150c18f84eb1516)) (q (w 0xc4434d85b303c2 0xc7e2c686d11172 0x13ae44882d90fd1 0x14462c782d50d0d) (w 0x213c3e68b5714b1 0x1f342888a190c22 0x144644884eb0fd2 0xe0426e868d0775)))) (q (q (q (w 0x1f342c7852310f2 0x1f34288886d1366 0x28e226ec89109d6 0x150c2a288790702) (w 0xa8430786eb0b66 0x13ae3e680e50622 0x2862288c5230f99 0x21e41c0898109ca)) (q (w 0x18462d587cd0a22 0x1842343c3811301 0x784275875b090e 0x23ac2c744eb8e72) (w 0x80c4fc44eb89d6 0x2244275860a8c23 0x182e141892a89d7 0x71406184050175))) (q (q (w 0x1cc634d86ae8d1b 0x224427582e11035 0x1bac1eb85ac89d7 0x1cce32e860f115e) (w 0x51a3c8c50f10f1 0xb7c40d479f928a 0x13ae44884eb11d7 0x1e2a495c515109d)) (q (w 0xe4225494581be 0x137201dc4390076 0x148443c44dd89d6 0x26ce23e898089d7) (w 0x1a6e0f0869b1591 0x223217fc2ff08b9 0x10e423e8475152e 0x28662c684dc911b))))) (q (q (q (q (w 0x6b42fb8a2b0285 0x1a5451e88028bef 0x1ce436080ef1232 0xe406d843903c2) (w 0xc4444946c1953e 0x3c4156875b090a 0x200c51e8695018e 0x10e43d782a11232)) (q (w 0xe942fb42ad81b6 0x3cc3ad86950bef 0x21b415687e901fe 0x183c48186c1111a) (w 0x286436c86d70c5a 0xe406d838103c2 0x101c1c342ad953e 0x10e43b3845b08d2))) (q (q (w 0x141420684568d2b 0x1024206845c8d83 0x13741568a0a8f5f 0x1a40248146855b) (w 0x246658f8a62911b 0x2866243847b0021 0x13724b0c3a912c1 0xab61568a2b8db6)) (q (w 0x28e606380cf0301 0x296607283110541 0x2ad626e82c51649 0x299a515c1f31455) (w 0x121c4c04a67887a 0x220407284e50eb6 0x282c28989290702 0x1fa404581e10db6)))) (q (q (q (w 0x282e0c484548db7 0xab442f8a2b0db5 0x1b6e26e8ab51006 0x2c92189c3130a91) (w 0x146a2a4c4dd0db6 0x152440d451b8436 0x1f3428d85268a93 0x1ce416e881a8a37)) (q (w 0x94428d45278a92 0x1fa228dc29703f6 0x206c28d86db85a6 0x137429385490e72) (w 0x12640ff861c8a37 0x3ac29d85bd022a 0x22bc14c8ae10632 0x24a4141866f0c1e))) (q (q (w 0x200c36c86cf063e 0xb4c163858d0fd2 0x784445851b003e 0x1f3440d85490e72) (w 0x21b404588930a4e 0x3ae156885f09ba 0x152439c86db1035 0x1d6c188869a822b)) (q (w 0x217c04588930902 0x137415680eb022a 0x456255819281d7 0x3e20c9c4bf070d) (w 0xcb44dd40f98706 0x145c43f429989ca 0xc6608f845a855b 0x291218fc8310fb9)))))) (q (q (q (q (q (w 0x23437f432d892e 0x148c25d87b089bb 0x132a28dc8310fba 0x1f3c51a87d90226) (w 0x24423c82cd090a 0x1fa438e878100aa 0x1f62265c38d11e6 0x132a293c3a3006e)) (q (w 0x1f741c083c50112 0x1f7c28b850f0f62 0x6c405a851b0a4e 0x10ba265c4230e3a) (w 0x23ba28dc3ff090a 0x1f640898497150e 0x31c38b840112ba 0x20435582fd090a))) (q (q (w 0x1f3c1e086cb0112 0x23cc16683810fd2 0x143c3f287b10fba 0x133c3ef8b470a2e) (w 0x285c200842e8a4f 0x149c01b87d9090a 0x6c405a84cf0a36 0xe041fe451b8e3a)) (q (w 0x1f9457e86cd168e 0x132e3eb851b0996 0x14bc29585370f61 0x42265c4cb0a37) (w 0x11e4293ca35073a 0x10e429bc48508ae 0x13741e245498f02 0x1f741b283810996)))) (q (q (q (w 0x1f7c28b850f0f62 0x1bfa26ec39f07fe 0xec441884cb084e 0x145c28787b10fba) (w 0x1f72265c4dd0fbe 0xdc478852316ae 0x132c2f544dd8fca 0x15243ec8afd09ba)) (q (w 0x1f7a265c51b0fae 0x145c3ee87d70192 0x1ac226ec5230a5e 0x1f743ef854989ca) (w 0x7ba2dec5210a2a 0x10bc2ab822d0432 0x7be00584cf0996 0x2c3c0f78a030fb5))) (q (q (w 0x29743ef850f0fba 0x257422b8137142e 0x3416682e30f02 0x2241e283e50016) (w 0xec2de87d70706 0x11a429341ef8872 0xf141f281ef0782 0x16f43eb83830112)) (q (w 0x24e20f7c7810076 0x866234840107ca 0x7ec1c082511519 0x145c26e87dd0fbe) (w 0x12ee25d87b10a46 0x22bc439866508a9 0x22e433044cb8226 0x1f7c28b87b089bb))))) (q (q (q (q (w 0x17ae29187b08b7b 0x198207ac0f50299 0x19962c988a311a2 0x142a34dc47d1271) (w 0x241c3f346ab8ac6 0x12fc293845a8d97 0x4cc21c848512ba 0x1bfe28b87de8db7)) (q (w 0x2b9a365c6cb0fa1 0x1c5e3b381310256 0x233c3308ab90fb9 0x164c35786ad1172) (w 0x198418f488b8d96 0x164c44584d3082a 0x108c527431f8d96 0x1f92478c1b1138e))) (q (q (w 0x2ae45a74939959e 0x1b2c2c986a50dea 0xe3418f46a5892e 0x5ac36f86a512fe) (w 0xb7c3d885170fbe 0x2c6c49c87e9092e 0xc7e3f282e10e3a 0x1f5c3f282df1369)) (q (w 0xb7c2f5431f863e 0x18ec37f45eb8fca 0x222c269841f0fae 0x1ec416485eb0fba) (w 0x1f6449c87e905be 0x1f722f5c7e5063e 0xec3eb85290a92 0x1e0438b848d142e)))) (q (q (q (w 0x17ac24f8761091a 0xb7c3d8831f0fb2 0x1bfc49c87e90fca 0xc7e3f282df0f62) (w 0x1f6a294c9e31141 0xc7e3f2831f0afa 0xcac2c484730a81 0x1164237858888e7)) (q (w 0x1622065c0c70196 0x112c235869501a2 0x32e27284390196 0x285c1d182190775) (w 0x8665b484da81a3 0x2d1a237c9590b19 0x1b343a1838101a2 0x152623a869a81a3))) (q (q (w 0x32a2f5c43912c2 0x1a439e463b801a 0x13944c0406980de 0x1a6e36686958702) (w 0xacc158864b1599 0x1bfe46088ac8d4b 0x2c423b0c40307fe 0x135a3c0cacb0702)) (q (w 0x3443f244d78846 0x16345538a008f63 0x2bf23f4c3390216 0x16ac36587e501a2) (w 0xe0429383ba9117 0xe8c58b48c1890a 0x2a022b4c5690ada 0x26459a4939810e))))))) (q (q (q (q (q (q (w 0x1fa624f87e892b3 0x1f621d7c3cd075d 0x27cc3eb40d181a2 0x116a4dacb470a56) (w 0x17ac2f9445b8756 0x16ac2c7858b063e 0x1f5a2f5c6cb0b7e 0x16f428a81ef0976)) (q (w 0xdc20f7c5eb0fbe 0x185c4e1895d018e 0x96e24f825a8977 0x29cc1328a090679) (w 0x194c33c85930b8e 0x171e31581488b7b 0x1ca0f7c1ef0f61 0x168c53440738362))) (q (q (w 0x1b2e2c988fe8bd7 0x28a23d8c26f0ad9 0x276a1c1c3831586 0xee407d47df89ca) (w 0x139411182270a12 0x12c607384b091ff 0x91e17d824704cd 0x26c407380251251)) (q (w 0x1c941a08aa084cf 0x3943a742fb836a 0x22c41b43418e52 0x276e1d38aa4906f) (w 0x169a4f1c4430b0d 0xaec30345a78886 0x256c13782bc8577 0x26bc04a46078422)))) (q (q (q (w 0x1394145843d0b12 0x256e11782350032 0xcac4ad80f30575 0xaa215dc4e5087a) (w 0x13c4129832b81e6 0x1394108823b03ee 0x84615d80190516 0xaf42c485d10f61)) (q (w 0x102414580c7019a 0x139410885070a12 0x13c412982a8819b 0x167c00d47b183ee) (w 0xeb42c48a6d1322 0x2cdc303812d01a6 0x102406687b10476 0xaec10885090a0e))) (q (q (w 0xa2c27280130032 0x33636e8b228033 0x34e27986b106dd 0x141410a837103f2) (w 0x33400c84e50a0e 0x34c0fc82208423 0x1ec422384f281a7 0x17441a7858903ee)) (q (w 0x17430382bd0602 0x139406982150a12 0x84406680190516 0x139400c80d2819b) (w 0xeac5524019801e 0x139406680190423 0x33621f899e8033 0xa2e2a083d50ad9))))) (q (q (q (q (w 0xaee2b183f9002d 0x1c621a7c38709dd 0x15441a743f99642 0xd3c57180fa887f) (w 0x1502223c4e5070e 0x2aba2a8c301046a 0x7ea303c47508fa 0xdbc1e047199112)) (q (w 0xfb44c0436f86e2 0x11c022865486e3 0x1b3c45786d90cde 0xde43418acc8cab) (w 0xac456682b286f3 0x22841328a728d07 0x11d423e86bc84cb 0x22260b1819a8f63))) (q (q (w 0xc624adc5df16c9 0x130c3b043198882 0x1b061d486c08ec3 0x1c5237fc4c30dfd) (w 0x1341bc47158802 0xec64f983b086f3 0x2db2364c3690d91 0x1014173499f834e)) (q (w 0x24e0d1809285cf 0x2ca0d1ca210b79 0x2ce06180bd04d2 0x21fa134c52d0f95) (w 0xc404844058a26 0x24600882208063 0xc3c3e382411315 0x1b4445c86d90c1e)))) (q (q (q (w 0x159c53a83ba8b7b 0x13b2500c13f073e 0x164c33044ed8a8a 0x236e18888da9457) (w 0xbbe17882ef0561 0x1a9a178c4e506e1 0x16f42c643718966 0x90c2a383148b7b)) (q (w 0xc562d885ad05de 0x137a51ac08b0f95 0x145443f47618ec2 0x27fe4ff884c948b) (w 0x237a043c08701e9 0x6c438840f5899e 0x13f627e89088e23 0x223a527c0430ca9))) (q (q (w 0x9a616b82db04d2 0x1b60a1806d0291 0x1354247874b09b5 0x29d624b826494d3) (w 0x290a52fc3a714bd 0x1f42540c4390976 0x1c6218fc58b063e 0x2a344c0825107ce)) (q (w 0x15dc4c1471981f6 0xe044d94a878d5e 0x2cb43f249b389ca 0xb143e84aa1863e) (w 0xc7c3a187e48fa3 0x8ec4d78994954b 0x1f463e88aa0932b 0x2ad618f8b470fc9)))))) (q (q (q (q (q (w 0x16b255cc0230379 0x2ae21eec4d307ba 0x69c455810d082e 0x43422a48ab8932) (w 0x1f3c0b5871c9573 0x27cc3664abf8fa2 0x2ad43678abf0d9b 0x1f643ed831f0fca)) (q (w 0x1f942c68aa103de 0x1f920f7caa5063e 0x1f723ecc31f1576 0x1f94550851f136a) (w 0xfd44cb47dd863e 0x44c2c684550dae 0x1f6445787dd0e3a 0x1f943e887cf092a))) (q (q (w 0x2b323ecc7db063e 0xf7432986510a26 0x114402685770866 0x1f8419188d308aa) (w 0x1f64550821b0fa6 0x1b4445c871d0226 0x1b5c48186cf115e 0x1f443e787db0b1a)) (q (w 0x1f942268afd0fce 0x144c3414651863e 0x97419f86770c9e 0x165c55389330566) (w 0x6b418a85790aee 0x86c3e987e109b6 0x44c3ec81ef1542 0x22e436c866f0e3a)))) (q (q (q (w 0x163436b89030da2 0x2bf43f387d10f9e 0x126418f87e5089a 0x7be3ed8651091e) (w 0x8c30a8a4f00ed 0x107c268874b00fa 0x1944247889503de 0x2a8410d87d30fc2)) (q (w 0x1b64316871d0226 0x1f6c2c686d71206 0xc7c3f287d10f9e 0x1f943668aa08047) (w 0x146c3eb8023063e 0x34418f87e5168e 0x17aa011c31f0fca 0x222c3f3407787aa))) (q (q (w 0x8c2148afa81a3 0xc7c3f287430d36 0x34655a80d10b56 0x1f943a1839f0a91) (w 0x2d1c0688023063e 0x1daa011c31f0fca 0x346197834d141e 0x214a0f7c31115e1)) (q (w 0x17c1e0431f8a3e 0x146e2d185d689a3 0x4760c181210239 0x48606c812f0d09) (w 0x4be23d84c907e1 0x12be25784b907e1 0x152626284bf07e1 0x85c28b850d10dd))))) (q (q (q (q (w 0x185614085eb8f82 0x3042f5808d1485 0x8d4342843d0c2a 0x145c3e045eb8afe) (w 0x304286828110de 0x4842f5805100b6 0x6d40b1857f032a 0x10742aa899a8243)) (q (w 0xb5401182830cce 0xcc4269858d10ea 0x14a436f86ad0d9e 0x21dc396859310e6) (w 0x6542448105023a 0x1a1406c81610fee 0x30413981fd00a6 0x48411d872504ae))) (q (q (w 0x101c43c886110a6 0x12bc2a4840d0802 0x20a4438848d025e 0xfc405683f30132) (w 0x2740da817f08f6 0x1e6c04d880f0c46 0x16c17380c0823b 0x1c940b0868500a2)) (q (w 0x474444819b033a 0xfc4056880f0c46 0x26c0da879b08f6 0x26e0be8099013a) (w 0x2b4243847b07e1 0xf9420083f0823b 0x91c090c469017e 0x65c078879b0302)))) (q (q (q (w 0x58404d81b5023a 0x203c1a48316823b 0x6d43cd811d1472 0x4840cd411d8136) (w 0x203c18b80ab04f2 0x58404d81b50f36 0x3c40c040ab823a 0x26c0da81610156)) (q (w 0x9fc31188888137 0x22c41f40ab8e4a 0x48626187ee823b 0xf02097c38701f5) (w 0x17120b1c3a30706 0x49c22d417d866a 0x3f4078822082ff 0x91e07e88d6836b))) (q (q (w 0x257212bca410605 0x91c11042738256 0x9e621c891304e6 0x9fe181866b1145) (w 0x114a173cb111595 0xb04011434989ca 0x236c18883ce8583 0xfc61488220879f)) (q (w 0x69c36b8903012d 0x163449283ce812f 0x6642078194879f 0x66615f8022832b) (w 0x4b609a812d0441 0x10da00ac39d0029 0x90415041358b26 0xafe18787c70483)))))))) (q (q (q (q (q (q (q (w 0xcf2207c08b10a9 0x15b2229c6030cea 0xb7c3f544af8bc6 0x139458380fa8a1b) (w 0x9522aac1fb0a53 0x93612684f104a6 0xe04129c2f11519 0x1fc428689d884ab)) (q (w 0x246422d42f184aa 0x28042e4457f8756 0x23cc27283811322 0x163c17885e70fea) (w 0xbc628687b30816 0x2a32205c5a70035 0x1394471838907da 0x19222e2c2210b4f))) (q (q (w 0x17122e4c29b01be 0x1fb22e2c4e50c12 0x1cc426a45eb8aae 0x10b6201842c8c2b) (w 0x2aa2328cb371329 0x84451282910882 0x172c2f9444189ca 0x13944ed858f0b8a)) (q (w 0x202416689b88ca7 0x139409f84cf0ca6 0x168c21f89148d0b 0xdc342443f935e) (w 0x592342c0190276 0xb3c39041658982 0x15a44a844c18d0a 0x1a163da85650ace)))) (q (q (q (w 0x15b421f88f30b89 0x10e416686c10d0a 0xbc4260880b0422 0xb2400784e5027e) (w 0xec0fd443f85e2 0x6454680fb04a2 0xec1c4812c8077 0x33408a85f28983)) (q (w 0xb242c782b7070e 0x29e428384c10076 0x33627285050752 0x8b43c285cb0601) (w 0x139427887ed0882 0xc0208ac58f0032 0x2dc2f58a2d045a 0x4541f5880d0bce))) (q (q (w 0x1304066858f0f5e 0xb2400c84e50076 0x171201dc2f1087e 0x8bc180828b1526) (w 0x179c2f580cd845a 0x4562c7801909ca 0xa2e42880370be5 0x1fb208ac3eb0229)) (q (w 0xa2c2f38115019a 0xb24167858f09ca 0x194c47340cd8032 0x33447985e10f7e) (w 0x7ea066c58f0592 0x45654682510b4e 0x2142145c0fb0032 0x171215bc0370bce))))) (q (q (q (q (w 0xf542f5822f0a82 0x6427283ad079a 0x29e410a828b0702 0xa2c06685070a0a) (w 0x1394167858f056e 0x3d443540cd8032 0xa2e256851a842b 0xbc421f803b0199)) (q (w 0x115201dc2f1059a 0xb3428640cd9356 0xbc429187b285e3 0x1bfa21fc03b0fee) (w 0x116a220c5630752 0xb3c4b741318262 0x148c164880e8983 0xbc421f803b16e2))) (q (q (w 0xbc617887b48077 0x117a21fc06d14d1 0x29c4011450d898a 0x171648687be8a83) (w 0x8a2e5c58308c9 0xdc41f45e185b2 0x14c5764653909a 0xaac4a18a6304da)) (q (w 0xeea029c4e50076 0x8e2136c37b07ca 0x23ac28846858c56 0x144607580c910f2) (w 0x11da195c28d0655 0xb7c3e64477891e 0x1444275884e8d37 0xa5416a881a8d9b)))) (q (q (q (w 0xec1558a630026 0xc045368aa911d6 0x16e42ab822d045e 0x1b34272829909e2) (w 0x163c1f4844501d6 0xfa618886ec8533 0x13aa2dcc69b1035 0x213c075829901f6)) (q (w 0x225438140eb8a22 0xf0c33684271206 0x142c0fe82230566 0x121c48a839f0ac6) (w 0x274214cc11308f6 0x277c07283110d0a 0x121c48a44eb8e8e 0x203c59d847b0a23))) (q (q (w 0x23cc40c84eb0a42 0xa6440480230076 0x2064011828309d6 0x3ac01d88f305b2) (w 0x1152275c2df0533 0xf0a08cc1190726 0xf0428580a5814a 0x1a1610d89628727)) (q (w 0x16862d082931551 0x14a34dc1270441 0xec1558a850602 0x158c56846cd89ca) (w 0x1dbc291875e8ddb 0x1c7605b80ea8dff 0x1ed234dc69b0ecd 0x1cc6342872594ae)))))) (q (q (q (q (q (w 0x1a143da8b5512a1 0x1cc640c873109ca 0xe0427282db0e31 0x16ac34287b514ae) (w 0x1a143da89510e62 0x1a6c08f876685b7 0x1c660928a128d37 0x25d216dc2e105b5)) (q (w 0x111a398c2db0d0a 0x185a15dc2bb07a2 0x1552223c3a9098a 0xb6c0dd4743845a) (w 0xe0408a80c88377 0x6ec16a85230e5a 0x1c6c39087310e4e 0x25e208ac68505b6))) (q (q (w 0xe7c20941bb8d0a 0x26e04d822085b7 0x3ea122c24b0489 0xd5c1a840fb8ffa) (w 0xaac4a68a7886a3 0x274c3e044138076 0x1d9e29187ba8e63 0xec15585cb0a49)) (q (w 0x172e244874e8a4b 0x26ea3c2c5230f95 0xb64392405380a6 0x11c412a879b85aa) (w 0x22a43b247c78046 0x2c40ce880d1016 0x29e403185cf0b9a 0xf942f981cd078a)))) (q (q (q (w 0x2864008848506fe 0x298c09c838d073e 0x4ec01d82ab06e6 0xb542c782d9022a) (w 0x10f421c843b0b06 0xf02058c00f088a 0xf6209cc3a706ae 0x4e405840118022)) (q (w 0x248a058c583088a 0x1e6a0e6c44b001e 0xe9c0e683738702 0xdcc53341cd8162) (w 0x6e60b581b886e7 0x3ac2ee82550e49 0xb6408a803b0372 0xdfe01182d50b1e))) (q (q (w 0x29c43de853f14a5 0xb642ee822104aa 0x2b6a1ecc8d90b1e 0x144234850b014a) (w 0x19ec2928a170a7e 0xf640298a710f7a 0x297a029c8d905b2 0x121c3818915084e)) (q (w 0x277c0d8869108f6 0xb5408a805306fe 0xdcc0e680b111b2 0xb5440680230f8e) (w 0xe4a029c7c70046 0x142a052c05100b6 0x92405040b18756 0x2420e6c0c1017a))))) (q (q (q (q (w 0xb544af4091802e 0x242029c02300a6 0x24643d740918036 0x139407d42498752) (w 0x158c261897c81f7 0xdd410780b085b3 0x3fc01140b1827e 0x4600b801086e7)) (q (w 0x77411d856501d5 0x5e2ac803b05da 0x85a176c4690121 0x159c4a1821f1652) (w 0xa5c01d82ab0812 0x167c554421780a6 0x153442c43758876 0xdd614a8375069e))) (q (q (w 0x15821bfc43d0b41 0x241c4ef4393963a 0x121404843d9822a 0x135c309444588f2) (w 0x118c0a081910082 0x24bc315863d02a2 0x1d94334866d031e 0x292c10d88c91186)) (q (w 0x285c1728105091a 0x1440484851452 0xa0c14b813b0556 0xec2c785dd01d6) (w 0x1484029811501ca 0x1d9422384448a4b 0x202c3a385250672 0x241c2c785dd01d6)))) (q (q (q (w 0xa5c00e803b07b2 0x122402981150276 0x1bdc337830287b3 0x16ac1ec88de8a4b) (w 0x14fe360844487b3 0xadc430843909ca 0x45409d858f0bce 0x203a15bc053052e)) (q (w 0x2b6c42c454d920e 0x264447f821708f2 0xa5c00e80c90702 0x139408a813b00a6) (w 0x4c1ba42178fbe 0x28b42b683ad046a 0xdfc34b437589ca 0x159c04a823b041e))) (q (q (w 0x7401d82ab06ea 0x45409d8053052e 0x24443ef84e5001e 0x10e429f4217842e) (w 0x139454a82e5042e 0x241c2c785dd0a9a 0x4ec01d82ab056e 0xf640298297022a)) (q (w 0xade2728687042f 0xadc1be8aa31519 0xaac2f182e511fe 0xa5c08a813b0076) (w 0x7ea15bc58f00a6 0xdf407d83e711f2 0x1b3411685eb0fda 0xa5c15b85f305be))))))) (q (q (q (q (q (q (w 0x163c272821700a6 0x7ee149840a81f7 0x277c0898497114d 0xa6440542939016) (w 0x239415bc80d0533 0x28b453185bf0bc6 0x163c08a803b0556 0x16fc15b43758026)) (q (w 0xaac172837d8be6 0xec02982970276 0x1daa1bfc217022a 0x17040dc885d04fe) (w 0x11b4234819b0352 0xc0413880c108f6 0xd8407585c5027e 0xb7c2f1835b06be))) (q (q (w 0xe8c1db83b906fe 0x45401d805306ea 0x6c2c780fb042e 0x112c15289e28353) (w 0x6a4221803b0556 0x17120d4c01b03f6 0x10ec2c341b981f6 0x4fc2578235052a)) (q (w 0xaac16f80910372 0x163c02982970076 0xdf408a413f8352 0x163c1d182170373) (w 0xec155813f05ca 0x45409d8053052e 0x88c3c3836e83f7 0x7ec5748509041e)))) (q (q (q (w 0xaac0d4813f05ca 0xa5c08a813b0076 0xd44531413f80a6 0x17cc28282df0806) (w 0x163c09f8ac7073e 0x4fe10b803b0556 0x1e120d4c46908ad 0x100428583c30446)) (q (w 0x21dc0d48a7b081a 0x6a61d18457042e 0x1dbc15984dd0cd1 0x142c2c9827f03fa) (w 0x2a6452e840d01d6 0x45401d80530506 0x115c2468465020a 0x11a45a141fb8746))) (q (q (w 0xe8c22b81a903f6 0x13b442941a98b06 0x8d615b811483f7 0xaac07585e305ca) (w 0xa5c08a813b0076 0x25240eb427180a6 0x45401d80530506 0xb7c13881d78b26)) (q (w 0x4fc2c781a906fe 0x4fc5a1847b01f6 0x1afc3c981fa84e3 0x7ee36f86e502d6) (w 0x96c385809b0edd 0x5ac24b86ad15ee 0x17140fd8a2b10a6 0x14c16f8acf01d6))))) (q (q (q (q (w 0x6a427081150076 0x3c4225837701f6 0x9c40ef824707a6 0xb9204dc13f0b06) (w 0x4ec155809b0372 0x45401d8053052e 0x3ec0d4858f042e 0x83c355409b827e)) (q (w 0x9fa0dcc2e50be6 0x77e428876d0952 0x77c2e0827f0dfd 0x6a402981150076) (w 0x4fe07580fb027e 0x103420088850a15 0xd8409f80af033a 0x6e416f8acf06b6))) (q (q (w 0xec155809b014a 0x14c14b81150276 0xe7c1ea858f042e 0x85c138865f04e2) (w 0x85c16f87848137 0x85c04d88771032 0x85c40c409b81f6 0x4fe2e680ea814b)) (q (w 0x6a61bd83e507f9 0x44c3d084870eb1 0xa0c3e581a910ba 0x85408a803b00a6) (w 0x21dc05282df042e 0x29604d80fb042e 0x35e480822301ad 0x35c2f985bf0531)))) (q (q (q (w 0xb7c04d8217022a 0xa4c11a40d78b1e 0x36c1368487071a 0x45401d81a915ca) (w 0x35c2c182df0136 0x6e616f880c81af 0x75c07540d781ae 0x26c07d8acf090e)) (q (w 0x35c17280a501ae 0x14c14b813b0556 0x247a04dc1150076 0x54c2d7880f0a86) (w 0x236c188860f0dd6 0xec14184810e8e 0x3ac2c9811500a6 0x29604d80f5016e))) (q (q (w 0x29206bc4290121 0x252204dc09b0afa 0x84004863302be 0x5cc0858107021e) (w 0x18dc0a4814302ea 0x236c18886630c56 0xec14182ab000a 0x4540d6805301ca)) (q (w 0x11f41c3838a814b 0x185c4ae8a0308ea 0x10e44b0800f0136 0x12ac23e809081f7) (w 0x5ce21c896101f6 0x202a0ebc55d0f05 0x5ce0b9858f0bda 0x77e04d85211081)))))) (q (q (q (q (q (w 0xd3a0fdc8a50b1d 0x169c2a18717097e 0x77c43085af09ca 0x1e5c30786eb0622) (w 0xc0c3b684470b26 0x197445881fb01d6 0xa0c10b821511b6 0x214408a80530076)) (q (w 0x23a42c7417382e6 0x29404d89fe83bf 0x2c20b9c173042e 0x10e404d8a4301e2) (w 0x2b5c22381368163 0xaac006800b1432 0x10e408a813b0076 0xc0c09f858e801b))) (q (q (w 0x18943e588b10162 0x4140d3814313ea 0x1a4c098845b0eee 0x290c54080db01e2) (w 0xec029828310ee 0x85c04d884d0f56 0x4fe0068439022a 0x17cc2b682df0e85)) (q (w 0x2a542c786c103be 0x10e4006813f09ca 0x133c10b8053052e 0x232209fc2170eb2) (w 0x2b6405841fb8e7e 0x69c07589f50f6a 0x1a44098876504fe 0x2a0406d80f1091a)))) (q (q (q (w 0x14c141880f1486 0x3421c87890076 0x2c608a809b1012 0x59c34880cb0a21) (w 0x2c427286c105ca 0x1d1c3c48439001a 0x45409d803b0556 0x2c609f8053052e)) (q (w 0x6e06584870035 0xe4a058c1730161 0x69c5b5407580ea 0x1d9c20f80750ebe) (w 0xa0c098845b020a 0x32e290874c80eb 0x36c03a822101e2 0xec5408a43091a))) (q (q (w 0x10e4029809b022a 0x340654075801e 0x26c398809b00ea 0x1d0c257407585be) (w 0x2a542c785a70492 0xa5c01d82ab09ca 0x1d416f821700a6 0x27ac44e889480eb)) (q (w 0x5cc03a80b08197 0x1b0400d86a880eb 0x10e400682df0afe 0x13942be87970ea2) (w 0x254a006c03b0556 0x3404d884105be 0x1cec13f80ea801b 0x3ec24684b50966))))) (q (q (q (q (w 0xec00684810037 0x85c10a8053022a 0x45400d803a801b 0x85c10a848100a6) (w 0x1d1a006c00d101a 0x1d4006401b8902 0x12043a7400d82e6 0x27dc006894a80eb)) (q (w 0x2bc2006c00d0136 0x204a058c5af11ea 0x2a0a07dc7c505be 0x189445882b304ba) (w 0x1c06f88b50286 0xb7c40440078506 0x1d9c290813f8136 0xb920b3c09b0a42))) (q (q (w 0xec155858f0bda 0x14c14b81150276 0x25420482ba82e7 0x8bc14a822d1286) (w 0xa5c10b800b0aaa 0x26c4a6801300a6 0xaac272800d089a 0x71450240138076)) (q (w 0x19b431589c70e0e 0x4c0fe80570566 0xd5c2aa82451012 0x2a543a6894d0016) (w 0x86c0b98841014a 0x14c14182970556 0x34089844d042e 0x210c272803b022a)))) (q (q (q (w 0x1eea02bc1670136 0x26c02bc057027e 0x5ac24b86b4814b 0x3408a803b09d6) (w 0x19b448189a6827f 0x2a5400981fd0566 0xa0c20f813f0f82 0x59c01d811300a6)) (q (w 0x4fe08a800d014a 0x180a0b9c1730f7d 0x233c5788017061e 0x50c3138625125e) (w 0x1a0c4e2864b0962 0x29bc283803f06ae 0x209c15981fd04ba 0xa0c155800509f2))) (q (q (w 0x44c226809b00a6 0x139401d8115001a 0x6e416f801a802f 0x5c334892f11b6) (w 0x454007803b0506 0x5e029813f02e6 0x5c0dcc2df101d 0x59c09f817301f6)) (q (w 0x18040c58a7c802f 0x7940f186c9086a 0x196409486350c16 0x22bc15580050eba) (w 0x22c415981ff104e 0x5a094c2830226 0x134a00bc0a50a5e 0x2960b584970d5a))))))))) (q (q (q (q (q (q (q (q (w 0xbec060413f883e 0xd5c05483e300b6 0x1ed43af86fd0026 0x13ac2098b3b0e82) (w 0x139454a813f01d6 0x67c007844d0136 0xec0d684cf0a5e 0x5c0d881a7001a)) (q (w 0x6e43e04013822a 0x4e297801300b7 0x6a02dc52f00b5 0x19a2054c0530622) (w 0x87c15984f1131a 0x132c0b440eb83fa 0x674294848d03c2 0x17402c822d04de))) (q (q (w 0x250c04a850714de 0xd743b280a901d6 0x1ed438e85bf0b26 0x26c10b8283101a) (w 0x14c01d8113089a 0x14e2728115001a 0x24204ac2df02e5 0x3ae23d80a9890e)) (q (w 0x4c02d809500a5 0x4e00b819f0a5e 0x24200bc3110161 0x39400b4053895a) (w 0x15c2908012802f 0x26c48e40138136 0x13aa02bc2170026 0xec02b87cb014a)))) (q (q (q (w 0x85420f8115001a 0x85c04d8013109a 0xc3c57585ae801b 0x236c57081288027) (w 0xcbc194403b8506 0x16e287880e80af 0x252204ac2d50045 0x29aa04dc0230506)) (q (w 0x2ac51940a59332 0xb8438d40b18336 0x4562be87bf0362 0xd2094c35b0b1d) (w 0x20c407880fd14fe 0x22e433087c10f02 0x2943dd86f1082a 0x1ef42818515158a))) (q (q (w 0x343e1855b0b56 0x29624387cd0b26 0x29438a84c50161 0x45455786fd015a) (w 0x1efc3be848708f6 0x4a40cf8acf0afa 0x1d040d68904814b 0x15f43df858b014a)) (q (w 0x1d7c0d38904814b 0x15f43df858b014a 0x88452d809a814b 0x4ac3d988cb0e36) (w 0x1d7c099865f024a 0x127c4ae84390d4e 0x1d04477848d0a06 0x1f0c2ad87bf0b56))))) (q (q (q (q (w 0x26e3e68593001a 0x140c30b852712e1 0x121c23d88ef091a 0x1f0c2ad87bf0efa) (w 0x26c3e68593001a 0x26e2be8acf014a 0x1f2a052c5251045 0x135a04dc09b120e)) (q (w 0x45619c80b19186 0x130c456840912f9 0x22c3de843916c2 0x4a604d87c90bbe) (w 0x131c3af81a50c19 0x1f0209fc7cd091a 0xcbc424416786da 0x1b14518846b0bae))) (q (q (w 0x133c1e783110e36 0x116408286a702da 0x139a0b4c7cb0872 0xcac2c481f709fe) (w 0xc6c4708137051a 0x174c2eb8343069a 0x8c5488a3108d6 0xaac267877d02d2)) (q (w 0x4a404d87c902da 0x10e422c84570d4e 0x285c20880c082d3 0x136c3dd86fd082a) (w 0x18c48189a7112a 0x6b42c6807d0dae 0x1f24487835f06c2 0x11ac1ad85db0136)))) (q (q (q (w 0x5b42678a911462 0x116408286a70252 0x59a060c1690872 0x24ec3dd8389034a) (w 0x1b141d1869b0ebe 0x144c38d87c3119a 0x30401183cf0622 0x1f2c04d87c90efa)) (q (w 0x10e422b86a70252 0x1f3404d87c9027e 0x19242a5868e8183 0x38407489330e7a) (w 0x2bc42d985770b2a 0xa0c1888917086e 0x1b4445c86d90c1e 0x19544d3861281c3))) (q (q (w 0x1f444a80dd01c6 0x1b5c4818113035a 0x125426940dd8b1a 0x243c01180e10832) (w 0x240c3e287b701ba 0x4a43e5858d0dae 0x8a06ec09b0f92 0x3740f788c5121e)) (q (w 0x163436c860f0c5a 0x26c3e481290f96 0x10dc1fa823681bb 0x1b3c457831101c2) (w 0x30406e87bc81c3 0xb4c38d40c18f9a 0x134c07089e10046 0x1b5c48187c50f6e)))))) (q (q (q (q (q (w 0x17e206ec09b0f92 0x3861a684c70256 0x1d7c0d3810b00f9 0x1ec042867b01c2) (w 0x18c44a86fd038a 0x163436b890312aa 0x1f243e680c10e82 0x6dc07040e38136)) (q (w 0x1f240718b2081c3 0x149c30b40e38136 0x130c295877d0f76 0x11ec04d87c9155e) (w 0x1f34060874101c6 0x10e44178a1881c7 0x116408f867b1642 0x1f2421c80f70f4a))) (q (q (w 0x2aba074c1c30136 0x3a426184bd090e 0x3043a080e30e36 0x153c1c740e38f9a) (w 0x3a63e287b70f76 0x3dc08fcacb11d9 0xf7407480970e36 0xac42bb8431066a)) (q (w 0x114423b84550e0a 0x126408b88c70402 0x1b4445c86d90cde 0x1b5c48186cf115e) (w 0x1f2424487cb0b1a 0xbbc21b40e98136 0x1a0a08bc09b0f92 0x19dc30f864f072a)))) (q (q (q (w 0xf7408b833f0cea 0x1144026825d0aee 0x11dc22a8705118e 0x1b6433787c50f6e) (w 0x1b5c48186d11172 0x163436788af01d2 0x12243e580e30f7a 0x26c3e480c10e82)) (q (w 0x19ec0b08194822f 0x121c043807f155e 0x1c6c043c0f7029a 0x4a6082811302ca) (w 0x4a446381170561 0x1b3c45786d90cde 0xd3404d87c90b1a 0x1ef4074875f036e))) (q (q (w 0x3043a087cd01c6 0x1f143db8314822f 0x123c24a86d11172 0x1b6433788c9154e) (w 0x1f2424487cb0b1a 0xde2095c7410136 0x15e41eb82b309f6 0x1b3c45786d90cde)) (q (w 0x45c24a812b0b1a 0x1ef404d87c90766 0xc5209fc0c101c6 0x187412e82b30506) (w 0x4fc21b85ad0486 0x19bc3e287b70256 0x163436888b90db2 0x26c3e484890f96))))) (q (q (q (q (w 0x1254060874101d2 0x38c3de8117091e 0x1d7c0db834d0252 0x1f3407187bd01d2) (w 0x1f22060c0c10e82 0x306060809b1642 0x1f24403808b0f79 0x3242b540e38136)) (q (w 0x155c2a9822d04a2 0x25e04b858c81d3 0x121c23d882f155d 0x45e04d83f90872) (w 0x256c13184bd16bd 0x4ae1e781988253 0x26c3e482c70e36 0x45c3a081290f96))) (q (q (w 0x4ac3e541178f66 0x23ec14f875f01c6 0x1ecc2c686d71206 0x26c3e481170f7a) (w 0x4a6264875281c7 0xcc2ed85810895 0x262401680bb085a 0x2ac54780fd0132)) (q (w 0x2abc26480ad0252 0x11ec44a86fd090e 0x23ec14f875f036e 0x38c36b87411206) (w 0xd1c08b87bd0b1a 0x1df426780c10f66 0xce3e6809b0f92 0x1be03780e70289)))) (q (q (q (w 0x1efc3e684b70c0d 0x1f342f284df0066 0x2aba060c0330f7e 0xfe4214842508ea) (w 0x1efc04d80c101c7 0x26c07140c18066 0xc2071c0330f7e 0x32427283c50272)) (q (w 0x1f2447686f90702 0x3040e481cb0136 0x2c8407180330f7e 0x1352018c09b0f92) (w 0x228436b8903030e 0x1f242c686cf119e 0xc42df85030136 0x3061ce87188067))) (q (q (w 0x29d41ee8a090ef5 0x1f143db87bd0a06 0x240c36788cf0b7e 0x16b421b82430dae) (w 0x1f242c686d11172 0x38e01885930136 0x45e45087830345 0x1f24557843b023d)) (q (w 0x47e07b84870136 0x19943e086950df1 0x16ac018809b0f92 0x4ec018849f11f6) (w 0x804144412b890e 0x11dc22a88c70f66 0xcbc04381050246 0x240c53588a107ba))))))) (q (q (q (q (q (q (w 0x19bc45c88af119e 0x1b6436886cf0dae 0x3043de85030b1a 0xf541f9812b0ebe) (w 0x16fc3e281c3023e 0x164c04d87c90766 0x3742c640878062 0x49451489bc8183)) (q (w 0x30206ec09b0f92 0x16fc06e87bd0a06 0x1d0404d87c90062 0x30609d88fb010e) (w 0x33447783f701c5 0x164c3de80331536 0x2a7a019c031093e 0x19944d287c11236))) (q (q (w 0xcc16387b30672 0x3043af849f034a 0xce01880870e82 0x3fc54885f70e81) (w 0xe0454f82e901b6 0x1b643168a2b0f82 0x1b5c48186d11172 0xcc38d80310b1a)) (q (w 0x2d2a043c09b0f92 0x29ac1ee8477009a 0x44c439897f158a 0x16fc3e287bd0a06) (w 0x1b4445c85930766 0x240c36788cf115e 0x26c3e4858d0dae 0x1c6c3d980870062)))) (q (q (q (w 0x69c3af40878066 0xe8c1c1813303b6 0x1be421c877d1452 0x2862060c09b0f92) (w 0x18433d808512b2 0x1d043e1881f01b2 0x2784535875f0dfa 0x1ef4281809715ee)) (q (w 0x1b3c46785bf0182 0x1c6c2c686d71206 0xc404d87c90066 0x26cc37c4031810e) (w 0xc43df87c911da 0x1d22018c09b0b56 0x4b448c4033873a 0xe8c06484e50072))) (q (q (w 0x23b437c8a9f1452 0x1f240188a350f7a 0xe61cd80318136 0x1cf2030c09b0f69) (w 0x44408487ad0042 0x50c0a489e102ea 0x8e431386af0c6e 0x8a010c0e50dc2)) (q (w 0x151c4d140878586 0xa34011409b883a 0x3662ca89848183 0x37653588d111f9) (w 0xc2c1428a110b91 0x221a071c5930cce 0xa9c11440ff8116 0x48e1548022823f))))) (q (q (q (q (w 0x8a081c2970205 0x40401140f381e6 0x49615380228203 0x8a095c2d10045) (w 0xa8c011413385ae 0x4fe0f980228273 0x8a0a1c1f70045 0xa5c174414d83f2)) (q (w 0x59e14b826a82cb 0x8a06ac29701a9 0x26b401141699352 0x5d652d802282e7) (w 0x8a0c3c9230045 0xa5c00e418b870a 0x65614b89f0803b 0x23da01bc297006d))) (q (q (w 0x299c01141a3852e 0x70e14b824e8373 0x8a00cc0190045 0x9a401140d381a6) (w 0x76e19580228393 0x8a0f1c2970ca5 0x1cfc0a24023823e 0x7be28b87bc823f)) (q (w 0x7ce006885505be 0x7de006851710a9 0x25220fcc51510a9 0x1a5442941ff8b26) (w 0x856289851f10aa 0x223a10bc0b70e69 0x20d210fc0f508fe 0xca2111c07b14c2)))) (q (q (q (w 0x16ac3c0422d81ca 0x21f211ac47d043e 0x18dc04942378a1e 0xca457883350cc6) (w 0x2d32049c31101ca 0x20cc44180930256 0x24e0e5870f07e6 0x1ffc1a386ed046d)) (q (w 0x109426f87570126 0x21d43d8801510b6 0x179423e8b0b0902 0x85c40b81af0eea) (w 0x5605b8235043e 0x2b2a049c42501ad 0x1540c380d30b06 0x1560dc83bb078a))) (q (q (w 0x2bd2069c1d509e9 0x6e441a814d0202 0x10542118b0281af 0x115c2c18ac6829b) (w 0x2c411241878746 0xce442585410786 0x28c30940b18216 0x5040c8830d0082)) (q (w 0x18f42b084630536 0x19b40a8892f0c56 0x394181818f0cd2 0x149c20080b10506) (w 0xebc26683390216 0x1e9c41988830eea 0x133c2df8469091a 0x2a7c43a8757035a)))))) (q (q (q (q (q (w 0x20f2020c85b1096 0x216c21c804115ca 0x42c4ab81408083 0x23f444884c70eea) (w 0x198c307862b0dd6 0x216c425828311b6 0xe941dd40a3835a 0x28c0798175106a)) (q (w 0x212c24283e5111e 0x28e22480db10b6 0x21f431288b11241 0x9d40288a290282) (w 0x18c08587a707a6 0x3cc52683028163 0x42c031802f0162 0x1dd420083bd0672))) (q (q (w 0x20f435e85271122 0x36c22480a30242 0x11a442d884b0f4e 0x2b9409040a3835a) (w 0x10e405180411122 0x1af2020c75710b6 0xe74051c46907ca 0x10e441740b18782)) (q (w 0x145c00c887c8283 0xef402882208033 0x10e454b809082a3 0x11520c7c47d08ea) (w 0x233c45783230416 0x72e2598760835f 0x8bc38787951409 0x82e1d0883083ab)))) (q (q (q (w 0x13da0f9c1f31015 0x7bc42a4217827e 0x216c171885b001a 0x3de07b8aca83df) (w 0x1aea10fc5790b5d 0x8be07786dd1272 0x1b8211ac3e50915 0xffc00842378622)) (q (w 0xe0427783c107ce 0x1b7449c843b0b06 0x242008c22f01de 0x11d423e88b71056) (w 0x3bc110807f0702 0x8d2117c01101f2 0x11741de844508d2 0x1fc09383a50066))) (q (q (w 0x2ec0f880a08067 0xd5418282770452 0x59c03b814b032e 0x11ac2c282dd0bea) (w 0x10bc4c0846908da 0x8d402e805f00b2 0xd941e0865f07ca 0x162c37c82cb0762)) (q (w 0x53c56581690dba 0x884117803300fe 0x4407b80f901de 0xb8c40b405f8702) (w 0xbda050c05f05ba 0x1dd411b81a50932 0x2ee4348757111e 0x1ed4093c5171021))))) (q (q (q (q (w 0x52c0cb80bb05c2 0x11a423681ef01b6 0x17402c84450122 0x53c565816907fe) (w 0x884117803300fe 0xe0407b80f901de 0xf9420a80a100be 0x88403f83c10022)) (q (w 0xe0400880f901de 0x3bc110807f078a 0x4600880f90702 0x1b92019c1f310b5) (w 0x231202cc9c1126e 0x1ffc0d684db113a 0xcc3ab873510d2 0x11841e040338022))) (q (q (w 0x1c4439b405d874a 0x1fe060858880bf 0x21cc4bf84fd0189 0x233c45784970226) (w 0x132451d40a181ce 0xe343168afe8177 0x43426a80cd0d72 0x3de240875681df)) (q (w 0x1f2207cc48110d1 0x53e43e814b8a2e 0xa0456581c301a5 0xb406b8035017a) (w 0x67c1c0800b010a 0x11d4049881716ba 0x1c3c43487b1015a 0x1d5c0d087750356)))) (q (q (q (w 0x2e008873501f2 0x1ec110850105f9 0x2b4c056800b039a 0x1dd4387847d0f62) (w 0x3e43ab81a10356 0x1cd443484750126 0xbf2005c19f0022 0x88c1de402d81e2)) (q (w 0x2b40aa80ab080e 0x1b7401680eb084e 0x1c3c40b819f0702 0x1d5c0d387750362) (w 0x4439a800b035a 0x22bc46789088017 0x1ee24c80ee806b 0x2604042c4e5136d))) (q (q (w 0x2d411284870912 0x1ec42d40b58702 0x1cd41c080f1153e 0x1204434800b0022) (w 0x43451b829e80f7 0x4439a8a9f10b6 0x2f624088690016 0x36c07e80cb04e9)) (q (w 0x1204434807b017a 0x1c3c03180110e6a 0x32e211899e80f7 0x1ee3ba80b500f5) (w 0x20d402e80cb10b5 0xb405e80db01fa 0x1ec049840110d2 0x4439a83810eea)))))))) (q (q (q (q (q (q (w 0xf5405a870f00c6 0x10040bb819680bb 0x3f4105883480f7 0x2bc028807b01e2) (w 0x17407880fd106a 0x2b2c2448b1080bb 0x3ac1c083cd00ba 0x43424c85b480bb)) (q (w 0x4439a8a9f10b6 0x108c3ba80630016 0x71c43481c50e1e 0x5ec40b805d036e) (w 0x2254112405d80ba 0x1ae428b80110e6a 0x223c00e887d0c5a 0x2c0a48627046e))) (q (q (w 0x1743ab80e500c6 0xbaa03dc0110e6a 0x20d200cc21b0032 0x13940c583570372) (w 0x1ec1c0851710fa 0x2bc0958030815f 0xbb2018c07b102e 0xf1c1f6895d15ae)) (q (w 0x9d406382270872 0x216c54f802f0f92 0x11944db407b8062 0x216c54f8439018e) (w 0x1ffa03dc07b0062 0x88451e84610082 0x2a7c21c802f00f6 0x1cd41d9803110b6)))) (q (q (q (w 0x152018c05d0022 0xe0436e802f0206 0x11d4049805d0022 0xb9a017c03110d2) (w 0xe04017847d08fe 0x8e2017c03110d2 0x394031800b0b8e 0x223c18880110e6a)) (q (w 0x6e402e875708fe 0xc44348381005e 0x5d40798220805f 0x94c43e4031953e) (w 0x1ec41d080d68083 0x11d404983bd08fe 0x20d202ec02f0702 0x76c011810109a2))) (q (q (w 0x155c18e824b0246 0xc9441a402387da 0x20e409181db0202 0x1614011807b8b76) (w 0xe0409f821712ca 0x6640194023805e 0x1541d28415102e 0xdcc08088350782)) (q (w 0xc7409181db01b6 0xbc1c086dd00f6 0x1ffa019c3ed00ba 0x18b400c872b0332) (w 0x109c26d870f0d72 0x8c3e4800b082a 0x17443480110e6a 0xefc1cf89b68033))))) (q (q (q (q (w 0x2a7c41c885b0032 0xcc0a181250aae 0x8c3e4802f0702 0x4e44b2401987da) (w 0x21427740338b0a 0x1f241c080330032 0x156c41d40198046 0x24c1e24023892e)) (q (w 0xbc1c0886908ea 0xef447282348067 0x1741d1814e80bb 0x20cc3e4843f10b6) (w 0x189c0b684cf1106 0x223c07282370d5e 0xd6c4f3813680f7 0x17d458782c501d2))) (q (q (w 0x11ac03b81a3018e 0x2c41f2823512ba 0x2a7c1d283a3078a 0x6401780110702) (w 0x1de01984cf0cbe 0x172010c09b0041 0x1ec010885b00ee 0x4439a88330702)) (q (w 0x64017800b1106 0x5b44478033099e 0x28ec0b08af88043 0xfc0db834d106a) (w 0x126401e873d0eea 0x39c06f868f091a 0x1a0454d8a8901b6 0x20cc16287ff0226)))) (q (q (q (w 0x1394447809b1106 0x1cd41c08981102e 0x2c01980190022 0x16cc2b984da807b) (w 0x189c31688b90d72 0x39c06f873d00ce 0x8e4315806c807f 0x123c3d683cb007e)) (q (w 0x20cc441809b07e6 0xf2c5138a88807f 0xfc30a80d903ca 0x216c04d803d0f92) (w 0x3ac24383f30282 0x1cd441980210eae 0xcc00588830022 0x2792010c019111e))) (q (q (w 0x53201ec06d00ce 0x1c3c50680ad0156 0x225426d8775091a 0x22aa01fc29f09aa) (w 0x100c4f7405d8946 0x2c04033ca3b0812 0x21f402e8775069a 0x220c1c0898109ca)) (q (w 0x1ab445786b90c5a 0xcc0a0885b007e 0x4439a800b005e 0x19c4c0405d8dba) (w 0x1dd41a68b010702 0x151c2d6857707de 0xfc35788b900ba 0x3ac243814110b6)))))) (q (q (q (q (w 0x8418888170eae 0x2c00887350dba 0x644478033005e 0xfe1ce83c08043) (w 0x139443e802310b6 0xbc00583811302 0x84448888f0066 0x286a02ec48701d6)) (q (w 0x29ac42d848d093e 0x2bc43ff80410046 0x1bac36f860f119e 0x1d5c072831111fa) (w 0xe04010889100ba 0x6400580110e6a 0x29a2010c88f0066 0x272c1f74023807a))) (q (q (w 0x126426a88bb0a8e 0x1062448020807b 0x176019800b113d 0x27443ff82c5102d) (w 0x1043ab814b00ba 0x1cd4010801d10fa 0x106008800b0032 0x1dd42ef834d0bad)) (q (w 0x123440b88910b3a 0xcc02084970932 0x68c17f40418042 0x2a7c41c8489073a) (w 0xe0400f804110b6 0x8400c802f0022 0xe0401f8838803f 0x205a01fc021005e)))) (q (q (q (w 0x125c3ba88911392 0xe3420480cd0932 0x10401789ee8083 0x8401f885b1072) (w 0x862017c00b0066 0x1d5c072802f082a 0x64019800b0912 0xbe00887350042)) (q (w 0x2242020c4270121 0x27443ff826315ba 0x1cd401080190016 0xcc01f885b0022) (w 0x226c40b86ad0c4a 0xf7c0b8405d8042 0x18e4361868f0aea 0x1ae43598259112e))) (q (w 0xbd43a5857702be 0x156c2cc894109aa 0x18cc1318891092e 0x2439e87ff0cf2) (w 0x44c0868a270b52 0x220c41981110212 0x13 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1491011),(3,144296672407940112621859237044169738469395),(4,19184919546581332794560311068391844150051136028665071815262212),(5,1117018615159128097),(6,2040039),(7,163),(8,15369576601),(9,114859316620756203868667949),(10,9408852898019150037112),(11,37783433354930146722947097),(12,1117018615159128116),(13,15101067292),(14,9335092916379678318617),(15,1117018615159128069),(16,1135043460908785784),(17,58491711151697928865143224459474501657),(22,125907571548307),(23,9150616506933885992982),(24,1031442525657808948),(25,1117018615159128160),(26,15237582622516214161430),(27,1139537709519003701),(28,106114147360808),(29,562197647966791730944219014152751562432537),(30,37782510923162962289221657),(31,1117018616099315832),(32,981899631423725713),(41,1148541615004565708),(42,8449545644995540959284),(43,57729417890313586323169300),(44,69827377963116),(45,15302393959),(46,15201234135353239609464),(47,9297843639466133823521),(48,16711483432),(50,10330320810210796642311),(52,14647043593583743614985),(53,123615875086315979421130761),(55,10330505473188882989061),(56,1013415480079400988),(57,10330613570575056158737),(58,123709420126236),(62,544953148775776264),(63,1126024165750628404),(67,16711606324),(69,16979533911),(72,14631420108),(73,123709689569481),(74,16711688244),(75,544988887064502297),(80,8376949632397779478530741355356181),(81,1117015317161820280),(82,38387453493340096380002329),(83,9961593115210722435078),(84,14631420061),(85,4503172830366779974592985813885070),(89,515045321926098099812703469702),(91,17114800353),(93,9408911459111648346271),(96,12013690932),(98,8376949633909195151582347344945156),(100,127008962584740),(102,3579091736498079531030),(104,6288178391236706028193770704879641),(106,100067571884085),(110,4686036001306804920349),(112,9408807857625299656851),(113,63144577096415980023006917350217949190),(117,1687709),(118,69521425950599287018160262),(121,10000425012),(122,16711950460),(123,136354542321692),(124,136349978919008),(125,16710983720),(127,68177841971287),(138,314466089897847845463141826577),(139,4259615217133082459089990270190542307224551454),(140,12617996332615961337863),(141,212945636025492529259076435972),(142,1139528366891671624),(143,983009018435182891766537846788),(144,9408956492909435781240),(147,15436611625),(148,77076658808251026444042385),(149,12953395252),(150,118209782145156),(151,1040457422635384996),(152,1040449725516734599),(153,11342651444),(154,69827377963068),(158,12986944728734103691285),(159,125905424130100),(160,140202162643145),(168,62871559102898836817985668),(169,1711436586065633340),(173,193529012559904),(177,8523364146486898344072),(178,1116992774421545013),(181,124830113842983000930181145),(183,299612320325443395514253123604),(185,118210654576692),(186,118210989957172),(190,16948995741288587545664319651470974980),(191,1040449725516685447),(194,1720444882952609847),(195,9408879931166014693577),(199,15101255881),(201,8449613206687204286623),(202,9334737104521325355032),(212,127008023093449),(215,124830113842981351662739478),(218,10537312390),(220,13154541620),(221,136902620676120),(222,262474421489161483201370275844),(223,139101643677724),(228,138548733771828),(229,9445881507353758130336),(231,28317776298909169624835092882556359134184931999748),(232,126045163959114853190877234),(233,224307217989731),(234,5030515478852723785504544193970192),(235,2576140874392338474293129160089644),(236,999917324575228036),(237,103365100068916),(238,1720444884026351671),(239,17114800252),(241,69823362190011879207272501),(243,11437553313092724973609),(245,11363649242107861958661),(246,10773348923201055662084),(247,117658012811350),(249,16711860310),(251,136903559659561),(252,126458199195721),(253,983018085378861543177628884996),(255,4686035973816061239321),(256,103374594981762691779411975),(259,4686022490505305563183),(260,10847144907794660253702),(264,1040455773166428295),(265,66526292500535),(266,9298122895633547206742),(268,3579028655863706599444),(270,1860056470931497033),(271,1711436585125773363),(272,9798992004),(274,9150490359409638965264),(277,1806001728584532012),(278,26296424243129542303260697),(280,1400689311288639550),(281,1076487318964658377),(282,1135030266031120540),(283,1878069767647240212),(285,102266259734690),(288,11363685274753373151252),(294,69219341880469543971930260),(298,138553969123529),(299,38388006895662307666550809),(301,1585336894332592153),(304,14093884496541143916583),(306,1720444885033271343),(307,84629271732816998652125189),(313,122060220391571),(316,999917328266420381),(318,125354929758238),(319,38388006882151508784439321),(324,262474119257666047147497807878),(325,1153061707440677054),(327,15302393977),(342,138553901154345),(343,968379483134803998),(348,16711360564),(351,114859316629765052390809620),(352,12282306612),(364,9445881522747994726607),(365,9408879922918737567889),(376,136902083002408),(380,130870721258093759498174490),(385,11437553313092724842521),(393,208915598254109),(395,869298643609600157),(396,118210788794515),(399,125358687854678),(400,1801492083522560018),(403,14462814841979846115358),(406,4686035998007800332320),(416,7895909108658213396501),(418,1540300898059345987),(420,9298199470571108483268),(421,124830114095222515898785879),(424,1040455772696813703),(427,127008760733831),(430,69824827285535),(435,1459221259950268420),(436,188022797295683),(440,1148541614467727495),(441,10537312308),(444,30830486416546752706707495),(449,8523364146487838040226),(451,125908712800453),(487,563016477431799833),(494,114860939934234693262360653),(496,15680218895398507937804),(500,1589839391495528468),(504,100617327526020),(509,7933005284632488460420),(514,138553901154425),(519,1139537163924217958),(523,1540282755445891091),(544,1153061707843297487),(546,2072782),(551,109961766969374),(553,32038858770779428822024222),(563,15237560095721782919194),(567,544953148775759880),(568,16980582625),(569,9372081020809457844379),(571,1540284404982276118),(577,8486466154740724072582),(590,12986944721041146249247),(593,1540281106178498585),(600,14499438108649850052614),(605,999917325649092740),(608,16711606296),(625,1387141674538803220),(627,15436906723),(646,7933045821429597331606),(652,7181353014),(653,1153061707239350462),(665,37782953658532082238308398),(667,9335052418625903861922),(668,1720444882952609823),(669,1540282755446136851),(670,28318010464902690997973752619012672195767316824068),(676,8412719718539650654308),(680,9372081034555299676359),(683,138554371571884),(692,9372022475663905243337),(702,16711950529),(724,1823994134176776196),(732,139654687866920),(734,4686036011199792324653),(741,139102582915100),(746,1153061709319626942),(752,16711491636),(765,1769950938648330244),(766,139654956302364),(767,226505905651744),(769,1769972931565568044),(770,1842008532686258180),(772,137454121574547),(775,3547445),(776,11437445226701668032534),(779,14899929286),(780,3318031),(781,3547409),(784,193520556818505),(785,869299742987010207),(788,1540300897656692758),(789,3514649),(790,3547417),(791,3219739),(797,8523427206779433664659),(799,3547423),(801,3318049),(802,14794766178158820032578),(803,3252517),(806,3252519),(808,631419243951253399769156255906),(811,1787978535861379090),(812,1819512527466643500),(813,1842030525603495980),(816,208915598884965),(819,1711436586065240109),(821,3137847),(823,3547447),(824,138551887888505),(825,25502392427),(830,3252549),(831,93702598165064096694992915),(833,767611684168060962188527058950),(834,16711491608),(836,3449161),(837,1878068121400131634),(838,62569032400989367489888392),(839,14610298737421724516418),(844,109961364316184),(845,8523395679379461972100),(846,37782510923150869070585881),(847,3800466180030908219465),(849,3449175),(850,970638686314141785788682256390),(851,122060220809351),(856,125909249327237),(859,62871706577752443885592712),(864,1040455773166649551),(867,109961632751644),(868,119998505593084561550655492),(869,38388006895683748143300637),(873,115465033918161135172050969),(874,11363757329598631878681),(877,9335020885730118615199),(878,15369576611),(880,1878069768117198868),(881,15302459513),(886,9445881510652964102334),(887,138553766936697),(893,2576128491667288936085707345477676),(905,136354744303736),(913,1117002666804568105),(921,11400650846885391155222),(927,14647012062339038109700),(933,15053020599039849799746),(937,67103020796430335752716433),(942,1783483730447679532),(957,262470492037476332793191841836),(959,465523892125557326400555437718122614956036),(960,1135033013870600340),(961,2576128490155799620174094440783916),(965,252559716987521837668862312452),(966,1585320401255530527),(967,7895945109968381460552),(968,139653278580839),(972,1008926177124515936),(974,13423345785),(975,16624574865262901811396616),(977,136354743648297),(980,1040455773166289031),(984,136354543026296),(988,16644866089),(1002,869299739899117598),(1009,864776898751209525),(1012,4686017983607143129113),(1034,1585336894333050960),(1043,11437373172956055117849),(1050,1116972980930379896),(1051,68177841807427),(1054,9150589481488032718968),(1075,12618144951404268347417),(1081,15237433991081509568537),(1094,10330505465492771381255),(1098,193520556253201),(1100,15436611705),(1103,154487894032416),(1104,1720444885033271358),(1111,3383639),(1112,3383607),(1113,15436677241),(1114,18740379584583234373206036),(1116,3416445),(1117,3121505),(1118,4612235510914549940301),(1119,109963377582134),(1120,76473007681313984501850274),(1123,1540282755446104086),(1124,1396149973036736534),(1127,3383679),(1129,15237433991081979469849),(1130,10330568523584068886553),(1133,11363757328498918924313),(1134,10268639272),(1138,140202431144134),(1144,3579091711206292111377),(1145,17114833145),(1146,3121461),(1150,1711437685778194461),(1153,3514721),(1154,8053391384),(1155,16980582593),(1157,8523395679382683246727),(1163,1878069767647412269),(1170,3088693),(1171,2531449),(1172,544965795038658580),(1173,139651399532647),(1174,112713432350856),(1175,3416373),(1176,864791195288797237),(1178,125354527105048),(1181,14430011540),(1182,7379517332449589927959),(1183,869294791694139432),(1185,127008962560166),(1186,16948995716527066676862577939511820292),(1187,1391642524783001622),(1188,4612235486722340921369),(1191,169882936098876),(1197,1148557007093506231),(1198,14899929238),(1200,1040455223410835663),(1203,84628017435285879810891796),(1204,1585336894333050953),(1205,118210789040275),(1206,15436677161),(1209,15436677312),(1211,14430027926),(1213,3137879),(1215,103367843486942513972305945),(1216,1135033015347019972),(1217,229256563998780),(1219,4612235510913610252320),(1221,1387141674270367780),(1223,1720444883556851799),(1225,1396149973036736550),(1230,8486204919017993150497),(1231,3579060207449779937300),(1232,1040457422434017446),(1235,193520556646432),(1240,10330415389651463372805),(1247,193528073035808),(1248,208915733127276),(1249,14899929223),(1254,139098824359964),(1255,1031448573240516772),(1256,84628017354219986402648089),(1258,1720444885033402430),(1259,109960827248721),(1262,846844681832268992830538719254),(1263,864776896871931929),(1268,14093884498192089202719),(1270,1387177408666705956),(1276,1396146124611698710),(1277,8228216240753963761694),(1278,9150553421901131186296),(1283,193520556679200),(1285,103366367625806230646415382),(1287,11437260579116744433689),(1288,1711437685778587708),(1290,208915598377019),(1291,127008492937417),(1294,1004420927289540638),(1295,544953148775776276),(1296,210015244607582),(1297,1071983720075550921),(1299,15089828501747556081668),(1300,127008023060630),(1301,208915733127269),(1303,11437229051169768464409),(1309,1148548762098712766),(1311,126454038732824),(1314,138553901154377),(1315,122408425186410819356295234),(1316,127008023060575),(1320,126454307168284),(1322,126459138850857),(1324,11363757328497979400217),(1326,968389382498754719),(1330,114362699792517),(1332,123323420585954959998599200),(1333,1720444885033345118),(1337,1720444885033402462),(1338,14093884498192760496175),(1339,103374594950219900188172295),(1345,262474118076930293647676858374),(1347,194072191590460),(1348,37782510954693659118010390),(1349,129757876101284),(1357,436899197472735254),(1358,869283245211238428),(1359,125908511432852),(1364,1126026915805282482),(1365,1720444884831559711),(1366,1585320400517308441),(1368,1148544913740849359),(1369,10330613559580208341014),(1371,619042261483807790925434208406),(1372,12617996332615759814681),(1374,1071983720276877513),(1378,14093884498193632993367),(1379,1148544913740783817),(1381,125908175888532),(1383,17114800321),(1391,14647165178680061501444),(1394,14094540948),(1400,1387141674270367764),(1401,1071983718800367782),(1410,138554371514557),(1412,1157562008867946598),(1414,9408979014204631015586),(1418,3456787025699210404754584362781139278877630486),(1427,125359358943328),(1433,15436906617),(1448,139101643276316),(1453,136352864600105)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2735175 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19e24b855b0069 0x1d5c0728009005d 0xcc00f800b0912 0x8400c801d10fa) (w 0xfc42d80110e6a 0x205c02e88cf115e 0x7e4ad84448013 0x1ffc28b82c50f91)) (q (w 0x22442ad80350226 0x1ffa017c48d10b6 0x1ae431689d1003e 0xbc244875709aa) (w 0x21f4019800b102e 0x1cd40108019003a 0x123401f885b0022 0x2424685ff0012))) (q (q (w 0x1ed2004c00b0066 0x127c29c400b8072 0x297423c8090803b 0x1f2200fc439090a) (w 0x264a005c00b00c2 0x2322017c337040a 0x1cba019c9930092 0xb7400540358a2e)) (q (w 0x42c19c88b48073 0x9844c9403f834e 0x12619b88b1119e 0x288a02ec3110269) (w 0x2a030c6c10ad2 0x2443a406d827e 0x1ee28a87f880ef 0x2a042c5150e99)))) (q (q (q (w 0x16ca04dc6850a46 0x7f44ee40af8622 0x44c2828507071a 0x131425f87988163) (w 0x2f611888c8816b 0x31e28a852b10f9 0x2a065c08b0e9d 0x63c42740d3859a)) (q (w 0x22c3f940d790da 0x12f4261809081b3 0x3be0068b0881d3 0x2d2051c4010145) (w 0x130c0c340b5896a 0x406007869a81e3 0x2aa081c6dd1181 0x69c01e40ab836e))) (q (q (w 0x426171800a807b 0x2a091c27b0015 0xb7c00541258502 0x4e6162800a826f) (w 0x2a095c12b0015 0x23c005408d811a 0x20e041800a811f 0x2a03cc0790015)) (q (w 0xb0400540818102 0x50e107800a827f 0x2a0a5c20d0015 0x7d4005414d83e2) (w 0x226044800a829f 0x2a099c1330015 0x8a400541558bc2 0x57e10d81648017))))) (q (q (q (q (w 0x1a0b0c21b1261 0x288408b4007820e 0x45e03684f2820f 0x59640780111011) (w 0x1e2a0b3c2bf08a5 0x5a6026839100de 0x39c0a280250539 0x52c1d3894282e3)) (q (w 0x19c420286ef0a5a 0x10f4328855082ef 0x260411083d10c12 0x3241c0814f029a) (w 0x14b44a184e50a0e 0x1bbc33887ab080a 0x20420bbc14b02ee 0x5ee006872f05c2))) (q (q (w 0x2fa0c3c4190939 0x16b2027c0c3009e 0x22bc1b484a30a66 0x164c1328a730aba) (w 0x12a429c86d11172 0x1a642c686cf119e 0x22c39b40bf889e 0x2fc04586708187)) (q (w 0x1fc41638808817f 0x2fc295876906ba 0xd445328220817f 0x2af427285690806) (w 0xa1c14e418b8746 0x12c0a2419781be 0x204110404b808e 0x3f425d40898112)))) (q (q (q (w 0x210428a886281fb 0x1ac20d0c00d0333 0x25da0a7c4e5029e 0x24ea028c3a500a2) (w 0xe240b941a38712 0x696298813282e7 0x138a0d5c603064d 0x144c43141c38616)) (q (w 0x79616c8444839b 0x3b6259837101d9 0x16942b281230475 0x48e2eb85d906c6) (w 0x159411d814d139d 0x146c2ec85a50122 0x536272800f0bae 0x185c2ec840901d9))) (q (q (w 0x242076c4b30872 0x2420f8c6ed0516 0x24a0fac4750972 0x14a049c4df08ea) (w 0x14e23e8093096e 0x6440c6849302b9 0x636092800a82bb 0x1ae50f806b08dd)) (q (w 0x2420c8c1ad140d 0x23c47280f1125a 0x14ec3c5408f8746 0x5f2078c3350232) (w 0x69c390411981be 0xc2c50a417d943a 0x47e08f875c840b 0x1e603c80830441)))))) (q (q (q (q (q (w 0x10e424280e90a6d 0x2041de40e9801e 0x3ac11a83fb0442 0xdec00781750372) (w 0x3ac528420b8122 0x1d12106c405079e 0x4451f420f879e 0x3a40a08b33041a)) (q (w 0x139c03f42179166 0x82c01883fb0b46 0x1a9c22b821702ea 0x22cc0c7814101d2) (w 0x116203fc00f0872 0x1b6433788c9020a 0x5342c6832f0872 0x139455884450bea))) (q (q (w 0x285c2c588bf0dc6 0x177c0f240e980fe 0x1b5407586c6829b 0x22fc074814d0ce2) (w 0x40434c84e51562 0x1fc50b86e3029e 0x18ec11040e9924e 0x1b8c23e814f0122)) (q (w 0x10e4074837112c2 0x3a6007807f142e 0x117c15e83ab07e1 0x2ada080c14b025a) (w 0x141c11085d10522 0x139409681010422 0x3a40a586e3029e 0x3a603f8a170872)))) (q (q (q (w 0x30411081430f51 0x13cc1c385a31552 0x53c03684e51562 0x1fc50b80e90dc6) (w 0x83c38f407f8872 0x40639f89f881d3 0x51a03fc52d00fd 0x4b60d38149027a)) (q (w 0x1c8209ec4850e6d 0x23e44c879d011e 0x28fc49a83a30691 0x24401c813c8293) (w 0x4f603f84c3097a 0xe4393837b0291 0x1fc26184bd0122 0x23c09e85ab0a56))) (q (q (w 0x5444bb408f8a5a 0x12140d4820c827b 0x12f4048879d0293 0x546047807f0986) (w 0x274031804f0165 0xf3c3a6812d038a 0x275c0928485109a 0x130c25e8091098e)) (q (w 0x14ac2df89fb02a2 0x136420a86d90c5a 0x123404786d71206 0x2440a4858d00fe) (w 0x23c03f84c3097a 0x121c39d404f8a5a 0x24426381ad034e 0x4ba04ec4c3097a))))) (q (q (q (q (w 0x12f445986e300da 0x23c04e804f0986 0x4f2059c52d00fe 0x6e41b9823507f6) (w 0x5d4242837b15ca 0x23c04e804f0166 0x12f404884b30872 0x13e007807f0986)) (q (w 0x12f404881a90399 0x14ac02788410986 0x65a027c07f0966 0x1454393407f83da) (w 0x143c03b884a811f 0x213204ec87d018e 0x13140c940b3948a 0x4be28b8a54825b))) (q (q (w 0xd9a09ec51710c5 0x75c450402b8056 0x22e4467866714e6 0x5262c986af0d5a) (w 0x10e4485814f0441 0x5d639f814682a3 0xd9c01580e70539 0x1dd4082850c8057)) (q (w 0x212c20f803f0432 0x89201fc0e5035a 0x4141e18775022a 0x28a452e848d0146) (w 0xea421c803f142e 0x28e09c87fe807f 0x5342228891007e 0x1cd43ab8869013a)))) (q (q (q (w 0x212c2a28076807f 0x1abc37589a7015e 0x6b457886e10c1e 0x28c03bc31101ca) (w 0x1cd43ab803f111e 0x20c346403f90d2 0x2b40ce89fd0132 0xfa04cc125036e)) (q (w 0x26c40ba41158912 0x124003875d00d2 0x1ab4185830f0c5a 0x107c4d389870d72) (w 0x6a441e414d8b26 0x20c0ea4175942e 0x26422f862313fa 0x3ac41e83a9015a))) (q (q (w 0x10e40db870f090e 0x6c40a64083801e 0x220c0ba884b0106 0x1cd412b87751066) (w 0x223c01f809d09f2 0x3aa041c869022a 0x1c3c263834d0132 0x2660d381b10eea)) (q (w 0x3840ba81510e25 0x97c0ae40e1898e 0x18c43ae8335056a 0x245c0a3820500d2) (w 0x19bc316863f1172 0x86435c86af01be 0x42c141841f134e 0x285c0d48120829b))))))) (q (q (q (q (q (q (w 0x3843ba814d1096 0x1cd40b688331106 0x224404e80991122 0x223c01f87350106) (w 0x212a01fc869022a 0xfc05140838a42 0x2664a78af0807f 0x386185830f0eb9)) (q (w 0x1e8a01fc03f102d 0x2d6c01f40098012 0x28a01fc03f0012 0x39444885930132) (w 0x11fc44783110e6a 0xd640764115807e 0x17943d884410396 0x3b601f8757022a))) (q (q (w 0x205c0768481007d 0x3c31140ed96b6 0x4860078316822b 0xe0a0a6c00f1619) (w 0x3c36d415d801e 0x2ae00780aa82db 0x3f202ac00f00a9 0x3c09140fd801e)) (q (w 0x3e00781628247 0x237401f818f01d9 0xfa076cb5b007f 0x1faa01fc0ed0012) (w 0x4dc01f40ed826e 0x5d6244875482c7 0xfc28a800d1021 0x28744ae416382c6)))) (q (q (q (w 0x7620c9c1050216 0x3f44e182730346 0x69c4ef817d0eca 0x5f6006896c81fb) (w 0x20220b1c03f02c6 0x58e0b1803f026e 0x6762c781370be5 0xfc006896d02c5)) (q (w 0x29400f876482c7 0x206c408880d0ab6 0x67400681370e42 0x29609b82f0803f) (w 0x1dba00fc18f003e 0x7c0b1419d8a92 0x61c0d5401f807e 0x2bc189825d0a66))) (q (q (w 0x1abc37582b10566 0x183c2ca85970cd2 0x1d1c46d8949046e 0x2a7c07e80db01d6) (w 0x204c15580050506 0x23d405740fd8326 0x3ac3a340af91b6 0x3f44078545015e)) (q (w 0x4dc482880d1032 0x23cc05b85bf0282 0xa0c01f8163003e 0x58200fc03f014a) (w 0x296155858f0bd2 0x29407ec00d0559 0x3aa052c01f007e 0x95c3aa877114ba))))) (q (q (q (q (w 0x10e4141888103fe 0x58c01f800d0a2e 0xd2052c0a5003e 0xfc0528035801a) (w 0x63c09e40a5803e 0x7c01f80a5001a 0xb243fc40a582c6 0x340b0c8110283)) (q (w 0x7c01f80a50a2e 0x4be006812e814b 0x16fc2c7851701dd 0x7e01f801f014a) (w 0x422052c1630022 0x145c006886f0a46 0xfc00f80a50212 0xfe06a8472803f))) (q (q (w 0x216c44780370139 0x5c05140a5803e 0x5e43a85450b26 0x356413866b13a9) (w 0x2bc40e1810d0679 0x22843bf80e700de 0x3be322867704ca 0x22340d984210769)) (q (w 0x236c015816900d2 0xcdc159867f0d06 0x1ffc1418113104e 0x3bc254852f0272) (w 0x183c316866f102e 0x1a2446788af0dd6 0x1a3c33e864d0dca 0x220c41986450c82)))) (q (q (q (w 0x224442586df043a 0x1cd4041801f10b6 0x16c4374890312d2 0x212c44880a50b26) (w 0x73a015c01f10b6 0xcc407380df047e 0x26441383371316 0xddc3ff83e10506)) (q (w 0x20cc29789810272 0x16ac00f885b1106 0x1bac307866f0dce 0xf6c44885930b62) (w 0x1394425841b0a8e 0x44c0d7406990ea 0x224442d81390ffe 0x148403488168107))) (q (q (w 0x29439a887d0056 0x157c06a402b9096 0xc2c25386fb0f06 0x25ec5394069861e) (w 0x1bc2ae80e10d92 0x2f43128783066e 0x1ffc08980690106 0x220c419852f0272)) (q (w 0x205c448859310b6 0xc3c00f884b10fa 0x1a601580a50e6a 0x25a4434831101ed) (w 0x151c2d686e91206 0x216c42588910b26 0xac03480a5003e 0x216c0b580f88057)))))) (q (q (q (q (q (w 0x5c3ab80a3003e 0x21d433086df0e6a 0x22442c985ab0042 0x16ac01088750a46) (w 0x205c015887d014a 0x55c0f48a58802f 0x114c33a862f0bf6 0xbcc0898111067a)) (q (w 0x128c20b88a104ca 0x22bc46784670c52 0x20cc37586df0c1e 0x10cc25085931106) (w 0x382015c01f10b6 0x18a419b86a103a2 0x164c1418113017a 0x114a034c4330942))) (q (q (w 0x233c25188a104ca 0x4e2041c4a1115e 0x1a43ff80a38a5e 0x212c0158a2b0b62) (w 0x2942c987351106 0x216c00b8891102e 0xac33040bd803e 0x164c2d5802110ea)) (q (w 0x29439a8017017a 0x13e404e40179122 0x48200bc0170057 0x71c09185d90aca) (w 0xa0c58a409d8bca 0x28c42540bd8226 0x19a435080b08147 0x176c51d85911306)))) (q (q (q (w 0x1dc3ab80eb0ac6 0x1dd41a6848d0ffe 0x205c00f885b0932 0x81412e81aa80ef) (w 0x22e448b88d310e6 0x2a2435786ad034e 0x21a420f807709a6 0x212c00b85bf1106)) (q (w 0x44c141887d014a 0x7c42d87350ffe 0x1d5c197822c80ef 0x216c3d884810dda) (w 0x5c03b85e5003e 0x1cd43ff887d102e 0x57c03c868c80ef 0x66c05580cf02f2))) (q (q (w 0x1c3c0758129015a 0x6dc336862b00e6 0x12643ba80bd069a 0x205c2df888310d2) (w 0x1ffc08980171096 0xc3c00f885b0e6a 0x123405283110eae 0x29418887570902)) (q (w 0x1bc01d80f080e7 0x22bc4698873017a 0x1ab4337862d0c1e 0xc3c18581130d72) (w 0xec31080f88077 0x16fc441883300e6 0x1cd43ff884b002e 0xc443ab801f10b6))))) (q (q (q (q (w 0x205c05180a500ee 0x209a01dc84b0a2a 0x1bac33782b306f2 0x44c14185b30a46) (w 0x8940c6406f8a8a 0xacc44a81fd0e1e 0x1ba40f0866f1206 0x16cc291898b0dd6)) (q (w 0x216c3ff81130506 0x1e7a039c545003e 0x11e1448047009a 0x225438782db01d5) (w 0xc3c05e866d1206 0x1ffc3ba85bf1106 0x1ca03bc01f10b6 0x126403b806f0e66))) (q (q (w 0x21f41d98817092a 0x151405787570226 0x1ffc00f885b0506 0x148c33786a480df) (w 0xe5c35c899f0962 0xa0c02381870832 0x1ca023c1a70226 0x1ce2a285b311ea)) (q (w 0xf454d80470199 0x1bc0398077034e 0x21d42a280af0eae 0x205c44188330042) (w 0xa0c447887d0766 0x7c42d87ff0226 0x7c41888056807b 0x120423e80db0eae)))) (q (q (q (w 0x223c01d8735002a 0x179400f885b006e 0xf44348817002e 0xec00b87350ffe) (w 0x7c42d887d006e 0x843dc8138802b 0x21f401b803b102e 0xac00f885b002a)) (q (w 0x13940a58506802b 0x860d88064802f 0xae47e88bb0c41 0x2d6c00ac8dd0029) (w 0x1a7a004c0150012 0x5620f84d3150e 0xee53a866b03cd 0x2bca01ec5e500a5))) (q (q (w 0xc444c340478ac6 0x15e042875480a7 0x1454033893d0e4d 0x19e495888080cb) (w 0x217c3a7802b107d 0x1be00689728057 0x1b2c4408015109d 0x7c01580570622)) (q (w 0x14a00ac009001a 0x164c3a7883f083e 0x217c42e802b092e 0x125c00a80b28057) (w 0x7c0158009001a 0x56004800d00ce 0x1ae431689d102c1 0x145420f819509b2)))))))) (q (q (q (q (q (q (q (w 0x7c0f98497001a 0x14544ce402b8012 0x2400680570056 0x1fc431289d08057) (w 0xb2439381ad00ca 0xac037800d108a 0x3400f81f300ae 0x2400680670012)) (q (w 0x14e0d080088057 0x24006802b0331 0x23c4ce4015802a 0x3402b8015035a) (w 0x2400681990012 0x24170806e802b 0x14543aa4015802a 0x5447980088057))) (q (q (w 0x107c1f48aac802b 0x7bc1a0872910ba 0x1a7443f4057803e 0x19600685150e5e) (w 0x19409d851502f5 0x1ec00a80570012 0x7e202bc009001a 0x196004800d003e)) (q (w 0x21fc07283e9134d 0x19e28a800d0e5e 0x19c039c1ad0981 0xb3c00a80570012) (w 0x34015800900ae 0x1a74393402b8012 0xb844044057907e 0x1d34004801f00ae)))) (q (q (q (w 0x560158015109a 0x1fc400482c91011 0x56029802b002a 0xae004801f03e5) (w 0x189445886110b71 0x34440811313a2 0x443c840539006 0x125c44080530e72)) (q (w 0x227c4e84053801a 0x1fac28b893e80af 0x15c004800d0ff2 0x19e0bd800880af) (w 0x1de40d82e10e71 0x19c03cc5171209 0xac004805300ae 0x1e40bd4053802a))) (q (q (w 0x14e0048053035a 0x203a02bc1df0011 0x14a033c72d05c2 0xb24093405380ae) (w 0x15e004800d01a6 0x145c397801110dd 0x34c00680798a46 0x14e02b805280f7)) (q (w 0xc4434e832d1005 0x23e24b80dc810b 0x216042817b00ee 0x21434e8acf0fd5) (w 0x4456787208147 0x2942918066814b 0x214051890500cf 0xac02980150012))))) (q (q (q (q (w 0x24140338008810b 0x6b40bd808f00ee 0xac00a8009010a 0x204c011406780a6) (w 0x189c35782c9100a 0x1ec07280d3046e 0x14c01580150012 0x24033807300ce)) (q (w 0x3428b8754802b 0x8e0048747026e 0x145c09b4015802a 0x54406800d10c6) (w 0x19441f40158012 0x3d400a4053803e 0x4dc4b940658012 0x259c4224067801a))) (q (q (w 0x198c458862b0c22 0x1ce0898af10cba 0x1cc3f8851d0ff1 0x24006805301ca) (w 0x2403280670622 0x25cc164800880a7 0x14e0298009001a 0x14c00482e10375)) (q (w 0x16bc253853280a7 0x1bac535898f03ba 0xa6c32e860f119e 0x164c2ad8283040e) (w 0x14c037800880cf 0x34084872e80a7 0x22039c51500df 0x394033407782fa)))) (q (q (q (w 0x592033c0050622 0x206c03387210136 0x1fac0068811016e 0x2400f81371016) (w 0x15f440840678766 0x44c4a3407b801a 0x216141820315e2 0x1ec042857d0fd5)) (q (w 0x1c8203dc31101ca 0x148c0b240858afa 0xecc03d808505c2 0x15c00480670056) (w 0x8c032801500a6 0x21fc4838810802b 0x122440c4023801a 0x14e0048015026e))) (q (q (w 0x14c28b80230011 0x14e08487268047 0x25fc0b884770379 0x125c20b82830226) (w 0x3409b881080af 0x3b407d805680cb 0x22e4351890307ba 0x1bcc37a862d0c1e)) (q (w 0x125c56286f70de2 0x15e2ad80d30b26 0x19402b81371019 0xae01580090046) (w 0x344b981370011 0xe8407540578012 0xb404483c10906 0x1e42016c00d0702)))))) (q (q (q (q (q (w 0x15c016805b159e 0x540158065003e 0x7dc004402b8012 0x1dc0154057803e) (w 0x2204567881080b7 0x19e24b8065801a 0x36c2c980990281 0x121c56787811102)) (q (w 0x16ac006852310de 0x22f40a4881480ef 0x196c29180690e96 0x164c16487f90076) (w 0x1dc185830f00ca 0x3443d882d1022 0x15c02d851700ce 0xac01180150012))) (q (q (w 0x8c006813c8047 0x14a011c0090056 0xae011800900e6 0xb428781090e59) (w 0x8c00f802b00de 0x25b400fc009002a 0x7a015c009001a 0x24006802b00f2)) (q (w 0x2600a84810046 0x163436780a102dd 0x4941b140158012 0x60408a8487013e) (w 0x12242f7803f049a 0x53c004858b0872 0x2a0c080401f89ca 0x8e15580050eba)))) (q (q (q (w 0x23240ac873f0c61 0x61419882f90922 0x19bc15580050b36 0x3944c580290fd2) (w 0xa0c307829b01be 0x126c2e140298012 0x14ac004402b8aba 0xee207887e805b)) (q (w 0x217201fc0cb0eb1 0x6ac0fd40538912 0x22e410289170eba 0x4e43a240578506) (w 0x19609c87f880b7 0x183c31681c3023d 0x1a623f885c80cf 0x200c037c1391035))) (q (q (w 0x20c08880e280e7 0x164c33388af0c52 0x1fe454587f680ef 0x2044545880e80f3) (w 0x7840a985af0a86 0x1f8c14d82a10af2 0x20e10f829a80f7 0x2163f9804f1005)) (q (w 0x23e440804f10a9 0x217204cc1771001 0xd2a04dc893009e 0xec00a88010296) (w 0x242c686cf089a 0x28609a8008813f 0x2192032c0651021 0x1de2051c535158a))))) (q (q (q (q (w 0x202a052c76b009e 0x21b2055c81b009e 0xa2056c851009e 0x22c43540298616) (w 0x2c606c8800815f 0x2ce18782410105 0x2de14283090535 0x2dc32c8a4709a9)) (q (w 0x32e07281ad0322 0x2e62b785710171 0x214a034c06910a1 0x2a066c879009e) (w 0x12fc05440cf811a 0x121405a40a9898a 0x2d60c7876d142e 0x3a069c18f10d5))) (q (q (w 0x2261d1896b0112 0x14416881d1042 0x26744df810281ab 0x1b5c481848908f2) (w 0xb442280090b1a 0x11fc43180091666 0xbc29e40d990fe 0x2dc4948267000e)) (q (w 0x19bc07281ad0196 0x240c36c860f0c5a 0xa0c004858d0dae 0x4e43f881bf000f) (w 0xbe004851f1012 0x27e40fe89a10339 0x122402d40b78606 0x2dc26a81a7055e)))) (q (q (q (w 0x1214082848d1566 0x18b43378a29142e 0x163436b89030db2 0x35401780090a3e) (w 0x2af41198568805f 0x13c017884d0dde 0x6a4048402f8012 0x16e50b84c5097e)) (q (w 0xba05bc3030eee 0x285a017c0d9005a 0x11fc42040cb82b6 0xc0c05a40dd909a) (w 0x242c686d90cde 0x2c9c4b5818a816b 0xe8c027818f0fea 0x34c06e8009016a))) (q (q (w 0xb406c802f01ba 0x211c5248a20805f 0x1b3c467802f10f6 0xbe004802d0b1a) (w 0x16c06581a70149 0xb4004804f109e 0x23c2c686d71206 0x21b205ac02f0012)) (q (w 0xbc04d80b508fe 0x172a017c009009e 0x215c06a84e9000e 0x1e004802d063e) (w 0x2d640581390fe5 0x1a4017885d000e 0x5342ea4007805e 0x177c28f8445019a))))))) (q (q (q (q (q (q (w 0x1c004885f0156 0xfa003c02f10ba 0x2bc0b780e50902 0xbe004844d013e) (w 0xbc034c1390161 0xbe004844d1032 0x78402f8125019d 0x2f404e898b015e)) (q (w 0x1f422a8189091a 0x9743c58a77009a 0x27e4197803f03fa 0x209c07380e501be) (w 0x20dc07f816f0226 0x22bc36c860f0cde 0xbc449858d0d9e 0xb4226803b03c6))) (q (q (w 0x24003808b1032 0x22c226881900d2 0x3aa003c009000e 0x2ea02fc4e5158e) (w 0x2c2034cac70ac6 0x8f4578407d82ee 0x5d204ec0091252 0x249404e409f81ca)) (q (w 0x1dc2057c0090b1a 0x11fc431816d04b6 0x240c3fc887f108a 0x1134047858d0dae) (w 0x21fc04f80af0012 0x2bc0728b50813f 0x4e440440af805a 0x1c05780b18fe2)))) (q (q (q (w 0x16c4e640af805a 0x27407285fd0606 0x163436c866f0c1e 0x1c04f8009009e) (w 0x1d8a05dc0af005a 0x18c00787f5034e 0x1b643168a1f028a 0x4140c780090b1a)) (q (w 0x5743a2400f9452 0x36c072893b0912 0x27c057805b001e 0x18e05d802d000e) (w 0x163436c866f016d 0x2134004844d0136 0x27c0318099005a 0x18e0038009005a))) (q (q (w 0xd0204cc1e10f1d 0x1b64307809d00a6 0xec01b80070b1a 0x2d2003c00900c6) (w 0x18c01d8007006e 0x11c07540078012 0x3944fc803f03fa 0xbc449816f0226)) (q (w 0x163436c866f0076 0x1c03e800910ba 0xb4031803b03c6 0x13143a940078012) (w 0xde2968008805f 0x10ac0204007800e 0x1062898008807f 0x13c06b4007800e))))) (q (q (q (q (w 0x14e27c8404808f 0x18e049847d03e9 0x1b8c00f81310369 0x4e40db84390012) (w 0x4e43f88af1060e 0x2114404874d0ed2 0x16fc1e784cf107e 0x242c686d90c1e)) (q (w 0x1d5402d874e803f 0x21ec02d885680fb 0x1cfc02289f88127 0x70c337802300ce) (w 0x19e3078af101c2 0x1c32049c0930ee5 0xcbc3b8820d005e 0x4143c789931452))) (q (q (w 0x7ac541819f0362 0x19c000826702e2 0x18b433785ab0126 0xafc0e1802d01aa) (w 0x183c14186d11172 0x1b3c2c980490db2 0x24a40f080070b1a 0x16c05a402f8012)) (q (w 0x26c007876a8137 0x1c00f802f00ca 0xc1c050400f805a 0x16ac2c585ef06c6) (w 0x49400485bf099e 0x841978707003f 0x8c0db8033021e 0x211c404874d0ed2)))) (q (q (q (w 0x16f4316866f079e 0x12436c88cf0052 0x242c686cf0b26 0x1f603e873a805f) (w 0x1c2204ec0a904f1 0xcbc010880b003e 0x1140a3819f0066 0x1b64316866f13f2)) (q (w 0x7e004810f0b1a 0x7c54f809d04f9 0x24c011807d0012 0xa42de866f079e) (w 0x164c02486d9119e 0xbc004858d0d9e 0x1c00780db01ce 0x2243b1400f805a))) (q (q (w 0x2c4032809b0ed6 0x3e007801f805a 0x199c503878d0ef5 0x740c38aab0a32) (w 0x3540078257034e 0x1b4445c8593005a 0x1b5c48186cf119e 0x3e00480070b1a)) (q (w 0x27b200ec1c302cd 0x114c3478a1115be 0x199c0158077020e 0x164c1ee88af068a) (w 0x7407386d71206 0x28c53a84971142 0x22e436788cf099e 0x163436c860f0da2)))))) (q (q (q (q (q (w 0x3c04b80150012 0x213a007c009000e 0x1d3a00ac83f009e 0x3aa00ec75b009e) (w 0xa0c068802380d2 0x163436c866f0156 0x29442f808f002a 0x16c00483cf003a)) (q (w 0x540478007014a 0x76004802d001e 0x99c50f8119028d 0x69c0858a2f141e) (w 0x1b64337862d003a 0x35400482830b1a 0x4e4042401d805a 0x2400780ab003a))) (q (q (w 0x12643398056803b 0x27e412e878b0402 0x209c08980e701be 0x19bc141816f0426) (w 0x22bc36888b90db2 0xa6004858d0d9e 0x4e43a3402b80ca 0x1ada017c00901d2)) (q (w 0xce092808d007e 0x1c040d8806b14d1 0x1a40db80910066 0x200c3f5834d08f6) (w 0x163436b8903000a 0xd4c01140458012 0x116022802380de 0x1ae3b281390ec5)))) (q (q (q (w 0x29a451380210c09 0x24401987010362 0x11ec3ea81b700d2 0x8c00288030fd6) (w 0x18b402280e701be 0x163436b89030db2 0x1fea002c06b0012 0xbc00288130272)) (q (w 0x241e780290162 0x1c007801d0056 0x2400e8097005a 0x183c05940058082) (w 0x3e36888b90db2 0x19a00ec8c702e1 0x1b3c36c85930092 0x86004858d001e))) (q (q (w 0x65c0588a290131 0x354010811b00ca 0x163436c860f020a 0x28a405a40238012) (w 0x8c13380650162 0x10c31688b91456 0x11bc36c86d1020a 0x1c004858d143e)) (q (w 0x7040314023805a 0x11c428885f0bca 0xa605580a5002a 0x2401680050046) (w 0x2402e80288047 0x29c05c89c08057 0x195c19083c914e6 0x82434581b31326))))) (q (q (q (q (w 0x74c30c86430c9a 0xc0008025004e 0x196c32c875d0456 0x24a4024802103d6) (w 0x19bc00785930506 0x233c36888b90c36 0x1b6430781c30d9e 0x35400f80090b1a)) (q (w 0x8c01580090052 0x60168007000a 0x218c3b6805b10a1 0x3c0c78074801f) (w 0x1d342408840801f 0x394002802d001e 0x600485130002 0x3e40681390fe9))) (q (q (w 0x2200fc13900f1 0x12043a2402180ba 0x240b780238272 0x9e28f8008804b) (w 0x18a012c0210049 0xa603887650be2 0x3c0588021004a 0x5bc2d5858b0b7e)) (q (w 0x151400f40218012 0x296404181e10a86 0x22e436c860f0622 0xf4039401f8da2) (w 0x1ea00fc01f153a 0x3c058801f0902 0x22e436c860f0042 0x240b7858d0da2)))) (q (q (q (w 0x129c2998058803f 0x12419880c50c52 0x3c010c8270226 0x22bc36c866f104a) (w 0x164c00f80e70d9e 0x82012c0090b1a 0x22bc36c866f0426 0x242c685930d9e)) (q (w 0x162c01180288043 0x8405885bf0012 0x39407385ab004a 0x1c0028001003e) (w 0x97402b4021805a 0x84c413811313f2 0x163436886d90cde 0x8c00d40258012))) (q (q (w 0x39c0108025001e 0x14000801f01ca 0x6020802d000e 0x19ca00dc18f10ad) (w 0x42c686d11172 0x1fa000c0070012 0x191c34586570006 0x147c32d875d03a6)) (q (w 0x1bdc3338aab040a 0x19bc252892f1172 0xa0c181827f0cd2 0x2d2001c5930012) (w 0xc00780b1031e 0xb40008005000e 0x11f410a40038082 0xb400a85ab008e))))))))) (q (q (q (q (q (w 0x140038009015a 0x6c43240038006 0x140168003108e 0x6e56587f68007) (w 0x4e44088017101d 0x36c28f80bf0036 0x19642d483990096 0x2ae400e85590026)) (q (w 0x10d4199833b1442 0x1b4c2bd843106d6 0x219c4f484a906ba 0x183c08681830b26) (w 0x18b446786d11172 0x163436788af0db2 0x71c01e40138012 0x5e09c88030e8a))) (q (q (w 0x206c3a3805f051d 0x3c05880171022 0x18b446a80410012 0x4c004858d0db2) (w 0x1345058146801f 0x5ba009c10d14ee 0x144c0048213128a 0x28bc0b883350026)) (q (w 0x4340078283104e 0x1b3c457860f0cde 0x242c686d90c5a 0x1c01680010006) (w 0x6004852d000a 0x1cb439784e500c1 0xb439380270082 0x1ca4004804f0872)))) (q (q (q (w 0x16ac12a40038002 0x24d401680010e4e 0x451f80090002 0x400180c30012) (w 0x4445940018012 0xe414780088007 0xb440440058002 0x401c80010022)) (q (w 0x4cc000c037000a 0xea418c8220800b 0x1114001800782fe 0x421c81730392) (w 0x2600082b88007 0x21f400280110e45 0x10e42228173000e 0x72400180010012))) (q (q (w 0x69408e40038002 0x400180110392 0x212c29780048007 0xc00082b90022) (w 0x3cc0c584048007 0x442e804f153e 0x32433840058ce2 0x113403680530076)) (q (w 0x162968001000a 0x1e0a183570015 0xf02004c0010255 0xe0401883a50102) (w 0x1ca434c800b8002 0x3e00180050116 0x3040ed85b71551 0x2a2c279812d02a2))))) (q (q (q (q (w 0x1fa43b488b309ca 0x5421c806d1082 0x11fc000800b0116 0x3e295800f000a) (w 0x3c45f8001027d 0x144c3c7400b8016 0x22c005806d09d2 0x14b42958001000a)) (q (w 0x2e0008154800b 0xc41d280510781 0x205a007c0010702 0x409580050016) (w 0x1400c8b5a8023 0x25b2002c0010022 0x44002800d001e 0x4407e8004801f))) (q (q (w 0xc01a800a8027 0x23c43864003800a 0x11e43fc803f0226 0x21141c08055010e) (w 0x400684970a2e 0x14bc238800d027a 0x3c0f980030022 0x2a001c013000a)) (q (w 0x23cc440400f8a2e 0x4c001800d001e 0x2c142794003800a 0x1b400185ab1516) (w 0x32444c40058002 0x24000806d1012 0x1c41a400f8a56 0xfac2ab81db0496)))) (q (q (w 0x2a2c0a78005022e 0xc2d580c709ca 0x3c00c884b00da 0x1629680038002) (w 0x64425852f0005 0x2c001c001000a 0x25440840058a2e 0x4001800d000a)) (q (w 0xe00488168003 0xc0048001051d 0x4bc3dc40038016 0x10006) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1.H1 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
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
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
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
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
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
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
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
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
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
  intro h28 h32 h44 h52 h56 h58 h59 h64 h92 h106 h108 h110 h120 h122 h123
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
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
  have u46 := (R u110 Z2329 110)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2735175 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4063,(R u1 Z3 1),(R u1 Z3 1)⟩,Z944,(R u101 Z1986 101),Z3323⟩,⟨⟨Z177,Z4153,Z177,Z177⟩,Z1225,(R u110 (R u106 Z2368 106) 110),Z3644⟩,⟨(R u106 Z505 106),(R u85 Z1490 85),Z2636,Z3902⟩,⟨Z718,(R u106 Z1752 106),(R u121 Z2940 121),Z3984⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4083,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1018,(R u56 Z2030 56),Z3412⟩,⟨(R Z298 u69 69),(R (R Z1314 u28 28) u58 58),Z2394,Z3718⟩,⟨Z543,Z1540,(R u56 (R u52 Z2659 52) 56),(R Z3925 u32 32)⟩,⟨Z778,Z1798,(R u121 Z3138 121),Z4006⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4105,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u21 Z1083 21),(R u121 Z2106 121),Z3472⟩,⟨Z404,(R u92 Z1422 92),Z2424,Z3823⟩,⟨(R Z586 u28 28),Z1582,(R u101 (R u85 Z2746 85) 101),Z3943⟩,⟨Z813,(R (R Z1868 u108 108) u116 116),Z3227,Z4026⟩⟩,⟨⟨⟨Z139,Z4133,Z139,Z139⟩,(R u21 Z1142 21),(R u37 Z2287 37),Z3566⟩,⟨Z465,(R u92 Z1439 92),Z2488,Z3874⟩,⟨Z645,(R u92 Z1651 92),Z2824,Z3964⟩,⟨Z883,(R Z1931 u46 46),Z3296,Z4044⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4067 u32 32),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z959,(R u101 Z1996 101),Z3331⟩,⟨⟨Z183,Z4159,Z183,Z183⟩,(R u57 Z1251 57),(R u110 (R u106 Z2374 106) 110),Z3654⟩,⟨Z516,Z1506,(R (R Z2644 u116 116) u123 123),Z3908⟩,⟨Z734,(R u106 Z1758 106),(R (R (R u121 Z2945 121) u122 122) u123 123),(R Z3988 u32 32)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4087,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z1038 u116 116),Z2048,Z3434⟩,⟨Z331,(R Z1339 u122 122),Z2401,Z3733⟩,⟨Z550,Z1549,(R u52 Z2663 52),Z3930⟩,⟨Z786,Z1808,Z3155,Z4013⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4109,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1105 85),(R u110 (R u106 Z2161 106) 110),Z3495⟩,⟨(R u65 Z437 65),(R u92 Z1427 92),Z2428,Z3835⟩,⟨(R (R Z591 u28 28) u44 44),Z1587,(R u56 Z2768 56),Z3947⟩,⟨Z822,(R u37 Z1879 37),(R (R Z3236 u59 59) u64 64),Z4031⟩⟩,⟨⟨⟨Z150,Z4138,Z150,Z150⟩,(R u85 Z1158 85),(R u110 (R u101 Z2304 101) 110),Z3574⟩,⟨Z476,(R u92 Z1444 92),Z2541,Z3878⟩,⟨(R Z666 u69 69),(R u37 (R u1 Z1672 1) 37),(R Z2853 u120 120),Z3969⟩,⟨Z900,(R u110 (R u101 Z1936 101) 110),Z3303,Z4049⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4072 u32 32),(R u65 Z23 65),(R u65 Z23 65)⟩,Z980,(R u101 Z2000 101),Z3341⟩,⟨⟨Z188,Z4166,Z188,Z188⟩,(R u121 Z1277 121),Z2385,Z3666⟩,⟨Z521,Z1519,(R u52 Z2649 52),Z3916⟩,⟨Z749,Z1773,Z3105,Z3994⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4092,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1064 85),Z2064,Z3445⟩,⟨(R Z349 u69 69),(R (R Z1364 u28 28) u59 59),Z2413,Z3760⟩,⟨Z556,Z1566,(R u52 Z2667 52),Z3934⟩,⟨Z795,Z1817,(R (R (R Z3181 u46 46) u58 58) u64 64),Z4017⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4124,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1109 85),(R (R Z2193 u44 44) u59 59),Z3505⟩,⟨(R u65 Z446 65),(R u92 Z1431 92),Z2444,Z3859⟩,⟨Z619,Z1597,Z2798,Z3952⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1891 101),Z3252,(R Z4035 u32 32)⟩⟩,⟨⟨⟨Z158,Z4142,Z158,Z158⟩,(R u85 Z1171 85),(R u101 Z2317 101),Z3596⟩,⟨(R u106 Z492 106),(R u21 Z1452 21),(R (R Z2589 u116 116) u122 122),Z3882⟩,⟨(R Z693 u46 46),(R u101 (R u65 Z1698 65) 101),(R u56 Z2863 56),Z3974⟩,⟨Z922,(R u101 Z1941 101),(R Z3312 u120 120),Z4053⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4077 u32 32),(R u65 Z31 65),(R u65 Z31 65)⟩,Z988,(R u56 Z2019 56),Z3388⟩,⟨Z284,(R (R Z1310 u28 28) u58 58),Z2389,Z3680⟩,⟨Z532,Z1530,(R u52 Z2655 52),Z3921⟩,⟨Z773,Z1785,(R u57 Z3117 57),Z4001⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4100,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1073 85),(R u121 (R u106 Z2093 106) 121),Z3458⟩,⟨Z376,(R u92 Z1372 92),Z2417,Z3764⟩,⟨Z562,Z1572,(R u37 (R u21 Z2720 21) 37),Z3939⟩,⟨Z807,Z1848,(R u110 Z3198 110),Z4021⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4128,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1131 21),(R (R Z2219 u108 108) u123 123),Z3524⟩,⟨Z455,(R u92 Z1435 92),(R (R Z2460 u44 44) u64 64),Z3864⟩,⟨(R Z640 u5 5),(R u92 Z1638 92),Z2806,Z3959⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 (R Z1904 u69 69) 101),(R Z3262 u123 123),Z4040⟩⟩,⟨⟨⟨Z173,Z4147,Z173,Z173⟩,Z1216,(R u110 (R u106 Z2361 106) 110),Z3611⟩,⟨(R u106 Z500 106),Z1470,Z2594,Z3896⟩,⟨(R u110 Z706 110),(R Z1737 u42 42),(R u57 Z2925 57),Z3980⟩,⟨Z929,(R u37 Z1971 37),Z3318,Z4058⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4064,(R u1 Z5 1),(R u1 Z5 1)⟩,Z945,(R u101 Z1987 101),Z3325⟩,⟨⟨Z179,Z4156,Z179,Z179⟩,(R u57 Z1239 57),(R u110 Z2369 110),Z3645⟩,⟨Z506,(R u85 Z1493 85),Z2639,(R Z3903 u32 32)⟩,⟨Z724,(R u106 Z1753 106),(R u121 Z2942 121),Z3985⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4084,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u92 Z1023 92),(R u56 Z2031 56),Z3427⟩,⟨Z305,(R u92 Z1316 92),Z2395,Z3719⟩,⟨Z544,Z1541,(R u56 (R u52 Z2660 52) 56),Z3926⟩,⟨Z779,Z1799,(R u121 Z3143 121),Z4008⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4106,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1085 21),(R u121 Z2109 121),Z3473⟩,⟨Z405,(R u92 Z1424 92),Z2425,Z3829⟩,⟨(R (R Z588 u28 28) u44 44),Z1583,Z2753,Z3944⟩,⟨Z815,(R (R Z1869 u108 108) u116 116),(R (R Z3232 u59 59) u64 64),Z4027⟩⟩,⟨⟨⟨Z141,Z4134,Z141,Z141⟩,(R u21 Z1143 21),(R u37 Z2291 37),Z3569⟩,⟨Z470,(R u92 Z1440 92),Z2511,Z3875⟩,⟨Z647,Z1656,Z2849,Z3965⟩,⟨Z894,(R u101 Z1932 101),Z3297,Z4045⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4069 u32 32),(R u65 Z19 65),(R u65 Z19 65)⟩,Z969,(R u101 Z1997 101),Z3333⟩,⟨⟨Z185,Z4160,Z185,Z185⟩,(R u121 Z1265 121),(R u110 Z2379 110),Z3661⟩,⟨Z518,Z1507,(R (R Z2645 u116 116) u123 123),Z3910⟩,⟨Z740,Z1761,Z3052,Z3991⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4088,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 (R Z1059 u5 5) 21),Z2050,Z3437⟩,⟨Z334,Z1341,Z2409,Z3756⟩,⟨Z551,Z1550,(R u56 (R u52 Z2664 52) 56),Z3931⟩,⟨Z788,Z1811,Z3158,Z4014⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4111,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1106 85),(R (R (R u106 Z2167 106) u108 108) u122 122),Z3500⟩,⟨(R u65 Z440 65),(R u92 Z1428 92),Z2429,Z3840⟩,⟨(R u92 Z603 92),Z1588,Z2770,Z3948⟩,⟨Z823,(R u37 (R Z1888 u5 5) 37),Z3239,Z4032⟩⟩,⟨⟨⟨Z152,Z4139,Z152,Z152⟩,(R u85 Z1166 85),(R u110 (R u101 Z2310 101) 110),Z3575⟩,⟨(R Z481 u42 42),(R u92 Z1445 92),(R u52 Z2554 52),Z3879⟩,⟨(R Z669 u69 69),(R u37 (R u1 Z1677 1) 37),(R Z2855 u120 120),Z3971⟩,⟨Z903,(R u101 Z1937 101),Z3306,(R Z4050 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4073 u32 32),(R u65 Z25 65),(R u65 Z25 65)⟩,Z981,Z2009,Z3351⟩,⟨⟨Z261,Z4167,Z261,Z261⟩,(R u121 Z1280 121),Z2386,Z3668⟩,⟨Z522,Z1520,(R u56 (R u52 Z2652 52) 56),Z3918⟩,⟨Z763,Z1774,(R u57 Z3106 57),Z3997⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4097,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1065 85),(R u57 Z2076 57),Z3446⟩,⟨(R Z352 u69 69),(R (R Z1365 u28 28) u59 59),Z2414,Z3761⟩,⟨Z557,Z1569,(R u37 (R u21 Z2710 21) 37),Z3935⟩,⟨(R Z801 u32 32),Z1818,(R (R (R Z3184 u46 46) u58 58) u64 64),Z4018⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4125,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1111 85),(R (R Z2194 u44 44) u59 59),Z3519⟩,⟨(R u65 Z447 65),(R u92 Z1432 92),(R (R (R Z2456 u44 44) u46 46) u64 64),Z3860⟩,⟨Z621,Z1598,(R Z2800 u120 120),Z3953⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1894 101),(R Z3258 u123 123),Z4036⟩⟩,⟨⟨⟨Z159,Z4143,Z159,Z159⟩,Z1180,(R u101 Z2322 101),Z3598⟩,⟨(R u106 Z495 106),(R u21 Z1461 21),(R (R Z2591 u116 116) u122 122),Z3883⟩,⟨(R Z694 u46 46),(R u101 (R u65 Z1703 65) 101),(R u56 (R u52 Z2871 52) 56),Z3975⟩,⟨Z924,Z1958,(R Z3314 u120 120),Z4055⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4078 u32 32),(R u65 Z32 65),(R u65 Z32 65)⟩,Z989,(R u56 Z2023 56),Z3399⟩,⟨Z287,(R (R Z1311 u28 28) u58 58),Z2390,Z3701⟩,⟨Z538,Z1537,(R u52 Z2656 52),Z3922⟩,⟨Z774,Z1788,(R u57 Z3118 57),Z4002⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4101,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u121 (R u106 Z2096 106) 121),Z3463⟩,⟨Z400,(R u92 Z1375 92),Z2418,Z3769⟩,⟨Z565,Z1573,(R u101 (R u85 Z2736 85) 101),Z3940⟩,⟨Z808,(R (R Z1865 u108 108) u116 116),(R u110 Z3204 110),Z4022⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4130,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1133 21),(R (R Z2220 u108 108) u123 123),Z3525⟩,⟨Z459,(R u92 Z1436 92),(R (R (R Z2461 u44 44) u46 46) u64 64),Z3866⟩,⟨(R Z642 u5 5),(R u92 Z1639 92),(R u56 Z2811 56),Z3960⟩,⟨(R u85 (R u65 Z868 65) 85),Z1905,(R Z3263 u123 123),Z4041⟩⟩,⟨⟨⟨Z174,Z4148,Z174,Z174⟩,Z1219,(R u110 (R u106 Z2362 106) 110),Z3613⟩,⟨(R u106 Z501 106),(R u85 Z1475 85),(R u52 Z2604 52),Z3897⟩,⟨(R u110 Z710 110),(R u106 Z1749 106),(R u57 Z2928 57),Z3981⟩,⟨Z930,(R u37 Z1974 37),Z3319,Z4059⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4065 u32 32),(R u1 Z7 1),(R u1 Z7 1)⟩,Z953,(R u101 Z1988 101),Z3327⟩,⟨⟨Z180,Z4157,Z180,Z180⟩,(R u57 Z1242 57),(R u110 (R u106 Z2372 106) 110),Z3649⟩,⟨Z512,Z1496,(R (R Z2641 u116 116) u123 123),Z3904⟩,⟨Z727,Z1754,(R u121 Z2943 121),Z3986⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4085,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u92 Z1026 92),Z2042,Z3432⟩,⟨Z308,(R u92 Z1317 92),Z2398,Z3722⟩,⟨Z545,Z1542,(R u52 Z2661 52),Z3927⟩,⟨Z781,Z1800,(R u121 Z3144 121),Z4011⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4107,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1103 85),(R u110 (R u106 Z2148 106) 110),Z3488⟩,⟨Z429,(R u92 Z1425 92),Z2426,Z3830⟩,⟨(R (R Z589 u28 28) u44 44),Z1585,(R u56 Z2764 56),Z3945⟩,⟨Z817,(R (R Z1870 u108 108) u116 116),(R (R Z3233 u59 59) u64 64),Z4028⟩⟩,⟨⟨⟨Z146,Z4135,Z146,Z146⟩,(R u21 Z1144 21),(R u37 Z2296 37),Z3570⟩,⟨Z471,(R u92 Z1441 92),(R u121 Z2516 121),Z3876⟩,⟨Z648,Z1659,Z2850,(R Z3966 u32 32)⟩,⟨Z897,(R u110 (R u101 Z1933 101) 110),Z3300,Z4047⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4070 u32 32),(R u65 Z21 65),(R u65 Z21 65)⟩,Z971,(R u101 Z1998 101),Z3337⟩,⟨⟨Z186,Z4161,Z186,Z186⟩,(R u121 Z1271 121),Z2382,Z3663⟩,⟨Z519,Z1517,(R Z2646 u123 123),Z3911⟩,⟨Z745,Z1765,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z3992⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4089,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1060 85),(R Z2058 u120 120),Z3439⟩,⟨Z335,Z1353,Z2411,Z3758⟩,⟨Z554,Z1552,(R u56 (R u52 Z2665 52) 56),Z3932⟩,⟨Z790,Z1813,(R (R (R Z3179 u46 46) u58 58) u64 64),Z4015⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4112,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1107 85),Z2170,Z3501⟩,⟨(R u65 Z441 65),(R u92 Z1429 92),Z2432,Z3854⟩,⟨(R Z613 u108 108),Z1589,Z2796,Z3949⟩,⟨Z829,(R u101 Z1889 101),Z3245,Z4033⟩⟩,⟨⟨⟨Z155,Z4140,Z155,Z155⟩,(R u85 Z1168 85),(R u110 (R u101 Z2311 101) 110),Z3578⟩,⟨Z488,Z1447,(R Z2566 u58 58),Z3880⟩,⟨Z671,(R u37 (R u1 Z1678 1) 37),(R Z2856 u120 120),Z3972⟩,⟨Z906,(R u110 (R u101 Z1939 101) 110),Z3309,Z4051⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4074 u32 32),(R u65 Z26 65),(R u65 Z26 65)⟩,Z982,Z2011,Z3359⟩,⟨Z262,Z1282,Z2387,Z3670⟩,⟨Z528,(R Z1521 u32 32),(R u56 (R u52 Z2653 52) 56),Z3919⟩,⟨Z771,Z1782,(R u57 Z3111 57),Z3998⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4098,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1066 85),(R u57 Z2080 57),Z3447⟩,⟨Z353,(R (R Z1366 u28 28) u59 59),Z2415,Z3762⟩,⟨Z558,Z1570,(R u37 (R u21 Z2716 21) 37),Z3937⟩,⟨Z805,(R Z1840 u44 44),(R u110 Z3187 110),(R Z4019 u32 32)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4126,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1112 85),(R (R Z2195 u44 44) u59 59),Z3521⟩,⟨(R u65 Z449 65),(R u92 Z1433 92),(R (R (R Z2458 u44 44) u46 46) u64 64),Z3861⟩,⟨Z622,Z1602,(R Z2802 u120 120),Z3954⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1895 101),(R Z3259 u123 123),Z4037⟩⟩,⟨⟨⟨Z161,Z4145,Z161,Z161⟩,Z1213,(R u110 (R u106 Z2356 106) 110),Z3608⟩,⟨Z496,(R u21 Z1462 21),(R Z2592 u122 122),Z3885⟩,⟨(R Z697 u46 46),(R u101 (R u65 Z1704 65) 101),(R (R u56 Z2883 56) u64 64),Z3978⟩,⟨Z925,(R u37 Z1959 37),(R Z3316 u120 120),Z4056⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4079,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z992,(R u56 Z2025 56),Z3401⟩,⟨Z288,(R (R Z1312 u28 28) u58 58),Z2391,Z3703⟩,⟨Z539,Z1538,(R u52 Z2657 52),Z3923⟩,⟨Z775,Z1796,(R u121 Z3132 121),Z4003⟩⟩,⟨⟨⟨Z87,Z4102,Z87,Z87⟩,(R u21 Z1081 21),(R u121 (R u106 Z2100 106) 121),Z3465⟩,⟨Z401,(R Z1393 u123 123),Z2420,Z3774⟩,⟨Z566,(R Z1574 u32 32),(R u101 (R u85 Z2742 85) 101),Z3941⟩,⟨Z809,(R Z1866 u108 108),(R Z3206 u122 122),Z4024⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4131,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1140 21),(R (R Z2221 u108 108) u123 123),Z3563⟩,⟨Z460,(R u92 Z1437 92),(R u110 Z2475 110),Z3868⟩,⟨(R Z643 u5 5),(R u92 Z1643 92),(R u56 Z2814 56),Z3961⟩,⟨(R u85 (R u65 Z873 65) 85),(R u37 Z1908 37),Z3291,Z4042⟩⟩,⟨⟨⟨Z175,Z4151,Z175,Z175⟩,Z1220,(R u110 (R u106 Z2366 106) 110),Z3620⟩,⟨(R u106 Z503 106),(R u85 Z1481 85),Z2613,Z3900⟩,⟨(R u110 Z715 110),Z1750,(R (R (R u57 Z2929 57) u58 58) u59 59),Z3982⟩,⟨Z936,Z1983,Z3321,Z4060⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4066 u32 32),(R u1 Z9 1),(R u1 Z9 1)⟩,Z954,(R u101 Z1995 101),Z3328⟩,⟨⟨Z182,Z4158,Z182,Z182⟩,(R u57 Z1245 57),(R u110 (R u106 Z2373 106) 110),Z3652⟩,⟨Z515,Z1500,(R (R Z2642 u116 116) u123 123),Z3906⟩,⟨Z730,(R u106 Z1755 106),(R u121 Z2944 121),(R Z3987 u32 32)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4086,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u92 Z1029 92),Z2044,Z3433⟩,⟨(R Z326 u5 5),(R u92 Z1328 92),Z2399,Z3724⟩,⟨Z547,Z1545,(R u52 Z2662 52),Z3928⟩,⟨Z784,Z1801,(R u121 Z3150 121),Z4012⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4108,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1104 85),(R u106 Z2152 106),Z3491⟩,⟨(R u65 Z434 65),(R u92 Z1426 92),Z2427,Z3833⟩,⟨(R (R Z590 u28 28) u44 44),Z1586,(R u56 Z2767 56),(R Z3946 u32 32)⟩,⟨Z819,(R u37 Z1874 37),(R (R Z3234 u59 59) u64 64),Z4029⟩⟩,⟨⟨⟨Z149,Z4136,Z149,Z149⟩,(R u85 Z1157 85),(R Z2299 u46 46),Z3572⟩,⟨Z473,(R u92 Z1443 92),Z2537,Z3877⟩,⟨(R Z665 u69 69),(R u37 (R u1 Z1666 1) 37),Z2851,Z3967⟩,⟨Z898,(R u101 Z1934 101),Z3302,Z4048⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4071 u32 32),(R u65 Z22 65),(R u65 Z22 65)⟩,Z972,(R u101 Z1999 101),Z3339⟩,⟨⟨Z187,Z4165,Z187,Z187⟩,(R u121 Z1274 121),Z2383,Z3665⟩,⟨Z520,Z1518,(R u56 (R u52 Z2648 52) 56),Z3915⟩,⟨Z747,Z1770,(R (R (R (R Z3099 u108 108) u116 116) u122 122) u123 123),Z3993⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4090,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1062 85),(R Z2061 u120 120),Z3443⟩,⟨Z344,(R (R Z1363 u28 28) u59 59),Z2412,Z3759⟩,⟨Z555,Z1553,(R u56 (R u52 Z2666 52) 56),Z3933⟩,⟨Z792,Z1814,(R (R Z3180 u58 58) u64 64),Z4016⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4113,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1108 85),(R (R Z2191 u44 44) u59 59),Z3503⟩,⟨(R u65 Z443 65),(R u92 Z1430 92),Z2435,Z3858⟩,⟨Z618,Z1592,Z2797,Z3951⟩,⟨Z830,(R u101 Z1890 101),Z3246,Z4034⟩⟩,⟨⟨⟨Z156,Z4141,Z156,Z156⟩,(R u85 Z1170 85),(R u101 Z2316 101),Z3579⟩,⟨(R u106 Z489 106),(R u21 Z1449 21),(R (R Z2588 u116 116) u122 122),Z3881⟩,⟨Z674,(R u101 (R u65 Z1692 65) 101),(R u56 Z2862 56),Z3973⟩,⟨Z921,(R u110 (R u101 Z1940 101) 110),(R Z3311 u120 120),Z4052⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4076 u32 32),(R u65 Z27 65),(R u65 Z27 65)⟩,Z983,(R u56 Z2017 56),Z3375⟩,⟨(R Z270 u5 5),Z1288,Z2388,Z3675⟩,⟨Z531,Z1529,(R u56 (R u52 Z2654 52) 56),Z3920⟩,⟨Z772,Z1783,(R u57 Z3112 57),Z4000⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4099,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1068 85),(R Z2086 u42 42),Z3456⟩,⟨Z366,(R u92 Z1369 92),Z2416,Z3763⟩,⟨Z559,Z1571,(R u37 (R u21 Z2719 21) 37),Z3938⟩,⟨Z806,Z1845,Z3193,Z4020⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4127,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1129,(R (R Z2217 u108 108) u123 123),Z3522⟩,⟨(R u65 Z450 65),(R u92 Z1434 92),(R (R Z2459 u46 46) u64 64),Z3863⟩,⟨(R Z639 u5 5),Z1604,(R Z2803 u120 120),Z3958⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1898 101),(R Z3260 u123 123),Z4038⟩⟩,⟨⟨⟨Z164,Z4146,Z164,Z164⟩,Z1214,(R u110 Z2358 110),Z3610⟩,⟨(R u106 Z498 106),(R u21 Z1467 21),(R (R Z2593 u116 116) u122 122),Z3886⟩,⟨(R u110 Z704 110),Z1712,(R u57 Z2924 57),Z3979⟩,⟨Z927,(R u37 Z1970 37),Z3317,Z4057⟩⟩⟩,⟨⟨⟨⟨Z35,Z4080,Z35,Z35⟩,(R u92 Z1017 92),(R u56 Z2028 56),Z3408⟩,⟨(R Z296 u69 69),(R Z1313 u58 58),Z2392,Z3716⟩,⟨Z542,Z1539,(R u56 (R u52 Z2658 52) 56),Z3924⟩,⟨Z777,Z1797,(R u121 Z3137 121),Z4004⟩⟩,⟨⟨⟨Z88,Z4104,Z88,Z88⟩,(R u21 Z1082 21),(R u121 Z2102 121),Z3467⟩,⟨Z403,(R u92 Z1421 92),Z2421,Z3778⟩,⟨Z576,(R Z1577 u32 32),(R u101 (R u85 Z2745 85) 101),Z3942⟩,⟨Z811,(R Z1867 u116 116),Z3211,Z4025⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4132,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1141 21),(R Z2222 u123 123),Z3564⟩,⟨Z462,(R u92 Z1438 92),(R Z2486 u108 108),Z3873⟩,⟨(R Z644 u5 5),(R u92 Z1650 92),(R u56 Z2815 56),Z3963⟩,⟨(R u85 (R u65 Z875 65) 85),(R u37 Z1915 37),Z3294,Z4043⟩⟩,⟨⟨⟨Z176,Z4152,Z176,Z176⟩,Z1222,(R u110 (R u106 Z2367 106) 110),Z3635⟩,⟨(R u106 Z504 106),(R u85 Z1487 85),Z2632,Z3901⟩,⟨(R u110 Z717 110),Z1751,(R u121 Z2939 121),Z3983⟩,⟨Z941,(R u101 Z1985 101),Z3322,Z4062⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
