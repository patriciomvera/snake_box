import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H4_R1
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
private def s2746886 : Store4 := (node (node (node (node (node (lf 57349) (lf 1433647) (lf 123709085573265) (lf 17114833147)) (node (lf 26940249612297) (lf 4228276247) (lf 68725718491165) (lf 3350935)) (node (lf 33537319477269) (lf 4362592303) (lf 55531981545509) (lf 15771861020)) (node (lf 8412526037914533249156) (lf 13893165191) (lf 16980484301) (lf 16913031292))) (node (node (lf 4630585349) (lf 16040452263) (lf 14698586323) (lf 1139548161054703836)) (node (lf 29139004465157) (lf 8254906427) (lf 121510330736797) (lf 3178833)) (node (lf 6375858199) (lf 139650796044462) (lf 9003074085041038983332) (lf 16912769148)) (node (lf 1384489) (lf 1695949) (lf 140203773452495) (lf 16912449622))) (node (node (lf 4764803079) (lf 11879702673) (lf 9003002017000365523092) (lf 1148553160883421374)) (node (lf 12147925125) (lf 68723839311917) (lf 69825364451415) (lf 3244399)) (node (lf 106113677893777) (lf 869299194305052832) (lf 1908841) (lf 13087703092)) (node (lf 6789194545579406164104) (lf 7315628109) (lf 679987) (lf 139653412798566))) (node (node (lf 1122439) (lf 12148170899) (lf 1810525) (lf 3326229)) (node (lf 12416458903) (lf 139101174472885) (lf 53332488618016) (lf 125353990062096)) (node (lf 55528357437477) (lf 11953940561512599404548) (lf 893035) (lf 126456722931776)) (node (lf 1053944579064430754) (lf 6375989263) (lf 1728691) (lf 1053944579064430754)))) (node (node (node (lf 1106053) (lf 4228243495) (lf 15101206733) (lf 17114816699)) (node (lf 7674638256168252833928) (lf 4161159190) (lf 139103322218715) (lf 3293509)) (node (lf 3394471143134332141580) (lf 69823350956079) (lf 486445941139456068) (lf 12080930868)) (node (lf 2751782919) (lf 15637995717) (lf 9298226494919463764140) (lf 123159530176596))) (node (node (lf 9463472261) (lf 35737416622121) (lf 51132995624981) (lf 9335178535360133824700)) (node (lf 10182836931262867980292) (lf 12819325083) (lf 9298167940976811278492) (lf 3277149)) (node (lf 4362346525) (lf 35738289143856) (lf 61029808365639) (lf 11274838056)) (node (lf 468396903785332744) (lf 1695939) (lf 16040730801) (lf 15033262176))) (node (node (lf 10134560903) (lf 11879686289) (lf 51682885648406) (lf 3195139)) (node (lf 117108525670533) (lf 68723570810909) (lf 6376054863) (lf 3187075)) (node (lf 15100813457) (lf 565315) (lf 7047258153) (lf 125356405981236)) (node (lf 8560118009301034123400) (lf 15906480325) (lf 2007267) (lf 17047576702))) (node (node (lf 1122437) (lf 32988906012708) (lf 68725718605909) (lf 3260709)) (node (lf 828750302433935496) (lf 103915996946589) (lf 1013431976714698912) (lf 139647641436176)) (node (lf 55528894341157) (lf 14295801989) (lf 1941739) (lf 139650862661696)) (node (lf 7315267629) (lf 14966972615) (lf 16980549813) (lf 7315267629)))) (node (node (node (lf 1335431) (lf 7449600047) (lf 15101206673) (lf 68727731888189)) (node (lf 3025491222364862709779) (lf 12953526453) (lf 139103053766813) (lf 3293511)) (node (lf 8117414157133615939724) (lf 8523341883) (lf 130307766132933) (lf 14228414548)) (node (lf 6912532487) (lf 1044949476048404616) (lf 13503516619794991923246) (lf 15772319828))) (node (node (lf 11074117765) (lf 26941055115281) (lf 46734747664404) (lf 69827176546398)) (node (lf 12147925139) (lf 68723839311931) (lf 69825498701915) (lf 3309923)) (node (lf 6510092321) (lf 106115691421873) (lf 468430992672604198) (lf 123156577386536)) (node (lf 92919941079177) (lf 1925339) (lf 130857723101360) (lf 126459138850916))) (node (node (lf 11208417415) (lf 7084346957107568115856) (lf 6376087635) (lf 3293443)) (node (lf 188435) (lf 106115557187765) (lf 140202833862863) (lf 10939924496)) (node (lf 417827) (lf 1614019) (lf 128108608659625) (lf 138550545711156)) (node (lf 1433773) (lf 8707854109071898083468) (lf 2023651) (lf 1433773))) (node (node (lf 86321394720901) (lf 103916265447589) (lf 68725987057749) (lf 3162411)) (node (lf 101165808402568) (lf 7084401006900703232156) (lf 123709823778976) (lf 105563585773596)) (node (lf 99517413531813) (lf 125908377182341) (lf 1941613) (lf 15033172035)) (node (lf 11879686309) (lf 8781650092566125265038) (lf 17114783975) (lf 11879686309)))) (node (node (node (lf 873787397950718084) (lf 11879702671) (lf 5704933395) (lf 563017030879117372)) (node (lf 1220629) (lf 1531963) (lf 139103322218701) (lf 3244363)) (node (lf 4228128791) (lf 8523341871) (lf 9003074085041039229092) (lf 15302156388)) (node (lf 127004935774343) (lf 647245) (lf 16040911023) (lf 15301640278))) (node (node (lf 13221798021) (lf 106114751783081) (lf 1098999269653364932) (lf 1148555360443678942)) (node (lf 117110136283283) (lf 35738221977645) (lf 6510338135) (lf 3244397)) (node (lf 53330676293649) (lf 106115557105825) (lf 8781695141208057757862) (lf 15771959336)) (node (lf 128104984289447) (lf 7315529805) (lf 1007699) (lf 139653278580836))) (node (node (lf 22541129293831) (lf 3557187603) (lf 14832853203) (lf 3178773)) (node (lf 712727) (lf 139100906021045) (lf 53332622934096) (lf 13087408144)) (node (lf 1466531) (lf 1613893) (lf 1908965) (lf 116561118134336)) (node (lf 1532079) (lf 7449747535) (lf 2056403) (lf 1532079))) (node (node (lf 918828892453732493) (lf 9002857885867424759956) (lf 68725987057693) (lf 3309867)) (node (lf 120407060603027) (lf 1564735) (lf 15504023779) (lf 123155772080156)) (node (lf 125906229502117) (lf 56630687883271) (lf 13429788191944845393964) (lf 876611)) (node (lf 11611185293) (lf 1513254010252525584) (lf 8389615675) (lf 11611185293))))) (node (node (node (node (lf 155653) (lf 3288719399) (lf 14027448465) (lf 16980599003)) (node (lf 2951695242168969052172) (lf 3422871575) (lf 105180088500219139439820828) (lf 3178821)) (node (lf 51129505521685) (lf 532543) (lf 59930430971973) (lf 138548935098396)) (node (lf 8412526040113556504708) (lf 15503777927) (lf 16980484269) (lf 17046683715))) (node (node (lf 2483200005) (lf 16040583343) (lf 14295916691) (lf 1139548161054703804)) (node (lf 46731190509573) (lf 4501284810151336230938) (lf 139103053717661) (lf 3293521)) (node (lf 6375858191) (lf 1581121) (lf 1892455) (lf 17046986878)) (node (lf 26940786663461) (lf 1679555) (lf 140203773452463) (lf 17046683734))) (node (node (lf 2617434119) (lf 106114751766697) (lf 1098999269653250196) (lf 9408965512754617893054)) (node (lf 14295408773) (lf 68723839311901) (lf 6376087639) (lf 3285391)) (node (lf 123705863938193) (lf 869299194036617376) (lf 7047274597) (lf 116560312827956)) (node (lf 8560118009301034123428) (lf 14832771277) (lf 67076786634802) (lf 16912449643))) (node (node (lf 11342520455) (lf 12550824083) (lf 53332555817045) (lf 3178789)) (node (lf 12416376969) (lf 106115557073053) (lf 123710025212065) (lf 126453501706256)) (node (lf 29139809902597) (lf 14295867589) (lf 909419) (lf 12885778496)) (node (lf 1417261) (lf 14027448519) (lf 9224480056518695862450) (lf 1417261)))) (node (node (node (lf 1204357) (lf 3154436111) (lf 123709085556881) (lf 16846119099)) (node (lf 1543675923) (lf 3355754518) (lf 123709890977949) (lf 3342661)) (node (lf 121508719763613) (lf 8523358271) (lf 486445941139456036) (lf 12886237248)) (node (lf 6912548903) (lf 14027366537) (lf 1957999) (lf 125358553464916))) (node (node (lf 10000343173) (lf 26941189333009) (lf 51132995510293) (lf 1139544861982818492)) (node (lf 10182981046450943836164) (lf 1548349) (lf 9298154428528259072156) (lf 3318163)) (node (lf 6509830173) (lf 35738289143840) (lf 56631493189671) (lf 13087604776)) (node (lf 468400752277372936) (lf 1794255) (lf 130857723298000) (lf 15772418144))) (node (node (lf 11208302727) (lf 12953460905) (lf 47834259308566) (lf 3227907)) (node (lf 117110136348821) (lf 68723570745373) (lf 8523604055) (lf 3219847)) (node (lf 15101075617) (lf 581699) (lf 1621353597059760168) (lf 126455917625396)) (node (lf 8560118009301034107016) (lf 13758931085) (lf 2007251) (lf 139654889193596))) (node (node (lf 11342585993) (lf 32988906012692) (lf 51133398294557) (lf 3309861)) (node (lf 87970997764232) (lf 139100905971885) (lf 123709958095008) (lf 10940022812)) (node (lf 55528894275589) (lf 15369543813) (lf 1958123) (lf 14228676692)) (node (lf 4094009381) (lf 16040714439) (lf 16443547861) (lf 4094009381)))) (node (node (node (lf 1597575) (lf 4058562945784431820814) (lf 1728595) (lf 68727664902236)) (node (lf 10403111059) (lf 12416622761) (lf 123709890928845) (lf 3342663)) (node (lf 8117414157133615890572) (lf 516143) (lf 130307766132901) (lf 704547)) (node (lf 88859811084653856798556166) (lf 127556637982856) (lf 13503584176538449985582) (lf 138552693194836))) (node (node (lf 13221601413) (lf 35737416605713) (lf 414377900465750036) (lf 69827176546366)) (node (lf 14295408787) (lf 33539064504349) (lf 6510338139) (lf 3342691)) (node (lf 35736342732817) (lf 106115691421857) (lf 495453140528185382) (lf 125355600674856)) (node (lf 128104447402149) (lf 1053962173398220994) (lf 130857454665904) (lf 15301697636))) (node (node (lf 13355901063) (lf 1466419) (lf 8255168603) (lf 3326211)) (node (lf 5838659603) (lf 106115557187741) (lf 123160269373646) (lf 92368640737296)) (node (lf 811043) (lf 1630403) (lf 1908967) (lf 139650057355316)) (node (lf 1417379) (lf 1695823) (lf 2023635) (lf 1417379))) (node (node (lf 95118293082253) (lf 103915996881045) (lf 53332555767837) (lf 3195179)) (node (lf 101165808386184) (lf 9298023808194401697964) (lf 1859683) (lf 13087506460)) (node (lf 125905692598437) (lf 8412670172895966150788) (lf 68726792429645) (lf 15033983072)) (node (lf 12685025453) (lf 1712209) (lf 2056315) (lf 12685025453)))) (node (node (node (lf 1089541) (lf 16040468655) (lf 6107619411) (lf 68726725247036)) (node (lf 29139004465171) (lf 4228358203) (lf 123709890863261) (lf 3260747)) (node (lf 6375612439) (lf 140200686117051) (lf 8707908163813707907236) (lf 15436374118)) (node (lf 127005338427527) (lf 745549) (lf 17114718415) (lf 15435874390))) (node (node (lf 7231862348606289805445) (lf 11879702697) (lf 990909030104334484) (lf 1148555360443678910)) (node (lf 10537312389) (lf 35738221977629) (lf 69825498701903) (lf 3309933)) (node (lf 10805813393) (lf 7121298999747529801888) (lf 9076843046387410583718) (lf 138549740404776)) (node (lf 97318121808009) (lf 6241755205) (lf 1007667) (lf 15435915366))) (node (node (lf 22541129293829) (lf 483379) (lf 16846135515) (lf 3227925)) (node (lf 5838659591) (lf 139100906021021) (lf 436900847076114464) (lf 116557896908816)) (node (lf 1859747) (lf 55531042086981) (lf 15638241449) (lf 12885606464)) (node (lf 1925295) (lf 6375989319) (lf 2056371) (lf 1925295))) (node (node (lf 918828892453707908) (lf 9002839869819446395028) (lf 68725718556749) (lf 3326251)) (node (lf 119859250946194) (lf 4362592315) (lf 1876069) (lf 125354795368476)) (node (lf 125906229436549) (lf 12027664488512300269574) (lf 16980484325) (lf 1597547)) (node (lf 15906218149) (lf 15101206735) (lf 8523833435) (lf 15906218149))))) (node (node (node (node (lf 155655) (lf 4228259887) (lf 15101206733) (lf 16980598971)) (node (lf 7674638256168252850316) (lf 4228177943) (lf 105181121531399715726917660) (lf 3227973)) (node (lf 33537050976269) (lf 8523358271) (lf 57731139018789) (lf 139648446742556)) (node (lf 1368103) (lf 1035941177349128326) (lf 139104127590605) (lf 17047249022))) (node (node (lf 4630683653) (lf 8781505959783715618958) (lf 14698569875) (lf 1139548161054572732)) (node (lf 46732801187861) (lf 12819341499) (lf 139103053652125) (lf 3277139)) (node (lf 1318945) (lf 35738221944865) (lf 61029942616135) (lf 98967321215016)) (node (lf 57727649128487) (lf 1794253) (lf 16040960209) (lf 125359358771296))) (node (node (lf 4764917767) (lf 11879686313) (lf 52232641372183) (lf 3162371)) (node (lf 14295670933) (lf 33538661785629) (lf 8523604059) (lf 3342703)) (node (lf 123708011454621) (lf 869298094524989600) (lf 57731273498665) (lf 12080300084)) (node (lf 8560081976655523119240) (lf 15906513101) (lf 2023669) (lf 16913358972))) (node (node (lf 9731907717) (lf 1482805) (lf 68725987057755) (lf 3195173)) (node (lf 10805747849) (lf 139101174472877) (lf 123709890896033) (lf 15771762704)) (node (lf 55528894308389) (lf 15369609413) (lf 876643) (lf 15772155968)) (node (lf 3288703013) (lf 14966989007) (lf 16980549861) (lf 3288703013)))) (node (node (node (lf 1335429) (lf 7449468967) (lf 1843409) (lf 2072701)) (node (lf 3422724115) (lf 4161060886) (lf 139103053766869) (lf 3211591)) (node (lf 8117288054694580748428) (lf 516155) (lf 468429893160960036) (lf 1335363)) (node (lf 56627600613383) (lf 127557309087940) (lf 69826438291535) (lf 126458065109076))) (node (node (lf 11074084997) (lf 35737416622097) (lf 50583239802948) (lf 2089087)) (node (lf 10182981059645083369476) (lf 35738222026805) (lf 1826911) (lf 3162467)) (node (lf 4362346513) (lf 35738289045536) (lf 495453140528414790) (lf 116559507521576)) (node (lf 468400752277356552) (lf 1925327) (lf 130857723297968) (lf 138553498501216))) (node (node (lf 10134610055) (lf 11879653521) (lf 51682885550102) (lf 3252619)) (node (lf 117110136283269) (lf 95509714830349899919622172) (lf 8523604047) (lf 3342715)) (node (lf 303139) (lf 680003) (lf 15638257893) (lf 12080472116)) (node (lf 876591) (lf 15906611405) (lf 2007219) (lf 876591))) (node (node (lf 1187977) (lf 29140413874196) (lf 68725718605853) (lf 3211559)) (node (lf 101165808402580) (lf 139100905971869) (lf 1013431976714698912) (lf 92369446043676)) (node (lf 88255274378863047984037892) (lf 125908377247941) (lf 1925347) (lf 704579)) (node (lf 7315234853) (lf 16040845519) (lf 16443547829) (lf 7315234853)))) (node (node (node (lf 1335443) (lf 11879702695) (lf 5839167571) (lf 68727664902204)) (node (lf 12013723795) (lf 12953526441) (lf 139103322218709) (lf 3162443)) (node (lf 2214813719) (lf 8523341871) (lf 128108474179749) (lf 1335382)) (node (lf 96218610196615) (lf 127557309087880) (lf 17114718439) (lf 139652204838996))) (node (node (lf 11074183301) (lf 35737416572945) (lf 50583239688212) (lf 69827176415294)) (node (lf 99516339626131) (lf 68723570860085) (lf 53332690001999) (lf 3342697)) (node (lf 53328528777233) (lf 106115691389105) (lf 9076870068535266394310) (lf 126455112319016)) (node (lf 101716705222823) (lf 5436448837) (lf 129757943038128) (lf 15772450916))) (node (node (lf 13356032135) (lf 434227) (lf 4501428942933745877018) (lf 3350935)) (node (lf 188423) (lf 139101174472891) (lf 139652943790286) (lf 98965710602256)) (node (lf 1351843) (lf 1728707) (lf 15638257833) (lf 12885450816)) (node (lf 1532077) (lf 5436465223) (lf 2023603) (lf 1532077))) (node (node (lf 112710479126669) (lf 6936804533563976614036) (lf 68725987057741) (lf 3244331)) (node (lf 1946378259) (lf 9298023808194401632412) (lf 6913040483) (lf 116558702215196)) (node (lf 99517145063557) (lf 1630279) (lf 68726792429613) (lf 15302418532)) (node (lf 15906250925) (lf 53331750412305) (lf 8523849851) (lf 15906250925)))) (node (node (node (lf 1409359877) (lf 12819226791) (lf 5839151123) (lf 139104664527069)) (node (lf 46731190509587) (lf 4094124083) (lf 139103322218653) (lf 3293515)) (node (lf 6375858209) (lf 140200686117039) (lf 9003056068993060733092) (lf 1335403)) (node (lf 783718705347707014) (lf 876623) (lf 17114718383) (lf 876630))) (node (node (lf 1543577607) (lf 106114751783057) (lf 1098999269653364884) (lf 1148555360443547838)) (node (lf 12147990677) (lf 68723839311925) (lf 6510338127) (lf 3342701)) (node (lf 12953329821) (lf 869299194305118384) (lf 9076870068535266164902) (lf 139649252048936)) (node (lf 128104984289445) (lf 7315497029) (lf 811091) (lf 15772467302))) (node (node (lf 1188959098322862084) (lf 417811) (lf 14967070931) (lf 3277077)) (node (lf 10134634630) (lf 106115557138605) (lf 53332622934048) (lf 9664380944)) (node (lf 1351717) (lf 55531042021381) (lf 15638241449) (lf 123158187999296)) (node (lf 1532067) (lf 7449731143) (lf 1859795) (lf 1532067))) (node (node (lf 113259362508934) (lf 9002857884217955877012) (lf 51132995575837) (lf 3178801)) (node (lf 1286173) (lf 4362592315) (lf 59930162520133) (lf 126454307012636)) (node (lf 6641602578041397330052) (lf 12027736546106338197510) (lf 15906676941) (lf 1925315)) (node (lf 15906349229) (lf 1712335) (lf 8523833403) (lf 15906349229))))) (node (node (node (node (lf 9518817198302440767492) (lf 7449485359) (lf 1712333) (lf 17114816731)) (node (lf 7674638256168252850312) (lf 4161159206) (lf 123709890978005) (lf 3260741)) (node (lf 51131384569877) (lf 4362592303) (lf 59930162274341) (lf 11275624488)) (node (lf 3154452519) (lf 14027382981) (lf 139104127590573) (lf 14227783764))) (node (node (lf 4630814725) (lf 1450033) (lf 1744981) (lf 1139548160517701820)) (node (lf 46732801122309) (lf 12685107355) (lf 8265136760400524181660) (lf 3178845)) (node (lf 2214830097) (lf 292768064666468384) (lf 57731273252903) (lf 105564391079976)) (node (lf 468400752277372964) (lf 1925325) (lf 16040960177) (lf 126458870415456))) (node (node (lf 4765048839) (lf 12953460909) (lf 51682885648454) (lf 3187075)) (node (lf 99516339626117) (lf 68723570810925) (lf 69825364418639) (lf 3252619)) (node (lf 12953329809) (lf 1597507) (lf 7047274537) (lf 123157382692916)) (node (lf 8560118005452542083208) (lf 14832738501) (lf 2056437) (lf 17046683755))) (node (node (lf 11342520453) (lf 29140480991253) (lf 53332555816989) (lf 3227941)) (node (lf 12416458901) (lf 139101174472861) (lf 123709958095056) (lf 138548129792016)) (node (lf 55528088969221) (lf 15369674949) (lf 1007723) (lf 138551351017536)) (node (lf 4094042157) (lf 16040730831) (lf 16980549845) (lf 4094042157)))) (node (node (node (lf 1597573) (lf 4228243471) (lf 1712273) (lf 68727732019293)) (node (lf 5570207763) (lf 106115288703145) (lf 121510733455517) (lf 3227975)) (node (lf 8117414157133615939732) (lf 8523341883) (lf 486445941139210276) (lf 1597603)) (node (lf 6912598055) (lf 114362498449544) (lf 69826438291503) (lf 14227955796))) (node (node (lf 13221568645) (lf 35737416605737) (lf 50583239802900) (lf 69827243532351)) (node (lf 10537312403) (lf 35738222026781) (lf 53332690034775) (lf 3228003)) (node (lf 6509830161) (lf 35738154827808) (lf 495453140528414758) (lf 11274993704)) (node (lf 97318121824421) (lf 1794243) (lf 1071986469257216176) (lf 139653010145376))) (node (node (lf 11208351879) (lf 12953460881) (lf 6376104027) (lf 3260675)) (node (lf 1237015) (lf 95509714816837451367415836) (lf 140202833862875) (lf 85771570872336)) (node (lf 319523) (lf 811075) (lf 15638257893) (lf 15772057652)) (node (lf 10994736881380318609442) (lf 15906480269) (lf 2056439) (lf 10994736881380318609442))) (node (node (lf 1384585) (lf 32988905898004) (lf 53332555767885) (lf 3309863)) (node (lf 101165137297544) (lf 139100905906333) (lf 123709957996704) (lf 98966515908636)) (node (lf 88255274414894044026257412) (lf 125907840311429) (lf 2056427) (lf 1597526)) (node (lf 7315365933) (lf 14966972559) (lf 16443416757) (lf 7315365933)))) (node (node (node (lf 1597587) (lf 12819243183) (lf 6107603027) (lf 68727664771132)) (node (lf 7748434236364146507923) (lf 105565532881064) (lf 123709890928797) (lf 3195211)) (node (lf 4228128795) (lf 1040447) (lf 9003074085041039229124) (lf 15033720928)) (node (lf 127005338443943) (lf 127557309071496) (lf 16040911055) (lf 15033172054))) (node (node (lf 13221666949) (lf 11215908654132681342992) (lf 121510330671253) (lf 69826371108926)) (node (lf 117108525670547) (lf 68723570860061) (lf 69825498701911) (lf 3178861)) (node (lf 53330676293661) (lf 106115691323553) (lf 9076870068535266394278) (lf 11275165736)) (node (lf 97318121824393) (lf 6241787981) (lf 1007715) (lf 138553766936676))) (node (node (lf 1122313) (lf 3959857203) (lf 14967087323) (lf 3178761)) (node (lf 5838659591) (lf 103916399665309) (lf 1843297) (lf 105562780467216)) (node (lf 1368227) (lf 1859779) (lf 15638257833) (lf 13087801408)) (node (lf 1925293) (lf 6376005711) (lf 2056419) (lf 1925293))) (node (node (lf 918828891648401540) (lf 9002857885867424759972) (lf 53332555702301) (lf 3260715)) (node (lf 3959660571) (lf 9298010295745849426076) (lf 106993846205060452603936802) (lf 10469687324)) (node (lf 125906229469349) (lf 56630687948871) (lf 13429720636300764741676) (lf 15436636262)) (node (lf 12684992677) (lf 53331750395921) (lf 8389615707) (lf 12684992677)))) (node (node (node (lf 2483101701) (lf 11745419407) (lf 102157552558725185994768402) (lf 139104127525053)) (node (lf 46732801122323) (lf 4228341787) (lf 139103053717709) (lf 3342667)) (node (lf 6375858203) (lf 105565935583406) (lf 9003074083391570215076) (lf 1925283)) (node (lf 1035923583015338118) (lf 12175328519692063703106) (lf 16040714415) (lf 1925206))) (node (node (lf 2617319431) (lf 12953460911) (lf 1098995421161226388) (lf 1148555359906676926)) (node (lf 14295474325) (lf 35738221912093) (lf 8523620447) (lf 3211631)) (node (lf 15100813469) (lf 869299194305118368) (lf 9076870067985174806694) (lf 105565196386356)) (node (lf 128104447385737) (lf 5167947789) (lf 811059) (lf 138553901154406))) (node (node (lf 11342520455) (lf 12550840499) (lf 9224371956933029675162) (lf 3293461)) (node (lf 10805764233) (lf 106115557138589) (lf 53332622835744) (lf 123154966773776)) (node (lf 29140078370853) (lf 11953868503918561476612) (lf 1908905) (lf 125357211287616)) (node (lf 1925307) (lf 7449862223) (lf 1859763) (lf 1925307))) (node (node (lf 113261375774854) (lf 9002857885867424645268) (lf 68725718556701) (lf 3277117)) (node (lf 51131384569883) (lf 69823350956091) (lf 59930162520101) (lf 10469859356)) (node (lf 8412490009117514285188) (lf 15503843527) (lf 15906676909) (lf 16912449603)) (node (lf 15906218125) (lf 15101206735) (lf 114248139091603012690067514) (lf 15906218125))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xcaa2ffc5670bfd 0x1f3e09487cd8606 0x1f461bb84b5088d 0x9d613a85cd04fd) (w 0xc5c2e6c5f50c69 0x1f5620a84488fa7 0x1f5e30985b90859 0x1f6618d831d03c1)) (q (w 0xe423edc5b90c69 0xf2c03b47dd8aae 0x18ac2e386268fbf 0xb7c14882788c4f) (w 0x1f8625f87d28c57 0x146e28d85c90a41 0x73c18a8187050d 0x1934331867502da))) (q (q (w 0x1c322864b0c8e 0x174c2ec86388a43 0x44c15380fa8fc7 0x16ec14440fb821a) (w 0x11223f3c6350fcb 0x172c21d47e98b82 0x176421e443b8886 0x1fae2f386210887)) (q (w 0x3643f6c2550511 0x1fc630086208fdf 0x105421747f38bce 0x1fde06c844a8feb) (w 0x105406c84cb0891 0x3341b4843e8ff3 0x1ff610e819e8ff7 0x1ffe3a8857b0e91)))) (q (q (q (w 0x20063c9857b0f15 0x200e14982910e4d 0x1892402c4f50a59 0x31421e48078c02) (w 0x1d7c2bd87f29013 0x202e3ac87670ed2 0x139a406c6cb0d2d 0x17a4403480f881a)) (q (w 0x111a409c2e11023 0x15ec28b4815882a 0x145a40cc367102f 0x16e4318481b8aba) (w 0x207e1b18438903b 0x2022410c6010c45 0xc1431a48098bde 0x20962a187a49047))) (q (q (w 0x1bd2413c40d0729 0x9e2414c6ef018a 0x90c0f0482b8baa 0x1bc414a86ec905b) (w 0x83c1058286905f 0x83e1b1843a8417 0x13c2418c24b0689 0x9541364833881a)) (q (w 0x20de2bd8626906b 0x200c39f82950e49 0x1d4c06287949073 0x19e4355869c9077) (w 0x78241ec1cf073e 0x98413c483f8b3a 0xcf2421c0b91083 0x16742d648458496))))) (q (q (q (q (w 0x1892424c57b108f 0x19ea425c5e905c2 0x71a33dc1cf0caa 0x1f6c223484d80aa) (w 0x5c43ec833c909f 0x16fc286485185c2 0xbb42f4862490a7 0x215e30281e090ab)) (q (w 0x1d0a42cc2f90659 0x20a641480bd017e 0x216e25185e70879 0x215242ec1f103c1) (w 0x52c39f485f8c02 0x52c3ac48618e8e 0x52c3ad48638f12 0x92c0e548658f2e))) (q (q (w 0x4fc09e875c90cf 0x5540ab81c690d3 0x21b62b8862690d7 0x18d2437c4150861) (w 0x15ec2d548718bf6 0x21d62e0843090e7 0x72233cc679039d 0x215243bc5570332)) (q (w 0xf242d54879893a 0x115c1e383b290f7 0x21f627784f107d2 0x21fe12181710395) (w 0x22062c182450b69 0x3ca441c7db0891 0x16b2442c13d017a 0x221e2af81cb03f6)))) (q (q (q (w 0x22262af824b0391 0x222e09e82e70689 0x83a446c4790c2d 0x1b407544a18942) (w 0x22462fa8616911f 0xa1a449c3030651 0x2640774895860a 0xd9c28e4897819e)) (q (w 0x182e30585e29133 0x226e1b18407072d 0x137244ec4b9088d 0x203435f489f8262) (w 0x22862c8880d873e 0x4c4451c30b0659 0x229e3008638914b 0x192a454c2150b65))) (q (q (w 0x1c33a88ab8d8e 0xb6417581e0915b 0x22c618585cc915f 0xe7c00388ab0d31) (w 0x22ce01381a89157 0x1a6245ac25504d1 0x12dc22348b78d8e 0x16162c285169173)) (q (w 0xa1a45dc2ab04f1 0xbbc0f048bd84aa 0x59428642ef85b6 0x194e32a8652917f) (w 0x142204bc261012d 0x67232ac42d0b7a 0x230e02a88c182ae 0x231621683590a2d)))))) (q (q (q (q (q (w 0x69a420c0b51081 0x29421748c782ca 0xa1a465c4731193 0x23360c28255062e) (w 0x233e2d981f50b55 0x672468c5ab0b12 0x7820cec215036a 0xfcc27046098c12)) (q (w 0x1934325800691a7 0x87410a833c8c97 0x16cc1e285888c9b 0x12fc26e48d58b5a) (w 0x2366067828c91af 0x184a46dc67b0d89 0x26421a48dd877a 0x23860cb81e091bf))) (q (q (w 0xcea456c8ad039d 0x19d40e748e3824a 0x23962df82868ceb 0x239e21785b90c25) (w 0x78234cc699073d 0xb5c0f048e985a2 0x16e430b42e985d2 0xc7a476c42d11d7)) (q (w 0x15ec28c48ef83aa 0x23ce0fb827891e3 0x225447ac5bb1045 0x23e62c3851891ef) (w 0x1a47dc5bb0c69 0x10ba322c6470c8a 0x1372323c70308e6 0x15bc30448fd88e6)))) (q (q (q (w 0x23fe181828c8c13 0x672480c6010c75 0xbfc46d419d82ae 0x18c431a82110b22) (w 0x240e12a828a91b7 0x241622585c10515 0x185a483c5c10895 0x242e13589098b76)) (q (w 0x9aa486c4a30879 0x2446164890f814a 0x10ba489c3031179 0x1bc07949158132) (w 0x2466067844a922f 0x111a48dc235065d 0xb74474491d8b72 0x247e25c84dc91d3))) (q (q (w 0x208a490c3590875 0x16fc28549238996 0x16b2493c26d124b 0x23a2494c5b3078a) (w 0x8f61a1833f047a 0xd0a495c47f0fe9 0x11fc217492d847e 0x24c62d181e0925f)) (q (w 0x24ce1a281f104e9 0x24d617087c511d1 0xb4e16982e303c1 0x9da49bc2470689) (w 0x24e60ea825f02fe 0x24ee2c6858f1079 0xe5a49ec5bd0a61 0x12c078493f881a))))) (q (q (q (q (w 0x250626587d281e3 0x13c249bc2dd126d 0x250e24c8405880a 0x14fa4a2c3ff09dd) (w 0x132c3e5494786ea 0x2f413a49498f42 0x253610a83429297 0x224249ec93d0895)) (q (w 0xd64286494f88fe 0xac016827492a3 0x254e2bd86228057 0x97c42ec21710b9) (w 0x9fe1a2827904fe 0xcea4aac0c5087d 0x175c31d49578642 0x24b24acc5f10a7e))) (q (q (w 0x177c13b492d8fb2 0x165431c495b8b92 0x17242ef827a92bb 0x194e329800692bf) (w 0x9ea4b0c5f10a6d 0x14ba4b1c5ed02f6 0x23cc13d496589ea 0x2c00480dc91e7)) (q (w 0x259e27a85308013 0x5fa4b4c6090c75 0x25ae13d843f06ce 0x25b620685530729) (w 0x13aa4b7c4950879 0xb540f04971895a 0x294497497385ca 0x7440ec82f692eb)))) (q (q (q (w 0x25de017843e83b3 0x25b24bcc5f50c65 0x17d4491497b8706 0x18f42ce860892fb) (w 0x22dc342497f8c82 0x147a342c361073e 0x188a45bc6210bae 0x9e413f85db0ad2)) (q (w 0x190213fc2e1067e 0x37231fc63f0b9e 0x7e40bf464184c2 0xcc3ef49818062) (w 0x26060aa89808fbf 0xdca1c2c3530709 0x55c0cf437386a2 0x16262b48588833f))) (q (q (w 0x5f20bfc15502fd 0x5540c0417d82aa 0x60e0aa81828303 0x21723fec1570ff9) (w 0x2f4315485d82aa 0x15e62b085788c57 0x64a2bbc5610aed 0xd3420f4193829e)) (q (w 0xd861a48360883f 0xdf21bdc34b06f5 0x158c2c9437d8696 0xd7e1a4835e8b27) (w 0x13da2c8c5630b21 0x5340b644f78aca 0x5be0a6816e82db 0x21da442c2911109))))))) (q (q (q (q (q (q (w 0xa3c43f406380c6 0x21fe2f5889890ef 0x255244cc5e511f1 0x36447f48f98bde) (w 0x22de2f288b691ff 0x21f2443c245110d 0x77449c487d86a2 0x24ee2b1893a9273)) (q (w 0x1482428c15510a1 0x1944003414d829a 0x192632480068a43 0x73a003c64f000d) (w 0x19cc0e7464f8ce2 0x73e33b81ce8ca3 0xe7a338c695073d 0x1a6c1cf46738d2e))) (q (q (w 0x1a5634e839e8cef 0x107a1cfc69f073d 0x1abc27b441f8d4a 0x1a6e35984f68d2f) (w 0x13da34ec6b109ed 0x1b342ff44f78d5a 0x193e364864e8bff 0x13da338c6c90ce1)) (q (w 0x1b2c33244f78d92 0x192636586488ccb 0x19ca328c6cb0ca1 0x1b1c32d46738d96) (w 0x199e36386668cb7 0x1a5a347c6c70d1d 0x1b0c33446978d8e 0x1a1e36186868cd3)))) (q (q (q (w 0x73a003c6c3000d 0x1b0c33b41cf8d86 0x197e355865e8cef 0x1a42344c6ab0d11) (w 0x1aac35146918d56 0x148635585208d3f 0x198234ac6ab0d29 0x1df400c46618d02)) (q (w 0xea61d480188d03 0x621aac3550031 0x1dec00c435186a2 0xd1e1a380188d47) (w 0x621a9c3530031 0xe8c00c435786ae 0xebe1d780188747 0x62352c72b0031))) (q (q (w 0x1dac00c46ab8eea 0x1abe3ab80188d5b 0x62358c7810031 0x1dbc00c46b38f0a) (w 0x1b1e3bb80188d87 0x62364c7730031 0x1b6400c46cb8e82 0x6637980188d9b)) (q (w 0xeca00bc0170765 0x3c1d946d98e1e 0x4e00983b2801f 0x1a021d9c71f0db1) (w 0x1c7435146818e3e 0xd1e38683468d47 0x1a6a1abc15b06ad 0x54c34e469b82a6))))) (q (q (q (q (w 0x13de0a984f68d3b 0x1a920a9c1530d2d 0x1c6435546978e0e 0x1aae38886ac8d4b) (w 0x1ac2356c70b0d5d 0x1c8c35946af8e42 0x1ace38a86c28d63 0x1b22361c71b0d8d)) (q (w 0x1c2436546c78e2e 0x1b2e36886cc8d93 0x214200cc6eb0031 0x59449346cd851e) (w 0x4c00783548da3 0x108c3f1859b0db3 0x186c2b8851e8de7 0x10ec21f84610bba))) (q (q (w 0xc0c3f7470f8bd6 0x1d060b2850e8e57 0x1d5e0b2885304d1 0x160437984d10db1) (w 0x1fac21184210ad2 0x1b662f38495087a 0xd52379c06112f5 0x10f421d842306d2)) (q (w 0xe5a3b5c5e7092a 0x10343b7c55906ce 0x23cc016817e8ee7 0xdac1cb477584f6) (w 0xa223bbc559081a 0x1df6181877b81b2 0x16d4302824505e1 0x17942bd86270c42)))) (q (q (q (w 0x15fc17a47818ab6 0x9d413d851904be 0x156c0bb85ed12be 0x133c268801285eb) (w 0x21460fe86248f0b 0x9aa429c3170fdd 0xc2c195492784aa 0x25ee15d832e92ab)) (q (w 0x260e206855f0729 0x20f24c2c2bb12a9 0x14342b081e9077a 0x16542d649878a16) (w 0xc7a4c5c5551313 0x1804453863d0446 0x132426186948447 0x26360ba827a863f))) (q (q (w 0x263e15e82c30ddd 0x264626883ff09cd 0x20244c9c42306a1 0xd6428449958876) (w 0x266616187ce932f 0x18224cdc2bb0f9d 0x18ec29b857f032e 0x13e42f885951316)) (q (w 0xd64220499d8ab6 0x268601a8276933f 0x44a49cc93904be 0x22aa4d1c2751302) (w 0x9aa455c419082e 0x7d442b487590ea 0x18f242bc6270c4a 0x7ec0bf49a58c02)))))) (q (q (q (q (q (w 0x176c13b8279006a 0x9e24d3c6270c4a 0x21c249cc25f1272 0x62c4b248718962) (w 0x26ae25984dc9353 0xa224d6c3bd0869 0x118c4d549af84ba 0x26c630286249357)) (q (w 0xb3e16781cf0cfd 0x1ea4d9c1f102fd 0x62c29843cb8796 0x32c21e49b589ea) (w 0x207e24f881e936f 0x3c00980170d59 0x26ee2dd82869373 0x1ac24dec1890515))) (q (q (w 0x26fe3e4800f0026 0x19603880650111 0x18d2038c461085d 0x11c427043118622) (w 0x159c30a87c29383 0x159c30949c38ac2 0x271e12d85c2938b 0xadc4e4c5f90c2d)) (q (w 0x1fee2f787fa9397 0x273610282070c65 0x273e10282070c6d 0x158433886b70af1) (w 0x80c4dd89cc8af3 0x193c33e49bb840a 0x942874237846e 0xfe433886a08cfb)))) (q (q (q (w 0xd7c329868a8d43 0x229a1afc349004a 0x1594285468b8b2a 0x15ac11088ae939b) (w 0x16fc29849d182ae 0x814101828c93a7 0x275e102828693ab 0x186a4e2c5611389)) (q (w 0xd6c32a49d983ce 0xac44e446558ae6 0x13fe27f85c293b7 0x25924eec0450a61) (w 0x142a4efc2070406 0xf7c29649e189ea 0xb7c38149e387b6 0x10c4ee49e585c2))) (q (q (w 0x279e2ca85b293bb 0x19f24f4c4f50a11 0x158c318467d82ce 0x17f431a49eb8ace) (w 0x1d8c40987c693db 0xf0428449ef8f86 0x27ce2ca863e93e3 0x27724fac5ef0f25)) (q (w 0x15844e649f789ea 0x27e617f832a939b 0xcaa4fdc03906a1 0x5fa17ec2b105fa) (w 0x8c0d449fd8b06 0x27660f489d893ff 0xcb2500c5950c85 0xc0c1964a03860e))))) (q (q (q (q (w 0x27d62f489f4940b 0x24d617087211269 0x26e24fdc15513f5 0x12fc3ca49b98eca) (w 0x15842b28508940f 0x10fc1e384a89413 0x28362cd88a69417 0x17a417585831041)) (q (w 0xed41dc87d6941f 0x1a5435d85769423 0x164250ac1ef1427 0x1a3c34c4a178d8a) (w 0x286e23884dc9433 0x28762a985950a6d 0x19e24fcc2b113f1 0x1aca50fc229045e))) (q (q (w 0x1e7c00b800f0026 0x288e2eb86429443 0x98405c88f312d5 0x10b24b5c7fb0bde) (w 0x23d41444a25882e 0x289e3ec897e91eb 0x91c11f87d912d1 0x28a627a850c92d3)) (q (w 0x15144d483dd0a61 0x24a2515c18b09ea 0x16544b485530b2a 0x28be3028622945b) (w 0x27ea518c5990a79 0x5c4df4a338026 0xfdc27049bf8f92 0x28de23c84dc946b)))) (q (q (q (w 0x28e6123823f03c1 0x28ee0ac815504ed 0x9ea51eca0f0fb1 0xb7c51d4a3f8bb6) (w 0xb0c1954a418dd6 0x29161da85089487 0x230247ac30511e9 0x291e29d85350442)) (q (w 0x29261ca802f0719 0x9e2525c0b9087d 0x17d431849a19342 0x293e2cd88d0949b) (w 0x1fca03ac0750225 0x9f2528c581093e 0x27f413b4a53886e 0x173c2ea86231342))) (q (q (w 0x27f61168a029343 0x277e18089df0659 0xdea4f1c9e309bd 0x1a2435d4a03808e) (w 0x9452ac57706c2 0x29664cc86fa94af 0x295e21781ef14ad 0x296e2b9835b0fad)) (q (w 0xc0452ec18f050d 0x29860c8828a94bf 0x278c1ec83d50a59 0x298e2b8861a93c7) (w 0x29962ca85530a69 0x5fa533c2bd0c29 0xa403d4a6986ce 0x23f2014c085010e)))))))) (q (q (q (q (q (q (q (w 0xfa41c2407b826e 0x29ae06080f2810b 0xb744994a6d80d2 0x17a413f49338fb2) (w 0x29be256844684ff 0x1882538c4950875 0x29d62f28a738af6 0x29de2f8859512d1)) (q (w 0x13d453cc5710a11 0xcf42d3882094f7 0x29f6480859d12e6 0xd5253fc5830c4d) (w 0x1f6419f4a8180c2 0x3643ea4a83926e 0x3b402480f2950b 0x29a61b48a688093))) (q (q (w 0xd82543c95f0a39 0x5fa544c6450d06 0x10842204a8b91e6 0x2a3e2f78278951b) (w 0x2a462bf81790a31 0x2a4e09884b909bd 0x1a5a54ac4f90a31 0x29f254bc0cd0172)) (q (w 0xfcc2d84a7d947a 0xb9c25188069533 0x15e60f685789537 0x189a54ec3670871) (w 0x10342da4a9f892a 0xb044ec832e9543 0x2a9620684ee9547 0x2a9e2278451085d)))) (q (q (q (w 0x10f2418c28f1061 0x13aa554c439006e 0x9844fd4aab8296 0x1fda4fdc27504f2) (w 0x1ea3fbc34d0696 0x167431f407b896e 0x2abe09584dc955b 0xda421d4ab18972)) (q (w 0x104427640c98192 0x1dde03487769567 0x280255ac7f70ed9 0xdfc29a4a018be2) (w 0x2ae62f885a1156f 0x2aee149817704e9 0x13a24aec5f112b9 0x4b44514abd87f6))) (q (q (w 0x6bc29b4abf846a 0x166c268863e9583 0x254e2f289529587 0x2b162f58367087d) (w 0x1c3a563c1fb02f9 0xb9c313470f86ce 0x2b2e03780ee9593 0x2b360bb828f04e9)) (q (w 0x188a567c55f0385 0x161c2f2860105ca 0x2b4e164826a95a3 0x10f256ac5e712dd) (w 0x8d41964a0b9416 0x2b6612a85c295af 0x2b6e20483ff0025 0xcb256ec49b09d5))))) (q (q (q (q (w 0x2b861818adf8262 0x9aa571c4b71161 0x179c40f4ae58576 0x179c05f890c903f) (w 0x2b9e17c8aac921b 0x189213fc29104fd 0x9545694ae98bb2 0x2bb625687d295d7)) (q (w 0x9ea577c2e11061 0xd9c21d4af182ee 0x67a57ac0c515e7 0x2bde0e581c70476) (w 0xd0a57cc4230879 0x2bee11d81c3043a 0x28ba57ec133065d 0x85c2d84a2f8af6))) (q (q (w 0x2c0604c80ea95ff 0x1472581c4231589 0x4fc4194b0589f2 0x2c261828328960f) (w 0x117a54dc5e71535 0x18fa22fc4cf0c0e 0x1882585c3e507ce 0xc5c1444b0d8bb2)) (q (w 0x2c460a584ee961f 0x9a2589c3050511 0x33c1444b15857a 0x2c663008952962f) (w 0x254a58dc2ed106d 0x16ca58ec60105da 0xf9c2d64b1f87fa 0x26449343e78b6a)))) (q (q (q (w 0x2c8e0ae851a9643 0xcaa592c59f0b59 0x2c2c2d84b27826e 0x2cae1c185349653) (w 0x145a596c1310655 0x2b1c28b4b2f8bba 0x2b1e2e585dd0a3a 0x29ca581c0b31605)) (q (w 0x1372539c5e50c02 0x17bc13d4b3188c2 0xdc0774b33818a 0x4a44c24b35805e) (w 0x2cde2f6827a930b 0x17b40bb80b104f5 0x28362688a0c9673 0xcaa59dc1f902f9))) (q (q (w 0xf241b94b3d857a 0x293a59fc38d1492 0xa2a527c3a107fe 0x5c3554b418fd2) (w 0x2d0e3c88013001e 0x2d1605880c10d55 0x2ee05780bb0d55 0xa2c17d808b1159)) (q (w 0x9da5a3c28714be 0x20b25a4c17704be 0x8ec2d642398472 0x20b631382ef0b32) (w 0x2d2e0cb823b0391 0xdca5a6c4150895 0x14d221bc037086e 0x113c1cf4b4f8be2)))))) (q (q (q (q (q (w 0x17c429e4b518782 0xc5441e4b538b2a 0xe40be4b55861e 0x2d6617686f096af) (w 0x2d6e0e58215038d 0x2d7604f80a70ca5 0xa225afc47111d9 0xa940f04b618fd2)) (q (w 0x2d8e312862103fa 0x1854011865316a1 0x2d46134861704d6 0x3a2446c2c91119) (w 0x26f40b64b6580da 0x19d4290866701b6 0x7b430d4b678cf2 0x112a5b4c2c704d2))) (q (q (w 0x2dae06d828b008e 0x1f525b6c3d506f9 0xdd42264b6f8972 0x17bc066898c96e3) (w 0x2dce094832a931b 0xaac4aa4b758586 0x2de62b8850a96ef 0x2dee2088149010d)) (q (w 0x208240ec81d0891 0x178413d4b7d8b02 0x2e060bc889896ff 0x24025c1c0d90515) (w 0x2e1e2ca8b858be2 0xd0a20fc677083d 0x11c43fa4b898296 0x2e362bb86149717)))) (q (q (q (w 0x245a518c1971461 0x53c5c14b8f818a 0x25aa0a7c71302a2 0x165446a41518846) (w 0x17b41688b488e27 0x24b4474496b851e 0x245a496ca83126e 0x5142784937852a)) (q (w 0x2c7a541c40d092e 0xe0c29d4b1f8b36 0xdd448c4b838332 0x21b6155886c9233) (w 0x24825c8c06f01d1 0x16744b949218132 0x2e5603780ea9727 0x179c24a8ae912dd))) (q (q (w 0x2ba61f284f092df 0x2e5e14a806701e5 0x2e662c084090b69 0x2e6e0a4841109dd) (w 0x54a34ec34f0d39 0xd3c34d4153869e 0xd3e1a784f68d37 0x2d1221bc3c7086d)) (q (w 0x150c4b344f7818a 0x2d162a1896492cf 0x2a724fbc54313ed 0x17945174b9d8bd6) (w 0x2d2e2aa8b4a945f 0x2ce25a4c5ed1691 0x15545184b398526 0x2e7e2a189e09463))))) (q (q (q (q (w 0x296a0a8c01502a1 0x4b44fe4a5b88f6 0x293e1d68a4e93fb 0x28b24cac0c51329) (w 0x17144d04a2d8be2 0x269e2f489a69343 0x14f2416c5551059 0x2ce229cc5390ba2)) (q (w 0x15144d4453d84c2 0x28b61d38a2c9353 0x284232ac47b0ca9 0x17a453e4a1188f6) (w 0x151c2a487b094fb 0x2e860b288349673 0x2e8e231846f073d 0x2c6a45fc4f5117d))) (q (q (w 0x5c5194b1b893a 0x32c22188549467 0x22fa221c5e70946 0x277445648bf8a86) (w 0x9a4102829b0116 0x22f414581a704da 0x22b60a7818b04aa 0x22b40d381e704d1)) (q (w 0x9b2456c18b04aa 0x2ad412a88ad003a 0x62c2a288ad8352 0x26a42b1816509ea) (w 0x2e9e0b5826c974b 0x1bc2544c14f1511 0xf243134ba9893a 0xa6c14e82869757)))) (q (q (q (w 0x2396472852e853b 0x189a5d6c207040a 0x1cf2175c58305d6 0x2a143ca4baf8a92) (w 0x9741454bb18972 0x23742164bb381a6 0x19640544bb588f6 0x5ba5dbc14f0c8a)) (q (w 0x2a2c5994bb983ca 0x1fea545c0c50bde 0x2636148898d0bc2 0x11025ddc14b01e5) (w 0xe8c1d783510952 0x12fc25c87a2977b 0x132c18b8882977f 0x6540e04bc181b2))) (q (q (w 0xce40dd80f29787 0x2f1603781c88673 0xce606282910672 0x2f1e0f0822111a9) (w 0x17c11c8bc303c1 0x9845058bbd0762 0xb4416f81590bc2 0x9d413d82dd05c2)) (q (w 0x263414880c50bde 0x2ef61aa8bbc9787 0x108c50583b1178d 0x17bc17082d1177a) (w 0x5c40bb8155131a 0x14444281b3035e 0x3145e181b101de 0x190413c41b38522))))))) (q (q (q (q (q (q (w 0x6c407780510366 0x2f0c14880c50bde 0xd4402f88888363 0x9e42f08261087e) (w 0x263414880c50bde 0x6ce0d88bc302aa 0x6cc19c81bf1111 0x6c61488bc30362)) (q (w 0x6ce095812f0d9d 0x17c429f856b1261 0x3c00b86ca837f 0x13aa19cc6e50026) (w 0x36c5db46cf95d2 0x1274314493181a6 0x2ba61608616931b 0x2ef618b80d90519))) (q (q (w 0x2f0e2fd84c10c61 0x13a25e3c69306f9 0x131c41e407180e2 0x13725e4c14f0982) (w 0x236a1dbc4df076e 0x53c49d48db829e 0x261e0a789869277 0x1a322c14f0c89)) (q (w 0x53c3244007829e 0x22ae0a788aa8c93 0x192a329c14f0ca5 0x53c290464b829e) (w 0x19e60a786788a43 0x19d233dc14f0cf5 0x53c3274675829e 0x19460a786508c9f)))) (q (q (q (w 0x20f20e7c14f039d 0x53c50f483d829e 0x8de0a78236943f 0xd7a167c14f059d) (w 0x53c5a3435f829e 0x2d560a78b54968f 0x2d725a8c14f16a1 0x53c5b34b5d829e)) (q (w 0x2d9e22b84d2829f 0x2f2e290866f0325 0x19e25e6c55910fd 0x192c3604bcf8a42) (w 0x1a84119883c8d83 0x1e640b2872e97a3 0x2f565ae839e97a7 0x19aa32bc6450cad))) (q (q (w 0x1b1a5ebc16d0a42 0x1eac00b800f0026 0x160420385aa97b3 0x2f76329839e97b7) (w 0xd025efc137146d 0xbe43f741418282 0x63c18a88bc97c3 0xf1e1e38baa97c7)) (q (w 0x188c3138603094d 0x2f960b2826c9757 0xe3a5c9cb931201 0x15cc41e4be78786) (w 0xb40e14be98bee 0x55c4704beb8392 0x19c4353848291c3 0x9ac0118bd68907))))) (q (q (q (q (w 0xa445364bd784d2 0x17d4135875297db 0x2eda5f7c6170b76 0x12bc34c4bf18116) (w 0x81c2c84bf3896a 0x11fc052890a97eb 0x2fe60ff807897ef 0x227a5fdc2bb121d)) (q (w 0x30c21d4bfd88e2 0x92c39c4bff86d2 0x15ac20685aa9803 0x153429b4c038ad2) (w 0x301e2a88518980b 0x9e44fd85e111f1 0x30262f780c50092 0x15b42b581bd1581))) (q (q (w 0x15b42b58b2a837b 0x2302605c5531583 0x15ac2a985370496 0x302e605856d03b6) (w 0x303634c868f06f9 0x76c60585f10641 0x24ac3804c0b83be 0xae0158a6a981f)) (q (w 0x15a42b785e90c45 0x2f4607879094d7 0xa1a607c099018a 0x6ec0bf4c118316) (w 0x75c607827501e6 0xcc453587c50056 0x1a020ddc335066e 0x1240768279012a)))) (q (q (q (w 0xac0dd85ed181e 0xcdc1988a6b0f8a 0x62c0d5402b866a 0xe9c0158a20812b) (w 0x3042015c3b1075a 0xcc617c81bb84aa 0x1d3c60587bd1802 0x17ac28b402b8056)) (q (w 0xcde2b6856906ce 0x18cc2e684c51275 0x4d423984e09803 0xe9c1d68bd90e02) (w 0xe2c44287910762 0x2d5c1f98c03066e 0x75c28b85190b56 0xce42b685690ad6))) (q (q (w 0xe9c1d883ad049e 0x12fc26c43378ab2 0x300c1f98bd908e2 0xe9c2b585590b56) (w 0x1f242b483b1075a 0x1f142b5856f0c76 0x17142f585e50f22 0xcde3da802b066e)) (q (w 0x9dc13d8c0f1269 0x5740b2874f0522 0xce60ed8227034e 0xce23dac0b30d01) (w 0x17142ea879f0316 0xac39c85450c76 0xcde19b856f0ad6 0xe9c1d683b11441)))))) (q (q (q (q (q (w 0x1f240c58bbc8673 0xcde39c8339066e 0xcda19cc7fb1515 0x17c431d43378496) (w 0x24d63298bc6874f 0x285a545c5f50c25 0x2b044604a178cf6 0x14645ab85169583)) (q (w 0x2ef65e087c896af 0x2f1e3cf85370be2 0x1122560cac10a6d 0xe9c3e44c0381a6) (w 0x1e7c2b5856f1782 0xae19b87bd0056 0x3c219bc0b306a5 0x4a445140f180a2))) (q (q (w 0x15ac20885aa9817 0x76c0eb82510ad2 0x22943e44c0f8056 0x303c452c7ab044e) (w 0x2b02607c02b0eca 0x15b42b58c0f0be2 0x29ac3e24ac183b6 0x25ec15582c30e9e)) (q (w 0xac3b28227065e 0x154c560497b8252 0x1d92560c55514d7 0xa1a452c02b114a) (w 0x2f43804c0f91f6 0xaac09b874f04ea 0x6d4194832d117a 0x6f429b82f9030a)))) (q (q (q (w 0x2b0445285f10c86 0x15b42b5856f0f56 0x29ac0158765044e 0x31c05a8680837b) (w 0xaac16182750e02 0x190c3e282f90652 0x15ac2b785f1114e 0x6640158765044e)) (q (w 0x2d653581af036a 0x303c196811b0519 0x61405a87c9060a 0x2f1c0158765044e) (w 0x263205ac56d0ad6 0x1f1438085370b8a 0xaac15e82bb030a 0x15ac2b78329117a))) (q (q (w 0x1d94113856d0ad2 0x17c432140c78056 0x15bc17c83050f92 0x31c3a741af8ad6) (w 0x1d940d781bd016a 0x2d653585550056 0x17c43e48305109d 0x2b0429c40c78a6e)) (q (w 0x23dc3e441af8ad6 0x6bc0c281b9169e 0xac3b2856d0ad6 0x6be05a84ad14d6) (w 0x1e4407780c30f69 0x12b45a08815019e 0x6d40db879f06ea 0x6bc05a8383030a))))) (q (q (q (q (w 0x154c3cf80c714d6 0x2d425681af06ea 0xac3b2856d0ad6 0x31e4a88440816b) (w 0x1df20d7c4450519 0x7bc28541b584a6 0x4b437241b783d6 0x89c181832d049a)) (q (w 0x19ea0dcc02b0eca 0x2c220dec2ad0572 0x103c2d5456f857a 0x75c12885690ad6) (w 0x190e0dc81db0056 0x1a060c589d31129 0x223a372c6530d25 0x1d3c0678701017a))) (q (q (w 0x22f41468125026e 0x1d941138303065a 0x195c02e47b58056 0xde406d893c80bb) (w 0x9440c587b48caf 0x2d43de81db03ae 0x1ce205ac02b0342 0x19d205ac0b50372)) (q (w 0x11a430941b98cce 0x33c58047b58bee 0x1f1620a87d5085e 0x1e4424b897b0e01) (w 0x2e6c23084ad0f8a 0x1d940a4806d1066 0x75c128879f0056 0x190c2af802b03b6)))) (q (q (q (w 0x9da015c0b50f56 0x303a05ac5c50baa 0x62c1828681035e 0x76e33d86c4835f) (w 0x9a2321c4610225 0x17d430a470182ba 0x1f260ae826e8f8b 0x10b2427c4b709b1)) (q (w 0x59413448a5882a 0x24f62a985ac91ef 0x16c24a8c15d0a3d 0xac2b4856b081a) (w 0x15a601a817c8057 0x14824bdc25b050d 0x193c35b498d93ee 0x58411781ac93a7))) (q (q (w 0x59c1ae850c94d7 0x6341bc89669583 0x19d40c4864a9603 0x17dc2278612978f) (w 0x304e1ac886e9823 0x19b260ac0470ca5 0x19e260bc1930ca2 0x2ed260cc30905fe)) (q (w 0xac3d54c1b882a 0x1eae03b81128057 0x2c3a60ec02f0875 0x154c29b4b0f819e) (w 0x30860c588fe983f 0x14ba611c06f1305 0xf6441e4c258b6e 0x30a60c58bb2984f))))))))) (q (q (q (q (q (q (q (q (w 0x6fa615c189176d 0x75c0c2828516e2 0x6fe2b681df0e3e 0x12e406c87e90ef9) (w 0x77e23a8a3483af 0x15b601581d70ec9 0xa240c581bf0f79 0x12e406c8b410fd2)) (q (w 0x2dba0dfcbbd0056 0x6c43c8871f81b2 0x1d3c2b681bf0e72 0x192a0dfc02b09ae) (w 0x68c45e456d81b6 0x134c31f47398652 0x135c1d883ad0ad6 0x6fc5de8be10056))) (q (q (w 0x6fe0c886568057 0x23f21d6c0c301dd 0x118444f43b18256 0x1d3e1fa883c8ad7) (w 0x22b23b2c55b0305 0x2b5a3c8c16509ea 0x179428c47bd8272 0xbe40c288bc915b)) (q (w 0xae015879e946b 0x20d23cfc0a70c95 0x6aa5b7c1cb02ba 0x2dc61be8041008e) (w 0x112a372c6e516d9 0xf45a64bbd86f2 0x6360c683790356 0x27c61ad89f10859)))) (q (q (q (w 0x30b64b383dd0b25 0x131c22383dd1499 0x19dc3548484985f 0x30c65b684468cef) (w 0x11a4619c5f70c2d 0x30de2ba8614986b 0x26a45d9856317b9 0xb845ac4c398316)) (q (w 0x30ee1ed867096b3 0x121261ec0470351 0x17cc31846a78d4e 0x2c6c3d74c3f8c52) (w 0x17e45c64b1b8f72 0x11a4338883d0d6e 0x31062fc8614971b 0x19c63388b8d0d4d))) (q (q (w 0x201a353c3050c65 0x1d9c3b485ed05da 0x6a2621c75f0de2 0x19ac0c580951772) (w 0x1c12622c521126a 0x6aa58dc7cb1636 0x2a22623c1a91772 0x299c3b14c498042)) (q (w 0x19fa625c5610ace 0x79c0e7c2cd039e 0x19fe00b86c8859b 0x131c2fa8c1b073d) (w 0x4c33f4c4d8982 0xb0461b4c4f801e 0x2b6c007867e986f 0x154c206838c8cff))))) (q (q (q (q (w 0x314e03086ae98a3 0xa4405e82df1345 0x15ec2ac85b49347 0x1d4c539874898ab) (w 0xac43384c578ea2 0x3102338c469107a 0x22cc5444c418562 0xd12459cc490316)) (q (w 0x215437d4c4985c2 0x268a62cc60114e6 0x316e37d89a3827a 0x28c235847d17b9) (w 0x27fe00e89fe88d7 0x317600e80230359 0x317e2b385650b85 0x19d2630c55316a5))) (q (q (w 0x52c624422b8456 0xae41374c498522 0x17f41884c6382be 0x31962cc853e8623) (w 0x319e20685590719 0x532041c08300b9 0x5360b2825502be 0xa6e2fe829b0c69)) (q (w 0x15342ca84f9169d 0x1aa4343836098d3 0xd3a242c3bb090a 0xd84342868306ee) (w 0xeec24286110b86 0x11ec2348698869f 0x8ae118822a8d07 0x8c62bd85590a35)))) (q (q (q (w 0x1d72343c49d14e5 0x1740d446a99752 0x192c33a822b0406 0x319c3af4ba9956a) (w 0xadc30c4c6b8eba 0x31443b042b78bf2 0x20c0d54c518eba 0x46408a82a28107)) (q (w 0x20e55a8082822b 0x10bc21883bb1511 0x29c0b1883498db 0x31c6102867498df) (w 0x1ebc3a388130f59 0xa1c15085c298e7 0x27be4f7874c8543 0xa74143829f0211))) (q (q (w 0x174040822b04b6 0xefc49a8c450316 0x192c2158a890732 0x16ec309405d956a) (w 0x1d7a084c2870103 0x9d214fc76714e6 0x2db426c43998522 0xaac3e488b696db)) (q (w 0x20fa3e4c57b106e 0x17444bf88a7054a 0x8c428b815503ee 0x254c2bd85e50ab2) (w 0x2c1a118c02b0c02 0x10461e483f893a 0x2cea4bfc0d70896 0x15c0d54b078062)))))) (q (q (q (q (q (w 0x24606980909677 0x2dac63780ff18da 0x1054217825504d6 0x121425a8684987b) (w 0x10c455383bb187a 0x95462f8c6f085e 0x62c49a4485882a 0x364264844b0516)) (q (w 0x30f604f8255082a 0x2a142428c45956a 0x105412a8b6b18de 0x16541d34485956a) (w 0x594622883498db 0x9546378b6b090a 0x15da242ca85082a 0x2a92622c61b077a))) (q (q (w 0x31d6378875d10d2 0x17c427c85951809 0x11ec1148b8c980b 0xca408e832e971b) (w 0x1ae25c6cb8d18ef 0x54e2e1857702a6 0xd3c22580d31511 0x2a9c135847108f6)) (q (w 0x31bc4ba842f0862 0x105412a8b6b18be 0x14ce0c58532869f 0xd3a35cc4c90d05) (w 0x12145428ab5187a 0x105412a8b6b18de 0x231c10288bc869f 0xb1c2908679030e)))) (q (q (q (w 0x20d4134809f056a 0x317c5b5834f02ca 0x1054242825518de 0x3d4048434f956a) (w 0xd84344866a81eb 0x112c01e8043188e 0x4342800107b6 0x112c1bc8b708003)) (q (w 0x11ac4bf80d71772 0x19ac346809d0146 0x105434a86730cee 0x12645068c4e81af) (w 0x1d1c3a98c570912 0x45ee43618056 0x16aa242c4c30992 0x175c28b466b87d6))) (q (q (w 0x11ae04e846a8d13 0x23fc225818b1819 0x30f620a80d90992 0x3d6242825d01e9) (w 0x170a299c58b0a65 0x30143e3462f8c5e 0x30f4627c7bb0f66 0x23fc0c281890316)) (q (w 0x10bc21883bb154e 0xdf263cc4cb082a 0x3d434680031166 0x27bc00086770ce6) (w 0x132c264844b18f2 0xeec2308aa701b2 0xe20a842f0862 0x22bc2f885a3114d))))) (q (q (q (q (w 0x19ce2a6851681eb 0x1d824d7c0d3135d 0x204c403870b01ea 0x26ba07ac02b0bd2) (w 0x112a317c25d0c5e 0x840d4837d0506 0x18bc2e18653004e 0x18be26384150d3a)) (q (w 0x194c01380210351 0x2ad400140219766 0x1d4c602874a8007 0x9449a49ef8e92) (w 0x11ac62c8b1a98f7 0x313c63d842d08c2 0x6140c4818b13de 0x2ad418188ff135e))) (q (q (w 0x11ae20a80d90896 0x122427783fb0cfd 0x21840158aab0932 0x9fa33fc7470e7e) (w 0x1c8c3d787690296 0x52c499833e84ff 0x289a58dc02b0522 0x9d413c81fb0baa)) (q (w 0xb841488a3b1042 0xac13f85e918d6 0x9e42ea89a4989f 0x2b4417082910fb2) (w 0x17a43d287170eba 0xdd46274c598056 0x105406c844b0cfe 0x26426584c908d6)))) (q (q (q (w 0x313e1ac84ad0006 0x1c743b182e11635 0x204c23e8c4298d7 0x313c216846101ae) (w 0x19fc13f8c5918d6 0x2642568ab508d6 0x130c26484cb0006 0x30143df446b882a)) (q (w 0x23fc33fc1850316 0xdd41ac8c669887 0x105406c844b189f 0x290458d4c598f6e) (w 0x10b406b847d13ca 0x310c3b3829118b2 0x1edc3d689490bda 0x130c23587c30ea2))) (q (q (w 0x26455a84150992 0x10462340d78006 0x112a4a4c18908d7 0x192406d818908d6) (w 0x161c0be446b8cca 0x41c081832a8ccb 0x2a141a780d68207 0x9fe13f8752820f)) (q (w 0x19ca345c5f10d15 0xac3ec467389f2 0x78601581e08fb3 0x1b3243ec02b10f9) (w 0xac46a46cd8056 0xbbe01582ee91ab 0x23a2174c02b05d1 0xac16948e98056))))))) (q (q (q (q (q (q (w 0x234601588d085a7 0x25ca42ec02b10b9 0xac45749738056 0x8f6015823c915f) (w 0x215a007c02b001d 0xac00948578056 0x5e01580168027 0x25a23c2c02b0f09)) (q (w 0xac51349698056 0x24ce015893293cb 0x28e2513c02b14f9 0xac4964a398056) (w 0x28f60158a3c925b 0x2d8a53bc02b14ed 0xac11c4a7d8056 0x20b6015882c8473))) (q (q (w 0x28ca56dc02b15b5 0xac3894a338056 0x238601588e08e27 0x8da015c02b1725) (w 0x199c4ea822b03ca 0x25fc4a48b7104b6 0x11ac3468c7b16d6 0x41a115c025082a)) (q (w 0x96c150446b8c1a 0x2ecc4ff80a88543 0x2a1425c846a9293 0xe7c1da84e088d7) (w 0x2ad45db8653026e 0x1a2c3dd4b63804a 0x27143e1468b8f8e 0x1c8c602871a9727)))) (q (q (q (w 0x1d82621c1570e32 0x30143d34c47980a 0x23a2635c7a518b3 0x52c58d83430436) (w 0x31ac63ec63f0522 0x52c16f833e98d7 0x31ac3d787050522 0x17b445d4c6b9886)) (q (w 0x1d8c30c829104a6 0x159c3a68c5f0f66 0xbe46354c7f8ac2 0x2745d989af030a) (w 0x132c2568ab50456 0x35c63f8c510992 0xdd404c842b150a 0xd6420a80d90896))) (q (q (w 0x27ba628c34f0e3e 0x8ac6288bb3030a 0x132406b844b18fe 0x105421580d90996) (w 0x26455a834f150a 0x17e44e3422b8e3e 0x25240c48c0c938f 0x11fc23d86830cb6)) (q (w 0x36426480d70896 0x113c38f8ab5069e 0x2a1420a822b085a 0x11fc31586fe93df) (w 0x1d8c628c2530bda 0x1d3462f87b30f86 0x1054115842d13de 0x2ee2115c46b069e))))) (q (q (q (q (w 0x19744bf818d0cd2 0xd3c20a80a9176e 0x52c37c418d956a 0x24cc63e4669827a) (w 0x20a5dcc66913df 0xefc08e812300ba 0x1214146844b076a 0x2edc542841501b2)) (q (w 0x195c1a78ab513fe 0x11fc216818b1766 0x2ecc32b89ff176e 0x2ad41a784150316) (w 0x314463f405d8456 0x1d3462f87b30ec6 0x2641a7841500ba 0xd3c542871f01ae))) (q (q (w 0x6140c58c4680bb 0x1da4264839f0042 0x10bc23d80010ebe 0x10c43b1846b0ece) (w 0x2a141a7805d154e 0x18ba06bc415156a 0x1a54010868f0316 0x131c2fa8c4d0d06)) (q (w 0x2a9c23d800101ae 0x1d8c3b3842f0862 0x2ad41a78a85082a 0x26ba06bc05d08d6) (w 0x47e12e8091023e 0x105400088b31819 0x48e55a834f150a 0x1f1c37f80bd1771)))) (q (q (q (w 0x112c08f81230f52 0x17b452080d90992 0x35c256829118b6 0x2a1455384311716) (w 0x11ec230892b0342 0x35e02e8415085e 0x13aa08fc00f0d91 0x118406b874710c2)) (q (w 0xd3c20a8b8b085e 0x35e02e8a85095a 0x2a1406b84b90005 0x2a14265805d069e) (w 0x176614818c8007 0x31da06bcab51261 0x1a72091cb8d045e 0x5bc2e181a70a56))) (q (q (w 0xac41608611143e 0x1a0c34a86670246 0x2fc4046844b07b6 0x2ad41a78415176e) (w 0x11ec542844f0006 0x8bc26486708247 0xa0b7cc5d0452 0x26bc615418d9332)) (q (w 0x10b4012830311fe 0xc55a834f082a 0x62447f422b831a 0x8ac0c680030246) (w 0x634115847b02de 0x1c7c0018ab5150a 0x2b7455987aa8247 0x1bfc0bc817b027e)))))) (q (q (q (q (q (w 0x118423f82ab04fa 0x27144e182530bda 0x1d3462f87b30f52 0x12b41a784150246) (w 0x1c7c04c846b150a 0x5be18086788247 0x2a1455a812318f1 0x45b141238006)) (q (w 0x10bc21683b5013a 0x105409b847309c2 0x12d43e18ab5069e 0x48c0838a85095e) (w 0x1a12001c46b0006 0x31a20c6cab5004a 0x17422587bf06ea 0x10bc21680251262))) (q (q (w 0x1edc55a834f082a 0x2a1408384b70f96 0x176001812308d6 0x8ae3e5867f0f6d) (w 0x252421880010041 0x11bc5d186610456 0x12dc257800300ba 0x48c3e18107096a)) (q (w 0xd3c542841508d6 0x130c6064001956a 0x145d9818b0007 0xf6c0008655156a) (w 0x31c40d54021950a 0x10412d828d02c2 0x196c5b5818912fe 0x112c01080a9176e)))) (q (q (q (w 0x10bc216835d1262 0x455a834f082a 0x176186883c8043 0x112c0c583db1819) (w 0x105400280d31766 0x113c0008655156a 0x192c35c4107950a 0x2ad420a897f0247)) (q (w 0xd740108107150a 0x2ad4091422b8002 0xd740108107150a 0xc4c02e41238002) (w 0x624225828d07b6 0x8ac0b0812301b6 0x432a8ab5082a 0x48e5428021089e))) (q (q (w 0x195455a805d0ef5 0x27fc0c384c90002 0x25fc2ba85bf176e 0x2ad41a7850f0a1a) (w 0x840838a85089e 0x420a81230862 0x112c61d86588457 0x8ac01189310152)) (q (w 0x113c08381230862 0xd3c54284150042 0x860008655156a 0x2ea433a8187034d) (w 0x13f42ba89c7020f 0x41a091cab50c96 0x1862083cab50c96 0x142c08385b70596))))) (q (q (q (q (w 0x41e4bf8123056e 0x19542838c110d31 0x41c55a864b150a 0x10b4497809d0146) (w 0x420a802108fe 0x8ae23f861a8247 0x41404182050211 0xf5c1f0822b0202)) (q (w 0x192c33a81870246 0x271c0b08a85156a 0x28c08385070a02 0x1054216892f013a) (w 0x20e000802108fe 0x141c041808116d5 0x10b404e80a3020e 0x1054010847f125e))) (q (q (w 0x16fc3be40218002 0x103409f80708107 0x11c423f87a90dfe 0x8450489c50856) (w 0x454284ad082a 0x62c1ed80028043 0x140698bb30896 0x1a62001cab5082a)) (q (w 0xd6c55a84c90986 0x814261805c800b 0xa340b083db16e2 0x6244bf8b010896) (w 0x14347864b01b6 0xd6c55a835d0006 0x2a140008415085a 0x16639875c8007)))) (q (q (q (w 0x140a589711509 0x8400184610e3e 0x2b0461c4071869e 0x13d45158b0113e2) (w 0x4060008ab5082a 0x1cfc3b380f50ed1 0x84256834f00e2 0xc227810108c2)) (q (w 0x1c654284cb150a 0x27c207ac0170d5d 0x2ad420a86770106 0x1c7c03880210002) (w 0x1b0a080ca85089e 0x41600780170026 0x4040c4847d1879 0x1c455a84c911fe))) (q (q (w 0xe5428003089e 0x2a1425689a90d15 0xc3e185630002 0x654284cb0042) (w 0x23a2001c5d70c71 0x2f5421740218b3a 0x1c612a8b6b0caa 0x40638389ef0e61)) (q (w 0x2d74083c25516d5 0x48e04c89168213 0x10bc000873d052a 0x52c48a8100856f) (w 0x40600084150e62 0x2354010c0210679 0x1bc2af88770fb2 0x13ec0a587170496)))))))) (q (q (q (q (q (q (q (w 0x245c00088030202 0x26400088030202 0x1c4392434f8fea 0x2ad400084150e76) (w 0x21844ba866880e3 0x1f621dfc4b9082a 0xf861a1834505c6 0x121638b846b8496)) (q (w 0xefc091c123085d 0x52c09143bf882a 0x1c420a83bf0f5a 0x132426184ad069e) (w 0xd3c03882950972 0x130c26484b9095a 0x1ebc0a582b680e3 0x1c625c841500e2))) (q (q (w 0x48e037855f127d 0x1d7421682b786b2 0x260c48c80ee869f 0x10541a743bf80de) (w 0x12e403880010e4e 0x156c2f68a8680e3 0x17544f2434f82ee 0x17b4566827b05ba)) (q (w 0x4c08f44c782ee 0x90c3ec450f802e 0x402121c33f068a 0x425688030972) (w 0x12e455287308203 0x294376813d095a 0x1cf421781010e4a 0x1e92080c001082a)))) (q (q (q (w 0xa54496814b098e 0x55459b8718898f 0x12e4263461182b2 0x26414a84ad0c22) (w 0x21840528668898f 0x262c02f819e8c23 0x15fc30cc1cb0386 0x1c242ad87d902e6)) (q (w 0xc7412582950e92 0x15fc2ad86188c5f 0xb4c3ec86fb02e6 0x186618e824b052a) (w 0x55c38c855b0385 0x18bc052861902aa 0x12e430883450686 0x40426382950496))) (q (q (w 0x2bec47444c780e2 0x1fbc3a9461982ee 0xd0c1a282f90c32 0x156c5df87af0296) (w 0x1c8c3dc82950496 0x10bc0808071098e 0x10541df4071882a 0x31d2080c75d0132)) (q (w 0x12b40808839014a 0x1c425c80010e4e 0x176c2ce863880e3 0xbd413d82e90baa) (w 0x4060bb85ed1576 0x18fc2e885a70a31 0x18245a482a50c7a 0x72c0ca824503c2))))) (q (q (q (q (w 0x304356805f038e 0x14f40bb85ed0202 0x10ba080c55b0e16 0x8e2038c41500e2) (w 0x9d413c86cd04be 0xbd62f482e11476 0xb8451d8a3d1089 0x5c34b43bf8bd2)) (q (w 0xfec56d84c7801e 0x2aac4a184ef0912 0x169e00087310296 0xb543ec82390685) (w 0x245a121c24305ca 0xa5404c82f50c22 0x105425c85a7085e 0x8e22d3c4ad00e2))) (q (q (w 0x222c19f810f0552 0x29438282e7093a 0xa54391809904fe 0x2efc21787af0296) (w 0x420a85a70e7a 0x97c111427f80e2 0xdd422545a78baa 0x12642728373071e)) (q (w 0x5dc0ba806f101e 0x109c06c85a704f6 0x17a43ae84ad082a 0x9e2272c0010e4e) (w 0x245a308c5e90b4e 0x264000872709ca 0x1aa443484ea89cb 0x1cfc30cc0a50de2)))) (q (q (q (w 0x10bc3ae84ad09ca 0x12e40388769082a 0x186421744e584fe 0x12e43ae84e51072) (w 0x420a807104fe 0x17144154071895a 0x42620a810884ff 0x1eda272c2bd0c35)) (q (w 0x16ec134434f869e 0x18be2ca88d08c33 0x266433089af0151 0xa3232bc39f0606) (w 0x1964023864f0602 0x1a6a054c0a9176e 0xc0427e852b0cf6 0x2344d78bb30b86))) (q (q (w 0xb0c498844b0152 0x114c6088c3515d2 0x112a046c4c90cae 0x36447f89af182a) (w 0x1324261839f0606 0x9455a80710153 0x114e3fa8415085a 0x13f660d85bb0ef9)) (q (w 0xd6c1ac8099069e 0x1cea1a7c415085a 0x4229834f09fa 0x2321a7c7f500e2) (w 0x10b40128265156a 0x1c44ed87f5082a 0x1cea229c07109fa 0x41a784530526)))))) (q (q (q (q (q (w 0x3c00980f4869f 0x9a42838bd681eb 0x95427282bd16d2 0x10b4217809f020e) (w 0x2ad4000808d082a 0x1054217842d004a 0x1c427e807113b6 0x2f5c0f28328811b)) (q (w 0x14ac0c9445384d2 0xab415c867889fb 0x23439587508caf 0x1bb2046c071069e) (w 0x4fc48b434f8586 0x186630c86168cb7 0x10b41ad80250151 0x2ad420a8071085e))) (q (q (w 0x156c2bd851a8cc3 0x5640aa827a8cd3 0x17a42d3827a8ce3 0xaac3e745a782ee) (w 0x21e437689530cff 0x1cf439887330c02 0xa4c2d346838002 0x184433f86fa8b4f)) (q (w 0x18042d387a510f2 0x9ea2d3c2930646 0x169c3dc8177036a 0x17a425686830526) (w 0x12e4330842f0132 0x6d60468071082a 0x10543a4835b0151 0x10b40128ab50e56)))) (q (q (q (w 0x105403881b5085e 0x1ffc2e8881a8b4f 0x179427d860d06c2 0xd6404680010e4a) (w 0x12e420a81b5085a 0x1a1c37643618b4e 0x1c02330c0010e62 0x19844a986690556)) (q (w 0x169c1b08255014a 0xd6404686010972 0x23620a842f085a 0x1c4046872b0ea5) (w 0x157c5504071836a 0x27f41608678811b 0x6d623d831f0656 0x96c0da885f0f59))) (q (q (w 0x4ec18186df0efa 0xd86230812510d2 0x121637c82930909 0x7220dac12d0369) (w 0x1b7c035824d0abe 0x1df40c2825b036a 0x12143ae830311fe 0x1be41b0885f0f5a)) (q (w 0x1cc41498ab508c2 0x15740e341b58002 0xd743d2806f02ee 0x2a40c280a30862) (w 0x11fc23e800511fe 0x10543988293036a 0x12e403884610002 0x12b44074005956a))))) (q (q (q (q (w 0x203c00240a988c2 0x160388461095a 0x6d600284b90e8d 0x36422583751845) (w 0x43928361882a 0x172002c005036a 0x1fbc4938313058e 0x113c02ec39f0212)) (q (w 0x1c4238877108f6 0x9140f041b5800a 0x157c0e284858476 0x6d626481b48b4f) (w 0x21a4330c2950485 0x1c5c37c877d0eba 0x1a62341c2550f5a 0x3fc048864b0992))) (q (q (w 0x20d41358431004e 0x95434180a508fa 0x2ad425c8731020e 0x113c0008415036a) (w 0x5b20dac00500e2 0x4fc378447d8cc6 0x132402e46838296 0x1c423d8ab5089e)) (q (w 0x13f42e1405d800a 0x42432485ff0cda 0xeec21880a7013e 0xa2c2258313061a) (w 0x132406c87ef0cee 0x1c4227800100ba 0x105408381b509ae 0x1760028ab504aa)))) (q (q (q (w 0x198c2e1850102d9 0x24432986450bfe 0x9c15980ff058a 0x11fc41a826b0862) (w 0x95455a805d014a 0x420a8005020e 0x1cf2002c071089e 0x12e43d7800106c2)) (q (w 0x134a002ca85000a 0x1764d2890107da 0x2012038c4911371 0x86c45740918b16) (w 0x2f6c31185b501ff 0x6d62f48581080e 0x22bc242859d0b61 0x188431183c305b2))) (q (q (w 0x86e2f486010b02 0x13266308a35170d 0x216222ac5f708a9 0x157c2d944fd844e) (w 0x5a41344501881a 0x4c26345ff8572 0x188e1048192898f 0x25ac2ae82390395)) (q (w 0x17c0e0467782ee 0x1d940e44687832a 0x156c2d641c18382 0x1642345c7490ffe) (w 0x5dc58245918422 0x165e080048d1f 0xca234ec1ed04d1 0x29f2354c63317ea))))))) (q (q (q (q (q (q (w 0x179434446b99462 0x1b3653a855b0af6 0x196a3b2c13f1729 0x1bfc3d4865b817a) (w 0x1584309847f08e2 0x159c3a680010e6e 0x26457847ab800a 0x1fd650484310f66)) (q (w 0xd6425c81230f51 0x1eac3e185e90fea 0x94c3a680010e6e 0x142b285670b86) (w 0x17b43d947ab882a 0x1d923faca090fea 0x11c437f87a9017a 0x159c2b0861308fe))) (q (q (w 0x1d3414987aa900b 0x1eae00280010e6e 0x1f0c3d985e90d1d 0x24d42ab880506ba) (w 0x1fd429783590f76 0x170c1298283088e 0x1f5406780d301b6 0x158c1ce8567082a)) (q (w 0x1eac14987790aca 0x400287370e9a 0x159c20a8ad88003 0x600080050aca) (w 0x14da002c1731131 0x157c5ad42838b32 0x1a3e25c889e873b 0x8612580210c7d)))) (q (q (q (w 0x8ec3a6c59f0b61 0x14623bcc8af0c3e 0x252a3d5c57b0ab6 0x161c0f047f585da) (w 0x201644c81e08b0f 0x1bc611855f1099 0xfa41d284d49057 0x308c20684e706e6)) (q (w 0x12641b9484d8246 0xdca426c123109a 0x201210dc1230436 0x8544578b4912b6) (w 0x15741b9c1c70396 0x1aba402c17700de 0x9d242cc06700be 0x88a42fc0bd05d2))) (q (q (w 0x175413a82d905c2 0x11cc558422384f6 0xdca43cc7a510ef 0x24d21b9c17710d6) (w 0x5c40f04899808e 0x227e13c827504be 0x15d45e448b385d2 0x1de61ff8778922b)) (q (w 0x308c0a5840d10f9 0x17c1ab49198246 0x156c1b987ab00ce 0x2cd24a1c1770a7a) (w 0x17c445349498012 0xd9428d45a18b42 0x12b44ae494b8afa 0x25c61c0801292d7))))) (q (q (q (q (w 0xbbc242859d0d15 0x1a2e306870905b6 0x25fe24484990a1d 0xe124f2c375088d) (w 0x27be1c9839707c6 0x21d24f8c58b0a71 0x174428e4875804e 0x141c2724a098b8a)) (q (w 0x11c415e8b5f04d2 0xf6c44c4a3584aa 0x105422587d50516 0x2fcc5b688149133) (w 0x290610a819e902b 0x2a1e23d84691079 0x13624e9c9d30aed 0x5142354aa19862))) (q (q (w 0x4f41698344954f 0x5540ab81c29567 0x11ae09e846a959b 0xde61bc837717b9) (w 0x27c20c8c191179d 0xae40b649f186ea 0x2c4a0b6c26b04da 0x160c0f04ad984aa)) (q (w 0x5be17d816e95b7 0x179453a85d70f55 0xbbc2428b2495d3 0x102451942db85b6) (w 0x1e04366860307fe 0x2fea3c0ca7515d2 0x7ac0e74af184aa 0x2bee052870483d7)))) (q (q (q (w 0x1eaa038c4a500e1 0x58c0a644a582aa 0x2c1606d8bbc829b 0x1f62589c1650a15) (w 0xfb44d24ad195a2 0x1b424d2c6010c76 0x14e2368c26f10da 0x160c3ec486d8b2e)) (q (w 0x2cde5c38821166b 0x16aa5a4c5970b65 0x2f845c34b5b8b2e 0x2db610a853896c7) (w 0x179428b86650a39 0x2e1c59a85ac8ccb 0x14ea5c6ca770b2a 0x2d743494b9580a2))) (q (q (w 0x2e8e20a842f1542 0x28e41b283e71465 0xf9e28c85170c06 0x2ea639885490f49) (w 0x1c64478c5e511e1 0x5540ad87070a92 0x8e40e44bb78a82 0x175c1f34bb990d6)) (q (w 0x15ec2f28953145e 0x2ebe5d787b887cf 0x15045db83e7171a 0x16b42bd87b8977b) (w 0x25cc39e85990a92 0x15045db8a39171a 0x168c5c24bc985aa 0x2ef65e48bbc970b)))))) (q (q (q (q (q (w 0x2e340a5871f0f5d 0xa541258acd068a 0x1bc4354acd8a82 0x8e44708bc490d7) (w 0x21ac56682e505aa 0x23862a08bbd052a 0xb544b98a39108d 0x150459c857b12a6)) (q (w 0x1e9a423c6010e36 0xa54121814b0e3e 0x1f0438d88470e6a 0x211e00087f911c2) (w 0x21aa470c3dd18f5 0x1143724acd852a 0x1f5426c808b0146 0x12dc20a842f1172))) (q (q (w 0x2efc54246e588e6 0x1c1c1f38732977b 0x2eac1e185b4978b 0x2eae2f2857b106e) (w 0x52c5d588790df5 0x109c125888b068a 0x2f1414a80010a82 0x151c2a180010a82)) (q (w 0x20ba43cc8470002 0x20be1558255121e 0x243e5dc82210b59 0x8e403789730af6) (w 0xb5437686eb0df6 0x15ec3d24bab85ce 0x2ee411085010b5a 0x21ac3834bb980de)))) (q (q (q (w 0x21e4173882e978b 0x20be42380010a8e 0x212639988490e79 0x21245dc84151195) (w 0x150c2a385411472 0x2f1416a89730002 0x21e43fc882f1756 0x42a185470a82)) (q (w 0x8e4487482f908e 0x20e43ff806f12e6 0x183441787090e4a 0x150443c82e105aa) (w 0x211c00085430a8e 0x11842eb88c48473 0x17942bd883712a6 0x20be2a98b8c8fff))) (q (q (w 0x25cc17287d91709 0xf9e2ac83e69073 0x31521dfc28f077d 0xf9c3d24847881a) (w 0x21e623087c89093 0x23162d6859912e5 0x26e2487ca2f1471 0x254c2d686030b2e)) (q (w 0x145c0fb81f1078e 0x15ec27c851916ae 0x151c3af87610bca 0xf1e2a081a10a92) (w 0x1cfa436c37f10d9 0x8e43fc876916c6 0x1c2c16d8070970b 0x1c446486f080e3))))) (q (q (q (q (w 0xa7c2bd895308c2 0x2e143b085430ebe 0x1cfc2a0860d082a 0x1da430083c70e4e) (w 0x1c611c80010ff2 0x1f7214fc3650b09 0x14e42d48857086e 0x1ab41c1819900c6)) (q (w 0x2d2c44f80c10162 0x17a4385880300de 0xff45a440638e4e 0x101c2c085b485b7) (w 0x181424282db1372 0x18a1e3c70b0c06 0x15242a1876109f6 0x8e400080710a82))) (q (q (w 0x1404372875c80c7 0x22bc5ac85990476 0x1c4385875500c6 0x150c3b085490e4e) (w 0x2a12031c2390002 0x16164ae8407895a 0x1d841e380630ed2 0x15042a485430e4e)) (q (w 0x16aa031c2390002 0x7844dc859907fa 0x1c2c4a98a2f0c06 0xe1c5b643c78af6) (w 0x22bc2cc85ab0b5a 0x2e0428b8365078e 0x1c2c2a3876109f2 0xf1e2bd85e90a82)))) (q (q (q (w 0x16d44e8838b0b4d 0x22bc16c823b0b5a 0x19a428c85d712a6 0x15ec1e3872702ee) (w 0x150438580630ebe 0x1c42f482390002 0x16542cb89be80c7 0x8e62cb8ab680e3)) (q (w 0x27821c5c2150b59 0x167c2d543c78a8a 0x886110838a8b4f 0xe2e5ab81f10a31) (w 0x16a630184910c51 0x2a52372c18513e1 0xfd426f47dd8a9a 0x2326290865690af))) (q (q (w 0x30622c3c6050b0d 0x175c5ab49d18d2a 0x53413449e18c42 0x18942c3862693e3) (w 0x9a2177c49d05de 0xcc1e5458782be 0xf2e1e78bf88067 0x252a05dc0bf0175)) (q (w 0x154c436494b8ab2 0x196e149865a90db 0x1eaa17ac28f05e9 0x56c25247ab8bca) (w 0x8e62a98238894b 0x2a22455c34d1155 0xa4c5c74a858692 0x2562a380949513)))))))))) (q (q (q (q (q (w 0x19da49ac34b1269 0xa4c4024677851e 0x22ce33888b2900b 0x250a235c29508d5) (w 0x28ec44f49438526 0xbbe2f282ee913f 0x1a1254ac549034d 0xd2c60643498692)) (q (w 0x8614780208d0b 0x2eb21bcc34b06f1 0x27ac46d4ab7831e 0x406149810091b7) (w 0x2262308c2930c21 0xbb442048998fee 0x178421e4b498bd2 0x32c2f484a304f2))) (q (q (w 0x17942524b6d85da 0x250e2f28942894b 0x1a2a5c2c2c917ed 0x250c080468b85da) (w 0xbd617a86108203 0x1894313860515b5 0xd6434486288c23 0x156440b468988c2)) (q (w 0x2b6e0308394902f 0x86e10d89490245 0xe3a07fc0ff0b55 0x251221bc0f3086e) (w 0x19ac1c2494589a2 0x15744c1840d0af6 0x48c4a4884c8cd7 0xa4c402821a909b)))) (q (q (q (w 0x20162c589a88437 0x129c10b84570c7d 0x15ec2ac81b50b5a 0x22bc2ce8b1d14ea) (w 0x1d4a0dac60112a6 0x29437e44a795f6 0x5c08f49838e96 0x47e26884cf0f0a)) (q (w 0x227a57dc3050c6d 0x86c426489f915e 0x1f7e3ef81128437 0x2ce439985430e69) (w 0x21bc344842e909b 0x1a260008541082a 0x2e3e39885470f4d 0x2eae39e85470f81))) (q (q (w 0x2e8c23784630d09 0x118e20a8449008a 0x442686010b09 0x303c37286368b0b) (w 0x2eba5d1c4b71172 0x161600085850ff2 0x26fc2d484a710dd 0x145c1ac8239053e)) (q (w 0x42a08b5703ee 0x17942bd87dd09f2 0x30fc1ee88da975b 0x18c20a84b71172) (w 0x2f6246dc6290be6 0x13e42f28239053e 0x180c11c89be853f 0x11842164bb98b9e))))) (q (q (q (q (w 0x15ec2f28629178b 0x6741c385ae9793 0x166414185350336 0x2f242e7860503c2) (w 0xd6414b8b8104e2 0x105427c87dd0a2e 0x2edc03183230a82 0x16142bd85e50002)) (q (w 0x6762928afa8337 0x1034457859d0b55 0x15ec30081b512a6 0x2f244708688836b) (w 0x34c17686370be6 0x179437e83051046 0x22e4022807b0af6 0x105403184b70892))) (q (q (w 0x12dc45c807b833a 0x18c55a8001082a 0x211c07f87fe833b 0x2eac0ce8b8f081a) (w 0x15ec0cd8297036a 0x150420a84270b0a 0x45db80630646 0x12b44f28b4e81ff)) (q (w 0x6761828ba28337 0x15041c589891759 0x13e42bd85e50002 0x173c5e443878b0a) (w 0x10545ab838703ee 0x13e428b83590fba 0x15042c2857b0bca 0x173c14143878002)))) (q (w 0x22bc230822114ea 0x145c1ac87ff085a 0xe1c2bd85e509f2 0x45db8541082a) (w 0x2218b0a 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,6980034645),(1,1148553160883462366),(2,9335097462319832473769),(3,1805979735667294212),(4,1237125),(7,119860593524869),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(16,77077212224100530763669666),(20,515044718053547161499015979150),(21,77078356160925530878091426),(25,108313439338637),(36,101165808386183),(46,9408979023552560447678),(49,139094060081216),(50,7674638256169058181253),(56,1076487319165960318),(58,66498484090639526938181777),(61,23112559537721457874867325670934747951667347996737),(64,68726725247027),(65,6644490305),(66,126458804101254),(70,129757473013929),(72,1076417492459233350),(74,56628070391816),(75,7748447747163028619411),(84,15100272733),(90,1112492474403037348),(93,86321663098964),(99,4949452701291341344343972727504932),(100,120960574529669),(107,3209967671400791711748),(120,101166278246535),(122,1135026966690889852),(125,66498963579883003948712076),(127,1139512421825306709),(128,77077470609123051402764352),(129,418870503634346005),(130,1035947774888738918),(131,47834259169287),(132,15089828512195668254741),(138,4501275802401721557015),(143,9408852910117267865652),(145,15101100201),(160,7121298999746992775313),(166,2576128482901506729126833940480006),(167,144296340689158281091032394228289358675972),(168,959367887847751827),(169,302090316577803481804960055340),(182,722987208486467894123423760388),(183,1819512527936544812),(190,810742502202318980),(191,1026915284316102788),(192,1026919682362613892),(193,1026919682631049348),(198,32040223973969267557703701),(200,2150190453584585906418744278794244),(201,10847144907794660253702),(205,631421359682140716609382834258),(206,70126220505421030774947905),(207,126455515504774),(215,4685941425714160476201),(216,1008923427472842921),(217,85771571437601),(218,77078356097894928780533922),(219,468429893160902701),(220,1319612968828518444),(221,56629010014249),(222,15089914069593136472110),(223,57181517570055),(224,455616342612931225477283119236),(231,307041168638452088749129302044),(235,6510272577),(236,1135011022027219100),(237,1652879341253935148),(239,563003284902903825),(240,102266259734690),(245,307041168638452088749129244700),(261,3355828239),(263,120960574922900),(269,626466576952110150419433726114),(272,9335092925178388865109),(273,631425893596645573748608762004),(277,563009332753956893),(280,1148557008570138820),(283,32038895664264827462058000),(284,135255434215631),(286,58337681387915715420618897),(289,77078355922229801415622816),(314,846777897163456660),(319,1112492474403037332),(321,9076843046387410395302),(333,69825297096763),(334,4094124070),(335,626472017376638426417471373408),(336,53881573171238),(347,15100878917),(358,307041168638452088749330645020),(359,307041168527758110209454997532),(361,869298643609600157),(365,127558852665520),(372,851279847053607069),(373,139102986346669),(375,9335083949318437355677),(378,77078356052836390437986452),(382,68723839295520),(392,8523595835),(399,14942340133497879494722),(408,105010273099817),(411,7859209280796557885572),(412,68916630976866352192962728),(419,80273342496835),(420,32040223973969267557703684),(423,6198808639032118452264),(424,887298196832829572),(425,896305396087570564),(426,950348591616016516),(427,124804368744580),(431,3099395315889445421062),(432,123706400235605),(441,76473118411300978417803400),(444,262474421489161483201370275844),(445,1468220762757849094),(446,1468229558850871302),(450,126457663250566),(451,76473081297127649472864341),(460,869298094323564692),(462,828758550046343304),(463,15053020595190753755202),(465,923326993851793540),(467,1148555359906750654),(468,932334193106534532),(470,959367885767114885),(471,986377388634980484),(472,53332622876701),(473,119860593524899),(475,53332622811168),(479,1148557006153883817),(483,486445391383175204),(485,130302598054029),(496,77076142272404161106804893),(499,1139536612759666850),(514,123709823754400),(515,14965989461),(527,2150158273189152981948456065581074),(539,68916926115772029073621128),(541,120960574849172),(545,139102516584605),(553,16616688747296235092697038377055305734),(554,4612109407376003186714),(559,9408852908469007302810),(561,17614339990118488374599720963888660533),(565,1148524019194282141),(574,14315123785353289572356),(577,2150173130585465956269840052797468),(578,102266461036706),(592,117111746961556),(594,139103590228131),(595,9371756723147742289941),(611,981897982156013608),(612,1148557008704159797),(626,563009333223759925),(635,99515802632276),(638,105015239254048),(639,4501496501875354517541),(640,130856984641705),(647,981897982156111924),(653,1062977070777794724),(656,1823994134176776196),(665,1076417492458979369),(668,1071984270166769830),(670,125906229469331),(692,810742502202318997),(693,121502545199169),(694,14647106643978392584196),(695,572025876515299376),(699,1639370194458083372),(700,37480722203628425615786021),(706,1139536061325303893),(707,270245118056177705),(708,1135037413527748780),(712,1648378493358686271),(713,1648386740299874350),(720,1148557008704356559),(723,1062977069368598703),(724,9335151509363181977757),(742,69827377741886),(767,454899300049502253),(772,1148555905367113890),(773,74357940935341590908985522),(776,9335151500565008466082),(780,563000534983155748),(785,10847144917140509089798),(787,139104060407996),(789,1098984424098644125),(791,77078319204407881947021516),(799,140203706269886),(800,99517816037510),(801,6936696433976766726237),(802,1751936540138848260),(803,76168082578372321199407124),(804,1769950938648330244),(805,1787965337157812228),(806,869298094524981415),(807,1751958533056086060),(808,1769972931565568044),(809,1842008532686258180),(810,563007134804648013),(811,14905446628856040955950),(813,123707206213789),(815,3318037),(816,9408978994411810865312),(818,626467786025566774630070681732),(819,3252517),(820,1139536612960837796),(821,76473044624347222762389638),(824,1098979476296196244),(825,1099008066954502340),(826,1783483730447679532),(827,8449478080004202184840),(828,1819512527466643500),(829,1842030525603495980),(830,3984965149810598518789),(831,12684107805),(832,4685941425713019625513),(833,123705863176220),(834,32040297760945562395926534),(835,6789194548878142374023),(836,626471413061293541944122318868),(837,77078355904207155763118132),(839,53332488675393),(840,3318087),(842,14942340130748496445506),(843,756685010740740136),(844,14610298737421724516418),(845,224307217989731),(846,490925348289396781),(847,3318097),(848,32039854998555396720312336),(849,80273342496875),(850,1026900988382969956),(851,69827176546369),(852,906210496653136089734894305340),(853,954843394345042004),(854,864771401797632064),(855,1134987379439861884),(856,1143994578694602878),(857,80273342496854),(860,42041906578239129724979135560518279330),(864,1652857348336697348),(865,1035908187637710950),(867,1008886589873487968),(868,810728206269186100),(869,657604719426961424),(870,1139536614571671721),(871,123709823770784),(872,626464154635858883737326747668),(876,9408979012006949699732),(882,1044962114592628775),(889,15503990919),(896,90713736257586),(903,8449568142649491169340),(905,77078319204407881946759340),(911,6510272597),(917,5839003701),(924,2398355985748044619813),(928,3984965149812410720297),(934,1062963875161702575),(935,17614238560735380151424580822902341649),(939,3837377668281373466665),(946,1013402835428229268),(949,9335065928322052685958),(951,125908377272456),(953,125909182619784),(954,604183654732200676539210301577),(955,15369773189),(956,626465670110148971608518500514),(957,5838979122),(958,5839003698),(960,626466879183601087271725768860),(962,1148541615004549255),(968,32040371606481295229919270),(975,119989023840511190087385094),(981,1139536614974103716),(986,68726725238869),(990,436884902143926289),(994,69827377856572),(996,9335083946571133788180),(998,4362567712),(999,4362567709),(1000,463924093772251215),(1001,8523849822),(1002,51682885672982),(1003,563009333223923780),(1004,1148524020670759074),(1005,69825297276990),(1006,1099008066954502308),(1007,544753163818933820264635596944),(1008,8523849825),(1009,140203706269907),(1010,8254898198),(1011,69825297104918),(1012,51682885394454),(1013,1139540462862508180),(1014,4161183766),(1015,5838979125),(1016,1148557009576886492),(1017,1148557009039884501),(1018,1139511872942538909),(1019,712771),(1020,8523538517),(1021,117112082702469),(1022,126456656355462),(1023,9335097462317281615954),(1024,1067469668241670228),(1025,101716972797992),(1026,131398552559657),(1027,1148557009576755388),(1028,120960574963893),(1029,66498004196050638557839424),(1030,13540387581146570522690),(1031,15101313244),(1032,1148557007965880501),(1033,1148557007965921461),(1034,539061437393782748522743209248337298997254),(1035,1139544861513105604),(1036,9335151507164830122197),(1037,9003074083391570215081),(1038,572017632124526614),(1039,139102516822221),(1040,1148557009576886460),(1041,69827176415297),(1042,1026943867390058592),(1043,127558449938568),(1044,81919253839900),(1045,1013411082570858631),(1046,76473265994280557752893597),(1047,1148557008704118946),(1048,869298094323605664),(1049,15101296800),(1050,3557064724),(1051,139103590645948),(1052,9408979015304142626978),(1053,1143996227424780340),(1054,262470492037476332793191841836),(1055,16980385949),(1056,9002857885867424587923),(1057,9002970478057333629075),(1058,869299194305118377),(1059,139103590686896),(1060,76472823101268410227261536),(1061,1139548159443738805),(1062,126459139391593),(1063,572010485164728400),(1064,9335178535360200933549),(1065,8523538485),(1066,1139548159443640477),(1067,436900846203306001),(1068,1135000024628928636),(1069,1139527817807241364),(1070,105015844151461),(1071,6789217066326187851933),(1072,810736450055700532),(1073,954851638131720256),(1074,88517129191488),(1075,8560158546095726952584),(1076,88521222914112),(1077,127555698237603),(1078,15503843494),(1079,47834460618772),(1080,69825498669118),(1081,1139541563179573456),(1082,3136216737647807332357),(1083,53332153114653),(1084,9335083933370082041876),(1085,1071984268623323333),(1086,1013424278723928224),(1087,1044961022799683748),(1088,1139538263033618601),(1089,572008835561537558),(1090,106115020071048),(1091,1071957877995151496),(1092,869295894495019144),(1093,1139516820946288797),(1094,563017030140600349),(1095,87970997764241),(1096,69827377725500),(1097,4362567728),(1098,69823350849574),(1099,101164196749333),(1100,30830818516475327010717700),(1101,127557644689544),(1102,53332153090118),(1103,626471411142615977805137330324),(1104,274854729019115366590001463342),(1105,69823350833184),(1106,50583374045252),(1107,1148557009711120606),(1108,1071984268623077543),(1109,32039670540121858879045636),(1110,9335115478367811158180),(1111,1139514621721690274),(1112,69827377741889),(1113,73751264213558706180432020),(1114,4026966052),(1115,9335115476717939490980),(1116,572010484829143110),(1117,9002839869819446263869),(1118,4161183782),(1119,463926291520200745),(1120,95668787273862),(1121,109413085282471),(1122,626468995062089370050976153762),(1123,3837377660034230853670),(1124,2150098845719558045365482201071620),(1125,436895898602479645),(1126,11208220725),(1127,130857454665901),(1128,9298230997419579539660),(1129,114905475416096),(1130,9298230997419579277484),(1131,69825498677280),(1132,10133946406),(1133,344406301565054581862337910511582480867372),(1134,563017029805252677),(1135,81919790981188),(1137,7121298999747529801761),(1138,495453140528119846),(1139,563009333223923732),(1140,869298644079460514),(1141,68725651431484),(1142,563000536661000252),(1143,105565935485101),(1144,1139538264443338916),(1145,9002839869819446468756),(1146,69825297129494),(1147,454896551270432809),(1148,117112082825397),(1149,69825297104947),(1150,436900846605959197),(1151,5839003686),(1152,1148557009711120574),(1153,3557081110),(1154,47833453740054),(1155,47833453846550),(1156,68725651243059),(1157,563000534983155732),(1158,139102516822173),(1159,9335083931727190958242),(1160,562996686222671901),(1161,4362510374),(1162,172884213794315999365151217887529065201710),(1163,101166412464276),(1164,15101075625),(1165,292766963879641105),(1166,67626274054214),(1167,53332488675360),(1168,120960573808661),(1169,69827176357953),(1170,486445941139071012),(1171,4026966036),(1172,130857454641328),(1173,562997787881611284),(1174,9408708773487171616928),(1175,562996688168656916),(1176,26296571781038489540403204),(1177,631407757753825344061393076372),(1178,3763487110841554223108),(1179,106114214789268),(1180,73752887558569537844977832),(1181,314470321470415540720478142508),(1182,130857723289776),(1183,127558449922184),(1184,8523849815),(1185,139103590326441),(1186,140202833731744),(1187,9076870067985174544455),(1188,13221953669),(1189,15369609380),(1190,7121298997547902492832),(1191,572025877857533981),(1192,9003074083391570214949),(1193,139105000005820),(1194,69823350931488),(1195,628931877564583127918799339680),(1196,9408911461310067622054),(1197,1022420481855627428),(1198,140204511650014),(1199,1022418282630906004),(1200,9408911461862038323366),(1201,8449437547608159715461),(1202,495453140528439334),(1203,56631627399206),(1204,9408947493955041632418),(1205,140204511649887),(1206,127008694124680),(1207,1139534415078588564),(1208,119860459266183),(1209,1139516821281816738),(1210,562996688168853533),(1211,9002970490149545255045),(1212,69827377872958),(1213,4161232934),(1214,69827377684545),(1215,9335065932723052249140),(1216,125355601207437),(1217,8486313007608073199637),(1218,69823350874141),(1219,17282012711237326575327518455906025508),(1221,1148547662855143593),(1222,122407539720160235898421252),(1223,810733703222796349),(1224,140202833838287),(1225,7859263343234412232836),(1226,8117526758669507674244),(1227,887268507200036962),(1228,8389140509),(1229,4362510365),(1230,77077544427623443785392290),(1231,9003002017000365129797),(1232,76473671809121789301661864),(1233,8412706195644597207197),(1234,1148557009710866622),(1235,76472970796818191319736488),(1236,60480052568105),(1237,53332421550112),(1238,490942942623146004),(1239,5838979091),(1240,1139544860908814523),(1241,1026918033095172228),(1242,468430992873930793),(1243,9003002017000365400221),(1244,981897982156210240),(1245,8523227183),(1246,27490542338055),(1247,1144034165945630846),(1248,563003285440167968),(1249,16912310332),(1250,8389484636),(1251,68726054076475),(1252,68725651243067),(1253,68725651234845),(1254,58830852235300),(1255,69825296998447),(1256,2576128490155799620174094575067180),(1257,32947139744644019507281964),(1258,3288719382),(1259,27491079413798),(1260,68725651152941),(1261,68725651284027),(1262,468430992672219143),(1263,3837386693622905561120),(1264,5132053815798227560791400915501224),(1265,3837386691975785865248),(1267,1148545463832150192),(1268,486445941273698372),(1269,8523702366),(1270,69825297104955),(1271,1044961570541600902),(1272,21103644531929747772438322035992707078),(1273,140203236507838),(1274,134702322122836),(1275,56631627014151),(1276,572025876515348512),(1277,73751743860435318383739014),(1278,4362461201),(1279,468396903785209861),(1280,1148555359436914878),(1281,1468220762757849127),(1282,4362469408),(1283,1144030860094988372),(1284,1112516666678870180),(1285,623995532539951397781544075412),(1286,1148557009711014095),(1287,140204712566957),(1288,68725181653069),(1289,269902968788186869195566759980),(1290,269902968788186869195566759997),(1291,33551602663459632861003820),(1292,12064648055249806393410),(1293,563003286044188704),(1294,1148553160413692070),(1295,14905446628855839596585),(1296,119860593524822),(1297,9408947493957323702462),(1298,50583642480708),(1299,77078356160925530475372706),(1300,468430992873914404),(1301,56631627472937),(1302,1148544912331382946),(1303,139103590383803),(1304,1108012515215138985),(1305,981897982156251301),(1306,4612140935321771057205),(1307,563003286043754525),(1308,106115355779234),(1309,1098981675520925859),(1310,9408978994413287415970),(1311,9261364504478491115668),(1312,126455716831366),(1313,562985691710226461),(1314,3984965149814424215629),(1315,74357498236005667501834374),(1316,127557309087877),(1317,9002970490152766840979),(1318,69827377872990),(1319,9408974512256620175567),(1320,140204712829133),(1321,604181540181999570305777287332),(1322,4021840609817492029444),(1323,269901155104287026273338302525),(1324,1026906485336866881),(1325,68726255427661),(1326,56629009989679),(1327,56629211316271),(1328,56628204453895),(1329,130300517253180),(1330,1148553160413692102),(1331,563017030878896181),(1332,959375034069352613),(1333,3837377666631099293704),(1334,101167217770629),(1335,122601385640006),(1336,1139534415078654100),(1337,140204712960220),(1338,139105000005852),(1339,1148544911525945506),(1340,1067410293070250052),(1341,1067410293204492356),(1342,76473782561661418252648610),(1343,139102986404013),(1344,950348591616041092),(1345,123709353894045),(1346,3689691126247949647876),(1347,2535563671855448907461402672087084),(1348,117110136447136),(1349,69827377856604),(1350,9003002020299101733012),(1351,7859159753297432559764),(1352,9003056068993060610221),(1353,53332153073729),(1354,454889953395261476),(1355,7859128219301800099880),(1356,130857722839121),(1357,1148557007496159389),(1358,1099004217925476562),(1359,1139540463198052540),(1360,807167736801559851526183862278),(1361,563000535318634528),(1362,15101313184),(1363,77077322904561673680732317),(1364,1098999269653364869),(1365,123709958095041),(1366,140202632265903),(1367,53332622934045),(1368,53332488675357),(1369,7121271971552024608925),(1370,67),(1371,57181517258799),(1372,1148545463832297679),(1373,1031427680908943508),(1374,1013431976714690720),(1375,69823350775825),(1376,3837377684775725506565),(1377,140202833731774),(1378,125908377288852),(1379,70126147096801536703266948),(1380,1139540462862344349),(1381,101166412382356),(1382,127556302217379),(1383,828759099802173604),(1384,9408979014204631015586),(1385,562979093835128852),(1386,1139534415078768788),(1387,292768063391268881),(1388,69823350874134),(1389,127557309087879),(1390,1013431975707672733),(1391,53330676531248),(1392,6510092336),(1393,572025878663061569),(1394,292763116192899092),(1395,140202632142911),(1396,1139536614571450532),(1397,68723033743380),(1398,14966317181),(1399,1139516820744904864),(1400,46733606690845),(1401,125908847075476),(1402,125908847075509),(1403,70126183868677649702387846),(1404,1098999269652856979),(1405,69826371108929),(1406,292766964349378577),(1407,1071986467646464175),(1408,463926292795170823),(1409,15369674899),(1410,56630687973383),(1411,98967322140813),(1412,69823350931504),(1413,140201759989950),(1414,1139544861982818515),(1415,10134478898),(1416,123709957996737),(1417,3984965149814423986217),(1418,562985691106394148),(1419,10133946418),(1420,140204712960188),(1421,77077322904563873509294228),(1422,1148557008569802909),(1423,140203303493808),(1424,9999712309),(1425,1062977070777794597),(1426,1062977069301235887),(1427,436884902144081949),(1428,9408911464059450671280),(1429,9076870068535266394247),(1430,53330676531260),(1431,9003074085041039106244),(1432,121502545199136),(1433,959367887847833764),(1434,9408979018602677526690),(1435,77078356151939222545596578),(1436,126459138875433),(1437,617050326775963686),(1438,562985691710398496),(1439,8744801651410431770822),(1440,51682885287958),(1441,981901280825409620),(1442,60480052568102),(1443,17614360195767043513140630773060124676),(1444,1139511872942481555),(1445,1040432680737775752),(1446,47834460635158),(1447,9408911461862038323398),(1448,170161456337575601869779096912309474443270),(1449,1148545463832068262),(1450,314468809833471633322033012780),(1451,604186074354943536044875022504),(1452,1139514621720789020),(1453,1062977070912110799),(1454,15089819494550180372486),(1455,563003285440069692),(1456,51682885484566),(1457,1148557008703250485),(1458,828750302433935505),(1459,123160269398222),(1460,563000534513369133),(1461,47834259144711),(1462,1139527816062607517),(1463,70124486732194069524946964),(1464,98531291680769657035685929),(1465,35738289143837),(1466,68723839320093),(1467,103912372183072),(1468,1067410293070250020),(1469,1013406682913554568),(1470,1148557009576632508),(1471,9002961468658854166676),(1473,9076843046387410346119),(1474,68725181423645),(1475,140204712976574),(1476,1013416031782633648),(1477,563003285574426644),(1478,9408979015856448610466),(1479,1035951070872674400),(1480,828755250907365524),(1481,16912310364),(1482,74357498236005667501695111),(1483,869287647553683589),(1484,1139538264174731440),(1485,15101313169),(1486,125908847075538),(1487,59380540940324),(1488,55528894308372),(1489,70126220505421030774947902),(1490,56631627259945),(1491,454892702778163205),(1492,1026943871617933408),(1493,1144040760464621673),(1495,1144039660952993897),(1496,1144030862041161815),(1497,5838782483),(1498,563017029335531597),(1499,139099496538217),(1500,76776124728560764858237054),(1501,1013416031379685512),(1502,139644487000149),(1503,17046446175),(1504,1040471),(1505,69826371084375),(1506,121501739794500),(1507,2150098843603384418182525842767876),(1508,76473782494089824541753412),(1509,252559716987521837668862312452),(1510,125909249728676),(1512,17614096561584327188230061121174118446),(1513,1026913079789002789),(1515,2028404386586195586886435954900998),(1516,1008926177124515936),(1517,139104194724045),(1519,563003286044024861),(1520,12818505781),(1521,69825901010991),(1522,454892702778335252),(1523,995408230879887496),(1524,20771682440423528494610438377968091180),(1525,8560118009301034123397),(1526,106115020095621),(1527,9371756706103030153236),(1529,119687567288493311217205314),(1531,562996686692458525),(1533,382841706011574301),(1534,563003286044188737),(1535,14765695109),(1536,2576175541549621358745259415650348),(1537,51682885648403),(1538,140203236565158),(1539,73753182900152593737392292),(1540,959370087072440480),(1541,69823350833181),(1543,69825297104934),(1545,108307734503444),(1547,262474118076930293647676858374),(1549,563017029469773901),(1550,990909025943101573),(1551,1108016365720846502),(1552,56630687834153),(1553,15101116585),(1554,554003234286264358),(1555,2251609936497483573855380341899308),(1558,110621361574201334557949990),(1559,572025877991931983),(1561,68725651497020),(1562,68725584339004),(1563,563017030409134125),(1568,68726725025851),(1569,89618654216292),(1570,110016861721360227189096492),(1572,1139534413736353968),(1573,105561505751093),(1575,125909181456453),(1577,1134987379641188476),(1579,8117378109642684268596),(1580,9408870925062982385760),(1582,468400752277233669),(1584,140203236311206),(1585,292763115857453076),(1586,9076838540037124907174),(1587,125909182496964),(1588,140203236565190),(1590,140204511649982),(1591,46732801286149),(1594,999904676835491868)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2746886,get4 s2746886 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2746886 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22c02283b51509 0x12b4224844709b2 0x10b401283590462 0x2eac5398461085e) (w 0x420a8221171e 0xa7a110c58509f6 0x2f2446d85cf0c06 0x1f7429181e303ee)) (q (w 0x145c1ac842d08c2 0x16142bd85e509f2 0x88420a80010a82 0x42a0819c8463) (w 0xa7a0cec063082a 0x1be417685a904fe 0x3fc0ce83050206 0xd644378099085a))) (q (q (w 0x8c45ab82210a2e 0x16142bd85e509f2 0x1054000854100c6 0x1494231874a81ff) (w 0x2bec1a5800107ba 0x40e25b89eb1172 0x88400080ff171e 0xd2c03d841500c6)) (q (w 0x3fc5c784b71172 0x18c00084150442 0x151c263407b8b0a 0x122424c859b020a) (w 0x2eac2068a730b56 0x1c207fc57b0a82 0x2ee42d586210912 0x145c1b2840d036a)))) (q (q (q (w 0x109c07f84f9070e 0x17940008bb70a82 0x3fe03d85850af6 0x13e43ee81f716ad) (w 0x8861138b08833b 0x3fc3ff82ab108e 0x150420a858500f6 0x118a03dc00100c6)) (q (w 0x2efc549844707aa 0x10543e387830ea6 0x66c4ae40ff8f5e 0x105407f86010b2a) (w 0x148c000854100c6 0x941e989348337 0x10bc21684d30116 0x28c453e846108ae))) (q (q (w 0x11242238375008a 0x3fc5c3895d095a 0x17442eb85c902b6 0x1ec03184150336) (w 0x20fc25340ff8a46 0x66c15b886e8337 0x22f44bf419b80f6 0x6140ab85c914fa)) (q (w 0xdd45a98b4f1462 0x283417c84ad088e 0x2e1c2ca895d0be2 0x105407f819b0c02) (w 0x66e03d80010a82 0x8c63dc85430f81 0x9fe3a485430e95 0x9fa14fc8250f4d))))) (q (q (q (q (w 0x18c000819b0e56 0x1fe407f419b8ff2 0x15ec24e882c81ff 0x10345ad4387894a) (w 0x1e0424484991466 0x1f7428b80ff070e 0xc8c000854109f2 0x15ec2f2807b00c6)) (q (w 0xaac45a40ff8336 0xe2e3958062870f 0xcbc11388d30b69 0x118415586ef026e) (w 0x315c3a388210d16 0x18c306838b0ea6 0x179427d80010a82 0xe2e03d819b0af6))) (q (q (w 0x40e03184150205 0xd64137815d0cd1 0x105434484310556 0xf762bd85e500f6) (w 0x18dc231c525088d 0x40c3d3830b0996 0x3fc0318001082a 0x2bc438241038716)) (q (w 0x1294423823b05de 0x1ec0cd810300c6 0x1bc4b8866a8717 0x29cc24484991846) (w 0x3fc0cd807b0716 0x41c22940ff8206 0x1ffc155830504aa 0x3fc55a83dd013e)))) (q (q (q (w 0x42a08063082a 0x66c27d807b0342 0xe2e1f58c2281ff 0x8ec177878112fe) (w 0x3fc20688470b56 0x66c2bd84a50206 0x18c19180010a82 0x2f445940ff80f6)) (q (w 0xa4c03787051696 0x10543d7842f08e6 0x11841ba86b88207 0x1ec20a842f088e) (w 0x17c45c380ff0bd2 0x66e300895d095a 0xbbe0ab815b0a6d 0x40c2ca85f10336))) (q (q (w 0x1ec07f85e90a82 0x2d2c44f41038002 0x17a4391829300de 0x40c04c807b01fe) (w 0xf762f4889e8337 0xf74253c06f1695 0x26407f807b0526 0x66c2ca85f105de)) (q (w 0x40e00085410206 0x408181d7053d 0x3fa031c7f900c6 0x18e03d80631286) (w 0x17a445789b103c1 0x1c642a1871a8207 0x1c8c2ca89608337 0x21aa177c15702b6)))))) (q (q (q (q (q (w 0xa4c10d45178a82 0x421382930a2e 0x86e03180ff00f6 0x4c00b800f06ad) (w 0x12642eb89530ef2 0x129457487ab0912 0x3fc031821b02ee 0x1724312406380f6)) (q (w 0x1a441be407b8bae 0x86e0b286d081ff 0x145e05b842310b5 0x10ea292c4a31591) (w 0x21443f94585806a 0x21fa2d4c5e70c02 0x21a31bc4f90a9e 0x7ec0c1466987ca))) (q (q (w 0x782335c1c317d6 0x13e46034689842e 0x125424e86f48d17 0xacc16286788d73) (w 0x1604586881e8da3 0x95e12b826a8ef3 0x2cda372c6e51039 0x1f6c5d147819072)) (q (w 0x11c22647ab896e 0xd423ffc0db0516 0xdb41d98013002e 0x57c0a7436d86e2) (w 0x22e240ec165029f 0x20721a5c34b069a 0x134a40ecab504aa 0x11221d2c3a1074a)))) (q (q (q (w 0x1964055481f8836 0x74055cab50c8a 0x209620e8c02803b 0x20b618a81871179) (w 0x1da241cc09b0a41 0x23d2428c14b1782 0x26f242dc4cb01b2 0x1254419489f81b6)) (q (w 0x22cc39588509167 0x59449288f690a3 0x29d431087a50ae2 0x1d5c04c899e9173) (w 0x9ba46dc5e70436 0x1482470c7571242 0x1eba47ac09b0142 0x2182428c85110a6))) (q (q (w 0x1d4c3a388b310b6 0x23d4368485190a2 0x1f762f287dc8da3 0x21443a188530f29) (w 0x95447b485180c6 0x174c2ea833891eb 0x15645978ac48673 0x24862f3857b06ce)) (q (w 0x1fec492c17f04f9 0x2e9a49ac5d30baa 0x25c61bc89618142 0x966137825906bd) (w 0x16c21afc18b1681 0xc4c60b43e587ca 0x26260c5828a92ff 0x1a1c03e499f84aa))))) (q (q (q (q (w 0x8940ae863f07de 0xaac4b982690b3a 0x1fbc0c282f9067a 0x92c06c82551682) (w 0x1f614a8243028e 0x8964108b350679 0x1cdc3998a451079 0x136c1bb852b0836)) (q (w 0x1134224818b031e 0x118442685711682 0xacc40389531042 0x2ad430082ab058a) (w 0x5a449087329363 0xc3429087370cf2 0x1fbc0df818b031e 0x6fe06c8ab51682))) (q (q (w 0x2840df89211099 0x249c13480990136 0x4ac06c807d1362 0x6fe12a85e70972) (w 0x1b444a98be50f61 0x53a399c7bb0556 0x23dc49382690142 0x20940c3830d0e66)) (q (w 0x1cd45a087ef113e 0x1eec06c84b900fa 0x2ad412a8601037e 0x1f41af86ec829f) (w 0x53c37e84b901b2 0x92c567407d9536 0x53e0ab8155052a 0x3640a7835f0e0d)))) (q (q (q (w 0x1f603e871b0972 0x15e20a7cacd0e0d 0x136c284850d08ee 0xd641b383f30ebe) (w 0x1bc41c983950256 0x106c486806f0abe 0xdd41bb852b0826 0x18345a0844d0892)) (q (w 0x6fe06c84b9156a 0x254c49082ab1641 0x1c9a20dc5430ebe 0x36420d81bf06be) (w 0x180403e87610972 0x187c54c84da837f 0x2ca4269441b88c2 0x11de31f848d0c3e))) (q (q (w 0x10f40c180e50739 0x174c23b8a731552 0xb944b9802b0b3a 0xa5412182250666) (w 0xbba112c5e70496 0x2d8c0df42438aa6 0xa540378888873b 0x92c14a833c89b7)) (q (w 0x6762a6819c8a57 0x167c20d45798af6 0x106e246849f137e 0x10ec211894906a9) (w 0x574343841b087a 0x95413582690132 0xaac5df87230bce 0x25cc382812b052a))))))) (q (q (q (q (q (q (w 0x106e125872305ce 0x106e20d8be10a55 0x1cf41afc0d906bd 0x106e5df87c10836) (w 0x1e02343c0d90899 0x31a399c62d0486 0x2492063c4130b7a 0x1c244108583077e)) (q (w 0x265a444c159001a 0x10e413f84f50ae2 0x174c5398c570fe6 0x1f642ce802b08ee) (w 0x1c243a58a3903c2 0x183417082e505aa 0x1c92015c5e70e66 0x9fe26b835f044a))) (q (q (w 0xefc490c2911341 0x254c3ec805d04fe 0x160c403848d0c02 0x179c26b802b1042) (w 0xefc1af8a9684ff 0x9fc00887091112 0x135c01589530bce 0x248402e427f8c02)) (q (w 0x1d2c38d83bf147a 0x18044a9873304fe 0x135c0158807091a 0x3192015c4b90bce) (w 0xbac03d81030b9e 0x1cf202ec2e11096 0x26fa13fc35f0362 0x174246849f10da)))) (q (q (q (w 0x2d04226818506ea 0x9fc3e087530e46 0x1763a984d701b2 0x240423b85d31011) (w 0xd7c393823b0b3a 0x2d8213fc70b115e 0x135c13f847785f2 0x9fe39f80d90972)) (q (w 0x2e1a425c5590b55 0x9fc444c76108ee 0x2d213fc0d90972 0x2d65cf815d1006) (w 0xd7c05a84771201 0x179c410857101b2 0x166c30089530ebe 0x1cfc408848d1372))) (q (q (w 0x36413f888914a2 0x294c28f40b58972 0x7440ea832084ff 0xecc21085e28643) (w 0x23ba23bc15902b6 0x180c1b645e383a2 0x22ca366ca750d9a 0x176445c48038296)) (q (w 0x1d02444c5e711b6 0x17642b8844106b2 0xaac31286271173 0x179c10d80991112) (w 0x16fc5bc86208c4f 0x179c46d88f70bb2 0x1892444c165092a 0x22241558a9f1172))))) (q (q (q (q (w 0x12542f3821b0132 0x22262ec84388437 0xb942bd855913c1 0x167c1fe85b09173) (w 0x22e4246849f17b2 0x179c16a89731472 0x1c5c424857b0e2e 0x2643e448b989f6)) (q (w 0x16c23e4c5e70882 0x236e1ff8abd07da 0x15a628f85690881 0xb544b98a390e99) (w 0x1d36267895c85ab 0x12345ec89211349 0x1c5c1708813147a 0x20c284481394a2))) (q (q (w 0x179c062844106b2 0x23be3f985710107 0x248617c80d916c1 0x1f8c4808925895a) (w 0x22bc2ce88ef0ba6 0x30843d348ef8e2e 0x2f641fe85ab0aa6 0x1674477848d0c3e)) (q (w 0x23be5288717115e 0x24d44808925114d 0x283c2cd85e7018a 0x2944408848d17b2) (w 0x1cc4409875d11de 0x2122408c7a51752 0x204e27d871705c2 0x1c1c39e80c50db1)))) (q (q (q (w 0x1b644c884769093 0x1ba2453c4950bce 0xaac45387691236 0x5242e985d90792) (w 0x29c44b787eb024a 0x125406288b31012 0x8923f5c8490793 0x25cc30842258e2e)) (q (w 0x21265e087ae8c23 0x1cac3a34225844a 0x12b43f148ef8eba 0x1fcc2b8808316c2) (w 0x16a438b81030b3a 0x20c253829e8107 0xa4c08180d90606 0x1e9438b85a911de))) (q (q (w 0xff41ca40838eba 0x150414f837f00de 0x96c4c38326894f 0x1df4155815d0b7e) (w 0x12b426182f50446 0xa4c1ee820116c2 0x314094830301b2 0x2f641e984a711de)) (q (w 0x20c251848d0df2 0x1e9438b87710bce 0x20e3d78a510eba 0x88e246849f17b1) (w 0x2c940f042f58d9a 0x175c3028005090a 0x25ca002c55b0af6 0xcda193c24b164a)))))) (q (q (q (q (q (w 0x1da219bc6d90f0a 0x2ffc1b183370e56 0x12544078c230246 0x1084153845e87bb) (w 0x201c2d4850f05e2 0x1d4c459813f14a2 0xf7422fc4950bce 0x26fc210880887bb)) (q (w 0x157c2808b990b3a 0x125417581030476 0x39c4158352894f 0x60c210843d0166) (w 0x39e6118bff09aa 0x125440783e91845 0x29d400286cc8987 0x14061138b3a800b))) (q (q (w 0xd522d4c8030ec1 0x13442d047f38766 0x40e17581028b43 0x1cc2175c18b0f21) (w 0x179c3998323037e 0xaac12c88f68f23 0x142c1de85711042 0x13d40b28b01117e)) (q (w 0x20443a3425980c6 0x31c25187049023 0x36418984490da2 0x1fdc2f38bc10fde) (w 0x3172063c099139a 0x172166c0ab059a 0x1fde3b4805d977e 0xaa45fc2290659)))) (q (q (q (w 0x1cf4477c82f037e 0x24065e087270e0e 0x5942a4839d018d 0x23dc44f84b91742) (w 0xac39f40c784aa 0x240406389258fee 0x99401580b4818f 0x31c3fbc2650fee)) (q (w 0x23bc3dc40c79782 0x1c665e0875f0e32 0x220e18b80d91105 0x1e9a063c0c70e31) (w 0x179c417881104b2 0x2ea43d287310e2e 0x31e063875d1092 0x1cac408425983ae))) (q (q (w 0x2f6238cc0c704b2 0x189416d89290c06 0xaac11385530b32 0x6bc195832d0f4e) (w 0x189c3a38103060a 0x2ea439887170bce 0x1c643d780c70f4a 0x154c16d481184b2)) (q (w 0xcb43d3822705b7 0x22fa417c305035e 0x20bc11148bf8612 0x31c5d487311022) (w 0x88e12c87190f5e 0x110c38cc1290df1 0x1c62313c6270e8e 0x2ea411186270946))))) (q (q (q (q (w 0x31c12c87310f4a 0x1cf43c8802a818f 0xd9c2b442238e4e 0x175c2ec82e505c2) (w 0x179c12cca75106e 0x118455745698af6 0x1bb411184b70ad2 0x31c2bd87270a4a)) (q (w 0x183412c880a8447 0x15ec27d85e700c6 0x964230891e84b3 0x20842bc81be8a4b) (w 0x1c120dfc57b0bce 0x96425181bf0256 0x6fe3fb89250a4a 0x227c412830f13e1))) (q (q (w 0x27ac1a5825984aa 0x17cc31a88370556 0x14960df84b714ea 0x11042d8840306d9) (w 0x4d436b80c50482 0x137c1f9884a86db 0x1cfc0818b5906da 0x162c29285690e16)) (q (w 0x17642f986030c62 0x15ec2f38a75106e 0x532081c1bf096e 0x964134889f13da) (w 0xaac4f58255104a 0x1b2a12cc34b096e 0x3400886eb026a 0x16c4127890f002a)))) (q (q (q (w 0x254c2f986310b16 0x128c25b857b04b2 0xd2e09586f084b3 0x143a12cc4a304b2) (w 0xb56170870905aa 0x243c0aa827f0e11 0x17cc318858b0b62 0xb544a985d70bb6)) (q (w 0x127c246857b0bce 0x13641f982590696 0x40c23084a309ba 0x31c11181bf096e) (w 0x17641b387c88207 0x9cc22041bf94ea 0x1d4c1b385e7116e 0x29d42ec8a730af6))) (q (q (w 0x17cc4914223906e 0x6fc1118a7504b3 0x6fc230868e837f 0x22e2081c0c70206) (w 0x6fe08180c71026 0x2084251867f0df1 0x31c2bd85e714e6 0x88e08181bf0eba)) (q (w 0x1d72120c24103c1 0x88c3d781bf1246 0x31c53a85f30206 0x1d740948b7684ff) (w 0x6fc13f84a30df2 0x9fe08182230f5e 0x1ebc13f825912a5 0x40c0df875d0446)))))))) (q (q (q (q (q (q (q (w 0x209405540c7818e 0x179c44486248207 0x88e51d8708837f 0x302212cc4d7018d) (w 0x27ac3e3427f8522 0xdb62c8863085ab 0x111c22480450d09 0x110605f843a8807)) (q (w 0x11842d985990c21 0x143e26f84dd07e6 0x17203ec07d0835 0x4ac287402b8056) (w 0x155439982ef0e0a 0x222c2f3802b00fa 0x220c12c82950496 0x75c05a87688057))) (q (q (w 0x75c1ce876880bb 0x220c015805d0056 0x1762af81ca8057 0xaa03ec0d30ad9) (w 0x1a44337402b8972 0x9662ae8372816b 0xdce3b085430ebd 0x2184393821b0ebd)) (q (w 0x1d1a1cec8b31006 0x1e9c39887a505d6 0xe7406342eb8f52 0xc5c607439d8056) (w 0x1bb21e4c3c90316 0x1d2a20dc7251336 0x20fc20d872b1842 0xbae426802b05d6)))) (q (q (q (w 0x108456d838109a9 0x314404876b0db2 0x143e24a880f081a 0x200c2d483c90e4d) (w 0x31c24a880f095a 0x1faa1e4c84d073a 0x25bc155832312aa 0x12544198125018a)) (q (w 0xbae06383c905d6 0x125431085d91739 0x179c175857b018e 0x1b5410d86e085d7) (w 0x12542f387788437 0x14960618ac68793 0xac3ae81b10449 0x39a2b4c2eb044b))) (q (q (w 0x143c44083e9066e 0xf244078c2317fe 0x22cc385855f081a 0xcde24a85e71006) (w 0x20a287c56905d6 0x15a6015832310b6 0x29822b6c2bb16e5 0x5bc33a852100fa)) (q (w 0x15a4175457985f6 0x12b4343450f8a1e 0x1254611880f06ea 0xf72287c50f05d6) (w 0x130c25343dd8986 0xc9c40543dd87ba 0x183424a88370d9a 0x12942bd855b09f6))))) (q (q (q (q (w 0xbd41938820894f 0x179c253875d0f5e 0x1cac252857b0ab6 0x125400242f580c6) (w 0xac17a4005894a 0xbd65e0850f05d6 0x143c17a89430e8d 0xbac002802b05d6)) (q (w 0x89406340058a1e 0x6dc09482ce844b 0x96c0c3832d0652 0x1df447f83030b7e) (w 0xbae3168850859f 0x89406383230105 0x20e01582eb0056 0x1df43e782531175))) (q (q (w 0x8942f380c50526 0x1be2063c083018e 0xac04180c70886 0xc8c395845e8057) (w 0x1d22041c5a10c5a 0xb543958235059e 0x524256841b0436 0x1834459880f027e)) (q (w 0xac1ce8083092a 0xcdc0154083800a 0xbbc1ee40c78106 0x86e01580050c5a) (w 0x39c31281dd05e1 0xfa426a88810c06 0x203c41f840d1846 0x39e24a85e71166)))) (q (q (q (w 0x17742e985571705 0x39e10d80e6844b 0x20c06383230aae 0x1352041c02b000a) (w 0x12544078239114e 0x17742108a7106c6 0x31440485d30bb2 0xac0418495000a)) (q (w 0x1dac14986708107 0x3142f38ad5044a 0x3941a9896c818f 0x20cc379876b0166) (w 0x86e24a8bff176e 0x86c2a0880301cd 0x39e002802b0106 0x20c07380c70435))) (q (q (w 0x2aa015c0050056 0x179c40c40838116 0xac00284f90a9e 0x2f9436888f68057) (w 0x194415682688117 0x64c5e5866d02d6 0x26bc14480db0bfe 0x1eca063c255117a)) (q (w 0x3344b140e79626 0x64e238861682d7 0x15942b185470a5d 0x7e00f81a68437) (w 0x299a112c187178d 0x3dc15142cf8ae2 0x10ec292843885d7 0x1e4c3b987b685e3)))))) (q (q (q (q (q (w 0x63c4b242f58f5a 0x14dc4618534864f 0xe7610e894c866f 0xf763ac802b0eb5) (w 0x29fa20dc489101d 0x18c3a2443985ca 0x18c355445f8e86 0x129e38a84a58056)) (q (w 0x130e39785490f31 0x143e51080631685 0x14961b3855d0a35 0x155e20782490111) (w 0x10ec21f84590951 0x15460244598bde 0xb1c2c3456998d2 0x1646232839e8b0f))) (q (q (w 0x2cb2116c22d0d41 0x43ad45a98606 0x16ec167851a8bb7 0xaf4137826b02ba) (w 0x18c0158788859f 0x17744a8826e8c23 0x15c45798a9d0132 0x17ac30b861508c2)) (q (w 0xac22f462786ce 0xa84328445f8e8a 0xdec455868d0543 0xf1c0f481a68cdb) (w 0x96c328416182c2 0x164c4ee86bf0516 0x1f721e3c0010cda 0x17bc13e466d8af6)))) (q (q (q (w 0xaf416187091052 0x1aac0aa81590556 0x19be0088015001a 0x2452241c3c10905) (w 0xbfc18486150782 0x25e42fa8891149a 0x19bc31b86a505de 0x154c38a80010d56)) (q (w 0x554008800d002a 0x25e217fc71d0e1a 0xbfc2a082ef060a 0x3400a86ad0e36) (w 0x129c39042ff8022 0x542c582ff0613 0x1c8217fc011001a 0x4438a84a51282))) (q (q (w 0x307a253c00d002a 0xbfc25386b10be2 0x540ad81570e36 0x1c1a17fc011001a) (w 0x189c35281650abe 0x1b24135826f0b76 0x3400a8099018a 0x119438b44a78022)) (q (w 0x14c45d9899106f2 0x174c2ec818b08ee 0x59438485ef1012 0x14342af869702ce) (w 0x1a941ac836309ea 0xf042308af30876 0x3400a86150c2e 0x14c62a0871d0022))))) (q (q (q (q (w 0x54008877d0d59 0x18de2dd8627801a 0x1aac33784a70a62 0x1c8417f85410002) (w 0x3400a86ad094a 0x18dc30b44a78022 0x109c337843b08c2 0x4425287210d5a)) (q (w 0x44a298c00d002a 0x164438b4637892e 0x28ac12e89910ca6 0x1a5c23b8b0102ce) (w 0x202414985d30bb2 0x9543848b330bde 0x189c2dd861708c2 0xd8c4f4850d0ae6))) (q (q (w 0x66c27a853106b2 0x109c43f866f0d4a 0x1c340ad815502b2 0x1c8417f85230e3a) (w 0x3400a86ad094a 0x2da223bc4a70022 0x8c2bc81250c86 0xca419786eb013e)) (q (w 0x249c12a8a5f116a 0xbcc03b82bd12ea 0xa4c113824d0d92 0x252c037886b038a) (w 0x42a3819b0e0e 0x74c23b8711082a 0x1c340ee815702aa 0x1c8417f85230e3a)))) (q (q (q (w 0x3400a86ad094a 0x27ba03bc4a70022 0x151c1ac870700de 0x148c008800110de) (w 0x249c36441dd8132 0x2640ee866f09ee 0x1c8417f84a700ee 0x3400a86ad094a)) (q (w 0x6bc34b40778022 0x442a0855f03bb 0x77223bc00d002a 0x5400885230336) (w 0x8840e2419b801a 0x21fc337819b00de 0x56c0ab8155084e 0x5400884a50e42))) (q (q (w 0x1b220cdc477001a 0x71414982270ade 0x151c383806f10d6 0x11dc0cd87110002) (w 0x55c0aa80770e46 0x129439082ff0d5a 0x1de00680150022 0x1aca0cdc2271125)) (q (w 0x1dc008800d002a 0x77604f879e80ef 0x88604f8419085d 0x11de0ad81551799) (w 0x26405d8ad30031 0x2ee008800d002a 0x5414a89890d2d 0x129603b8011001a))))))) (q (q (q (q (q (q (w 0x42a08547029d 0x2b2c383414f80ee 0xa2c390818b0176 0x37406c8005094a) (w 0x1aac12a85230e2a 0x160088015001a 0x2ee26c811d09c1 0x1408ec14f0d65)) (q (w 0x160088015001a 0x1c420a7c4930809 0x1dc1488b33023a 0x5640aa80050e12) (w 0x160088015001a 0x1c2417085e90445 0x14bc501852c823b 0x101624b843a8447))) (q (q (w 0x5540ac82911665 0xcfc42e834482b3 0x129e2dc844a894b 0xcb2296c5ef1519) (w 0x30c21f453182de 0x2c406086b28adf 0x16460628a8e8af3 0x176602f80670d65)) (q (w 0x246a313c90911ed 0x4b419746438272 0x1c3c3dc466f846a 0x19c60ae873d02ca) (w 0x15cc1bc8bbf088d 0x1f1c3e085250f72 0x57430b85f70b72 0x26c338861b0ae2)))) (q (q (q (w 0x9945f780990142 0xb245c287950c32 0x1a34550437988f2 0x2dac325864917e6) (w 0x148c3c187c70ae6 0x1ee42f5868a8a4b 0x26c33883790a4a 0x5742b880990142)) (q (w 0x186c5f785bb0b72 0xb2430b87950c32 0xde61328479170a 0x149603184710f95) (w 0x2c522c2c0390b09 0x7dc4ab464984aa 0x18620eac1d103aa 0x19c60ae858508c2))) (q (q (w 0x291a33fc9990e09 0x17bc5254685972a 0xad4112468b8846 0x1a8636085928d2f) (w 0x17ac5d583670ce5 0x1b0639e8baf0342 0x138426e83d707f1 0x1f2c16187cc87f3)) (q (w 0x1b263ca87a30056 0x57404c826f1075 0x1b3603086b08d97 0x1b32019c1f90065) (w 0x8d40d68baf1606 0x1bc0fcc0570e7a 0x574016806d0dd2 0x196c32487528d9b))))) (q (q (q (q (w 0xac3e581d70f5e 0x1c143ca87a302ba 0xa4c079465b8d92 0xac3e586490ea6) (w 0x1f0428a86848daf 0x1774089818b1302 0x9c447f80530ba6 0x10ec14b89951012)) (q (w 0x1c8c24b80f301d6 0x9c639e80bf0646 0x9c43d781d70f45 0x11943a745158f46) (w 0x2a4c1db89fd0582 0x1ba433782fd0d1e 0x4fc09d87af177e 0x11963d187830f8e))) (q (q (w 0xa9c0fb852d05e5 0x1184086811301f6 0x2c01583230d1e 0x1612005c0310072) (w 0x145400587af092e 0x1b3432d873d08ca 0x1f2c3648705017e 0x2e3ca87a30056)) (q (w 0x125c018c1310f5d 0x9c401840fb8b0a 0xc63d180fb024a 0xc40fc806d0dd1) (w 0x2c3ca815d01f6 0x3ee09487048063 0x1b5a018c00b0062 0x3ec05f812502ba)))) (q (q (q (w 0x1ac09686e881f7 0x1e54005803101f6 0xd45cb400b8f46 0xd60a589368063) (w 0x5cc12582950381 0x75207dc14b0062 0x3ec0c1410d83e2 0x1ac402f80f1018a)) (q (w 0xc408680350166 0x1da414a87950296 0x4f448b40318016 0x1d4c1bc8705017e) (w 0xa5401887af0362 0x1e543d1802b0f96 0x8da018c00b0ed2 0x186426e82b5025e))) (q (q (w 0x6b40d484610406 0x7ec0fb86c10226 0x2c1c0be870503c6 0x5743e3826506f2) (w 0xd601587cb0e7a 0x3c63828479155d 0xd43a9829101d9 0x2efc07580570ed2)) (q (w 0x1e8c3ca80310016 0x12e441240578f5e 0x20d412a889f0156 0x3a4148875306f2) (w 0x57402b801b005a 0xc439e800b0ed2 0x1ebc3ca802b0f96 0xde4382401b8f46)))))) (q (q (q (q (q (w 0xac3e5883b017e 0x7202bc7950f46 0x95401a8825113e 0x2c0ae8bbf106a) (w 0xde402b80310e7a 0x1e543d1802b0f96 0x24e451c401d8012 0xcec12f8a38806b)) (q (w 0x3c414882df0c56 0x2efc3f4828905f2 0x1c8c00e87530bde 0xac3e5800b0ed2) (w 0x6c06787a30f2a 0x28da00dc7af00ae 0x49409e8705177e 0xac3e587af0036))) (q (q (w 0x2c3b487950f46 0x1ac4581817e8037 0x2eec02481f7005a 0x1d4c41d829104fe) (w 0x6c0a587950062 0x1c1200ec00b0ed2 0x7dc45a82c90c6e 0xac3e5815d02fa)) (q (w 0xb61328b070296 0x125c38282c90ce1 0xac3e5802d0b0a 0xb24365402d8f46) (w 0x7401680bf0e0a 0x2c3b480310036 0x1e543d1802b0f96 0x6e1618afc8017)))) (q (q (q (w 0x10c4217835910f1 0xb61b4856e803b 0x1012018c48f0879 0x2e421e4057817e) (w 0x264a07dc5ef0846 0x124079843d005e 0xbe09f849700ae 0x1382086c12d15ad)) (q (w 0x14fa089c4711422 0x2f043a240038006 0x70658584ee835b 0x243a0eac13d07c1) (w 0x1f7a0fbc23f12e6 0xb4c02b8497017e 0x9c62be867283f3 0x138213fc7e10ea1))) (q (q (w 0x263c3e742a7825e 0x1b54153874685a7 0x11841f9840f081a 0xbce4ee8a60854f) (w 0xcb219dc4bf15f5 0x1a454043698272 0x506127814086f3 0x2ac21b6c36d0c69)) (q (w 0xa9c27543e188f2 0x23c20f42a789de 0x30c4bb440588a2 0x10c60618c1c883f) (w 0x1d42169c2d30ddd 0x171c31c445188be 0x14560a184e888cb 0x7ce15281f30d11))))) (q (q (q (q (w 0x14b62e485c51439 0xdb414d821103b5 0x17d42608bc30b9a 0xdb6212860a83b7) (w 0x10963ac82c30de9 0x147a260c5ed1521 0xdbe2f6817b06de 0x147e39680630e5d)) (q (w 0x1bda29fc12d0dbd 0x1e1c3a287a11222 0xf4658383d08adf 0x115620b846908a9) (w 0x81c1ef844f1141 0x270c19486350c66 0x17d453383c10c1a 0x131a2c2c2bd1122))) (q (q (w 0x6a305c4870926 0xee441e4637846a 0xcbc195861b040a 0x2412102caa313b6) (w 0x188a01fc041007e 0x1e52020c37d016a 0x16ec44a40b59782 0x1aa41e0880c86fb)) (q (w 0x113c2fa88910c2a 0x17341ef85f50c2e 0x90c38d462392f2 0x1f643168639800a) (w 0x15ec2ac88ac8cb7 0x18520adc15b02aa 0x7a6160832903d2 0x19be2e682111499)))) (q (q (q (w 0x19c618282c30651 0xfc4027821f1181 0x17bc421404f8a72 0x106e267841a843f) (w 0x285a020c0470081 0x15640da40478ac6 0x5862a28160836b 0x8b2178c5eb05e1)) (q (w 0x5140fc41cd839a 0x7360e68bd083f3 0x1eda102c9c50409 0x279a116c7bf0a86) (w 0x304c1674685881a 0x186c1de8a84859f 0xb0c051847f085a 0x42a082ce8147))) (q (q (w 0x18642b88b22859f 0xaf41ac842b09ca 0x15f41e8894a8857 0x1a260a58aa487a3) (w 0x10b421789c50319 0x1aa62b88672831b 0x100a138c36504e1 0x289216ac4cb05aa)) (q (w 0x11a461a87b514ae 0x31a21cdc4150736 0x5c009800f06a6 0x101c02744cb937e) (w 0x150403884cb06fe 0x90c1b0840d0002 0x85419b404f8ff2 0x1c12121c5af0a6e))))))))) (q (q (q (q (q (q (q (q (w 0x16543e5875312ea 0x17b41e8849b0486 0xd942be82710b8a 0x150420a8063009e) (w 0xd8427c840d0002 0x181c3a6404f8ff2 0x1a2422b88328487 0x26643b483d18296)) (q (w 0x90c03187cb0e0a 0x13a2265c7f9009e 0x122c206813f080e 0x13e02784cb080f) (w 0x2464203867f0ed1 0x45d580630f96 0x1cfa203c04f1782 0x151c393810112ea))) (q (q (w 0x1a22080c76118ea 0x2c1405144cb899e 0x27620a892f013a 0x36447f85271699) (w 0x1bc4158af68147 0x13c2a081770526 0x4fc37644e98002 0x27639a8aa5013a)) (q (w 0x1b8c09f86370df9 0x15f62a38b9b154a 0x1d2c35a8109059d 0x28c27d80010a96) (w 0x4042be809d09d2 0x105400084d70996 0x133c55a804f09f6 0xd645e2409d880e)))) (q (q (q (w 0x103420a812309ce 0x1efc2a3873b0147 0x13c0008063013a 0x1c9a04ec407099e) (w 0x2932080c7610a8e 0xd943c242cf88c6 0x308c09180a3010a 0x151c39d87f90f96)) (q (w 0x13c00080630f7e 0xbe4096832c810b 0x111c627842c8147 0x1a2441984ad08c2) (w 0x2642203c4150296 0xd9421684c708c2 0x308c6338bab06b2 0x105422382cf06ea))) (q (q (w 0x151c042809d009e 0xb0c06b42cf8002 0xf4c0c683bd0c36 0x1842158b4d070a) (w 0x319c49f810106ea 0x10b41ac80250246 0x101c16780a9085e 0x13ec2a084150736)) (q (w 0x2a60008085009e 0x1d9456582931305 0x2d3443780cf0132 0x308c091837506b2) (w 0x15f206bc0a9009e 0x35c39a8001095a 0x35e042804f0152 0x41423d83d30805))))) (q (q (q (q (w 0x319c1ac8365085a 0xe6c06b844706ea 0x21404e84fb082a 0x21602780a90f76) (w 0x2a404284070ec1 0x140c512404f809e 0x423487b50736 0x13c1b0884c810b)) (q (w 0x306c16a409d8002 0x105404285f5185e 0x2a6316809d0a46 0x35e3db85490e75) (w 0xf341ba8a6f09cd 0x165446885ab167e 0xd8406b80a9175e 0x150420a8063084e))) (q (q (w 0x274027840d0002 0x27643d88d0809f 0x14da054ca7713cd 0x17c42eb8609042a) (w 0x1f140f688b48203 0x151c3964105858e 0x113c30b41238f1a 0x18c3c541ed8bee)) (q (w 0x1d6a16ac799059f 0x69a1b0c759009e 0xf64023436593ae 0x293426c893b0422) (w 0xdac28e439b8b9a 0x2dc57c44078a9e 0x113e0998ad6816f 0x1e32231c5271131)))) (q (q (q (w 0x1e6c234c0630056 0xf641eb8a4c8997 0x1cec015872c89d3 0x153e24b84ea8a6f) (w 0x155a2bec87d127d 0xa541a1407380e6 0x2f043e545578496 0x21645b787508c6f)) (q (w 0x191c04c80af017a 0x150402787ad082a 0x6e2360c0990002 0xcbc180816d0572) (w 0x4e41b48505004e 0x1b9c14c883510de 0x92c12684850ece 0x1eb439087c304aa))) (q (q (w 0x89c0d08001009e 0x1d4405e86468373 0x1eb420a86c10372 0x20920dcc099009e) (w 0x199c237864517e6 0x9c0b6842f0cc6 0x21bc12a81070a0a 0xa4c3b38751106a)) (q (w 0x1f0c04c81b9052a 0x13c3d684150efe 0x1eb20b6c1a10002 0x6e63b3804f03ae) (w 0x149c0204299852a 0x34c5d989af169a 0x76432640418002 0x92c028819f03aa)))))) (q (q (q (q (q (w 0x8b403784db0cee 0x15fc32d40518e42 0x1c84125898b133a 0x18dc14c81b900a2) (w 0x221c38941d98002 0x764125859500de 0x18dc000854100a2 0x1c0a028c1b90532)) (q (w 0x1445c8813d10ee 0x1eb40b682990372 0xdd444e4051809e 0x35c2a387bf18d2) (w 0x431b80510e76 0x14602787ad082a 0x164206bc06918a5 0x1f3c3be82ab04a6))) (q (q (w 0xa4c0b6c0510f26 0x2eea0dcc7030ece 0x6e414981b100de 0x1aba0dcc0510f26) (w 0x1dd40b580611606 0x3bc02889f50f26 0x98420f8c5282d7 0x1e4c077816b0bc2)) (q (w 0x5ae0dc805113ea 0x766390892d0c6d 0x16442f08b311011 0x1443c984b9024a) (w 0x18da116c14b0f5a 0x115c22d83390c7a 0x27d44048a0b158a 0xa6602887930372)))) (q (q (q (w 0xe5c02985530709 0x10ec1d083c3071e 0x178413d8a6908b2 0x8b416e83330532) (w 0x27d40dc816b01be 0x7640a580510f26 0x29b402486ae82d7 0xf401f41d982a2)) (q (w 0x22d43688834807b 0x5b60b687a0807f 0x1904345803304f9 0x2dec044804d0d5e) (w 0xaac37382270822 0x1eb43e7844f065a 0x5b407080e303ae 0x6e43c989f50e76))) (q (q (w 0xc0c09487a100a2 0x524447403381fa 0x1cec181844f0dce 0x2022044c2910ece) (w 0x83a0b6c421090e 0x29a2116c493018a 0xbc59988f30372 0x31421d85ef0e42)) (q (w 0xa663d088090bc2 0x314019c0330111 0xa6414982910ece 0x1c0c09f86ce8113) (w 0x5b411680f50112 0x26443e540898f5a 0x9f409282ab12aa 0x10c4004803901d6))))) (q (q (q (q (w 0xa6414887670112 0x314404843b0bc2 0x5b411680f50bde 0x85c12840398f5a) (w 0xdc42c485b10113 0x18fc3f185e3087e 0x18dc268859b1736 0x14442c4421787fe)) (q (w 0x10fc04485b10b66 0x2e6c31f87e30bc6 0x2261ff84d10b36 0x17bc06282170065) (w 0xa4c0b6822d01ea 0x125c38182910ece 0xce3d087ad0072 0x3d42f780c50111))) (q (q (w 0x2263d6816d045a 0x2240a589330381 0x3d4062872109a2 0xcc3d6816d045a) (w 0x3d606281d88113 0x2afc37340338066 0xcc0a581490ece 0x1eb439d80890f96)) (q (w 0xcc0dc87a08067 0x3143d68039092e 0xe654480f48067 0x1d9c044c1d70f41) (w 0xe601980390522 0x3bc565815101ad 0x22401940d7818a 0x35c14880338ece)))) (q (q (q (w 0x22140b587a08113 0x37c07080c50066 0x1e82019c0390112 0xcc01cc79300a2) (w 0x2262e38a3e8067 0x1f9a06bc5cb16fd 0xa4449640df862e 0x3d6181810c81c3)) (q (w 0xd120b5c54313d1 0x156421b41b99472 0x76605f80f28383 0x7fe0ff83cf0b11) (w 0xa9a10bc4b70cdd 0xa2208fc14f023e 0x9241204299920e 0x9261f588d08483))) (q (q (w 0x1ed215cc4711149 0xce635e839f0aee 0x2461ba80910139 0x80c1038c250c25) (w 0xc1c4ef832d0aee 0x1aec17e8aa3107a 0x814270409d8d2a 0x13641dc8612840b)) (q (w 0x117c13f420788ea 0xbf6180864e84ff 0x1d2c183c18518c1 0x11341af8b4106ea) (w 0x1d1c3a280d90972 0x1d1c3f087530e4a 0x1d1a1afc45f0ea2 0x75c39f427f84fe))))))) (q (q (q (q (q (q (w 0xd7c384846b06d3 0x11e4377827f0ea6 0xdc622f87510e8e 0x1c242358ab10ddd) (w 0xdc413f875306be 0x1d143a383690e8e 0x1d1208fc11f04ff 0x9fc08f8743009e)) (q (w 0x4fc1698450823f 0x1d4a169c27f023e 0x6b639f82d3035a 0x70c0e5804b033d) (w 0x9142ad8173033f 0x1d4457682a682e7 0x218408f875308be 0x9fc26b81ad0646))) (q (q (w 0x6b624b8514823f 0x18c416283d916a9 0x105c1da89270fb6 0x29446584350b72) (w 0x1bda13fc47309b2 0x1a22153c7970762 0xd7e3e982d3895a 0x2bbc01ac1f70069)) (q (w 0xa442f482e11892 0xd7c01943698296 0xd21afc71506d2 0xd612582e10bd2) (w 0xdc65df812509b9 0x28f41b48797068a 0xa441708035067a 0x20dc4d343858e2a)))) (q (q (q (w 0xe3c2308384871f 0x1e1a1c2c29105c2 0x2efc1c281b111fa 0xd1437b8a3d024a) (w 0xd43cb888b067a 0xa4438a82e106d2 0x1e8c5df85cc870b 0xe64072805c8763)) (q (w 0x1c541d887d902e2 0x219417c824b0522 0x20c41c280330646 0x12b4153405d8a56) (w 0x1e1c46b87a30042 0x219419981b108f2 0x1bdc19181250296 0xcc02e871505be))) (q (q (w 0xe7426d4021870a 0x1c5402e88e90042 0x79c61340218522 0x21c418883b709be) (w 0xcb44aa833b139e 0xd9202ec30b0262 0x7dc42340e5830e 0x18fc0f985b08667)) (q (w 0x2884268859b07fe 0x15ec4a984890932 0x7ce300871514ea 0xcda19dc0e1023d) (w 0x17c42ca84f90a9a 0xe762678aaa86cb 0x23a408f43b1890e 0x2944598786876b))))) (q (q (q (q (w 0xb9c49383b98dee 0x1c5419943cf8556 0x2f9441f83b887b3 0x95439783d90f32) (w 0x92c14a83448773 0x1e6a1dcc3b9079e 0xf945b343cf970e 0x165453b895d0c3a)) (q (w 0x2a21ecc6010f02 0x2882054c40d0aa6 0x47a1f2c4890932 0xeec46e43eb85c2) (w 0x133c2688a208777 0x62c1be8632882f 0x1534260437d860a 0x11cc3c9441f89f2))) (q (q (w 0xb3e01582ce8863 0x100a21bc7391169 0xd12201c4b7185e 0x84a01ac2e1006a) (w 0x82c2c7818f1376 0xad44e4420b862a 0xb861de8a548427 0x2da430c861b0a0e)) (q (w 0x242c2dc80a7085a 0xc5612a84710326 0x10d4013850714a9 0x6421dec83511ce) (w 0x9543f6828b0412 0x83e249820e8323 0x162221ac06f0ced 0xb243e243cd879a)))) (q (q (q (w 0x13bc22b84f0889f 0x1e8c027879488a3 0x1bdc02786f488af 0x28840278b4288b7) (w 0x11ae0e8858888bf 0x11be3cd804f0f19 0x81c1cd811708a9 0x12fc2e6829b09ba)) (q (w 0x11c454581ef0bea 0x11c423c86f48537 0x11d630887968737 0x5a167c2cf0f31) (w 0x16ec533436d86da 0x102e20584f0890b 0x9aa244c2c10cf5 0x18c37b4499890a))) (q (q (w 0x59447044c18dea 0x137c230862689bf 0x1416206857c89bf 0x142235c46b0b5d) (w 0x1622283c0631716 0x12bc40f41fd83fa 0x145615e89268a23 0x892063c203018d)) (q (w 0xaf421b452781a2 0x39444f808a8aef 0x22e0b28255156a 0x15f655a82c70d2d) (w 0xc22d7c09f014e 0xc142bb40318842 0x184625186f68b97 0x1cea30cc00f0fe5)))))) (q (q (q (q (q (w 0x1bda1a7c727069e 0x102a30ec75b0586 0x18c3ad440b8286 0xdd44ac46278eb2) (w 0xdd425680028c63 0x186600986188007 0x119e257846709b9 0xdb2156c2ad182d)) (q (w 0xc0c59e426384c6 0xb1c34e861486db 0x2de24b80b6895f 0x14217ec2fb05f9) (w 0x102a31bc0631256 0x128c064440b8936 0xb7e16f811e8193 0x47a31ecbc10e5d))) (q (q (w 0xac397463f9812 0x2f5c2b986988c83 0x26c0508b6b0c96 0x249c30d85b90bee) (w 0x9541648b690c2e 0x19041f0873a8143 0x185c1ea891c8bef 0x1cba1eac2c90142)) (q (w 0x21dc39745f78bee 0x147a2fbc5f70e5a 0x2fc250451f9536 0xddc257883c8c83) (w 0x31840708735023e 0xc341898207027a 0xa242dc8375030a 0x1124288844d1682)))) (q (q (q (w 0x1ca425c80d90fd2 0x147c39d87070e6e 0x184c281818c895f 0xa2a281c4151836) (w 0x9428185bb08c6 0xae42838041169a 0x1cba020c4710002 0x1cf42fb86ed095e)) (q (w 0x13c4268860a88c7 0x133c27544af89de 0x12bc1ff860b098e 0x13c39644af829e) (w 0x52c257872f09e3 0x118e23187310e7a 0xa6c44844af8c7a 0x115441e429b88e2))) (q (q (w 0x7bc18c811709d2 0x185c26e84d9040e 0x11c42fa8a8b0b9a 0x17208bc4bf0622) (w 0x429b405d897e 0xbc61b382f08633 0x1f3a22ac5530d09 0x13a63768727069e)) (q (w 0x47a281c9410e5d 0x1c9c04c80bd0a2a 0x1bb228fc50308c6 0x118c393851f1332) (w 0x32c08f45038a06 0x167457f863a8197 0x2f605e811e8a3f 0x47a2fbc2bd1215))))) (q (q (q (q (w 0xac3c7426184c2 0x4ac37a46478f86 0xc64198811e8c9b 0x1b6c33080e10282) (w 0xb9c388860d025e 0x19340318bc10f2a 0x14cc2d840e180c6 0x20041f9844503ee)) (q (w 0x1374270828b059e 0x1834070818b174a 0x47c12a80630e22 0x2f041ec879481c3) (w 0x18c38880e10996 0x672070c4d708c2 0xb3c40083e70bca 0x1c4430681230a92))) (q (q (w 0xb3a091c0630e5a 0x11d435c808b0666 0x1e3c08f812301c2 0x386031872d0e22) (w 0x1c4407082910069 0x11d4431883300c6 0x47a070c32300c6 0x5c408f41238522)) (q (w 0x5c6315811e8283 0x47a13bc277023d 0x9e408f427b84f6 0xa46168811e84f3) (w 0x47a168c2dd023d 0x9f408f40c5818a 0x9d613a811e84fb 0x47a058c0b1023d)))) (q (q (q (w 0x30408f40b98172 0x336066811e8183 0x47a16ec5e9023d 0x17b408f42e78bde) (w 0xa3e147811e8633 0x47a149c293023d 0x99417b417582ea 0x97e12f811e85ef)) (q (w 0x47a16bc2d7023d 0x5dc08f42d985b2 0x5e60bc811e82ef 0xa5a0bdc17b023d) (w 0x9940be429784ca 0x606132818082fb 0x47a0c1c2650305 0xbb408f427384e6))) (q (q (w 0xcc6404811e85db 0x47a199c855023d 0x23e408f42e985d2 0x14ce457811e888b) (w 0x47a11ec23d023d 0x257c08f45e992b6 0x17be49c811e8bdb 0x47a315c9f5023d)) (q (w 0x1fec08f415182a2 0x1986513811e8c9b 0x47a331c9a1023d 0x2bd408f4667925a) (w 0x19de55d811e8cdf 0x47a342c831023d 0x13dc08f468b93f6 0x1a5e58e811e89ef)))))))) (q (q (q (q (q (q (q (w 0x47a04bc097023d 0x6c408f453d8a7a 0x110e221811e8363 0x47a34ccbed023d) (w 0x268c08f469d9636 0xefe1df811e8d73 0x47a35dc85f023d 0x210408f46bd8fea)) (q (w 0x1b265b6811e8d83 0x47a332c2650cc9 0x6d408f46cb9692 0x676132819c836b) (w 0x19aa366c26510a1 0x96408f466b84ca 0x5660ac811e84b3 0x47a22cc459023d))) (q (q (w 0x164408f43998732 0x3ee07d811e8b23 0x47a10fc21f023d 0x9942b7436f86de) (w 0x5b60b6811e8adf 0x47a019c033023d 0x35c08f40898112 0xd7e1af811e81af)) (q (w 0x47a01ac035023d 0xe1408f436986d2 0x15e62bc811e870b 0x47a010c021023d) (w 0x10d408f438f871e 0x8b6116811e886b 0x47a20fc41f023d 0x994178411f936e)))) (q (q (q (w 0x3440b1857c84cb 0x1fb445e8927106a 0x20cc0e0839485e3 0x1e6a0e0c14b081a) (w 0x13e420346d586ca 0x52c1dc8384880f 0x3541ef8b508773 0x18cc2e682ab01a2)) (q (w 0x92c17c83450fda 0x2a9c22b85f50aae 0xa5401082550ade 0xe43b687150f3a) (w 0x17322b7c14b0772 0xc5c1dc803905a6 0x115c38a80a885a7 0x1cbc0c5879b05a6))) (q (q (w 0x16bc17846d78ade 0x10bc04c869c85e3 0x1b5c45e82870b82 0xb4c22b87870e2a) (w 0x2f434e442f8556 0x1c543ce82f10b5f 0x116c15582d308ae 0xee401c842f08fe)) (q (w 0xbc62b7872f0f0e 0x116c17888bd0b5d 0x1c54155842f08fe 0x115c3c383b90072) (w 0x1c5419d42f185a6 0x10be16984570296 0x17e44e384290c2d 0x62432982250d36))))) (q (q (q (q (w 0x29c04f858711ea 0x95445e81bb124e 0x1db43ce82f1085e 0x1cbc3c383b90072) (w 0x29dc3cd42f18ade 0x16ba329c7150316 0x1c5423f845b05be 0x115c3c383b90072)) (q (w 0x31b43cd45af85a6 0x16ec2f9828b0316 0xee401c85af0c2e 0xb4c22b856f0e5e) (w 0x170a2d7c2f105f2 0x2d7430b869b0852 0x8940c4818b0bf2 0x27c2c388f50516))) (q (q (w 0x16bc12a8927014e 0xee401c876d0f3a 0x10a62b7872f0f0e 0xd042b786530e5d) (w 0xbc417c84290556 0xb4e16984570296 0xb4c14582550245 0x52c21482ab067e)) (q (w 0x3a2169c2f105f2 0x19e2214c3430a02 0x1406290830d0626 0x1402290c0d105a5) (w 0x161c06a852118de 0xbc41698281085e 0x1db43ce856f0e5e 0xa061dc80390f0e)))) (q (q (q (w 0xb4e053887504dd 0x1aca178c30f0299 0x11e4050430f8092 0x12d41ea84d88143) (w 0x11e430b85670142 0x9f2050c2c9156a 0x122216bc25f05ae 0x52c34c43b98562)) (q (w 0x10be164890a87ab 0x232244c5f51801 0x1b9422645218496 0x246407045679682) (w 0x1e1c1df80b481c3 0x118450384dc816b 0xe3c3c481250cc2 0x48c1b480350cc6))) (q (q (w 0xfac38883e7016a 0xf2c1b78078806b 0x17b409e814705a2 0x1a41b583990076) (w 0xee091817b0d32 0x142034c1470675 0x175413d405180c6 0x26b41de40798b8a)) (q (w 0xbcc280436991ce 0xdbe2e08419050e 0xe3e0c480d50515 0xe841d584ab0d9d) (w 0xaec30887a08757 0x178456243bd857a 0x3142f583bf84f2 0x11621e5c75b0246)))))) (q (q (q (q (q (w 0x3bc5dd805317ce 0xec56286b306f2 0xfac1b3866f1606 0x31409183cb05be) (w 0x11f201dc75b0e2a 0x29c59688b505fa 0xaf42158b5e85fb 0x9e21e5c4710bee)) (q (w 0xa8a22cc2ed017a 0x6e2151c2b50bf2 0xa8a0dcc31b0e2a 0x2b4411287a101ee) (w 0x34401f8bd302c6 0x22f43f6838f030e 0x1db438a879d0e5e 0x95432d81e305f2))) (q (q (w 0x151c36a84c281ef 0x3dc37b42a38e5e 0xc740dc83b505c6 0x245a07bc65b0e2a) (w 0xaac1da80f71642 0x3de38a831d0372 0x6e610682111179 0xb8e3d180f70aad)) (q (w 0x26448180cf0851 0xa8c3cd89270316 0xcfc11f8a770556 0x1cbc07b87150686) (w 0x1c5433382e30f46 0x2c643cc40f78f46 0x31406b8ac485c7 0x5ec581830e8637)))) (q (q (q (w 0x18fa187c0c50636 0x1f3c37b431b8556 0xec155866f0216 0xc6406283bf061e) (w 0xc3e02e87968077 0x1e740da88470f46 0x1aca19fc76d0e2a 0x1940748087009a)) (q (w 0x187405e813b0d82 0x103c036833f0f42 0xc6411382350dba 0x13615583230076) (w 0x1b4032c0bd01e5 0x4b409486dd0dee 0xcfe5028087824a 0x96405e861d0f41))) (q (q (w 0xaac33b853d0bb2 0x1cbc026833e84b3 0xcaa026c32304b2 0x1360268303010e) (w 0x1b72043c1290ded 0x235c07b4259825a 0x2f437b84730256 0xa043cb878716ca)) (q (w 0x1343ad81470076 0x3dc25f80de867f 0x1e5c0a3833f019e 0xec026875b0502) (w 0x18458780e8867f 0x9841cc817b0d66 0x2f40b882df04a6 0x1343ad80f70632))))) (q (q (q (q (w 0x2a2c50a861682e3 0xfdc1c287a10bea 0x4d425d84b109c2 0x1e7437b82a708e6) (w 0x5c409ac7970eda 0xec140878709f6 0x1d6c07b833f0dba 0x13ec09a4171809a)) (q (w 0x1b7401d82810f0e 0x1d6c0b8813d067e 0xb2c5094135809a 0x6342dc86170c26) (w 0x12f41fb81b50f42 0x1e8c15384e11356 0x4f437b8473026a 0xcfc36e8171024a))) (q (q (w 0x1343ad82810f2e 0x1c543ce803b0f0e 0x140201dc4fb0eda 0x249c13489ff02be) (w 0x16c280404d84aa 0x1e8404a86dd0b0e 0xd0458c8227049e 0x3443cc804d0556)) (q (w 0x6ec481838f174a 0x1db43ce818b0a8e 0x15c40ce404d84aa 0xaac134861517a6) (w 0xd043d085c70be6 0x29dc2ca8b87074e 0x95438a804d0f36 0x15c449e404d8e5e)))) (q (q (q (w 0xa041ec405b8cfa 0x2ac3d084270872 0x16c38a879d0afa 0x2f4c47a8be5007e) (w 0x61c2ca83650f32 0xa24143879b01a2 0xc7415181bb071e 0x13417c865b066a)) (q (w 0x3dc12a82950e5e 0x1db438a879d0676 0x2f4c01f404d8c5a 0xc741438365030e) (w 0x1cbc3b6879d05f2 0x17cc446405b84aa 0x16c5c383a70f42 0x16543978255071e))) (q (q (w 0x7442f4833680b7 0x16b446a81fd03f6 0xe1401d8a2d0aa6 0x17c42ca805b0246) (w 0x1bdc432871514ee 0x16e3ad804d027a 0x2042b888d30b61 0x1e8419e82f9050e)) (q (w 0x17ba04ac123070a 0x25451c89690b8a 0x256091803b0e2a 0x185c30d820117d1) (w 0x162c04a82ab076a 0x5844e589651456 0xec3d0879908f2 0x1c543ce8123070a))))))) (q (w 0x256397818b0eda 0xfc0af81630a01 0x240c1c7831301a2 0x62c04a82550376) (w 0x1db43ce805b0f36 0x4f437b8865024a 0x16e397875b009a 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,6980034645),(1,77078097870500591034949703),(2,1335399),(3,1805979735667294212),(4,1237125),(5,139649050722388),(7,119860593524869),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(13,562985690770677777),(14,9335083872346448502804),(15,3837138962656239099909),(16,106114214182964),(20,515044718053547161499015979150),(21,16980287575),(22,134154714497157),(23,73752776990693435527897236),(24,1098998719897116820),(25,16912449588),(26,1139527266909978676),(28,16913170556),(29,125906430115892),(30,5838544903),(31,32038969428721474224758790),(32,309514329593276516652047204374),(35,4095636594410358423596),(36,101165808386183),(38,140200685862998),(39,15100207189),(40,8322211925),(43,123709353918621),(45,1148510270936236096),(46,572015433302425665),(49,16979255381),(50,828750302903599156),(52,1148524018724380724),(56,1076487319165960318),(57,779210707002597512),(58,66498484090639526938181777),(59,1573027),(60,1112490274037334068),(61,139103456428220),(62,1787976885251268612),(64,68726725247027),(65,3099179117818564100100),(66,68725584355413),(67,85767678861345),(68,1130504672546816052),(69,32040371597466399393783837),(70,129757473013929),(72,5111741693214895823175421371670629),(75,7748326147773932134452),(78,170158797841039024103484407978871717634080),(80,4612122915423555747869),(81,105007722922001),(84,1148544913673560226),(85,3099179116718851145732),(88,10000425012),(90,9335007370532249829428),(91,1099002018432000147),(92,117107988783156),(93,53332488618047),(94,10537312308),(96,10000310324),(98,14295408692),(99,144296673280162957671179105700873991684135),(100,139102516387973),(101,117108525670452),(102,117107988668468),(107,950360687451996212),(111,8523595798),(112,9335065927774376820823),(114,468401852191678500),(115,68912756696696125531791401),(120,9371648620263943970910),(122,4362412049),(125,120960574447668),(127,1824013929413140486),(128,631425288912419899384035377314),(129,28412966872730374338822148),(130,69827377405997),(131,47834259169287),(132,15089828512195668254741),(134,35738288988177),(137,563003285440143392),(138,4501275802401721557015),(139,4686036002956273950786),(142,1139516820946182196),(143,9003002017000365203508),(145,12953526324),(160,95119098552372),(166,2576128482901506729126833940480006),(167,123709353992352),(168,959367886975164468),(169,302090316577803481804960055340),(172,117110941704244),(173,16980418723),(176,463926289976598566),(181,59380540940356),(182,123709756710964),(183,1819512527936544812),(185,8486533699387809702057),(186,92919806599220),(187,125905424130100),(188,125905692565556),(190,774711505958502453),(191,1026915284316102788),(192,1026913085091250229),(193,1026915284114505781),(200,2150190453584585937943940529537028),(201,563017030140862524),(205,11878801468),(207,70126183868681498664444068),(214,8302034749398522765457),(215,4685941425714160476201),(216,1008923427472744500),(217,85771571437601),(218,9408979014205905846324),(219,468429893160902701),(220,7449518127),(221,56629010014249),(222,15089914069593136472110),(223,1139531666299584700),(224,1013418780763029640),(230,2150158271677774314969489882955825),(231,307041168638452088749129302044),(234,9408708773486836072605),(235,6510272577),(236,959367886438375560),(237,2576175536713881254364135654137900),(238,14647097636781151133702),(239,563003284902903825),(240,102266259734690),(244,563017027993190445),(245,307041168638452088749129244700),(246,68725852823612),(249,1148557008570163286),(251,1139536612759576738),(252,557137400099542536064081305744),(255,138554371768461),(258,2535541388632694783153534759567392),(259,563017030140936269),(261,69825900986415),(263,123709353992340),(265,68725651234869),(267,572025878663061551),(269,58830784634918),(271,959370087072161844),(272,50583239565331),(273,98531513050719486512644174),(274,262463237744544753136515039236),(277,563009332753956893),(278,123709353992244),(280,1144040764491153513),(283,32038895664264827462058000),(284,135255434215631),(286,58337681387905269925814324),(288,102266460979345),(289,140203236532443),(292,76170886951906917381406919),(299,32989308690452),(300,79170609094689),(303,12550823988),(304,12013690932),(305,74357940935334443680751763),(306,8560320695476474413109),(312,134155922612429),(313,103914923008052),(314,846777896022474804),(315,9002857885867223318580),(316,9002857885867223187508),(317,9002839868169239298100),(318,9002857882567748780084),(319,314468810091798112895806906397),(320,123709286785110),(321,9076843046387410395302),(327,106115288604724),(328,106115557187636),(329,12416524340),(331,105565532782645),(332,47833453936662),(333,572025878663045186),(334,4094124070),(335,1035953273654026336),(336,118780872928278789386240038),(337,1148513573766242390),(339,1008892084746895445),(342,17614339910880350967769306588158156806),(347,15100878917),(348,563003285574426692),(358,11327819770381442570396462113670363487287195615238),(359,16980410468),(360,106115557072948),(361,46733271146501),(362,139103523471460),(363,9002853371271070253108),(364,139100906020916),(365,15503843504),(366,16980549684),(367,106115556941876),(368,490947339595644932),(369,1148557005817675862),(371,16443416628),(372,851275997957562420),(373,4501284810151336230941),(374,139100905775156),(375,127558852305022),(376,2576128482901691196567571035996166),(377,468430992672440327),(378,9297771570875368996948),(379,9298010295745312423989),(382,17614299425296560176395397174130966549),(383,12886237286),(387,140203236311079),(388,734167012603887740),(391,8264713360454443352129),(392,8523595835),(394,563003285440004149),(396,16443547700),(397,959367886437589044),(399,14942340133497879494722),(400,17047216301),(403,495453140528439343),(408,120960574963764),(409,1139548159443443764),(412,8275532635339926829490472726577196),(413,1148524018724503604),(419,80273342496835),(420,32040223973969267557703684),(421,864776896872185889),(423,9298023796647515365416),(424,887298196832829572),(425,896305396087570564),(426,950348591616016516),(427,124804368744580),(431,1013416027553972276),(432,123709286776896),(436,4612100396325907300372),(438,68723839246368),(439,17614380569794185001388756693380546564),(440,139648782049372),(441,1035953271506542656),(444,116009349562505),(445,1468220762757849094),(446,572017632728326185),(450,139101173628980),(451,12684009508),(453,131406740709545),(455,3355779079),(460,869298093182582836),(461,954848891298914397),(462,1148541614803345601),(463,15053020595190753755202),(465,923326993851793540),(466,15034212557),(467,1148555359906750654),(468,932334193106534532),(469,9298172439627897766044),(470,959367885767114885),(471,986377388634980484),(472,1148541614736187585),(473,119860593524899),(474,869298643609600052),(475,53332622811168),(476,15089999660526313381934),(477,68727664648261),(478,8154420194583614300213),(483,94294533977181262300711623239246915224621961246457860),(484,139103322153165),(485,70126146709437536547643445),(486,1135037413527888044),(487,1148557005951909974),(488,15101288641),(490,123708011225140),(494,139101106503744),(496,68725987008541),(498,1139534415615606870),(499,1139536612759666850),(501,139101174472756),(508,12396648917279309037584),(513,2576175536713881281387383289954380),(514,2150170652589545835751205056823317),(515,1099005318040682629),(517,123708816728209),(523,1148541615004549206),(525,140204712927451),(527,127008962355252),(530,7822284264151601283133),(533,574473393843658247406673633301),(535,563000534513197076),(536,9298113844446847803421),(538,1031430428882649140),(539,292768064666509353),(541,120960574849172),(544,120960574849181),(545,139102516387892),(546,117112082825268),(551,572025879400980509),(552,123709756670112),(553,16616688747296235092697038377055305734),(554,140203236532400),(555,139653077958782),(556,9335151480773127938100),(557,123709286481948),(559,1013429777154556108),(561,106114147401768),(562,1148553161353314526),(563,436899197472735261),(564,139103656788055),(565,623993719446414914264226988207),(567,126458938425446),(570,16980377696),(571,15369674915),(577,2211045119104011747347490360803356),(578,563009331411722291),(580,314474552710721136029979852844),(588,4612172442925298786324),(592,117111746961556),(594,7121289991448763343008),(595,67625804152854),(599,12953387048),(608,139102449270812),(609,125355600715862),(611,981897982156013608),(612,1148557008704159797),(613,16980426854),(621,12953395366),(623,64379912048927321551708201),(626,563009333223759925),(628,1135012670489198632),(632,1013426475665907752),(635,81922609545268),(638,105015239254048),(639,4501496501875354517541),(640,32038969473756369778688004),(641,92368976977960),(642,1044958821964054664),(643,53332153114644),(647,1139530566720929996),(648,53332421566486),(650,68723839246356),(651,139102516387987),(653,1062977070777794724),(655,9408965512754483560623),(656,129757473153193),(658,9371513496330056687701),(659,262463237744544753136515080196),(661,106115624304809),(662,140204176105638),(664,14905446628855168466976),(665,1139514621251829812),(667,756672912958324776),(668,1071984270166769830),(671,1008885487811174433),(679,1013431976244543645),(691,8560329651540451844118),(692,140203236565127),(693,121502545199169),(694,35738289086493),(699,562985691710398505),(700,81922609561652),(706,38388006918186353922916405),(707,562979093835259945),(708,1135037413527748780),(712,959370087072415796),(713,1648386740299874350),(720,1148557008704381135),(723,1062977069368598703),(724,6510092348),(741,572025876515299369),(742,69827377741886),(749,105560096284736),(753,12886466733),(756,1022420481855488052),(758,1022418281489924148),(763,563000535318700052),(767,454899300049502253),(772,1148555905367113890),(773,8302030245798761267240),(780,981900731069595794),(782,864776898751414333),(785,314474552821518694062750154812),(787,139102449565760),(789,134698496589876),(791,77078319204407881947021516),(792,9408911461309530554439),(795,47834460299284),(796,1335422),(798,11275329576),(800,14295867549),(801,436884902009708561),(802,1751936540138848260),(803,68176902283348),(804,68723839246372),(805,1787965337157812228),(806,117112082309172),(807,1751958533056086060),(808,1769972931565568044),(810,563007134804648013),(811,14905446628856040955950),(813,140200686117036),(815,3318037),(816,77078356160925530475216948),(818,626467786025566774629265080373),(819,9408708773485896532020),(820,67405252188283597323616392),(821,586853704731351955505675550773),(822,139103724937380),(823,125908847075380),(824,572025876515258397),(825,1099008066954502340),(826,1783483730447679532),(828,1819512527466643500),(829,1842030525603495980),(831,1144000075715813441),(832,4685941425713019625513),(833,123705863176220),(834,869298093518225460),(835,6308945990),(836,15101313217),(837,73751743860435316169031732),(839,53332488675393),(840,3318087),(842,14942340130748496445506),(843,1148557008569606196),(846,77077322904563872234111028),(847,3318097),(848,311994440469399473598249353220),(849,80273342496875),(850,1026900988382969956),(851,69827176546369),(852,1099005318040944749),(853,954843394345042004),(854,864771401797632064),(855,1134987379439861884),(856,1143994578694602878),(857,80273342496854),(860,8412706195643724701748),(861,6789185535631103860788),(862,1139511871801630772),(865,1035908187637710950),(867,1008886589873487968),(868,1139527816062410804),(869,1139511871331786804),(870,1144053400016183349),(871,123709823770784),(872,262463237855265752723526688774),(876,9408979012006949699732),(889,15503990919),(896,90713736257586),(905,77078319204407881946759340),(911,6510272597),(917,5839003701),(928,3984965149812410720297),(939,3837377668281373466665),(951,125908377272456),(955,15369773189),(957,5838979122),(958,5839003698),(981,8560329651540653170750),(990,436884902143926289),(994,69827377856572),(999,4362567709),(1000,463924093772251215),(1001,8523849822),(1002,51682885672982),(1003,563009333223923780),(1004,1148524020670759074),(1008,8523849825),(1009,140203706269907),(1010,8254898198),(1012,51682885394454),(1014,4161183766),(1015,5838979125),(1016,1148557009576886492),(1022,126456656355462),(1023,51682885386247),(1025,139103322153153),(1026,131398552559657),(1027,1148557009576755388),(1031,15101313244),(1034,539061437393782748522743209248337298997254),(1035,1139544861513105604),(1037,9003074083391570215081),(1038,2150150837085292667578302660231172),(1041,69827176415297),(1042,6308945939),(1043,127558449938568),(1044,81919253839900),(1046,69822545518633),(1049,15101296800),(1050,3557064724),(1051,139103590645948),(1052,122406174444905658178387972),(1053,1143996227424780340),(1054,262470492037476332793191841836),(1055,16980385949),(1058,869299194305118377),(1059,139103590686896),(1060,139653009899607),(1063,572010485164728400),(1065,8523538485),(1067,436900846203306001),(1074,88517129191488),(1075,8560158546095726952584),(1076,88521222914112),(1078,15503843494),(1081,1139541563179573456),(1093,1139516820946288797),(1095,87970997764241),(1096,69827377725500),(1098,69823350849574),(1099,101164196749333),(1101,127557644689544),(1103,47832111587335),(1105,69823350833184),(1108,1071984268623077543),(1112,69827377741889),(1114,4026966052),(1118,4161183782),(1119,571992889958408224),(1120,95668787273862),(1122,626468995062089370050976153762),(1123,3837377660034230853670),(1124,2150098845719558045365482201071620),(1126,11208220725),(1127,130857454665901),(1128,9298230997419579539660),(1130,9298230997419579277484),(1132,10133946406),(1133,8707876633667238756512),(1135,81919790981188),(1137,7121298999747529801761),(1138,495453140528119846),(1141,68725651431484),(1142,563000536661000252),(1144,1139538264443338916),(1146,55529364168745),(1149,69825297104947),(1151,5839003686),(1153,3557081110),(1157,563000534983155732),(1158,139102516822173),(1161,4362510374),(1163,101166412464276),(1167,53332488675360),(1168,12818563159),(1171,4026966036),(1172,130857454641328),(1175,562996688168656916),(1176,26296571781038489540403204),(1183,127558449922184),(1184,8523849815),(1186,140202833731744),(1187,9076870067985174544455),(1191,572025877857533981),(1193,139105000005820),(1194,69823350931488),(1196,9408911461310067622054),(1198,140204511650014),(1200,454892702778236933),(1203,56631627399206),(1205,140204511649887),(1206,127008694124680),(1208,144296839433669864773165352837227412168722),(1210,562996688168853533),(1212,69827377872958),(1213,4161232934),(1214,69827377684545),(1215,262474118261451777580300820486),(1218,69823350874141),(1219,17282012711237326575327518455906025508),(1221,1148547662855143593),(1222,122407539720160235898421252),(1224,140202833838287),(1228,8389140509),(1229,4362510365),(1231,56628405936150),(1236,60480052568105),(1237,53332421550112),(1239,5838979091),(1241,1026918033095172228),(1242,468430992873930793),(1248,563003285440167968),(1256,2576128490155799620174094575067180),(1257,32947139744644019507281964),(1258,3288719382),(1260,68725651152941),(1261,68725651284027),(1263,3837386693622905561120),(1265,3837386691975785865248),(1267,1148545463832150192),(1273,140203236507838),(1275,56631627014151),(1276,572025876515348512),(1279,468396903785209861),(1280,1148555359436914878),(1282,4362469408),(1284,1112516666678870180),(1286,1148557009711014095),(1288,68725181653069),(1292,12064648055249806393410),(1293,563003286044188704),(1295,14905446628855839596585),(1296,119860593524822),(1297,9408947493957323702462),(1300,468430992873914404),(1301,56631627472937),(1302,1148544912331382946),(1303,139103590383803),(1306,4612140935321771057205),(1307,563003286043754525),(1308,106115355779234),(1312,126455716831366),(1313,562985691710226461),(1316,127557309087877),(1319,9408974512256620175567),(1320,140204712829133),(1324,1026906485336866881),(1325,68726255427661),(1326,56629009989679),(1327,56629211316271),(1329,130300517253180),(1330,1148553160413692102),(1333,3837377666631099293704),(1337,140204712960220),(1338,139105000005852),(1339,1148544911525945506),(1340,1067410293070250052),(1341,1067410293204492356),(1345,123709353894045),(1347,2535563671855448907461402672087084),(1349,69827377856604),(1354,454889953395261476),(1359,1139540463198052540),(1362,15101313184),(1366,140202632265903),(1367,53332622934045),(1368,53332488675357),(1369,7121271971552024608925),(1370,67),(1371,57181517258799),(1372,1148545463832297679),(1376,3837377684775725506565),(1377,140202833731774),(1378,125908377288852),(1382,127556302217379),(1388,69823350874134),(1389,127557309087879),(1390,1013431975707672733),(1391,53330676531248),(1392,6510092336),(1393,572025878663061569),(1394,292763116192899092),(1395,140202632142911),(1397,68723033743380),(1398,14966317181),(1400,46733606690845),(1406,292766964349378577),(1408,463926292795170823),(1409,15369674899),(1412,69823350931504),(1413,140201759989950),(1416,123709957996737),(1418,562985691106394148),(1419,10133946418),(1420,140204712960188),(1423,140203303493808),(1427,436884902144081949),(1429,9076870068535266394247),(1430,53330676531260),(1436,126459138875433),(1438,562985691710398496),(1440,51682885287958),(1442,60480052568102),(1443,17614360195767043513140630773060124676),(1455,563003285440069692),(1458,828750302433935505),(1459,123160269398222),(1460,563000534513369133),(1461,47834259144711),(1464,98531291680769657035685929),(1466,68723839320093),(1467,103912372183072),(1469,1013406682913554568),(1470,1148557009576632508),(1475,140204712976574),(1476,1013416031782633648),(1478,9408979015856448610466),(1479,1035951070872674400),(1481,16912310364),(1485,15101313169),(1486,125908847075538),(1490,56631627259945),(1492,1026943871617933408),(1496,1144030862041161815),(1497,5838782483),(1498,563017029335531597),(1502,139644487000149),(1503,17046446175),(1504,1040471),(1516,1008926177124515936),(1517,139104194724045),(1519,563003286044024861),(1520,12818505781),(1521,69825901010991),(1522,454892702778335252),(1531,562996686692458525),(1533,382841706011574301),(1534,563003286044188737),(1535,14765695109),(1538,140203236565158),(1541,69823350833181),(1549,563017029469773901),(1551,1108016365720846502),(1552,56630687834153),(1558,110621361574201334557949990),(1559,572025877991931983),(1561,68725651497020),(1563,563017030409134125),(1568,68726725025851),(1569,89618654216292),(1570,110016861721360227189096492),(1573,105561505751093),(1580,9408870925062982385760),(1582,468400752277233669),(1585,292763115857453076),(1587,125909182496964),(1588,140203236565190),(1590,140204511649982),(1591,46732801286149)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2746886 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe9c49486071441 0xc7411f859d06fe 0x130c151879b18d2 0x1cbc02d85410a8e) (w 0x11e430d405b8eb6 0x2e3404ac7a10592 0x1c544c585550ae2 0x140207bc0210496)) (q (w 0x5a445e890301a2 0x15c4335850b030a 0x2584179855f0b5a 0x1e743cc854309ea) (w 0x95412582950eda 0x1bdc07b879b0042 0x4d63ad8865027a 0x16b42b8857b0129))) (q (q (w 0x1bdc43281350ab6 0x1d6c010824b027a 0x5741c3852a812b 0x156c0b9819f0cb6) (w 0x3dc010824b052a 0x86026813d0dee 0x1e645a2818509b5 0x2542c5859d0042)) (q (w 0x1bdc02d80f70f36 0x1d6c0268865027a 0x13605f8ac48043 0x2c0c23b83790edd) (w 0x2562ac826480b7 0x3de1e183fd0c31 0x254581842100b6 0xf141f18618812b)))) (q (q (q (w 0x17ac2ae881b0726 0xde421085dd06ce 0x25402d8b0308ee 0x25407b866e812b) (w 0x16e581842100b6 0xe5c1c6806106a5 0x3de0d984e0812b 0x3dc17a842f0df1)) (q (w 0x13ec0308013091a 0x2b1404c804d084e 0x2e741e183f308c2 0x2541fe840f081a) (w 0x2c0c2f5802d0ab2 0xd9c02d844508ee 0x12a4037866480c3 0xd4c1d783570726))) (q (q (w 0x2541e1840d00c2 0x1345ce802d0ab2 0x11dc581805b088a 0x11d2016c3670bd6) (w 0x196c422404d892a 0x108c210861880b7 0x3de0c288fe80c3 0x146a09ac5d11445)) (q (w 0x169c299417194c6 0x5ee3ec863a82e7 0x13a20c6c0510a6d 0xac0c6894108c6) (w 0x250439e419d8e5e 0x6340ce81ad09a2 0x1cf20cec4010e5e 0x11b44e8419f9322))))) (q (q (q (q (w 0x2b0c39e88910902 0x6c195823305f2 0x1cdc393834f0266 0x12bc37683d30e52) (w 0x1b4c397818d0056 0x514367401b833a 0x1c9a0a2c01b092e 0x125c0a2819f12fa)) (q (w 0x6e397818d0036 0x133c2638503041d 0x63431e873d101e 0x6e00d860b0e5e) (w 0x63439387e108c5 0x1cc40eb801b0e62 0x12fc188401b8036 0x6e00d872e828b))) (q (q (w 0x30ca0c6c12512a9 0x720cec83d150e 0x760528bfb0b82 0x29626284cd073d) (w 0x1fb204ec1310139 0x1aa2021c8bd0086 0x12f404e419f86b2 0x237c13e409d8966)) (q (w 0x7f600d84f0835b 0x11c432a809d17f9 0x8ce2c98222813b 0x18a2132c68d0d7e) (w 0xa8e2f985b714f2 0x1020fec1fd0e5d 0x141c49887d5096a 0x1a3c393404180a2)))) (q (q (q (w 0x7f43988471095e 0x6c396872f00a2 0x109c03182808037 0x1e1c26b80e083fb) (w 0x6a070c1fd1006 0xc343f741fd852a 0xbd618285848597 0x1c0a14ac29510cd)) (q (w 0x1e8a18ec39b0862 0xb5219ac79500c6 0x105c40743378a92 0xd0e24a833f94a2) (w 0xd3e0708b770eb5 0x28840b582390995 0x15c42e7860306b2 0x2a7c03d8625037e))) (q (q (w 0x20cc1e48125069e 0x1e8c2f384950f32 0x208a03dc02d0686 0x7cc3d18a750be6) (w 0x21a0dfc0e10eb6 0x1d6c0df8087893a 0x14ca1a1c4ad01c2 0x89c2d8801d0b3e)) (q (w 0xf9437b83ff065e 0x3843ad8715093a 0x228a00ec2ab0af6 0x1d6c46d834f844e) (w 0x7cc3d1857b01c2 0x13b425681be86cb 0x180c1b28a210812 0xb43c3801d14ea)))))) (q (q (q (q (q (w 0x10241a184ec803b 0x90412c41bf803a 0x18140df8a2111b6 0x1d6c38a8a750c06) (w 0x21c00e857b01c2 0x76070875b003a 0x1d6c00e812516ed 0x760f987a301c2)) (q (w 0xd3c2d8858b0c65 0x1bdc1ff81290616 0x254c24e83e50be6 0x15ec3d1801d106e) (w 0x76070875b03e6 0x89c605883f0ded 0x132a043c0e10eb6 0x15042a185b30b2e))) (q (q (w 0x6fe04382da8253 0x2a9441f83ef0051 0x6c08686dd0292 0xc2c1d085830abe) (w 0x3843ad83ff010e 0x4345cd86dc8053 0x23400d80e10eb6 0xc2c01485b107da)) (q (w 0x3843ad83ff010e 0x88c1ad8a188053 0x15c4319816b0bf6 0xa42d985b50b16) (w 0x4a40df84cb09ea 0x1db43ce830b010e 0x743cc80e10eb6 0x16aa014c3ff07a6)))) (q (q (q (w 0x21e2af83ff0716 0x21c2b882b70a11 0x2252043c01d0f32 0x165c29c87a3030a) (w 0x13d426585a106fe 0x1e642af80870b7e 0x21e070875b003a 0xb7441f899b0ded)) (q (w 0xf9451085810fe2 0x21c00d408d8836 0x132c36e854301ea 0x23426885a11736) (w 0x1e1a043c01d0f32 0x634419408d80f6 0x1892086c0870f46 0x43415582bb05ba))) (q (q (w 0xf9427384d50c06 0x21c41f86f7081a 0x434014808c821b 0x1e8a014c0870f46) (w 0x2ad414d40878042 0x48c18d8890811b 0xc8c043808d0f0e 0x11e435c86f6821b)) (q (w 0x6c4091803b08c2 0xc8c043808d0f0e 0xdc4086408d89ae 0xc8c043862d011a) (w 0x2341c287a0811b 0x2341af8796811b 0x6a046c323010e 0xfac13c410d8396))))) (q (q (q (q (w 0x22431d412985ba 0x17242ef82788113 0x6c6125801a831b 0xcea0bbc1770035) (w 0x1438d41bf827a 0x2c4130827a8397 0x88e15c805083e7 0x1aac125c5490001)) (q (w 0x5540df42598d4a 0x50402d41bf8732 0xcec092891e80b7 0xa6e18e808d02aa) (w 0x1e24000805b1751 0x16e04681230536 0xe640aa869d037e 0x9e418c81290b22))) (q (q (w 0x94c3bd41298246 0x97c51c833d05f2 0xe640aa81290246 0x6cc26e4129811a) (w 0x6fe3068789063a 0x23214dc4b90f11 0x212404642b79782 0xadc38f800a8573)) (q (w 0x4a404683990572 0xc641ea89b28253 0xd14342825f04f2 0xe64094814b094a) (w 0xeac26a41298246 0x540a8833b04f3 0xb7c1f5812301ba 0x3b41e886890296)))) (q (q (q (w 0x52c48b80490252 0xe6c30d41518246 0x15c430383a7171e 0x23542d684d3086a) (w 0xaac1da859d155a 0x2c7c1f5803305be 0x28e4168865b0a82 0x23421380010c72)) (q (w 0x18b40a881290522 0x12b401681be8617 0x1a42ce8aad11aa 0xb4416f83b50fb2) (w 0x54409483eb0066 0xbbc38d431b8616 0x28e418d4343800a 0x18b409482910686))) (q (q (w 0x117419881be8637 0x12b45858b6709a6 0x144c03c8088837f 0xe940df85b10b12) (w 0x1f64034859d155a 0xcc16882df076a 0xc2c0a8812907d6 0x1c42034c1230636)) (q (w 0x28e4034408982b2 0xc2c04481290522 0x1be409386de80d3 0x173407841278366) (w 0x8f415c82f9177e 0xcc16f81230112 0x1a40a8812907d6 0x11c45584089828e))))))) (q (q (q (q (q (q (w 0xb7c4a087af0e0a 0x54409483eb0066 0x226046808900d2 0x2efc15b8a370e09) (w 0xae41f5803305be 0x544044812700d2 0x9e2034c12905be 0x2f4316868907a2)) (q (w 0x1a406280e10296 0x22419d84568113 0x52c0028069018a 0x3c62a380008113) (w 0xca091c01b011a 0xd63c4803507c2 0x31404681231052 0x2aba091c08900d2))) (q (q (w 0x1e2405a829b063a 0x31405e808d1052 0x2d609180690112 0x402d89410461) (w 0x9cc05a805100c6 0x2f4046855f052a 0x2242918069018a 0x14091843500de)) (q (w 0x141c49786f880b7 0x14403480bd0132 0x226046804f082a 0xd202fc05f0035) (w 0x20a427b878d0de6 0x1a4062808d0112 0x2fc017403580b6 0x16e0e3801a805f)))) (q (q (q (w 0x257425689210f2d 0x29dc16d8bd90c0e 0x2d02034c717145a 0x25640c2808981b2) (w 0x1a44f984ad07d2 0x27cc26987970b2a 0x17c4034863b0c0e 0x31c45e40698b2a)) (q (w 0x18ec27e8928811b 0x11e1ef8046816b 0x16ec47d80c78d4e 0x20e01180828247) (w 0x1b6a093c1310a7d 0x5aa094c6dd009e 0x21ca0a3c5730776 0xc820a8c40d0ab2))) (q (q (w 0x205a0b5c487073a 0x11dc1a841b38bca 0x15240458034837f 0x2a0c29080190036) (w 0x3840df86a50b12 0x1acc1a881d30d46 0x1dc1a8408b86c6 0x13c355408b8116)) (q (w 0xd42045c6b30116 0xd6411141c78e2a 0x71c355808b0d8e 0x1dc2aa8acc83a7) (w 0x30bc0ed42318396 0x15cc2de86390806 0x1d5c3a0850d03de 0x15240b2802b0d5e))))) (q (q (q (q (w 0x1dc11881590036 0xd441ac86a3000a 0x74c352808b0d8e 0x1c520acc1bf038e) (w 0x8c400d41bf8446 0x5640df86aa838f 0x22c363835106b2 0x1abc01586b28117)) (q (w 0xea41d183af0a1e 0x6a0acc6af0612 0x14432341bf8abe 0x56e0ad83e683a7) (w 0x116208fc2e7023d 0x47433041db85ba 0x7be50d8050823b 0x6d2118cc1b00a1))) (q (q (w 0x15844e941b5805a 0x9ce2c78326847b 0x1012042c08500a1 0xaf424c4279869a) (w 0x5ce30f81728523 0x6a14ac1631039 0x50400d4245848a 0xa6e2ad801a8283)) (q (w 0x6a15bc5510035 0xa3c00d42b98aaa 0x936126801a851f 0x6a11dc23b0035) (w 0x1bc00d406b80d6 0x19e033801a80df 0x6a0bac1750035 0x65c00d4195832a)))) (q (q (q (w 0x6660cc801a832f 0x6a149c2930035 0x72400d41c38386 0x6e0e2801a8393) (w 0x5fa0e2c1a11181 0x6840be417f8342 0x6060d0818082fb 0xa5a128c1a104a1)) (q (w 0x5dc28e41a18342 0x7f40ea42978632 0x6fc037839285a3 0xb7e1a9808b05b7) (w 0xc263af802d0eb1 0x72c0fe82b90385 0x5540ab800505fe 0xaac47186ac800b))) (q (q (w 0xc5432487fd09c2 0x1b1c0ae815908e2 0x319c08681c907e6 0x1a9414b806f0722) (w 0xd5c04585410a86 0x1aac291800506a6 0x5562428b14800b 0xb6a0e5c5f114c9)) (q (w 0xbfe01684450302 0x120c0c18105bd 0xf2c35681fd0362 0x156435980010a8e) (w 0xbfc35581590302 0x16045835506a6 0x3c60bb80f10d65 0x150c0c0c0010d65)))))) (q (q (q (q (q (w 0x1aac00280f10d4a 0x1b0c1aa808b05fe 0x161ab83530396 0x150c2a382970d49) (w 0x1b0c04581810a82 0x3c61ab83530396 0x171c2bf85a502f5 0x146c50483910d5a)) (q (w 0x1a9403783cb0a3a 0x5642a085430a8e 0xd4c0e586c30116 0x604078800506ae) (w 0x11145d282da800b 0x14355802d0d4a 0xd5c04581cb0d86 0x2aa002c35306aa))) (q (q (w 0x23e04788eb08f2 0x3c60dc818f0a5d 0x22c0e3835305b5 0x152401686a482f7) (w 0xa5e26f81588373 0x1a940bd81b909bd 0x15c00c82c9005a 0x1a9202bc1590116)) (q (w 0xb6e0bd802d174a 0x55e0ab886d0765 0x25435883f3109d 0x123c2a98157000a) (w 0x22c22084a108c2 0x8740e24095817e 0xb6c04a86c282af 0x1b1c14b82c90032)))) (q (q (q (w 0x1acc0dc815900ae 0x660bd802d0d4a 0xd403b8355087d 0x22c00c80c505ce) (w 0x1ac462180048033 0x1a8c1a38547022e 0x6040ac80190d56 0x1aca002c0190d56)) (q (w 0x1aac00286c7009e 0x96435940058032 0x5ec00c800509f6 0xbbc1a98534800b) (w 0xae435883570b2a 0x83409140198be2 0x15e144828d04b6 0x13841eb81ed0409))) (q (q (w 0x1ac2045c4dd00ef 0x30dc02b40198032 0x15e2fa83050d4e 0x43204ac2e704f9) (w 0x8ec0f04123848a 0x11c42724159848a 0x1bc0df839482f7 0x6e618f86788303)) (q (w 0x43a0f6c0690eb9 0x81615582bd10d2 0x1d7443481fd01e5 0x1e5c05f806f0e56) (w 0x152415e84de841b 0x1e9a0f6c1ed043b 0x1e9410681ed174a 0x7b623a87ad005a))))) (q (q (q (q (w 0x14e2106c2bb17ed 0xeb2122c3830332 0x20140df425980ce 0x232214bc5b50b62) (w 0x5d413a42db81a2 0x290402d40c18182 0x92c3d242df821a 0x9f404a83190f12)) (q (w 0xa4c0c3828704a6 0x2a543d2424b84ea 0x5040bc8229030e 0x1504000417982ba) (w 0x16440c687890a76 0xdd43d382930be2 0xa640c2818f030e 0x78412f80d911fe))) (q (q (w 0x1c5c180824b02f2 0x5e61008bc10f5e 0x33c149806b01d1 0x4cc4ea82290dbe) (w 0x1ae1958329024a 0x2f43c486370df1 0x1aa074c099018a 0xaac17486f90602)) (q (w 0x80438b80e902f2 0x297c046845280d7 0x10dc0218329135e 0x1ac15e830104aa) (w 0x1eb43d487710eba 0x1a43d7406b88ea 0xb43d2408d9782 0x1e9c5a287a481d3)))) (q (q (q (w 0x25d437c4133805a 0x7f40d88ab302f3 0x1e2400084150a8e 0x1eb438b87a70266) (w 0x1ac01a820108ea 0x1ebc03482110412 0x2972099c06b1782 0x1ac3d3803504aa)) (q (w 0x1ebc03580690266 0x9441a406b9782 0xad414a4027804e 0x95a099c835124e) (w 0xf6c224418f856a 0x2e9407442018896 0xd42a380010f12 0x5e2104c08d0f4e))) (q (q (w 0x6c43c481d5082a 0x1eb438b829f005a 0xd45e087af08ea 0x23610481fd011a) (w 0x43412a82c90e01 0x7b40d881bf0df2 0x1bc04680010f12 0x2f043d784750f5a)) (q (w 0x23610481fd006a 0x6a0bcc06f0391 0xa4c324815d00de 0x2343ae84750f5a) (w 0x6fc0bc41ed837e 0x2343ae80f703da 0x23447f875c82f3 0x1d740938a0483db)))))))) (q (q (q (q (q (q (q (w 0x5e41268227011a 0x5e608d832a824f 0x1eb4046821d0eb9 0x49c074878908ea) (w 0x99c0a940e98f12 0x54e307864902be 0x554620815f0371 0xdd423d844702a6)) (q (w 0x1e9c2158c6911da 0x15042a485470f4a 0xaf40748001082a 0x2f043d787a90ee2) (w 0x2343ae812700d6 0x3012074c4750f5a 0x151c3d287a701ee 0x49c5e087af0a92))) (q (q (w 0x197207bc08d0eba 0x1e22003c0ad000e 0x54e07b8001005a 0x28ac5d989ff0d41) (w 0x1dc4580818b1352 0x3dc093806b1782 0x5ba0aac1530f4a 0x36c01e828d14d6)) (q (w 0x2b432c865f0c8a 0x4d44a3403d9766 0x26bc256844b05f2 0x1c412841d01a6) (w 0x17c401e81850312 0x14342798c1e800f 0x59c4ff8025030a 0x1e9c2f88595000e)))) (q (q (q (w 0x40a987a502aa 0x1ea43b880e901ee 0x1d740938bc10f5e 0xd642224007811a) (w 0xbec11281670a1a 0x10741458289186e 0x17042dc84130b7a 0x2343ae87a90ee2)) (q (w 0x43c484750f5a 0x1ebc2eb81ca807b 0xc1c14640ad9782 0x12b40568a0105f2) (w 0xf4225844906ea 0x3dc0938bc10f5e 0x287c0b7897a807b 0x36401e40ad845e))) (q (q (w 0x1d740938c210f4e 0x62c62c403d811a 0xf43d281ed030a 0xf60938bc10f5e) (w 0x63c0b283c10479 0x9bc63182911216 0x49c003803d057a 0x1eb4046875d00d6)) (q (w 0x5a4285400788ea 0x13e40d9403d8aea 0x6c40fe888a80d7 0x6a402c8236811b) (w 0xfc04d8225118e 0x2f9407282c50566 0x9544b088f502ca 0x14cc1e1851e80b3))))) (q (q (q (q (w 0x18042c08b7d0c42 0x11d43d640db85ba 0x6fc2ca824481d3 0x7840a0810c81ef) (w 0x222025c1950096 0xc8419e41278972 0x23140ad413585ca 0x54e0fb854d0af6)) (q (w 0x55615c81970505 0x120adc18b11c9 0x3e0078013002e 0x4e14d81770a35) (w 0x94200bc5c508c9 0x233c080415f8432 0x5962ca89e70203 0x59e0fe814b0689))) (q (q (w 0x3a0c4c1fd1711 0xa9417b816b128a 0x7540b38189029e 0xd40fe814b038e) (w 0x12c0e141678362 0x53c1d8800e8097 0x133c276416b8296 0xffc0074189890e)) (q (w 0xae40d889e71252 0x120c7c5950486 0x3600a800d0022 0x13ac1ff8487001d) (w 0x460a58b11029e 0x3a00ac4d102d5 0x10340c484ef09a2 0x19c0024195829e)))) (q (q (q (w 0x4320d9c05f0353 0x1d620dcc1f503f6 0x1c3cb41c38bb6 0x72e62587c2838f) (w 0x43206dc0db001d 0xb5c11d804b0352 0x7cc14d80bd0d76 0x6a60bb82930632)) (q (w 0x6420eac1d70f0d 0xa4c01d41ed931a 0x9545b4836883eb 0x5bc0f682fc83ef) (w 0x2cb417d809f156a 0x1a443628232813f 0x277c4f18657037a 0x2c643cc813109ea))) (q (q (w 0x16a415582bd0072 0x1e5c3ce879b0c5a 0x11c403b41bd8002 0x27a0f6c05103de) (w 0x249c45a81e50f3a 0xb4c55a832f03da 0xb8c01c409f8262 0x27c15582bd00a2)) (q (w 0xf2c3d8409f8a86 0x27c26587bf146a 0x27e0df81bd038e 0x1414106813f08b5) (w 0x1bc01481810072 0x27c0df840d009e 0x284425c84d8813f 0x141c3e880250692)))))) (q (q (q (q (q (w 0x10543b180850446 0x1d742a1803908e2 0xd840e186270eb6 0x5ba04fc09f0ec2) (w 0x2c9c57289611072 0x1cac3c341bd8576 0x27c0f7c75903cb 0x48e0a08122813f)) (q (w 0x5740c2829d130d 0x89c195810d0392 0x1db457083031356 0x1e5c4ef89e30002) (w 0x7d43cc84f50526 0x4c4000879b0002 0x70c3cb809f00de 0x6b20fdc001037e))) (q (q (w 0x146c28c83590bbe 0x8aa0d6c5710632 0x192104c45b0c3a 0x2441ca4065827e) (w 0x6fc2068029127e 0x70c03781f50f32 0x40fd879b0002 0xd640b84091813e)) (q (w 0x150c3cc417191da 0x6a600681a883f7 0x88c28380250081 0x7ec3cd420d810a) (w 0x84655a829f041a 0x24404f80fd0352 0x132c0da81fa8433 0x5c2031c00d00c6)))) (q (q (q (w 0x56412f82770556 0x71c149810d063a 0x5dc01c800d00de 0x22a0dac5410632) (w 0x84418e82c3026e 0xe455a81b5053e 0x24404f821900c6 0x3f43aa820c80c7)) (q (w 0x22c55886f08117 0x1d6c3ae876708e2 0x18e04f80630c4e 0x11bc2a181f50f31) (w 0x27c0488063009e 0x1bc149806480c7 0x1e240ea875880cb 0x15416f408b80c6))) (q (q (w 0x150c514405580b6 0x1540ae81770f16 0x103449f818106b2 0x6fc031878d0116) (w 0x16e04f829300de 0xa2a031c2ab0359 0x5740c28835112e 0x954037810d0392)) (q (w 0x16c0fe81b1037e 0x52c28281c08117 0x2460df806f03fa 0x16e02d808b0069) (w 0xcac02181e70559 0x4c41818ae10406 0xaac59640439226 0x14b40078491100e))))) (q (q (q (q (w 0x2bc40c2837f0982 0x2f6c17c88bd0992 0x14401c8797170e 0x22e02d82b90b2a) (w 0x22c15e8315038d 0x152c1ad88148117 0x4240ee86930d6a 0x11c4083842d03ee)) (q (w 0x189c3ad8767082a 0x1d543b1875d0386 0x22e02d85230116 0x93431d80a30db9) (w 0x103422a8165044e 0x22c02785950be2 0xd84006805b0572 0x48426e408b8116))) (q (q (w 0x17cc4b5409f8232 0xe4238861309b2 0x16b45c683f30ae2 0x165415c806913ce) (w 0x22c02d800d0362 0x22e02d808b031e 0x640f085a31655 0x3040c6825f0282)) (q (w 0x2f40ed86cb0d7a 0xa4c2f8862d05da 0x15c41ac87d68147 0x5dc18c85190a3a) (w 0x722060c2b709f2 0x3f615c823b032e 0x83409b82c303d9 0x12b405182a68213)))) (q (q (q (w 0x14401c860112ba 0x16c15c808b001a 0x78413180188147 0x9c420381551572) (w 0x13e420f81770632 0x3dc15c85f10c5a 0xcb44d581cc8033 0x12b41eb8a0105f2)) (q (w 0x4c452d84dd09c2 0x18345c98ab50f32 0x42207bc47113b6 0x182407b4109956a) (w 0xa4c037812301fa 0x22c00680c10212 0x28c238805b0572 0x137409280f28183))) (q (q (w 0xa4c23885070132 0x3043ad84b900de 0x28e0e3808b0146 0x49401c83f31381) (w 0x1a4333811d13ce 0x28c14781b10572 0x22c02d85f1001a 0x28e50680da80d3)) (q (w 0x82200cc00d0031 0xd8405a81250222 0x10242d58571009e 0x31b40ff82a9054a) (w 0x5942d58159079a 0x3c2048929119e 0x28c01c8019149e 0x342ca82b90486))))))) (q (q (q (q (q (q (w 0x1a4045805b0be2 0x1a602d8069031e 0x28437a408b83ca 0x6c45c682d10f26) (w 0x1e24006808b0eb2 0x1a43c3805b0572 0x22c0c781ee8117 0x1e22045c06900b6)) (q (w 0x1fa205ac06903aa 0x1024144816512d6 0x293c22f80d90606 0x2d412180190146) (w 0x22c3c382b90be2 0x66034800d00b6 0x22c00c80350eb1 0x4ec03a401980d2))) (q (q (w 0xad42fc819280d3 0x192c109867480eb 0x10da045cab50442 0xc0c0c387ed05b6) (w 0x28e12a838f1226 0x2d612e84190b85 0x30612a80e5007d 0x95444f80ab0265)) (q (w 0x1f400f81aa8157 0xf3c01c401f850a 0x2da4170817a80fb 0x11c46228b5e81b7) (w 0x58456083c681cb 0x26a451584f512ce 0x1c7c01040f78316 0x1e5a088c3030213)))) (q (q (q (w 0x4440e341198002 0x4760f8817c8223 0x31b422a85530201 0x82080c40d0b2a) (w 0x4460888303009e 0x342a3810108dd 0x88411241018032 0x2e4c55a88bd00ea)) (q (w 0x1d82090c60d08e2 0x15a40ab4141806a 0x2b7c3cb4157980a 0x59600081110042) (w 0x161a0bdc0010041 0xaf4194418d84aa 0x16540ad846e831f 0x9f20adc0190b16))) (q (q (w 0x69c129815d017a 0x8e20cbc18b050e 0x90c4ae845f0bae 0x5c0cb846f0be2) (w 0x18740c7812515ba 0xcb415580290072 0x56c19180010652 0x5e08881650032)) (q (w 0x3d409480bd00d1 0x63c00b84170936 0xaac01480390c3a 0x44400c81650652) (w 0x401083230002 0x2045da823c802f 0x42457081c680d3 0x151c23740bd838e))))) (q (q (q (q (w 0x44605e80170032 0x4440abc1570f31 0x152405e804f0202 0xfe200bc019002e) (w 0x1adc07283250226 0x276c33c864f0d3e 0x4c41fc40bd88e2 0x31bc55a80a281cb)) (q (w 0x2640858b648147 0x267c49386f7019e 0xc8c0008af10342 0x12b457341018556) (w 0x14cc37b82a7164e 0x29cc15581010d2e 0x8d436e800d1632 0x40600080170032))) (q (q (w 0x2b0435f836f0541 0x28ac4d484f50b26 0xe40c581010f32 0x8bc074879b0f3a) (w 0x2ad400b862d0452 0x401080010032 0x89404f89028203 0x31bc03a82210242)) (q (w 0x27643068b93156a 0x296c072407588e2 0x276c50f80bd0d3e 0x18345c982350452) (w 0x5c04fc47113b2 0xfd419c40e58032 0x2ec11b867b07ee 0x18345c98ab5061a)))) (q (q (q (w 0x1a205dc47113b2 0x1a62dd85c104b6 0x2adc03480bb050d 0x1a623889d90316) (w 0x2adc0348a5b01ed 0x2e4c03a80e50282 0x6400b862d08e2 0x408087970c1a)) (q (w 0x1d6028879a80d3 0x276411a82290179 0x1d405dc10908e2 0x151c2a481c70f76) (w 0x1a600b801900d2 0x12b4153856b0665 0xe4300895d0146 0x6400080690f3a))) (q (q (w 0x8203ac0e902f6 0x400b8019013e 0x1f203ac11900ea 0x1a4028852302ae) (w 0x1a600c80750a92 0x18342388b930175 0x5c03a854900d2 0x29ea034c1c70032)) (q (w 0x11bc07b829706b6 0xcdc16a841108aa 0x1e7401c8129003a 0x89c31682350452) (w 0x64034804f002e 0x1d6034804f0042 0x50c277840b082d 0x27e4cc86f680fb)))))) (q (q (q (q (q (w 0x104403a804f00fa 0x5c00c82350252 0x1a4027802100d2 0x8bc160832e802f) (w 0x1a605685308043 0x144434a84b510ad 0xc040b78675003e 0x190c3de81df0562)) (q (w 0x7e09c8021046a 0x5c0c588ff0f0d 0xc14c40218032 0x1df406c81850fd2) (w 0x17c4181878711fe 0x5c010878d0b2a 0xd406c899e8007 0x6400b80030eb2))) (q (q (w 0x6600b878d0f0e 0x175c303823909a5 0xd45f089f3074e 0x16542f880030eb2) (w 0x8600b87870032 0x3401080a90031 0xe00b80030eb2 0x1da00bc48d001d)) (q (w 0x4dc1618bdf08f2 0x8618185768033 0x1203ac243001d 0x1bc44d40778186) (w 0x28e007807d837e 0x249a054c1310695 0x192a056c83503d6 0x4ec44740bb81a2)))) (q (q (q (w 0x1d742388766817b 0x19a2072c7590187 0x340f040e987de 0x406006853281ef) (w 0x7e2084c00d0db1 0x341bc4111801a 0x46600682408227 0x5ca017c00d005d)) (q (w 0x340ac4121801a 0x12e006804a8253 0x2ea006c00d02a5 0x124c00740bb81aa) (w 0x2244241861481ab 0x2412c41398bea 0x2608681350306 0x165438981b90b59))) (q (q (w 0xbe431841358362 0x9a20a0c44d030a 0x9540698311052a 0x1841c08ada81a7) (w 0x1da0a1c1bf00fa 0x28d406d40778166 0x17dc05382bd11da 0x1b4413640a788e2)) (q (w 0xb43db40b384d2 0x54e01687b881b7 0x1bda0abc4cb0f7d 0x1d6a0acc7030056) (w 0x1f2a070c7a101c2 0x39a0adc4570056 0x1d9a073c5610aca 0x5e4411416587ba))))) (q (q (q (q (w 0xaf42fa830515b2 0x5e24f801682e7 0x1e5a0bcc4ff04d1 0x2ad402e40e181c2) (w 0x60e0e9879c82f7 0x1e8a0c7c0030669 0x11d4015804d067e 0xc3ca404d831e)) (q (w 0x293c24380d4832f 0x3560df802d101e 0x19d20d5c2810eb5 0xa407040bb8176) (w 0x2dea014c1c70f42 0xfec1ca41ad849a 0x3e408741b586fe 0x90c05140af815e))) (q (q (w 0x1d6c17a87a30006 0x2ad40378091036a 0x71c014879b0572 0x6b2087cbc10147) (w 0x4b40aa86e900fe 0x10f41b685c50b92 0x184121848702b6 0x1f403b837f001e)) (q (w 0x65c03786f312da 0x28c003810f009e 0x1da41bf807480ff 0x1bc048896d00fa) (w 0x43c03f804f032e 0x28a03ac0a3000e 0x14c29d407f8e56 0x2bac37840538332)))) (q (q (q (w 0x1f0204cc099017e 0x1fc3b0894102ce 0x1d423784cb02ae 0x75c003c0a3000e) (w 0x1a03fc52300eb 0x1fc3ce80438086 0x20c135407f8a46 0x1fc04340a384d2)) (q (w 0x8c3ff8102821f 0x40e12a826b04d2 0x4b600380a10972 0x3643f7897f1205) (w 0x1c12a84b90ffe 0xad4163876302ab 0x4320b3c427025a 0x4d60d881350016))) (q (q (w 0x1bfc09ec13d03b1 0xad40b381fd02aa 0x1c050812d058e 0x4d2096c06f084e) (w 0xae4096876703fa 0x43c015802d00de 0x43e03f84270a46 0x1f8400341359782)) (q (w 0x1d6a0aac10f0a46 0x2203fc13500fe 0xae43d081fd0362 0x55403f802d00de) (w 0x2609a810f0c5a 0xc3ca80a70ed1 0x8c4201407f84aa 0x1d643ad8415010a))))))))) (q (q (q (q (q (q (q (q (w 0x2ad403f85f505ea 0x10c313407f9896 0x1c03f80390306 0x1e8a021c0090a46) (w 0xc03fc7950e3e 0x1e0048523000e 0x7f40d888cd0391 0x10c03782b9000e)) (q (w 0x1c03a8760800f 0x10e25c86868013 0x81a03ac323010d 0x14441bb839f0b72) (w 0x364021867b0892 0x3c401e82cb0972 0xdcc18480a789ea 0x72c0168427156a))) (q (q (w 0x24003872b0056 0x43e341819481e3 0x2bac4b0809b0321 0xf416580d9021e) (w 0x1da41b9830909ea 0x9542138ab50ec6 0x1c004872b005a 0x1d9a004c0f1038e)) (q (w 0x2601580090e56 0xac003812d0f7d 0x1bfc2a180a6807b 0x28655a80a10df6) (w 0x2460048091038d 0x209423383b712e1 0x1c0c25c80430256 0x244050818301b6)))) (q (q (q (w 0xc8c0fe813d007a 0xb412a802b0012 0x66c00d400980de 0x8c0df8b47030a) (w 0xaf428a88b502ba 0xbcc3ce806f156a 0x9543ad85ff09ea 0x1e6c01687990a86)) (q (w 0x6f200dc0070012 0x8e12a85ff156a 0x170c19582ab0545 0x104c1ac81310606) (w 0x564251890d0882 0x1e8402685e70046 0xbcc3ce875b0036 0xb43cc854309ea))) (q (q (w 0x1c004879b04aa 0x2f04004c00900ea 0x5e41ef82788037 0x249c2e689790ae6) (w 0xc1401687990f8a 0x17d43ce842704aa 0x1e740bd4023857a 0x6c0118008807b)) (q (w 0x15cc13c81788047 0x113c3e984cd124e 0x4f43cc86f70592 0x109c12a802d00de) (w 0x7f400485f50f3a 0x8e00d80230eb6 0x1451083fd0285 0x128428b890d0062))))) (q (q (q (q (w 0x26140ac80bf0192 0x8c3d080090bce 0x5a405d404d8036 0xfc4b0814501be) (w 0x7f409e86f7177e 0xbcc026875b01c2 0x1e642a184f50416 0x2ad412a802d00de)) (q (w 0x1e6c3ce80090c5a 0x2600d8023000e 0x1e5422b8bbd038d 0x2f04003800900b6) (w 0x2cf408a8ad88037 0x25e423d858d033a 0x95455a81050c2e 0xc1415e85f517c6))) (q (q (w 0x16c3d1879b0f3a 0x6c0048787000e 0x6ac08b81c68047 0x1e743c38ab50046) (w 0x2402d801b0f46 0xf43d14023800e 0x1c004805b0036 0xf600d80230052)) (q (w 0x12fc13f808d0981 0x1e1c02d87a3156a 0xe431380070f3a 0x6c01e802301c2) (w 0x267c3b040078012 0xacc1754009800e 0x304068814d0bfa 0x95418b838f0512)))) (q (q (q (w 0x28a00dc007156a 0x2b43f680d1059a 0xc5c1c787e1028a 0x1c41682550036) (w 0x1e8a00dcab500ba 0x11d2011c80702f6 0x5642f38023005e 0x15b415583bd0f42)) (q (w 0x1c18184370efa 0x6840b282550306 0x6a011c427000e 0xb3201ec183084e) (w 0xa5445a88350166 0xb2c25c8313104a 0x60c0038ab50fde 0xe3c01e808704aa))) (q (q (w 0xc8c12a8427000e 0x214c070403d8046 0x52c0ca403f8646 0x71c070803f02b6) (w 0x8e0118323007a 0x843ad403d8fc2 0x2dc42254021800e 0x267c481808f0346)) (q (w 0x20c0b18691096a 0x2c5400c816f0206 0x2ad42bb82bd0a2a 0x1c12a889f031a) (w 0x1d7c013850c807f 0x31a405582950b7a 0x241ba88250892 0xb2c25c83e10626)))))) (q (q (q (q (q (w 0x1da43f780d90086 0x1c6258021007e 0x2601e84270046 0x1d7c049820511e9) (w 0x3b402485eb01ba 0x1bc43418497005e 0x2640e380070342 0x30404d8294804f)) (q (w 0xb2c189802715d6 0x95444f8ab50fde 0x312c00480210e56 0x21a004c023000e) (w 0x215a010c3230fc2 0x81c11b883d025e 0x8942dc813318ba 0x240c2888449104a))) (q (q (w 0x36416584b90626 0x1c0c68ab50fde 0x39a010c3230042 0x860038021005a) (w 0x840e38aed0021 0xf61918087004f 0x46008801502a5 0x8fc08881950e09)) (q (w 0xaac1a0824f048e 0xbe400888f500b2 0xc8c0038ab50fde 0xf401081c70296) (w 0x460118009004e 0x443e3894502d5 0x9c01081c70296 0x22d2004c0230012)))) (q (q (q (w 0x53411282cf036e 0x132c06885b7001a 0x6ec45e87ed0c6a 0x51425f8c6f0c4e) (w 0xe3c00d805d062e 0x71c12a8007156a 0xc01c83350306 0x1f8403f400d8012)) (q (w 0x240e3800d0006 0xe43668028801b 0x24001800d09ae 0x115c0b981aa8023) (w 0x440048003001a 0xc006845710a6 0xb416740098012 0x53c0c4800e801b))) (q (q (w 0x460a48411128a 0x1c00485490019 0x15240168798801b 0x2f0400ac0070012) (w 0x12e40a080888037 0x165400a80d90fde 0x2ce42a4801b02a6 0x6e0038009005a)) (q (w 0x83c317894102a5 0x2ce4379840d00ee 0x3406d8541005a 0x5400380090a92) (w 0x149a006c01b038e 0x5f445e87ed03c6 0x31bc18b814506d6 0x2ad43c3806b0cda))))) (q (q (q (q (w 0x242a381570306 0x1c0068039031e 0x2cc0f181ce802b 0xbc41b5817d01a6) (w 0x20941888567060a 0x1eac44f806b0cda 0x2ad44168015096e 0x151c0ab81830a82)) (q (w 0xe40c780070012 0x211a00ac255001a 0x71c3bb866d023a 0x151c01c8157002a) (w 0x5600680070012 0x1e743c381170f45 0x6e0068003156a 0x6c5d887e10029))) (q (q (w 0x6e00a800d0006 0x115c2e589410355 0x1c00a801b038e 0x22a00ac00d0006) (w 0x41c0e3821708e2 0x13c6378039020a 0xb3c3cc87b9082a 0x152400a878b0f66)) (q (w 0x3400180070012 0x1c16c8a2e800f 0x3600381f48013 0x1c13080b904f5) (w 0x27e406388b0802b 0x47a00dc5f5117e 0x2a2a010c007092e 0x1c149402380c6)))) (q (q (q (w 0x12c0588004804f 0x40416c80370476 0x23c400985e90bda 0x1c14d81770af6) (w 0x1403382de8027 0x1c141618170806f 0xc02e87a2807b 0xfe55a802d0f3a)) (q (w 0x1d6407280230325 0x1c2fa84d7005a 0x1c01a875a8047 0x1e5201fc03f0087) (w 0xcc18e8ae3007a 0xa6c01381a90026 0xfc016800302ee 0x1eac234403d800e))) (q (q (w 0x12e18281af0093 0x156402585470091 0xb45718039060a 0x80407f816e8093) (w 0x129c1608b6b0fca 0x184c30d80811262 0x19cc2838571004a 0x10b42a383590f82)) (q (w 0xcc20a80010032 0x63c3ca87c70a4a 0x2ad418c803d0092 0x1c01f802d0006) (w 0x189c0bb8022804b 0xc3b481c30a82 0xb401a875900a2 0x67c3b04023800e))))))) (q (q (q (q (q (q (w 0x8c2a3842d1516 0xc3b481c30632 0x1d640618051082a 0xb401a862709ae) (w 0x8e012803f000e 0x6a42a381af0f0d 0xb401a8759032e 0x2bf436d4025800e)) (q (w 0x10940868227049a 0x7cc01b803300be 0x5dc14d82930026 0xd43ac85230632) (w 0x1c01680250dea 0xf61828b748027 0x162c01e81510065 0x9437a801306fa))) (q (q (w 0x1d640118789032e 0x4e003802d006a 0x2407b859902a1 0x26003841f0066) (w 0x2c2422f82ab015d 0x4fc0c281a510da 0x21b445481c4804b 0xf62cb83ff0de6)) (q (w 0x1e34004897d0f0d 0xd43ac81970026 0x1c011802d0f12 0x4e00382768013) (w 0x9d201fc00704f9 0x1c0654049800e 0x13600380cc8097 0xb9a02cc00704c1)))) (q (q (q (w 0x1c18c405b800e 0x18e003825e80bb 0x1112033c0070661 0x1c080406b800e) (w 0x1de00385ec80eb 0x193203fc0070c55 0x1c3454081800e 0x22600380968107)) (q (w 0xd2045c0070885 0x1c41d4035800e 0x23e0038590811b 0x87a048c00701f5) (w 0x1c06b4093800e 0xce0038032812f 0x8b204cc0070af1 0x1c364409b800e))) (q (q (w 0x28e003816c8143 0xb5a053c0070189 0x1c01d40ab800e 0x2b600381208077) (w 0x5da03cc00700f1 0x1c02040af800e 0x2c600381748083 0x6a2059c00703e5)) (q (w 0x1c03240b9800e 0x2ee003812280cb 0xa2003c0070129 0x25600480510046) (w 0x2bc37c847f02e1 0x18c00982ab104e 0x17c08680550252 0x9c05c80b3006e))))) (q (q (q (q (w 0x2bc291802300ba 0x4e04a80090536 0x10ca011c023038d 0x122432583bb13fe) (w 0x96c0228a870cea 0xa340f480b50b82 0x163c2c68529112a 0x17d4182837d0d02)) (q (w 0x151c10d845706c2 0xd401bc18b0006 0x4c011802d156a 0x72009c009012a) (w 0x11a00ec03300a2 0x17344bc82b10582 0x57401f40458c46 0x8a40c382ab034e))) (q (q (w 0xfe18280450c46 0x3c22d848b0049 0x6140d2886d0ce2 0xd41b0800308ae) (w 0x3aa012c6f3000a 0x11e09f830511b2 0x22407c803d08bd 0x115c2e9804701c6)) (q (w 0x26401a83610006 0x3a01ec6f3000a 0x4fc01e823908a2 0x153427c803b005a) (w 0x1ddc206805d04e2 0x116c30e894e8077 0x16401f80250076 0x9c43bb8099000a)))) (q (q (q (w 0x7455a805d0de6 0xd41b0800308ae 0x1e6c006879d005a 0x4c0118009009e) (w 0x3600187a28013 0x4e001804f0f5d 0x72200ec18f0071 0x8e400740238366)) (q (w 0x6c08d8056804b 0x1db43ce830e805b 0x2c402440398eb6 0xe201dc005009a) (w 0x24c01d4039806a 0x1841c080048077 0x2ffc0c080670122 0x924007403d80fa))) (q (q (w 0x3dc031808e807f 0xae407e80bb00ea 0xe65e08038808f 0x71400381d102fd) (w 0xff4024cadb015a 0x20400b886d06fe 0x242e985d5087a 0x10841b18024809b)) (q (w 0x96033843b0bba 0xff42ef8a490091 0x5c436837f0472 0x5e004804d004a) (w 0x1eda012c02b0ecd 0x1e62024c009059e 0x4e2026cbc10012 0x2dd426280a50772)))))) (q (q (q (q (q (w 0x158c2e6803909ae 0xba027c14712f2 0xe404f805b004e 0x15601c807b0066) (w 0xf7c55a8273009d 0x152418285cd12f2 0x1a027c04d0bea 0x22540ae804b04a6)) (q (w 0xb0c0c381a70dee 0x188c02283250556 0x158c61b804f0036 0x17d402a854912f2) (w 0xe4182807b0066 0x1e213804d156a 0x6e01c84d70051 0xe45ba806508b5))) (q (q (w 0xa600d8007060a 0xe401b802d1161 0x17d461b8323156a 0x1e1c02680290036) (w 0x1e5e08043000e 0x28c04d803f0301 0x6e00481bf081a 0x75c3d2802f14b1)) (q (w 0x1e643dc800300b6 0x1240038009004e 0x9c03781d88053 0x1c6168b44805b) (w 0x6140df8022805f 0x89c32886bf005e 0xafc0498ae113be 0x1bdc3e782ab055e)))) (q (q (q (w 0x8e098879d0a86 0x284011807b0f2d 0xcc0158029004e 0x94c58b80ee8047) (w 0xec02f80a7011e 0x8c00e402f804e 0x1c132401d800e 0xcac155802e8047)) (q (w 0x65a017c3030262 0x7455a802f013a 0x1c01485430f3a 0x1e5c032809e805f) (w 0x8a017c01d005e 0x16242d840238ca2 0x42c1c08082806f 0xff401e8181072e))) (q (q (w 0xb40378031001e 0x12c02d80270c82 0x183400d402d837e 0x65c00e81d7038e) (w 0xa42a1802f0002 0x6c0e3401d800e 0xa600387a28037 0x20407780530009)) (q (w 0x1dc013806f0572 0x16c00a8079012e 0x1f040cb800b011a 0x160038027003a) (w 0x214216835d0081 0x105400985250032 0x1c3dc842700a2 0x2ad401480050012))))) (q (q (q (q (w 0xc0378046800b 0x1400e879b004e 0xb452186f68027 0x1bc18180f3024a) (w 0x9c00987a1014e 0x6a009c0050006 0x4c001802b03ae 0xd43b44005800a)) (q (w 0x28da009c007000a 0x5605486f10972 0x140128005005a 0x21c01a8007032e) (w 0x226a00dc007000a 0x138c00780910366 0x6fc0ca84d1099e 0xd4002875d01aa))) (q (q (w 0x4c043802b0036 0x160038197000a 0x4c00284270005 0x1c01587a2800b) (w 0x1f1c00f87a28027 0x1400387b90a92 0x1cc01b401b8012 0x1ba409d806d0232)) (q (w 0x19044d4858b0036 0x1da43dc80190e0a 0x140038009006a 0x154c03888d08037) (w 0x3c1fe801b0f82 0x1c1432080ab0062 0x1da400980330032 0x2c046803500b6)))) (q (q (q (w 0x2455a87af0f2a 0x27dc1bd4013800e 0x26d45158691051a 0x4dc0b080690606) (w 0x15143ad879d0dee 0xd401580050316 0x5a00cc033038e 0x143cd80a70aa6)) (q (w 0x1fc04580190056 0x65a00bc0490066 0x75c3cc4019800e 0x8a00dc0090ebe) (w 0x1b7200ec30105f6 0xa343de80cf017a 0x13d40c58161003a 0x7600285490f3a))) (q (q (w 0x2b6c0e2821508d5 0x1e6c2a9886d06fe 0xf4c1fe859b003a 0x1d6c0188641001e) (w 0x24025860d00b6 0x62c093401d800a 0x6400d801d000a 0x21b40c28126803f)) (q (w 0x190400781d70ec2 0x7c025805b0062 0x6e00c801b003a 0x1d6c37b861d0f9d) (w 0x71c0eb8014803b 0x6400b801b003a 0x4e01a81c70026 0x153c374811901d1)))))))) (q (q (q (w 0x4fc05580f50226 0x1da402d80b70042 0x28c04d800f006a 0x56c33f8005000e) (w 0x23401a87690f46 0x2e00380130016 0xe242d8815f07e1 0x1f8c2f1806b0b12)) (q (w 0x44561859b149e 0x3c268840d006a 0x2400280a30136 0x2c00980a70212) (w 0x3e213800b8032 0x1ee42a480010019 0x14003800f0016 0x780030012))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H4_R1.H1 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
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
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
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
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h15 h27 h28 h44 h58 h59 h60 h64 h76 h91 h100 h107 h108 h120 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) 60) u64 64)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2746886 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1129,Z2046,(R u121 Z3132 121)⟩,⟨Z370,(R u27 Z1353 27),Z2349,Z3613⟩,⟨Z683,(R u27 Z1558 27),Z2551,Z3956⟩,⟨Z933,(R u100 Z1798 100),(R u120 Z2793 120),Z4100⟩⟩,⟨⟨(R u1 Z39 1),(R u85 Z1168 85),(R u121 Z2096 121),(R Z3205 u128 128)⟩,⟨Z476,(R u21 Z1462 21),Z2373,Z3689⟩,⟨(R u15 Z743 15),(R (R Z1605 u79 79) u91 91),Z2593,Z4014⟩,⟨Z989,(R u101 Z1889 101),Z2849,(R Z4131 u107 107)⟩⟩,⟨⟨(R u1 Z92 1),(R u120 Z1218 120),Z2168,(R Z3262 u128 128)⟩,⟨(R u76 Z499 76),Z1515,Z2394,Z3821⟩,⟨Z817,(R Z1656 u128 128),Z2647,Z4037⟩,⟨Z1036,(R u37 Z1913 37),(R u57 Z2928 57),Z4153⟩⟩,⟨⟨(R u100 (R u76 Z176 76) 100),(R u121 Z1271 121),Z2329,Z3420⟩,⟨(R u76 Z597 76),Z1539,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3910⟩,⟨Z896,(R Z1735 u36 36),(R u37 (R u21 Z2710 21) 37),Z4072⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u37 Z1973 37),(R u121 Z2944 121),(R u85 (R Z1075 u69 69) 85)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u21 Z1140 21),(R u120 Z2051 120),(R u121 Z3144 121)⟩,⟨Z405,(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),Z2358,Z3639⟩,⟨(R Z695 u142 142),Z1562,(R (R Z2562 u58 58) u178 178),Z3984⟩,⟨(R u27 Z944 27),(R u100 Z1847 100),Z2804,Z4115⟩⟩,⟨⟨(R u65 Z62 65),Z1187,Z2124,Z3209⟩,⟨(R Z480 u12 12),(R u85 Z1487 85),Z2379,Z3746⟩,⟨(R u15 Z780 15),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2606,Z4020⟩,⟨(R (R Z1013 u28 28) u148 148),(R u101 Z1894 101),(R u120 Z2895 120),Z4135⟩⟩,⟨⟨(R u65 Z116 65),(R u120 Z1224 120),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3319⟩,⟨Z503,Z1519,(R u15 Z2400 15),Z3866⟩,⟨(R u76 Z821 76),(R u37 (R u1 Z1666 1) 37),(R u60 Z2662 60),Z4042⟩,⟨Z1040,(R u101 Z1937 101),(R u121 Z2932 121),Z4161⟩⟩,⟨⟨(R u100 (R u76 Z182 76) 100),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2335,Z3493⟩,⟨(R u76 Z612 76),Z1543,(R Z2483 u108 108),Z3917⟩,⟨Z901,(R u100 Z1753 100),(R u101 (R u85 Z2736 85) 101),Z4078⟩,⟨(R u21 Z1080 21),(R u101 Z1995 101),(R u121 Z2979 121),(R u21 Z1080 21)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u21 Z1144 21),(R u120 Z2057 120),Z3168⟩,⟨(R Z429 u137 137),(R u76 Z1432 76),Z2365,Z3649⟩,⟨Z721,(R u15 Z1569 15),Z2579,Z3996⟩,⟨(R u27 Z956 27),(R u100 Z1867 100),(R Z2829 u56 56),Z4119⟩⟩,⟨⟨(R u65 Z67 65),Z1194,(R (R (R Z2141 u44 44) u58 58) u170 170),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u76 Z488 76),Z1504,Z2385,Z3773⟩,⟨(R u15 Z787 15),Z1634,(R (R Z2618 u59 59) u179 179),Z4025⟩,⟨Z1018,(R u101 Z1901 101),(R (R u120 Z2909 120) u128 128),Z4141⟩⟩,⟨⟨(R u65 Z128 65),Z1229,(R u37 Z2287 37),Z3325⟩,⟨(R u27 (R u15 Z524 15) 27),Z1527,Z2416,Z3899⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 (R u65 Z1692 65) 101),Z2677,Z4048⟩,⟨(R u85 Z1060 85),Z1957,(R u121 Z2936 121),(R u85 Z1060 85)⟩⟩,⟨⟨Z284,Z1325,Z2341,Z3517⟩,⟨(R (R u76 Z616 76) u108 108),Z1547,(R (R Z2487 u108 108) u128 128),Z3946⟩,⟨Z920,Z1758,Z2753,Z4085⟩,⟨(R u85 Z1103 85),Z2009,(R u121 Z3036 121),(R u85 Z1103 85)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u85 Z1158 85),(R u57 Z2074 57),(R (R Z3183 u58 58) u190 190)⟩,⟨Z459,Z1447,Z2369,Z3665⟩,⟨(R u15 Z730 15),(R u15 Z1573 15),Z2589,Z4002⟩,⟨Z972,(R u37 Z1873 37),(R u120 Z2839 120),(R Z4125 u107 107)⟩⟩,⟨⟨(R u65 Z71 65),Z1213,(R Z2164 u108 108),(R Z3258 u128 128)⟩,⟨Z495,Z1511,(R u15 Z2389 15),Z3813⟩,⟨Z797,Z1646,Z2643,Z4029⟩,⟨Z1022,(R u37 Z1908 37),(R u57 Z2924 57),Z4147⟩⟩,⟨⟨Z147,(R u57 Z1245 57),(R u101 Z2307 101),Z3412⟩,⟨(R u27 (R u15 Z531 15) 27),Z1533,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3905⟩,⟨(R u85 (R u65 Z873 65) 85),Z1712,(R u120 (R u100 Z2685 100) 120),Z4068⟩,⟨(R u85 Z1066 85),(R u37 Z1961 37),(R u121 Z2940 121),(R u85 Z1066 85)⟩⟩,⟨⟨(R Z297 u69 69),Z1337,Z2345,Z3524⟩,⟨Z651,Z1553,(R u121 Z2516 121),Z3952⟩,⟨Z927,Z1785,(R Z2777 u56 56),Z4091⟩,⟨(R u85 Z1108 85),(R (R Z2034 u36 36) u56 56),(R u57 Z3112 57),(R u85 Z1108 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u21 Z1130 21),(R u120 Z2047 120),(R u121 Z3137 121)⟩,⟨(R Z377 u136 136),(R u27 Z1355 27),Z2351,Z3632⟩,⟨Z684,(R u27 (R u15 Z1559 15) 27),Z2553,Z3959⟩,⟨Z934,(R u100 Z1801 100),(R u120 Z2794 120),Z4101⟩⟩,⟨⟨(R u1 Z43 1),(R u85 Z1170 85),(R u121 Z2100 121),(R Z3206 u128 128)⟩,⟨Z477,(R Z1470 u157 157),Z2374,Z3694⟩,⟨(R u15 Z744 15),Z1606,Z2594,Z4016⟩,⟨Z990,(R u101 Z1890 101),Z2850,(R Z4132 u107 107)⟩⟩,⟨⟨(R u1 Z102 1),Z1219,(R Z2169 u108 108),Z3263⟩,⟨(R u76 Z500 76),Z1516,(R u15 Z2395 15),Z3823⟩,⟨Z818,(R Z1657 u128 128),(R u60 Z2649 60),Z4039⟩,⟨Z1037,(R u101 Z1933 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4158⟩⟩,⟨⟨(R u100 Z177 100),(R u121 Z1280 121),Z2330,Z3488⟩,⟨(R u76 Z599 76),Z1540,Z2465,Z3911⟩,⟨Z897,(R u100 Z1749 100),(R u37 (R u21 Z2716 21) 37),Z4073⟩,⟨Z1076,(R u101 Z1985 101),(R u121 Z2945 121),Z1076⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u21 Z1141 21),Z2052,(R u121 Z3150 121)⟩,⟨(R u1 Z408 1),(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),Z2359,Z3641⟩,⟨Z713,(R u15 Z1563 15),(R (R Z2563 u58 58) u178 178),Z3988⟩,⟨(R u27 Z945 27),(R u100 Z1857 100),Z2806,Z4116⟩⟩,⟨⟨(R u65 Z63 65),Z1188,Z2135,(R Z3210 u128 128)⟩,⟨(R Z481 u12 12),Z1500,Z2380,Z3756⟩,⟨(R u15 Z781 15),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2610,Z4021⟩,⟨(R (R Z1014 u28 28) u148 148),(R u101 Z1895 101),(R (R u120 Z2906 120) u128 128),Z4136⟩⟩,⟨⟨(R u65 Z117 65),(R u120 Z1226 120),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3321⟩,⟨Z504,Z1520,(R u15 Z2401 15),Z3868⟩,⟨(R u76 Z822 76),(R u37 (R u1 Z1672 1) 37),(R (R Z2670 u36 36) u56 56),Z4043⟩,⟨Z1041,(R u101 Z1938 101),(R u121 Z2933 121),Z4167⟩⟩,⟨⟨(R u76 Z184 76),(R (R (R Z1311 u28 28) u58 58) u154 154),Z2336,Z3495⟩,⟨(R (R u76 Z613 76) u108 108),Z1544,(R (R Z2484 u108 108) u128 128),Z3942⟩,⟨Z903,(R u100 Z1754 100),(R u101 (R u85 Z2742 85) 101),Z4082⟩,⟨(R u21 Z1081 21),(R u101 Z1996 101),(R u121 Z2980 121),(R u21 Z1081 21)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z1154 u151 151),Z2064,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u65 Z443 65),(R u76 Z1434 76),Z2366,Z3651⟩,⟨Z723,(R u27 (R u15 Z1570 15) 27),Z2580,(R Z3997 u107 107)⟩,⟨Z959,(R (R u100 Z1868 100) u108 108),(R Z2830 u56 56),Z4122⟩⟩,⟨⟨(R u65 Z68 65),Z1196,(R (R Z2142 u58 58) u170 170),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u76 Z489 76),Z1506,(R u15 Z2386 15),Z3774⟩,⟨Z791,Z1635,(R (R Z2619 u59 59) u179 179),Z4026⟩,⟨Z1019,(R u101 (R Z1904 u69 69) 101),(R (R u120 Z2910 120) u128 128),Z4142⟩⟩,⟨⟨(R u65 Z129 65),Z1235,(R u37 Z2290 37),Z3327⟩,⟨(R u27 Z528 27),Z1529,(R (R Z2430 u79 79) u107 107),Z3900⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 (R u65 Z1698 65) 101),(R u120 (R u100 Z2679 100) 120),Z4049⟩,⟨(R u85 Z1061 85),Z1958,(R u121 Z2937 121),(R u85 Z1061 85)⟩⟩,⟨⟨Z287,Z1331,Z2342,Z3519⟩,⟨(R (R u76 Z617 76) u108 108),Z1548,Z2488,Z3948⟩,⟨Z922,Z1763,Z2770,Z4086⟩,⟨(R u85 Z1104 85),Z2011,Z3105,(R u85 Z1104 85)⟩⟩⟩,⟨⟨⟨Z35,(R u85 Z1159 85),(R u57 Z2076 57),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z465,(R u21 Z1449 21),Z2370,Z3666⟩,⟨(R u15 Z731 15),Z1583,Z2590,Z4004⟩,⟨Z981,(R u37 Z1875 37),(R u120 Z2840 120),(R Z4126 u107 107)⟩⟩,⟨⟨Z87,(R u120 Z1215 120),(R Z2165 u108 108),(R Z3259 u128 128)⟩,⟨(R u76 Z496 76),Z1512,Z2390,Z3816⟩,⟨(R u76 Z814 76),Z1653,Z2644,Z4032⟩,⟨Z1027,(R u37 Z1910 37),(R u57 Z2925 57),Z4148⟩⟩,⟨⟨Z153,(R u57 (R u27 Z1248 27) 57),(R u101 Z2310 101),Z3415⟩,⟨(R u27 Z532 27),Z1536,(R (R Z2457 u44 44) u176 176),Z3907⟩,⟨(R u85 (R u65 Z875 65) 85),Z1729,(R u120 Z2686 120),(R Z4069 u107 107)⟩,⟨(R u85 Z1068 85),(R u37 Z1969 37),(R u121 Z2941 121),(R u85 Z1068 85)⟩⟩,⟨⟨(R Z298 u69 69),Z1338,Z2346,Z3525⟩,⟨(R (R Z670 u69 69) u79 79),(R u27 Z1554 27),Z2541,Z3953⟩,⟨Z929,(R Z1787 u36 36),(R u120 Z2790 120),Z4093⟩,⟨(R u85 Z1109 85),(R u100 Z2042 100),(R u57 Z3117 57),(R u85 Z1109 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u21 Z1131 21),(R u100 Z2048 100),(R u121 Z3138 121)⟩,⟨Z403,(R u27 Z1358 27),Z2353,Z3635⟩,⟨Z688,(R u27 Z1560 27),Z2557,Z3960⟩,⟨Z936,(R Z1817 u107 107),Z2796,Z4102⟩⟩,⟨⟨(R u1 Z44 1),Z1180,(R u121 Z2109 121),(R Z3207 u128 128)⟩,⟨Z478,(R u85 Z1475 85),Z2375,Z3703⟩,⟨Z777,Z1620,Z2600,Z4017⟩,⟨Z996,(R u101 Z1891 101),(R u120 Z2888 120),Z4133⟩⟩,⟨⟨(R u1 Z103 1),(R u120 Z1221 120),Z2188,Z3317⟩,⟨(R u76 Z501 76),Z1517,(R u15 Z2398 15),Z3825⟩,⟨Z819,(R Z1658 u128 128),Z2651,(R Z4040 u107 107)⟩,⟨Z1038,(R u101 Z1934 101),(R u121 Z2930 121),Z4159⟩⟩,⟨⟨(R u100 Z180 100),Z1288,Z2332,Z3489⟩,⟨(R u76 Z602 76),Z1541,Z2476,Z3913⟩,⟨Z898,(R u100 Z1750 100),(R u37 (R u21 Z2719 21) 37),Z4074⟩,⟨(R u21 Z1077 21),(R u101 Z1986 101),(R u121 Z2977 121),(R u21 Z1077 21)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u21 Z1142 21),(R u120 (R u100 Z2054 100) 120),Z3158⟩,⟨(R u1 Z414 1),(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),Z2361,Z3644⟩,⟨Z719,(R u27 (R u15 Z1565 15) 27),(R (R Z2565 u58 58) u178 178),Z3991⟩,⟨Z946,(R (R u100 Z1865 100) u108 108),Z2823,Z4117⟩⟩,⟨⟨(R u65 Z64 65),Z1190,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3211⟩,⟨(R Z483 u12 12),Z1501,Z2382,Z3765⟩,⟨(R u15 Z785 15),(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R Z2615 u59 59) u179 179),Z4023⟩,⟨(R (R Z1015 u28 28) u148 148),(R u101 Z1896 101),(R (R u120 Z2907 120) u128 128),Z4139⟩⟩,⟨⟨(R u65 Z125 65),(R u120 Z1227 120),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3322⟩,⟨Z505,Z1524,(R u15 Z2402 15),Z3872⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 (R u1 Z1677 1) 37),(R u120 Z2674 120),Z4044⟩,⟨(R u21 Z1052 21),(R u101 Z1939 101),(R u121 Z2934 121),(R u21 Z1052 21)⟩⟩,⟨⟨(R u100 (R u76 Z185 76) 100),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2339,Z3500⟩,⟨(R (R u76 Z614 76) u108 108),Z1545,(R Z2485 u128 128),Z3943⟩,⟨Z906,Z1755,(R u101 (R u85 Z2745 85) 101),(R Z4083 u107 107)⟩,⟨(R u21 Z1083 21),(R u101 Z1998 101),(R u121 Z2981 121),(R u21 Z1083 21)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u85 Z1156 85),(R u57 Z2067 57),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u65 Z446 65),(R u76 Z1437 76),Z2367,Z3661⟩,⟨(R u15 Z725 15),(R u27 Z1571 27),Z2583,(R Z3998 u107 107)⟩,⟨Z968,(R (R u100 Z1869 100) u108 108),(R u120 Z2837 120),Z4123⟩⟩,⟨⟨(R u65 Z69 65),Z1199,(R (R (R Z2143 u44 44) u58 58) u170 170),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z491,Z1507,Z2387,Z3800⟩,⟨Z792,Z1637,Z2641,Z4027⟩,⟨Z1020,(R u37 Z1906 37),(R (R u120 Z2911 120) u128 128),Z4143⟩⟩,⟨⟨(R u65 Z130 65),(R u57 (R u27 Z1239 27) 57),(R Z2299 u173 173),Z3328⟩,⟨(R u27 (R u15 Z529 15) 27),Z1530,(R (R Z2434 u79 79) u107 107),Z3901⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 (R u65 Z1703 65) 101),(R u120 Z2680 120),Z4065⟩,⟨(R u85 Z1062 85),(R u37 Z1959 37),(R u121 Z2938 121),(R u85 Z1062 85)⟩⟩,⟨⟨Z288,Z1335,Z2343,Z3521⟩,⟨(R u15 Z619 15),Z1550,(R u57 Z2490 57),Z3950⟩,⟨Z923,Z1765,Z2771,Z4088⟩,⟨(R u85 Z1106 85),Z2020,(R u57 Z3106 57),(R u85 Z1106 85)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u85 Z1166 85),(R u57 Z2080 57),Z3201⟩,⟨Z466,(R u21 Z1452 21),Z2371,Z3668⟩,⟨(R u15 Z734 15),Z1588,Z2591,Z4007⟩,⟨(R Z983 u91 91),(R u37 Z1880 37),(R u120 Z2841 120),(R Z4127 u107 107)⟩⟩,⟨⟨(R u1 Z90 1),Z1216,(R Z2166 u108 108),(R Z3260 u128 128)⟩,⟨(R u76 Z497 76),Z1513,(R u15 Z2391 15),Z3817⟩,⟨(R u76 Z815 76),(R Z1654 u128 128),Z2645,Z4033⟩,⟨Z1028,(R u37 Z1911 37),(R u57 Z2926 57),Z4149⟩⟩,⟨⟨(R (R Z163 u12 12) u36 36),(R u57 (R u27 Z1251 27) 57),(R u101 Z2313 101),Z3417⟩,⟨(R (R (R Z564 u79 79) u91 91) u107 107),Z1537,(R (R (R Z2458 u44 44) u64 64) u176 176),(R Z3908 u107 107)⟩,⟨Z883,Z1732,(R u100 Z2689 100),Z4070⟩,⟨(R u85 Z1069 85),(R u37 Z1970 37),(R u121 Z2942 121),(R u85 Z1069 85)⟩⟩,⟨⟨(R (R Z348 u69 69) u79 79),Z1339,Z2347,Z3545⟩,⟨Z671,(R u15 Z1556 15),Z2547,Z3954⟩,⟨Z930,(R Z1788 u36 36),(R u120 Z2791 120),Z4094⟩,⟨(R u85 Z1111 85),(R u120 (R u100 Z2043 100) 120),(R u57 Z3118 57),(R u85 Z1111 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u21 Z1133 21),(R u120 (R u100 Z2049 100) 120),(R u121 Z3143 121)⟩,⟨Z404,(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),Z2356,Z3637⟩,⟨Z690,(R u15 Z1561 15),Z2560,Z3982⟩,⟨(R u27 Z941 27),(R u100 Z1845 100),Z2797,(R Z4114 u107 107)⟩⟩,⟨⟨(R u1 Z45 1),Z1182,Z2117,(R Z3208 u128 128)⟩,⟨Z479,(R u85 Z1481 85),Z2377,Z3742⟩,⟨(R u15 Z779 15),(R (R Z1627 u28 28) u160 160),Z2604,Z4019⟩,⟨(R (R Z1011 u28 28) u148 148),(R u101 Z1892 101),(R u120 Z2889 120),Z4134⟩⟩,⟨⟨(R u1 Z104 1),(R u120 Z1223 120),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3318⟩,⟨Z502,Z1518,Z2399,Z3854⟩,⟨(R u76 Z820 76),Z1659,(R u60 Z2656 60),Z4041⟩,⟨Z1039,(R u101 Z1936 101),(R u121 Z2931 121),Z4160⟩⟩,⟨⟨(R u76 Z181 76),Z1296,Z2333,Z3491⟩,⟨(R u76 Z603 76),Z1542,(R (R Z2482 u108 108) u128 128),Z3916⟩,⟨Z899,(R u100 Z1752 100),(R u37 (R u21 Z2720 21) 37),Z4077⟩,⟨(R u21 Z1078 21),(R u101 Z1987 101),(R u121 Z2978 121),(R u21 Z1078 21)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u21 Z1143 21),(R u120 (R u100 Z2056 100) 120),Z3166⟩,⟨(R u1 Z415 1),Z1431,Z2362,Z3645⟩,⟨Z720,(R u27 Z1566 27),(R (R Z2567 u58 58) u178 178),Z3992⟩,⟨(R u27 Z954 27),(R (R u100 Z1866 100) u108 108),Z2824,Z4118⟩⟩,⟨⟨(R u65 Z65 65),Z1193,(R (R (R Z2140 u44 44) u58 58) u170 170),Z3227⟩,⟨(R u76 Z486 76),Z1503,Z2383,Z3769⟩,⟨(R u15 Z786 15),(R (R (R Z1632 u28 28) u64 64) u160 160),(R (R Z2616 u59 59) u179 179),(R Z4024 u107 107)⟩,⟨Z1016,(R u101 Z1898 101),(R u120 Z2908 120),Z4140⟩⟩,⟨⟨(R u65 Z126 65),(R u120 Z1228 120),(R u37 Z2278 37),Z3323⟩,⟨Z512,Z1525,Z2411,Z3896⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 (R u1 Z1678 1) 37),(R u100 Z2676 100),Z4045⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1941 101),(R u121 Z2935 121),(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨(R u100 (R u76 Z187 76) 100),(R (R (R Z1314 u28 28) u58 58) u154 154),Z2340,Z3505⟩,⟨(R (R u76 Z615 76) u108 108),Z1546,(R (R Z2486 u108 108) u128 128),Z3944⟩,⟨Z908,Z1757,(R u101 (R u85 Z2746 85) 101),(R Z4084 u107 107)⟩,⟨(R u21 Z1085 21),(R u101 Z1999 101),(R u121 Z2982 121),(R u21 Z1085 21)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u85 Z1157 85),(R u57 Z2070 57),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z455,(R (R Z1442 u91 91) u124 124),Z2368,Z3663⟩,⟨(R u15 Z727 15),(R u27 (R u15 Z1572 15) 27),Z2588,Z4000⟩,⟨Z969,(R (R u100 Z1870 100) u108 108),(R u120 Z2838 120),(R Z4124 u107 107)⟩⟩,⟨⟨(R u65 Z70 65),(R Z1206 u56 56),Z2161,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z492,Z1510,Z2388,Z3810⟩,⟨Z793,Z1640,Z2642,Z4028⟩,⟨Z1021,(R u37 Z1907 37),(R u57 Z2923 57),Z4146⟩⟩,⟨⟨Z141,(R u57 Z1242 57),(R u101 Z2304 101),Z3351⟩,⟨(R u15 Z530 15),Z1532,Z2435,Z3903⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 (R u65 Z1704 65) 101),(R u100 Z2683 100),Z4066⟩,⟨(R u85 Z1064 85),(R u37 Z1960 37),(R u121 Z2939 121),(R u85 Z1064 85)⟩⟩,⟨⟨(R Z296 u69 69),Z1336,Z2344,Z3522⟩,⟨(R u15 Z621 15),Z1551,Z2511,(R Z3951 u107 107)⟩,⟨Z924,Z1782,(R Z2776 u56 56),Z4090⟩,⟨(R u85 Z1107 85),Z2026,(R u57 Z3111 57),(R u85 Z1107 85)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u85 Z1167 85),Z2086,Z3204⟩,⟨Z469,(R u21 Z1461 21),Z2372,Z3670⟩,⟨(R u15 Z740 15),(R (R Z1600 u79 79) u91 91),Z2592,Z4008⟩,⟨(R Z988 u91 91),(R u37 (R Z1888 u5 5) 37),(R u120 Z2842 120),(R Z4128 u107 107)⟩⟩,⟨⟨(R u1 Z91 1),(R u120 Z1217 120),(R Z2167 u108 108),(R Z3261 u128 128)⟩,⟨(R u76 Z498 76),Z1514,(R u15 Z2392 15),Z3820⟩,⟨(R u76 Z816 76),(R Z1655 u128 128),Z2646,Z4035⟩,⟨Z1031,(R u37 Z1912 37),(R u57 Z2927 57),Z4152⟩⟩,⟨⟨(R u76 Z175 76),(R u121 Z1268 121),Z2325,Z3418⟩,⟨(R u76 Z596 76),Z1538,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3909⟩,⟨Z894,(R Z1734 u36 36),(R u120 (R u100 Z2692 100) 120),Z4071⟩,⟨(R u85 Z1073 85),(R u37 Z1972 37),(R u121 Z2943 121),(R u85 Z1073 85)⟩⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z1340,Z2348,Z3602⟩,⟨Z681,Z1557,Z2548,Z3955⟩,⟨Z932,(R u100 Z1797 100),(R u120 Z2792 120),Z4099⟩,⟨(R u85 Z1112 85),(R u120 Z2045 120),Z3129,(R u85 Z1112 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
