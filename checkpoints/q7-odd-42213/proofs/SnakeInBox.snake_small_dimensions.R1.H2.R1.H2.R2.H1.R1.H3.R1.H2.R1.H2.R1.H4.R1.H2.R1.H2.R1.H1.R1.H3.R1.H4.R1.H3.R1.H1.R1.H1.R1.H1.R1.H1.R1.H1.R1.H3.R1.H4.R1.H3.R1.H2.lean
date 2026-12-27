import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1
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
private def s2752600 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15301640259) (lf 57349) (lf 57349)) (lf 12684992677) (lf 1531274456545771588) (lf 3318163)) (node (lf 918828891648401540) (lf 103915996881045) (lf 9298167940976811344076) (lf 3522881)) (node (lf 117657878806662) (lf 851282596235411612) (lf 1941613) (lf 3219847)) (node (lf 30239724199943) (lf 745549) (lf 16712130743) (lf 14227767331))) (node (node (node (lf 872488965) (lf 126458065109076) (lf 872488965) (lf 872488965)) (lf 16040452263) (lf 118211661586583) (lf 3391763)) (node (lf 10134659219) (lf 100617327796375) (lf 193520556802128) (lf 3178833)) (node (lf 33537050976269) (lf 21475344444) (lf 130307497500845) (lf 126453501706256)) (node (lf 8486322024707295297670) (lf 5167947789) (lf 2072827) (lf 16644333688))) (node (node (node (lf 2617319431) (lf 15033262176) (lf 2617319431) (lf 2617319431)) (lf 97318524493969) (lf 14832853203) (lf 3309861)) (node (lf 5704425477) (lf 1531963) (lf 125909249589412) (lf 3277151)) (node (lf 303139) (lf 11953940561512599404548) (lf 8855513644349823500462) (lf 10469859356)) (node (lf 6789194545579406164104) (lf 1071971074416623758) (lf 1153060609606910172) (lf 138549740404776))) (node (node (node (lf 1140924421) (lf 16107044971) (lf 1140924421) (lf 1140924421)) (lf 12148170899) (lf 68725718556701) (lf 3391797)) (node (lf 3691175955) (lf 4094074925) (lf 8121098343) (lf 3309933)) (node (lf 99517413531813) (lf 15503909063) (lf 1007667) (lf 15435874334)) (node (lf 1925295) (lf 16174948497) (lf 17249050849) (lf 116560447045686)))) (node (node (node (node (lf 9518817198302440767492) (lf 876611) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 15906218125) (lf 1531274456545656852) (lf 3449251)) (node (lf 44531361882121) (lf 846776247694688404) (lf 9298167940976408625308) (lf 3293509)) (node (lf 153933104447496) (lf 1135011022027194524) (lf 68726792429645) (lf 3416479)) (node (lf 88859811120685952352403462) (lf 1794253) (lf 16577781975) (lf 15033172003))) (node (node (node (lf 2483200005) (lf 136353669906516) (lf 2483200005) (lf 2483200005)) (lf 1450033) (lf 1843415) (lf 3424537)) (node (lf 14161207443) (lf 9076653869361651925142) (lf 15504023779) (lf 3391829)) (node (lf 10478164998020038606868) (lf 1597507) (lf 9298226494919463764140) (lf 10469269532)) (node (lf 26940786647049) (lf 14832738501) (lf 2056379) (lf 100066832859176))) (node (node (node (lf 10134560903) (lf 138553498501216) (lf 10134560903) (lf 10134560903)) (lf 132503030833297) (lf 1810525) (lf 3227943)) (node (lf 83418980840616371454885892) (lf 4228341787) (lf 6912794663) (lf 3408225)) (node (lf 1351843) (lf 14295801989) (lf 62129722499121) (lf 138548935098396)) (node (lf 828759099802173576) (lf 62128917192781) (lf 1153060608667254972) (lf 116560312827956))) (node (node (node (lf 9731907719) (lf 16912449643) (lf 9731907719) (lf 9731907719)) (lf 6863008549520194945170) (lf 123709890977949) (lf 3359031)) (node (lf 5838725143) (lf 8389107757) (lf 7584129065) (lf 3482023)) (node (lf 125906229469349) (lf 127007486173319) (lf 2023651) (lf 16643981342)) (node (lf 1417261) (lf 6107603027) (lf 141304224751857) (lf 126456051843126)))) (node (node (node (node (lf 1597573) (lf 16107724912) (lf 1597573) (lf 1597573)) (lf 4228243495) (lf 117112149942421) (lf 3358983)) (node (lf 10035389090457605734408) (lf 1396149973036711958) (lf 6510272543) (lf 3293511)) (node (lf 17044376608787) (lf 4228309039) (lf 139104396091621) (lf 3383707)) (node (lf 100616656707719) (lf 1794243) (lf 3080313) (lf 15435874339))) (node (node (node (lf 10000343173) (lf 126458199326806) (lf 10000343173) (lf 10000343173)) (lf 3288703017) (lf 16711950549) (lf 3162395)) (node (lf 1946329107) (lf 101717107974313) (lf 7315693605) (lf 3539285)) (node (lf 8117414157133615890572) (lf 811075) (lf 132507192058063) (lf 100066027552796)) (node (lf 10920688686960707141640) (lf 15906480269) (lf 1711436586065690716) (lf 117659019165736))) (node (node (node (lf 13355835527) (lf 131956697071716) (lf 13355835527) (lf 13355835527)) (lf 1466419) (lf 53332555767885) (lf 3162411)) (node (lf 99516339626117) (lf 16845889723) (lf 1108016365720846534) (lf 3514795)) (node (lf 1351717) (lf 125908377182341) (lf 132507057660081) (lf 12080021534)) (node (lf 876591) (lf 15101206735) (lf 140754267586798) (lf 126455917625396))) (node (node (node (lf 11342520453) (lf 138555109113976) (lf 11342520453) (lf 11342520453)) (lf 1387141674136125460) (lf 139103322218709) (lf 3277117)) (node (lf 30238650327059) (lf 95509714816837451367415836) (lf 1621361844068073512) (lf 3252619)) (node (lf 125906229436549) (lf 13356277897) (lf 2056403) (lf 12080021539)) (node (lf 7315267629) (lf 14698586323) (lf 1157563659344281824) (lf 136351656640566)))) (node (node (node (node (lf 1335443) (lf 16913031292) (lf 1335443) (lf 1335443)) (lf 12819243183) (lf 1761367) (lf 3293453)) (node (lf 1204243) (lf 101717107957927) (lf 1576312652178243614) (lf 3244363)) (node (lf 102814874558611) (lf 12819325111) (lf 139104396091565) (lf 116557896908816)) (node (lf 127005338427527) (lf 7315529805) (lf 2056315) (lf 1925283))) (node (node (node (lf 13221798021) (lf 136353804124246) (lf 13221798021) (lf 13221798021)) (lf 7583703081) (lf 1794139) (lf 3522847)) (node (lf 1946329093) (lf 101717040857256) (lf 130307497681061) (lf 3539287)) (node (lf 10551816850382935736334) (lf 1859779) (lf 132507191861423) (lf 117658213859356)) (node (lf 101716168335497) (lf 14027448519) (lf 139105067049149) (lf 11275165736))) (node (node (node (lf 7305658333200028598407) (lf 15772467302) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 3959873587) (lf 53332555702301) (lf 3309867)) (node (lf 954848892909928580) (lf 4094124085) (lf 9076870067985174806694) (lf 3211625)) (node (lf 29140078338053) (lf 56630687883271) (lf 9445818464107209818288) (lf 14227767326)) (node (lf 1532077) (lf 16174948557) (lf 140753999085758) (lf 136351522422836))) (node (node (lf 9887797121271134814221) (lf 101716973740197) (lf 139103053717709) (lf 3408193)) (node (lf 47832446984199) (lf 103915996946589) (lf 1941739) (lf 3449251)) (node (lf 1368103) (lf 1613961) (lf 1728691) (lf 548899)) (node (lf 7315234829) (lf 14698569875) (lf 3227907) (lf 14362001475))))) (node (node (node (node (node (lf 155653) (lf 15302418532) (lf 155653) (lf 155653)) (lf 11611185293) (lf 1531274456545771540) (lf 3326211)) (node (lf 113811198713999) (lf 846777897163571364) (lf 8265136760400524181660) (lf 3547567)) (node (lf 153933104447496) (lf 1135011022429913260) (lf 68727060930661) (lf 3342715)) (node (lf 56628540203047) (lf 12175328519692063703106) (lf 2023655) (lf 14228414548))) (node (node (node (lf 1409359877) (lf 14227955796) (lf 1409359877) (lf 1409359877)) (lf 16040583343) (lf 1108003719927611542) (lf 3277077)) (node (lf 12013707411) (lf 105015642742935) (lf 1153045214430625952) (lf 3293521)) (node (lf 51129237020685) (lf 175926021685296) (lf 139104127393965) (lf 136349106503696)) (node (lf 1384489) (lf 7315628109) (lf 16980599003) (lf 16912449571))) (node (node (node (lf 4764803079) (lf 15772418144) (lf 4764803079) (lf 4764803079)) (lf 132503030849705) (lf 14832853147) (lf 3326245)) (node (lf 5704687637) (lf 4228358203) (lf 1062975421309026468) (lf 3318163)) (node (lf 319523) (lf 14295867589) (lf 1974385) (lf 15771861020)) (node (lf 828759099802173604) (lf 1712209) (lf 1153060609606910140) (lf 100067638165556))) (node (node (node (lf 2751537157) (lf 16108052592) (lf 2751537157) (lf 2751537157)) (lf 12550856883) (lf 105181121531399715726917660) (lf 3424565)) (node (lf 5838659603) (lf 4094074909) (lf 7584145449) (lf 3342701)) (node (lf 95119098552453) (lf 14430036103) (lf 679987) (lf 876574)) (node (lf 1532067) (lf 132506252353681) (lf 17249018097) (lf 117659958689846)))) (node (node (node (node (lf 1106053) (lf 1925187) (lf 1106053) (lf 1106053)) (lf 1433647) (lf 14832804051) (lf 3457285)) (node (lf 44533509398541) (lf 846777897163456660) (lf 6510305367) (lf 3342661)) (node (lf 18790662152) (lf 1564735) (lf 68726792429613) (lf 3441021)) (node (lf 100617059377319) (lf 1695939) (lf 16577781943) (lf 15033720928))) (node (node (node (lf 4630683653) (lf 138552693194836) (lf 4630683653) (lf 4630683653)) (lf 3288719401) (lf 16711950551) (lf 3473689)) (node (lf 12013756563) (lf 9076626847213796245654) (lf 8634112179769926238370) (lf 3424597)) (node (lf 10478164998020038557708) (lf 565315) (lf 1957999) (lf 10940022812)) (node (lf 3288670245) (lf 15906480325) (lf 16846119099) (lf 11274838056))) (node (node (node (lf 11208302727) (lf 126459138850916) (lf 11208302727) (lf 11208302727)) (lf 132503030800529) (lf 53332555817045) (lf 3309863)) (node (lf 99516339626131) (lf 12819341499) (lf 56631493189671) (lf 3440993)) (node (lf 1368227) (lf 15369543813) (lf 13577312605488510795824) (lf 286750)) (node (lf 828759099802157192) (lf 53331750395921) (lf 17249034431) (lf 117659824472116))) (node (node (node (lf 11342520455) (lf 16913358972) (lf 11342520455) (lf 11342520455)) (lf 1482805) (lf 139103053766869) (lf 3408183)) (node (lf 3691175943) (lf 8389107741) (lf 8120999977) (lf 3539313)) (node (lf 125905424130181) (lf 127008023044231) (lf 2023635) (lf 16912449566)) (node (lf 3288703013) (lf 5704933395) (lf 141304224751841) (lf 12214689846)))) (node (node (node (node (lf 1204359) (lf 16643981379) (lf 1204359) (lf 1204359)) (lf 4228243471) (lf 14832804037) (lf 3383707)) (node (lf 7674638247921714299016) (lf 1396146124410372118) (lf 6510207007) (lf 3342663)) (node (lf 32437673631771) (lf 4228309023) (lf 132507057823949) (lf 85771570872336)) (node (lf 127005875314855) (lf 1053962173398220994) (lf 16712130745) (lf 15436374118))) (node (node (node (lf 11074084997) (lf 14362173526) (lf 11074084997) (lf 11074084997)) (lf 3288702993) (lf 2040021) (lf 3440925)) (node (lf 3556941843) (lf 136901614297269) (lf 6778560549) (lf 3359063)) (node (lf 34636696870935) (lf 1614019) (lf 132507192058031) (lf 10469531676)) (node (lf 97318121824421) (lf 663631) (lf 1711436586065690684) (lf 123156577386536))) (node (node (node (lf 11208417415) (lf 136354743648356) (lf 11208417415) (lf 11208417415)) (lf 3691421747) (lf 68725987057749) (lf 3195179)) (node (lf 117108525670533) (lf 12550824091) (lf 1108016365720846502) (lf 3539297)) (node (lf 29140078370853) (lf 8412670172895966150788) (lf 1153054011731837136) (lf 12214255646)) (node (lf 10994736881380318609442) (lf 16174948559) (lf 1153058960071049406) (lf 12080472116))) (node (node (lf 11342585993) (lf 1387137825643986964) (lf 139103322218701) (lf 3277119)) (node (lf 47832446984211) (lf 103916399665309) (lf 893035) (lf 3375481)) (node (lf 6641602578041397330052) (lf 1712327) (lf 2056371) (lf 12080930868)) (node (lf 4094009381) (lf 14295916691) (lf 3162371) (lf 138550679928886)))) (node (node (node (node (lf 1597587) (lf 117661971955796) (lf 1597587) (lf 1597587)) (lf 16040468655) (lf 5839052823) (lf 3326221)) (node (lf 1543675923) (lf 105015777091751) (lf 1576309353374924830) (lf 3260747)) (node (lf 120407060603027) (lf 12819292335) (lf 132507057627309) (lf 117657408552976)) (node (lf 127005875298439) (lf 5436448781) (lf 8389615707) (lf 16107044899))) (node (node (node (lf 1105927) (lf 138552827412566) (lf 1105927) (lf 1105927)) (lf 62125695639569) (lf 761947) (lf 3178789)) (node (lf 3557007381) (lf 136351858475188) (lf 130307497435301) (lf 3277149)) (node (lf 123705863938193) (lf 1613893) (lf 16040911055) (lf 123155772080156)) (node (lf 101716705222821) (lf 16040730831) (lf 141304224653533) (lf 15771959336))) (node (node (node (lf 1122313) (lf 131956831289446) (lf 1122313) (lf 1122313)) (lf 3691405331) (lf 68725987057693) (lf 3326251)) (node (lf 954862087049461892) (lf 4094124061) (lf 7584145509) (lf 3228009)) (node (lf 55528894341157) (lf 12027736546106338197510) (lf 1153054011731607728) (lf 14362001438)) (node (lf 1925293) (lf 132506252353741) (lf 137455464202430) (lf 138550545711156))) (node (node (lf 86321394720901) (lf 99517816152213) (lf 121510330736797) (lf 3440961)) (node (lf 118209782145171) (lf 139100905971885) (lf 1958123) (lf 3506553)) (node (lf 30239724216359) (lf 1712265) (lf 1126035161941164210) (lf 1597475)) (node (lf 11879686309) (lf 8043744303020015894674) (lf 3252619) (lf 14362894422))))) (node (node (node (node (node (lf 155655) (lf 15435874371) (lf 155655) (lf 155655)) (lf 15906218149) (lf 1531270608053633044) (lf 3350935)) (node (lf 26939175854089) (lf 846777897163571348) (lf 9298167940976811344028) (lf 3178821)) (node (lf 153933104447496) (lf 1135011022429913244) (lf 68727060930637) (lf 3375485)) (node (lf 56628540137479) (lf 1695949) (lf 2023639) (lf 14362001443))) (node (node (node (lf 2483101701) (lf 15772319828) (lf 2483101701) (lf 2483101701)) (lf 16040452239) (lf 1761493) (lf 3375385)) (node (lf 14161191059) (lf 7010591510958326464662) (lf 1859683) (lf 3342673)) (node (lf 51131384569877) (lf 21475344432) (lf 8855504637150434525356) (lf 138548129792016)) (node (lf 26940786663461) (lf 14832771277) (lf 16980598971) (lf 16912769148))) (node (node (node (lf 4765048839) (lf 131956428636256) (lf 4765048839) (lf 4765048839)) (lf 97318390276241) (lf 14698569883) (lf 3162407)) (node (lf 46732801187861) (lf 4094124083) (lf 129757741613220) (lf 3342687)) (node (lf 417827) (lf 15369609413) (lf 7584194641) (lf 131951865233436)) (node (lf 792726454291169416) (lf 62128917192783) (lf 1153060609606779068) (lf 12080144436))) (node (node (node (lf 2751602697) (lf 16643981419) (lf 2751602697) (lf 2751602697)) (lf 12282388627) (lf 105181121517887267174711324) (lf 3506485)) (node (lf 2080563207) (lf 8389107765) (lf 8121016361) (lf 3285391)) (node (lf 125905692598437) (lf 15503777927) (lf 1666398938913718322) (lf 1925150)) (node (lf 1925307) (lf 1728595) (lf 17249018081) (lf 123157516910646)))) (node (node (node (node (lf 1204357) (lf 1597547) (lf 1204357) (lf 1204357)) (lf 3288719399) (lf 14295916693) (lf 3514795)) (node (lf 44533509398537) (lf 1499191) (lf 6510305311) (lf 3211591)) (node (lf 18790645768) (lf 4228341815) (lf 68726792233005) (lf 3506557)) (node (lf 96218610196615) (lf 1794255) (lf 16577650871) (lf 15301640227))) (node (node (node (lf 4630814725) (lf 123159664394326) (lf 4630814725) (lf 4630814725)) (lf 3288719377) (lf 2040023) (lf 3490073)) (node (lf 14161240211) (lf 9076653869361651826838) (lf 1876069) (lf 3473749)) (node (lf 8117288054694580748428) (lf 581699) (lf 62129856700463) (lf 92369446043676)) (node (lf 2751766537) (lf 13758931085) (lf 2072701) (lf 13087604776))) (node (node (node (lf 13355786375) (lf 15301697636) (lf 13355786375) (lf 13355786375)) (lf 1080961229026328744) (lf 68725987057755) (lf 3375401)) (node (lf 117108525670547) (lf 12685107355) (lf 127008828350631) (lf 3473761)) (node (lf 1466531) (lf 125908377247941) (lf 141303419363505) (lf 1335326)) (node (lf 483373) (lf 62128917192721) (lf 17248936127) (lf 123157382692916))) (node (node (node (lf 92918464454789) (lf 136355548954736) (lf 92918464454789) (lf 92918464454789)) (lf 11363464594523139899412) (lf 121510733455517) (lf 3506487)) (node (lf 5838659591) (lf 68723570810925) (lf 8121098281) (lf 3359091)) (node (lf 125906229502117) (lf 8486466157489704943750) (lf 2023603) (lf 11274616867)) (node (lf 4094042157) (lf 5839151123) (lf 141304224686305) (lf 15772074038)))) (node (node (node (node (lf 1335431) (lf 16644595832) (lf 1335431) (lf 1335431)) (lf 7449468943) (lf 14832803989) (lf 3178761)) (node (lf 7674638256168252850312) (lf 1396149973036613654) (lf 6107619359) (lf 3162443)) (node (lf 50029859676187) (lf 4228243487) (lf 132507057823917) (lf 98965710602256)) (node (lf 127004935774343) (lf 1679437) (lf 17249018041) (lf 1925155))) (node (node (node (lf 11074183301) (lf 15772336214) (lf 11074183301) (lf 11074183301)) (lf 7583703085) (lf 2040033) (lf 3490077)) (node (lf 5704425491) (lf 136901614297257) (lf 59930162274341) (lf 3408215)) (node (lf 4228112411) (lf 1630403) (lf 16175194319) (lf 13087506460)) (node (lf 101716168335525) (lf 647239) (lf 1711436586065559612) (lf 125355600674856))) (node (node (node (lf 13355901063) (lf 138553766936676) (lf 13355901063) (lf 13355901063)) (lf 3959857203) (lf 53332555767837) (lf 3244331)) (node (lf 117110136348821) (lf 9224227824150620029082) (lf 1108012517094375590) (lf 3342691)) (node (lf 29139809902597) (lf 1630279) (lf 1153054011731837104) (lf 548894)) (node (lf 1433773) (lf 14027448465) (lf 140754267586750) (lf 15772057652))) (node (node (lf 42333143965709) (lf 11363464594523139899412) (lf 123709890863261) (lf 3350935)) (node (lf 30238650327047) (lf 139100906021045) (lf 876643) (lf 3408249)) (node (lf 8412490009117514285188) (lf 1630345) (lf 1859795) (lf 12214255651)) (node (lf 7315234853) (lf 14698602707) (lf 3187075) (lf 14227767363)))) (node (node (node (node (lf 873787397950718084) (lf 123159530176596) (lf 873787397950718084) (lf 873787397950718084)) (lf 12819226791) (lf 1540278906820018198) (lf 3457297)) (node (lf 5570224147) (lf 105015777091735) (lf 1843297) (lf 3293515)) (node (lf 119859250946194) (lf 105015844192430) (lf 139104127590605) (lf 123154966773776)) (node (lf 6715398561535624495238) (lf 6241755205) (lf 8389615675) (lf 16107462768))) (node (node (node (lf 1006706695) (lf 125359358771296) (lf 1006706695) (lf 1006706695)) (lf 7583703057) (lf 745555) (lf 3195173)) (node (lf 5704491029) (lf 136351858475176) (lf 129757741859012) (lf 3162463)) (node (lf 15033704592) (lf 55531042086981) (lf 16040911023) (lf 125354795368476)) (node (lf 97318121808009) (lf 16040714439) (lf 141304224653501) (lf 131952670539816))) (node (node (node (lf 1140924423) (lf 136354877866086) (lf 1140924423) (lf 1140924423)) (lf 12282405043) (lf 68725718556749) (lf 3211569)) (node (lf 1237015) (lf 8389107771) (lf 8121016421) (lf 3178861)) (node (lf 55528894275589) (lf 15503843527) (lf 1153054011597390000) (lf 15033171998)) (node (lf 1433763) (lf 16175079633) (lf 17249050873) (lf 12214362166))) (node (node (lf 95118293082253) (lf 103916265447589) (lf 139103053717661) (lf 3473729)) (node (lf 118209782145159) (lf 139100905971869) (lf 1925347) (lf 3539321)) (node (lf 30239321546759) (lf 114362498449544) (lf 2040055) (lf 1335363)) (node (lf 12685025453) (lf 1744981) (lf 3260675) (lf 15033172035))))) (node (node (node (node (node (lf 548871) (lf 15436636262) (lf 548871) (lf 548871)) (lf 15906349229) (lf 12544200348022960848916) (lf 3416479)) (node (lf 26939175837705) (lf 828761849185206420) (lf 9298167940976811278492) (lf 3227973)) (node (lf 18790662164) (lf 1135011022429847708) (lf 68727060930605) (lf 3391869)) (node (lf 88859811084653856798556166) (lf 1679555) (lf 2023607) (lf 14362632278))) (node (node (node (lf 4630585349) (lf 131955623329876) (lf 4630585349) (lf 4630585349)) (lf 8781505959783715618958) (lf 16711868629) (lf 3408153)) (node (lf 10403111059) (lf 9076653869361651925158) (lf 106993846205060452603936802) (lf 3375445)) (node (lf 51131384569869) (lf 21475328048) (lf 9298240007368015970476) (lf 10469228572)) (node (lf 2751782921) (lf 15906513101) (lf 2056411) (lf 98967321215016))) (node (node (node (lf 79187223900077411688054791) (lf 136354475212896) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 132503030833321) (lf 1126020867820241050) (lf 3211559)) (node (lf 46732801122309) (lf 8254890043) (lf 1892455) (lf 3375457)) (node (lf 811043) (lf 15369674949) (lf 7584194609) (lf 136349911810076)) (node (lf 828755251310133384) (lf 53331750412305) (lf 1139548160517701820) (lf 13087703092))) (node (node (node (lf 9740061023700435124228) (lf 16644923512) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 12550824083) (lf 139103322218715) (lf 3522869)) (node (lf 3691241495) (lf 4094009373) (lf 8121098341) (lf 3457393)) (node (lf 99517145063557) (lf 127008023109831) (lf 2056439) (lf 16107044894)) (node (lf 1053944579064430754) (lf 5839167571) (lf 17248952545) (lf 125356540198966)))) (node (node (node (node (lf 1335429) (lf 16107044931) (lf 1335429) (lf 1335429)) (lf 4228259887) (lf 121510330785941) (lf 3547567)) (node (lf 10035389090457605750792) (lf 1396149973036711974) (lf 6510272591) (lf 3227975)) (node (lf 1269787) (lf 4228341791) (lf 110016382146554406048989228) (lf 3539325)) (node (lf 127005338443943) (lf 1925327) (lf 2039929) (lf 15302156388))) (node (node (node (lf 78582687194285503361908741) (lf 125358687682646) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 7583703087) (lf 1843413) (lf 3522841)) (node (lf 1220629) (lf 9076653868811560468630) (lf 7315693637) (lf 3490133)) (node (lf 8117414155484147122316) (lf 680003) (lf 16175194343) (lf 98966515908636)) (node (lf 3288670217) (lf 15906611405) (lf 68726792364093) (lf 116559507521576))) (node (node (node (lf 11208351879) (lf 15772450916) (lf 11208351879) (lf 11208351879)) (lf 1080961229026328720) (lf 68725718605909) (lf 3522857)) (node (lf 117110136283283) (lf 16845873339) (lf 131407143297191) (lf 3490145)) (node (lf 1859747) (lf 125907840311429) (lf 141303419347121) (lf 11274616862)) (node (lf 876589) (lf 12396716465226540220432) (lf 16846282943) (lf 125356405981236))) (node (node (node (lf 9731907717) (lf 138554572243056) (lf 9731907717) (lf 9731907717)) (lf 1387141674136125476) (lf 139103053766813) (lf 3522871)) (node (lf 5838921751) (lf 68723570810909) (lf 1621357445350457384) (lf 3391859)) (node (lf 125905692565637) (lf 1630405) (lf 2056419) (lf 11275624488)) (node (lf 3288702989) (lf 14430150867) (lf 141303956250849) (lf 131953610063926)))) (node (node (node (node (lf 1597575) (lf 16912449603) (lf 1597575) (lf 1597575)) (lf 11879702695) (lf 990909030104334484) (lf 3211529)) (node (lf 7674638256168252833928) (lf 105015777091763) (lf 5839118367) (lf 3195211)) (node (lf 10404369013426501156891) (lf 11732412989545260630046) (lf 139104396091597) (lf 100065222246416)) (node (lf 127005875364007) (lf 5436448837) (lf 140754200477880) (lf 1335403))) (node (node (node (lf 13221666949) (lf 131955757547606) (lf 13221666949) (lf 13221666949)) (lf 3288670225) (lf 136354475983060) (lf 3522845)) (node (lf 46732801122323) (lf 136901614280873) (lf 13134568224772871192612) (lf 3490135)) (node (lf 4228112407) (lf 1728707) (lf 16175194287) (lf 116558702215196)) (node (lf 101716705222823) (lf 647183) (lf 1711436585126035516) (lf 126455112319016))) (node (node (node (lf 13356032135) (lf 15435915366) (lf 13356032135) (lf 13356032135)) (lf 3557187603) (lf 68725987057741) (lf 3260715)) (node (lf 117110136283269) (lf 1548349) (lf 1108016365720617126) (lf 3391845)) (node (lf 55528894308389) (lf 56630687948871) (lf 1085498367919390896) (lf 1597470)) (node (lf 1417379) (lf 132506252353743) (lf 140754267521214) (lf 131953475846196))) (node (node (lf 9887797121270329483268) (lf 1387141674136010772) (lf 139103322218653) (lf 3375425)) (node (lf 47832447049751) (lf 139100906021021) (lf 1007723) (lf 3424633)) (node (lf 8412526040113556504708) (lf 1712325) (lf 1859763) (lf 12215148598)) (node (lf 7315365933) (lf 14430134419) (lf 3195139) (lf 14228676692)))) (node (node (node (node (lf 1089541) (lf 125358553464916) (lf 1089541) (lf 1089541)) (lf 11745419407) (lf 14430134471) (lf 3522833)) (node (lf 82814444134824463330082835) (lf 105015642841255) (lf 6510321745) (lf 3342667)) (node (lf 1286173) (lf 175926021685296) (lf 139104127590573) (lf 125353990062096)) (node (lf 8486285992611741450374) (lf 7315497029) (lf 13946297033705294348346) (lf 16643981347))) (node (node (node (lf 1543577607) (lf 126458870415456) (lf 1543577607) (lf 1543577607)) (lf 91882494582086001678942224) (lf 745499) (lf 3227941)) (node (lf 3556941829) (lf 136351858458792) (lf 129757741858980) (lf 3211615)) (node (lf 1335331) (lf 55531042021381) (lf 131407143362735) (lf 126454307012636)) (node (lf 101716168319113) (lf 16040714383) (lf 139104127525053) (lf 136350717116456))) (node (node (node (lf 2751537159) (lf 138553901154406) (lf 2751537159) (lf 2751537159)) (lf 12550840499) (lf 51132995575837) (lf 3375413)) (node (lf 2080563219) (lf 68723570860085) (lf 6913040425) (lf 3244397)) (node (lf 88255274378863047984037892) (lf 13893165191) (lf 1007699) (lf 15301640222)) (node (lf 1532079) (lf 15101206673) (lf 17249050865) (lf 13087719478))) (node (node (lf 112710479126669) (lf 101716973625493) (lf 139103053652125) (lf 3506497)) (node (lf 100065692762246) (lf 139100905906333) (lf 2056427) (lf 3187075)) (node (lf 56628540153895) (lf 647245) (lf 16712130791) (lf 1597603)) (node (lf 15906250925) (lf 51132995510293) (lf 3293443) (lf 15033983072))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xc822cfc4f70b3d 0x13843f748738626 0x122c1c148758fd2 0xab243bc4a10792) (w 0x1b2a152c2a50ada 0xaa2156c6290df2 0x59c145487984ba 0x157c200487b81a2)) (q (w 0x1c2436b487d8b62 0x21fe06182708daf 0x1c44359488184a6 0x221638886689107) (w 0x41c14888878c4a 0x1c1a444c0c304a6 0x2236364888b8e12 0x223e02f80630011))) (q (q (w 0x22462b6857709a5 0x1742449c0ef020d 0x189244ac56b0ae2 0x94c14848979106) (w 0x170244dc0f71133 0xf9c201489d8b42 0xa240df8284913f 0x228e05d82709143)) (q (w 0x2272452c56305c6 0x159c2e048a78bba 0x1f6421987c89153 0x198c37c86329157) (w 0x19e2136c26d0256 0x1c0434b48ad8e12 0x22c62d085c4915f 0x1bb630986ed0ac9)))) (q (q (q (w 0x197a02cc36300b1 0x1c2435448b3910a 0x22de28884bc916b 0x22e630486f70b21) (w 0xd842c4819309a9 0x22f61b084d49177 0x19fc45fc6d10d9d 0x230e45686609183)) (q (w 0x18cc462c6f90d55 0x170a203c12b080e 0x213c0f346338b42 0x231e0a4816102d2) (w 0x20f2464c5e11161 0x221433b48cb89ba 0x79a467c28f119b 0x94c13948d182c2))) (q (q (w 0x235628885c891a7 0x1bea31ac60d0c69 0x1b3e36785910c1a 0xe0c32c86c30d39) (w 0x14dc0f348d783a6 0xaaa46dc4fb11b3 0x98414248dd8322 0x196a470c0cf11bf)) (q (w 0x1bd232dc1d30c0a 0x1644471c6610e12 0xaa2473c8d311cb 0xbf42e248e98b0e) (w 0x23b6185832491d7 0x72477c7090cc1 0x172240ac7a1102a 0x1992478c47f0a2e))))) (q (q (q (q (w 0x23d635788f38da2 0x135a47bc40504e6 0xa1247cc1930b16 0x62c15248fb85fa) (w 0x23fe18c81e691fb 0x1aba480c8c3064d 0x17742cb49038da2 0xadc2cb49058afa)) (q (w 0x5240a581c6920f 0x242e37c86f69213 0x22d437a490d8cf6 0x24462c88405121f) (w 0x168c223491387ce 0x245e2c382aa922b 0x74a48cc5630809 0x6540e4491b8cb2))) (q (q (w 0x247e23b88ea923b 0x46e1fc811b088d 0x111e28c82470ab9 0x1d5e3a687570039) (w 0xaaa490c45b0255 0x97447d49238b1a 0x2496466832091f7 0x249e30986690525)) (q (w 0x1c2a494c2710cbe 0x240413b492b8df2 0x16da480c1570472 0x178c41b492d8a06) (w 0x24c61938239125f 0x24be2db8503125d 0xc82499c229064d 0x22b438349358cee)))) (q (q (q (w 0x24de11e8326915b 0x130249cc3ab0a4d 0x16ac2bd493b868e 0x24fe2b18270927b) (w 0xc9a4a0c2eb064d 0x16842e8494385c6 0x251e37885f8928b 0x149a4a4c0090caa)) (q (w 0x252e25e84c1040a 0x149c0ff82050395 0x253e08c812e929b 0x254617a82fb03cd) (w 0x251c34c4953850a 0xaa24a3c3830012 0x2556132857b0b96 0x252a468c8d1050d))) (q (q (w 0x94c137495786a2 0x256e378869892b3 0x12f24aec25d050d 0x16942bd495f8a3a) (w 0x94c147496184ce 0xbdc17f81e692c7 0x180e302860285ef 0x13040ff854f1271)) (q (w 0xadc0b484bf0396 0x24e62d3857a8c0b 0x15ea4b2c0cb0039 0xcec25e496784c6) (w 0x1ada4b5c40112d3 0x25be336896d8da2 0x7446fc0cb11bd 0x98c0f3497190f6)))))) (q (q (q (q (q (w 0x25d62d1857a92e7 0x25de22a80c50805 0xa52446c88d0941 0xb9444049798cda) (w 0x25f6172827092f7 0x25fe3f385030fdd 0x230e13888c30641 0x15541dc851b0725)) (q (w 0x154a1dcc3350ab6 0x206a4c0c55b03fe 0xb442e849838866 0x176410e829b063a) (w 0x2616267857f0b2e 0x14a62a989810a51 0x16ca4c3c5a903cd 0x25bc1494989915a))) (q (q (w 0x263621987e09317 0x16ca4c7c4330f5d 0x183c31749918a0e 0x264e05e872e8c5f) (w 0x1c2a4cac3c30941 0x157c2014997918a 0x1c2c35789998b6a 0x198c33286090c1a)) (q (w 0x17ec2fc80088cc7 0x182435584029337 0x16d4138870b0ac6 0x12f4417499d8cc6) (w 0x100a4cfc5010a06 0x26724d0c2730ac6 0x267c41b49a385ca 0x16c42b08292933f)))) (q (q (q (w 0x269e032810a934b 0x268a4d4c3f51279 0xe7c2d849a38186 0x26b605784089357) (w 0x15ea4d7c25d0505 0x183c32749b185a2 0x19be307866e8c9f 0xa1443d82610039)) (q (w 0x26d60c781e69367 0x199a4dbc0c311a5 0x25240e9460f8c1e 0x252628085b08ccf) (w 0x25724dcc16d135d 0x198c13849bb8566 0xb9406186638ac2 0x26f63d389a39346))) (q (q (w 0x268a4dfc2670af5 0x19540e949c188a6 0xa3c18585da9387 0x1c2c2d885610b32) (w 0x1aac30986090cd2 0x265c20149c58d4e 0x157c2d849c78b62 0x272635387050806)) (q (w 0x271e2b08563138d 0x79a4e5c6990705 0x26cc4e6c2f905e6 0x16da4e7c2b71367) (w 0xb3c46849d1915a 0x16d2468c4ff0ae6 0x1c1c20089d38abe 0x1b9a4eac6070d52))))) (q (q (q (q (w 0x178c43746e78dd2 0x76418e49d78bba 0x276e1fb896093b3 0x277633087090c4d) (w 0x2f43a249df821a 0x278e01a828493c3 0x9ca4f2c2010509 0x30c4c949e78186)) (q (w 0x2ae05582689327 0x26ba134c2510511 0x19ec19249e98566 0x27b6159887893d7) (w 0x10124f7c51f097d 0x39c14a49f18676 0x27d6443810a93e7 0x224fbc8b50c4d))) (q (q (w 0x25c22f9c5f50be6 0x1aa420145f5856e 0x27e631389718c0e 0x1daa4fdc4550805) (w 0xd44b249fd8626 0xacc4e689e9050a 0x2a42bd496584ba 0x2806441865e93ff)) (q (w 0x280e08380e90ed5 0x224c44bc8970839 0x1daa502c3e701de 0x282641d8a078922) (w 0x262c20e4a0b86c2 0x283624887509317 0x16d427981f711ad 0x158412c83110b62)))) (q (q (q (w 0x123c2458397028a 0x128414982950656 0x1b1c382866d0802 0x1adc309860d0d4e) (w 0x114c077841d0d66 0x151425046b787ce 0x1aa430386c90a8b 0x25fc25e833b0802)) (q (w 0x25fe3f784530a02 0x1ea42ca818f1365 0x24076810b00be 0x1cc434c85fb0bf2) (w 0x2d406080bd10ee 0x128420183c5015e 0x182431386c90d56 0x52c383870b0c0e))) (q (q (w 0x1dd43f687dd07ce 0x8742ed45958fd6 0x166439885f5033a 0x16dc2d882d705d6) (w 0x1f0c3f7897f0b2a 0x15c0a5857f066a 0xf9c22984cd099e 0x178c1aa81790d6e)) (q (w 0x29405089548b2b 0x27a41428035003a 0x27b234cc25d0566 0x41c19080dd0616) (w 0x1aa430386270cf2 0x1d940f346b78806 0x261a43bc9ed0632 0xa8c2ed895589fe))))))) (q (q (q (q (q (q (w 0x2bc4dd820110ee 0x52c34c82d70d6e 0x21de2cc85da8d6f 0x19e430387070b6a) (w 0x1adc3a8497f864e 0x15fc19a8595032e 0xf9c26684cf00ae 0x41a2cac4530922)) (q (w 0x279a35bc40313ee 0x15ea4c3c141028a 0x27042ca49b387f2 0x1af437f86148b2b) (w 0xfa4013849b00ce 0x100c20483b3079a 0x39c075810d0942 0xa4c31386c90d56))) (q (q (w 0x1c2c33486070c12 0x27242d886130e0e 0x114c2f18837133e 0x178c4cf89c48d57) (w 0x1af6229855f0806 0x1aac4e385e3133d 0x15fc0d1836f0d7a 0x114c26684cf02f2)) (q (w 0xd8450589850b2a 0x434070888e8d57 0xcec4cf46bd820e 0x1aa438384090b62) (w 0x17e435e86270c0e 0xb740e986550bf6 0x20dc11c897f05d2 0x1e143fc84530bc6)))) (q (q (q (w 0x82c10e88771066 0x1f8c355819d0f62 0x133c02b814b0afe 0x282c4c28595099a) (w 0xbac19046ab86c2 0x41c06e89ed0616 0x16d235ec6270cf2 0x1c1c201855f05d6)) (q (w 0x1ce435e86070d52 0xcd4355819712ca 0x114c02b814b0afe 0x16544e087cb106a) (w 0x1aae1b08a0b130a 0x1af60a5819712c9 0x21de0a589cf0339 0x25aa4b2c33b0801))) (q (q (w 0x16d441785010abe 0x1c1c354892f0b6e 0x267c1f48964925f 0x14041cc85570706) (w 0x26941e188330ff2 0x1b2c02384a1076e 0x184c30486110cd2 0x3ac08586250c52)) (q (w 0x17e434e888f0012 0x195432c85fb0c02 0x24bc17482dd03a6 0x1fe422986a90e0e) (w 0x42a1dbc8330f0a 0x223c004860181d6 0x74c32a85fb0bf2 0x19e449882e905ba))))) (q (q (q (q (w 0x1ec41db86070c4e 0x21dc1058217031e 0x2f439c86bd0fc6 0x1aac05780b50182) (w 0x20cc41a89c10f96 0xcd42ca87f90f0a 0x133c02b817906aa 0x282c4c28361099a)) (q (w 0xede37c86288417 0x17e608385958cf6 0x98c16a45fb864a 0x184e05781068c13) (w 0x1ada314c3130529 0x25c433c465587ce 0x17741054659864a 0x1aae2d085d28d53))) (q (q (w 0x1b2e07780e70eb5 0x82c35484cf1289 0xc2c14a420b8afe 0x1be622a87308d53) (w 0x1d4a43bc8a512ed 0x94c149488f81d2 0x24be2488758914b 0x25961b089319036)) (q (w 0x52c0ce825d12a5 0x10742b1829292a7 0x25fe1a884c092d7 0x25aa4cfc5630839) (w 0x42a334c6690d66 0x269619386b38b2a 0x2592334c0ef0cd1 0x1c32105c20b0866)))) (q (q (q (w 0x27342fa460d8c1a 0x16c22fac14b031e 0x16ca4b2c6070e0e 0x2fc08649c585ca) (w 0x9c42b085b4938f 0x181c33087071393 0x198633c83208c0f 0x9c2318c6ff0c61)) (q (w 0x1c1e083862d11e6 0xc9a479c2510551 0x9942bd41af835e 0x19944e449cf87e6) (w 0x230425049c98e1a 0x283e27488269417 0x16c2508c31312c5 0x22bc35f4a138a06))) (q (q (w 0xc0a24dc49b0706 0xc642ed42cd859a 0x52c0ef85a9033a 0x22be11b83268607) (w 0xc1a4b7c96f0839 0x7641844a158402 0x19438e4305860a 0xec40a880930362)) (q (w 0x9c2184c4bd0982 0x233414a48b39166 0x221c0834a17864a 0xacc2cb4887852a) (w 0x13041d584be9433 0x287605e8a049437 0xc9a50fc9970801 0x3a43ae4a2185ca)))))) (q (q (q (q (q (w 0x28961a284bc9447 0x79c2d383930a42 0x15fc0a583030bb6 0x133c2668057066a) (w 0x82c4c285e51086 0x20f40cb835d0346 0x17942f1884509d2 0x20b2181c20b130a)) (q (w 0x1d742bd80e9083e 0x15fc18185cb053e 0x82c4c285e5099a 0x30c219881c853f) (w 0x17e419343038416 0x21241728303083f 0x178c42282390bba 0xa7c10589850bca))) (q (q (w 0x10cc05e881c899f 0x1a6439d82d7083e 0x52c26787cd0d7a 0x133402b83350afe) (w 0x178c42282391086 0xa7c10589850bca 0x133e189875c853f 0x13a441e83091295)) (q (w 0xdcc1b787110c9a 0xd84416866906ea 0x8e442184cd06aa 0x67410f82170fca) (w 0x178c42285dd053e 0x15c0a581a302f2 0xa7e10589850bca 0xb9412983031251)))) (q (q (q (w 0x1f942ee884902f2 0x82c14f87b30326 0x1cea181c9850bca 0x10cc2fa881d143a) (w 0xd5407783030f9a 0x1f944218057066a 0x82c14f87b30326 0x179441689850bca)) (q (w 0xa7e1b0820b130a 0xc0e2ad83a70aa9 0xc2607389f513e5 0x133600c80150201) (w 0x227a2e5c0bd0e61 0x100a2fac0bd08c2 0x12a426a45f988c2 0x402334c57f0c9b))) (q (q (w 0x27a234cc00d0016 0x205235ec25d13c6 0x3a43ac492981f6 0x278e4fc8104930b) (w 0x27d602a80570555 0x4a24fcc4a909a5 0x140c2d94115822a 0xa141658a14944f)) (q (w 0x3741544a15850e 0xd5426a4a298616 0x16d449586f69457 0x24ae44186f28def) (w 0x28b601880330515 0x87415180530339 0x28c628885c2945f 0x28ce41083e71061))))) (q (q (q (q (w 0x174a026c04d09a9 0x15dc1414a358ade 0x28e62c184d4946f 0x156a51dc577050d) (w 0x180c0044a3d87ba 0x28fe2c184d28c07 0x2906254858909a9 0x290e27684eb10a1)) (q (w 0x16d247fc31b11fd 0x5c41434a4588c2 0x292611082a6948f 0x161c2d0831b0ba6) (w 0x21e410e82aa9497 0x16940f38a4d84ba 0x162c43c4a4f8ace 0x27964f2828694a3))) (q (q (w 0x21e2340c6830d01 0x2542529c58711fe 0x15ea52ac25d1496 0x2c06c4a57814a) (w 0x14c15340d98026 0x28962898a2494b3 0x4a252dc4e310b9 0x18342db4a5d8266)) (q (w 0x1a0c31c460d8d5e 0x1abe17588ae8c73 0x22be2c8890d0649 0x17642ea853712a9) (w 0x217c175873e94bf 0xa4418585d494c3 0x1a1a531c5610b32 0x256e1a0838312b6)))) (q (q (q (w 0x29962e0856f0985 0x159e2eb85670bb1 0xdb22ebc14b145d 0x13ec2a0436d866a) (w 0x12ae19c84aa8a83 0xd4a1fdc33707f5 0x52c0ce43538666 0x6860a581a0833b)) (q (w 0x14920cfc14b033d 0x13e4293452589f2 0x5d60a481748a4f 0x5da0b9c14902e5) (w 0x16044f641778292 0x2ae16980aa8bb3 0x143a169c5811431 0x50c0c4450f89e6))) (q (q (w 0x61e0a181868313 0xd6a1a0c32b0681 0x13d4253435b865a 0x57e0a0815e894f) (w 0x1af248ec06b1239 0x3dc31446bd8566 0xee60ed83b893db 0x224a6c4f91299)) (q (w 0x17dc00445ff8bfe 0x262fe80088bef 0x11a017c60b005d 0x188404f40478c22) (w 0x17f632881d2813f 0x74a305c65303a5 0x1a541c141d38cae 0x188634b83828c23)))))))) (q (q (q (q (q (q (q (w 0xe0a328c69b0705 0x1a7c1c146538d3a 0x129e36a84a68707 0x167a2b2c6ef0ac9) (w 0x1c44023459f8e06 0x27e384809e808f 0x18722b2c7090ac9 0x1ba4017461d8dd2)) (q (w 0x18b6368862c805f 0x187a31bc6830c6d 0x1bfc322461f8d06 0x17f637f85fc8c8b) (w 0x18f2308c6ff0c21 0x1c042fb463d8e02 0x182e380860a8bef 0x18fa310c7010c41))) (q (q (w 0x1bc4324463f8de2 0x195e37886868c93 0x1b6a341c6f10d1d 0x1b9400446878de2) (w 0x74e37281d28013 0x1862328c6e50ca1 0x1b0c34446198d86 0x1a3e36186908d13)) (q (w 0x17fa348c6c30d45 0x1b0c32945ff8d86 0x190e33a86428ca7 0x7230dc6750c35) (w 0xcdc00e438b8716 0xcce199801c866f 0x7233ac77b0039 0xca400e4695901a)))) (q (q (q (w 0xcd619a801c8653 0x7219cc3390039 0xe4400e4387870e 0x1a5e3d6801c8723) (w 0x7234dc8030039 0x206400e469d8fee 0x1a8e408801c8d3f 0x72361c7fb0039)) (q (w 0x201c00e46d18fbe 0x1b6e3ff801c8dab 0x72372c7c70039 0x6c1c9401d8e6a) (w 0x1ba63bf83928037 0xe4a008c0110725 0x1e643744017802e 0x12ae0a784aa8727))) (q (q (w 0x19d2055c14d0155 0x1e5c34a4675827e 0xca63be83288d2b 0x129a19cc14f0671) (w 0x1dbc34b44a7828e 0x1a6e3c7869a8d2f 0x1a7a34ec7830d39 0x1e74351469f8f4a)) (q (w 0x1b0e3c386c28d47 0x1b52368c7770da1 0x1e2c36d46d58f26 0x1b963b986e48db7) (w 0x1d2200ec72b0039 0x199a374c2e305ca 0x554333c25704aa 0x2052377c27704e2))))) (q (q (q (q (w 0x219c00880170036 0xc4c07b82908de3 0x1c062c584d48dff 0xf6c2a947038326) (w 0x81c2e247098a26 0xa1239ac5250e23 0x15cc2d489e5060e 0x1dfe47f88e88ef7)) (q (w 0x1e662c8890d0641 0xc723d6c52f0aa9 0x16844a285d50446 0x1f7e12986fe8f8f) (w 0x9743fbc167050d 0x1f5c27387ce8ff7 0x1f9c27387ee8fff 0x2154273886e9007))) (q (q (w 0x207c2738826900f 0x1374273885a901b 0xb94175872e9023 0x1cd639a85c09033) (w 0xc4c12988b31135 0x243648685909137 0x14bc50cc19309a5 0x299e01a8282945f)) (q (w 0x251e1f583e9128d 0x29a608689f70811 0x23bc45a891904e1 0x198e331899c9233) (w 0x266a4cec5a10ba9 0xf241c14a6b81c2 0x32c34e4a6d878a 0x29c605c810c94df)))) (q (q (q (w 0xa42539c239064d 0x29de0708a7584b6 0x29e627684e910a5 0x267253dc44b0801) (w 0x37c0834a7d8b0a 0x158c1484a7f816a 0x22d444284031503 0x39c08386270c4a)) (q (w 0x2a1618987689507 0x19c2543c5a50b89 0x188a178c2f103a6 0xebc2e240098012) (w 0x2a2605885fe8ce3 0xa4a545c681064d 0x1bc04b4a8d82fa 0xf24250407b80f6))) (q (q (w 0x17c072810a951f 0x29ae0758a6a9523 0x21a2549c4530941 0x2a5627984f70b66) (w 0x159254bc4f70b61 0x16742da4a9984b2 0x24a607e89289537 0x2a76197832b0801)) (q (w 0x18461e786110d41 0x29f2350c5df1289 0x83414a4a9f8bbe 0x13cc54b4aa1841e) (w 0x2a8e0f685b6952f 0x322552c2dd1535 0x30408640098012 0xcf44a34aa780c6)))))) (q (q (q (q (q (w 0x2aa654e84030812 0x1bf2023c0470c49 0x14bc2ad4aab8c5e 0x2d40588464955b) (w 0x272c328899b0d76 0x2abe1b084d088cb 0xf841be4ab18a5e 0x2ad601c83329567)) (q (w 0x2ade16e830f0641 0x180255cc0af0511 0x274201460180be 0x5c34d409d816a) (w 0x2a8a55dc0110036 0x14bc2f84aa383e2 0x41a55ec5d50bb6 0x14bc26b4abf8c5a))) (q (q (w 0xeb41a94ac18b0a 0xfbc06a8416875b 0x2ad60a48ab487df 0x1a92561c3150649) (w 0xe6c03b83cf0c36 0x186e29a894480ef 0x2b1617d85190c65 0x21f2563c5df1161)) (q (w 0x143a564c3970732 0x108a565c6530dc2 0x15d42ebc5db0bae 0x2b0429784d10ade) (w 0x290c2c481a3159b 0x13ac272884b06c2 0x2b4629784d2959f 0x2b4e11582311235)))) (q (q (q (w 0x20ba56ac5df1589 0x1b0a567cacf09d6 0x20d400d8011002e 0x2a944568ab695af) (w 0xc5e339831695b3 0x114c339c4251051 0x2b762b785da95b7 0x2b361b085891599)) (q (w 0x214c26f885d0346 0x2b3c53c886d1072 0x2b1447f85d495bf 0xc82562c5a10bbe) (w 0xfa42004ae18d02 0xedc33d832095c7 0x2b9e3178aa695cb 0x2ba61e983d90de1))) (q (q (w 0xacc4d786bd02e9 0x2bae29984d682eb 0x79c4a885190b85 0x29fc553899a95db) (w 0x5c55a4a919522 0x17442b784d295df 0x1342578c5e30a5e 0x14bc10585d10ade)) (q (w 0xc82578c5e315e2 0x22d420249899312 0x29ee1f48a7a95e7 0x23c2184c3130611) (w 0x18ca57ac5e905fa 0x39c3594af78bba 0x2bee05e8a8295f3 0xa0a57ec3cb0941))))) (q (q (q (q (w 0x2bea57fc14d0292 0x15d426a4afb88aa 0x114c3f94b018846 0x35406b801c9607) (w 0xa540d3810a960b 0x19dc33d8885076e 0x5c3514b07864a 0x1d12584c8630036)) (q (w 0x29b42504b0b89d2 0x19dc4428290961b 0x2c461908561161f 0x16c2589c0cf0669) (w 0x27441934b158b36 0x2c124e8c2e90a0e 0x8840ce4b05819e 0x27aa58bc4d509a2))) (q (q (w 0x13f425549eb876e 0x2c6616b85b68957 0x1502533ca670509 0x19c457b4b1b8446) (w 0x2c7e2168ade963b 0x2272294c5350a51 0x5d2590c51708f2 0xa120bac2b314aa)) (q (w 0x20da591c0d5139a 0x8144f44b2589d2 0x168452a81750b86 0x20c20bac2b30bba) (w 0x20bc2be8af109be 0x20bc5928adf163e 0x8b45614adf963e 0x2c7e36784a09587)))) (q (q (q (w 0xc4c1484b258786 0xc243b44b2781ce 0xd0434486e09653 0x7dc0158b2b8a1e) (w 0xcf443e4b2d8806 0x142644588b50a12 0x712597c3b30941 0x60c1474b3180b6)) (q (w 0x6141494b338622 0x246c4e185ff14d6 0x62c18d82a6966b 0x2ce62978556966f) (w 0xba459dc233064d 0x2cfe0c582a6967b 0x2b025a0c5010b6d 0x17e2560c3610326))) (q (q (w 0x2d0e45a888b13a6 0x1642558c5851561 0x2d1e45a8b458dea 0x1022314c0e70c51) (w 0x134a5a4c33f0182 0xa7e2be84d1053e 0x121624483890909 0x1702244c5870d55)) (q (w 0x12c0264b4b8a22 0x2d36289855c809b 0x2d3e3da84e70f79 0xd025a8c3c306f9) (w 0x16da342c5f30d0a 0xfc420b488d911a 0x14540b684be96a7 0x2d5e2bf859696ab))))))) (q (q (q (q (q (q (w 0x82e268820b09a5 0x165a5acc4a9097d 0x12a425e4b5b8bc6 0x29225afc50116bb) (w 0x66c3344a498446 0x160452c85d896c3 0x17a42cb4a5984ba 0x67e029819e96c7)) (q (w 0x2d962bf84a90415 0x22a628888a916c5 0x25525b3c57d1339 0x23fc2b385d51492) (w 0x2da61ee855c9493 0x291a4dcc2f91371 0x2a8c1934b6b81a2 0x100a5b7c2e916db))) (q (q (w 0xa3a21ec43b087a 0x10725b8c143028a 0x24ac2c84b7381de 0xcbc1968b731257) (w 0xcbc061891096eb 0x22143794b778656 0xa445bdc59116f3 0x15ea5bfc25316fb)) (q (w 0x94c1384b818952 0x2e1655f86649707 0x2a725c3c8b50801 0xc4c1924a9d88a6) (w 0x10225c5c7551713 0x1d525c6c0bd08aa 0xcbc196841d01ee 0x2e465a38a9c971f)))) (q (q (q (w 0x1fe25c9cb750ff1 0x1bcc441842516e6 0x16445cac32f065a 0x2e661f184a2972f) (w 0x10725cdc883171d 0xd74268492b9256 0x2e7e2c1853b173b 0x2e862c1852f0ba1)) (q (w 0x16425d1c2e50641 0xb1c54c4ba58dfa 0x2aba163c331065e 0x2abe2548a998b12) (w 0x2e9e197832d0839 0x1bd25d4c5350acd 0x9c25c3c591170e 0x8140b94bab818a))) (q (q (w 0x2ebe23e85c6975b 0x24ea5d8c5a1123d 0xd1c2624bb38952 0xb1c0f682f0976b) (w 0x2e5e5cb87f4858f 0x2d9a5dbc0c31409 0x28743994b678bba 0x183c44087c505fa)) (q (w 0xb5c1968b8f0d72 0x2c3e58783209773 0x2e225ddc42d0ff1 0x144425f4bbd8472) (w 0x2f062908172977f 0xcac19780c30809 0x2f1613e84be9787 0x2c6e2e88b1b0ba9))))) (q (q (q (q (w 0xd1c25e4bc78afa 0x2a745cd86a69793 0xb1a54ec4330fea 0x1de419283211542) (w 0xb1e33786811012 0x205a3bcc56116f9 0x65451c4b7d9722 0x159251cc3650952)) (q (w 0x10a45c94b9b84a6 0x2bc4894b938fba 0x2f3637d85909797 0x15625e7c90d064d) (w 0x8242934bd18432 0x2f5625484c097a7 0x135a5c5c2391715 0x26425ebc58906c2))) (q (q (w 0x81c293499185d2 0x2e4c21a881297b3 0x10cc5db87f49727 0x1f7419689070f8a) (w 0x1f725edc57d176f 0x2e3c35c86811716 0x2eec5ed87ab0fba 0x2f6e17285b69717)) (q (w 0x9ba5eec6e70a95 0x2a743ee4bdf85ca 0x205c54ecb930ffa 0x2e2e5dd8b8b0bba) (w 0x2a762168a9d0ff1 0x164e2b685930509 0x137c40085a11461 0x140425b88009777)))) (q (q (q (w 0xcac2d08af71462 0xa2225bc5e90662 0x12dc14f81510aee 0x1eac5dd88050a5e) (w 0x1b5c3e28593176e 0x2ee435a80af0186 0x10cc3fa8b8f140a 0xcb454e88170bd2)) (q (w 0x1fe45c5880f0fba 0xbf451844b7885a 0xf4c2ad45938b42 0x1f745c88b968daf) (w 0x12dc4098b930ffa 0x39c18982c6953b 0x1fd45bb8b8d0eaa 0x22d437e8a9d0656))) (q (q (w 0x2e4c3fe85910dea 0x2e543ee84b71026 0x12dc40987dd0b22 0x12de0a884c4858f) (w 0x1eaa3eec30b0641 0x2eb425e4a9d89ca 0x71a5c5c5750982 0x8e45454b938326)) (q (w 0x12a40b584c09517 0x2e5e2c682ae972b 0x168428885df0b81 0x2ede0c982aa975b) (w 0xc2c5dcc229115d 0x2f8615882849777 0x1fe43aa80e91255 0x10945f1c32f065a)))))) (q (q (q (q (q (w 0xac40b4895c97cb 0x2ddc3e28a9d17cf 0x22d420280af058e 0x1fd419585910dea) (w 0xa2254ec32f17ca 0x2fa6163825d05fa 0x2a7654e84dd1001 0xac43fe88fb16f9)) (q (w 0xb1c27587ab0852 0x2bc5bb87c517c6 0x22d420280bd0e66 0xcbc19585910dea) (w 0xb525becbe50fea 0x79c19485a50232 0x2fa414d816d02e2 0x66c40b89cd12a6))) (q (q (w 0x1ff426a8b91032e 0x12a45f3842906c2 0x2a744028b7d1002 0x101405780bd0e66) (w 0x1f1437a825d116a 0x2f943fa8b770b22 0x202c3be8be30b1a 0x466163832b065e)) (q (w 0x179c1c283d70a51 0x4400d869c8a53 0xa0a399c825002e 0xa9a3bec16904be) (w 0xf9c495480b8b16 0x254e2c184d09257 0x2a761d1843b0705 0x135a4b3c58b12cd)))) (q (q (q (w 0x2df629784d78b06 0x80401cc03902e5 0x15bc25f8be3897a 0x17a428888d50b82) (w 0x2fa6254870297cb 0x2fae05b80c70c05 0x12225f6c45313a9 0xb2c0f3448991fe)) (q (w 0x2fbe2e285c1040e 0x2c2643180111611 0x1932333c66704e1 0x290c272885b06c2) (w 0x2fc629084c28c9b 0x89611283bf0a81 0x220c14980450839 0x3e437e86f30cde))) (q (q (w 0x2fce248874a8a83 0x2f7e0a0814517bd 0x13743b68be70f19 0x10b43c24bf589ca) (w 0x2fe6074874a97ef 0x19d425582d114ad 0x5840c8819303ce 0x160412e8795027e)) (q (w 0x295e2ee82d285a3 0x100c22984350f11 0x41c31388b517f7 0x19d407e878507ce) (w 0x1e8c06a80d10f02 0x28405780dd14ae 0x2b96572810697fb 0x1ca417580af01ba))))) (q (q (q (q (w 0xc2c52b87a317fa 0x189a5ffc2b314b2 0x118417581071686 0x19d406b87811687) (w 0x2845fe872917fe 0x37452b87a3015e 0x27fe25589fe97fb 0x62c0c9867511a2)) (q (w 0xa142c0813f00a6 0x59c5f382b304ba 0x15142db49bb9376 0x19e433f888b117e) (w 0x26ec3b68239064e 0x178c47f879b054e 0xb4c219878108a6 0x279416b84350f12))) (q (q (w 0x1e5409f8bfd050a 0x1e8c159858104ba 0x3a45fb454594ae 0x1ca43d18b430e96) (w 0x9744e68a15015e 0x29343ca8a570bb2 0x4fc15985810a8a 0x2d0e21987809377)) (q (w 0x5a416849bb9376 0x4fc0b68a5285a3 0x9744dd82830f2a 0x1e32529c5450566) (w 0x178c3cd4bfd89d2 0x1db42cb8a5317fa 0x1af414182ab05a2 0x293412e89bb050a)))) (q (q (q (w 0x15142ec82b30b02 0x151606b87f685a3 0x22ba35ec0fd11b9 0x12ac4d847f78616) (w 0x4fc0b0816903ce 0xb2c14148dd8f2a 0x1e624d8c2b104ba 0x2aac086479985d6)) (q (w 0x294e02d89bb8b22 0x79c14181fd0396 0x4fc05288dd1362 0x21e452680af0f2a) (w 0xac412e82ab0326 0x299a46ec2d10f3e 0x72c4d881e703fa 0x237433a81670062))) (q (q (w 0xaac52688790322 0xac412e8795027e 0x59c01881c691bb 0x2aae3168bcc9363) (w 0x2ff606e8bcd820e 0x2bc168879f11ba 0x2ffe10c81c291bb 0x40246ec58711b9)) (q (w 0xa9c029819313fe 0x1a04190830b11d2 0xb5c46885910dfa 0x2f9c158825d027e) (w 0x1e7c2c3841911ba 0x29c08048d185a2 0x974468828493ff 0x161c59b88dd0562))))))))) (q (q (q (q (q (q (q (q (w 0x19d2468c2b104ba 0x237415580fb0ff6 0x9742c682b10d7a 0x64c5fa87908d7b) (w 0x1e7c46887850d7a 0x155a35ec8dd05a2 0x65c4fc47fb87ba 0x1af4272876c91a3)) (q (w 0x234246ec2d10f3e 0x13ac3cd878d0a66 0x23743c8858b09da 0x1af43b682d10f3e) (w 0x27e61b08a4091bb 0x1e34520c4a91561 0x1e6c272879109d6 0x16ac00d4b3789da))) (q (q (w 0x5b4289867503ce 0xd1c49d84bd02e2 0x16642b283e70f02 0x51c3ca813f028a) (w 0x66c276879b11ba 0x12a4268835d09a6 0x1e442c584eb0f1a 0x1db4168879f09ca)) (q (w 0x2fcc3c4413f8d7a 0x15ec44a85e711bb 0x12a42c5852f027e 0x13b43cd84e50f22) (w 0x13ac3c68b370f0a 0xb443cf86bd0eda 0x1e7c2c886f504ba 0x194086413f85a2)))) (q (q (q (w 0x19d6008867485a3 0x29f235ec51116b1 0xa1a44acb710616 0x3bc3c24a7d8af2) (w 0x5140a188950526 0x4fc3ba85e116f6 0x225421a879e912b 0x2cde0778292912b)) (q (w 0x22565fb889511b9 0xaf246ec16d13dd 0x160c3554bf38346 0xc4c3a54bf58a5e) (w 0x1e7c3a5cb7b16e2 0x225609f8775112a 0x51c0a283e70ac9 0x5140a18b36828f))) (q (q (w 0x1e040a3866b166f 0x1e1409f87750866 0x16c5a84147885a 0x100408584a10676) (w 0x22d431688bf06aa 0x2cdc335866d1316 0x114c0a2814301de 0x10cc0a387810abe)) (q (w 0x22543d1813f0eea 0x10d43c4842d0f0a 0x51e229889e8287 0x1e7c09f874b0ee9) (w 0x63c575413f8286 0x1dc44778bde8287 0xd1c20b474b827e 0x1b5e29a86d68f13))))) (q (q (q (q (w 0x1e7a44ac36509a9 0x1d2c37a85910866 0x14bc14f474b8f02 0x19944818bfa913f) (w 0x1dc406183e7130e 0x261a575c74b027e 0x2bac3cf8b5191ca 0x1d2e09f87710e96)) (q (w 0x165a575c451151d 0x41a5b8c581056a 0x199431680c317f2 0x261e09f8771130e) (w 0x23941374b439686 0x23462c588d096f7 0x2f7e5a188e50f3d 0x19d23c6c4e70f19))) (q (q (w 0xfc41f9836506ba 0x13843c8878917d2 0x1dd43c6851d0f2a 0x19bc2768b370eda) (w 0x16442ef86fd0f36 0x1ca45d7847d0b8a 0x9bc05780bb05ae 0x5142d08bdf04e6)) (q (w 0x1e8c4c387810282 0x1dc45a1879f0e96 0x5165fb8141827e 0x128233ac4a91175) (w 0x2d443c047298892 0x1db628c85c88e97 0x5043c284250e95 0x4fc3b881450f3e)))) (q (q (q (w 0x4ec1ef807a827f 0x50619884a680f7 0x29620a2c3b117a5 0x177c5fa43318566) (w 0x129e2c18b5a8763 0x82a3a5c58315e1 0x160c517420b8afe 0x1dd62bf8b808ee3)) (q (w 0x164a3c0c5e91151 0x13cc54e45938bbe 0x1dee2d0877a8f0b 0x2c72284c45d0a11) (w 0x13b4326478d8b42 0xe3e1c785288c9b 0x175a294c5871589 0x8d44e845d78b0a))) (q (q (w 0x1e562c38a488f23 0x2d6a3cdc5831579 0x17743c6479f8afa 0x1e8e22e8ac88f1b) (w 0x22a627284eb1095 0x22ee3df80730e45 0x261e3df806b1029 0xe0a4e8c15711cd)) (q (w 0x2a22517c44b08a2 0x2bba05cc13f0172 0x4fc3424a498036 0x29662f089448d0b) (w 0x9da544c5e71731 0xb5c2018a9d91ea 0x2af62e085c30892 0x2b162d1846f11d5)))))) (q (q (q (q (q (w 0x15ea564c3770aa5 0x1a443704aef8956 0xfb4071841c8dc3 0x16d44cb85f895e3) (w 0x4224cbc5610ac6 0x213c55d4b1d81de 0x16842c3857a9577 0x119c2398aba966f)) (q (w 0x81c5f78a5e9687 0x23242e089450a6e 0x1e3c427861b1686 0x1afc24c4b438b42) (w 0x2c4a5a8c6210d7f 0xdbc20b4b1381ae 0xfd42114b5b9626 0x113c2004b998b0a))) (q (q (w 0x4fc30186850706 0x3cc12d829297a7 0x11744d5840097bf 0x135a4d5c88b116a) (w 0x116c3924bf58a7a 0x17744a247138e26 0x2f8612e8be08e4b 0xd6a37bc6f70b21)) (q (w 0x95443f46938d26 0x1cd428f85c090ff 0x2fe62ba841697ef 0x1bba5fdc0e90215) (w 0x4fc2f946ef827e 0x17de09f85f68be7 0x180a4a3c13f128d 0x4fc4cd4603827e)))) (q (q (q (w 0x17fe09f85fe9337 0x196a48dc13f1235 0x4fc4e1465b827e 0x17f609f85fc9387) (w 0x74a305c13f0c15 0x4fc55441d3827e 0x235e09f88d69553 0xbc2569c13f15a5)) (q (w 0x4fc54842f1827e 0x119609f84649523 0x29aa004c13f0011 0x4fc59a4a6b827e) (w 0x199e09f8666966b 0x157209fc13f17d5 0x2dc25f5c2290786 0x192c0c34c018bd2))) (q (q (w 0x13743f44c038bfe 0x2ecc4184c058fce 0x17fc48d4c07905e 0x184411988d69813) (w 0x302e06188c28467 0x1ec250cc4a91431 0x155a606c82f02ae 0x1852607c20503f6)) (q (w 0x1902608c0670be6 0x1c92609c15f0bfe 0x5c36d4c158afa 0x305e421801b0022) (w 0x306628b83d90aa5 0x2b4a60dc6030705 0x30761908327061a 0x9ca60fc5110ab9))))) (q (q (q (q (w 0x52c4da4c2182ae 0x9c40148c12936b 0xac44d74c1384de 0x6541b584d49847) (w 0x122c4e54c258b12 0x62c4b94c27891e 0x160415282a912e7 0x25cc3bf4c29856a)) (q (w 0x23fc2ed4973854a 0x2eae1718baa9857 0x15125dbc58b176d 0x35c20b45458562) (w 0x94c0778290985b 0x183c45a89a0985f 0x28624d0c6fd0dea 0x13e45e44a198b16))) (q (q (w 0x15c2684bc989fa 0x1a0c1ad4c3189a6 0x5fc4f94c339396 0x30d6061810893e7) (w 0x235a61bc33b0811 0x67c1544c398a0e 0x160c2e9419f854e 0x1a4e30186929877)) (q (w 0x1d0e4358baf0e85 0x1bcc337888312d5 0x1fb407785910dfa 0x13440bc819306aa) (w 0x13f454c883509a6 0xe425e47ed89f6 0x12443b24039897e 0x30f616b8bce8ecb)))) (q (q (q (w 0x176a61fc3b31835 0x12fa620c5830fee 0x7940f0884f118e 0x219a463c4fd09f2) (w 0x13fc421820b1882 0x310611484fd09f6 0x3bc540ca8116e5 0x1bcc44186fd0cde)) (q (w 0xc2c2c185da9887 0x31165dc84fb09fe 0x3104622843510cd 0xb8c17287429883) (w 0x1d0e27c84ff05ae 0xcec22480c30811 0x21ac41284bd0b8e 0x24cc16b82e50e86))) (q (q (w 0x1a0427e84f909fe 0x164437a88b50dfa 0x1d0c26e884e8e87 0x231a3a1cc4110b2) (w 0x21643a187d509ba 0x2f2442747439882 0xc72622c4dd1267 0x13ec2ee86ab16e2)) (q (w 0x7962be81e503c2 0x15f427d84ff0ba1 0x1f5426d88c6988f 0x216426d89329893) (w 0x311c2f188631882 0x21644d18c489267 0x311c2f188631882 0x21ac499882508a6))))))) (q (q (q (q (q (q (w 0x7963a1886703ca 0x79442185e50ba1 0x219c2be84fb09fe 0xb8432d41e58e86) (w 0x1394433474385b2 0x312617488d69267 0x312e18580dd055d 0x2162476c22911d9)) (q (w 0x7943dd8c4109ca 0x15f42f185d09883 0x7941268c4110ce 0x78427d84ff03b6) (w 0x166c22785b083b7 0x6ce0d984c483c3 0x20920f2c2e5179d 0x2494617424d8866))) (q (q (w 0x249626d885889ff 0x235a620c5dd188d 0x138c3dd4c4d846a 0x13ec14f8924989f) (w 0x311c2f1886309fa 0x24944638c4e924b 0x13f427d829f10b2 0x249662385e310c6)) (q (w 0x24943ea89c10499 0x17944218c4110d6 0x54413b424d988e 0x24961f384008bcb) (w 0x1656192859517f5 0x310605f80b31669 0x41a623ca6b1385 0x9541374c4f81c2)))) (q (q (q (w 0x314e2278ae298a3 0x209236ec5fd0db9 0x22fc2508453188a 0x93443385910df6) (w 0x21642c187ec988b 0xf0c1ee8843188a 0x76c27c84fb0aae 0x24ca3f6c24d10ce)) (q (w 0x1d9441a4933849a 0x13f449988591562 0x1d9643187ed0f76 0x13ec3b287fb1085) (w 0x1d9643181db09f2 0x218c3b285df10d5 0x76c27c84fb0aaa 0x5f44cd41db90c6))) (q (q (w 0xba45e747659386 0x166c21d85b08fdb 0x38c07686028ff7 0x219c27687ba9087) (w 0x16ca3ddc1db049a 0xc7a431c59d05be 0x2162435c2e9046a 0x13f427d84e11532)) (q (w 0x244a27dc24d10ce 0x30c47348598676 0x10c020896a9267 0x128a62ac0ef188b) (w 0x182c32344a387be 0x25a44894c57830e 0x2f2441a88250186 0x213c46387d509f6))))) (q (q (q (q (w 0x1eec27e84f909ce 0x76e126886703b6 0x1312126c3e71355 0x115c57e437186e2) (w 0xc7c0d2896289f3 0x2b0c1e388d6834b 0xc2c0bc8962878f 0x13f6063899a89f7)) (q (w 0x1eee02f80ed0211 0x26723eac2eb1489 0xd6420e48258bc2 0x247a41ac8430c06) (w 0x2ec442f484f8bda 0x2d0a433c83f0e7e 0x1f9c41e88550b0e 0x194435d8462918f))) (q (q (w 0x3b402f810a88c7 0x113c2cd86f68d77 0x291628585b292d3 0x16ca57ec8c90eb9) (w 0x9c3424bb18b3a 0xed4013895a9793 0x43262cc41d0212 0x10f462c4c5b804e)) (q (w 0xf9c2018405073a 0xed42fb86be98b3 0x3176021810a8d7f 0x27122d7c5af04ed) (w 0x9da62fc4f309ee 0x1d42630c15705c6 0x6c3724c638186 0x319e074875098cb)))) (q (q (q (w 0x3196008801718c9 0x31a6170815b04ed 0x2d2a522c2e91489 0x1f3c3eb85e10b42) (w 0x2ec2635c7cd0fb6 0x76c5274bb185ba 0x31b60cd84d4949f 0x1bb627b84f50dd9)) (q (w 0x54e0a982e104ed 0x31be29784a912a5 0x272a638c587055d 0x1312639c45d089e) (w 0xb7c6284c758a22 0xc3c18a89c298a3 0x10141ce868498ef 0x16fc2614c798806))) (q (q (w 0x31f62b085b098f7 0x1f3c3ed8bad0fad 0x32065be885e98ff 0x147c2c388ff1339) (w 0x2d2c2e0879d0fde 0x2992641c1db0b42 0x144446a82d70bca 0x251416588d88bcb)) (q (w 0x524100856914be 0x28c42888c75097a 0x30ea46cc1db0b42 0x12a45684c858a5e) (w 0x1a243204ad18b06 0x11cc30d8c64990f 0x178463587d708ce 0x12f2632c1db0f9a)))))) (q (q (q (q (q (w 0x3cc53a4c6b8ade 0x322611c88ae94eb 0x79a645c17f06b5 0x76c4ab41e783b6) (w 0x18160ed860492af 0x273217bc1db05ed 0x76c4a549cd83b6 0x23fe0ed88fe9297)) (q (w 0x29524a8c1db12a1 0x76c3bf4a5583b6 0x460ed80108eff 0x6a00bc1db002d) (w 0x76c294401b83b6 0x2bb60ed8aec8a53 0x5d2591c1db1645 0x76c3ca417583b6))) (q (q (w 0x2fbe0ed8bee8f2b 0x2922244c1db0911 0x76c6144a4983b6 0x30ae0ed8c2a9853) (w 0x25ca4dac1db1369 0x2a5c43441db83b6 0x1e74568879292e7 0x1b92646c14b0f1e)) (q (w 0xed45a84c8f8022 0x324e188891a9923 0x1b4264ac52f12a5 0x1a7a64bc0110036) (w 0x5c36a4c998036 0x150264dc0110036 0x4fe09f854184a6 0x323a64ec5371479)))) (q (q (q (w 0x12fa647c01b002e 0xa1a64fc1650a2a 0x1312650c14d0292 0xa22651c1650a2a) (w 0x13142bb85011632 0x6c34b4b198982 0x29545f04ca58022 0x15b412f87c697c3)) (q (w 0x329e06187c28f8f 0x318a09fc3e7027d 0x2f6c3f94c638922 0x32ae2b0826e9953) (w 0x326600880171931 0x32b616c82e11235 0x16d2657c0c30f99 0x14dc4a84cb19956))) (q (q (w 0x4400d87569967 0x6340e34cb5802e 0x23662ef88d8996f 0x2cfa65cc16917a9) (w 0x13341554b3f91fe 0x17408544cd8296 0x32f607481069977 0x79a65fc4970eb9)) (q (w 0x714660c243048e 0x331631d815e9987 0x1742663c1691845 0x76a664c36d077a) (w 0x243c4bb41db91fe 0x6c00b801c921f 0x13ec1d84ccb8022 0x2f9c41e44fb96fa))))) (q (q (q (q (w 0x245c3bb4ccd8f9a 0xdf2667c14d0296 0xb463c4cd1874e 0x3356639840099a7) (w 0x155266bc1eb064d 0x329266cc52f048e 0x5c64b4ca5802e 0x2ede12e8bb6992f)) (q (w 0x336e188822f115d 0x29d466ec211030d 0x1c0c36a4cdf97be 0x338e0c9880a99c3) (w 0x339637e862f1125 0x79a673c2d503cd 0x3043014ce98b4a 0xce46704ceb816a))) (q (q (w 0x215447d873c99c3 0x333666687e499db 0x9c4677c1f302bd 0x2f43a34cf184e6) (w 0x33d6248876899e7 0x2f43934cf7908e 0x33ee05e873a99f3 0xa9267ec39d08c5)) (q (w 0x71c10c89870142 0x2f9c0d189b10386 0x331c4a8818b02d2 0x26c63d0887110a6) (w 0x134a67fc16513dd 0x11a43784d018a66 0x10144fb88929a07 0x14e42ac49f787ce)))) (q (q (q (w 0x34164a885bf0486 0x2b92683ccf30d6d 0x342616b82fd19e6 0x22d4316896d18b1) (w 0x1da2685c66b0cda 0x17b45a54d0d81ee 0x344628f81e69a1f 0x1df451b89ef03cd)) (q (w 0x71c0e5821712a2 0x344e29e829e8efb 0x1d7a68ac2410391 0x266c6134d178922) (w 0x346e34086ea9a33 0x34763c6852515ed 0x1df60b489090ef9 0x2afa68fc0450d25))) (q (q (w 0x2f44fb4abf81de 0x32de0358cb69a43 0x348e2be85dd120d 0xa2c12f816103cd) (w 0x349e4e68d25850a 0x180c55f866d14ed 0x34ae62a810a9a53 0x2f62696c4530d6d)) (q (w 0x1812697c4bf068a 0x141461c460586f2 0x1b4406587309873 0x11a423a801a9a63) (w 0x34a402289789a67 0xe0c2318a1d157e 0x3bc19e833f07fe 0x118e62a8108867f)))))))) (q (q (q (q (q (q (q (w 0x42a4bcc0411821 0xcec58c4abf93d6 0x8bc1924b198802 0x34d618987509a53) (w 0x341269bc0e90ed1 0x160c52c4d0587ae 0x11d46814a598a76 0x14dc1218a3c9a07)) (q (w 0x144c1a284c49a73 0x34e44a88a309a77 0x115435b4d3d8b42 0x119c2398c8e9a7f) (w 0x350e44d87f09a83 0x35160b5834b0989 0x220c316890318b1 0x4226a3c65f0cca))) (q (q (w 0xb401289190c4e 0x352e3ee82a89a93 0x13026a6c02d1231 0xed468f4d4f8ad2) (w 0x347e1f3841d0526 0xcd26a8c88b17b5 0x23d45d549f593ea 0x68247ac25312ee)) (q (w 0x5e41494d53842e 0x355e19d8af29aab 0x356622e844f11ad 0x2d7a36ec6dd0a1d) (w 0xf342504b5f8676 0x226e44d87689ab7 0x223a6aec3d90ab9 0xc4c444488f81de)))) (q (q (q (w 0x358624887669abf 0x70a6b1c649184d 0x7226b2c1490296 0x359e0c9870306ea) (w 0x1f926b4c4351079 0xd5c60d4d6b886a 0x6146044d6d86b2 0x31e401684049adf)) (q (w 0x35c647788b504e6 0x1da26b9c23d0649 0x18c431d4d758dfe 0xb640af844b022e) (w 0xc079809f05c2 0x35c413882730806 0x23d412988ef116a 0x2bac68c409f87ce))) (q (q (w 0x106424e8436822f 0x34343f8463187fa 0x324e1868c9291eb 0x3436687856f177d) (w 0x147c6bbc8ff1339 0x125c67e4d798c66 0x195c1a04d7b892a 0x9dc4e589191a92)) (q (w 0x41c6a3845f0c4e 0x30c40983e71a0e 0x9da6a3c74705c6 0x23bc45a891919a6) (w 0xd1463585c099a7 0x9413b4d498a3a 0x3bc6af87689afb 0x196c17088809aff))))) (q (q (q (q (w 0x28bc186831111de 0x123c44486b70c4e 0x33f45794d81820e 0x2bce08386b70c4e) (w 0x1d8267ec4351089 0xe145e34d838922 0x2dc46b547358e6a 0x361e17b85c49b0b)) (q (w 0xa3416383e71b01 0x1e726c0c0ef0186 0x22226c4c149177e 0x16842be85d50616) (w 0x362e16b82769113 0x135a6c6c60f04ed 0x10d43e64d8f8a62 0x364e0a88bd49b23))) (q (q (w 0x36561a581710981 0x20f2029c05309a9 0x1e3a6cbc7b309d6 0x53c3b784eb177e) (w 0x290c5a74d998292 0x1cb42768744969f 0x1dbc2768c8c9b37 0x2114273883c9b3b)) (q (w 0x368629e84d29b3f 0x1e9a6d1c4eb0f4d 0x216a6d2c7d709da 0x2e526d3c7b709da) (w 0x2bc4f84b958696 0x36a61ee8c1e93e3 0x31e65e1825718f1 0x13b40d18d990f39)))) (q (q (q (w 0x1a143178c5a9b33 0x36ae2c889130dfa 0x36ac37a845f12e1 0x220222fc3e70b22) (w 0x244a4b8c9b719de 0x1f4a677c8e70966 0x33942c84dad9736 0x3b4071845e9b5f)) (q (w 0x1bf4195862f020e 0x9da22fc5911226 0x13844254db193ba 0xd746c74db390a2) (w 0x36d625982769b1f 0x368266cc51919b1 0x36862c181e7136a 0x2d5a4afc34512bd))) (q (q (w 0x14642444db78572 0x12226dccaf70a5e 0x36ee297820b029e 0x1dcc6dec52f0911) (w 0x2bdc28c8dba9b7f 0x36ec3c58db89b77 0x1ada6dcc4351b6e 0x17143b4844901d2)) (q (w 0x36e43ec80c30b42 0x14640f34db987ce 0x32f43a68dbc9b77 0x30c13b86650c5a) (w 0x1eb26decdbf02ae 0xb5c6de851903fa 0xa6c1b98b7c8f5b 0x14bc1d884891302)))))) (q (q (q (q (q (w 0x1eb63d68db69b7b 0x19943168cbd0ed1 0x55c06182771b7f 0x14640fe85549b83) (w 0x1eb46e087d89b87 0x36f46db47ad85ae 0x1eb4429878f16ae 0x18c442347ad9b72)) (q (w 0x18c63d685e90bda 0xfea3d6c5311739 0xa5c47f857b0032 0x17142c0846f133a) (w 0x2bdc28c85e90b42 0x2d9c14b857a973b 0x2e743c684830882 0x16042cb85a10b8a))) (q (q (w 0x17a4255841907fa 0xae44824297893a 0x20fa14bc2970907 0x1d7c26f8b9d886a) (w 0x100c358862f197a 0x30c2d085c50892 0x17a4318829707ce 0x36de47f8b66852f)) (q (w 0x241457b85190572 0x1f4214bc2970ee6 0x2af26dcc7cf09be 0x36f61f385bf0186) (w 0xbdc48189770e7d 0x122413b85370cca 0x370616b87930186 0x37026e2c5370911)))) (q (q (q (w 0x37060ab851909be 0x16846decdbd0b81 0x345c1f381571b82 0xbfc6e24dc18bd2) (w 0x2d0c41e4dc585ee 0x37042f48b9d09be 0xa5e2c082970c62 0x120a29cc5390aa5)) (q (w 0xa5e3188db9052e 0x18cc28c88ff0ba9 0x161c2ef85a10f42 0x2d0e26f885c8907) (w 0xa5e318829710a6 0xddc318c1fb0ab9 0x1d821bbc039097e 0x144457b4db9997a))) (q (q (w 0x16e40d68dbc9b83 0x18bc288810d1b82 0x11241f384030d62 0x12f22dcc5e917ca) (w 0x16e414b437786ee 0x28343e645b98186 0x16e62dc84351b7b 0x2ba401c8631097d)) (q (w 0x17242e1846f0ade 0x7ec25f46318a22 0xafc0cf4dc18072 0x11dc0fe83010596) (w 0x15dc2548b4b1462 0x86c6e085690ade 0x211c6d483dd0aa6 0xa5c2dc8cf50a22))))) (q (q (q (q (w 0x2ba429c86f09b83 0x15bc5a5847f08de 0x18c417f82f70072 0x226a01cc7a10a22) (w 0xe43a380c505c6 0x1f6414b8dc10fe2 0x11bc2e340398b72 0x177c01c42978b46)) (q (w 0x14e6248874e8073 0x16e621a85a38f66 0x232201cc0390f7e 0x32f43a7463188ee) (w 0x13a455d489b8c5e 0x15fc392853b1612 0x137c274885a8e4b 0x20fa574c4910ebe))) (q (q (w 0x2ba44228dc189c6 0x371e271884a95d3 0x11bc23f872515d1 0x14f417b47258072) (w 0x1f9c3c78ae98912 0x9c413b825302ae 0x35826e4c2d705fe 0x372e45882d71202)) (q (w 0x372c6e6ccbd0eb9 0x22c46e486650c5a 0x372e68b883c9b93 0x372639280391b92) (w 0xe46e485a10e69 0x135a392c0c30e4a 0x14f424447358536 0xbfe17f8ae89b93)))) (q (q (q (w 0x55c13b82e31615 0x250a574c6b10c1e 0x2ba4428873d0472 0x1d124a1c6b10d02) (w 0x2402574c84512ee 0x100c22488b105ae 0x24061f3894315d2 0x240441e89770e79)) (q (w 0x1c9401c83e71286 0x1d14274873c9203 0x1c9448080c51287 0x38c66947258072) (w 0x1c9621a87249203 0x1eca574c4db0f6d 0x1c942dc4b0b886a 0x373e2ff8cac8e4b))) (q (q (w 0x2af2392c5dd0e49 0x352428e83a9096e 0x35266b08844957b 0x2a9c08b4dd1886a) (w 0x3b4071862f0d92 0x100c35b86b1116a 0x1694688411787ce 0x2fbc22481169a23)) (q (w 0xc6c3aa874d0ec6 0x16844828b670572 0x36da08bcdd10922 0x3a435b844917ee) (w 0x2af421a878b0eba 0xf9c48285a10572 0x17743928039022e 0x147423f85c0822f))))))) (q (q (q (q (q (q (w 0x16e406181168e4b 0x45c6c88a0d022f 0x171468885c8822f 0xb2c1804d1185ee) (w 0xc062d088c917ee 0x32b25d5c2531755 0x11dc6884bf7845e 0x36de29e88d09b23)) (q (w 0x171468882d71a86 0x33d26a1c5a10f42 0x350c1804dd1822e 0x2e7c3788467133a) (w 0x13a442984a9157a 0x21b43df83e70b06 0x211c2f085a10072 0x45c3ec8dd10ed2))) (q (q (w 0x350e52d886c957b 0x350a6e8c4e310d9 0x45c3df8039157a 0x2af6274886c8073) (w 0x45c3ec80c30071 0x374e27187be8073 0x2b6056844507f5 0x1116131896705aa)) (q (w 0x2af63df8abd10a5 0x2eda2a2c25d0a89 0x178430d4bb78562 0x36260a78d889bab) (w 0x251a6d4c5ed1b51 0xcac342432f865e 0x251e2c38c2a8d0b 0x1a4a580c5891601)))) (q (q (q (w 0xcb45e44693865a 0x13360a684cc9793 0x34e2615cca11a4d 0x2bfc6924d278bce) (w 0x34e62ef8dc49a4b 0x256a4cbc461132d 0x31943ed495b8656 0x30ce1968c3298cb)) (q (w 0x26c23e3c25d0f8d 0xac45f049b18562 0x30e62798c3897c3 0x357a6b6c32d1ad9) (w 0x1466f4d5f81ce 0x34162f68d0499bf 0x347a5e9c32f17a5 0xcb435f4d1f971e))) (q (q (w 0x2f260218bc88d7f 0x45a5b1c57f16c5 0x112435b4dc594ae 0x37662d08ba09baf) (w 0x3bc35b4ddb8bba 0x11246ed87ef1bbb 0x17742d083e711d6 0x1d140778d3e91d7)) (q (w 0xf9c6ed87ef108a 0x1962475c43511d6 0x2674185823907ce 0x17742d085c50892) (w 0xb5c447841e8cb3 0x23ac11c857f0cb2 0x23ae19a8b168cb3 0x16e269fcdd717dd))))) (q (q (q (q (w 0x196608b8dc50cb2 0x295447f851f15ed 0x292c0cf84cd02ea 0x9742c082b30bba) (w 0x45e32c81170832 0x35ac52ac4910ea5 0x26741118d3e9b8b 0x15f41f38793182a)) (q (w 0x34fe07785dd0b42 0x18944ce88850d51 0x5fc354c0ef020e 0x371469f857d0bba) (w 0x45e32c81170b72 0x28c22dcca550fc9 0x30ca32cc511178a 0xad42dc4d3f873a))) (q (q (w 0x12746c24dc5920a 0x361608b8dc50bd6 0x1b644db87d30c41 0xa3416384f10966) (w 0x131c0d189f7067a 0x189c477848b091e 0x1f3a278c0ef020e 0x30ca310c0ef1112)) (q (w 0x28143e986a9008a 0x360236cc48b091e 0x1b64444c2530dda 0x1b4c31084f115d6) (w 0xf9c08386250c5e 0x3bc2bf84c7022e 0x357c3ae44f19b0a 0x5e435446218f9a)))) (q (q (q (w 0x2814254835509aa 0x15fc6c2862109e2 0xf9c44444f18bba 0x15f426486a88db3) (w 0x281431286d90fa2 0x177431080ef020e 0x13c621a8d8509e2 0x17142e485a51b75)) (q (w 0xde4262462185ee 0x1f9c26d87ee8d53 0x45c69184f08db3 0x13c61af837c822f) (w 0x33da444c169177d 0x23fc52f4d81822e 0x1e846ddc5871b0b 0x35fc3f883dd088e))) (q (q (w 0x1f6401c8d810bda 0x81c6bb4dc5822e 0x1adc22488c90b82 0x35fc3b487f101d2) (w 0xf9c2d085830bc2 0x45c3ec8d810f42 0x351c18d8d109aef 0x125424b8449133a)) (q (w 0x1fc407485870d6e 0x214c2f08d7f0ed2 0xf9c6bb885d09b6 0x1f646c088650f42) (w 0x344608b8dc510da 0x171a6a3c56f0b8d 0x31ae224833b18d6 0x1e842418cb30911)))))) (q (q (q (q (q (w 0x30da241cad50bbe 0x2eb446c88b50892 0x137c4f688530cd6 0x1da45d0885d02fe) (w 0x120c3f885df0b42 0x45c43681171a22 0x2b5624188f48913 0x214c683833f1a41)) (q (w 0x211c4278d3d0e8e 0x125424b83130922 0xf9c2d68ad50ed2 0x177c2d087a11026) (w 0x344443684830fe2 0x45c43284890f7e 0x120e3388632867f 0x33d2244c1171a6d))) (q (q (w 0x11246834671822e 0x247c2ea831b17de 0x161c33888470bc2 0x34443d083e70fe2) (w 0x2b5624481170b42 0x5f44fb8d3f1a0d 0x189444289ed13e6 0x21941f38cbd143a)) (q (w 0x125c24a83130e8e 0x17842d0891f0ed2 0x2b546888671108e 0x122608b87bf0912) (w 0x23fc4a88161135d 0x21740c982a70636 0x161c15889b109b6 0x26c63d085ad04ba)))) (q (q (q (w 0x23d608b8d1111ea 0x2322493c9270c49 0xf9c68384491a12 0xc4c2d0891f11ea) (w 0xcfc24489b10fe2 0x211c2f087691a22 0x2afa08bc1170ce2 0x16c1be433f80ca)) (q (w 0x32d2338c10b0913 0x17742be89450a6a 0x17745628af50922 0x1cf426f873e91eb) (w 0x2f4395491f817a 0x376c47a891e8e57 0xc7618e899c91eb 0x7540eb81d902ea))) (q (q (w 0x17742be82fd1a3a 0x172c3958174923f 0x5c475491f923e 0x23ae2be8b9f0022) (w 0x1a4c04984df0e3d 0x42c4d38b7300b6 0xf9c06080b50c02 0x18b44b682250776)) (q (w 0x123c3368945178e 0x23ac4ce830b0522 0xa342ee857d0b42 0x9442bb826101de) (w 0x8140ff82090512 0x18cc3c68d1d03ae 0x177405782fd158a 0x250a049c8f5123e))))) (q (q (q (q (w 0x24e47a8093017a 0x2bb426285371591 0x164c17a827d0e56 0x16842888a310f3e) (w 0x295c52a42098bba 0xc2c58342258072 0x3584077823916ce 0x45c04982250412)) (q (w 0x24e67a85390072 0x1114112cdb703cd 0x35ca38fc8ff0952 0x2b42395c3cd1416) (w 0x159a475c3b1043a 0x14dc28885550432 0x177c2d08a3112a2 0x305c29a8c148aab))) (q (q (w 0x177467d8ac515ea 0x7540ec831c91eb 0x15f467d82fd1a3a 0x23d43c581750bba) (w 0xe40498847022e 0x12a429d829e82eb 0x1c9460b8dc1053f 0x17742d08cfb158a)) (q (w 0xe40ba8209108a 0x24c42387b3022e 0x24e05e872c8073 0x1cc20bac4350071) (w 0xbf43184209818a 0x33cc06187d90e4b 0xe60ba8039022e 0x221444183b71a55)))) (q (q (q (w 0x1a4a0bac6770cf6 0x3bc5b98295008a 0x23d653a83e70182 0x45c48fcc63195d) (w 0x23ec4f04943886a 0x250a47dc0af0fde 0x1cfa01cc0391a46 0x30c3ec4943817a)) (q (w 0x10da4d8c039022e 0x27de1fe89f38832 0x8bc32d4a0b8072 0x1c946794a1d846a) (w 0x26c45058039022e 0x45e275875e8073 0x22a43da84dd0f6d 0x244c63584028e4b))) (q (q (w 0x164437a88b507ce 0x139441f49b18072 0x27ca55fc7b31417 0x27ce1fe80390b1e) (w 0x2b1627084e50f79 0x36746db89510e3d 0x12a446e84ad0b42 0x2b265a78ac51b4e)) (q (w 0x2b563d984ed1089 0x1d3a576c0e31b55 0x1dba57ac76709da 0x370c2e14b079b32) (w 0xec429788ff0a32 0x29222e1c5a10bbe 0x147c4f784bd052e 0x168425482f70e3e)))))))))) (q (q (q (q (q (w 0x243c2c842979b6e 0x119c641471f87ce 0x2672487c5e11612 0x13b465284670602) (w 0x1c7c56a85e1121e 0x10645cf82971b36 0x12a44af8b0707fa 0x369c2c5828d169e)) (q (w 0xc0601c8da5158a 0x1ee438fc4ed10c1 0x27be27687ee921f 0x5e44f64bc78f52) (w 0x1bf41aa866f09aa 0x3de07b85911256 0x369c254858315ea 0x2f1c60acb4f158a))) (q (q (w 0x16842ef8ba0986f 0x31ae01c872518c7 0x2362641c4eb0fcd 0x112445a84010676) (w 0xf9c2c88bad0dea 0xaa2635cc6b0072 0x2d62657c5690aee 0x30525acc4a917c6)) (q (w 0xc045e3803918d6 0x30da180c03918d6 0x10641fe83011592 0x41a180c03918d6) (w 0x336447f4ac98186 0x36825f1c5df0762 0x37621dcccc10772 0x36d42024c158bda)))) (q (q (q (w 0x2bcc47788b505c6 0xf9c0748cbd0c4e 0x2f8c0a7877095e7 0x1f3c26e87d08ee3) (w 0x13746c1883e97c7 0x30de01c8c631b96 0x33ba465c8cb107d 0xe426e87e90186)) (q (w 0xf742238d8498d7 0xe426e8793088f 0x32ce2c385df0602 0x161c659878f088d) (w 0x1f9a223c5df0602 0x111c635875f0fbe 0x2f8c2c886fd0cde 0x111e61b803918c6))) (q (q (w 0x41c16b803f1201 0xf9c06189b1021a 0x18bc37a8b77095a 0x240601c85910dfa) (w 0x24024d8c4910e4d 0x117a480c4470a22 0x1572397c72f1326 0x1bec11488bf132a)) (q (w 0x112416b8591179e 0x31fc3e685df0c66 0x12b401c85ad1202 0x264e2a184470a22) (w 0x36a41218d910e5d 0x36244c985ed1202 0xc0401c8447095a 0x1e4c29444478a86))))) (q (q (q (q (w 0x123c62a86928a53 0x3040778b730216 0x18bc33783e7016a 0x164437988830dfa) (w 0xe5c26e86848e5f 0x42c25080430e5e 0x18bc05a80ef16e6 0x22fc37988830dfa)) (q (w 0x100c200802b0df6 0xf9c2c886f5116a 0x1cf626e873c9203 0x231c26e87710a51) (w 0x12742f6828d0b5a 0xc0401c844713e6 0x254454381e68a53 0x1e3c26e8792918f))) (q (q (w 0x53c2978a3e9327 0x30544f949958296 0x219e39e8866947f 0x28fc2948daf1809) (w 0x168442745298072 0x17b424e85ad10ce 0xe451f8529017a 0xce2294c9f3088e)) (q (w 0x213e00b801b0022 0x11cc2b78a311a0a 0x36246868bbf08ce 0x27cc2f6852902d2) (w 0x111e1808543088e 0x9c34284e70ecd 0x41c08680ed01c6 0xf9c2028403073a)))) (q (q (q (w 0x22d437e862f0922 0x33b2294c5910dea 0x219e15888fb09ce 0x30c05e88030ffe) (w 0x131c294872f015e 0xe422383010b5a 0x23ee4088db28a53 0x1d9c24b849515e5)) (q (w 0x35ea4f9c4e710c2 0x27cc426875f08be 0x100c47d85290b5a 0x111c5a384050656) (w 0x2fba22fc03907ce 0x16842f08a4b099a 0x1ffc158825d1016 0x2d1c201844908be))) (q (q (w 0xf9c20c858b0326 0x23ec2948d9f0602 0x200a22fc039088e 0xe4223845f1b5e) (w 0x16b4146886688bf 0x30c3ff80bd015e 0xc2c2c18824899b 0x200c5b983b511ea)) (w 0x1bcc3378883099a 0x367c22f85910dfa 0x131c18083e70a52 0x117e01c844711f6))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(4,207993875794555023565875363844),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,702641815212294172),(23,128450877253388956818538501),(28,139096274690133),(35,84929621543246900267909127),(38,1108012517093875847),(41,9076838540037124710535),(44,7932847631706153353351),(59,33852911673054519103692804),(61,1013406683718885509),(73,756690505009790997),(78,1531274456545288211),(79,4649841502959057529392961247894549092823629830),(85,100067639189659),(86,117661972979867),(92,1823994134915096582),(108,116558702747783),(123,609136323132963144791298072607),(138,85837127803408787481796628),(139,125352446074910),(140,991299),(141,1126020867819806867),(159,1012748896604056054748563283989),(160,224307217989731),(161,9076883578782177681577),(162,138554573168781),(163,12544348973408069525524),(169,1387137825308483604),(175,10773348923201055662084),(185,810742502202318980),(186,1445703312832905223),(187,1026919682631049348),(195,10847144907794660253702),(196,10847144912193109417990),(206,819750800968704134),(207,609136019573626447386241253544),(208,1035927981531652230),(210,792375319181330021054232731685),(215,175925887311881),(217,8707894634869595381927),(233,1806001728584532012),(237,6789226072426266509462),(240,1711436585126027349),(242,68727597342768),(243,102266259734690),(260,6715317451105015078933),(261,1121527164602957921),(274,8523427188635344404642),(281,18611342099260499994968268333337944110),(294,15385147574503235821645),(308,846776246755033139),(310,227799103071384261606796066828),(331,42041521170357631362851719599615131805),(335,136904701681871),(338,855785096552431766),(342,2892057),(355,1491011),(358,1135011022027194523),(360,153934379515921),(361,140754199961781),(376,307041168527758110209454997532),(379,1139514621251829917),(383,77380587548272994267971741),(384,139099495915605),(385,1153054011731583152),(386,138551150149788),(388,30239120154632),(395,14757679017633627095070),(398,9445872511697429119150),(404,80273342496835),(407,32039670540121858879045636),(408,1121500773102297223),(409,887298196832829572),(410,896305396087570564),(411,950348591616016516),(412,124804368744580),(415,279249567927681041),(416,1459221259950268420),(425,1026937276964839556),(429,1468229558850871302),(438,1035945575865442438),(440,1062975419496824969),(443,77380144848955216493969576),(449,15053020595190753755202),(451,923326993851793540),(453,932334193106534532),(455,1135039612551176399),(456,986377388634980484),(457,119860593524899),(470,1026937276494618756),(472,139104396042430),(475,3449113),(476,42540184515161070490327968352728064162),(483,435579043897361968613270922093486078681105),(503,8117535783463230546077),(509,981902380739747986),(515,227806659927749087301724176396),(527,32988570238996),(542,186923084324884),(546,5071174397523272421231499501068471),(547,139104394862677),(559,139103522447445),(561,846844688952788766475017158663),(562,20605184100368234123130393486312914948),(577,1153060609606656188),(578,1135030266232471708),(580,114362498449417),(589,32039855021073394857164830),(593,1153045214430232721),(595,136905372786872),(597,15436906723),(603,129757741613093),(615,123151745278007),(619,130857387475110),(632,936862535100989575),(636,1585335794821341201),(637,93701086158129575150149685),(638,119989023840511190087385094),(639,391847256468676661),(644,1878069770868924493),(647,13429734148748914294828),(658,1080994217999302828),(659,1135039063399170220),(668,92365487005736),(672,13909236889828251312135),(674,959367338091946117),(682,1139543212245295266),(690,1878068121400131634),(691,17181819070),(713,1139543212245295261),(714,391847255663173640),(719,1837536825943212090),(721,123156577312808),(727,93091900287288364071419924),(732,123157516836918),(737,1139543212379529378),(741,819740899793092629),(747,75566645344482791060209831),(748,1121500773102297238),(754,6247616059698279057990599152410644),(761,1751936540138848260),(762,1531292598621872157),(763,1769950938648330244),(764,12544348966810663755796),(765,34088081866772),(766,1751958533056086060),(767,1823994134176776196),(768,153935319212039),(769,1842008532686258180),(770,636377351706831180216216756393),(771,15385147558008749203476),(772,9224227824150620070042),(773,1769972931565568044),(774,1535796199658586172),(775,3547445),(776,277330608654923736974124138512),(777,18791702550),(780,3318029),(781,1153060609338515663),(782,3481873),(783,3547409),(784,77380587593326032367927453),(788,170427993604127),(790,3514649),(791,3547417),(792,139103321948317),(793,140754468831420),(794,3514653),(795,3547421),(796,3547423),(798,3219749),(799,3252517),(801,3350821),(802,3186983),(804,3252519),(806,9076879066384309362729),(807,3547433),(808,14794766178158820032578),(809,14942340130748496445506),(810,414379000178327572),(811,3252549),(812,633901773896662856317873365173),(813,1842030525603495980),(816,27917795388),(817,4612100396326377136148),(819,51177427936563469212387987540404125700),(820,1121523316177813670),(823,3547447),(824,1261122258162188310),(825,136353871233108),(826,1040457422433869993),(832,3547457),(833,3252551),(834,3689691126247949647876),(835,3252585),(836,3318085),(839,3318087),(840,3318097),(841,3763487110841554223108),(842,80273342496875),(843,756685010740740136),(844,14362534021),(845,1026900988382969956),(846,954843394345042004),(847,1134987379439861884),(848,139104731668718),(849,1080944183911415920),(852,129757741351049),(853,1153060609338491070),(855,1441220602986995729),(857,21542125576),(859,414377900465373204),(861,153937466695687),(862,1139543212379906212),(863,29017540404456435337969668),(865,963850593599782998),(869,14361747479),(871,2891897),(872,819735405523927094),(874,1035908187637710950),(875,140753663287472),(876,1080989267109142582),(877,1008886589873487968),(878,277331515939669825596911108140),(880,2990417),(882,810728206269186100),(883,3481969),(884,138548934582325),(886,227056332455986),(887,51177427936563469212387987541813526534),(888,1117012568181407864),(891,563017031751532604),(892,6715317457704702353462),(895,1396163716932059167),(896,1040455772025577638),(897,1040455772025577641),(899,270245118055989268),(900,9445818464106740195533),(904,9445872513899875238061),(905,9297861653862831333392),(911,131949516382249),(914,126459139391609),(916,193528878342224),(917,508960090381336593),(919,36573769616030567598841877),(921,981901280825409620),(922,8781690619464139612343),(926,1026906485068455964),(929,1842030525804879918),(933,136905372786785),(939,80273342496798),(946,17613609726801645310645872814238875652),(950,9445872508950931800237),(952,1139543212379529385),(954,9224493560170953719986),(956,554009278781251606),(957,1130504673687732372),(958,9335083926778918805640),(959,6789226075725002719382),(960,9335174030110769250488),(962,1837528577592639554),(964,1031445275242807444),(966,139104932700348),(968,68727060791341),(970,9445561728687987327138),(972,68727597416477),(973,9298285049411402465470),(975,16712081592),(977,14021056788617746849869),(982,1108018014988288207),(989,1261055727171174407),(995,140754468380851),(1002,1711436586065502237),(1006,21476401212),(1007,1396163716932083743),(1014,68727597301805),(1019,12818784304),(1021,208915598770267),(1023,1080989266975072308),(1025,1080989267109290038),(1027,1135039062794535033),(1029,8523251547150365376678),(1030,1080989269122555988),(1032,131956831363173),(1034,1116972980930379896),(1036,98966516506685),(1050,1012738319093439253098075930628),(1057,1842020080779714564),(1063,124809201172684),(1068,887275652884635668),(1073,1711436585125765173),(1077,1441220607819104301),(1081,175925887426591),(1082,1080990366620917814),(1083,12545173132139743846429),(1084,9076653869361651949718),(1085,6936804533563372576901),(1086,114860497212369227316109380),(1087,1387155418501308469),(1088,1387155418501275701),(1089,3383639),(1090,3383607),(1091,279253416017051668),(1092,9335137994716478873769),(1093,3416445),(1094,4612172460519632535612),(1095,12214525975),(1096,130857387319462),(1097,153937466810388),(1098,1108012517094113415),(1099,1265559329550417942),(1100,1396149973036736534),(1101,1950151003466956820),(1102,140754468831452),(1103,136905372786914),(1104,6936791021115222950025),(1105,1387141674136125469),(1106,1396146124611698710),(1107,139104932954332),(1108,126459139006505),(1109,98964100251700),(1110,3121473),(1111,8120680496),(1112,140754468700348),(1113,1400652473018236948),(1114,3416405),(1115,1139543212245663940),(1116,3448953),(1117,1116968032187777040),(1118,1108012517094514854),(1119,3514721),(1120,2892097),(1121,279256165802983444),(1122,3449173),(1123,77380587498728999716487330),(1124,139103322210492),(1125,1035953273654157408),(1126,2629943),(1127,1445689568937787430),(1128,1071983720276615343),(1129,1387138925356941332),(1130,9445872508951536042172),(1131,262470492037476332793191841836),(1132,139104396026052),(1133,1085498914319466658),(1134,1139536614974202029),(1135,846777897163399315),(1136,959370087072440467),(1137,3088693),(1138,2531449),(1139,544965795038658580),(1140,855785096552530070),(1141,1139543212379906223),(1142,21476401329),(1143,3416373),(1144,9445872508949925167261),(1145,9076653869361651695667),(1146,6937351638104046737251120255000597),(1147,25692699239112873404039188),(1148,1071983718196240553),(1149,131956832239737),(1150,7010591510958125162646),(1151,105015642783906),(1152,4464548965584940474423),(1153,3514709),(1154,16980582584),(1155,1153058410314768553),(1156,101166412488840),(1157,3449209),(1158,2629753),(1159,131952670613611),(1160,544982289659494420),(1161,544983389372448788),(1162,1139531666702352538),(1163,828762948696850582),(1164,15384967400829514850324),(1165,1819512527466643500),(1166,1040432680804884615),(1167,1008905278416658453),(1168,85838345315539249942134796),(1169,7932928714643804045462),(1170,1531274456680013892),(1171,1265541735216627734),(1172,9150553435095270719608),(1173,544983389372465174),(1174,14020088508101866258492),(1175,116554742816852),(1176,117661972045908),(1177,544982287847432228),(1178,27649359932),(1179,175929444237329),(1180,1108009767845642418),(1181,125909249728676),(1182,9076816018191502762162),(1183,1387154318989631508),(1184,175930249445405),(1185,1035913683047981077),(1186,140754468913390),(1187,1126030761008660642),(1188,1711498158918287452),(1189,9298240002969432588484),(1190,76171182140342292813521032),(1191,66497856896835771314626700),(1192,1139514621721690274),(1193,130857387704518),(1194,138000387637410),(1195,76171182104325592368906373),(1196,1387141674270367780),(1197,32040223973969267557703684),(1198,828762948898160788),(1199,139103590695117),(1200,9335160511064274591891),(1201,1396149973036736550),(1202,1878069772278399068),(1203,9224412492627606724791),(1204,563016479982395452),(1205,103374594950228148538884118),(1206,3514711),(1207,1400667318371532822),(1208,762659319474357768217977749508),(1209,208924121587804),(1210,9335160511064878760114),(1211,12544222866021097578525),(1212,19948751938817560292696068),(1213,1387177410411552821),(1214,1387177408264028180),(1215,1031448573777313925),(1216,1153054011731607725),(1217,136903559659604),(1218,116554071703575),(1219,9150242661430939549736),(1220,563017030878871612),(1221,26297162157928486757777430),(1222,136901412159542),(1223,136900472635432),(1224,1711436586065731629),(1225,126459139350649),(1226,16175128739),(1227,4612068857384486019092),(1228,114860497212360430753120276),(1229,1787965337157812228),(1230,140754468913342),(1231,1540278906014556182),(1232,13909259409475521249300),(1233,68725651447861),(1234,32988570238984),(1235,153934379532305),(1236,9076816018191838306482),(1237,15385147574503101579341),(1238,1531305793096949828),(1239,846777897297813668),(1240,85768417239068),(1241,9224480046622621188243),(1242,1040433780048076967),(1243,1387155418165714980),(1244,8449437548707872874653),(1245,8120336392),(1246,6641584539998488272936),(1247,9224480046622017282195),(1248,68725986992181),(1249,1783483730447679532),(1250,1711436586065690677),(1251,153935184723973),(1252,15790975927630359339028),(1253,14610298737421724516418),(1254,851279847053607069),(1255,9224480046622218576019),(1256,4464566959640202780692),(1257,1711436584052219964),(1258,15385147558010427047996),(1259,141303955292272),(1260,105015575691437),(1261,9335160511064610136211),(1262,2531609),(1263,20736802824),(1264,1080949679992774677),(1265,3394583760612337287176),(1266,828761849185280148),(1267,1387155418031472676),(1268,1121499673590669476),(1269,18858098736),(1270,1396163716931960863),(1271,1080963974247661609),(1272,1531332185201221714),(1274,609126650177158998776142250116),(1275,136354474942549),(1276,127008962699430),(1277,12544222866021097381908),(1278,138546787115063),(1279,117658147283078),(1280,2810165),(1281,1261146442451050516),(1282,391859901523484692),(1283,138546787393623),(1284,138552827412577),(1285,1035951067718484009),(1286,98962556772404),(1287,1080980465580146729),(1288,1396146124611698719),(1289,14020088513050473963612),(1290,76169374120719644240347284),(1291,279253416688271382),(1292,1071983720276615337),(1293,125909249663140),(1294,1842034377115516977),(1295,1715922041267961924),(1296,175930249486384),(1297,123151745474583),(1298,132506520928461),(1299,14020088513050473963580),(1300,9076626847213795401751),(1301,1108012517094113351),(1302,846777897163235461),(1303,123314344747336099095494722),(1304,9445872513900143747260),(1305,1035945576267300947),(1306,1153056760510832830),(1307,1022420481855627428),(1308,127008962322567),(1309,1022418282630906004),(1310,1153054011731746992),(1312,132506655170775),(1313,131956697145385),(1314,1711436586065633325),(1315,8449437547608159715461),(1316,981897982156251301),(1318,9076626847213997645974),(1319,626473526762809314453939830934),(1320,8523251547150365401238),(1321,9194905620),(1322,100062068400182),(1323,139104932520117),(1324,139103724904655),(1325,1117019159479066665),(1326,703177749932507118923143110676),(1327,9445840983751526809762),(1328,1135033560404377661),(1329,11438134382452713906198),(1330,77380587570812985120686244),(1331,846777897163571333),(1332,414377899525832712),(1333,1787965339640979460),(1334,123314603042287727034376258),(1335,64079746868077093224218708),(1336,153933574111237),(1337,175929444237353),(1338,1396163717401862163),(1339,170428463505427),(1340,136354743590953),(1341,1531277205727518788),(1342,950360688592978068),(1343,153937332396051),(1344,103374594950228149008785430),(1345,3394583749619435692052),(1346,136347495424055),(1348,1085491220019675281),(1349,238051851206697),(1350,11437229051169969717255),(1351,1585329197751697485),(1352,14647975849154721423391),(1353,1585335794821406800),(1354,208924121587772),(1355,208915598762076),(1356,130857387704535),(1357,1711436584052031547),(1358,1535760461839237140),(1359,139104395911358),(1360,1396146124343336982),(1361,1711436584051941421),(1362,208915598639163),(1363,153937332477957),(1364,6896281739058667973788143892611076),(1365,2302073),(1366,1153054011261845680),(1367,130857387729111),(1368,132506655146199),(1369,1085476375001964680),(1370,108312969494662),(1371,175930249535519),(1372,846776247694688277),(1373,1026940575633997924),(1374,1117024664285413496),(1375,1035951070872805472),(1376,1085494518219202729),(1377,175925014814737),(1378,131952670613607),(1379,139104395952316),(1380,153937332576278),(1381,2271899778577775274351287710793772),(1382,132506655056040),(1383,125352446443561),(1384,132506655170726),(1385,1819512527466668073),(1386,1080987067146510432),(1387,981902380337037398),(1388,68725651234847),(1389,9150553403207352852573),(1390,135255903985854),(1391,125350835830825),(1392,29058646076),(1393,1531274456948449348),(1394,34088887173140),(1395,238049972002821),(1396,1035920280856076328),(1397,1585329197751640141),(1398,2454419176346982062773169511628806),(1399,9224480048822248685746),(1400,188022327394323),(1402,131952670613534),(1403,139104932954300),(1404,176475307499528),(1405,3579051190356531208221),(1406,1139531664621043742),(1407,103366442524835),(1408,1040449724711485590),(1409,9297978721614351212598),(1410,959366236432547868),(1411,139099496538233),(1412,1080983771162443888),(1413,136900472733736),(1414,1010265461698437987236408148034),(1415,279256165937201174),(1416,553976843054014486),(1417,7859209291242790887558),(1418,1711436585126035547),(1419,74357461319984127709347974),(1420,63145226386079993468115362949943173202),(1421,9445859000902171279566),(1422,1261055728110698504),(1423,66526963794000),(1424,1153060609002741965),(1425,64382089111547529435299997),(1426,114907086069852),(1427,170427993702431),(1428,1116958681976848392),(1429,33853944789819434383802372),(1430,56494461720635688689786308427396980797),(1431,193520556802127),(1432,792726454291169289),(1433,1396172513025081391),(1434,421967749342159459622661963987299036446724),(1435,1139534964633034930),(1436,1085497268072218800),(1437,175925887344657),(1438,175930249420817),(1439,609122116668419436122584981666),(1440,1711498158918041660),(1441,1117019159478968361),(1442,3407993),(1443,2793593),(1444,1531279404817883141),(1445,9445872513900143747292),(1446,9445818459157528420528),(1447,131956697530489),(1448,32040076400016677881266206),(1449,990912328840544404),(1450,1085493419445756077),(1451,140754200355000),(1452,8707903660211597377704),(1453,66498779337645340180627590),(1454,129757876101316),(1455,127008961830981),(1456,9187519006128649724039),(1457,1139547611097522360),(1458,1121527164602982497),(1459,16980582590),(1460,1153054011597529264),(1461,8449437547608159789189),(1462,14020966716625669029933),(1463,1711543788650594349),(1464,140754199961769),(1465,1540278906820018231),(1466,66526292500535),(1467,66526158282805),(1468,3088695),(1469,544968543817842724),(1470,132506654916774),(1471,544969643463712790),(1472,9224480049372071608498),(1473,1387141674270367764),(1474,20736819220),(1475,544986138151632964),(1476,175925551824927),(1477,8449559153044570308740),(1478,1531277205324726301),(1479,188022327369783),(1480,563016480385048643),(1481,8523224525001905701000),(1482,127008962322565),(1483,7932955736241568268438),(1484,120410953269398),(1485,15385134050509878386741),(1486,136904633532512),(1487,15503999183),(1488,140754267545831),(1489,175930249560117),(1490,3539065),(1491,188022327369750),(1492,140753663287486),(1493,1387155418165714973),(1494,139104396026076),(1495,9335178530960543547549),(1496,208915598770235),(1497,127008962683044),(1498,129757741752484),(1499,1040432131384615062),(1500,11879260222),(1501,12819243129),(1502,1441214006856851487),(1503,1139543212245663908),(1504,71637304344289428509073540),(1505,186922681524277),(1506,8707894651363075236021),(1507,1080963977402327094),(1508,3689691127350883926025),(1509,671102870770851908),(1510,8120352788),(1511,8120664112),(1512,77380144857966262831538351),(1513,462804790350093481308189430282135533568004),(1514,127008962543780),(1515,130857387614374),(1516,1135039063399170237),(1517,1711436585126035509),(1518,15680241429891399680048),(1519,1396163716931960851),(1520,77380587332095813168152724),(1521,1035953270701367348),(1522,76473745654667421699965096),(1523,1031424932129874068),(1524,1040457421293019305),(1525,1153054011596349489),(1526,15385147560759206117436),(1527,77380587633858430155210914),(1528,8449626711987856973988),(1529,136351858475049),(1530,127006881996966),(1531,14905478176593420918833),(1532,1022438075987951764),(1533,153937466613768),(1534,10134429716),(1535,7047484994707095077028),(1536,1139547611097129129),(1537,252559716987521837668862312452),(1538,1035953270835585078),(1539,7896165820435117408342),(1540,262463237744553761983627837444),(1541,382840057213919282),(1542,8412679160296561352741),(1543,1085498366040055973),(1544,19948751844240868136501252),(1545,51177306242105847302383458256748167174),(1547,1008926177124515936),(1548,1153060609002946765),(1549,262470492037476332790507159556),(1550,14906410421716219519017),(1551,9445872508951535943856),(1552,11363649242107862130708),(1553,846777347407683748),(1554,1040455773166313607),(1555,14610298741270619193410),(1556,75262642858011976906588310),(1557,6789217066326523355284),(1558,8117526774614708363397),(1559,1396163717401862197),(1560,1108016365720846471),(1561,32040297760945562395926534),(1562,1261054628464869384),(1564,309519165997544756919495245870),(1565,1153058959534121150),(1566,12684566576),(1567,262470492148156797232764469252),(1568,421967749342159459622661977500297076244501),(1569,1697904892972613687),(1570,103374594950219899986845703),(1571,262463237744594295481530769412),(1572,2535563670948496279326199804018734),(1573,9076622340864583655447),(1574,2292174755704676234238832587186222),(1575,153935319040019),(1576,1387177408666705956),(1577,1531292598890307652),(1578,12618969110134265028615),(1579,262474118076930293647676858374),(1580,56831393532348857358355310152226357268),(1581,153936258564101),(1582,153936392798215),(1583,208915598762037),(1584,11363649242107258052628),(1585,16980517095),(1586,74355579292674162839781428),(1587,98961885397015),(1588,1387164214124453908),(1590,9076838540037124972679),(1591,132506655170758),(1592,855784546461073558),(1593,119688268305299409180672066),(1594,1139543212245418148),(1595,1783483730783207455),(1596,6896266878942124191754822730432516),(1597,76473007717346079250292900),(1598,1711436585126035507),(1600,9298244489522602541158),(1601,1026920778719215657),(1602,1153058959735447742),(1603,2662693),(1604,66528037290025),(1605,98530332310453589293457414),(1606,89617714692196),(1607,981897982156111924),(1608,32040076400015578034094110),(1609,1819512527802261548),(1610,132506655146182),(1611,981897982156128310),(1612,1135026966690889852),(1613,1035947774888738918),(1614,1153054010858930351),(1615,1085493419445690537),(1616,101167217795220),(1617,1085493417432424617),(1618,981897982156013608),(1619,819754093932625941),(1620,114857250842117433194889269),(1621,1387176309222187044),(1622,1819512527668027438),(1623,1022421581367271574),(1624,114859316620739711664037924),(1627,828758550046343303),(1628,1040457421158785193),(1629,153933104422919),(1630,153937466613780),(1631,123151745474639),(1632,1085469776657326242),(1633,72844643581776435227148424),(1634,14315123785353289572356),(1635,1031427681043259561),(1636,77380476935385088490266758),(1637,981897982155915292),(1638,67706081564503874487107636),(1639,101166009729078),(1640,1067465824917815432),(1641,69288037731723697135210547218877661190),(1642,8032676040055618502021884586524738),(1643,175925887344677),(1645,66528037232687),(1646,10847144917140509089798),(1647,93702598165064096694992915),(1648,59848580340443732211957862),(1649,8523251547150365376681),(1650,207263780757524),(1651,619027450555899340452879679642),(1652,1139548706112372898),(1653,1842018981268070406),(1655,36573732677505322381123604),(1656,762659319474213650280250245124),(1657,1116978477548609557),(1658,136347495702615),(1659,136354475212887),(1660,85767611465749),(1661,1008892084881104917),(1662,136905304703072),(1663,1139536614974136489),(1664,9076883578784056729766),(1665,9150598491985956544632),(1669,770030744659466993303550083092),(1671,9335178533710396661980),(1673,136904701657263),(1674,6789190041979778637960),(1675,125351037247575),(1676,262472607989702051718334824452),(1677,3023169),(1678,9335174029560946065580),(1679,56830784619348350871457587738250985476),(1681,139104932503721),(1682,6936804533563708219540),(1683,132506252075177),(1684,175929444253743),(1686,4612122914325990129684),(1687,76171182104325591295041700),(1688,55012803184930330922893340),(1689,1013431426018943123),(1690,98960274808884),(1691,136347495620631),(1692,9335137972723360481437),(1693,132506520756388),(1696,9335065932723052249140),(1697,1117024664419237929),(1698,129757741392005),(1699,1139540463332327612),(1700,131956428636247),(1701,96723142196017547772608572),(1702,126033652911562739270451205),(1703,135805055565988),(1704,1878069771338743861),(1705,1035927981732978822),(1706,1396207697397170198),(1707,1878109352213757972),(1708,2535563671855448907461402672087084),(1709,1585329197751697425),(1710,1153054011597365424),(1711,46732935602207),(1712,131948912320599),(1713,10884056438381289766978),(1714,101166882300067),(1715,8523413676736950698153),(1716,136904499298400),(1717,136901412257846),(1718,262474421489161483201370275844),(1719,17614360195764928077432756408097587204),(1720,69288037731723697135179020372218626054),(1721,175929444253713),(1722,11438098284384046473266),(1724,77380587615848979246801058),(1726,11363464594521126412293),(1729,126450683093079),(1730,9445840983751057047714),(1731,77380587633858429014261917),(1732,139103590178928),(1733,1387212592636002324),(1734,1950091627557322772),(1735,132506654990502),(1737,127008962543653),(1738,125909249466501),(1739,1026943871618064480),(1741,1080956280015626268),(1743,1080989269927862368),(1744,8523413677835724071074),(1745,810740300024422452),(1746,1080962877890699316),(1747,1080990365681393766),(1750,126037158072189611890327607),(1751,66526292402196),(1752,1265544484197007380),(1755,127008962437295),(1756,1261134346346749972),(1757,1153054008040325282),(1758,123157382619188),(1759,1391748632353103892),(1760,1035951067181613097),(1763,1035953266204901417),(1764,77380587548269695196299426),(1766,1261131047409213460),(1767,262463237855265752722788368388),(1768,1117024657037123625),(1769,1116985074618605671),(1770,1139545961830031567),(1774,3394592769464886288404)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2752600,get4 s2752600 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2752600 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x33bc37a8541013d 0x27e1f385910922 0x13362bb82631b41 0x14a60c988ff1016) (w 0x20963ce84e70f1d 0x28641de82970e4d 0x147422a849117d2 0x2f5425e84030292)) (q (w 0x244c37a833b116a 0xf9c1fe84190b22 0x117c18080390952 0x31640768aec852f) (w 0x220c37e862f10ae 0x100c1ce832b0de6 0xf9c2c886f5116a 0x316c4ad48679226))) (q (q (w 0x219c270848f10c2 0x12b422382970896 0xe7437e862f08be 0x164437a88b50806) (w 0xa5e01c891307ce 0xa5c4208a2318b1 0x117c25689130656 0x1bd445a86fd0c5e)) (q (w 0xe42c886f31106 0x13843e84297923e 0x1384422432b8fae 0xfe43684867907e) (w 0x2e7c51c857b192e 0x9cc12885a10b06 0x164437e860f11a6 0xc045ea816b02a2)))) (q (q (q (w 0x244c19d84bd0a3a 0x283422f80390952 0xfe44df48d3852e 0x368451c8c970da2) (w 0x257c2d08583173e 0x12a467f8777172a 0x304a48fc45f0602 0x2b8a4dfc1cd05b2)) (q (w 0x167c1c0844b0682 0x5045cd89bf13e7 0x94c2a0813f0d16 0x16b405b80c7123e) (w 0x12b418081a307ce 0x1bf430782c708be 0xa5c2c886f5116a 0x234e46984c70072))) (q (q (w 0x1b9413389b30035 0x2e544af8b9f1472 0x1dcc2d085831b42 0x117c18084a919fe) (w 0x94c37f875c923f 0x19bc48f88d30fca 0xe414b85910dfa 0x167c2528b9a91a7)) (q (w 0x1a140a883810982 0x32b4200826f0676 0xf9c2478b33145e 0x12b412989bf116a) (w 0x27c05b80c70bfe 0x5044f98b9a894b 0x4fc4df868b094a 0x12b404f80b7018e))))) (q (q (q (q (w 0x22d437e860f0cde 0x94c37685410dea 0x219c1f385910de6 0xb1c469832b10ea) (w 0x68c01c85ad052e 0x27e22f84470602 0x54413b82d71191 0x100c19d844917aa)) (q (w 0x183c22f83e71226 0x164437a88b50dfa 0x27e04f80c30072 0x2fa41aa892b18ce) (w 0x4fe22f83010072 0x1bf43178cbd0ecd 0x50622380390b22 0x164437e862f1b71))) (q (q (w 0x4fc0a0803909c2 0xe409f832b0186 0x3dc3a8413f888e 0x12a404f87c30b06) (w 0x27e01c813f08be 0x29d41a086891925 0x35c401682e1073a 0x244c4738b830806)) (q (w 0x22d437e860f0cde 0x94c37685410dea 0x3de1f385910de6 0x3da0a0c4e10ecd) (w 0x27c19588750186 0xb1c22f84ad088e 0x32e204fc039027e 0x117c04f803910b2)))) (q (q (q (w 0x2ffc15340f78602 0x16f42df88c70316 0x13042628d4f029e 0xbec158825d02d2) (w 0xcec488413f998e 0x117c18083e7027e 0x21d214bc039013e 0xe407b82971b5e)) (q (w 0x20d45174297888e 0x123c48080b50182 0xf9c430884510b6 0x1384397883e894b) (w 0x26d444a44a5894a 0x15b412f82610666 0x172c17e8289172a 0x33fc65c81690eee))) (q (q (w 0x15060578be70952 0xa2418982fd19f1 0x347c1da825111ea 0x2d407780c116e6) (w 0x15040b484c707ce 0x1bf433786f31106 0x117c04f80af0b22 0x3de01c80f70602)) (q (w 0x132417e82690525 0x3bc05e8b730e8a 0x19bc0b483e710b6 0x164437988830dfa) (w 0xa5c0578be710ea 0x3dc180845f013e 0x347a2a0c039088e 0x3bc06082fd04d2)))))) (q (q (q (q (q (w 0x15042708943016a 0x220c37e866f02d2 0x2f9c43a85910de6 0x117c04f8297015e) (w 0xe422380f70602 0xc8462581068073 0x3de2178828813f 0x1e84134c4330d39)) (q (w 0x170c00c800f002a 0xae45b142978072 0x267214bc2970fe2 0x1ccc29d835d0e6a) (w 0x16843c685c508de 0x1eba180cb570b16 0x111e01c881f141e 0x111e22384331579))) (q (q (w 0x95c0718b8504e5 0x9dc0ae866681c7 0xa5c223415d98d2 0x111e21a881c852f) (w 0x12a42f4851106ed 0xb8c180873686ef 0x107a180c5dd05ae 0x8e401c8301130a)) (q (w 0xddc21987e1104e 0x1bc2180c2970072 0x2e7c0f3896707e2 0x12f410285a11b6e) (w 0x12a44af83471276 0x1fc401c88290f42 0x1506217884688bf 0xa5e14b830108bd)))) (q (q (q (w 0xc0623584791949 0xe414b898f0f7d 0x251214bc0391156 0x117e6b0858b0a5e) (w 0x183c5e781a904ed 0x2f320d4c5910dfa 0x16f63a8859f81d2 0x22c222fc4ed08bd)) (q (w 0xb5c171873108fa 0x1bf4317810d0352 0x117c3e187e10b22 0x1c4444e445f8072) (w 0x226c37e45cb8b42 0x117e14b845f0b22 0x167c22f85df15e9 0xc2c479445f852e))) (q (q (w 0x6a22cfc32104e2 0x11c423e873b05c6 0x1a2e01c875915fa 0x3a434582d70351) (w 0x164437e862f021a 0xc845fb83248353 0x117c0d4874e8d17 0x3a43a8829701d2)) (q (w 0x164437e862f020e 0xed434941a9852e 0x117e15a8904852f 0x1da2388c0391052) (w 0xc5a397c4910866 0x1cbc388431783a6 0x11e437847358352 0x8640f3483588d6))))) (q (q (q (q (w 0x2256219884690cf 0x1c460d487110e6a 0x1c443f880391319 0x17ae2f58b708e23) (w 0x11c446447359a6e 0x267244dc0391052 0x226c16b8ae50616 0x17842f5858b0e6a)) (q (w 0x1fc421887e08bd7 0x6a401c87110bd6 0x11ac23c8cca8863 0x9c4128809e8bd7) (w 0x4341148b30813f 0xb5c13b8151064e 0x27e171809e8e23 0x7fc2e38baf0bd5))) (q (q (w 0x368429d8151038a 0x15dc131889104e6 0x16840c98251029a 0x8140ff81c48bd7) (w 0x1d3447f8baf0e6b 0x162c2f582af0e4e 0x1d6438885a10326 0x41c08680dd00b6)) (q (w 0x32f42c58193013e 0x1bf4340862f0c1e 0x25fa2f5c0390b22 0x2246254871182d6) (w 0x6a421885eb0b79 0x11c423b87368353 0x576656815c88ef 0xb6e16d82e71235)))) (q (q (q (w 0x1bf43178cbd0ea5 0x6a621881a90b22 0x6a2173c25504e1 0x1bb430544319b5e) (w 0x61c601864707da 0x9462a81f30586 0xa4c58e8b830422 0x18bc3078883185e)) (q (w 0x164437e86f30cde 0xa34163825311ce 0x224c0d4418781de 0xb8466b82768b7b) (w 0x22141298d748bd7 0x6a421885bd0c4a 0x2214617830b16ce 0x6a60d485bd0c4a))) (q (q (w 0x22aa2dec31309fd 0x6a601c84310352 0x270c2ff864919bd 0x192623e8d868863) (w 0xe4c00b801b0665 0x1a4a1a8c351069a 0x187c369489b8086 0x28ac20e489d8122)) (q (w 0x1cea458c3e50aea 0x10bc3ae48c9885e 0x172c6e4864891a7 0x2f3a2e5c5a108fa) (w 0x304411e8ac3195a 0x164437e86810bfe 0x23ce08d801a8c93 0xd0c26b8ce10a76))))))) (q (q (q (q (q (q (w 0xf9420b836f0692 0x192401d8043083a 0x11f426381a30326 0x164437988830b42) (w 0x24461708c7691eb 0x17c5e788af1336 0x234c47a87b30472 0x1f9405980bf0216)) (q (w 0x1bf431788410ffa 0x232421788470b22 0x288c0d480af0176 0x2c9c3ae48c9885e) (w 0x164437e866f04a6 0x2326464842f108e 0x2326464842f1089 0x17438c813b0945))) (q (q (w 0x2f3c48888ae8947 0x128c4cd86490472 0x18bc41187f517f6 0x1d6441485910dfa) (w 0x207441385e108ee 0x2ec01c88c90e6e 0x318c0d480b3017e 0x128e69c88f088ef)) (q (w 0x26c2324cc551805 0x123c44d48c98176 0x1cd4292489b883a 0xd0c5fa82f7175e) (w 0x168420b878906de 0x16c458834388fa 0x1bf431785830216 0x14962c886f31106)))) (q (q (q (w 0x11f420b83790685 0x31c42e684d28687 0x3741a185790aea 0x14942e581930b06) (w 0x12443a645258326 0x124457a45258a4a 0x11dc46480af0a4a 0x1e245a745258352)) (q (w 0x11f4085889b07ca 0x1bcc44186fd0c5e 0xa4c52a45cb8b22 0x158c1f2834302f2) (w 0x42c02d889b1212 0x1bf4317866f098e 0x223c2c886f31106 0x149415d888f0b96))) (q (q (w 0x2cc05f80af098e 0x33d40d484771192 0x11dc01c892f08ee 0x11de219834398c6) (w 0x23fc2748519104d 0x2bdc6bc881f133a 0x15fc5b887af05fe 0x2ec39b85dd0f06)) (q (w 0x11dc01c83430352 0x18c416b85bc85ff 0x149637f87588687 0x1f841a184911039) (w 0x11dc39b875905fe 0x6a60d480bb0072 0xe417fc42f0f91 0x12443e643438352))))) (q (q (q (q (w 0x6a43a8834308ef 0x3e607c8a8c8687 0x172e08389dd1705 0x2132318cd891325) (w 0x2ec38346ff89ba 0x22c62888b588e6b 0x15ea464c0ef134d 0x137c36a48d387e2)) (q (w 0x2426171873091eb 0x432488c1d513b1 0xb8c39a491f9b62 0x355426a473584a6) (w 0x53c44f8792930b 0x105c05785e4931f 0x14d42c389448bcb 0x172e07785ca9363))) (q (q (w 0x14fc0cc836909b1 0xda64598c2e8333 0x23545f2856f1789 0x13662888b4b0f02) (w 0x307229fc393066d 0x1164250478185b6 0xc44115832488b3 0x13ac3a747818f02)) (q (w 0x22ce6cb8d170922 0x1bf430783470bc9 0x17965a585710b22 0xd1c5328281082d) (w 0x15c428887a70503 0x26ce2f288d51696 0x235445884e50fa1 0x15c414089b30bca)))) (q (q (q (w 0xa062888b4b11aa 0xb5c1938beb0941 0x1bf434085110bcb 0x11242c886fb117e) (w 0x22cc28886330502 0x25444758abe8503 0x22c455f48d58f16 0x22cc288863311aa)) (q (w 0x18ce5a782818502 0x31ea458c0af0f11 0x441a8801b0672 0x22ce23c846b002e) (w 0x358246acaff0ee5 0x2b143db48eb8502 0x87426949b38686 0x12a42c1853d1876))) (q (q (w 0x26cc4a88ac51b4e 0x18cc14085a10ede 0xc024d9c8eb09da 0x369c2e284a9173e) (w 0xa042768ac50b42 0xc0647589b30c66 0xa06180828115a9 0xc9c19082351925)) (q (w 0x18ce1e484588603 0x23ae24e85df0501 0x18c42149b3969e 0x27660318a70937f) (w 0x19c24f9c063138d 0x1e22338c3550836 0xcda511c57b04f6 0x288c1f983f1002e)))))) (q (q (q (q (q (w 0x12f45cf8d950b76 0x160c5d9834312be 0x369c1a385a10952 0x127414088eb158a) (w 0x2672140cb071366 0x18822ddc7530b0e 0x16ec393831b08fa 0x16ee2ef874d0ea6)) (q (w 0xc0416d83111a51 0x1044cd46218ca6 0xd5420d898491d7 0x188631986208837) (w 0x261605f80b30c05 0x19c61383cb08b1 0x2c44cd85f70c2e 0x122c31043cb8046))) (q (q (w 0x185e347864a88b3 0xd1c1be462186b6 0xbec59f89508d1f 0x26762c3825d0562) (w 0xd1c0b2851f0989 0x1d4c3a6875f128e 0x13743af49b38b42 0x28c422485e49447)) (q (w 0x177c2d08511175a 0x1bec45f86fd0d02 0x16442488a230bcb 0xa4c324810a9457) (w 0xc44337862f1106 0x2fc05986fd0de6 0x94c0c3859116fe 0xb1c3f487d101de)))) (q (q (q (w 0x1e241f28b728c93 0x41c23e84c9015e 0x18bc44187450526 0x1bf437987350cde) (w 0x21442c880ef04a6 0x137451587d70fde 0x68c1a1864909c2 0x15a430d46498502)) (q (w 0x22245d68a311166 0x345c2ef85a102d2 0x186e32484dd0502 0xfb466f862116e5) (w 0x315424783cb0012 0x220c45f810b0046 0x1bcc37d866f0c5e 0x3bc5e685910dfa))) (q (q (w 0x186c6318d828797 0x131c43083ca8c37 0x139c68b43cb91f6 0xa040d180390796) (w 0x13846b043cb84d6 0xf2c0b48bb31b06 0xd1c65c43cb8502 0x186c1e588751006)) (q (w 0xf2e16382810c92 0x186e39f84e10e89 0x1b5c1f88011066d 0x64414c81b7166e) (w 0x2c842c385a1139e 0x2ec04f41b78bbe 0xa3424885ba813f 0x3742cf42998796))))) (q (q (q (q (w 0xb8c04f8107036e 0xa042c382990176 0x2f8c4c984ab0796 0x1bf4307862f0d02) (w 0x103c2e2409f8b22 0x177c4ce8b3717c2 0x264c04f825d0b42 0x27e1e582810956)) (q (w 0x26c400d80170671 0x177c5d68b2108d6 0x32bc0da82ae836f 0x362a14cc5770ad2) (w 0x15bc5fc85c7015e 0x35140db84bc881f 0x27c28883cb068e 0xa041e587710502))) (q (q (w 0x5240a7893a813f 0x17cc40485fc836f 0x95c076815f0c76 0x17ac13b820f04aa) (w 0x2f3c1908271020e 0x18bc34082e30176 0x167e2c886fd0c1e 0x186c23e80d317f1)) (q (w 0x7c0b5893b0b3e 0x4fc19588110346 0x27c1e588fb068e 0x35f408645bb8502) (w 0x18bc17180bb0b3e 0x167e2c886fd0c1e 0x9442bc88b104e5 0x19c41dd89b28c43)))) (q (q (q (w 0x37420e80170922 0x31c41f283f1066e 0x161c47f89cf0af6 0x1884324c28d0b42) (w 0x18bc49d8151036a 0x1bcc44186fd0c1e 0x11f42dd81b70b22 0x4fc195859f0c36)) (q (w 0x68c40883cb068e 0x23ec28f851d0502 0x2eec0e24735813e 0x37402d8191055e) (w 0x334083810d0672 0x15dc25c8bf9015e 0x164437e862f0ad2 0x147c0db81da8ee3))) (q (q (w 0x186c23e87710e6a 0x16ec0d188110b3e 0xf2c1a3813f0656 0x76e140809f11f6) (w 0xfcc19b81910c91 0x37408380af0f12 0x24ec0a8862103b6 0x18bc28e851f0ee2)) (q (w 0x1bcc44186fd0c1e 0x11f42dd81b70b22 0x4fc195859f0c36 0x20441e588fb068e) (w 0x76e04f82810346 0x12f42628151081d 0x167c30d847d03b6 0xcac2c886fd0c1e)))))))) (q (q (q (q (q (q (q (w 0x23ec4088347027e 0x27c1e582810346 0x70c10c8950827f 0x14a20edc2b11846) (w 0x97440581db02c2 0x27c41283430562 0xa041e5813f0326 0x2ecc0b48342813f)) (q (w 0xa0409f809f03b7 0x4fe2178abf013f 0x232a140c0b905b5 0x4216dc42f013e) (w 0x103a1e5c3d307b2 0x1cec37e847d0c1e 0x5a43e6859f0b22 0xd1c25e8c7502a2))) (q (q (w 0x27c27088450a22 0xb6c21784ad0346 0x10bc41f413f827e 0x367a09fc13f013e) (w 0x10bc09f809f18c6 0x76c04f8ad485b7 0x12a41a384bd0a22 0x27e21782db027e)) (q (w 0x215c4308ac11065 0x213209fc7b90fd6 0x218448784e70cea 0x114c212882283b7) (w 0x76a16dc86912e6 0x10b441941db9482 0x21940ed884c8a3b 0x1fac41988570a3a)))) (q (q (q (w 0x139c275813e83b7 0x4fe0ed851d10ca 0x218442685e505b5 0x1bd444584e109ba) (w 0x4fc21488410b22 0x35c523413f9066 0x1bd444589c483b7 0x4fc216886485b7)) (q (w 0x22e4385413f9066 0x188649f84028b77 0x2712324c17b0ec9 0x10bc41547358a02) (w 0xc4c2ca47659092 0x1dc668d854a8b2b 0x202641784e7106d 0x334a408c4e7105d))) (q (q (w 0xaba12bc56304ae 0xe43e5482580ae 0xe434e48898f92 0x543c388b1813e) (w 0x1cca459c019001e 0x102245ccad70072 0x18bc060810d004e 0x243e36488b50da6)) (q (w 0x267629d836712a5 0x26c60858023020d 0x22141db8a770c06 0x42a4d9c6770cf6) (w 0x29dc14a89b111d6 0x13e4369866f0c5e 0x270c32d848f0706 0xc9417482dd045a))))) (q (q (q (q (w 0x23ae077848b0642 0x13e4515c0411835 0xa5424789b10216 0x22141db88bf14ee) (w 0x23ac33b867b0cfe 0x270a475c0ef0916 0x2aa251fcb6f154a 0x2d24083810d007e)) (q (w 0x31bc02b8ad0948f 0xfc013832e9497 0x41c08684090806 0x8b4117861094cb) (w 0x16445bc8aa094e3 0x1046044a87915e 0xa544d8810b04b2 0x29dc3178a870522))) (q (q (w 0x2a362c886fd0cde 0x116c34e83ef0039 0x1f8200ec44908a6 0x4021f7c7e30072) (w 0xad45c941018142 0x158439a84c49553 0xb9413b827102a2 0xda612983688e6b)) (q (w 0x207232ac4610ca9 0x2dea55ec039013e 0x2b7c3d84ac185ca 0x52c0a784d495ab) (w 0x1e1c2c4836115db 0x1f2c04f888895e7 0x2bde234839295eb 0x1a5c57ec4df0d35)))) (q (q (q (w 0x2bde23a8af695ff 0x28c2583c8b115e5 0x130a58ec5a10bbe 0x130e0a781490a22) (w 0x13844c98d3b0d45 0x52400a800f0032 0xc341904b21898e 0x2de05b84fc964f)) (q (w 0x264a27ec3eb0805 0x2cfe2638b31836e 0x149c0a781491435 0x53c0a481d7097e) (w 0x138458387929437 0x205400a800f0032 0x2c1e00a8019001e 0x2c525a4c4e71029))) (q (q (w 0x150c50d444d889a 0x354437a4b07960e 0x139c583878e962b 0x5400c800f102a) (w 0x3594039824e960f 0xe4134424f838e 0x2c1c00a8019001e 0x5240eb824e9697)) (q (w 0x2bca0ebc1dd0296 0x10cc583424f9696 0x1e0c6af874c9697 0xadc36886e51696) (w 0x3c00c81d7056a 0x75e2a18b07002a 0x1e4c3c7824f1435 0x75c34b84e309d2)))))) (q (q (q (q (q (w 0x150c00a800f0032 0x93e5008b7283af 0x24ca3a6c2e91925 0x32e426086e502a2) (w 0x1b546708abb0da2 0xe4419c84e109ce 0xe1c1c583350666 0x2a0c3ab478f83ae)) (q (w 0x1b9422486d10186 0x177448385c516e2 0x109434e878f0de2 0xc9416b82390d2e) (w 0xe1c1c585850642 0x17162d081d70722 0x242c21685911029 0x2aea2e2c5c50cf6))) (q (q (w 0x109434e478f9296 0x1a7c499c9c11217 0xe2c2148c170b8a 0x28060eb8391070e) (w 0x1a5c66384e70d35 0xc8419282d70472 0x243650086e5121a 0x1524500c7fb14d9)) (q (w 0x1b9432d801d0942 0x22fc19082e505ba 0x1bec11a86811116 0x164445786fd0dea) (w 0xccc194869519b6 0x305c48686d103ae 0xe441c3838b0852 0x15262e2869f03ae)))) (q (q (q (w 0xe2c2a4842d0de1 0x15260eb83870722 0x17162a483130ead 0x196c367848d1619) (w 0x1e443ab830f062a 0xccc1948695003a 0xe1c1c58c170a92 0x20540eb84290722)) (q (w 0x286e12e8b36921b 0x286c34f842d1219 0xce419b85c50da2 0x139c3c745c583ae) (w 0x10a44998c168f1f 0x75c1c883870716 0x2aea486c5c50dca 0x139c4f386d51b26))) (q (q (w 0x2b2431388ef09c2 0x15ec12884250d3a 0x161419b83330672 0x75c1c883870716) (w 0x20542e286e50b42 0xc2c486869f16ce 0xcd421180dd0a92 0x15262c281d7066e)) (q (w 0x171605a80c10bfd 0x2d223c7c5430f1d 0x22c44a5490d8866 0x10cc48688151576) (w 0x2b5c19983390a86 0xe1c1c583910a92 0x1e3c40a490d83ae 0x152445c83330672))))) (q (q (q (q (w 0x75c1c583870722 0x10d44e08c169267 0x22e434f869d1266 0xe1c1c88549121a) (w 0x332a486c1d70716 0x1adc05780bd1856 0x1b4426a80ef031e 0x136c36a8ce10afe)) (q (w 0x1a7c4a584530d36 0x1a7445c8c1707ce 0x150c15b8433086a 0x2b5c19a83330672) (w 0xe1c1c583910a92 0x24ce48686e503ae 0x112422d8b05082d 0x2054458878e960f))) (q (q (w 0x2b5c19983391266 0xe1c1c583910a92 0x15fc58b478f83ae 0x15fc50d8b169163) (w 0x1bc455d86d51296 0x1a5c27684e909c6 0x150c48686e50f1e 0xcd419983910672)) (q (w 0x75c19b83870716 0x1bde2b086f68d2f 0x169c2d483b912a5 0x179c5d0852f0ade) (w 0x1e3e2af841c8773 0xdf2469c5a711a5 0x8141d381730066 0xc92486c94b097a)))) (q (q (q (w 0x17da499cad31926 0x30bc00445f78166 0x286e14682c714ea 0x2aee58480110d2d) (w 0x93e1f3824f1101 0x22b62db88ad14e5 0x222c6584b0985d6 0x358c66f4b0d91de)) (q (w 0x19fc36984589693 0x41c22cc62d0c5e 0x115c2504b4b891e 0x25644ee810a96af) (w 0x14c58b49dd81de 0x11ec236801080a7 0x2de6472827696b3 0x2dee0fb81f1179d))) (q (q (w 0xdf25bfc4a90e01 0x30ca5c2c36500d2 0x94c5604b9b876a 0x2a1e1888a86975f) (w 0x19740768cbb047d 0x83c48d860b0bfe 0xf3a5ddc3270642 0x4c25e2c4a10766)) (q (w 0x1cd2096c12d059a 0x1bf437a860f1116 0x17c1d086848263 0x4340958409013a) (w 0x18d4481810713b2 0xcd204ec0bd0c5a 0x217a051c0350146 0x13ac42a42cd89ca))))))) (q (q (q (q (q (q (w 0x2ab62f38aac8743 0x1f2a5f0cc770649 0x10dc3a8842d0922 0x2c7a21bc49d07fa) (w 0x1f625f2c4530f46 0x146c6ae4beb8b22 0xe141c684868a37 0x1b944ed89b4890f)) (q (w 0x30942c48cff117a 0x369419584a9172a 0x2c444c448bd8ffe 0x10cc2168888936b) (w 0x88c0f348898fb6 0xf5c1ed8c8e93b7 0x156c10389da9623 0x82a4edc2cb0aba))) (q (q (w 0x192251ac57d146a 0x5f44934bf784b2 0x249e2b1860101d6 0x2d725a6c3d91699) (w 0x112458f4bff8a26 0x2aae555810a9813 0x304e57a83d31179 0x2c963e684491649)) (q (w 0x2f3a609cc131a82 0x1f5c234823d1032 0xe941e883dd191e 0x1f6c59283df0e2a) (w 0x10d43ec43d19826 0x2d72592c7cd07a2 0x7ec2944c138a2a 0x2c965068b24982b)))) (q (q (q (w 0x23066ad88c1126d 0x1f64592842d0f95 0x318c45e43d187a2 0x16b444487d915ea) (w 0x16b444487d917c6 0x2bd421487cc964b 0x306e2d688890fb2 0x22243ec85e50b21)) (q (w 0x22f45928c1b0b5a 0x16b444487d915ea 0x2226015895a8bcb 0x108a45ec4010806) (w 0x1d42592c5790542 0x16143504c1b891a 0xaaa611c5350d43 0x30962c6826501f6))) (q (q (w 0x1a3e035835f0d1d 0x22f61f3848b1179 0xd1c1f980cd082d 0x2c6e2d38b1a882f) (w 0x2a3261bc5a70235 0xc546244c3b83da 0x312655b8325064e 0x17545f782231289)) (q (w 0x236c4a349458b42 0x31449f897691b7 0x1b2445a86d30c1e 0x24fe2548cfe818b) (w 0x33022fbc0bf0bed 0x25de2ad85d10b52 0x219a625c4dd103d 0x2aaa433c2cb03fa))))) (q (q (q (q (w 0x944734c5981ba 0x1ce24e3c9c7017e 0x3944cd4c5b8176 0xc3c2fe4c6381be) (w 0xd946364c6b862a 0xfe449e4c7b8b16 0x31fe47f8444927b 0x65c4688223055d)) (q (w 0xb2c63f42238b16 0x974254858b055e 0xfcc2b881d90032 0xa12468c0a907ee) (w 0xb2e12e82cb0536 0xeac29387ad0035 0xbd413e84c1097e 0x12a42c5844514a2))) (q (q (w 0xfdc1f9857103b2 0x2342528c3f90152 0xb2e0528a510596 0x97416589550af5) (w 0x77c00c858b0952 0xbac39b41df83b2 0x2e7c2d3801a8597 0x81c14480a50af6)) (q (w 0x5b426084bf0756 0x12a42c5819703ce 0x23460ef801904ba 0x29415785cf0af5) (w 0x2344269825d0142 0xa22052c58b0952 0x23460b684bf040e 0x640ef80a5044a)))) (q (q (q (w 0x1e72052c25d0952 0x77e0a481d70d7a 0x365419a42258f4a 0x13440a5819b0d7b) (w 0x294254858b09a6 0x2b44a88ce68297 0x2cdc2d0853d11fe 0x52c12e84a911ba)) (q (w 0x12fc63d8ab4815b 0xfec1c485271296 0x12a42c589550af6 0x14bc05680a504ba) (w 0x31ec19940ad8296 0x5b446884c1006e 0x52e052825d0952 0x15435e40ad815a))) (q (q (w 0x2b40cb82230e02 0x2b6052825d0952 0x2b4111c1d71919 0xcca056c4c7095a) (w 0x5c435ec4c112fe 0x134c268819b066a 0x2b40db80a50952 0x1a5c3514a518b16)) (q (w 0x1af635e8171166f 0x5b446884110981 0xabc2e788ff0af6 0x1af40cd870100aa) (w 0x6dc052825d0952 0x14bc528858b015a 0xdac63640ad94a2 0x14c4293436b8b16)))))) (q (q (q (q (q (w 0xa2425f801105ea 0xccc01b8ab5069e 0x14bc35140378952 0xdc26081710a92) (w 0x65c0a581e71352 0x162c26a84d115da 0x2b41b580a504ba 0xde05683610952)) (q (w 0x25d2052c1d70f39 0x1acc53940ad87ea 0xbd60b68bf08297 0xd3e29d88d3002d) (w 0xdae12e89e50efd 0x104606580d1166d 0x14c63d780390f61 0x12f22e7c05509a9))) (q (q (w 0xe441c46a386a2 0x2f045ea46b39052 0xd4625483510d46 0xd941a28cd116b9) (w 0x136254857f009a 0x235a351c3471825 0xc842db820f0732 0x1c065b78aa5064e)) (q (w 0x220c37e866f1889 0x185c66e48d38de6 0x16a46d0461786b6 0x26543ce49758ade) (w 0x2656598879d83ae 0x264c14489f10981 0x53c0a4814d07ce 0xecc55c8a64829f)))) (q (q (q (w 0x1e2c2298a9317ca 0x1dcc0a786c30852 0x53400c82d705ca 0x1e5c0a48015001e) (w 0x222c45a86fd0c5e 0x164437d88bf0dea 0x1bf434087dd0f3a 0x5364ca87830b22)) (q (w 0x5343d281d70c61 0x4ec544414d8f3a 0x26c40228a1a829f 0x3bc6218893052a) (w 0x75e37e862f0cde 0x2ab45d0821912a9 0x310c26482948c63 0x1e2e37e866f01de))) (q (q (w 0x1e5e1488cdd0525 0xba418f81f10b65 0xc7e54e840483e3 0xf9c077896f0529) (w 0x13c10f819c8b67 0x134426b83c10b16 0x87e4c780a4809f 0x369a1e0c4c30149)) (q (w 0x52405144c3958a 0x25be43389da8147 0xdaa30bc0450c2d 0x8dc19f436b9942) (w 0x38e05980e2867f 0x19520e8c1d114e1 0x2e3c2524655817a 0x7460e88232894b))))) (q (q (q (q (w 0x1c02119ca97147d 0x288c3b04701952e 0x217c26e8854931f 0x26a61ee8aac932b) (w 0x276e3e084ed10dd 0x24aa4f8c4e110bd 0x1bf431781091792 0x1bd445a8403073a)) (q (w 0x286e48983e70b22 0x1faa0a0c1410ec1 0x13d627b84f51b5a 0x13de01c8ce50fe5) (w 0x286c00183b512b5 0x30c3ed40039256 0x216642c81309447 0x286a51fc5910186))) (q (q (w 0x94412d8285015e 0x160c29e841b139a 0x3bc5b9835512a6 0x369401b82bd178e) (w 0xf9c2fa8d9b147e 0x22d437e866f014a 0x164437988830dea 0x12b401c89db0b1e)) (q (w 0x29465a784c30952 0x12da42cc8590b21 0xffc5ed8b0d0a02 0xffe172888b0676) (w 0x347a25bc9f110dd 0x30405a88d104a2 0x13dc29380ef015e 0xdc25f83450fe6)))) (q (q (q (w 0x1bf433781691972 0x21bc27086f31106 0xe440384b70952 0x23445118a0291a3) (w 0xe42c886fd0c5e 0x95c076800291a3 0x9c4489839d0966 0x268c4b48a9504ee)) (q (w 0x183c5bb82e50186 0x164437a888b0dfa 0x12ce52888d10072 0x3740778bb71005) (w 0x1ffc5e689f191f6 0x1a4a501ca510966 0x29c606080b518ba 0x27c449583b51406))) (q (q (w 0x18bc47d87ff098e 0x12cc52885910dfa 0x1b045fd849893e3 0x113c5e986510086) (w 0x100406080b508ba 0x18bc1f3849d1226 0xcb437a88b50dfa 0x280e4958591076a)) (q (w 0x32e43e18a7119c9 0x1bf43178a030676 0x131c2c883b5095a 0x2344495835517d2) (w 0x280e4f884b314a2 0x11436089ed0931 0x11742278bd30ca2 0x21d458c83b5065a))))))))) (q (q (q (q (q (q (q (q (w 0x2bc06080b517ce 0x22d437e866f07ce 0x24ac25686f51116 0xa328c1690b22) (w 0x244c201843d073a 0x1274501832b0ca2 0x164437a88b507ce 0x12b42598a5111a2)) (q (w 0x32dc208400393e2 0x331c1588be7139a 0x186c195887502d2 0xdc4474651814a) (w 0x23442fa80ef0ca2 0x12cc2c886f5116a 0x3a43a889f114a2 0x2f2a001c4b30006))) (q (q (w 0x215c5ea82890676 0x13840b482d704a2 0x21843e98a950dda 0x294425989f10006) (w 0x164437a86f31116 0x2732001c3e70072 0xee2259c7491a4e 0x22221dcc0030f3a)) (q (w 0x19462008403152e 0x2ffa027c35d009d 0x2cb457146c1868a 0xe04227896903c2) (w 0x1bd444588b507ce 0xcd463748898b22 0x6c00b801111a3 0xc1ee852f009e)))) (q (q (q (w 0x1b043ce83b90952 0x169c5d0404f8006 0xba454643b98bce 0xc1dc804e92d3) (w 0x1d3c2728760809f 0x26ae2b089aa93e3 0x2f7c35f80c11435 0x1e2c26483590626)) (q (w 0x1bf433780ef1256 0xc4c4b4478b8b22 0x1e2c42b876110e6 0x10e402784ad093a) (w 0x1bf434080ef058e 0x2d540f34a038b22 0x5a4144857704be 0x2bc05e8a230966))) (q (q (w 0x5a46a744b38f4a 0xc2c12985d50fb6 0x281250dc2950526 0x101419d8a1b0992) (w 0x3bc5a384b31a16 0x217c27287c11a4e 0xf9c01c8a0310d2 0x179c163804f095a)) (q (w 0x3352501c5a70006 0xdf453f833b1336 0x1bf402d80610c5e 0x1d4c38b85911556) (w 0x17d43988469029e 0xc16383dd07ce 0xd543f580390fe6 0xd5c1ac8b471256))))) (q (q (q (q (w 0x280c02787e91256 0x275437a414f911e 0x14545dc8b688e2f 0x1754185814d11fe) (w 0x53c2f385870b4e 0x328c6c2414f8006 0x25dc29a8c99068a 0xf742f385870f4a)) (q (w 0x13943e0814f0006 0x223e01c804f10be 0x349c25984f70b21 0x217c27287c1111e) (w 0x12ce02780030072 0x1f0a27bc0ef1255 0xd5427b8ca710b2 0x5a41a281bd06fa))) (q (q (w 0x179c00141bd9a76 0x326c3c58c9690b3 0x53c027849d0dae 0x12b42598889169a) (w 0x223e42c80030a86 0x1a1c5438c730465 0x1e2c1da885709de 0x22241f380ef16e6)) (q (w 0x1bd444586fd0d02 0x13be2c886f31106 0x325c29a87f70acd 0x53c027849d09de) (w 0x150c25684b3058e 0x223c11481bd0006 0x2164259800307ba 0xa4c4d58d6c837b)))) (q (q (q (w 0x132433780c1016a 0x24ac37e86f519ca 0x3bc1f385911112 0x6f43d487b70f72) (w 0x13c25680030a86 0x5ec6ac41bd8966 0x7c414a82c10b62 0x86428081e70ef2)) (q (w 0x159c2a989810616 0xf741a2867083e3 0x1b5c29a81f08433 0x222c42c82191936) (w 0xed4340866f0c5e 0x164449586fd0dea 0x1e4c0a7800307ba 0x3bc42b84b3058e))) (q (q (w 0x13c0de84e50fd2 0x14d469d8c9a837b 0x1f446dd898102da 0xf743c985e7147e) (w 0x12cc0a7804f0006 0x34ec652404f837a 0x2da429a824703f6 0x7c61ee85151302)) (q (w 0x2c841c9814d1751 0x7c627281f11b76 0xa0a6c14d11fd 0x13c0de814f03e2) (w 0x1222027c0030bce 0x244c084814f8676 0xd542c886fd0c5e 0x1bfc1c141bd9256)))))) (q (q (q (q (q (w 0x2aac0218ceb0d26 0xcec200844f08ba 0x6f406080b50ce2 0xf9c495832d076a) (w 0x1bf4317800307ba 0x26542c886f5116a 0x2b8a0dec039009e 0x113c0f08889095e)) (q (w 0x164437a888b116a 0x6f4074898e83e3 0x13ac3e0404f809e 0x85c26941bd90aa) (w 0x8662c1856f12aa 0x14bc2f38aad1742 0x13c3ce800307ba 0x14bc2f38980865b))) (q (q (w 0xc1ee804f065a 0x166c21d85b48007 0xcb601c881e809f 0x43408580eb19d5) (w 0x10ee11a8a8c8727 0x1302244c2ef1145 0xb0c14844b38696 0x2e6c5b942c5858a)) (q (w 0x154e2648d1e89df 0xc92343ca911395 0x17145698c1d0e9a 0x18bc34086bb1126) (w 0x18c06081088daf 0xe404f88208dff 0x23f464f81e68e9b 0x3f45cb4779995e)))) (q (q (q (w 0xaa413187788f17 0x341c483fa8ef3 0x21662ba8b8b1296 0x69633786810349) (w 0x222621a800310e1 0x132430b488f93ee 0x3cc5ef8a751256 0x2224248884881e7)) (q (w 0x2b9c35844c98ed6 0x2d444d48899086 0xf9c37f81070216 0x14bc51a489b81de) (w 0x355c31348a38bc6 0x244e0e8832291fb 0x2822469c03f11a5 0x1d961fe8765084a))) (q (q (w 0x20ac4478a411075 0x217c4ed858f0eca 0x6f60de87c109ca 0x12f23b2c46d0f11) (w 0x248a447c34519a2 0x11c35d492384ba 0x304675884300be 0x100c4448d2c808f)) (q (w 0xc941088213008e 0xe0c32988d715a6 0x11e245848f07ce 0x84e08389bf0219) (w 0x122c1c18a6d16ad 0x10943e44843891e 0x222450687ca9113 0x2c444c0863092ef))))) (q (q (q (q (w 0x1dcc29783b90ace 0x3a40a546318bce 0x26fe5488be09357 0x30ca4edca9118ed) (w 0x140c50047fb8ff6 0x22ac21b87cc93ef 0x10de2c7842d086a 0x96616e8259161d)) (q (w 0x60445f89b31085 0x8bc1928a170cfe 0x3bc0ba418181de 0x10c2d980c882eb) (w 0x3bc08581070082 0x267a000c001000a 0x220c14a8291008a 0x188c0008625110a))) (q (q (w 0xc8411782eb03a6 0x9640ba886b064a 0x220c540400181de 0x34d43e14005910a) (w 0x74e2e2891a8193 0x2492311c49311ad 0x143c0f048ab88a6 0x2faa492c6e30706)) (q (w 0x2064190499f886e 0x280e2f287da9403 0x283621b8da50fb1 0xdc217fc00305fd) (w 0x5940e18b9303fe 0xdc60c98be90a52 0x4bc1e88b390ffd 0x1e3a294c4370fb2)))) (q (q (q (w 0x2eec513899b0086 0x14a4500881918ee 0x81410182010f9e 0x1f143e981c502ca) (w 0x2aac02d81e90346 0x1bcc44186f51116 0x18bc4d88681156e 0x17943ed85910dfa)) (q (w 0x206621b87d90f96 0x31dc50dc05d1335 0x8a412283250e2a 0x1a0431789b11032) (w 0x1d4455585910dfa 0x37407d80a1014e 0x1f640c987c50fa6 0x28604c81e9086e))) (q (q (w 0x4e4042803d1821 0x8040578529021e 0x41c0b282050406 0x18e40e28a011362) (w 0x16c11486810c5e 0x164455588af0dfa 0x68c3e287cb18ce 0x10dc3ec85e50fb6)) (q (w 0xd84580403d8616 0x31c43a8803d010b 0x64c04c82650142 0xd945be87fe807b) (w 0x10dc3ec81931472 0x7fc6a287fe8143 0x58c03881c51986 0x76401e80a10dca))))))) (q (q (q (q (q (q (w 0x10dc3ec81930ee6 0xf44ba8946807b 0x24ac3e440a18ee6 0x19d444883550f96) (w 0x37421b87d917d2 0x23fc0c984cd18e2 0x282087c773007a 0x2a45c040a18a5e)) (q (w 0x162c51c810f0dca 0x64c2668c7112ea 0x1ffc3b9803d11fe 0xf605084370fb2) (w 0x368a050c5710bb5 0x43e21b87d9007a 0x323a09cc45b0941 0x14bc1dc85e70e12))) (q (q (w 0x79c4aa89668403 0x9161d7894a8407 0x36dc25486a30405 0x22f42cc824c899b) (w 0x1f24229848f0bb6 0x1bd445a80a1099a 0x14bc10087cd0b22 0x1f4c3b98b9f141a)) (q (w 0x1f6c3e5803d0b16 0x12a421b87d915ea 0x2b32050c10f0f9e 0x10dc3ec8da5007a) (w 0x286050810f807a 0x80621b8c890fb1 0xee42f38b111301 0x11dc10087d70a5e)))) (q (q (q (w 0x1e9c3e484250f96 0x2adc5f286228403 0xf442ac44cd891a 0x1f6c2ef85190b92) (w 0xb5c3eb852f099a 0xc8411482390456 0x1a0445a888b064a 0x1f143e986fd0dea)) (q (w 0x164421b87d903d2 0x5343a882010f4e 0x1f6401e80a10616 0x43c3e543d1886e) (w 0x8041e887cd0006 0x10dc3ec814d0ea2 0xf601e80a10616 0x10dc3ec84dd18c9))) (q (q (w 0x2f8a050c49d0a86 0x17543d3856f193e 0x1f143e9830b13b6 0x18bc3b98dbb03d2) (w 0x1f6401e85910dfa 0x14545b4410f886e 0x80611589c283d3 0x8a426e81e90f9d)) (q (w 0xf43e8810f115e 0x179c6dd84370fb2 0x1842087c58d0ee6 0x133454984931586) (w 0x22fc5b78be5091a 0x1bec34088b51116 0x114c2c886fd0dea 0x1f143e985e50fb6))))) (q (q (q (q (w 0x1f3421b87d90a86 0xc23b410f821e 0x10dc3ec810f0f96 0x10dc3ec803d0656) (w 0x1c04250403d8ea2 0x1f3401e8976821f 0xf601e87c9085e 0x17f2195c7a30c21)) (q (w 0x5e45be43d18622 0x39c5508c4888ef 0x1f2a266c49b11ae 0x133228ccdbd1112) (w 0x2dbc54983b31836 0x1f4c2298aa517ca 0x19bc3408dbd0f8a 0x1bd444588b50dfa))) (q (q (w 0x14642c886fb117e 0x10dc3ec87cd0f86 0x27e2266ca03007a 0x18c4266451982f2) (w 0x32601e80c88a53 0x1f4421b84e50fb1 0x1332294c7a70a52 0x25a2050c5850142)) (q (w 0xc2c2e4c87301ce 0x1f4c3b98a5f0ea2 0x179c01e87c30f8a 0x10dc3ec8585099a) (w 0x72c02581a08bcb 0x2f8c12381650386 0x10dc15d87d90bca 0x1a0429b8529007a)))) (q (q (q (w 0x267c3e880a10dfa 0x28417f87ca8143 0x28626684370fb2 0x179c0648bb91479) (w 0x10dc3ec80a1099a 0x3245dc855a8143 0x179c1dc852f1622 0x133421b87d90142)) (q (w 0xc4c4358a8c8143 0x1d442c886fd0d02 0x1f2c57a87db01de 0xf43e180a10fae) (w 0x1f4c3e284370fb2 0x28607f8b98807b 0xf601e84290999 0x1562064c38d1635))) (q (q (w 0x14d41eb856710ce 0x28c4233847315ae 0x16843c38d0f0a22 0xbfe1d8883081ff) (w 0xe36233847315ad 0x164437e86810b91 0x133626d882e886f 0x2d52294c0e11669)) (q (w 0x115441545598952 0xcb604f832c8ab7 0x79a2b3c8e51101 0x270401e42cf859e) (w 0x183c0d289588b93 0x179608c8812834b 0x2fda2fec77b0079 0x1324415463184b6)))))) (q (q (q (q (q (w 0x114c20146399076 0x68610e81a08ceb 0x1b9604f8039104d 0x35ba1cfc39f1655) (w 0x94c44c82930422 0xe5c0758c3e8e2b 0x4341f583e9004e 0x27ec5c681070942)) (q (w 0x1bf43178455017a 0x1bec45f86f5116a 0x2cbc52347518b22 0xbbc22d86f68ee7) (w 0x124c53242ef8912 0x18bc061845317ca 0x1bd444588b50dfa 0x1b96372886e8913))) (q (q (w 0xbbe2c888e305dd 0x1bde07e80fb166d 0x1cda3bdc0c31341 0x1cca3d3c7390006) (w 0xa92399cad70006 0x20823e1c04b0092 0x143a3e2c8310006 0xf3e1cc83cf0dc2)) (q (w 0x1b86229845b0e6d 0x20c23e4c4490f11 0x2af4416474d8e9a 0xcb6196882e8f97) (w 0x194204ec09d0cfd 0x123c28288b51116 0x29cc45686790916 0x1a123e6c45307ce)))) (q (q (q (w 0x1aec5538aeb016a 0xedc45f81470802 0x19e433d867f116a 0x84a3e7c45307ce) (w 0xfba3e8c84319d6 0x17223e9c433085a 0x1f4c3f9857f120e 0x181465c45c99ad6)) (q (w 0x27043f946058952 0x1724302803d1ad6 0xc9a2e4c7d30fc2 0x10cc2e447718ee2) (w 0x18bc36487d08b93 0x22c435888b50076 0xb1c19d836f0802 0xd5402347d187ce))) (q (q (w 0x252c1ca804d162e 0x1e443e782dd0fa2 0x12b42bf87ef0f9a 0x1ea43f582c70952) (w 0x1fcc3f0842d0fc6 0x227c6b585c90fa6 0x2632023c4330952 0x1f4c3f9804708a6)) (q (w 0xb6443f40479ad6 0x17262168638809b 0xad45b8854d1acd 0x24f400d454d8952) (w 0x1f3e254889e8f9b 0x169c14f83510035 0xdc254857f139e 0x169c1fc877486a3))))) (q (q (q (q (w 0x5cc0548c2887f3 0x2f5429088ff0406 0xfe400d834516ba 0xdc254829f1b6e) (w 0x31ec054cb3704ca 0xfe63e780a50952 0x21bc290c9c1104d 0x1f4e6db82028fa3)) (q (w 0xd2c259885902de 0xfe42198b95085a 0xdc25487cf014a 0xc944ed875a87f3) (w 0xb8437586810c5e 0x8e43fc87710a96 0x18bc548875a8dd7 0x17c4ef47d78ff2))) (q (q (w 0x10142b1832f13ce 0x256c4e587d70d62 0x10e437583c9078a 0x1fe400f835d0022) (w 0x1bae295881b0186 0x169418c82d70889 0x65c1e181e70ee2 0x8e437584d506fa)) (q (w 0xcc280842d0a62 0x12cc5ae815102de 0x14ac256857f0696 0x257c1a181df0416) (w 0xdc01e84a907f2 0x31ec1fc81df0152 0x2a61fc845f0952 0x2a40b7c42d106d)))) (q (q (q (w 0xfe401b8343027e 0xdda054c433008e 0xdc1fc80a91802 0x30c0a340a9808e) (w 0x77e2b089c4832f 0x1c3425f82710a02 0x1ac448181510c1e 0x30c1f38405063e)) (q (w 0x10d4424420b85ca 0x255c1a88b36863f 0xcec105881d069a 0xc7c01b803d0952) (w 0x82c4868bd48417 0x82e01b84a916c2 0x80c006843307f5 0x252c10281730712))) (q (q (w 0xdc2548b5d17aa 0x82c1b78db7014a 0x11c054842d086a 0x82e21a882c801b) (w 0x36054842d001a 0x82a1a5c0391059 0xdc216800d0686 0x1dd2006c0470152)) (q (w 0x32054c5ab0882 0x2941b8400d8f9e 0x3415a8a190a9a 0x3054554400d808e) (w 0x2943818d6706ea 0x17345b84047856a 0xad4023857719c6 0x2aa460a81c8808f)))))))) (q (q (q (q (q (q (w 0x29402388f906ea 0x1f8a023c193056a 0x1f94216834394aa 0x63c5fa434d808e) (w 0xdc62dc87e286a3 0x11c1a6849d1ad5 0xd36174865a808f 0x1ce20efc1df04e1)) (q (w 0x209a1bbc7370072 0x273414243898866 0x21146a48ade87f3 0x3402384350f7a) (w 0x1106274882e87f7 0x1ec2222c26b1379 0xfe4049445f8a72 0x13a468b43f9815e))) (q (q (w 0x10b422f844108be 0x11061fd8047001a 0x110441e84e90f65 0x34023843507f6) (w 0x19943168dcc808f 0x132417280c304ee 0x10b4416881d0072 0x10cc006883d02ae)) (q (w 0x1ecc15a84a6801b 0x3602387e5001a 0x3401e82b3094d 0x42006c0470fca) (w 0x321fdc47508d2 0x1d2c023400d886a 0x344537400d801a 0x118c27740478e6e)))) (q (q (q (w 0x113c44288830c5a 0x268c32f866508ba 0xf9c07780c31102 0x110601c84c905ca) (w 0xed420d825b0d25 0x220c3dd86ff16e6 0x101435886a70c5e 0xa3416384c71a16)) (q (w 0x25f2231c0ef07ce 0x51c264446984a6 0x33c14441478072 0xb5c4d2447584c2) (w 0x10c277453181de 0x196c4218bba8a73 0x9bc54a832703d6 0x222c31688bf0cee))) (q (q (w 0x19ac336888511de 0x153617280bf0166 0x196c4e287850b69 0x222c4418a950f1e) (w 0x189c31281eb091e 0x11408589dd134a 0x15341498c030082 0xb9427f8311061a)) (q (w 0x94c077828d058e 0x18e227fc0bf0166 0x68c27f854d8866 0x106413581a9098e) (w 0x6a43b544ff801a 0x23bc234849104d6 0x3bc27f81070c4e 0x196c42144ff801a))))) (q (q (q (q (w 0xc3421988271046 0xa3416383210622 0x18bc369862d0cfe 0x41c31388b5028e) (w 0x6022d2c00d01de 0xb1c421865b0622 0x15dc6894181851a 0xadc06a8c2b050a)) (q (w 0x1d143a081808b57 0xbac16e87590b56 0xadc25385a505ae 0x51c31786d30922) (w 0x3bc0838627116a 0x8d43b345a5801a 0x12442d282e9083e 0xadc253800d01de))) (q (q (w 0x222c33f8b6c8b4b 0x16ae17486270c5a 0x1bae15b84a71ac1 0x2d2430146ff807a) (w 0x22fc2db884308ae 0x5d401188851116 0x269433b86790cfe 0x1bfc11a8507064e)) (q (w 0xb1c26381cf05d2 0x3407781a3051a 0x8d61868258839f 0xb1c4758a751821) (w 0x42c62a89b1051a 0x220c369866f0c5e 0x3bc11a81810d8e 0xc442188c9284b3)))) (q (q (q (w 0x42c4d88c5504b2 0x1b1c337862f1106 0xa3416381810da6 0x1d8a12cc0ef046a) (w 0x68c26382590922 0x169437581cf001a 0xf4691854d007a 0x22320e7c41909fe)) (q (w 0xd2c40e44318a0a 0x27545af85b68697 0x18c414a454d9116 0x169614682c70522) (w 0x5c00d85491171 0x11c623984710022 0x13ba239c47d0e71 0xfb433b84571106))) (q (q (w 0x141c3018a73115a 0xb1c0c0884305d2 0x3bc2458235051a 0x2f7a2a4c05f00c6) (w 0x25040838009034e 0x1b4c340866f0c5e 0xb1c031805f0a92 0x17e11c80ef051a)) (q (w 0xba40c0c6d30301 0x17c085814b0c5e 0x34cc19a405f846a 0x69c50b414b87f6) (w 0xc4c11c80ef0b2a 0x4429f41a78eba 0x1ef412c87c087f7 0x1ce212cc7b90f62)))))) (q (q (q (q (w 0x5c55d453f85d6 0x60636b81808a93 0x42a2a4c01b0a91 0x69c3d9459581ce) (w 0x69e21a8845001a 0xf42bf8605120d 0xd2c44f81a70c07 0x10b42548435105a)) (q (w 0x14bc2b785d0834f 0x21142bf85e3113e 0x181641e87b309d2 0x117419e8a1f1425) (w 0x1a4c060843c867b 0x29dc14a80451866 0x1c2c3378005118a 0x18c6077870f0e0a))) (q (q (w 0x8bc00089b30649 0x29145d88d590706 0xb1c3188a1303c2 0xcf428180ef051a) (w 0x21042638cbf07ce 0x16545a84001908a 0x2dcc27783b50086 0x19b4284862d12da)) (q (w 0x15842cd82910cd6 0xa3416384c70002 0x133c1f380ef1082 0x132430282b7094e) (w 0x34416834b107a 0x10d421681a7007a 0x15fc4834001888e 0x62198000834f)))) (q (q (q (w 0x219ec01707f5 0x2b521a5c3890e96 0x33a21c4c001085a 0x8942ac86590a66) (w 0xadc1c484a916ca 0xe40b78b630bd2 0xd2c000803d0b5a 0xfee3e7816e844b)) (q (w 0xfec56a82b7094d 0x10b4000803d02de 0x221464985a487f7 0xe5c31285ab0ca6) (w 0x1b4c200889b0942 0x218436b86b10d72 0x304247874b0f7a 0x8d424586b7039e))) (q (q (w 0xb1c26380ef07ce 0x17240068453051a 0x41a583fd044a 0x220c44d422587f6) (w 0xd2e38787050c5e 0x9641a58a970301 0x131c22982350f22 0x16b42a1828d058e)) (w 0x3bc20c8001044a 0x181801a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,136904700592180),(1,123703179010133),(2,15237402456538739040278),(4,207993875794555023565875363844),(6,16711999542),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,4361203391989789400602839052197981),(23,128450877253388956818538501),(27,127008962437301),(28,16979255381),(30,1474612),(35,7822234720708013490204),(38,169330495414325),(39,208915598630972),(41,74357461319984127709347991),(44,7932847631706153353351),(47,170159960956097680743144589961290330742806),(59,33852911673054519103692804),(61,1013406683718885509),(66,127008022773910),(73,756690505009790997),(78,97019986787266632169627677),(79,139102516093015),(80,8080642287068534423686),(81,896314743211597958),(82,1966243),(84,75264155698218545339392178),(85,100067639189659),(86,9335160511064878801074),(91,14647097636781151133702),(92,1823994134915096582),(98,13023838211936069525533),(100,1153056760645075163),(108,116558702747783),(113,47832312872979),(121,767559397573095430648425152531),(123,136354542321748),(124,11437373169107428777991),(127,77380587593330983593230422),(128,117657878831238),(135,63145470000283397004509128841547497532),(138,85837127803408787481796628),(139,125352446074910),(140,991299),(141,1126020867819806867),(150,623988277361513036796581281932),(152,13909876463652198326292),(156,1585335794821365789),(159,7181353014),(160,131956831363102),(161,9076883578782177681577),(162,138554573168781),(163,1531277205459083284),(165,68010231742054406217244806),(166,105015642783865),(167,114362497409033),(169,1387137825308483604),(174,8194856082979735404881305390972934),(175,10773348923201055662084),(183,136905304703062),(185,810742502202318980),(186,176477455179783),(187,1026919682631049348),(192,75264155423446182652452916),(195,36573769570976976991485972),(196,10847144912193109417990),(203,12544348973408069525557),(204,9076838540037728886919),(206,819750800968704134),(207,609136019573626447386241253544),(208,1035932929870848134),(210,15975159623998408925225),(211,1153058409308135593),(212,1139537711398051893),(215,175925887311881),(217,8707894634869595381927),(219,15369674915),(222,138549740404857),(231,1121523312150454359),(232,2271892346101135253292024943034417),(233,262468980437398880948345544710),(235,13909236890928232718364),(237,8449568153646822473861),(239,114859316620748507757060116),(240,1711436585126027349),(242,68727597342768),(243,102266259734690),(244,9445818459158669033645),(248,4612231015561058508885),(256,14610298719827592052777),(257,69823804956922690296709282),(260,6715317451105015078933),(261,136903559741526),(265,15090697708023262289940),(268,9261337508718981775522),(271,16711442534),(273,10939580516),(274,136904700723252),(281,14611532850166615474222),(282,68723436609558),(290,76171182140356039527866564),(294,15385147574503235821645),(295,3210116313280722427957),(299,8458012418422712550114701357514758),(308,1121476580557750356),(310,227799103071384261606796066828),(320,32038969464750270773895174),(331,459406195862585348),(332,8375677594009993519254),(335,136904701681871),(338,855785096552431766),(342,2892057),(354,1396149423549374486),(355,1491011),(357,954848891298807869),(358,1135033558257049641),(359,1130507421997170850),(360,153934379515921),(361,140754199961781),(365,1697925787183579189),(371,1387141674538803220),(375,563016480384786461),(376,307041168527758110209454997532),(378,8449626711987857039533),(379,1139514621251829917),(383,9335137986467725099094),(384,14906410425567597264951),(385,1153054011731583152),(386,138551150149788),(388,30239120154632),(395,32038858770779428822024222),(398,9445872511697429119150),(399,138555176222816),(404,80273342496835),(405,517285692445225854454041559842778042089488),(406,1139536064412590180),(407,32039670540121858879045636),(408,1121500773102297223),(409,887298196832829572),(410,896305396087570564),(411,950348591616016516),(412,124804368744580),(414,981900731069595794),(415,34087612104721),(416,1459221259950268420),(417,117659958779958),(422,15089999660526044921902),(423,609138741169542762024836415623),(424,127006881996969),(425,1026937276964839556),(429,1468229558850871302),(436,3210012724991399206932),(437,828762948898046100),(438,1035945575865442438),(440,123159665098806),(443,1139528367697264668),(449,15053020595190753755202),(451,923326993851793540),(452,9187519005576879849524),(453,932334193106534532),(454,9335065932723589333078),(455,1135039612551176399),(456,986377388634980484),(457,15090697706923750776840),(463,4132561619850535206916),(464,1135032458745421865),(470,1026937276494618756),(472,139104396042430),(475,3449113),(476,132506655138011),(480,139103590449315),(483,435579043897361968613270922093486078681105),(485,132505782591621),(487,33853944789822183766851600),(488,14352044305545041469484),(503,1139528367697477686),(508,3732411555169747862148260462657557),(511,126038965866607537734197269),(515,227806659927749087301724176396),(519,6247608626919592062976466960687140),(520,1080963426908545158),(523,1031445275242373267),(525,767597181818255693534821015602),(527,32988570238996),(536,37783101264017566827388988),(539,37783396452440847967248415),(541,299615645572473155090156757014),(542,186923084324884),(544,3911169158622877245493),(546,6198669009303070220328),(550,1711436585126076507),(556,5699636905115111165065330560524317),(559,117659019255848),(561,334876235092668781433752334249993162792980),(562,20605184100368234123130393486312914948),(564,1387177408398270484),(568,9335065932723857768561),(569,9335047914476721061916),(570,959370086870974611),(571,132506654916647),(577,1153060609606656188),(578,1135030266232471708),(579,1135030266232430748),(580,933444573017629185165880631327),(589,32039855021073394857164830),(593,77380587593317786634698909),(594,6937178365189227581691500316516373),(597,15436906723),(601,125909249327237),(603,1135039062928752761),(609,131956831748217),(612,138546787311701),(614,1026938370368790614),(615,123151745278007),(619,130857387475110),(620,77380587629366377950445736),(631,6936846558568128991572802887147526),(632,936862535100989575),(634,1878101112252096594),(635,544983389372465207),(636,1585335794821341201),(637,93701086158129575150149685),(638,1531274456545263635),(639,9187518973136522108981),(644,1878069770868924493),(647,13429734148748914294828),(652,127008962699303),(653,1153054009516753069),(654,16710983766),(656,8855391987228581044277),(658,11437936136655317950514),(659,1135039063399170220),(660,421967749342159459622661963987299036487684),(664,851228162020212744),(668,56826647007790112698964401252586676233),(671,963856090553565245),(672,136353737015392),(674,959367338091946117),(676,131956026753228),(678,126039040121980185595256892),(681,465557787297460590292807992229587713146884),(682,1139543212245295266),(684,1085494519158710445),(685,9298113844446847803421),(690,1878068121400131634),(691,544982288182992949),(713,1139543212245295261),(714,153935319130120),(719,4464562473632761446429),(721,123156577312808),(727,93091900287288364071419924),(729,3210116313280856645670),(732,123157516836918),(733,3121273),(734,391846156621488159),(737,1139543212379529378),(738,1824004582758588422),(740,138555176943740),(741,391846156621488148),(743,9076838540034977226887),(747,75566645344482791060209831),(748,1121500773102297238),(754,2031683),(757,1441321209106374676),(761,1751936540138848260),(762,1531292598621872157),(763,1769950940997263366),(764,12544348966810663755796),(765,34088081866772),(766,1130504672009945140),(767,1823994134176776196),(768,153935319212039),(769,9298280536465791590452),(771,15385147558008749203476),(772,9224227824150620070042),(773,1769972931565568044),(774,1535796199658586172),(775,3547445),(776,277330608654923736974124138512),(777,18791702550),(779,3763487110844574400551),(780,3318029),(781,1080990364876087324),(782,3481873),(783,3547409),(784,102770058275970783923052564),(785,2150175605558333572409563680178207),(788,170427993604127),(790,3514649),(791,3547417),(793,1585329197751574557),(794,3514653),(795,3547421),(796,138552828133500),(798,3219749),(799,3252517),(801,3350821),(802,3186983),(804,2150098843603716459575852614696964),(806,9076879066384309362729),(807,3547433),(808,63145226128563981892316692146670911564),(809,14942340130748496445506),(810,562997787881611286),(811,3252549),(813,1842030525603495980),(816,27917795388),(817,4612100396326377136148),(819,51177427936563469212387987540404125700),(820,1121523316177813670),(823,3547447),(824,1261122258027077703),(825,136353871233108),(826,12544348973407935283220),(832,3547457),(833,3252551),(834,3689691126247949647876),(835,5679337159514763458467752835358751),(836,3318085),(837,14906410425567597281333),(839,8449568166842706763911),(840,3318097),(842,80273342496875),(843,80273342496881),(844,14362534021),(845,1026900988382969956),(846,954843394345042004),(847,1134987379439861884),(848,139104396099799),(849,1085494519158972589),(852,129757741351049),(853,1153060609338491070),(855,1441220602986995729),(857,1139547059529613432),(859,414377900465373204),(861,153937466695687),(862,594280438199043157025853948038),(863,29017540404456435337969668),(864,132506655170765),(865,963850593599782998),(869,14361747479),(871,2891897),(872,819735405523927094),(874,1035908187637710950),(875,8782592875430738974736639282569257),(876,1080989267109142582),(877,1008886589873487968),(878,277331515939669825596911108140),(880,954848891298914397),(882,1080932088410931287),(883,3481969),(884,138548934582325),(886,227056332455986),(887,51177427936563469212387987541813526534),(888,1117012568181407864),(891,1080982120351064196),(892,6715317457704702353462),(896,7708107968795103873711117114556476),(899,270245118055989268),(900,9445818464106740195533),(904,1031448573777354885),(905,9297861653862831333392),(906,421967749342159459622661977496996930535428),(907,13909408032113662918716),(911,131949516382249),(914,126459139391609),(916,193528878342224),(917,508960090381336593),(919,117106042216535),(921,68010121097625910757654649),(922,114859317089171251877290004),(926,1026906485068455964),(929,1842030525804879918),(933,136905372786785),(934,1139537163924217958),(936,36573917189982056488558621),(939,80273342496798),(946,8449595191189451284628),(950,9445872508950931800237),(953,7140250064340820585500927364603924),(956,4990069518815260242032003168616598),(957,1697907642758242340),(958,9335083926778918805640),(959,6789226075725002719382),(960,14906410421715883859997),(964,1031445275242807444),(965,7932955736241568268423),(966,139104932700348),(967,1540298698364862486),(968,68727060791341),(970,9445561728687987327138),(971,767611684168060962188527058950),(972,68727597416477),(973,9298285049411402465470),(974,1892515),(975,16712081592),(977,14021056788617746849869),(979,8301998720048258031644),(982,1108018014988288207),(989,1261055727171174407),(993,855785096552194183),(994,8486515701484524347494),(995,140754468380851),(996,1031441426750275677),(997,1139533865389334624),(998,74357276762474696936931475),(1000,9298239993615932465205),(1001,69823915709459570602901666),(1002,1711436586065502237),(1006,21476401212),(1007,1396163716932083743),(1014,68727597301805),(1019,12818784304),(1021,7707625167042364404917342457880582),(1025,1080989267109290038),(1027,1135039062794535033),(1028,1080989269256773718),(1029,8523251547150365376678),(1030,1080989269122555988),(1032,1026938370905743446),(1034,1116972980930379896),(1042,74356280566225577106915463),(1050,9335169515514951745656),(1057,1010265462141191375150966825026),(1063,124809201172684),(1073,1711436585125765173),(1075,105016045478050),(1082,1080990366620917814),(1083,12545173132139743846429),(1084,9076653869361651949718),(1085,6936804533563372576901),(1086,114860497212369227316109380),(1088,1387155418501275701),(1089,3383639),(1090,3383607),(1091,279253416017051668),(1093,3416445),(1094,4612172460519632535612),(1095,1031448573240721544),(1097,153937466810388),(1098,123159597482080),(1099,1265559329550417942),(1100,1396149973036736534),(1102,13023761630398553096200),(1104,6936791021115222950025),(1105,1121528813870104673),(1106,1396146124611698710),(1107,139104932954332),(1108,126459139006505),(1109,12544348973408069525572),(1111,8120680496),(1113,139102583545977),(1114,3416405),(1115,1139543212245663940),(1116,9335034403677772824780),(1117,1116968032187777040),(1119,3514721),(1120,508960090381320209),(1121,279256165802983444),(1122,3449173),(1123,77380587498728999716487330),(1124,1261055728110870545),(1125,1035953273654157408),(1126,2629943),(1127,1445689568937787430),(1128,72846304058956846497579140),(1129,1697904891965546503),(1130,103366442377268),(1131,262470492037476332793191841836),(1132,139104396026052),(1133,9224457506631835812002),(1134,1139536614974202029),(1135,846777897163399315),(1136,959370087072440467),(1137,3088693),(1138,2531449),(1139,544965795038658580),(1140,855785096552530070),(1142,21476401329),(1143,3416373),(1144,9445872508949925167261),(1145,9224362942036186472595),(1146,8486159873128128094249),(1147,25692699239112873404039188),(1148,1071983718196240553),(1149,131956832239737),(1150,1265619802891370516),(1151,105015642783906),(1152,4464548965584940474423),(1153,3514709),(1154,16980582584),(1155,1153058410314768553),(1156,819740898182479925),(1157,968354193227153492),(1159,194069977014277),(1160,12819284141),(1161,435580041000900493733114465780996917133370),(1162,1139531666702352538),(1163,828762948696850582),(1164,15384967400829514850324),(1165,1819512527466643500),(1166,1040432680804884615),(1167,270245117116448776),(1168,85838345315539249942134796),(1169,7932928714644005372054),(1170,555403963680349886941672969790262272868396),(1171,45633423876103),(1172,9150553435095270719608),(1173,544983389372465174),(1174,14020088508101866258492),(1175,116554742816852),(1176,117661972045908),(1177,122113314174698170788184105),(1178,27649359932),(1179,175929444237329),(1180,1108009767845642418),(1181,125909249728676),(1183,1139537714687090857),(1184,175930249445405),(1185,1035913683047981077),(1186,1153060609338343586),(1187,1126030761008660642),(1188,1711498158918287452),(1189,9298240002969432588484),(1190,76171182140342292813521032),(1191,66497856896835771314626700),(1192,1139514621721690274),(1193,130857387704518),(1194,138000387637410),(1196,1387141674270367780),(1197,32040223973969267557703684),(1198,828762948898160788),(1199,139103590695117),(1200,9335160511064274591891),(1201,1396149973036736550),(1202,1878069772278399068),(1205,103374594950228148538884118),(1206,3514711),(1207,9445818447611515347106),(1208,762659319474357768217977749508),(1209,208924121587804),(1212,19948751938817560292696068),(1213,1387177410411552821),(1215,1031448573777313925),(1216,1153054011731607725),(1217,136903559659604),(1218,1842008535035191302),(1219,9150242661430939549736),(1220,563017030878871612),(1221,26297162157928486757777430),(1223,126459139006494),(1224,1711436586065731629),(1225,126459139350649),(1226,1135033565236396153),(1227,4612068857384486019092),(1228,114860497212360430753120276),(1229,1787965337157812228),(1230,127008761372879),(1233,68725651447861),(1235,153934379532305),(1236,132506655137968),(1237,4169356006814040449032),(1238,1531305793096949828),(1239,846777897297813668),(1240,18790662149),(1242,4612172441276031361046),(1243,1387155418165714980),(1244,8449437548707872874653),(1245,8120336392),(1247,6491064351630204812161234313224223),(1248,68725986992181),(1249,1783483730447679532),(1250,1711436586065690677),(1251,1261074419808641029),(1252,15790975927630359339028),(1253,14610298737421724516418),(1254,851279847053607069),(1255,9224480046622218576019),(1256,4464566959640202780692),(1257,1711436584052219964),(1259,141303955292272),(1260,153934379589637),(1261,693278461670276506360238907423),(1264,1080949679992774677),(1265,3394583760612337287176),(1266,828761849185280148),(1267,1387155418031472676),(1268,1121499673590669476),(1269,18858098736),(1270,1396163716931960863),(1271,1080963974247661609),(1272,126455112474654),(1273,153935184994309),(1274,609126650177158998776142250116),(1275,8276163990502839726534314276036674),(1276,127008962699430),(1278,138546787115063),(1279,117658147283078),(1282,391859901523484692),(1283,138546787393623),(1284,138552827412577),(1285,1035951067718484009),(1287,1080980465580146729),(1288,1396146124611698719),(1289,14020088513050473963612),(1290,76169374120719644240347284),(1291,279253416688271382),(1293,14647012041997536010244),(1294,1842034377115516977),(1296,175930249486384),(1297,1135006070466060309),(1298,132506520928461),(1300,9076626847213795401751),(1301,2150158270771006118231380328521732),(1302,846777897163235461),(1303,123314344747336099095494722),(1305,1035945576267300947),(1307,1022420481855627428),(1308,127008962322567),(1309,1022418282630906004),(1310,1153054011731746992),(1312,132506655170775),(1313,131956697145385),(1316,981897982156251301),(1317,132506655170695),(1318,9076626847213997645974),(1319,626473526762809314453939830934),(1321,9194905620),(1323,139104932520117),(1324,139103724904655),(1325,1117019159479066665),(1326,703177749932507118923143110676),(1328,1135033560404377661),(1329,11438134382452713906198),(1330,841883855432555732500256227348),(1331,846777897163571333),(1332,414377899525832712),(1333,1787965339640979460),(1334,123314603042287727034376258),(1337,175929444237353),(1339,170428463505427),(1340,136354743590953),(1341,1531277205727518788),(1342,950360688592978068),(1343,153937332396051),(1345,3394583749619435692052),(1346,136347495424055),(1347,66524144853014),(1348,1085491220019675281),(1349,238051851206697),(1351,1585329197751697485),(1352,14647975849154721423391),(1353,1585335794821406800),(1355,208915598762076),(1356,130857387704535),(1357,1711436584052031547),(1359,139104395911358),(1361,1711436584051941421),(1362,208915598639163),(1363,153937332477957),(1365,8120352776),(1366,1085494518890496176),(1367,130857387729111),(1368,132506655146199),(1369,1085476375001964680),(1370,108312969494662),(1371,175930249535519),(1374,1139533859148005463),(1375,1035951070872805472),(1376,563016477431971876),(1377,175925014814737),(1379,139104395952316),(1380,153937332576278),(1381,2271899778577775274351287710793772),(1382,132506655056040),(1383,125352446443561),(1384,132506655170726),(1385,1819512527466668073),(1388,68725651234847),(1389,9150553403207352852573),(1390,135255903985854),(1391,125350835830825),(1392,29058646076),(1394,34088887173140),(1396,1035920280856076328),(1397,1585329197751640141),(1399,9224480048822248685746),(1400,188022327394323),(1401,15503482966),(1403,1013431426018992285),(1404,176475307499528),(1405,3579051190356531208221),(1406,8412372896833289904169),(1407,8412471982622296277095),(1409,9297978721614351212598),(1410,959366236432547868),(1411,527425932573040667241065750621),(1412,4612194984565083021341),(1413,136900472733736),(1414,15385147558008749203492),(1415,279256165937201174),(1417,7859209291242790887558),(1418,1697925786243924021),(1422,139104396026044),(1423,66526963794000),(1425,64382089111547529435299997),(1426,9076766467048917590183),(1427,175925887459383),(1428,1116958681976848392),(1433,1396172513025081391),(1434,421967749342159459622661963987299036446724),(1435,131951194325124),(1437,175925887344657),(1438,175930249420817),(1439,117108928094311),(1440,1711498158918041660),(1441,1117019159478968361),(1442,3407993),(1443,2793593),(1445,2292174757820628414915714880815124),(1447,131956697530489),(1448,32040076400016677881266206),(1449,990912328840544404),(1452,995412629462950021),(1453,66498779337645340180627590),(1454,129757876101316),(1455,127008961830981),(1457,1139547611097522360),(1458,1121527164602982497),(1459,16980582590),(1460,1153054011597529264),(1461,8449437547608159789189),(1463,1711543788650594349),(1464,140754199961769),(1465,1540278906820018231),(1466,66526292500535),(1467,66526158282805),(1468,544968543817728020),(1469,8121065517),(1470,132506654916774),(1471,1040457421293019302),(1473,1387141674270367764),(1474,1040445876286398599),(1475,544986138151632964),(1476,175925551824927),(1477,8449559153044570308740),(1480,563016480385048643),(1482,127008962322565),(1484,120410953269398),(1485,3911169160271540838406),(1486,136904633532512),(1487,15503999183),(1488,140754267545831),(1489,175930249560117),(1490,3539065),(1491,188022327369750),(1492,140753663287486),(1493,1387155418165714973),(1494,139104396026076),(1495,563016477566214180),(1496,208915598770235),(1497,127008962683044),(1498,129757741752484),(1501,3568500366627193245553119526452629703219101700),(1502,1441214006856851487),(1503,1139543212245663908),(1505,186922681524277),(1506,106397868842561390946910224),(1507,1080963977402327094),(1510,8120352788),(1511,8120664112),(1512,77380144857966262831538351),(1513,462804790350093481308189430282135533568004),(1514,127008962543780),(1515,130857387614374),(1516,1135039063399170237),(1517,1711436585126035509),(1518,15680241429891399680048),(1519,1396163716931960851),(1522,114860497212376374477234253),(1523,1031424932129874068),(1526,15385147560759206117436),(1527,77380587633858430155210914),(1529,136351858475049),(1532,1022438075987951764),(1533,153937466613768),(1534,10134429716),(1536,1139547611097129129),(1537,252559716987521837668862312452),(1538,1035953270835585078),(1539,7896165820435117408342),(1540,121504155836496),(1541,382840057213919282),(1542,8412679160296561352741),(1543,1085498366040055973),(1544,19948751844240868136501252),(1547,1008926177124515936),(1548,1153060609002946765),(1551,9445872508951535943856),(1552,11363649242107862130708),(1553,139104395911375),(1554,968375087236694163),(1555,14610298741270619193410),(1558,8117526774614708363397),(1559,1396163717401862197),(1560,1108016365720846471),(1562,1261054628464869384),(1563,120960977182867),(1564,309519165997544756919495245870),(1565,299613528476531288644071596054),(1566,12684566576),(1568,421967749342159459622661977500297076244501),(1569,1697904892972613687),(1571,262463237744594295481530769412),(1572,6490680590218210865775342847918111),(1573,1026937271394033748),(1574,2292174755704676234238832587186222),(1575,153935319040019),(1576,1387177408666705956),(1577,1531292598890307652),(1578,12618969110134265028615),(1579,262474118076930293647676858374),(1580,10134429704),(1581,963856087936049173),(1583,208915598762037),(1584,11363649242107258052628),(1585,1787965338030366724),(1588,1387164214124453908),(1589,1751958533391613983),(1591,132506655170758),(1592,855784546461073558),(1593,119688268305299409180672066),(1594,1139543212245418148),(1595,1783483730783207455),(1596,6896266878942124191754822730432516),(1597,127008761110663),(1598,1711436585126035507),(1600,9298244489522602541158),(1601,1026920778719215657),(1602,1153058959735447742),(1603,2662693),(1605,98530332310453589293457414),(1608,32040076400015578034094110),(1609,1819512527802261548),(1610,132506655146182),(1611,981897982156128310),(1612,1135026966690889852),(1614,1153054010858930351),(1617,1085493417432424617),(1618,981897982156013608),(1620,114857250842117433194889269),(1621,1387176309222187044),(1623,1022421581367271574),(1630,153937466613780),(1634,14315123785353289572356),(1635,1031427681043259561),(1636,77380476935385088490266758),(1638,67706081564503874487107636),(1639,101166009729078),(1645,66528037232687),(1650,207263780757524),(1653,1842018981268070406),(1656,762659319474213650280250245124),(1657,1116978477548609557),(1658,136347495702615),(1659,136354475212887),(1661,1008892084881104917),(1662,136905304703072),(1664,9076883578784056729766),(1665,9150598491985956544632),(1669,770030744659466993303550083092),(1674,6789190041979778637960),(1675,125351037247575),(1676,262472607989702051718334824452),(1678,9335174029560946065580),(1681,139104932503721),(1682,6936804533563708219540),(1686,4612122914325990129684),(1687,76171182104325591295041700),(1688,55012803184930330922893340),(1692,9335137972723360481437),(1693,132506520756388),(1697,1117024664419237929),(1699,1139540463332327612),(1701,96723142196017547772608572),(1702,126033652911562739270451205),(1703,135805055565988),(1705,1035927981732978822),(1708,2535563671855448907461402672087084),(1709,1585329197751697425),(1711,46732935602207),(1712,131948912320599),(1716,136904499298400),(1717,136901412257846),(1718,262474421489161483201370275844),(1721,175929444253713),(1734,1950091627557322772),(1735,132506654990502),(1738,125909249466501),(1743,1080989269927862368),(1744,8523413677835724071074),(1755,127008962437295),(1757,1153054008040325282),(1759,1391748632353103892),(1760,1035951067181613097),(1763,1035953266204901417),(1766,1261131047409213460),(1767,262463237855265752722788368388),(1768,1117024657037123625),(1769,1116985074618605671),(1770,1139545961830031567),(1774,3394592769464886288404)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2752600 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6043d7882300bd 0x3bc0008225098e 0x40e78433001a 0x60634087dc80bf) (w 0xf341ba8d150e35 0x2734446818f06a2 0x9662a180a505ae 0x1d6c05783131505)) (q (w 0xd9426b821b1a4a 0x237c59b8195123a 0x114c281825910f6 0x34216881b105e) (w 0x17c21982b70002 0x8942a185ad0c06 0x2314532421b807a 0x1c2c1e483c50c5e))) (q (q (w 0x140c2db888d0e1e 0x20bc39c853f017a 0x10b4370881b1066 0x8942d686030436) (w 0x86e02f84330002 0x8e4175809d1281 0x10b440d87390f62 0x12b421982250dc2)) (q (w 0x402f821b0712 0x1804553832e813b 0x19ec44583b70ca2 0x194c64983250cf2) (w 0x1b3212cc28d058e 0x2bac1e4850517ba 0x2bac624849a865f 0x22d434086c90472)))) (q (q (q (w 0x89414682c70d62 0x1ec428e8001001a 0xd2e02f821b085a 0x8e43c8832f04b1) (w 0x89421687b10696 0x2d9429584ad001a 0x1474000821b0712 0x10b43d8425980be)) (q (w 0xcbc300800c865f 0xd2e313805f0436 0x19d405a80c117a5 0x24cc62785fe86a3) (w 0x79a1fdc28d058e 0xba223c2c10a7a 0x186403c83fb00c6 0x5441c08d5b1266))) (q (q (w 0x5b422389330b8a 0x141c5ae84bf0676 0x240c38681e10a02 0x1b241a583510d5a) (w 0xa3416386790c4e 0x8942a180a5007a 0x2d9425484ad001a 0x27408f80010712)) (q (w 0x17c10d832f0a3a 0xbe12c83e90702 0x222c53d8b5f03c1 0x412c802f116a) (w 0xbe02f821b0712 0x246c4998311119d 0x1e614682c70c92 0x79c110836f0cd1))))) (q (q (q (q (w 0x249c2e280790582 0x10242b183eb0182 0x12fc19d816d0802 0xb1c280850716ba) (w 0x150c052803d051a 0x14745b284a9001a 0x86c1c488b5065e 0x1e6000822500be)) (q (w 0x5141d7894f0d2d 0xbd40f3803b02e2 0x1a145ea8b5d1296 0x2d4060833b0a7a) (w 0x157c33a8401015e 0x153416b80790b62 0x29401e88b51116 0x12b411285ad0a86))) (q (q (w 0x86c1c48b650952 0xdfc04e800100be 0x1b245494079805e 0x89401783c500f2) (w 0x10b440d402f8002 0x114c01740798866 0xbe000805f00f2 0xbc1fe85dd0b91)) (q (w 0x152412f80a880bf 0xa7c29e88c703ce 0x12a45b288dd12be 0xe402f81a70712) (w 0x401e83fd0b92 0xbc1128543014a 0x12442198758805f 0x601780790002)))) (q (q (q (w 0x1522017c4330b91 0xb8c3c6837708de 0x25141858c0b05ae 0x4129857f16ce) (w 0x1774263821f001a 0x244468e405f8a76 0x1aac1858c0b05ae 0xa342bf805f16ca)) (q (w 0x1774000800d04a6 0x1e4219842d0a86 0x17e000826b0352 0x2fbc4b783730285) (w 0x1d6a04ec5a1158e 0x10b404e84491506 0x2d8c45182b90616 0xa342bf805f02de))) (q (q (w 0x6a403c80c3001a 0x131c10f800104d6 0x6a4105405f8bba 0x17c216800104d6) (w 0x27622a877280bf 0x2a6237847f0a91 0x15220a1c2d91185 0x1f320b7c46b08f2)) (q (w 0x270440d417184ce 0x431c84ff034f 0x10462b420b80be 0x22640848c210422) (w 0x1ae4337862f0c1e 0x10744c582ed05be 0x3bc06183e7049e 0x20b4420883d103a)))))) (q (q (q (q (q (w 0x69c416421b84a6 0x197c442841a834f 0x87e129824f1102 0x23dc201839d09dd) (w 0xf9c07c843d1082 0x221406182531382 0x1994481865f1106 0x2b7c41640f9936e)) (q (w 0x10d400684c701f2 0x12b402f802f085a 0x283a112c00102ae 0x10d4219881d0e96) (w 0xb941b44225844a 0x185c1ad868d0bee 0xb1c263841d076a 0x402f802f051a))) (q (q (w 0x315a12cc00d01de 0x9cc5c1815b05be 0x1e5c10886470bee 0x1ae4337860f185e) (w 0xa3416384c704b2 0x402f802f04a6 0x56e00680ef044a 0x27040e7c1cf0f5d)) (q (w 0x10cc21a84c70436 0x402f802f085a 0x86e0068225095a 0x9640ad84f50d69) (w 0x34146821b008a 0x116112800104d6 0x10cc0adc435034d 0x402f802f085a)))) (q (q (q (w 0x42422e853884b3 0x30c201843d09ea 0x22d4077826b051a 0x73e0e7881c8213) (w 0x19b4316896d0212 0x86c02282930cd6 0x94c263825901de 0x10cc21a800d0002)) (q (w 0x116112805f005e 0x11412c83e7039d 0x1162198435044a 0x10d440e820b0f5d) (w 0x87a084c42d0866 0x270441e84a905ca 0x10d4006857f0212 0x114000805f005e))) (q (q (w 0xcec231410984b2 0x210441e8bd50952 0x30c07c89c102a2 0x34000857f098e) (w 0x11402f802f086a 0x2072000c2590212 0x421a800d925e 0x356a000c2590866)) (q (w 0x1fa2017c2d1055a 0xadc01e40458db2 0x3e626d881e80bf 0x272a084c30d07a1) (w 0x29fc24986111436 0x2f944d88a93091a 0x1bf431780e70216 0x22fc37a888b116a))))) (q (q (q (q (w 0xf20e7c5910df6 0x12bc328420b960e 0x222c45a824d0b62 0x154c149421b87ce) (w 0x24ac015821b0ac2 0x114c455814701e6 0x1bd445a86fd0cde 0x3ce2c886f31106)) (q (w 0x74a10dca670079 0x1eba0e9c183030a 0x30c532421f8006 0x9360278700844b) (w 0x10d4217821f0f7d 0x9661898436843f 0x174a06ac0d50079 0x198a133c53717a2))) (q (q (w 0x176401e427385ca 0xade1e48430853f 0x117a130c2610079 0x27c41142b9885a) (w 0x2ec2f542ed90d2 0x27140f58caa85eb 0xcbe1708b7b064e 0xd2e0e2827f0391)) (q (w 0x3ac07080210bfd 0xc04083810d0256 0xc06340862f0c6e 0xd46358870f1331) (w 0x8bc1648133062d 0xc044a08321020e 0x4a431786810f22 0x4aa099c2eb0c6e)))) (q (q (q (w 0xb2623083510c6e 0xf217cc2f90079 0xa0c01e416182c2 0xa1e143803c8507) (w 0xf2180c8790079 0xacc01e4285850a 0xa26144803c8567 0x36a145c28b0079)) (q (w 0x34401e40db84d6 0x32e065803c81a3 0xf2067c0cf0079 0x9fc01e40d781ae) (w 0x59e0b3803c84ff 0xf21adc8a10079 0x97401e42b18562 0x9e613c803c84bb))) (q (q (w 0xf213dc27b0079 0xbcc01e425f84be 0x5a60b4803c85e7 0xafa0b6c16d0079) (w 0x9ac15d42bf84d6 0x5ce13581728577 0xc120bbc26b02ed 0x9f401e430584d6)) (q (w 0xbf617e803c84fb 0xf217dc2fb0079 0x26bc01e4369920e 0xe064f4803c86ff) (w 0x2aa1c4c9cd0079 0xb4c01e40ab84d6 0xf46516803c85a7 0xf21f4c9e50079))))))) (q (q (q (q (q (q (w 0x254401e43fb942a 0x10c6526803c8837 0xf221bca370079 0x2c8c01e443d9476) (w 0x118e582803c888f 0xf2198c3310079 0x2dac01e446b9372 0x129e2c9803c88f3)) (q (w 0xf2277c26b1715 0x257401e44f597ce 0x14165ad803c89ff 0xf2283cb130079) (w 0x30b401e452b8a8a 0x14fe527803c8a73 0xf22a2c7c70079 0x34c401e454d998e))) (q (q (w 0x15fe46f803c8aa7 0xf22c9c77d0079 0x365401e459b9a46 0x6a613581a88b4b) (w 0xf22aac5550079 0x7401e45ab94ae 0x4b6135812c803b 0x288a2e4c8e10079)) (q (w 0xdac01e426b84d6 0x176635e803c86d7 0xf2208c4110079 0xdc01e41db83b6) (w 0x17de491803c806f 0xf2301ca7d0079 0x11c01e447588ea 0xfe61fc803c808f)))) (q (q (q (w 0xf22acc5590079 0x158c4f3403d8696 0xd2e0138025080a 0x2082302c1310b21) (w 0x12ca30cc8290002 0x353413b44b38952 0x1bf430786f5018e 0x191e05e8bcc8c63)) (q (w 0x1946236847b0a91 0x135a08ec0c90239 0x23e42b785750bae 0xd9e1b3899d0a76) (w 0x175e30c80391061 0x371a32cc2d70511 0xc543b444e989d2 0x97c17982888cc7))) (q (q (w 0x19a646686288ccb 0xd32342c43d0981 0x115c15b434d85ba 0x138c01b885c856f) (w 0x23bc44581de8d1b 0x1a4e26d886c83bf 0x2cec649469790a6 0xc4400485ff0502)) (q (w 0x1bf43408c4315e2 0x1742140c6f31106 0x1d62355c5850b4e 0xe426446ad84b2) (w 0x1ad601b8ade8993 0x188235ec7a70e8d 0xa4a310c8ef116a 0x5ca07ac17d01ea))))) (q (q (q (q (w 0x11cc41d46c7840a 0x143a239c2e505c6 0x16d44e283a38746 0x5a4262450f85ca) (w 0x1bae26f882e8db3 0x331237fc4e3106d 0x2b844ac81098212 0x2fb2063c0c70c1e)) (q (w 0x114c13982e507fe 0x1c06276883687ff 0x314443181570745 0x222c37e860f039a) (w 0xbbc41d41cd8dea 0x239c3f943a38e72 0xe14360836c8e07 0xcdc1e9868e870b))) (q (q (w 0x6dc1f9833d09de 0x13943d844ef868e 0x1d92382c8310d1f 0x18140de470b81aa) (w 0xd1c1f88789015e 0x18161e18b1f0892 0x213c49d86c70979 0xf641a386050796)) (q (w 0xcdc105460587a6 0xf2c00b801b1932 0x26ea105c3d307b2 0x6f21e5c72d00ca) (w 0x35438983cb08b6 0x18141058b53015e 0xd1c0db8b1f0892 0x1d32105c3e10786)))) (q (q (q (w 0x1094105809f0d1e 0x1f22105c37318de 0xb9439a8b0d015e 0x1bf437a860f0797) (w 0x5a40a883470b22 0xd1c1e546058416 0x16ee2dd86048797 0x116c39c88930e61)) (q (w 0x1e2405780d50942 0x18161588729084a 0x30243c480af0e69 0x183c44588bf0c0a) (w 0x1bf437a86fb0c5e 0x13142a881cb0b22 0x82c1bd83c30b76 0x238c20745bb868e))) (q (q (w 0x1b6425e81510b22 0x28241a3851118ea 0x82c1e184a10892 0x82e36784250b76) (w 0x103e1f983f10679 0x2ec3c4846d0e75 0xd1c098c131015e 0x1f2c4248591182e)) (q (w 0xf641e9840f0416 0xa022ddc42f084a 0x2aac4d888d30d7e 0x27b45ef80ef1126) (w 0x71415881790fca 0x5a436c85510396 0x1bf4337862f0b76 0xdec1a383fd0b22)))))) (q (q (q (q (q (w 0xf8438e88410ffa 0x109460b8439105a 0xf641e9840f0416 0x1a043574281885e) (w 0x1cea1bdc5910dfa 0x305c1bd84398e16 0x1f2c42483e10e3a 0x103c10587b3084a)) (q (w 0x4c421783d907a6 0x212460b83470b22 0x103c10584250f96 0xa0421783d907a6) (w 0x212409885908417 0x10bc1a384250f96 0xf411489408263 0x1b6c035837d00ae))) (q (q (w 0xd1c3c48539019e 0x19642db403d885e 0x222c01e8449082a 0x164437e86f50d02) (w 0x10943e588490416 0xd1c36c8501085e 0x4c40b4893b0aee 0xf621781310872)) (q (w 0x333402bc2590eb9 0x21043fe84ad01aa 0x10bc21287cb1092 0xa0603584f08263) (w 0x14e4067837b8716 0x305c09884870f12 0xd1c0db81691a76 0x10bc21287cb0416)))) (q (q (q (w 0x167c39d4131807a 0x10bc212882d095a 0x3341c543d38346 0xa040db83d301a6) (w 0x16421e9c3470416 0x1e2421cc449162a 0x131460b850107a6 0x1f2c42483471a76)) (q (w 0x10bc098803d084a 0x183c44583ca807b 0xf2e2c886fd0dea 0x4c421287cb1092) (w 0xf601e8151085e 0x5a2098c1510795 0x24ec512871109de 0xf601e857507e2))) (q (q (w 0x289419e87ad1415 0x15ac2ba83f307e2 0xcf6217803d0f66 0x10943e581311091) (w 0x2afa098c33d085e 0x10bc01e81311766 0x12c02482ae8263 0x289460b433d86fa)) (q (w 0x20921e9c56f0b4e 0xdc55f405580aa 0x121e098842f007a 0x2aaa278c35d1415) (w 0xd1c278837d00b6 0x3bc01e87b30416 0x109441684870fca 0x9842bd4487885e))))) (q (q (q (q (w 0x31bc2d2840f066a 0x2afc25486c11496 0x10bc0db848707a6 0x1312098c131007a) (w 0x2afa1e9c51502da 0x10bc01e81310b06 0xb140fb8648807b 0x309c22b85b50b62)) (q (w 0xd54578878f1336 0xb1c02d806306fa 0x1bf433780ef051a 0x1bcc44186f51116) (w 0x19c45b9413182fa 0x220c07782930ac6 0x1d3c0988aaa82fb 0x18bc0be80ef0922))) (q (q (w 0x164437986fd0cde 0x215c0bf87b88263 0x19bc317817d0262 0x6f42c886fd0de6) (w 0x27c01e820b068e 0x19bc317817c8263 0x2b4437e86f302f2 0x82c1a381310b22)) (q (w 0x5f61a388d88263 0x1d6a0dec56915b9 0x5f441d81f784b2 0x1094098817d9066) (w 0x5a2098c28d058e 0x5f2162c151175e 0x5f614682c7084a 0x121e02d80ef1555)))) (q (q (q (w 0x5f2278c5350379 0x153c6644487890e 0x684243837d038a 0x82c212828109e2) (w 0x15bc2b48131051a 0x6861a384c50952 0xa0601e849102f9 0x11b42db82eb0e4d)) (q (w 0x222c3098bf90892 0x164437e86f50c5e 0x213c36582810ed6 0x34ec26285010342) (w 0xd1c212817d013e 0x217c17087148343 0x9bc4b982c3058a 0x19bc307888b1132))) (q (q (w 0x2cc05f86fd0dea 0xa3416388e70b22 0x5a412981510952 0x2bc5fc844901de) (w 0x6840a8816911ce 0x5f404f8131068e 0xa061f884ee8343 0xb1442f82e11669)) (q (w 0x2b443c4844912e6 0x9bc10882c302f2 0x183c4458c2f114a 0x2bc05980bf0cde) (w 0x164447386fd0dea 0x54404f828d058e 0x24ec0b4828104a6 0x68451281310e22)))))))) (q (q (q (q (q (q (q (w 0x1822098c17d01de 0x11b422188db060a 0x13120bec8ff0b4e 0x2de20d0c88b1682) (w 0x11f40a8847318b6 0x10941a38c75013e 0xb0e1e587f28423 0x6ce0d981bb054d)) (q (w 0xecc308805d1a31 0x38c58f810b1362 0xe5423d83a30916 0x155c06e8535109e) (w 0x23fc0be81b30532 0x18bc44589730586 0x5442c886fd0dea 0x12f426285690aee))) (q (q (w 0x82c2128543036e 0x328c20584490262 0xf410885e5068e 0x16c450440e38866) (w 0x32620d9c4490b32 0x11b437441bb8796 0x944137837b0376 0x12e40db89cf0af6)) (q (w 0x222c0d986fd0c1e 0x54416185910dea 0x144c0b581310816 0xf410880e30a02) (w 0x161c1a384250416 0x84420581310586 0x14d44a341b382a2 0x32a42b7817d109e)))) (q (q (q (w 0x6cc37a893b1116 0x38c28085130b22 0xd1c0db8ca30422 0x2822071c4490262) (w 0x131428084250872 0x6ce01e834718ea 0xafc2b986990551 0x5f400883bd0bb6)) (q (w 0xdf41c288ff0b0e 0x6dc0b9800b0066 0x10cc1058425068e 0x67a0bec0e30366) (w 0x15dc0cfc5cd057e 0x303c25e855d0ad2 0x754351851503f6 0x10cc105834702fa))) (q (q (w 0x1c120bec0e30366 0x5f4288809f16ba 0x38e0718425068e 0x38c3f1809f0585) (w 0x4c421281b302a2 0xdc38240e38816 0x5f424889f082fb 0x105427a8425006e)) (q (w 0xd0a071c03d01c6 0x4c4071817d884a 0x4c40be40e3807a 0x67c2ae403d807a) (w 0x13142bb81fb181e 0x328c3518515097a 0x82c219834703aa 0xcf2098c03d0b0e))))) (q (q (q (q (w 0x1441be405580aa 0x90c0c5806b044e 0x24ec0f381730a6e 0xd1c02a857704c6) (w 0x4c447f85870416 0xaba028c03d036e 0x6fc0da837d0146 0x82c1a381730ef2)) (q (w 0x6dc09888ff0b0e 0x10940288101007a 0x5f6278836c8147 0x5f41be81b9057d) (w 0x24ec2bb8caf055e 0xd1c02881010146 0x161c1058433084a 0xf40db813111fe))) (q (q (w 0x24ec0be837c80a3 0x14400580350062 0x23fc1058425068e 0x14601e81b70262) (w 0x4c402884a90fa5 0x146206803d036e 0xcc1be83bd128d 0x15c420782810a2a)) (q (w 0x1e2449d84bd144a 0xd1c0db805117f2 0x14601e80e30416 0xcdc02ac8ff00a9) (w 0x1e242d2856b07e6 0x38c10581b717f2 0x14412e834707a6 0x2ff418040a3807a)))) (q (q (q (w 0x6dc13f88ff0b0e 0x28c057834707a6 0xce2071c03d00a2 0x38c6a7893b00aa) (w 0x97405180cf01ae 0x82c01e805107a6 0x33da01ec347036e 0x10cc41c8051885e)) (q (w 0x205201ec03d084a 0x15627a852b019e 0x1094051ccf51071 0x2172071c42f108e) (w 0x4c60bc817f15a2 0x21b400984e3130d 0xb944d5876882fb 0x67c46088ba833f))) (q (q (w 0x112423e887105ca 0x5f440a419f80b6 0x67c20b8bf901a6 0x10942178839108e) (w 0x217401e886d068e 0x11f44a5417d8952 0x68c4c3841708f6 0x12f4019820502e6)) (q (w 0xf41a3817d1276 0x1b645ec835a8067 0x21746e9803d068e 0x11f44a5817d8952) (w 0xd1c20b826108f6 0xcc06a803d10da 0x252c2bb817c833f 0x21b41a3847b08fa)))))) (q (q (q (q (q (w 0x5f601980d5007a 0x12c4c384d514b5 0x1e242ec85a50ad6 0xdd40cf817d17f2) (w 0x3544368347036e 0x22ea019c03d0066 0x19fc1718a73126e 0x16c05d810d0c5a)) (q (w 0xf443680330e8e 0x11d429887f08097 0x5a402a823d130e 0x1efc45d806b00e2) (w 0x15602d803d10da 0xb4404881231ab5 0x19fc1db861d117e 0xf3411c867b0cfa))) (q (q (w 0x48444e8d5a8247 0x242090c3cd024a 0xbc31581270c3a 0x48c49b8121021a) (w 0x3462048c239079a 0x1a3415e41218c66 0x482091c1a30b92 0xedc45f89d90d76)) (q (w 0xb5c539867b0cfe 0x1a440a80990246 0x154048872300de 0x1d1c02d88651026) (w 0x12c01e886d0066 0x12e21288388067 0x1efa019c5410066 0x5a435c82d71516)))) (q (q (q (w 0x10343018b73050a 0x1d1a02ac57907ca 0x2bc06a810708b2 0x3bc24780550f12) (w 0xf443688651026 0x10bc42384251072 0x9742c389f480ab 0x4c00580550fe2)) (q (w 0x176202ac355036e 0x141c2828bf907e6 0xf41a381b700aa 0x106c0cc8a5a80ab) (w 0x6dc447894b0a92 0xf44368033068e 0xa140b488150f7e 0xfc4206860303b6))) (q (q (w 0x15ac2bc857507e6 0xe9c4a6406980aa 0xf41a386d90b26 0x160c1a7895280df) (w 0x12a45d9888f04f6 0x1bc3df8dd110ba 0x1e24067881506fa 0xf41a380690a72)) (q (w 0x91202ac0550066 0x12a45cf84bd02de 0x1541a384e310ba 0x2532034c03d10da) (w 0x1efc36c8593075e 0xf41a3805500d2 0x105414440558066 0x1be1d78bd900d3))))) (q (q (q (q (w 0x1bc034c5bf00d1 0x5a436c893b0aee 0x1d1a037c03d068e 0x2f6414480d51612) (w 0xf4436806910e2 0x140403787bf0892 0x192c0c44069875e 0x23240d8854b042a)) (q (w 0x1b9c04784e30172 0xbc317864f0c3e 0x1b4c36680650476 0xf0c1ea84a10e46) (w 0x204c01d835f06fa 0x1bc09187be805f 0xbc2ec803d10da 0x20d423e88390e8e))) (q (q (w 0x9f425c8527084a 0x6dc034815102da 0xcc01e886d068e 0x10bc423844900aa) (w 0xebc280806f0f7e 0x15dc13c893a805f 0x12f42548a5a80d3 0x21b41a38069005e)) (q (w 0x1bc3df8055007a 0x1fc40778b4a805f 0x374a034c8651026 0x2ecc42e80690562) (w 0x2bc06a827f0e8e 0x21b4212883900aa 0xf46a14055807a 0xeec20740698f7e)))) (q (q (q (w 0xd94618837d111e 0xf41a381b70bb2 0x24ea037c3f30ad6 0x2fe4037806902d2) (w 0xcc1a380550f12 0x2612017c541005e 0x2ea2019c2130d76 0x5b414440558bce)) (q (w 0x1be21785a280d3 0x1be03784250f61 0x23e3df82b91615 0x2d12048c5e909b1) (w 0xa8449c409987fe 0x12a41fa842300a6 0x4861b089f90b12 0x12a44af899d1949))) (q (q (w 0xfe433a41218242 0x1bd42bc83e5116a 0x14c15e85910846 0x1f042298445006e) (w 0x10a411087b30242 0x1dbc55789f906c2 0x43df85890952 0x2492029c06f0f5e)) (q (w 0x16bc3bd41218766 0x48e37e860f0186 0x130a092c4930e9d 0x22fc54987c1175a) (w 0x1bc3d785910df6 0x1ecc21687bf00a6 0x74462441278852 0x1ef45d687c082db))))))) (q (q (q (q (q (q (w 0x18420b7c3c90f46 0x318c555805d09c2 0x272c53280c119d6 0x22d437e862f0706) (w 0x5bc02ec5910dea 0x1d3c2468127093e 0x10a43d987ab0f72 0x164437a888b116a)) (q (w 0x10b43df806f0f5e 0x1eca029c0530f6e 0x14e0298429024a 0x14c3d880030b45) (w 0x14e047806f0f5e 0x256a047c13306a1 0x100420183970182 0x10241cb8a64824b))) (q (q (w 0x4ce15c87be824f 0x1cb417186211689 0x5be03787af0126 0x2bac31788b514c9) (w 0x16443de86fd0dea 0xecc049816f0aaa 0x1ebc224876f0f72 0x1bc24e8053090a)) (q (w 0x14c22486cf0942 0x2e2404689788127 0x3043a785950c52 0x1ee41d98127016a) (w 0x1a0402984490f56 0x22d437e862f0cde 0x1ebc3d485910dea 0x14c22484a100de)))) (q (q (q (w 0x5be2c886fb117e 0x5f61d982e50499 0x308c3de8aeb0449 0x1f04237847f194a) (w 0xecc3d587b902fa 0x22d437e862f0d02 0x12842c886f51116 0x24c02984490d9e)) (q (w 0x172049c06f0f5e 0x6663a78189891a 0x1ee42aa87bd15d6 0x12841d987ab0ede) (w 0x1bc3d780530892 0x6620cfc0370f6e 0x14c22487ab0f72 0x1edc1d9806f0f5e))) (q (q (w 0x26b41444199806e 0x1f045f281988363 0x22d44458093033e 0x1b3c25085910dea) (w 0x1bc3d780530892 0x14e099845f02de 0x1be029821f0f65 0x1ecc03784290f61)) (q (w 0x12d4586405380a6 0x114c1728bdb17da 0x99c17b406f9116 0x24e1ec851711e2) (w 0x1c92099c00115d1 0x14c21687bf159a 0x2d3c09987be82df 0x5bc3de80530f6a))))) (q (q (q (q (w 0x236046832680a7 0x4ce029821f0f61 0x1324077848f01e5 0x1ec409985a281e7) (w 0x2f46ee405380a6 0x4ce264846107ce 0x1d6a0b7c46708e1 0x288443741999abe)) (q (w 0x6ce2a68052833f 0x17ca0dcc42118e1 0x1e5a0ddc0e101d6 0x6ec4528c350082) (w 0x1064b8863b0c8a 0x258a0dfcb030fc1 0x156c3a441d593fa 0x1be43f041fb8dc2))) (q (q (w 0x18bc30780408417 0x1062c886fd0cde 0x16442af89650de9 0x222c43e4211970e) (w 0x4cc39d4213916a 0x1f8400187e2842b 0x94c020421f8fca 0x437f88308083)) (q (w 0xb5c58e86ea8443 0x1e2112c0011062 0x6bc48f42278186 0x89413b88ef0cf2) (w 0x6b453441af844e 0x112419d84131036 0x30342888091098a 0x68c11381af02a2)))) (q (q (q (w 0x2b7c3c385548123 0x2460488435105a 0x30040ccc1990fc5 0x10cc40d809100a6) (w 0x24604880530b36 0x8820d6c6210cf1 0x206a048c0530122 0x10cc2cd8b710332)) (q (w 0xa7a048c5dd0122 0x1c1a0ccc3310202 0x1c5c2c841af8186 0x3fe2f680fe8443) (w 0x222c37e8681021d 0x43e37d88bf0dea 0xa120e5c1cb00a5 0x5a402942258aee))) (q (q (w 0x89e12f82d482d3 0xa1211dc8ab0991 0x71c02942458ae6 0xc441868c46838f) (w 0xd540bc896a849b 0x94607784d109a6 0x310c14a835508ed 0x3bc12881bd0616)) (q (w 0x1bf433785830a5e 0xc0a128c6f31106 0x2f5a13cc5d311da 0x83c333427b8a66) (w 0x1a04307832105ea 0x2f345e786fd007e 0x2ec17185911376 0x9fe000883084fb)))))) (q (q (q (q (q (w 0x1c6c39180030e31 0x1d8401b875e8503 0xa7e27187608533 0xaa636a84dd0d35) (w 0x20ac10f882304b1 0x5c436842b9858e 0x28e44af8b9f1b42 0x2f1c2c184a9127e)) (q (w 0xaf63bb88751006 0xaf215fc5a10905 0x21d44018bc7172a 0x1f8c04f83ee857b) (w 0xb1617086228587 0xb4623f846f192d 0x264a17ac4350f41 0x140425f42f795e6))) (q (q (w 0x1a7400182f48607 0xccc21486c3085e 0xda426f805285eb 0x15f4453869f1382) (w 0x436a82f50db6 0x2cdc34e869b0bc6 0xc161a983ab0752 0xc1440a82f70665)) (q (w 0xcec5a3823a867b 0x205434e82f50db6 0x1e82182c33d060a 0x1e744c9833d8866) (w 0x84a182c333060a 0x164422986f50606 0x1b6c19d8b3f0d3a 0x2ad45df869f05ea)))) (q (q (q (w 0x12b41118b370672 0x1b5a111c333060a 0x1c3436880531762 0x1ac448182b300be) (w 0x10b4361823b1382 0xcec19486950d3a 0x2efc34f82f50db6 0x12fc2808b370f3e)) (q (w 0xc1419982230f42 0xccc0db8ab50672 0xf0457f41b7860a 0x22cc19e4223836e) (w 0xc0e17b881485eb 0x106411187930002 0x88e0db83c105ea 0x1a742648af311e9))) (q (q (w 0xf0434d80530446 0xc0a111c69f036e 0x10640db83c1085a 0x15f418e42f58d3e) (w 0x30042f481e303ba 0x88c17a88b30f42 0x1bc20eec69f166e 0xe2c1c8809f0866)) (q (w 0x78e34f81dd070e 0x78e0f184250d85 0x1a6c55884dd0da9 0x205419c81b7116e) (w 0x78c45c8b37085a 0x7741c583870722 0x357c3ab41dd8d3e 0x88e26482ec83c7))))) (q (q (q (q (w 0x1322023c463008d 0x1d342eb42ed8bea 0xc0e2b68b2485eb 0x1322064c5850191) (w 0x2bdc0a54197832e 0xc162f38dba8297 0x1e6a18ec4f30db9 0x6dc00e43338002)) (q (w 0x7c60f884c8803b 0x132219ec4f31595 0xb940ef434f8caa 0xd4e06186b683bf) (w 0xd2a1adc0030949 0x333c3bf434b8182 0x9121afc25d051a 0xb3e2b983e9059e))) (q (q (w 0x14a123c24700a5 0x584029416382c6 0xad615a805282c3 0x14a125c24b00a5) (w 0x90402942438486 0x1ce03980528483 0x14a036c06d00a5 0x59c029406b80d6)) (q (w 0xac6158805282cf 0x14a0c5c18b00a5 0x63c029418d831a 0x6560ca8052831f) (w 0x14a0c9c19300a5 0x5ac029416582ca 0x1c6038805282d7 0x14a0dac1b500a5)))) (q (q (q (w 0x17c02941918322 0x70e0e1805280bf 0x14a0e0c1c100a5 0x71402941c98392) (w 0x6760d1819c80a7 0x2720b9c1a302e5 0x30ec190409d817a 0x5a426040bd915e)) (q (w 0x130410281728347 0x13940d14173897a 0x31bc36a85910912 0xf4214869d182e) (w 0x6dc19c86950eae 0xe1c19a81dd166e 0x20520e2c38b0722 0x2a4a0e2c1c5085a))) (q (q (w 0x316421143698d9e 0x16c2c28335066e 0x305c58f83c306fa 0xe1c1c583910852) (w 0x242a19bc1b7066a 0x10a460b833708a6 0xe2c1c8838703ba 0x16442b082da866f)) (q (w 0x325415442db9582 0xcd419c8b37007a 0x672154c8150292 0x5cc57e419d843a) (w 0x7140a484c082e7 0xcda10ec339036e 0x134217bc41905ee 0x2cdc297879d066a))))))))) (q (q (q (q (q (q (q (q (w 0x87417b43358672 0xdb64e081dc866f 0x20541b6842b0db5 0x109c34e4337866e) (w 0x130417b436d866e 0x1a7419c81b70552 0xcde1b68815066e 0x266c56981cd0465)) (q (w 0x1b8c37780b30bfe 0xb9401986bb13e6 0x1bf4307862f0d02 0xcd2019c6f51116) (w 0x137436a81cd8b06 0xaa426083358d36 0xce40db8433102a 0xaa40f1869c8553))) (q (q (w 0x160415a859683c7 0x17bc0f186d1056b 0x2cdc0ee89c10db6 0x65a0f1c2a90d3a) (w 0x1b0c00186db168e 0x65e154869d066e 0x40f181730da9 0xce40db8197102a)) (q (w 0x5cc159879e82e7 0xe5c6b64197966e 0x1b4c11d8b731526 0x2d406086b10d72) (w 0xf9c11a8d2d0dae 0x17c0f1c0ef0916 0x1b6c0cb86d10f3e 0x77434a8329086a)))) (q (q (q (w 0x436a8173166e 0x1e7a0cbc81504d2 0x5cc59b823b80be 0x8743614269902a) (w 0x1b541348afd032e 0xbda0cbc8150002 0xce40b9821d8346 0x43a134c197036e)) (q (w 0xecc37a888b009e 0x13e37d88bf0942 0x9a435a84e50da9 0x10a436d81730832) (w 0x163c5f9410f832e 0x126a087c197021e 0x43c10e4269889a 0x65c0b98339036e))) (q (q (w 0x87617b8196821f 0x71446a82d7009d 0x742c8810f043a 0x5cc19484290db6) (w 0x1b5200ec1dd032e 0x1304272814911a2 0xce40db8b370346 0x65c19a819702e6)) (q (w 0x64c1b28b7e821f 0x21bc25b880709da 0x112409681fa8293 0xf0c1ee8849163e) (w 0xefc5cc8a48825b 0xdf41a284bb0aae 0x20409e812c8347 0x68c1f083dd07b2))))) (q (q (q (q (w 0x14c0b2816901b6 0x1e2a040c03d0c72 0x91c0f382630fee 0x16404082290486) (w 0x18e427280fd00d6 0x1e945bf803d10be 0x4e0a4800b0026 0x13ac0c9836516f9)) (q (w 0x1660a48855132a 0x2060c8819b0599 0xf400983630c71 0x4e040814900b2) (w 0x3094158826b1375 0x20ac02d8071003a 0x31e200ec03d0c72 0xe741a040598ac6))) (q (q (w 0x1a241f584fd080a 0x33c431d86410be6 0x2f341a5803f00b2 0x1bd430788b51376) (w 0x30c40b85910dfa 0xac40b481c68103 0x217c272801d0102 0xf4415863913f2)) (q (w 0xfcc3e9401d895a 0x2ecc0b58165021e 0x13b425489f90c72 0x1e9400e886f096e) (w 0x2060a6880a803b 0x43c0bb82650562 0x2d645fc84d281b7 0x205c13e87490a5e)))) (q (q (q (w 0x7c6c7858b10d2 0xd60b380350692 0x14bc5be8373181d 0x2654403803501b6) (w 0xd600e885509d6 0x201c029837516f9 0x744ca885509d6 0x30f416a4035806a)) (q (w 0x5344aa82af014e 0x79c13182290b16 0x36e3d282470486 0x162c0a68699055d) (w 0x1a7c3d281e704c6 0xd4121824701b6 0x21542758995100e 0x2f5a01ac425003a))) (q (q (w 0x265401a86390a5e 0x71a00ec01d100e 0x2140a6829d02c6 0x946c6403580e2) (w 0x164413e89bb0dfa 0x7206dc0bb05c6 0x23a009c1930026 0x21943a38cf305d6)) (q (w 0xc444f58392825b 0x1d1c6798114827b 0x9b42b18406822b 0x9e01280270042) (w 0x526432800110ad 0x58e123824303cd 0x128a0bbc1930391 0x1184096419b8bbe)))))) (q (q (q (q (q (w 0xa9a096c7471026 0xbd20d1c1910b0e 0x6de20c81a9013e 0x9c40e2c02902bd) (w 0x182c16f825518a2 0x33408741c98c7a 0xc2c19940cd81a6 0x2114637883c81a7)) (q (w 0x442384ed09d6 0xd940ca84d683bb 0x99612581ca843b 0x9ae254816b12fd) (w 0x71a078c0f11b9d 0x79a136c1cb1aa6 0x23fc13182a50316 0x91c0e542638efe))) (q (q (w 0xa760b484fe84fb 0x1072152c2df05cd 0x23fc19842a9876a 0x65e0b38161032e) (w 0xabe15388670385 0x107c22e83151899 0x125c24a825515ca 0x3a40d780c304e6)) (q (w 0x1b4132427385ca 0xd6444b87ba80db 0xe9413340ed81da 0x145c15f85c10836) (w 0x11bc4a242658b42 0x14bc10e42678b0a 0xb360b081c2857f 0x340216ac03d1329)))) (q (q (q (w 0x1db46dd42e7831e 0x1454123855c85ef 0x2ab44c082188653 0x43a198c52f0433) (w 0x4600d80170022 0x540b9401787ae 0x229200dc019001e 0x59425f417382f2)) (q (w 0x8140e541658a3e 0x5841bf433583fe 0x64407e85f6866f 0xbec19b40fd8562) (w 0x28741c142fb8562 0xc4c07380bc866f 0x314a05ec28d058e 0x10ea19cc0c10682))) (q (q (w 0xb1c5c4831301ce 0x2f43ae4349851a 0x57c31f86de86c7 0xdb6132801086cb) (w 0x31f21b9c5eb0a51 0x8b4106828f079e 0x249432d8311064a 0x2f945b784a10766)) (q (w 0x22d437e866f0d02 0x2a945c886fb117e 0x1bd44458453152e 0xb2c027420d8b22) (w 0x1d62116c7f50dc2 0x2f43b5428f817a 0xa72165c6fd0d02 0xdd607e82b10822))))) (q (q (q (q (w 0x1d821b2c3650a1d 0x1d6a1bdc857017a 0x24c0084385817a 0x16842ef8c2304ce) (w 0xb4443b87308127 0x308c5d6860f116a 0x16443f986fd0dea 0x1f9460288750132)) (q (w 0x24e2c2809284cf 0xc3c1628337064d 0x124c329868b062a 0x2f0c37e868115d6) (w 0x22fc24686f5116a 0x2b0c4e142c58df6 0x29fc0728c631822 0xb142c842d18696))) (q (q (w 0x22d42f582d0870f 0x1bf437a86810c5e 0x203c2c889bb179a 0x239402680c3070e) (w 0x11bc17b43878282 0x308c0cd8d390022 0x2f0c168419b8bbe 0x13606185eb009a)) (q (w 0x1bd4340862f116a 0x16444dd8bcd0dfa 0x36c39342d18186 0x6c3b587550336) (w 0xe1c4e088e505a2 0x99e1338419027e 0x164437e860f05a1 0x106409f82670eba)))) (q (q (q (w 0x22bc42b8c9284cf 0x72c678822909ba 0x38402d863b0bfe 0x26ec0dd815101d6) (w 0x271c4db8ac90bd6 0xaec16382530186 0x18bc340858f051a 0x99c2c886fd0c1e)) (q (w 0x321c0af41bb8852 0x11740fa84b50682 0x77c31882771232 0x183c37a82e51346) (w 0x209a0fac0c30dfa 0x6ec133c82109c2 0x20ac049873685a3 0xbde00d82e505c6))) (q (q (w 0x77e152831d03bd 0xc7431f815f05b5 0x183c1978ab718ee 0x1bf434086f51116) (w 0xd94628415f8b22 0x2fc0af83170b3a 0x197411f84f903be 0x2f3c190820f0392)) (q (w 0x183c19786fb117e 0x1bf434086f51116 0x20ac0afc2e50b22 0x1f8406d87370336) (w 0x20743fa88230036 0x7ac084419b8a86 0x9c40148bcf0642 0x1bf4340860f04de))))))) (q (q (q (q (q (q (w 0xbdc12988230b22 0x208416884dd0336 0x31a084c4290376 0x1d6a063c6fd09ba) (w 0x13220cdc833058a 0x6ee42288370132 0x20fc17a809910bd 0x72647d81bb09c2)) (q (w 0x26431c8d391639 0x6c41787390fc6 0x1324229804e83bf 0x7ac41980c6847f) (w 0x8fc0ef8b8312b2 0x183c43b8b77179e 0x164437a88b50dfa 0x18e458e882e818f))) (q (q (w 0x31c16b82e50992 0x1f2c0fa8848818f 0x31e26e80c683bf 0x217c03780991095) (w 0x7240ef80c705ea 0x1be08485910dea 0x18e4063c1f50b21 0x20dc41780ff0393)) (q (w 0x1f1400184e109ba 0x1d62037c10900de 0x3fe37e866f0fbe 0x36ea0fac00d1035) (w 0x8fe1ee85e70652 0x1f8407fc0ff0b21 0x209c40f81f5047e 0x208440d84e109ba)))) (q (q (q (w 0x6e00d810900de 0xa9c10d818b0835 0xbec3bf814d0dee 0x1be2c2825d0562) (w 0x12ac00885450159 0x308c2ef855504ca 0x58413e41098b0a 0x9f61d9816c84df)) (q (w 0xd8a162c0bd0ecd 0x15dc0d842d19082 0x6c626284bf0676 0x6cc157818b0711) (w 0xbde158825d02d2 0x164437e868106f5 0x150c47d837510ea 0x2984047431d89c2))) (q (q (w 0x1d4443a806f096e 0xc7430d894308aa 0x29441f8857100a 0x23e00d854309c2) (w 0xdd443a80bd0281 0x1bf434088fb10c2 0xecc09341418b22 0x186c4f084550942)) (q (w 0x18bc45a88bf0282 0x164437e86f50df6 0x16420a0c84510c2 0x21a43f982cb8596) (w 0xecc0c48752863b 0x222c45f8be51526 0x164437a86fb116a 0x4fc3f287e9037e))))) (q (q (q (q (w 0xb420c4c2c70832 0x164437e8681041a 0x9a42578c5285a3 0x73c54983b30936) (w 0x137428488cb10ae 0x222c45f82d1095a 0x164437a86fb116a 0x1064163831d0312)) (q (w 0x2a4c249805c84d3 0x222c45f8be5091a 0x2e4437a86fb116a 0x5b202ec4530b22) (w 0x13c340850905ba 0xecc22986fd0dea 0x212c1b4848d0b22 0x232c4ca805d100a))) (q (q (w 0xa3417b813f131e 0x161420c810904d2 0x5b600d808f0282 0x640078015021d) (w 0x1fcc3a88748801f 0x56163884910d2 0x232c42b87510e7d 0x62416884ad09ba)) (q (w 0xc0200ac2c7002a 0xb5c06e86fd0302 0x1d240d986470b22 0x72a00cc2b1132a) (w 0x434114818180b6 0xa7416b80af179e 0x18bc15881690366 0x263a0c4c5910dfa)))) (q (q (q (w 0x1760c488cb00ba 0x18dc1908a5d020d 0x114c1a886810c5e 0x1cfc53089430ec2) (w 0x4fc00c805d107e 0x10640b68015051a 0x23c0a081090b0a 0x19d200ac01b001e)) (q (w 0x114c45a888b13a6 0x5621480148033 0x1d3402ec4e1106d 0x114c480408f8072) (w 0x33920a0c83f1062 0x504270883706b6 0x21d42c886f31106 0x5b42c382f682db))) (q (q (w 0x6820b6c8fb001e 0x164411086f50676 0x5b430d846105d6 0x23ec0b4808f0c72) (w 0x20ba047c0150036 0x1d34253816d89ba 0x7c407941a18072 0x8840b688308443)) (q (w 0x492134c8cb180a 0x2a4c1f381f10766 0x1fac3f287e308a6 0x33ac362849885a3) (w 0x33940f8835906ae 0x210441680bd09ee 0x22fc1688141041a 0x1bd437d8681116a)))))) (q (q (q (q (q (w 0x9a425685910dfa 0x27fa0a0c543058e 0x236c15382270322 0xa2c0b0814d04c6) (w 0xb5c09380af048a 0x2a5c549804f0766 0x18bc45a888b117e 0x2e4437e86f50df6)) (q (w 0xbdc46584530b22 0x5042c3825d0562 0x3c00d81a10c72 0x5b20a0c08f002a) (w 0x3c01c874d0aaa 0x20b467d8ce482db 0x22d445f82d1041a 0x12b42c886f50df6))) (q (q (w 0x150c13486390a86 0xbac39e8a608343 0x7ec2c88b91009e 0x18e40d081891196) (w 0x6c047814102da 0x7dc10f408f802a 0x20bc0b6823f0c72 0x1fe427084dd106e)) (q (w 0x127400187c51066 0x6c0078015011e 0x1f82047c267002b 0x1fd441182f70d5a) (w 0x23c084882b0b0a 0x137440f801b0f06 0x16420a0c0151042 0x20ac40e8141045a)))) (q (q (q (w 0x6c3c1808f0212 0x702084c429002a 0x20aa0a0c2a310ce 0x5e4029416d845a) (w 0x1994004816317be 0x234c011866f023e 0x1bf40b680af00b6 0x5a42c88bcd1556)) (q (w 0x3bc3fa87830aaa 0xae43ac416d9896 0xa3a0d0c7830aaa 0x312a0e0c6fd0d02) (w 0x206c3f0816d0342 0x5b40c48c4a82db 0x544108109011e 0x20c2a440158036))) (q (q (w 0x6e05285a712aa 0x72a041c4e1107d 0x39c564407380e6 0x296264819a811f) (w 0x53410185790371 0x2dfc6db84a902ca 0x5ac25941098326 0xfd44b081cd029b)) (q (w 0x257c0b2801103ce 0x27e40c781950952 0x10401289ba82d7 0x30c16387f30e06) (w 0x12a45cf816b018e 0x962c184c7095a 0x258c27388611925 0xd2c0bc85ff0082))))) (q (q (q (q (w 0x183c45a80e101d6 0x2f344dd81c70cde 0x1bf437a81f302a2 0x16442b388e714a6) (w 0x9415d80c31006 0x96263858f058e 0x64c0618bfd0109 0x9600a800f004a)) (q (w 0x77c04c80a50375 0x2022020c0250b22 0x1046cf89c10992 0x5bc4a24025804a) (w 0x12a45cf81c90bc2 0x3c00a84290b06 0xc21488371022 0x9e40084025804a))) (q (q (w 0x168461185df0d56 0x82410581ac8083 0x1f9404980411212 0x752052c00f0fe6) (w 0x1bf4340866f0082 0x5e42c180a50b22 0x942978bd70326 0x27043f240a5802a)) (q (w 0x64c05282e50ace 0x54012852f17ae 0x2b1c16b8ae0814b 0xd741bb801108de) (w 0x19bc30784fb1756 0x170c3f185910dfa 0x177c1d88c190616 0x14bc00784c90c72)))) (q (q (q (w 0x77c2c840c7802a 0x29401280c71382 0x26741ed8010814b 0x179c5d0856f0662) (w 0x1fdc2e940c78772 0xf744d483310452 0x2942f3852f0b06 0x960078015004a)) (q (w 0x160c2548b9f02d5 0x3c03782bc814b 0x3f400e406f804a 0x5403787f30326) (w 0xcec108401d804a 0x5a425f84c10a02 0x3ae401806f8952 0x5ae2d687e5037e))) (q (q (w 0x3f440580350399 0x9741588193184a 0x9400a801d02d6 0x9943558010803b) (w 0x1fca01acc230bbe 0xabc1bf40138026 0x309407e81cd02ce 0x5ae12e82b10326)) (q (w 0x5b6142821b0aa5 0x6d414480d10aa5 0x1e64398838902da 0x15bc2bb83330616) (w 0xafc5eb8ab1031e 0x14bc01a801302d6 0x542c1800f003a 0x97c1414013804a)))))))) (q (q (q (q (q (q (w 0x21341a4875e803b 0x5ae2c886fd0d02 0x5b603580710399 0x5405284e702d5) (w 0xb120b5c013001e 0x1bf4340816b10c2 0x7320b5c0130b22 0x27e4259816f832a)) (q (w 0x66e43482ca8313 0xce20b5c01302d6 0x49c46b865713ee 0x2dbc1e282330cb6) (w 0xb1c5498cdb17ca 0x1bf43178681051a 0x2a9437d88bf116a 0x164437a888b12e6))) (q (q (w 0x1d9a0d0c5ad08a6 0x222c4b981a1039e 0xa3416385910dea 0x5ac00984530b5a) (w 0x68442080568343 0x4c14682c702d6 0x14bc01a819a80af 0x2554069416b8b06)) (q (w 0x8a41238243064a 0x126c0f085010aae 0x73c5f283c30766 0x150c14682c71526) (w 0x22d437e86810a5e 0x222c4b986fb117e 0x34e22985910dea 0x160c29780350832)))) (q (q (q (w 0x4c012800f02d6 0x8920b5c01500ae 0x2df44a9818f0712 0x18a43ae419b8a5e) (w 0x1bf43378bd702f2 0x15c297816b0b22 0x202009c0150026 0x974158819305f6)) (q (w 0x1bf4340838480af 0x20cc02b82c30b22 0x9400a84c90c72 0x1ac08040578026) (w 0x58415781c70516 0x64c155880b11fe 0x2062c1825d0562 0x3ce417848b01e5))) (q (q (w 0x3cc2738221106d 0x204075845300de 0x54007805708a6 0x2dca075c013004a) (w 0x113c22e80bd1922 0x1bc34088830fca 0x367c37e86f3006e 0x1f2c42483e70b22)) (q (w 0x3ac3fe8841105a 0x1be0098025002a 0x2e7c0f381710399 0x5a436084b305ce) (w 0xafc2c184a90ab2 0x3c040834281d7 0x3ce0098025002a 0x3c079822101a5))))) (q (q (q (q (w 0x16b400a806f0a86 0x9443f2405780ae 0x15c41685910102 0x54007801300de) (w 0x15e2148013804a 0x178452c838d1289 0xc00a8583001e 0x3c040406f8026)) (q (w 0x7da012c025002a 0x9410f88330ff2 0x1274001806f0c72 0xdb2009c0570026) (w 0x3aa012c5e71baa 0x3c0524057801e 0x2034009882b002a 0x27e4406406f8026))) (q (q (w 0x20600980150326 0x24dc11480730e31 0x54434082bb179e 0x1f842c88baf0dfa) (w 0x163c03782e50102 0x6da037c013104e 0x4c037881b098e 0x140c0e24073802a)) (q (w 0x196c5d88c51054a 0x210c197822f0c86 0x1bf43078681179e 0x1bec45f86f51116) (w 0x18e4040c2e50b22 0x208c037881b00e6 0x4c413881d0fea 0x14bc0c98bd680e7)))) (q (q (q (w 0x5ca069c01500e6 0x8a44e181c314d6 0x2f3c1978311061a 0x54401482bb1746) (w 0x20ac1728baf08d2 0x19bc307888b0082 0x164437e86f50d02 0x160c2c780d30fc2)) (q (w 0x14bc00987f51046 0x6f2014c01500e6 0xb9434083210616 0x6a42c8882b0dfa) (w 0x14bc2c1819309a6 0xa440d801500e6 0x149440d40418026 0x1bf433782530052))) (q (q (w 0x4c02087e10b22 0x206c084880c8053 0x54263800f036e 0x158c56040418026) (w 0x10c029841d02a2 0xc9c02d8c110452 0x32f45fd89b10166 0x220c31787f501d2)) (q (w 0x1a0417289370de6 0x209c3ac85910dfa 0x10441580150326 0x106009806f1036) (w 0x206a037c4290051 0x1043f0806f01fe 0x9e439940418026 0x134c0db838f0ade)))))) (q (q (q (q (w 0x1f7c3f0819315a2 0x160c26386810cde 0x31c40d83b90a5e 0xa402087590bce) (w 0x2e94009800f002a 0x5401b880c8053 0x1642020c0290026 0x1043f088230382)) (q (w 0x6d414440418026 0x63c2bb819b0712 0x2f5c1b08ab1008e 0x1644116811f057e) (w 0xd441580c7103a 0x160c01480410a5e 0x11e009800f002a 0xc6447f81630599))) (q (q (w 0x97415881931016 0x2074023893080df 0xcc45d040138026 0x941c7873307b6) (w 0x4c1dc85e700ae 0xa402080470b06 0x216a009c00f002a 0x5600984ed09ca)) (q (w 0x26fa012c4ed0025 0x692014c23902a6 0xc4c0bd889901e2 0x94c33780f51422) (w 0x4418180ac8083 0x290c1b384a912be 0x11e2c183610c9a 0x1bf4317808f0ecd)))) (q (w 0x21bc02387ef0b22 0x148401280150026 0x11e2148025108a 0x290a039c4a912bd) (w 0xc26488450132 0x4c0238025106e 0x8f 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2040039),(1,123703179010133),(2,15237402456538739040278),(4,207993875794555023565875363844),(6,123159530102868),(7,163),(8,14631420108),(9,14228070440),(10,131956832108665),(11,1085491219885859020),(12,15385147560759206051860),(13,9261346501074493776015),(14,846779546632224820),(18,14228070513),(19,227806659116024777021059047429),(20,435612610615993448005242972278760635883540),(23,1117018615964434484),(25,513166580776101687407170403646429685186601),(26,76473634974207926909288500),(27,127008962437172),(28,16979255381),(30,16175112405),(32,1072088112990577050584747335684),(34,1080990369708425270),(35,1080980466922332213),(37,136353737015382),(38,462837194379983143331490326912289204264969),(39,13909408034862911733820),(40,136353737015383),(41,792724804889280552),(42,132506252337342),(43,1085494519157653544),(44,841829452995734164010535272452),(46,1080981566434107478),(47,136901613223976),(52,8449455560357066211380),(53,9195020328),(54,8892159396029125402664),(55,8892371075658112466984),(56,9195003944),(57,139103724937421),(59,33852911673054519103692804),(60,16710811732),(61,1013406683718885509),(64,2535600816102031415773829649571880),(65,1035951067718623328),(66,127008022773910),(70,1441196415006154761),(72,139104932773974),(73,1139543211305615517),(78,871612556682229075378531115037),(79,139102516093015),(80,8080642287068534423686),(81,136353804124257),(82,9335092958719466815528),(84,1139542661952815261),(85,100067571884085),(86,9335160511064878801074),(91,14647097636781151133702),(92,1823994134915096582),(94,1441218408326029343),(98,13023838211936069525533),(99,1085494518890553506),(100,1153053461439013079),(101,86321663205428),(102,117108525670534),(103,117107988783156),(104,86321663090740),(106,117108525670452),(107,117107988668468),(108,116558702747783),(109,544993833457721373),(113,16644743288),(118,3800421137434477232135),(123,136354542321748),(124,1026937270857162836),(126,968374534258720808),(128,117657878831238),(135,9798992004),(138,5760818392849094546946796638666783),(139,125352446074910),(140,991299),(141,1126020867819806867),(142,77380329334410899170222226),(144,555403963680349886941672969791911540310060),(145,13909408041459511631908),(146,6896281738756436541406337187848270),(147,841883855432555732500457570324),(150,9150287690829338124373),(152,74962293178140825892495399),(153,47834460512285),(156,1585335794821365789),(158,123615801299356178935308296),(159,7181353014),(160,3874408231249658874001166062125096),(161,279255616047169556),(162,138554573168781),(163,1531277205459083284),(164,8053940326),(165,8302030241950000717958),(166,127008962027560),(167,114362497409033),(173,9187442435584235847733),(174,8194856082979735404881305390972934),(175,2535600815799799974386467990839336),(176,95118829191208),(177,1085469776657268776),(178,1139536614974136360),(179,90718635196456),(180,125905154768936),(182,127003392024616),(183,1040423332942479400),(186,176477455179783),(187,8523224525002375233576),(190,114859759342597482102669365),(192,828759099465596937),(195,36573769570976976991485972),(196,8523427204576987725864),(197,100617059360808),(198,96218475716648),(199,127005338427432),(200,100616522227752),(201,127005875298344),(202,127004801294376),(203,616549454008521953920695042088),(204,9187442423493500772404),(206,860287595594170409),(207,11807051246229122359344),(209,7010591510958326210600),(211,8265105231898758266933),(212,139103723774005),(215,382838957232504854),(216,841870561786871402707760619572),(217,1031427681042202664),(218,101716034101288),(219,1139477233024032821),(225,828759099600830504),(227,828753601908244520),(229,828759099466383400),(232,2271892346101135253292024943034417),(233,2150190459327278751542655389589525),(235,13909236890928232718364),(237,8449568153646620778548),(238,1040454672513237033),(241,2535563674878206218898587181834281),(242,68727597342768),(243,102266259734690),(244,9445818459158669033645),(250,123159665344596),(253,1135023664799686749),(256,14610298719827592052777),(265,15385147566806989971524),(266,8264843959346146222135),(268,633901169101698145977076678818),(269,846777896961876020),(270,130857386958888),(271,7896161326732369723446),(273,68177841971287),(275,9224227824150619832372),(282,68723436609558),(285,136905371320360),(288,97318524297256),(291,132503030833192),(293,132503030603816),(294,32038969473762418837610500),(295,3210116313280722427957),(299,8458012418422712550114701357514758),(300,4612231012260845641759),(302,12282388532),(303,12550823988),(304,12013690932),(305,6789226072425796649000),(306,77380587615855577457246260),(309,1040457422299242536),(310,69520023849405603923410984),(311,8892159400976323084328),(313,309519165886850785526646480927),(317,1085494518219137190),(318,53171655409927700029879011691565891615),(319,136903559790678),(320,9150598488138068394000),(321,846777896962129972),(322,846777896961998900),(323,828760198978109492),(324,846774597487591476),(325,846777896022474804),(331,459406195862585348),(332,824214813613129758),(334,8449437548705657290792),(335,126451420831774),(338,1387177408666705940),(340,1540278906820091926),(342,2892057),(343,4989940759450500810370859561926696),(344,101717106917416),(345,136901614297140),(346,140754199961640),(347,563012082338471996),(349,136351858475061),(351,132506654400552),(353,1139528365683712054),(354,11806997137612652494903),(355,1491011),(356,4612068857383009550348),(359,9261094283002015547444),(361,140754199961652),(362,9298244507117942702201),(365,563016481122983972),(374,186922815889437),(375,563016480384786461),(376,307041168527758110209454997532),(377,103916399468596),(378,1139537163924963430),(380,103915459944500),(381,1139511322648936488),(382,139100905775156),(383,9335137986467725099094),(384,9076653869361651695668),(386,1085491217536745634),(388,30239120154632),(395,32038858770779428822024222),(399,138555176222816),(404,9445818459157528158248),(405,517285692445225854454041559842778042089488),(406,1139536064412590180),(407,114859760166774358537576493),(408,77380513806355788266602658),(410,1067454278367510568),(411,279806488733480985624857493553),(414,277331515718263861816842534956),(415,34087612104721),(417,117659958779958),(421,12545173125540526235653),(422,1842040974185308206),(423,47834460299286),(424,15938549880221713530900),(425,414377900465627158),(431,828762948294066228),(433,11806925080018211831863),(437,828762946817654836),(440,123159665098806),(441,239480748288977477774971589473180889333719107213885444),(447,846777897297674292),(448,1121499673590530100),(449,15053020595190753755202),(452,851275997957562420),(455,1135039612551176399),(463,4132561619850535206916),(464,1135032458745421865),(470,1026937276494618756),(472,139104396042430),(475,3449113),(476,132506655138011),(483,435579043897361968613270922093486078681105),(488,846777894210412596),(489,1085493417432424500),(509,76169374120717993496444980),(520,1080950232232017972),(523,1031445275242373267),(525,1139514621251829812),(527,32988570238996),(536,9076626847213594787892),(539,1022420481855488052),(542,1022418281489924148),(544,3911169158622877245493),(547,64382089098034530724585524),(562,20605184100368234123130393486312914948),(565,8449437548707335872564),(572,8449437545957482864692),(589,32039855021073394857164830),(597,15436906723),(603,1135039062928752761),(612,8322211925),(614,1026938370368790614),(615,123151745278007),(619,130857387475110),(628,126459138940969),(635,544983389372465207),(636,1585335794821341201),(644,1878069770868924493),(652,127008962699303),(653,1153054009516753069),(654,16710983766),(659,1135039063399170220),(671,626473526762809309505466318900),(672,136353737015392),(674,140754468364340),(676,131956026753228),(682,1139543212245139508),(690,1878068121400131634),(703,846777895552704564),(714,153935319130120),(722,125909249073204),(725,139104932519988),(729,3210116313280856645670),(732,123157516836918),(734,391846156621488159),(737,1139543212379529378),(738,1824004582758588422),(741,391846156621488148),(743,9076838540034977226887),(757,1441321209106374676),(761,1751936540138848260),(764,12544348966810663755796),(765,34088081866772),(766,1130504672009945140),(767,1823994134176776196),(768,153935319212039),(771,15385147558008749203476),(774,1535796199658586172),(775,3547445),(776,277330608654923736974124138512),(779,3763487110844574400551),(780,116556286443604),(784,15384998935372755279892),(788,170427993604127),(790,3514649),(791,3547417),(794,3514653),(795,3547421),(796,138552828133500),(808,1080985420899664029),(809,14942340130748496445506),(813,1842030525603495980),(816,27917795388),(817,136347495424047),(818,842263300809064500),(819,51177427936563469212387987540404125700),(820,176475307556895),(823,3547447),(825,136353871233108),(826,12544348973407935283220),(832,3547457),(833,3252551),(834,8449491592452016078900),(835,5679337159514763458467752835358751),(837,14906410425567597281333),(840,3318097),(841,1117024657037123685),(843,1117024664285020263),(848,139104396099799),(852,129757741351049),(857,1139547059529613432),(858,8523219974117707382825),(859,414377900465373204),(861,153937466695687),(862,9150598488138068492316),(871,2891897),(875,8782592875430738974736639282569257),(882,1080932088410931287),(883,3481969),(886,227056332455986),(888,1117012568181407864),(891,1080982120351064196),(896,1080981566433968169),(900,9445818464106740195533),(911,131949516382249),(917,508960090381336593),(919,117106042216535),(929,1842030525804879918),(934,1139537163924217958),(960,14906410421715883859997),(967,1540298698364862486),(968,68727060791341),(970,9445561728687987327138),(975,16712081592),(977,14021056788617746849869),(993,855785096552194183),(994,8486515701484524347494),(1000,9298239993615932465205),(1002,1711436586065502237),(1014,68727597301805),(1021,7707625167042364404917342457880582),(1028,1080989269256773718),(1029,8523251547150365376678),(1075,105016045478050),(1089,3383639),(1090,3383607),(1091,279253416017051668),(1093,3416445),(1098,123159597482080),(1108,126459139006505),(1111,8120680496),(1114,3416405),(1117,1116968032187777040),(1119,3514721),(1121,279256165802983444),(1129,1697904891965546503),(1131,262470492037476332793191841836),(1139,544965795038658580),(1140,855785096552530070),(1143,3416373),(1145,9224362942036186472595),(1150,1265619802891370516),(1151,105015642783906),(1153,3514709),(1154,16980582584),(1159,194069977014277),(1161,435580041000900493733114465780996917133370),(1162,1139531666702352538),(1163,828762948696850582),(1164,15384967400829514850324),(1165,1819512527466643500),(1167,270245117116448776),(1168,85838345315539249942134796),(1172,9150553435095270719608),(1174,14020088508101866258492),(1175,116554742816852),(1176,117661972045908),(1177,122113314174698170788184105),(1178,27649359932),(1179,175929444237329),(1181,125909249728676),(1184,175930249445405),(1188,1711498158918287452),(1196,1387141674270367780),(1197,32040223973969267557703684),(1207,9445818447611515347106),(1209,208924121587804),(1213,1387177410411552821),(1216,1153054011731607725),(1217,136903559659604),(1219,9150242661430939549736),(1220,563017030878871612),(1224,1711436586065731629),(1227,4612068857384486019092),(1229,1787965337157812228),(1230,127008761372879),(1233,68725651447861),(1235,153934379532305),(1236,132506655137968),(1240,18790662149),(1242,4612172441276031361046),(1243,1387155418165714980),(1247,6491064351630204812161234313224223),(1248,68725986992181),(1249,1783483730447679532),(1250,1711436586065690677),(1251,1261074419808641029),(1252,15790975927630359339028),(1253,14610298737421724516418),(1255,9224480046622218576019),(1256,4464566959640202780692),(1259,141303955292272),(1261,693278461670276506360238907423),(1265,3394583760612337287176),(1270,1396163716931960863),(1271,1080963974247661609),(1276,127008962699430),(1282,391859901523484692),(1283,138546787393623),(1288,1396146124611698719),(1289,14020088513050473963612),(1291,279253416688271382),(1298,132506520928461),(1300,9076626847213795401751),(1301,2150158270771006118231380328521732),(1303,123314344747336099095494722),(1305,1035945576267300947),(1310,1153054011731746992),(1312,132506655170775),(1313,131956697145385),(1317,132506655170695),(1325,1117019159479066665),(1328,1135033560404377661),(1329,11438134382452713906198),(1333,1787965339640979460),(1334,123314603042287727034376258),(1339,170428463505427),(1340,136354743590953),(1343,153937332396051),(1345,3394583749619435692052),(1346,136347495424055),(1347,66524144853014),(1348,1085491220019675281),(1351,1585329197751697485),(1352,14647975849154721423391),(1353,1585335794821406800),(1356,130857387704535),(1357,1711436584052031547),(1359,139104395911358),(1361,1711436584051941421),(1362,208915598639163),(1365,8120352776),(1366,1085494518890496176),(1368,132506655146199),(1369,1085476375001964680),(1371,175930249535519),(1374,1139533859148005463),(1379,139104395952316),(1380,153937332576278),(1383,125352446443561),(1384,132506655170726),(1385,1819512527466668073),(1388,68725651234847),(1389,9150553403207352852573),(1391,125350835830825),(1394,34088887173140),(1397,1585329197751640141),(1399,9224480048822248685746),(1400,188022327394323),(1404,176475307499528),(1405,3579051190356531208221),(1415,279256165937201174),(1422,139104396026044),(1427,175925887459383),(1428,1116958681976848392),(1433,1396172513025081391),(1434,421967749342159459622661963987299036446724),(1438,175930249420817),(1441,1117019159478968361),(1442,3407993),(1448,32040076400016677881266206),(1460,1153054011597529264),(1463,1711543788650594349),(1465,1540278906820018231),(1466,66526292500535),(1470,132506654916774),(1473,1387141674270367764),(1474,1040445876286398599),(1476,175925551824927),(1484,120410953269398),(1485,3911169160271540838406),(1486,136904633532512),(1487,15503999183),(1488,140754267545831),(1489,175930249560117),(1491,188022327369750),(1495,563016477566214180),(1497,127008962683044),(1498,129757741752484),(1501,3568500366627193245553119526452629703219101700),(1502,1441214006856851487),(1503,1139543212245663908),(1506,106397868842561390946910224),(1510,8120352788),(1511,8120664112),(1513,462804790350093481308189430282135533568004),(1515,130857387614374),(1519,1396163716931960851),(1522,114860497212376374477234253),(1526,15385147560759206117436),(1532,1022438075987951764),(1533,153937466613768),(1537,252559716987521837668862312452),(1539,7896165820435117408342),(1541,382840057213919282),(1544,19948751844240868136501252),(1551,9445872508951535943856),(1553,139104395911375),(1554,968375087236694163),(1563,120960977182867),(1564,309519165997544756919495245870),(1568,421967749342159459622661977500297076244501),(1572,6490680590218210865775342847918111),(1575,153935319040019),(1578,12618969110134265028615),(1583,208915598762037),(1584,11363649242107258052628),(1585,1787965338030366724),(1588,1387164214124453908),(1589,1751958533391613983),(1591,132506655170758),(1593,119688268305299409180672066),(1595,1783483730783207455),(1597,127008761110663),(1600,9298244489522602541158),(1601,1026920778719215657),(1602,1153058959735447742),(1605,98530332310453589293457414),(1609,1819512527802261548),(1614,1153054010858930351),(1630,153937466613780),(1653,1842018981268070406),(1656,762659319474213650280250245124),(1657,1116978477548609557),(1658,136347495702615),(1659,136354475212887),(1661,1008892084881104917),(1662,136905304703072),(1665,9150598491985956544632),(1669,770030744659466993303550083092),(1675,125351037247575),(1687,76171182104325591295041700),(1692,9335137972723360481437),(1699,1139540463332327612),(1701,96723142196017547772608572),(1703,135805055565988),(1708,2535563671855448907461402672087084),(1709,1585329197751697425),(1712,131948912320599),(1716,136904499298400),(1717,136901412257846),(1718,262474421489161483201370275844),(1721,175929444253713),(1735,132506654990502),(1757,1153054008040325282),(1759,1391748632353103892),(1760,1035951067181613097),(1766,1261131047409213460),(1768,1117024657037123625)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2752600 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x124c047c48d0d0d 0xbe4034409995d6 0x5401b8a4280d3 0x4c01280470fde) (w 0x1bf434082c4802b 0x9443080150b22 0x4c2768826802b 0x115c5474015802a)) (q (w 0x11e17f8638804b 0x5445483b110a9 0x217a069c01309d6 0x34c0238a41153e) (w 0x4c264801509ca 0x29043b040eb8616 0x3ce520883c81e3 0x1f9a07ac1e501d5))) (q (q (w 0x128207fc7e91482 0x1b4c5f2848d04fa 0x18bc45a888b0cfe 0x31dc54886270c5a) (w 0x1ad44028bcf05d2 0xc3c27284eb01fe 0x114c00980150a86 0x1d82084c419027e)) (q (w 0x139427580ff0d6a 0x4c00a84190212 0x20ba075c0eb01ea 0x13942758831006e) (w 0x42084c4910fc6 0x13ac14c4153944a 0x3ac084875309ca 0x20f2075c0f50026)))) (q (q (q (w 0x1394275883f006e 0x3d407587e50213 0x3c406940eb8026 0xc2c00a801309ca) (w 0x1282069c0eb0626 0xb1c32d8be50242 0x1bec45f88b5051a 0x114c4b98311061a)) (q (w 0x164437a888b0b5a 0x3c622984eb16de 0x1a0400a854301a6 0x164437a888b0dfa) (w 0x11a069c0eb0026 0xc2c00a84c909ca 0x150c07880d30026 0x222c37e8681002a))) (q (q (w 0x3ac00985910dea 0x96c04d829281a7 0x16dc015839e8137 0x114c445801917da) (w 0x34c26780ea8057 0xd5427b882c81a7 0x20fc41e81dd1482 0x5400984e509d6)) (q (w 0x14bc10c8c8481d7 0x54a078c3dd0bce 0x1754454856f0b4e 0x4c0078585018e) (w 0x15600a80550bce 0x139402a80f10f89 0x34c00a8013001e 0x67202ac8af0616))))) (q (q (q (q (w 0x2152069cad11496 0x540078a410b86 0x20ba07ac01309d6 0x2f945e240d381a6) (w 0x114c552891b0d22 0x2a6a090c88b116a 0x177c60f415385be 0x486367812082d7)) (q (w 0xf840b5885f168a 0x8dc11582310e42 0x1394454883f10ae 0x8a400a85430026) (w 0x14dc20d416b80aa 0x5c62c28b1d006a 0xb1c2ff85c5189d 0x8ac0904173851a))) (q (q (w 0x222c2298aa3046e 0x5ee29786a08243 0x131c00a80f501fd 0x18e207ac01309d6) (w 0x3c07a87e30b86 0x5ec42a40f5802a 0x34c02340ff9482 0x3d414680ff098e)) (q (w 0x13ac0b580150992 0x25cc09040478026 0x114c2c886f51116 0x542a180470b5a) (w 0xb6a023c01300aa 0x42426485910246 0x3ac07987e5105a 0x5ac27581ab008e)))) (q (q (q (w 0x11e02a80150026 0x2ab43e240d38852 0x34c14083e309ca 0x54009858f046e) (w 0x11e02380550452 0xca02ac2310fd9 0x2f3c19780338456 0x207c520893081a7)) (q (w 0x1394410801509d6 0x42075c0470026 0x14bc2f383b90e12 0x3cc075881c81e7) (w 0x208440f8c6f06ba 0x5400984e509d6 0xdcc0834013808e 0xcda023c2531666))) (q (q (w 0x2f32075cb89156e 0x109400940f5815e 0x4861b187e481ff 0x13e175845b009d) (w 0x271c5c182d9008d 0x48e0b48052808f 0x48634088410241 0x1bf2063c00f018d)) (q (w 0x124c624416b8242 0x962468239004a 0x50a0bdcd47177d 0xd2c086414384aa) (w 0x318c47788b5076e 0x1a2c2fd86790cf6 0x50c32989cb066e 0x56413a419b8186)))))) (q (q (q (q (q (w 0x318c477815d04ae 0xc9c20f867901ca 0x272c19b88d70e86 0x30c1e28a6d0ca6) (w 0xcdc3a1841e81cb 0x5662498137145e 0x29ac47788b50695 0x1a2c2fd813d0cf2)) (q (w 0x194c4e5833711ae 0x50c228844b145e 0x94c60582e10186 0x5762498768827b) (w 0x6143a180b71185 0x19dc4428a111666 0x28bc32989cb0d16 0xc4c12984510896))) (q (q (w 0xb6016895a816f 0x676340860f0bd5 0x246413b8c690059 0x235c3a1866111de) (w 0x50c228844b145e 0x24e0078092805b 0x204c4328493016d 0x2de3b4809310da)) (q (w 0x2194061815d0059 0xc3c0ac402d9026 0x1da406184510896 0x21b44098865005a) (w 0x14b42a5402d8126 0x26dc09e84b1078a 0x29447786e710a6 0xc9442e86790cfa)))) (q (q (q (w 0x204c4328311016e 0x24c436802d045e 0x37c2f940a5801e 0x164678863b0ed2) (w 0x21205bc0c31026 0x2dc26d885d0326 0xedc086834b007e 0x19ec06e88ef116a)) (q (w 0x30c19285fb0cf2 0x8bc05287f10cc6 0x10b4049886d005a 0x1e2042c673005b) (w 0xb6042802d0832 0xb43a384550ce5 0x2b6c438402d885a 0x19ca016c42d005a))) (q (q (w 0x2aa042c453085a 0x24545cc80ad0542 0x27e44ce801107ea 0xd842c484a900e6) (w 0x21c442e886d14f2 0x24c224802d010a 0x109441484550e8e 0xb46e8808510e2)) (q (w 0x11540498746805b 0x21443884251052 0x392016c42d005a 0xf140cd8315061e) (w 0x10b4214884680e7 0x114c413402d805a 0x114c410408590de 0x22fc04c40a590be))))) (q (q (q (q (w 0x11ec23680108133 0x128424680728157 0x134086407395d6 0x18bc30788b51592) (w 0x1cc36986c90d02 0x109441480c30ed2 0x204c432802d10da 0x5f4250404d908e)) (q (w 0x18bc445867f0da6 0x199a05bc6270c5a 0xfc013860f033a 0x2b2408686b1041e) (w 0xecc0938321064e 0x188425086790c4e 0xb42128829018a 0x2ec171881310ca))) (q (q (w 0x27040498870804f 0x1d1c2128829007f 0x136423804d004e 0x1a04317860f0051) (w 0x30c3b480730da6 0xb443680e31052 0x134423881310ca 0x9e01388468053)) (q (w 0x20a4013803f0e8d 0x9e4238029084a 0xe22014c00f03cd 0x3c47f402d801e) (w 0x136007841a807f 0x1e52039c00f088d 0x3c29f4093801e 0x37e0078d38818b)))) (q (q (q (w 0x25ba071c00f0aa9 0x3c43340e5801e 0x4f60078dba824f 0xb3a0a1c00f0609) (w 0x3c1324159801e 0x5f600785c282bb 0x5020cbc00f032d 0x3c0b14141801e)) (q (w 0x66e007833082c7 0x98a0cec00f055d 0x3c01a41a1801e 0x1be007806e806b) (w 0x5c2078c00f01e1 0x10a4013400f801e 0x5c629b8028804f 0x9a05bc0b70219))) (q (q (w 0x42744027885a 0x6ae2718820834b 0x1504051c0270145 0x93c1ab8b50835b) (w 0x1da20dcc4c905ca 0x6b441484c904e6 0x20e4432881310da 0x37c56341ad804e)) (q (w 0x2ec22d80b681bf 0x33dc21786b2816f 0x6f601388390377 0x4e4046839b0c21) (w 0x18d445f86791242 0x116c05b89c90c0e 0x2ec171848b091e 0x22d417680f6811b))))))) (q (q (q (q (q (q (w 0x9c41c810d0c4e 0xa6c2ea40b78176 0xcd437880530b4e 0x2da428d838f040a) (w 0x161c1ee82470652 0x318207bc5e7027a 0x9240f488531b7e 0x16c07b80650e46)) (q (w 0x172c3f8813d016e 0x2ec17180271072 0x23442381ad0bce 0x204c3a381bd10e2) (w 0x150c013883910ca 0x6ec438408d835a 0x30dc4c340b79072 0x146c0388d030de2))) (q (q (w 0x3dc1948247071e 0x2ee2f3813d07ba 0x20a442e80ed00b1 0x554429803d18de) (w 0x10741aa80bb02ae 0x1da413880e90ac6 0x189447788b51106 0x43448f87f10c4e)) (q (w 0xb942d688390b96 0x9c0d6808d016e 0x2a2202cc0a3108e 0x1c8c1a9813b0892) (w 0x2ec3b4806501d2 0x16b42e580590fe2 0xf9c06180b705ca 0x28c423842f1052)))) (q (q (q (w 0x9c41c81ad011a 0x134c1b78bf880b3 0x161c297819316fa 0xf5c0cd8ba0811b) (w 0x2de21a80588147 0x20ea05dc4cd1061 0x10cc02c40918122 0x244264892e827b)) (q (w 0x4f440e802700b2 0x9c02c80910992 0x43a0aac059086a 0x69a0abc07100d6) (w 0x270409e8027001a 0x9cc3ae41ad82aa 0x6b43fe8841103a 0x55409e8027034e))) (q (q (w 0x16b43e88844835b 0x10d40d6813d02aa 0x1bb40dc415580b2 0x25ec2de82c70cbe) (w 0xf9c172828d04a6 0x6b64d1844f08ba 0x6e6013898300b1 0x9c02c815b0121)) (q (w 0x32013c1b907fa 0x2de05b8027027a 0x197c37681ad0881 0x27041f3825312f6) (w 0x27046b5413d8992 0x2dc02c813d0992 0x28a4083413d804e 0x56e33c86270642))))) (q (q (q (q (w 0x178c02c82b50279 0xfa09ec15500b2 0x95c31341559302 0x2e720d6ccbd035e) (w 0x3a40d641af8002 0xb9406187fd0eba 0x137c21a84c91382 0x30c4e081af01da)) (q (w 0x9c05b84c907ce 0x217a013c059027a 0x27c39c40598e9a 0x62c15340b78e92) (w 0x36e06d80268187 0x20c2076c0ff0fc5 0x3fc3ad413d81fe 0x6be07f882c835b))) (q (q (w 0x5a0dcc2531881 0x3fc419401787b6 0x6fe55e8848837b 0x6b20e0c2c30fe5) (w 0x2f637e8681017a 0x43a0e2c0ff105d 0x20da0e4c26b082e 0x46401341cd81fe)) (q (w 0x73e07f80268233 0x7262548c7b0391 0x20cc05ec0bd0b21 0x273c08741d5804e) (w 0x714254826b18f6 0x160c0be883709ce 0x3b20e2c0130b42 0x20c441d81c503aa)))) (q (q (q (w 0x19420e2c027039e 0xf425481c9173e 0x2ac066808c8393 0x2ae0c98d8f057e) (w 0x18e4503842f037d 0x9c0e28419036e 0x2f60de80bc819b 0x2eca0dbc4ed004d)) (q (w 0x2744473882f02a2 0x1040d641bf804e 0x16440df86fd017e 0x6a400988330ff2) (w 0x6dc41b4041804e 0x6a402087e302fa 0x9c0e78059019a 0x9c27680cc8083))) (q (q (w 0x21bc01e83a082fb 0x10431c80cd02fa 0x6e2020c027039e 0xa3416382e105b2) (w 0x6e2066c2531666 0xc844ac81eb061a 0x1a0402380cd179e 0xa34163860f0c5e)) (q (w 0x1bf433782531666 0x20ca023c0270b22 0x37c02e40cd8446 0x70404f80b708fa) (w 0x9c06680db008e 0x73c009809f0ff2 0x12da05bc041004e 0x2dc263801305aa)))))) (q (q (q (q (q (w 0x1ce2020c0270082 0x93408540b781fe 0x18bc02d8ba3138e 0x8a40f581cb0d02) (w 0xaec5e781510dfa 0x163c1468baf0b22 0x33602082e5004e 0x69c05581c91011)) (q (w 0x2dc06680ed01fe 0x127408c813d037a 0x2ae013804105de 0xc3405980811775) (w 0x18bc0c38b75138e 0xcbc62f8ba305ca 0x1a0430786f51116 0x2de01385910dfa))) (q (q (w 0x1d4c040808d0ecd 0x2bc22487610eaa 0x2dc18b82a502a6 0x2f3c197820f0922) (w 0x4c1728ba318be 0x1bd4340860f1116 0x10405585910dfa 0x13840134081804e)) (q (w 0x23426e815e811b 0x222c0208c5f008e 0x9c04085910dea 0x125c61c89c4808f) (w 0x19c00380430f1e 0xc841178c6b0c2a 0x125401181e5065e 0x2fec55b8cbd01d2)))) (q (q (q (w 0x1bcc441860f0c5e 0x24dc37a888b18be 0x9c2c886fd0d02 0x10bc009400785ca) (w 0x1c3ae8043804e 0xcbc5d38bba800f 0x1a041728ab701d2 0x220c37e860f0c5e)) (q (w 0x1bd44458c5f0de6 0x2cc05f80270b22 0x11c00380430eba 0x18bc0218dcd0082) (w 0x11c01385910dfa 0x9c02181ae800f 0x9a003c007008e 0xf4567404389d6))) (q (q (w 0x9c0e68013004e 0x9c00384ed000e 0x1a0440080d2808f 0x1bd444586fd0c1e) (w 0x19e17280270b22 0x203c0cf82310065 0x16b40218067007a 0x1bf434080070082)) (q (w 0x317c01380470b22 0x164437a888b0082 0x4c0134033804e 0x1e00381b70066) (w 0x3ca013c14b11e5 0x173a019c5e70146 0x109441d4041832a 0xf4270886e8087))))) (q (q (q (q (w 0x11c5d98058808f 0x1c021841902d2 0x10e01e886f09da 0xf4603809f00b9) (w 0x27c2128169095a 0x1c02023c0070086 0x27c2128047007a 0x10cc003802f0086)) (q (w 0x11e21b84be8087 0x16601e8425106d 0x12b42708425180d 0x176003805902d2) (w 0x19e13080cf050d 0x164437e828d0241 0xb1c12c81ac8103 0xd1c6a78a62811b))) (q (q (w 0x132c2b2803d0be2 0x2f7c57882a90c2e 0x3154004825b07da 0x41c55589b103ae) (w 0xb1c2d683fd009e 0x19bc37a8169051a 0x1bcc44186fd0c5e 0x17407780430b22)) (q (w 0x11ec293405d800e 0x16b406a806917f2 0x28e00385770086 0xbc217805d0101) (w 0x1c033405d800e 0x206002893480cf 0x16602e84ed00b1 0x2f7c57882a91915)))) (q (q (q (w 0xb1c341899b07da 0x1c7a055c0ef051a 0x15405589c3007a 0x2a1c11a89b10d76) (w 0x1bf4317866f01de 0x10c2c886f31106 0x1c017805d00b2 0x28c027873080b3)) (q (w 0xf41a38bb51276 0x1c0b482c70086 0x10e02c87e50b22 0x164021803d13dd) (w 0x49c3e14043885e 0x64415881c3038e 0x19c0ed810f000e 0x9740b482b10366))) (q (q (w 0xf442d4059800e 0xdc02c84ed09ca 0x1c01780070086 0x139409e402f8866) (w 0x10e0a6816e807b 0x72c0fe8335008d 0x4a023c00702d2 0xbf40bd4059805e)) (q (w 0x112422988710a22 0x1c0b4802f1052 0x222c4a481b080bb 0x285a033c007116a) (w 0xe0c0e88ceb030a 0xc4c24682351506 0x28e54983b301ce 0x20a443284f90ed2)))))))) (q (q (q (q (q (q (q (w 0x15c42e805d005e 0x19aa059c00710da 0x18a41cc83970426 0x48c0bc87690146) (w 0x2cc39188bb0496 0x174432805710ba 0xbc4148a9310da 0x2d433a40b3800e)) (q (w 0x15842af8b33166a 0x15c16b885d00ce 0x5a443284ad0056 0x222c55288b510da) (w 0x2dbc003802f1052 0x243c340866f1116 0x17405986d30d92 0xae017882910da))) (q (q (w 0x1324438800f1071 0xbc414802b00bb 0x172015c00710da 0x1c017882908a6) (w 0x4c40328b2880bb 0x1e8a032c0590fe2 0x19ac30888b51116 0x19e5498629091a)) (q (w 0x2a4c1d980650ed2 0xbc41488650262 0x21b43f882c70056 0x2dbc499406580b2) (w 0x222c3008173154a 0x1b2448786810c5e 0x20a403280b38da6 0xac02e8865005e)))) (q (q (q (w 0x1643f8886d058e 0x3e003800e8057 0xac26488711072 0x164436802f1052) (w 0x3840108b348057 0x2174188830d03de 0xc844a08107021a 0x19e433586271482)) (q (w 0x6416489971072 0x38c43882eb0266 0x1c432802f1052 0xac3a38cf310da) (w 0x1fc40178829058e 0x22ec029402b80b2 0x221c114823d02f2 0x17607383130bf6))) (q (q (w 0x43c01d849308c9 0xa242bb82610b4a 0x1da402e80af0182 0x112c228887105fa) (w 0x2194017882908a6 0x1da201dc00702d2 0x1c0b4805d80ba 0x9040c6805280cb)) (q (w 0x55c391810f0052 0x98439585a502ca 0x1da414483130aee 0x5a4332887105fa) (w 0x120409740b7800e 0xd140a280c9023a 0x98426084bf0312 0x199401782890aee))))) (q (q (q (q (w 0x2fe003858502d2 0x124c246895b17d9 0xb5c19082b70cf2 0x12441898839017e) (w 0x219424e84ad0ed2 0xbc41485ad0a86 0x30405b85ad0be2 0x127401d8065015e)) (q (w 0xac2a1802f1052 0xee02c82c70fe2 0x5a401d8cf300b9 0x1643f8802f1052) (w 0x217201dc0070056 0xc4c2718a170a32 0x124411c883901ce 0x196316809880bb))) (q (q (w 0xec015805d0fe1 0xae02c876900b2 0x1c01780e31055 0x132421680908077) (w 0xee015803b00bb 0x7600382f30039 0x1e424e802f0019 0x266003823a801b)) (q (w 0x39c189833f00cd 0x114c0598a930766 0x20c40bf875b00cf 0x26400680010a3a) (w 0x78c3b040b7885a 0x2dc05fc4910ec6 0x2de00680010132 0x3261a1842d0055)))) (q (q (q (w 0xec01582c7016e 0xbc02e88268077 0x10f46978684816f 0xf9c35b80af0516) (w 0x17c216883701de 0x1c017882702d2 0x5fc0338766819b 0x2dc2d68453019a)) (q (w 0x209c000885b10c2 0xb1c01587ef005e 0x1044342403b8076 0x1c0b4806b06f2) (w 0xde419a830680cf 0x10f4342825f097e 0x1c0b482870516 0x36006802a80d7))) (q (q (w 0x11c0e382170051 0x5a400e80670396 0xb5c00c401d800e 0x43413086270506) (w 0x364136805b02ae 0x18e400e806b015e 0x5a402f800d120a 0x10b42a18001005e)) (q (w 0x36003802b0076 0x32033c4c90121 0x72006c03b09c6 0x492035c00700be) (w 0x2cc36b8a930d62 0x8d4247873f00d6 0x294077848b069e 0xbd44188a3300ce)))))) (q (q (q (q (q (w 0x10b400681491042 0x4163802f095a 0xec2a1802b0b1e 0x9415689be801b) (w 0x1e4411c80650cfe 0x34064402588a6 0xae0038286801b 0xa1201dc0070601)) (q (w 0x1c1444065800e 0x296003828a8123 0x35a059c007019d 0x1c12e40b7800e) (w 0x33600382fc8193 0xe02067c00706fd 0x1c01640d3800e 0x35600382d2805b))) (q (q (w 0xfea06bc00707a1 0x1c02640db800e 0x37e0038430809b 0x17f2070c007086d) (w 0x1c17840e3800e 0x26003800881e7 0x86a039c00700e5 0x1c2354119800e)) (q (w 0x4860038478823b 0x1512062c0070189 0x1c2bf4123800e 0x49e00385aa824b) (w 0xda097c00706d5 0x1c0654037800e 0x4f600382b28197 0x3420a2c0070821)))) (q (q (q (w 0x1c33240d1800e 0x53600383d28297 0x5a202fc00700bd 0x1c0cc4151800e) (w 0x55e003815882a7 0x59a0acc007044d 0x1c1af415f800e 0x59e00382b082cb)) (q (w 0x5720b0c00702c1 0x1c0d9415d800e 0x5be003829c82d3 0x9ba0b9c00705f5) (w 0x1c0cb417b800e 0x3f600380fc82fb 0x42201ac0070069 0x1c0344109800e))) (q (q (w 0x1be003806e80d3 0x211a003c00700ad 0x15e0068059085a 0x1c720c3c3090eb9) (w 0x269c02d833b1566 0x2f4c22e81870802 0x22d431680c1016a 0x342c1aa835706b2)) (q (w 0xa542d9866b0cda 0x12b404c817f099e 0x441f8841058e 0x3440e83e701de) (w 0x15c033882d005e 0x20744228059108e 0x10a402bc00d005e 0x346068810e8133))))) (q (q (q (q (w 0x1aca013c027021d 0x61e0178639086a 0x2c3c68582e903a5 0x62607782350522) (w 0x60c0e98d590d6d 0x3042868d6c831b 0xba457289890102 0x3bc24a8497031a)) (q (w 0x6242b0825b07ce 0x20607782350626 0x2bc51e814b02e1 0xa5450b8d0b0452) (w 0x179c07784ad0102 0x3274014414b8626 0xf742f3832902c6 0x1af40a5876882c7))) (q (q (w 0x1c099832910ba 0x20a443288390bce 0x61c01783dd086a 0x53c200400782a2) (w 0x2d44cd8c731652 0x19ac68588b50182 0xa541aa835706b2 0xcc42e8a850b66)) (q (w 0x20e407783e70262 0xbc256882910ca 0x10d41ee8007030e 0x15c163809900b2) (w 0xc21a886c800f 0x1c4138099106e 0x1f92001c02f00ae 0x1fc2003c00d0852)))) (q (q (q (w 0xc00980339ad6 0x1642001c00d005e 0xc7c438405782d6 0x18e403386b28133) (w 0x4c613f88388183 0x3bc05a8d0b14ed 0x52e0098828816b 0x40a0a7c1af108d)) (q (w 0x246c0e985ff00c2 0xa4453b85611322 0x614442888b076e 0x19dc33c867b0306) (w 0x8d411e8325142e 0x40e214814e80c3 0x4c41c416b801a 0x5ae017816b02e3))) (q (q (w 0x342c1ac80231821 0x20431485b31652 0x219405a80ef0992 0xb1c25680610ed2) (w 0xc26480ef10ca 0x5ac017814b0026 0x5b402180528047 0x149c2d3811b03fe)) (q (w 0x12fc68183450a92 0x5442548b9f0982 0x6341ab8a048087 0x3bc1f384c903a6) (w 0x2174542802280c3 0x211c09986bd0086 0x5ac01c84190026 0x52c0018543001a))))))) (q (q (q (q (q (q (w 0x8544164023805e 0xbc40e842d00d6 0x8c0018543001a 0x211a011c023086a) (w 0x19a45de4015802a 0x150c21480148087 0x56017800d0006 0x10a035caf91779)) (q (w 0x4c011885d02fe 0xa5a021c02f0006 0x5d405a800500c6 0x2ef4189806b0cee) (w 0x131c3b480ef10ca 0x1da416384ad0086 0xc00a80131072 0x56017814b0046))) (q (q (w 0x54000800d1b81 0x5421a80230006 0xca003c0070007 0x340178007043e) (w 0x62c0ce40038006 0x2efc0268569000f 0x32401788271056 0xc0b4816702a2)) (q (w 0x21c4003804c801b 0x5a40b381510192 0x1a046a540078006 0x16445e686fd01ba) (w 0x2bc0b482d70192 0xc00ac16702de 0x1c4eb80d48047 0x1e001858d0046)))) (q (q (q (w 0x18e45df85690045 0x132400388370182 0x1e0a8802f001a 0x36001858d0029) (w 0x209c02c879f1051 0x560018167005e 0x8a431781810219 0x5442c88bcf0dfa)) (q (w 0x5bc057816905ae 0x244a019c00302ce 0x10fc24d81350226 0x4e409483b30736) (w 0xd4433c86c90c6e 0x1d1c22980190592 0x2bc16b8813108e 0xcc003801502de))) (q (q (w 0xb41468419027e 0x59c0a8819d0316 0xc0b4858d0192 0x7640b14043885a) (w 0x10c215886d0286 0x20e2021c0330006 0x7e419e406399ee 0x59c3cf806280d7)) (q (w 0x20602180330006 0x16dc164839900d5 0x123c549870d0e8a 0x122c3648903003a) (w 0x20dc0428019028e 0x12b40408845101e 0x2bc0b482d7005e 0x16b4001816702de))))) (q (q (q (q (w 0x1e0218007002a 0x32409080cb021d 0x56001816702de 0x58c07285a90ba9) (w 0xc2c3816907ba 0xcc003886d0bce 0x2082003c007086a 0xbc001803709c2)) (q (w 0x1e4414401d800e 0x7620c802f003a 0xa9c49480310281 0x21c4026818b01be) (w 0x5a40a880c9001a 0xc2c6816702de 0x22ec0238092801b 0x115400c86c91ab6))) (q (q (w 0x17c401188470e8e 0xb5c064800d0b5a 0x59c0b780af02d2 0x542c680070a86) (w 0x3600e800301fa 0x222c2fc855f0fa9 0x10b40064015916a 0x1384414400d8852)) (q (w 0x11c10386a8803b 0xc0b4816702a2 0x8c01f81528047 0x59c0b7801d0047) (w 0xdc410800d000e 0x20c200ec02f0006 0xbc26480c109c2 0x340018007006e)))) (q (q (q (w 0x645a24031803a 0x5a416b80370106 0xc0b3816f015e 0x18c00e8031000e) (w 0xfc0d14033801a 0x5bc064811d028a 0xc003854302ce 0xc2c2a383228087)) (q (w 0x1c342db810111d2 0x118400a89030cf2 0x10c35e80d905da 0xbc01980591072) (w 0x2bc0b482d70192 0x34001816702de 0x1e00e8031000e 0x59c006802302dd))) (q (q (w 0x138c003c003000e 0x1c2728828801b 0xc01b802f1042 0xdc01e401d885a) (w 0x8e20c8003000e 0x8c436800f10e1 0x296c2768006801f 0x1c0078003006e)) (q (w 0x2adc1008324801f 0x2f12018c9db1522 0x222c3698a930f46 0xce313862f116a) (w 0x2b4c4e186911522 0x8dc118822b08a6 0x1c3b4845315b2 0xc1468419027e)))))) (q (q (q (q (q (w 0x8c409800f003a 0x1e8c0478768807b 0xedc45f8a930766 0x19ec33f88b51116) (w 0x1c01e83250cf2 0xc1468419027e 0x3c01188471026 0xf44234043803a)) (q (w 0x13e41e3403d8046 0x18bc3698a93091a 0x269a018cb3d0062 0xc433d83b7026e) (w 0x1a940194031861e 0xc9c174834d137e 0xecc195403388a6 0x222c45f8a93091a))) (q (q (w 0xcc33c867f116a 0xf43b483150062 0x4fc00388470086 0x3c001828d0832) (w 0x3e0118813003a 0x324057806919e5 0x10a4007401d8006 0xdc011885d09c6)) (q (w 0x3e21680070006 0xa011c0130181 0x23f465e40318286 0x211c018801d029a) (w 0xf9c009886d0922 0x3c017814b02e2 0x742768a5a803b 0x760038003006e)))) (q (q (q (w 0xc09e879f106d 0x12443cf8cfc8063 0x3c0188003027a 0xbc0d54031803a) (w 0x1c0188003006e 0x3600680308067 0x201442b80251739 0xc40198067001a)) (q (w 0xc0038037003a 0x4c3b4400d801e 0x1e7a007c00d005e 0x1d9c001800f027a) (w 0xdc14f400f801a 0x3c0038003001a 0x2cc05b810e8007 0x2dc0af802a800f))) (q (q (w 0x2cc07d812e801b 0x59c07e800d021e 0x22fc04e400f8192 0x19ec33f88b5076e) (w 0x63c13d401d8cf2 0xae06580d0804b 0x2152017c6e510d9 0xc60018853065a)) (q (w 0x3bc30089b10155 0xde12c875e8067 0x3094062819315dd 0x46408783f701f6) (w 0x16340b380fd02e6 0x5da01ec0030192 0x2aac457805b0452 0xa9c18582ab01ba))))) (q (q (q (q (w 0x3240b3858b0326 0x11e00183ac8087 0xc4001884d006d 0xb1c42987e701fe) (w 0x8a45c440378006 0x18e26e803680b3 0x57400881230159 0x1a4c2c285df1846)) (q (w 0x20e443884c70956 0x1a603180370006 0x1a443884190375 0x3b4046806980c6) (w 0x22fc051406b837a 0x114c335866d0a12 0x142c17489b480f3 0x1e431481d30103))) (q (q (w 0x39c1898a83046a 0xb74593407988a6 0xb1c03c87688107 0x1fc4025814b10ca) (w 0x136c01b806900d6 0x1ac41c8103006e 0x841d9807680d7 0x43409c81ef010e)) (q (w 0x4b431386c91282 0x219400c82c9003a 0x52c3a382eb19e6 0x1ac0318050803b) (w 0x29fc24a8d6c8043 0x19b4284862d1362 0x1844f685b30cd6 0xc4c07782350102)))) (q (q (q (w 0x52c43282c700a3 0x1a43f8806b0042 0x18c3b48063006e 0x43c07189ce8043) (w 0x3c26e8030806f 0xc6c061400f8042 0xc62c381670192 0x1e2c38007006d)) (q (w 0xa9c06e80f501b5 0x1cc00381910556 0x3c2d685870062 0x32426384ab001a) (w 0x4c001802102ce 0x5840a080ce801f 0xaac1538049007e 0x1cc00380378322))) (q (q (w 0x161c0b380c9001a 0x13401e40078062 0x57c49481a0801b 0x29201ec16702c2) (w 0x1842024c02b005a 0xe6c0458113066e 0x123454981290926 0x19e436486370646)) (q (w 0xbac00c83510592 0xc2c026c10308c2 0x204c43289290076 0x1d1c67987690b0e) (w 0x59c07e803d0092 0xc40b8800d10e2 0x8400780070296 0x18600184c70956))))))))) (q (q (q (q (q (q (w 0x1da440988650099 0x1243a3814b19e6 0x3443880fd007a 0x131c255800702e2) (w 0x59c01d830b0062 0xc010800f0b0e 0xc00786968077 0x4140448a92809b)) (q (w 0x6416486270d92 0x5ec3918143029e 0x52c679807100da 0xf4024874705d6) (w 0x34438816701fa 0x131c255800702e2 0x18400780210062 0xc026803b01ba))) (q (q (w 0x5840c88048801b 0x59c06481650556 0xda00cc0310b0e 0x842c381670192) (w 0xfc0ac8028806f 0x1240ab80a702c2 0x6401b8101021e 0x59c20c8031005a)) (q (w 0x21b200cc00d0042 0x16c38680f7125a 0x118417689e31206 0x643a38cf305d6) (w 0x1da424880e9108e 0xf9c01c84c910a6 0x8400780070296 0xc00684c70956)))) (q (q (q (w 0xd6403a8c108033 0x4444f1841d1ada 0x204c43280e9022a 0x4a4353888307ce) (w 0xbb435886370256 0x33cc264874708c2 0x1324175801f0ed2 0x2c0af80490e8e)) (q (w 0x52c0b380310032 0x12ac010800f000e 0x2e001800d098e 0x3607f80bd0fc5) (w 0x2bc45ef82a90c2d 0x75c469800907da 0x19bc083810b1362 0x1bcc44186fd0c5e))) (q (q (w 0x16441fe82c701de 0xa5c5b9400f8026 0x234c60182930ac6 0x42c54389b10162) (w 0xb1c077800f020e 0x220c37e862f0cde 0x16e2007c5910de6 0x2c0078013085e)) (q (w 0x3e025800d801a 0xac03281b50121 0x2f5c2bb802d0033 0x14bc5588025057e) (w 0x3441c800b10ba 0xd4438800f003a 0x214c063852f029e 0x20e4005885d0b06))))) (q (q (q (q (w 0x6200ec003001a 0x2a6410e84d70aee 0x654050401986c2 0x148c02988f30022) (w 0x3cc160802902c2 0x7b4114822f1176 0x21941908b891ae6 0x14f41b0886d023e)) (q (w 0x7429d80a90b8e 0x21c406680190b42 0xc4c005885d1072 0x4600687f10ed2) (w 0x12342498aeb1455 0x18a42ca8a7f1362 0x19fc44283b7117e 0x39c00886770cf6))) (q (q (w 0x1fc443282c70ed2 0x74436800b0c32 0x1b22008c00f001a 0x284a00ccaeb0a12) (w 0x19e4442888b14c6 0x123424980eb0cee 0x643b4845301ce 0xb1c00885ad0be2)) (q (w 0x160c3f8885310ca 0x1274005861910ba 0x3c006801d10da 0x3441c81030006) (w 0x1da41898afa801f 0x10942148619029e 0x1d1c41c800b0fe2 0x33d4007c00d001e)))) (q (q (q (w 0x342a08011801a 0x5c0cd85d0803b 0x160c29785e70772 0x2c008884710ba) (w 0x12545cd4017801a 0x19e40ba80050a12 0x9a00fc0ef0cee 0x6c1be8b8506ba)) (q (w 0x25c03e807f008e 0xf7c09d807b012a 0x8a411e87231176 0x2174432801f1712) (w 0x10640118011108e 0x7430c81330e8e 0x21b400788530016 0x1fc43b48313002e))) (q (q (w 0x1fea006c003001a 0x1444585090552 0x19dc33c81751106 0x1607783e7064a) (w 0xc25580070025 0x71c0ce80d6801f 0x162c0b380c902be 0x10c00740118326)) (q (w 0x4437b400f801a 0x21740c9891700de 0x402008c1670192 0x161c05280e10082) (w 0x202c01f81610022 0x32442e8193122e 0x2c007800d02ce 0x202c01f8161033a)))))) (q (q (q (q (q (w 0x3c42e85870326 0x2c00680c902ce 0x7d2006c4330017 0x34007c435085a) (w 0x2c02e800d8016 0x218403c87668023 0xb1c000885110b6 0x17c3cf800d0022)) (q (w 0x2a00bc0030016 0x345c417401b885a 0x136c010c003003b 0x12011c0170036) (w 0x8d419b86531926 0x4c4077848b091e 0xb1c005858f0046 0x6428184530f22))) (q (q (w 0x4400b801b0042 0x136c0a44005801a 0x163c00d8021000a 0x402280170016) (w 0xc005805f0f3e 0x5e0018d68800b 0x210441680510eb9 0x10b400b8435107e)) (q (w 0x1400682c70002 0x2c6b580110016 0x358441b4005800a 0x2c02f879f085a) (w 0x34c092817c8023 0x2c02f858f005a 0x208200bc0050062 0x4255800701f2)))) (q (q (q (w 0xc008800b000a 0x4421680ba800f 0x66001800b0002 0xbb200dc0031a2d) (w 0x136c39f8a610c1a 0x19c00c801b0a06 0x5c0fd8001085a 0x2c0028011024e)) (q (w 0x56a003c00707fa 0x1cec67d82eb002a 0x1604064805f086a 0x49c04c8017001a) (w 0x1c005858f000a 0xcc02a89c2800b 0x2b7c0778083150e 0x220c003c003000a))) (q (q (w 0x2e340866f0c5e 0x5e40bf80071901 0x2bc404d86ed06aa 0x26c4004825b07da) (w 0x19bc34081070d76 0x1bcc44186fd0c5e 0x1456f80ef0b22 0x21a43c040078006)) (q (w 0x1c35d80b9009e 0x1bf43178681020e 0x1456f80ef0b22 0x2b7c04f82c70006) (w 0x146418003000a 0x1bca003c0570006 0x164401786fd0016 0x211443087ef039a))))) (q (q (q (q (w 0x2b7a003c58f000e 0x1cbc004c0050006 0x1c44a80070017 0x2b7c2488116800f) (w 0x1c0848003000a 0x22540058007800a 0x52a003c42f000e 0x29e2003c007001e)) (q (w 0x2e0018005034a 0x2b7c0a74007800e 0x1a006c0050006 0x33d4006400f87fa) (w 0x360078013108e 0x32008c00b10d9 0x4c00840158852 0x1644d44011801e))) (q (q (w 0x2194028885d003e 0x1c009881310a6 0x2a143b48003001e 0x4c3f880c102e2) (w 0x5e0088007001e 0xf74078852f02a9 0x5400b8b430bce 0x14006801310a6)) (q (w 0x360088003001e 0x2c422400f885a 0x20bc0f1884a8023 0x19c000884d107a) (w 0x1c002800d001e 0x35416384df0006 0x4e002800d0bc6 0x4c41f80bf0261)))) (q (q (w 0x3c033858f0002 0x342f180d5058e 0x3541b88007000a 0x1600685e3001e) (w 0xc007801d1079 0x124426d87668007 0x1400180110012 0x4005885a8007)) (q (w 0x60028003001a 0x84350019 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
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
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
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
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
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
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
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
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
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
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h12 h16 h28 h32 h44 h47 h52 h58 h59 h64 h79 h100 h108 h122 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u111 := (R u47 Z2382 47)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u63 := (R u127 Z3211 127)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2752600 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4087,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1107 85),(R (R Z2138 u44 44) u58 58),Z3326⟩,⟨(R Z296 u69 69),Z1331,Z2376,Z3619⟩,⟨(R (R Z560 u76 76) u79 79),(R Z1547 u96 96),Z2753,Z3868⟩,⟨Z953,(R u37 Z1875 37),(R u121 Z3029 121),Z3995⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4117,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u85 Z1168 85),Z2211,Z3403⟩,⟨(R u65 Z434 65),Z1381,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3689⟩,⟨Z688,(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),Z2798,Z3911⟩,⟨Z988,(R u37 Z1912 37),(R u127 (R u121 Z3132 121) 127),Z4012⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4135,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1214,(R u101 Z2307 101),Z3495⟩,⟨(R u12 Z474 12),Z1447,(R (R Z2591 u116 116) u122 122),Z3754⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z1735 u36 36),Z2855,Z3955⟩,⟨Z1036,(R Z2009 u111 111),(R Z3205 u122 122),Z4032⟩⟩,⟨⟨⟨(R u12 Z152 12),Z4154,(R u12 Z152 12),(R u12 Z152 12)⟩,(R u121 Z1271 121),Z2348,Z3564⟩,⟨(R u12 Z515 12),(R u32 Z1511 32),(R u52 Z2652 52),Z3816⟩,⟨Z920,(R u100 Z1799 100),(R u57 Z2925 57),(R Z3974 u79 79)⟩,⟨(R u85 Z1068 85),(R u100 Z2056 100),(R u127 Z3293 127),Z4054⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4091,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1112 85),(R (R Z2143 u44 44) u58 58),Z3333⟩,⟨Z366,(R Z1339 u122 122),Z2381,Z3639⟩,⟨(R (R (R u12 Z589 12) u28 28) u44 44),(R Z1552 u96 96),Z2770,Z3875⟩,⟨Z962,(R u101 Z1891 101),(R u121 Z3039 121),Z3999⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4121,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1182,(R u108 (R u100 Z2254 100) 108),Z3434⟩,⟨(R u65 Z447 65),Z1390,(R u121 Z2516 121),Z3708⟩,⟨(R Z694 u16 16),Z1659,Z2804,Z3941⟩,⟨Z1001,(R u101 Z1936 101),(R u127 (R u121 Z3144 121) 127),Z4018⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4139,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1224,Z2329,Z3501⟩,⟨Z484,(R u21 Z1461 21),(R u52 Z2604 52),Z3759⟩,⟨(R u85 (R u65 Z862 65) 85),(R u100 Z1753 100),Z2875,Z3959⟩,⟨(R Z1040 u116 116),Z2025,(R Z3210 u122 122),Z4039⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4158,(R u100 Z174 100),(R u100 Z174 100)⟩,Z1282,Z2359,Z3572⟩,⟨(R u12 Z519 12),(R u32 Z1515 32),(R u52 Z2660 52),Z3830⟩,⟨Z924,Z1810,(R u121 Z2936 121),(R Z3978 u79 79)⟩,⟨Z1076,(R u57 Z2070 57),Z3301,Z4058⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4096,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1140 21),Z2152,Z3340⟩,⟨(R Z379 u16 16),(R (R Z1364 u28 28) u59 59),(R u47 Z2389 47),Z3649⟩,⟨Z619,(R u32 Z1558 32),Z2790,Z3881⟩,⟨Z970,(R u101 Z1898 101),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z4003⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4126,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u32 Z1193 32),(R u108 Z2261 108),Z3441⟩,⟨(R u12 Z460 12),Z1422,(R u52 Z2554 52),Z3715⟩,⟨Z723,(R u37 (R u1 Z1678 1) 37),Z2838,Z3945⟩,⟨(R Z1010 u28 28),(R u101 Z1941 101),(R (R Z3179 u58 58) u64 64),Z4024⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4144,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1235,Z2340,Z3517⟩,⟨Z502,(R u85 Z1488 85),(R Z2641 u116 116),Z3763⟩,⟨Z883,Z1758,Z2901,(R Z3964 u79 79)⟩,⟨(R u21 Z1052 21),(R u100 Z2042 100),(R u127 (R Z3258 u111 111) 127),Z4043⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4165,(R u100 Z183 100),(R u100 Z183 100)⟩,(R (R Z1311 u28 28) u58 58),Z2367,Z3602⟩,⟨Z524,Z1525,(R u52 (R Z2672 u36 36) 52),Z3854⟩,⟨Z929,(R u100 Z1848 100),(R u121 Z2940 121),Z3983⟩,⟨(R u21 Z1080 21),(R u121 Z2096 121),(R Z3316 u96 96),Z4062⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4100,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1157 85),Z2170,Z3378⟩,⟨Z406,Z1369,(R (R u47 Z2406 47) u63 63),Z3665⟩,⟨Z650,(R u127 Z1592 127),Z2794,Z3907⟩,⟨Z981,(R u37 Z1908 37),Z3105,Z4008⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4130,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u32 Z1200 32),Z2276,Z3467⟩,⟨(R u12 Z470 12),(R (R Z1441 u76 76) u96 96),Z2574,Z3724⟩,⟨(R Z745 u16 16),(R u101 (R u65 Z1704 65) 101),Z2842,Z3951⟩,⟨Z1023,(R u101 Z1985 101),Z3194,Z4028⟩⟩,⟨⟨⟨Z139,Z4149,Z139,Z139⟩,(R u57 Z1248 57),Z2344,Z3524⟩,⟨(R Z507 u76 76),(R u32 Z1501 32),Z2646,Z3794⟩,⟨Z900,Z1785,Z2909,(R Z3970 u79 79)⟩,⟨(R u85 Z1062 85),(R u100 Z2049 100),(R u127 (R Z3262 u111 111) 127),Z4047⟩⟩,⟨⟨(R Z271 u5 5),Z1316,Z2372,Z3615⟩,⟨Z532,Z1543,(R u101 (R u85 Z2736 85) 101),Z3861⟩,⟨Z936,(R u108 (R u100 Z1859 100) 108),(R u121 Z2944 121),Z3989⟩,⟨(R u21 Z1086 21),(R u121 Z2109 121),Z3321,Z4083⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4088,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1108 85),(R (R Z2140 u44 44) u58 58),Z3327⟩,⟨Z336,(R Z1336 u122 122),Z2377,Z3620⟩,⟨(R (R (R u12 Z586 12) u16 16) u28 28),(R Z1548 u96 96),Z2764,Z3872⟩,⟨Z954,(R u37 (R Z1888 u5 5) 37),(R u127 (R u121 Z3036 121) 127),Z3996⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4118,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1170 85),(R Z2222 u111 111),Z3417⟩,⟨(R u65 Z440 65),Z1384,(R Z2485 u111 111),Z3694⟩,⟨Z689,(R (R u32 (R Z1630 u16 16) 32) u64 64),Z2799,Z3915⟩,⟨Z989,(R u37 Z1913 37),(R u121 Z3137 121),Z4013⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4136,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1215,(R u101 Z2311 101),Z3496⟩,⟨(R u12 Z475 12),(R u21 Z1449 21),(R Z2592 u122 122),Z3756⟩,⟨(R u21 (R u1 Z842 1) 21),(R u100 Z1749 100),Z2859,Z3956⟩,⟨(R Z1037 u116 116),Z2011,(R Z3206 u122 122),Z4034⟩⟩,⟨⟨⟨(R u12 Z155 12),Z4155,(R u12 Z155 12),(R u12 Z155 12)⟩,(R u121 Z1274 121),Z2353,Z3566⟩,⟨(R u12 Z516 12),(R u32 Z1512 32),(R u52 Z2654 52),Z3817⟩,⟨Z921,(R u100 Z1800 100),(R u57 Z2928 57),(R Z3975 u79 79)⟩,⟨(R u85 Z1069 85),Z2057,(R u127 Z3295 127),Z4055⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4092,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1129,(R u108 Z2144 108),Z3334⟩,⟨Z369,(R Z1340 u122 122),(R u47 Z2383 47),Z3641⟩,⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),Z1553,Z2771,Z3876⟩,⟨Z967,(R u101 Z1894 101),(R u121 Z3040 121),Z4000⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4122,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u32 Z1187 32),(R u108 Z2255 108),Z3436⟩,⟨(R u65 Z449 65),Z1391,Z2537,Z3710⟩,⟨(R Z697 u16 16),(R u37 (R u1 Z1666 1) 37),Z2806,Z3942⟩,⟨(R u52 Z1002 52),(R u101 Z1937 101),(R u121 Z3150 121),Z4020⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4141,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1227,Z2330,Z3505⟩,⟨Z491,(R u85 Z1475 85),Z2610,Z3760⟩,⟨(R u85 (R u65 Z868 65) 85),(R u100 Z1754 100),(R Z2883 u64 64),(R Z3961 u79 79)⟩,⟨(R Z1041 u116 116),Z2026,(R u127 Z3241 127),Z4040⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4159,(R u100 Z177 100),(R u100 Z177 100)⟩,Z1288,Z2361,Z3574⟩,⟨(R u12 Z520 12),(R u32 Z1516 32),(R u52 Z2662 52),Z3832⟩,⟨Z925,Z1811,(R u121 Z2937 121),(R Z3979 u79 79)⟩,⟨(R u21 Z1077 21),(R u57 Z2074 57),Z3302,Z4059⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4097,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1143 21),(R u108 Z2154 108),Z3341⟩,⟨Z402,(R (R Z1365 u28 28) u59 59),(R u47 Z2391 47),Z3651⟩,⟨Z621,(R u32 Z1559 32),Z2791,Z3896⟩,⟨Z971,(R u101 (R Z1904 u69 69) 101),(R u108 Z3088 108),Z4004⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4127,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u32 Z1196 32),(R u108 (R u100 Z2263 100) 108),Z3454⟩,⟨(R u12 Z462 12),Z1424,(R u52 Z2557 52),Z3716⟩,⟨Z736,(R u101 (R u65 Z1692 65) 101),Z2839,Z3947⟩,⟨Z1016,(R u47 (R u37 Z1960 37) 47),(R (R Z3180 u58 58) u64 64),Z4025⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4145,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u57 Z1239 57),Z2341,Z3519⟩,⟨Z503,(R u85 Z1490 85),(R Z2642 u116 116),Z3764⟩,⟨Z894,Z1763,(R Z2906 u116 116),(R Z3965 u79 79)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u100 Z2043 100),(R u127 Z3259 127),Z4044⟩⟩,⟨⟨(R u100 Z186 100),(R (R Z1312 u28 28) u58 58),Z2369,Z3610⟩,⟨Z528,Z1532,(R u37 (R u21 Z2710 21) 37),Z3858⟩,⟨Z930,(R u108 (R u100 Z1849 100) 108),(R u121 Z2941 121),Z3984⟩,⟨(R u21 Z1081 21),(R u121 Z2100 121),Z3317,Z4063⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4114,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1159 85),(R u47 Z2188 47),Z3380⟩,⟨(R u1 Z408 1),Z1372,(R (R u47 Z2408 47) u63 63),Z3666⟩,⟨Z651,(R u127 Z1597 127),Z2795,Z3908⟩,⟨Z982,(R u37 Z1909 37),(R u57 Z3111 57),Z4009⟩⟩,⟨⟨⟨Z88,Z4131,Z88,Z88⟩,Z1201,(R u47 (R u37 Z2278 37) 47),Z3488⟩,⟨(R u12 Z471 12),(R (R Z1443 u76 76) u96 96),Z2586,Z3746⟩,⟨Z818,Z1712,(R u127 Z2849 127),Z3952⟩,⟨Z1026,(R u101 Z1987 101),Z3198,Z4029⟩⟩,⟨⟨⟨Z141,Z4150,Z141,Z141⟩,(R u57 Z1251 57),Z2345,Z3525⟩,⟨(R Z509 u76 76),(R u32 Z1503 32),(R u52 Z2648 52),Z3795⟩,⟨Z901,(R Z1788 u36 36),(R Z2910 u116 116),(R Z3971 u79 79)⟩,⟨(R u85 Z1064 85),Z2051,(R u127 (R Z3263 u111 111) 127),Z4048⟩⟩,⟨⟨Z284,Z1322,Z2373,Z3616⟩,⟨Z554,Z1544,(R u101 (R u85 Z2742 85) 101),Z3863⟩,⟨Z941,(R u108 (R u100 Z1862 100) 108),(R (R u121 Z2945 121) u122 122),Z3990⟩,⟨(R u85 Z1103 85),Z2112,Z3322,Z4084⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4089,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1109 85),(R (R Z2141 u44 44) u58 58),Z3328⟩,⟨Z359,(R Z1337 u122 122),Z2378,Z3632⟩,⟨(R (R (R u12 Z587 12) u16 16) u44 44),(R Z1549 u96 96),Z2767,Z3873⟩,⟨Z956,(R u101 Z1889 101),(R u127 (R u121 Z3037 121) 127),Z3997⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4119,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1171 85),(R u108 (R u100 Z2251 100) 108),Z3432⟩,⟨(R u65 Z441 65),Z1388,Z2488,Z3696⟩,⟨Z690,(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),Z2802,Z3916⟩,⟨Z990,(R u101 Z1933 101),(R u121 Z3138 121),Z4014⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4137,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1220,(R u101 Z2320 101),Z3498⟩,⟨Z478,(R u21 Z1452 21),(R (R Z2593 u116 116) u122 122),Z3757⟩,⟨(R u21 (R u1 Z847 1) 21),(R u100 Z1750 100),(R u52 Z2871 52),Z3957⟩,⟨(R Z1038 u116 116),Z2019,(R Z3207 u122 122),Z4036⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4156,(R u12 Z158 12),(R u12 Z158 12)⟩,(R u121 Z1277 121),Z2354,Z3569⟩,⟨(R u12 Z517 12),(R u32 Z1513 32),(R u52 Z2656 52),Z3823⟩,⟨Z922,(R u100 Z1801 100),(R (R (R u57 Z2929 57) u58 58) u59 59),(R Z3976 u79 79)⟩,⟨(R u85 Z1073 85),Z2064,(R u127 Z3296 127),Z4056⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4093,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1130 21),(R u108 Z2147 108),Z3337⟩,⟨Z372,Z1341,(R u47 Z2386 47),Z3644⟩,⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),(R u32 Z1554 32),Z2773,Z3878⟩,⟨Z968,(R u101 Z1895 101),(R u121 Z3041 121),Z4001⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4124,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u32 Z1190 32),(R u108 (R u100 Z2257 100) 108),Z3437⟩,⟨(R u65 Z450 65),Z1392,Z2541,Z3712⟩,⟨Z719,(R u37 (R u1 Z1672 1) 37),Z2816,Z3943⟩,⟨(R u52 Z1005 52),(R u101 Z1938 101),Z3158,Z4021⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4142,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1230 u96 96),Z2332,Z3508⟩,⟨Z492,(R u85 Z1481 85),Z2636,Z3761⟩,⟨(R u85 (R u65 Z873 65) 85),Z1755,Z2894,(R Z3962 u79 79)⟩,⟨(R u21 Z1046 21),Z2031,(R u127 Z3246 127),Z4041⟩⟩,⟨⟨⟨Z179,Z4162,Z179,Z179⟩,(R Z1309 u28 28),Z2362,Z3578⟩,⟨(R u12 Z521 12),Z1518,(R u52 Z2665 52),Z3833⟩,⟨Z927,Z1817,(R u121 Z2938 121),Z3981⟩,⟨(R u21 Z1078 21),(R u57 Z2080 57),Z3304,Z4060⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4098,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 Z1145 21),(R u108 Z2156 108),Z3351⟩,⟨Z404,(R (R Z1366 u28 28) u59 59),(R u47 Z2395 47),Z3661⟩,⟨Z622,(R u32 Z1561 32),Z2792,Z3901⟩,⟨Z972,Z1905,(R u108 Z3097 108),Z4006⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4128,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u32 Z1197 32),(R u108 (R u100 Z2266 100) 108),Z3456⟩,⟨(R u12 Z463 12),Z1429,Z2560,Z3718⟩,⟨(R u47 Z740 47),(R u101 (R u65 Z1698 65) 101),(R u127 Z2840 127),Z3948⟩,⟨Z1017,(R u47 (R u37 Z1969 37) 47),(R (R Z3181 u58 58) u64 64),Z4026⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4146,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u57 Z1242 57),Z2342,Z3521⟩,⟨Z504,Z1496,(R Z2644 u116 116),Z3774⟩,⟨Z897,Z1765,(R Z2907 u116 116),(R Z3967 u79 79)⟩,⟨(R u85 Z1060 85),(R u100 Z2044 100),(R u127 (R Z3260 u111 111) 127),Z4045⟩⟩,⟨⟨Z262,(R Z1313 u58 58),Z2370,Z3613⟩,⟨Z529,Z1533,(R u37 (R u21 Z2719 21) 37),Z3859⟩,⟨Z932,(R u108 (R u100 Z1853 100) 108),(R u121 Z2942 121),Z3985⟩,⟨(R u21 Z1083 21),(R u121 Z2102 121),Z3318,Z4081⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4115,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1166 85),(R (R Z2194 u44 44) u59 59),Z3395⟩,⟨(R u1 Z421 1),Z1373,Z2435,Z3668⟩,⟨(R (R Z670 u69 69) u79 79),(R (R Z1600 u79 79) u96 96),Z2796,Z3909⟩,⟨Z983,(R u37 Z1910 37),(R u57 Z3112 57),Z4010⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4133,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u32 Z1202 32),(R u47 (R u37 Z2287 37) 47),Z3489⟩,⟨(R u12 Z472 12),(R (R Z1445 u76 76) u96 96),(R (R Z2588 u116 116) u122 122),Z3750⟩,⟨(R (R (R Z828 u76 76) u79 79) u96 96),Z1729,(R u127 Z2850 127),Z3953⟩,⟨Z1027,(R u101 Z1996 101),Z3199,Z4030⟩⟩,⟨⟨⟨(R u12 Z146 12),Z4151,(R u12 Z146 12),(R u12 Z146 12)⟩,(R u121 Z1265 121),Z2346,Z3546⟩,⟨Z512,(R u32 Z1504 32),(R u52 Z2649 52),Z3810⟩,⟨Z903,(R u100 Z1797 100),(R Z2911 u116 116),(R Z3972 u79 79)⟩,⟨(R u85 Z1065 85),(R u100 Z2054 100),(R u127 Z3291 127),Z4051⟩⟩,⟨⟨Z287,Z1325,Z2374,Z3617⟩,⟨Z558,Z1545,(R u101 (R u85 Z2745 85) 101),Z3864⟩,⟨Z944,(R (R u100 Z1867 100) u116 116),(R u127 (R u121 Z3026 121) 127),Z3991⟩,⟨(R u85 Z1104 85),Z2117,Z3323,Z4085⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4090,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u85 Z1111 85),(R Z2142 u58 58),Z3331⟩,⟨Z365,(R Z1338 u122 122),Z2379,Z3635⟩,⟨(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),(R Z1550 u96 96),Z2768,Z3874⟩,⟨Z959,(R u101 Z1890 101),(R u127 (R u121 Z3038 121) 127),Z3998⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4120,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1180,(R u108 Z2252 108),Z3433⟩,⟨(R u65 Z443 65),Z1389,Z2511,Z3707⟩,⟨Z691,(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),Z2803,(R Z3940 u79 79)⟩,⟨(R u52 Z999 52),(R u101 Z1934 101),(R u127 (R u121 Z3143 121) 127),Z4017⟩⟩,⟨⟨⟨Z113,Z4138,Z113,Z113⟩,Z1221,(R Z2325 u111 111),Z3500⟩,⟨Z479,(R u21 Z1456 21),Z2594,Z3758⟩,⟨(R u21 (R u1 Z849 1) 21),(R u100 Z1752 100),(R u52 Z2872 52),Z3958⟩,⟨(R Z1039 u116 116),Z2020,(R Z3209 u122 122),Z4037⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4157,(R Z164 u36 36),(R Z164 u36 36)⟩,(R u121 Z1280 121),Z2358,Z3570⟩,⟨(R u12 Z518 12),(R u32 Z1514 32),(R u52 Z2658 52),Z3829⟩,⟨Z923,Z1808,(R u121 Z2935 121),(R Z3977 u79 79)⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u57 Z2067 57),(R u127 Z3298 127),Z4057⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4095,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 Z1131 21),Z2150,Z3339⟩,⟨(R Z378 u16 16),(R (R Z1363 u28 28) u59 59),(R u47 Z2387 47),Z3645⟩,⟨Z618,(R u32 Z1556 32),Z2776,Z3879⟩,⟨Z969,(R u101 Z1896 101),Z3052,Z4002⟩⟩,⟨⟨⟨Z61,Z4125,Z61,Z61⟩,(R u32 Z1191 32),(R u108 (R u100 Z2260 100) 108),Z3439⟩,⟨Z459,Z1393,(R u52 Z2553 52),Z3713⟩,⟨Z722,(R u37 (R u1 Z1677 1) 37),(R u127 Z2837 127),Z3944⟩,⟨(R u52 Z1008 52),(R u101 Z1939 101),Z3178,Z4023⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4143,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1232 u96 96),Z2335,Z3515⟩,⟨Z495,(R u85 Z1482 85),Z2639,Z3762⟩,⟨(R u85 (R u65 Z875 65) 85),Z1757,Z2900,(R Z3963 u79 79)⟩,⟨(R u21 Z1048 21),(R Z2034 u36 36),(R u127 Z3252 127),Z4042⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4163,(R u100 Z180 100),(R u100 Z180 100)⟩,(R (R Z1310 u28 28) u58 58),Z2365,Z3579⟩,⟨(R u12 Z522 12),Z1519,(R u52 (R Z2670 u36 36) 52),Z3835⟩,⟨Z928,(R u108 (R u100 Z1846 100) 108),(R u121 Z2939 121),Z3982⟩,⟨(R u21 Z1079 21),(R u121 Z2093 121),Z3307,Z4061⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4099,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1156 85),(R Z2168 u122 122),Z3352⟩,⟨Z405,Z1368,(R u47 Z2400 47),Z3663⟩,⟨(R Z642 u5 5),(R Z1579 u63 63),Z2793,Z3902⟩,⟨Z980,(R u37 Z1906 37),(R (R Z3100 u116 116) u122 122),Z4007⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4129,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u32 Z1199 32),(R u108 (R Z2272 u76 76) 108),Z3458⟩,⟨Z469,Z1435,(R Z2566 u58 58),Z3722⟩,⟨(R u47 Z743 47),(R u101 (R u65 Z1703 65) 101),(R u127 Z2841 127),Z3950⟩,⟨Z1020,(R u47 (R u37 Z1973 37) 47),(R (R Z3184 u58 58) u64 64),Z4027⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4148,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u57 Z1245 57),Z2343,Z3522⟩,⟨Z505,Z1500,(R Z2645 u116 116),Z3776⟩,⟨Z898,Z1782,(R Z2908 u116 116),(R Z3968 u79 79)⟩,⟨(R u85 Z1061 85),Z2045,(R u127 (R Z3261 u111 111) 127),Z4046⟩⟩,⟨⟨(R Z270 u5 5),(R (R Z1314 u28 28) u58 58),Z2371,Z3614⟩,⟨Z531,Z1536,(R u37 (R u21 Z2720 21) 37),Z3860⟩,⟨Z934,(R u108 (R u100 Z1855 100) 108),(R u121 Z2943 121),Z3986⟩,⟨(R u21 Z1085 21),(R u121 Z2106 121),Z3319,Z4082⟩⟩⟩,⟨⟨⟨⟨Z35,Z4116,Z35,Z35⟩,(R u85 Z1167 85),(R u108 Z2198 108),Z3399⟩,⟨Z429,Z1378,(R u47 Z2437 47),Z3670⟩,⟨Z671,(R (R u32 (R Z1628 u28 28) 32) u64 64),Z2797,Z3910⟩,⟨Z985,(R u37 Z1911 37),(R Z3129 u63 63),Z4011⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4134,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1205,(R u47 (R u37 Z2291 37) 47),Z3491⟩,⟨(R u12 Z473 12),(R (R Z1446 u76 76) u96 96),(R (R Z2589 u116 116) u122 122),Z3752⟩,⟨Z830,Z1732,Z2851,Z3954⟩,⟨Z1029,(R u101 Z2000 101),Z3204,Z4031⟩⟩,⟨⟨⟨(R u12 Z149 12),Z4152,(R u12 Z149 12),(R u12 Z149 12)⟩,(R u121 Z1268 121),Z2347,Z3563⟩,⟨(R u12 Z513 12),Z1507,(R u52 Z2651 52),Z3813⟩,⟨Z906,(R u100 Z1798 100),(R u57 Z2924 57),(R Z3973 u79 79)⟩,⟨(R u85 Z1066 85),(R u100 Z2055 100),(R u127 Z3292 127),Z4052⟩⟩,⟨⟨Z288,Z1328,Z2375,Z3618⟩,⟨(R (R Z559 u76 76) u79 79),Z1546,(R u101 (R u85 Z2746 85) 101),Z3866⟩,⟨Z945,(R u37 Z1873 37),(R u121 Z3027 121),Z3992⟩,⟨(R u85 Z1106 85),Z2135,Z3325,Z4086⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
