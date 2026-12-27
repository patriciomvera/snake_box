import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s2613087 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 131953610063926) (lf 286725) (lf 286725)) (lf 100616656707719) (lf 6241787981) (lf 141303419248833)) (node (node (lf 84122371432581) (lf 138554572243056) (lf 84122371432581) (lf 84122371432581)) (lf 16040452263) (lf 52232641372183) (lf 3359031)) (node (lf 47832446984211) (lf 34638307581975) (lf 1941669) (lf 3244399)) (node (lf 104464343318670) (lf 12819292335) (lf 1657386792527724592) (lf 11274616867))) (node (node (node (lf 4630585349) (lf 14362001475) (lf 4630585349) (lf 4630585349)) (lf 1333088032240467976) (lf 7449747535) (lf 3383707)) (node (lf 113809185431687) (lf 62126769446929) (lf 136354006220952) (lf 3227973)) (node (lf 12282159239) (lf 12685107379) (lf 1892521) (lf 3187075)) (node (lf 15100813465) (lf 1597507) (lf 1728691) (lf 15033720928))) (node (node (node (lf 4764803079) (lf 15033172052) (lf 4764803079) (lf 4764803079)) (lf 1532067) (lf 6510223437) (lf 3473689)) (node (lf 1543675923) (lf 132503030800529) (lf 68725987057749) (lf 3473749)) (node (lf 720660063086346376) (lf 139101174472891) (lf 68727060930605) (lf 92368640737296)) (node (lf 811043) (lf 5839118407) (lf 1711436586065690716) (lf 11274838056))) (node (node (node (lf 22541129293831) (lf 15772418144) (lf 22541129293831) (lf 22541129293831)) (lf 15906218125) (lf 1728595) (lf 3506473)) (node (lf 10182981044251920580612) (lf 6863008549520194945170) (lf 53332689952801) (lf 3490145)) (node (lf 14832607387) (lf 35738356244535) (lf 13503521126143666798638) (lf 10939990040)) (node (lf 12148121765) (lf 180325276237892) (lf 17249050873) (lf 117659824472116)))) (node (node (node (node (lf 9518817198302440767492) (lf 13087801408) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 127005875364007) (lf 14027432133) (lf 3195139)) (node (lf 756683911430455428) (lf 8781505959783715618958) (lf 1540282755446259734) (lf 3522871)) (node (lf 10268893331) (lf 1396149973036613654) (lf 1612349146651181126) (lf 3408241)) (node (lf 35736342700049) (lf 35738356260913) (lf 1007715) (lf 12214255651))) (node (node (node (lf 9463472261) (lf 15435874371) (lf 9463472261) (lf 9463472261)) (lf 11342749833) (lf 100949364644900102929432590) (lf 3490065)) (node (lf 13892706439) (lf 132503030849705) (lf 6376087635) (lf 3457353)) (node (lf 7896026202252887867526) (lf 9224227824150620029082) (lf 2039977) (lf 3342715)) (node (lf 10805780625) (lf 811075) (lf 2056315) (lf 1925155))) (node (node (node (lf 9597689991) (lf 16107044948) (lf 9597689991) (lf 9597689991)) (lf 4094042157) (lf 6510223377) (lf 3244321)) (node (lf 12013756563) (lf 8855301943827363070096) (lf 16980353243) (lf 3408215)) (node (lf 972865490711134344) (lf 106115557138605) (lf 16175177901) (lf 9664225296)) (node (lf 1859747) (lf 6912794631) (lf 141304224653533) (lf 123156577386536))) (node (node (node (lf 13745036271621) (lf 15435915366) (lf 13745036271621) (lf 13745036271621)) (lf 4228243495) (lf 6107619411) (lf 3244331)) (node (lf 12147925139) (lf 33538661720085) (lf 1585320401457250336) (lf 3228003)) (node (lf 990895282853200020) (lf 106115691405495) (lf 16175194287) (lf 105563317338136)) (node (lf 1368103) (lf 180325276221448) (lf 17249018097) (lf 131953475846196)))) (node (node (node (node (lf 1335431) (lf 126456722931776) (lf 1335431) (lf 1335431)) (lf 8486322024707362447522) (lf 14832738501) (lf 3293443)) (node (lf 11611021453) (lf 62126769446959) (lf 118761685827734) (lf 3375425)) (node (lf 12282175639) (lf 104465887019158) (lf 13208364209366475784230) (lf 3506545)) (node (lf 1297071879269580816) (lf 1441187619047702560) (lf 811059) (lf 548899))) (node (node (node (lf 11074117765) (lf 1597547) (lf 11074117765) (lf 11074117765)) (lf 483363) (lf 16040714439) (lf 3277077)) (node (lf 79724190736521) (lf 106114751766697) (lf 14832853147) (lf 3195211)) (node (lf 18143619768329) (lf 68723570860085) (lf 909419) (lf 3441021)) (node (lf 15100813457) (lf 1859779) (lf 2072827) (lf 16107462768))) (node (node (node (lf 10134610055) (lf 126458199326806) (lf 10134610055) (lf 10134610055)) (lf 7315365933) (lf 123709085573265) (lf 3309861)) (node (lf 29138736029715) (lf 3557187603) (lf 1135030266232520908) (lf 3539287)) (node (lf 1532059) (lf 139101174472877) (lf 16980484269) (lf 123154966773776)) (node (lf 10773096719422698307588) (lf 118211393151111) (lf 1139548160517701820) (lf 131952670539816))) (node (node (node (lf 22541666230281) (lf 138553901154406) (lf 22541666230281) (lf 22541666230281)) (lf 7449600047) (lf 981902380672499858) (lf 3178801)) (node (lf 12147925125) (lf 1387141674136010772) (lf 1153045214430691536) (lf 3457383)) (node (lf 12819112087) (lf 12953575607) (lf 8855513644349823500462) (lf 117657945423896)) (node (lf 56628540153895) (lf 1925325) (lf 17248952513) (lf 12214362166)))) (node (node (node (node (lf 873787397950718084) (lf 16644571200) (lf 873787397950718084) (lf 873787397950718084)) (lf 22542605918217) (lf 15906480269) (lf 3449251)) (node (lf 13758734477) (lf 62126769446957) (lf 136903762043033) (lf 3506497)) (node (lf 118209782161559) (lf 1531963) (lf 131407143297191) (lf 3424627)) (node (lf 1581217) (lf 1153027620231151776) (lf 2056403) (lf 1335380))) (node (node (node (lf 7231862348606289805445) (lf 2031811) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1925293) (lf 1712209) (lf 3326231)) (node (lf 7674638256168252850316) (lf 132504104607917) (lf 53332555817045) (lf 3440975)) (node (lf 1261025489527685128) (lf 68723570810925) (lf 1958123) (lf 3383707)) (node (lf 1335331) (lf 11953868503918561476612) (lf 2056379) (lf 16912769148))) (node (node (node (lf 13355901063) (lf 16644751446) (lf 13355901063) (lf 13355901063)) (lf 12684992677) (lf 132505178579089) (lf 3375401)) (node (lf 46730922074117) (lf 12550840499) (lf 1576312102422495310) (lf 3375457)) (node (lf 12684845205) (lf 16980091061) (lf 1957999) (lf 131951059927056)) (node (lf 99517145063557) (lf 5436399685) (lf 140754267521214) (lf 105565196386356))) (node (node (node (lf 79790579942186610048679940) (lf 2031851) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 11879702671) (lf 1531274456545771540) (lf 3424565)) (node (lf 47830433718291) (lf 846776247694688404) (lf 1153045214162190496) (lf 3244397)) (node (lf 12819030159) (lf 12819325111) (lf 1657386792662171696) (lf 15771828248)) (node (lf 56628540137479) (lf 1794243) (lf 141304224686305) (lf 123157516910646))))) (node (node (node (node (node (lf 155655) (lf 16644489270) (lf 155655) (lf 155655)) (lf 127005875314855) (lf 7315529805) (lf 9482761497348356702400)) (node (node (lf 92918464454789) (lf 16913465468) (lf 92918464454789) (lf 92918464454789)) (lf 12819226767) (lf 1540282755446358086) (lf 3408183)) (node (lf 47832446984199) (lf 1396149973036711974) (lf 129757540286628) (lf 3285391)) (node (lf 104464343285902) (lf 1564855) (lf 17248952559) (lf 11275624488))) (node (node (node (lf 2483200005) (lf 14362894422) (lf 2483200005) (lf 2483200005)) (lf 1333091880732508168) (lf 6375989319) (lf 3211529)) (node (lf 11745239183) (lf 91882494582086001678942224) (lf 136354476007576) (lf 3375433)) (node (lf 14429642887) (lf 12685107355) (lf 16712081639) (lf 3195259)) (node (lf 12953329809) (lf 565315) (lf 137454121795762) (lf 15435874339))) (node (node (node (lf 2617434119) (lf 15435874388) (lf 2617434119) (lf 2617434119)) (lf 1053944579064430754) (lf 7583965261) (lf 3490073)) (node (lf 5570224147) (lf 8855301943827497320616) (lf 68725987057741) (lf 3490133)) (node (lf 7969714099905612644488) (lf 12685107381) (lf 13429734148749316948012) (lf 98965710602256)) (node (lf 1351843) (lf 6912860231) (lf 1711436586065690684) (lf 13087604776))) (node (node (node (lf 22541666164743) (lf 131956428636256) (lf 22541666164743) (lf 22541666164743)) (lf 8707709976289488437388) (lf 5839167571) (lf 3522857)) (node (lf 10182981059645083369476) (lf 1482805) (lf 53332555735073) (lf 3514795)) (node (lf 14832607381) (lf 35738356211759) (lf 13503516619794991923246) (lf 92369177608216)) (node (lf 11611185285) (lf 1477224662940811272) (lf 17249050865) (lf 123157382692916)))) (node (node (node (node (lf 1106053) (lf 12885590080) (lf 1106053) (lf 1106053)) (lf 127005338427527) (lf 14832771277) (lf 3227907)) (node (lf 756688309476966532) (lf 1450033) (lf 118761685926086) (lf 3244349)) (node (lf 100615582834835) (lf 11437260579116744491030) (lf 1612349146651181094) (lf 3441009)) (node (lf 53328528744465) (lf 35738356260897) (lf 1007699) (lf 12215148598))) (node (node (node (lf 10000343173) (lf 15436636262) (lf 10000343173) (lf 10000343173)) (lf 792726454291169416) (lf 14027448519) (lf 3522833)) (node (lf 13892968591) (lf 106114751783057) (lf 8255168603) (lf 3490121)) (node (lf 1253401) (lf 1548349) (lf 16712081577) (lf 3375485)) (node (lf 12953329817) (lf 1614019) (lf 8389615707) (lf 1335403))) (node (node (node (lf 10134560903) (lf 2031700) (lf 10134560903) (lf 10134560903)) (lf 7315267629) (lf 7583965201) (lf 3326241)) (node (lf 14161240211) (lf 1466419) (lf 15101305037) (lf 3424599)) (node (lf 972865490711117960) (lf 12953559221) (lf 139104396091597) (lf 13087408144)) (node (lf 1351717) (lf 56630687948871) (lf 1153060609606910172) (lf 126455112319016))) (node (node (node (lf 22541666164741) (lf 15772467302) (lf 22541666164741) (lf 22541666164741)) (lf 3154436111) (lf 5839151123) (lf 3260715)) (node (lf 10268876933) (lf 1387141674136125476) (lf 1585320401323032608) (lf 3342691)) (node (lf 990895282853200012) (lf 12953575611) (lf 16040911055) (lf 10201096216)) (node (lf 30239724216359) (lf 12175328519692063703106) (lf 17249018081) (lf 16644472884)))) (node (node (node (node (lf 1597575) (lf 12885778496) (lf 1597575) (lf 1597575)) (lf 8486285992611741450374) (lf 13758931085) (lf 3326211)) (node (lf 13758505101) (lf 35737416605737) (lf 118211594469526) (lf 3408193)) (node (lf 14429659287) (lf 100617260679318) (lf 16040911047) (lf 3539313)) (node (lf 1297089471455625232) (lf 1441187619047604256) (lf 679987) (lf 1597475))) (node (node (node (lf 13221601413) (lf 16107044931) (lf 13221601413) (lf 13221601413)) (lf 10994736881380318609442) (lf 13893165199) (lf 3326229)) (node (lf 97316511015053) (lf 97318390276241) (lf 14698569883) (lf 3244363)) (node (lf 10330320810210796666888) (lf 35738221977645) (lf 876643) (lf 3473789)) (node (lf 15101075617) (lf 1613893) (lf 16980599003) (lf 2031651))) (node (node (node (lf 11208351879) (lf 14362173526) (lf 11208351879) (lf 11208351879)) (lf 11879686309) (lf 132505178595473) (lf 3211559)) (node (lf 46730922074131) (lf 3959873587) (lf 53332690034775) (lf 3211615)) (node (lf 1794203) (lf 16980123837) (lf 15906480301) (lf 126453501706256)) (node (lf 10773132750418740527108) (lf 127008023044231) (lf 1153060608667254972) (lf 16644374568))) (node (node (node (lf 1677860873) (lf 16107044971) (lf 1677860873) (lf 1677860873)) (lf 7449468943) (lf 51132995510293) (lf 3244337)) (node (lf 810731505810817156) (lf 103366241173668) (lf 1013430876934635680) (lf 3506535)) (node (lf 10403111055) (lf 12953575599) (lf 1974385) (lf 123155503644696)) (node (lf 56627600613383) (lf 1695939) (lf 17248821441) (lf 13087719478)))) (node (node (node (node (lf 1089541) (lf 138551351017536) (lf 1089541) (lf 1089541)) (lf 10920688686960707141640) (lf 8707854109071898083468) (lf 3514795)) (node (lf 1171471) (lf 35737416572945) (lf 136904298930329) (lf 3522881)) (node (lf 12282159251) (lf 4228358203) (lf 1071983720075411622) (lf 3539315)) (node (lf 1843361) (lf 9445602264933595480224) (lf 2056371) (lf 14362001443))) (node (node (node (lf 1105927) (lf 16912449603) (lf 1105927) (lf 1105927)) (lf 1433763) (lf 6510223439) (lf 3375385)) (node (lf 7674638256168252850312) (lf 132503030833297) (lf 68725987057755) (lf 3375445)) (node (lf 1261025489527668744) (lf 11658900734477227950124) (lf 2056427) (lf 83572547584016)) (node (lf 303139) (lf 13758931077) (lf 2072701) (lf 98967321215016))) (node (node (node (lf 13356032135) (lf 138552827412566) (lf 13356032135) (lf 13356032135)) (lf 11611185293) (lf 132506252353681) (lf 3408169)) (node (lf 46732801155093) (lf 12148170899) (lf 1843297) (lf 3408225)) (node (lf 14832328853) (lf 16980091053) (lf 62129856897103) (lf 16644177936)) (node (lf 12148088997) (lf 4765294601) (lf 17181917374) (lf 12080144436))) (node (node (node (lf 84122371432583) (lf 16912449643) (lf 84122371432583) (lf 84122371432583)) (lf 16040468655) (lf 1531270608053633044) (lf 3473717)) (node (lf 30238247673863) (lf 103366241058964) (lf 13060772241828601151522) (lf 3309933)) (node (lf 855771900466610318) (lf 12819325111) (lf 13577312605488510795824) (lf 131951596797976)) (node (lf 88859811084653856798556166) (lf 1053962173398220994) (lf 141304224686273) (lf 126456051843126))))) (node (node (node (node (node (lf 286727) (lf 138550679928886) (lf 286727) (lf 286727)) (lf 127004935774343) (lf 6241755205) (lf 3162371)) (node (lf 92919001325701) (lf 16040583343) (lf 1540282755446358038) (lf 3473719)) (node (lf 10256632912558071889926) (lf 1396149973036711958) (lf 1892455) (lf 3342703)) (node (lf 104463940632718) (lf 1564847) (lf 141303419363537) (lf 12080021539))) (node (node (node (lf 4630683653) (lf 15033172035) (lf 4630683653) (lf 4630683653)) (lf 1333091880732491784) (lf 7449731143) (lf 3244303)) (node (lf 13892722831) (lf 106114751783081) (lf 1794139) (lf 3408201)) (node (lf 14429905047) (lf 12819325083) (lf 2040049) (lf 3219847)) (node (lf 15100813457) (lf 581699) (lf 17249018073) (lf 15436374118))) (node (node (node (lf 4764917767) (lf 876628) (lf 4764917767) (lf 4764917767)) (lf 1417261) (lf 62128917192781) (lf 3522841)) (node (lf 82814444134824463330082835) (lf 8855234388183685070992) (lf 68725718556749) (lf 3539285)) (node (lf 972865490711134356) (lf 139100906021045) (lf 13429788191944845393964) (lf 100065222246416)) (node (lf 1368227) (lf 6912925767) (lf 1711436586065559612) (lf 11274977320))) (node (node (node (lf 1677795335) (lf 16644833376) (lf 1677795335) (lf 1677795335)) (lf 1433647) (lf 6107603027) (lf 3162411)) (node (lf 10268876947) (lf 33538661834789) (lf 1585320401457348688) (lf 3539297)) (node (lf 846764701211852940) (lf 1432179870104240174) (lf 16175194343) (lf 98966247473176)) (node (lf 12148056197) (lf 180324605132808) (lf 17249050849) (lf 126455917625396)))) (node (node (node (node (lf 1335429) (lf 117660629778496) (lf 1335429) (lf 1335429)) (lf 127005875298439) (lf 15906513101) (lf 3252619)) (node (lf 9731940485) (lf 35737416622121) (lf 118761685926038) (lf 3277119)) (node (lf 118207768879251) (lf 100617327796375) (lf 1612345298024710182) (lf 3457393)) (node (lf 53330676293657) (lf 35738356162593) (lf 1007667) (lf 12885426211))) (node (node (node (lf 11074084997) (lf 876611) (lf 11074084997) (lf 11074084997)) (lf 385069) (lf 16040730831) (lf 3522835)) (node (lf 927837190414786694) (lf 132504104607919) (lf 14832853203) (lf 3539273)) (node (lf 18143619768341) (lf 35738222026805) (lf 136355549855912) (lf 3391869)) (node (lf 15100813465) (lf 1630403) (lf 8389615675) (lf 1925283))) (node (node (node (lf 11208302727) (lf 16912449620) (lf 11208302727) (lf 11208302727)) (lf 4094009381) (lf 62128917192721) (lf 3178789)) (node (lf 7748434236364146507923) (lf 3691421747) (lf 16980386013) (lf 3473751)) (node (lf 1269787) (lf 139101174472885) (lf 139104396091565) (lf 9664364560)) (node (lf 29140078370853) (lf 56630687883271) (lf 1153060609606910140) (lf 11275165736))) (node (node (node (lf 1677795333) (lf 131956831289446) (lf 1677795333) (lf 1677795333)) (lf 7449468967) (lf 14698602707) (lf 3309867)) (node (lf 12147957909) (lf 1387141674136125460) (lf 141302345474265) (lf 3359079)) (node (lf 990895282853150860) (lf 106115691372719) (lf 16040911023) (lf 13087473688)) (node (lf 56628003282983) (lf 1695949) (lf 17249018049) (lf 138550545711156)))) (node (node (node (node (lf 1335443) (lf 15772155968) (lf 1335443) (lf 1335443)) (lf 1384489) (lf 15906611405) (lf 3350935)) (node (lf 11610988677) (lf 62125695672361) (lf 136904298930391) (lf 3440961)) (node (lf 100615582834823) (lf 104465886920854) (lf 16040911015) (lf 3359091)) (node (lf 1319065) (lf 1441187618913386528) (lf 1666398938913718322) (lf 1335363))) (node (node (node (lf 11074183301) (lf 16107724912) (lf 11074183301) (lf 11074183301)) (lf 1433773) (lf 16040714383) (lf 3211543)) (node (lf 6493974569610265067656) (lf 132503030833321) (lf 1126020867820241050) (lf 3293515)) (node (lf 1261025489527685140) (lf 68723839311925) (lf 1007723) (lf 3506557)) (node (lf 123708011454617) (lf 5704884293) (lf 16980598971) (lf 2031779))) (node (node (node (lf 13355835527) (lf 15772336214) (lf 13355835527) (lf 13355835527)) (lf 12685025453) (lf 132506252353741) (lf 3227943)) (node (lf 46732801122323) (lf 3691405331) (lf 53332690001999) (lf 3244383)) (node (lf 10805797013) (lf 12685058221) (lf 139104127393965) (lf 9664552976)) (node (lf 99517413531813) (lf 963883583311200390) (lf 17248936127) (lf 138549740404776))) (node (node (node (lf 2751602697) (lf 16108052592) (lf 2751602697) (lf 2751602697)) (lf 11879702695) (lf 1531274456545771588) (lf 3375413)) (node (lf 1237015) (lf 103366241173652) (lf 1153045214430691488) (lf 3539303)) (node (lf 12819062935) (lf 12953575599) (lf 62129856946257) (lf 126454038577176)) (node (lf 30239724199943) (lf 1794255) (lf 141304224751841) (lf 12214501430)))) (node (node (node (node (lf 1409359877) (lf 688195) (lf 1409359877) (lf 1409359877)) (lf 1333091880732508196) (lf 1695823) (lf 3547567)) (node (lf 1216014783430647814) (lf 62126769446953) (lf 136354476007638) (lf 3547567)) (node (lf 14429642899) (lf 4094124083) (lf 1974503) (lf 3252619)) (node (lf 10805780625) (lf 1153027620231053472) (lf 1859795) (lf 14362632278))) (node (node (node (lf 1543577607) (lf 16913031292) (lf 1543577607) (lf 1543577607)) (lf 1532079) (lf 7583965263) (lf 3408153)) (node (lf 7674638256168252833928) (lf 106114751733905) (lf 68725718605909) (lf 3391829)) (node (lf 84122774184073) (lf 106115557187765) (lf 1941613) (lf 9663963152)) (node (lf 319523) (lf 112163408068740) (lf 68727732019261) (lf 100066832859176))) (node (node (node (lf 7305658333200028598407) (lf 126458870415456) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 12684992653) (lf 1080987069898670284) (lf 3424553)) (node (lf 46732801122309) (lf 12550856883) (lf 53332690051153) (lf 3440993)) (node (lf 12684845197) (lf 9298023808194401697964) (lf 62129856897071) (lf 138548129792016)) (node (lf 11342749829) (lf 5436399625) (lf 17181819070) (lf 13087703092))) (node (node (node (lf 92918464454791) (lf 16913358972) (lf 92918464454791) (lf 92918464454791)) (lf 12819226791) (lf 1531274456545656852) (lf 3506485)) (node (lf 47830433718279) (lf 1499191) (lf 1892579) (lf 3342701)) (node (lf 87971266216078) (lf 1564859) (lf 13577312605488510795824) (lf 16644243480)) (node (lf 88859811120685952352403462) (lf 1679437) (lf 141304224555201) (lf 12214689846))))) (node (node (node (node (node (lf 286739) (lf 12885450816) (lf 286739) (lf 286739)) (lf 100617059360903) (lf 7315497029) (lf 3187075)) (node (lf 92919001391241) (lf 16040452239) (lf 1540278906820018198) (lf 3506487)) (node (lf 10256777027746147745798) (lf 1396146124410372118) (lf 61029808136231) (lf 3375473)) (node (lf 1318945) (lf 1581121) (lf 9445818464107209818288) (lf 12080930868))) (node (node (node (lf 4630814725) (lf 15033983072) (lf 4630814725) (lf 4630814725)) (lf 11342766217) (lf 7449862223) (lf 3457297)) (node (lf 11745222791) (lf 97318524493969) (lf 6376104027) (lf 3424585)) (node (lf 118209782145159) (lf 12550824091) (lf 1974441) (lf 3309947)) (node (lf 15101075617) (lf 680003) (lf 17181909208) (lf 876579))) (node (node (node (lf 79187223900077411688054791) (lf 1925204) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 3288703013) (lf 7584096337) (lf 3211553)) (node (lf 10134659219) (lf 8855301943827497287824) (lf 15101305051) (lf 3359063)) (node (lf 972861642219094152) (lf 16980091067) (lf 16980517101) (lf 105562780467216)) (node (lf 1466531) (lf 5839052807) (lf 1711436585126035516) (lf 117659019165736))) (node (node (node (lf 2751537159) (lf 138553498501216) (lf 2751537159) (lf 2751537159)) (lf 3288719399) (lf 5704933395) (lf 3195179)) (node (lf 99516071190675) (lf 29140480991253) (lf 1585320401457348640) (lf 3195235)) (node (lf 990879889287708812) (lf 1432179320012849198) (lf 16175194319) (lf 100065759117336)) (node (lf 6641602578041397330052) (lf 180325276237832) (lf 17249050817) (lf 12080472116)))) (node (node (node (node (lf 1597573) (lf 123158187999296) (lf 1597573) (lf 1597573)) (lf 6715398561535624495238) (lf 14027432077) (lf 3260675)) (node (lf 95117487743109) (lf 62125695688745) (lf 972895731106496662) (lf 3350935)) (node (lf 10268893319) (lf 104465887019174) (lf 1612349146650951718) (lf 3482023)) (node (lf 53330676293649) (lf 1441187619047702576) (lf 811091) (lf 12886237248))) (node (node (node (lf 13221568645) (lf 1925187) (lf 13221568645) (lf 13221568645)) (lf 483373) (lf 14027448463) (lf 3178773)) (node (lf 82209907429036952849072136) (lf 132503030849681) (lf 16846135515) (lf 3162443)) (node (lf 13745439023113) (lf 68723839311931) (lf 893035) (lf 3416479)) (node (lf 12953329809) (lf 1728707) (lf 13946297033705294348346) (lf 16107044899))) (node (node (node (lf 13355786375) (lf 123159664394326) (lf 13355786375) (lf 13355786375)) (lf 7315234853) (lf 132506252353743) (lf 3227941)) (node (lf 1220629) (lf 3959857203) (lf 16980353229) (lf 3490135)) (node (lf 1269907) (lf 12953559213) (lf 16980484301) (lf 117657408552976)) (node (lf 29139809902597) (lf 127008023109831) (lf 1153060609606779068) (lf 15771959336))) (node (node (node (lf 2751537157) (lf 16644882534) (lf 2751537157) (lf 2751537157)) (lf 4228243471) (lf 14430134419) (lf 3326251)) (node (lf 99516071190661) (lf 1387137825643986964) (lf 141302345441489) (lf 3408231)) (node (lf 10805797015) (lf 12953575607) (lf 16040714415) (lf 10201235480)) (node (lf 30239321546759) (lf 1679555) (lf 17248952545) (lf 105565330604086)))) (node (node (node (node (lf 1597587) (lf 131954281152576) (lf 1597587) (lf 1597587)) (lf 26940786663461) (lf 14832738445) (lf 3416479)) (node (lf 13758472325) (lf 35737416605713) (lf 123709622509721) (lf 3473729)) (node (lf 118207768879239) (lf 855784546461073558) (lf 15503777959) (lf 3391859)) (node (lf 1319057) (lf 869299194305052832) (lf 2056419) (lf 688163))) (node (node (node (lf 13221666949) (lf 2031683) (lf 13221666949) (lf 13221666949)) (lf 1417379) (lf 1071971074416623758) (lf 3277079)) (node (lf 7674566190327676371080) (lf 106114751766673) (lf 1810525) (lf 3342667)) (node (lf 1261021641035644936) (lf 68723839311917) (lf 1941739) (lf 3539325)) (node (lf 123708011454609) (lf 5704818693) (lf 2056411) (lf 16912449571))) (node (node (node (lf 11208417415) (lf 131955757547606) (lf 11208417415) (lf 11208417415)) (lf 15906250925) (lf 123709085556881) (lf 3326247)) (node (lf 29138736029701) (lf 12282405043) (lf 1576312652513886286) (lf 3318163)) (node (lf 10403094669) (lf 139100905971885) (lf 9298240007368015970476) (lf 15771762704)) (node (lf 11611218085) (lf 1035941177349128326) (lf 17181917422) (lf 100067638165556))) (node (node (node (lf 2751668233) (lf 2031723) (lf 2751668233) (lf 2751668233)) (lf 12819243183) (lf 12544200348022960848916) (lf 3391797)) (node (lf 30238247673875) (lf 99517749035156) (lf 1153045214430625952) (lf 3178861)) (node (lf 12819062927) (lf 1581247) (lf 1657386792662171728) (lf 10201423896)) (node (lf 56628540203047) (lf 1925327) (lf 141304224751809) (lf 117659958689846)))) (node (node (node (node (lf 2483101701) (lf 1597524) (lf 2483101701) (lf 2483101701)) (lf 10920688686960707141640) (lf 6376005711) (lf 3358983)) (node (lf 9731956871) (lf 62125695639569) (lf 123159866687640) (lf 3178821)) (node (lf 118209782145171) (lf 12819341499) (lf 2040039) (lf 3449251)) (node (lf 12953329817) (lf 1153027620096835744) (lf 1859763) (lf 15033172003))) (node (node (node (lf 2617319431) (lf 14362001492) (lf 2617319431) (lf 2617319431)) (lf 1925295) (lf 62128917192783) (lf 3424537)) (node (lf 1204243) (lf 132504104607913) (lf 53332555767885) (lf 3424597)) (node (lf 119307280507029) (lf 12953559227) (lf 68727060930637) (lf 10939924496)) (node (lf 417827) (lf 1630279) (lf 68726792364093) (lf 105564391079976))) (node (node (node (lf 1122313) (lf 15033262176) (lf 1122313) (lf 1122313)) (lf 15906349229) (lf 1080978823360118928) (lf 3457321)) (node (lf 10182836929063844724740) (lf 12282388627) (lf 53332690051105) (lf 3473761)) (node (lf 14832328845) (lf 1564735) (lf 62129856700463) (lf 10200834072)) (node (lf 99517413499013) (lf 5436383241) (lf 16779165886) (lf 12080283700))) (node (node (node (lf 92919001325703) (lf 16644964464) (lf 92919001325703) (lf 92919001325703)) (lf 11745419407) (lf 1761367) (lf 3522869)) (node (lf 47832447000599) (lf 34638307680295) (lf 1941731) (lf 3211631)) (node (lf 104464343318678) (lf 12819292335) (lf 1657386792661942320) (lf 138548666662936)) (node (lf 100617059377319) (lf 5436448837) (lf 141303956119745) (lf 15772074038))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x120a2d7c5350b5d 0x13542414885878a 0x1c7c36e48878796 0xbea445c63f1113) (w 0x223607881df06aa 0xbea447c2d70621 0x12120ecc0f103b2 0x96c0b2489188c6)) (q (w 0x162c23a489384b2 0xdd412148958b82 0x16421b436b86d6 0xdd613b827b0306) (w 0x10de16680db05d9 0x1a8c44bc7390d8d 0x226e39c86809133 0x4d4182889d8c76))) (q (q (w 0x1cb244fc0db059a 0x228e36d88a18e5e 0x175a452c0ff0269 0x151c2e548a78b32) (w 0x22ae44b863a9153 0x11e2456c5b10b95 0x44c24648af88c6 0x53c07481649163)) (q (w 0x42408780189167 0x22de4508708916b 0x22b245cc5770b82 0x1fac3f688ad8bc2) (w 0x22f60cf81489177 0x22fe2d885e70b9d 0x230636387390d75 0x206a461c72f0d25)))) (q (q (q (w 0x1ac2462c5ed0bc2 0x16c42e748c78e4a 0x232e39c86d89193 0x1652466c8c108f5) (w 0x13d238ac6210e2a 0x1c7c33c48cf8be6 0x220c2f3881891a3 0x1c3c36648d3918a)) (q (w 0xe0c18a48d58de2 0x23661c1831091af 0x1b6c46dc72f0d79 0x237e294881891bb) (w 0x120c363c8cb0d8d 0x1b8637186e09197 0x238e27488e18d32 0x1afa472c8c30ced))) (q (q (w 0x118c23b48e78e3e 0x23a62d885cc88ef 0x522475c5e51191 0x1ce439548ed832a) (w 0x23c631a810491df 0x5ea479c89b0d21 0xac4121417b832a 0x9bc135830291eb)) (q (w 0x23de0ca817c84d7 0x174247cc2cd05dd 0x1c1a47dc4b70a7a 0x1ad247ec6ed0e72) (w 0x8cc1f5866d0dae 0x14e42b4824291ff 0x240e16d82f49203 0xe72482c34d0b9d))))) (q (q (q (q (w 0x19ba483c19f06ee 0xc52337c2330c2a 0xddc0c149098402 0x24361ac85ce9217) (w 0xe4a487c5b50485 0x6540a1491186be 0x245607687de9227 0x41608286150c71)) (q (w 0x19da31cc2530485 0x20e400c49178e5e 0x152c2e948398f6a 0x1b8c33e4919899e) (w 0xbbc48ec6c31237 0xb34490c47b123f 0x249638786c09247 0xbd2493c8dd09d5))) (q (q (w 0x7fc18a492986b2 0xdee1bd82429257 0x11f2496c8e50729 0x1b8c3614927924e) (w 0x24c648e847a925f 0x1bb2499c4c10efd 0x168418949358e72 0x24e62c9847a926f)) (q (w 0x13e2336c66d0465 0x1334486493b8342 0x242e0d3890a927b 0x44c3ce88231169) (w 0x71c189878a916b 0xb5c494493f838a 0x250647983909253 0x52a4a1c8e505d9)))) (q (q (q (w 0x12dc2e2494580be 0x25262f6880a928f 0x52a461c8c30e59 0x1c7c34a494b81d6) (w 0x187439b494d8cba 0x164c176494f8b8a 0xc0c1af85de92a3 0xfac46386fe92a7)) (q (w 0x1b2e38f86ca92ab 0x1b744abc71f0d4d 0x175a4adc3e712b3 0x1c74305495d8b62) (w 0x2586004866912bf 0x19724b1c3570485 0x259e38589658e3e 0x1aca1a2c34512c5))) (q (q (w 0x257e1f5800912be 0x17124b1c59b0bbd 0x17124b4c6170e5a 0x25b6275896b9146) (w 0x18863108681060d 0x1aca4b7c2cd05d5 0xb5c17b49718e3a 0x1af439786a492e7)) (q (w 0x12d24bbc3e112eb 0x132425a497982a6 0xb34181497b82a6 0xd1c1ad824292fb) (w 0x184e30a8612868f 0x90a30ac2db0199 0xbdc17a837904b2 0x168a1bcc2d7111e)))))) (q (q (q (q (q (w 0x1b84272497f85ba 0x260e1b783109303 0x1a1c4c2c6e30d9d 0x240e0748902930f) (w 0x13aa4c4c44709d1 0x23841c8498b9146 0x232c273498d89ce 0xf561d683d49197)) (q (w 0x1afc30c87310b81 0x118c241498f88f2 0xbb447283909323 0x265622384ea9327) (w 0x139a4cbc47f093d 0x16e4121499992d6 0x26764c383069337 0x1aaa4cfc5410b85))) (q (q (w 0x268e33089a18dc6 0x111c4d2c22307ce 0x187432249a7853a 0xdaa4d4c13b0c8b) (w 0x6641cf839d069e 0xdac19f83989357 0x6644d582b10486 0x17142c58478935b)) (q (w 0x186430d87310d86 0x2230dc6790cfa 0x11e2305c60d0c16 0x1cc42c986190d7e) (w 0x183630d85c505da 0x5fa30cc18b09d5 0x1c409c467982a2 0x36c19a860c8d7f)))) (q (q (q (w 0x26be20385c08d87 0x1abc30386f70a85 0xb5c17949b187d6 0x1976444865c9367) (w 0x88c331c61d0cc5 0x1a2630e86889113 0x1dc4dac44707cd 0x26e60a8816a936f)) (q (w 0x19fa47cc0db11f1 0x2584119467f8c3a 0x26ee0f089b292c3 0x18624acc95909d5) (w 0x186c1764619888e 0xcd406d89bd8b1a 0x1efc3dd86c38d86 0x270622383e0937f))) (q (q (w 0xf92334c6690465 0x1acc1f549c380ee 0x271619e82428d67 0x271e1aa83430485) (w 0x230c2e349c9902a 0x27362c585c49397 0x185c35e872d08ea 0x1af6387870c8c2f)) (q (w 0x13ac2c0870d8dbe 0x17842f488808e5b 0x25e62db8978939f 0x19de33b872f0c79) (w 0x1a6c2c0861d0e25 0x274601a82f48c3b 0xbba4e9c25905e9 0x1c3c35449d581b6))))) (q (q (q (q (w 0xb824ecc64113af 0x276409d40c98192 0x276e4ba847a85c3 0x17424eec08d02d9) (w 0x1a541c949df8aa2 0x1dc17089b493c3 0x278e44584ea85c3 0xecc23d49e58276)) (q (w 0xc2444e813893cf 0x27a646d863c913b 0x224f5c4bf08e9 0x5fa302c6070c0a) (w 0x225c33a4607829e 0x197e387865e93db 0x22ac24349ef8c82 0x118c07f88a513e3))) (q (q (w 0x27d64ce848693e7 0x266a4fbc2d711b1 0x27a409a499b8a76 0x6fc4ea49f988f2) (w 0xecc23a49fb8376 0x27fe07d813893fb 0x1a5431fc71f0c7d 0xca2501c1351403)) (q (w 0x16c42ec4a0585ba 0x28261668306940f 0x4e2505c0770271 0x283e1ca8a0d9402) (w 0x177a4a7c94f0d35 0x25044be4a118706 0x284e04880b89283 0xbb24a0c3351281)))) (q (q (q (w 0xc1a48dc6431236 0x1b1c2744a1581ea 0x4e250cc489142f 0x1dc09d49d993b2) (w 0x287607a81829437 0x177a50fc14f0199 0x26a43724a2186fa 0x2ec049845c9353)) (q (w 0x23842754a23816a 0x289604080b691c3 0x1a04513c7390cb1 0x28a606781448d03) (w 0x512515c1950289 0x6540c14a2d830e 0x28c636384e4945f 0x3d4519c05f0281))) (q (q (w 0xfac46386d2946b 0x23451244d989b2 0x28de191835c918f 0x2b22dcc5b91441) (w 0xa6c1ca4a2184fe 0xc2c4c384869473 0x261e1a489c48617 0xc224e2c1e505ed)) (q (w 0xf9251dc39311e6 0x13ca51ec2231346 0x259c1114a3f8856 0x280e50183949483) (w 0x4ea521c1110621 0x291603b822313de 0x90a523c0770445 0x1422524c9871376))))))) (q (q (q (q (q (q (w 0x29362438a4b8b1e 0xe641cf82b706d5 0x294624a85a6949f 0x602529c44b07cd) (w 0x28c05d4a558156 0x2966048816c94af 0xb1252dc56d0485 0xe741cc827b04aa)) (q (w 0x297e4ba83e894bb 0x26ca530c5ff14a1 0xbea4e8c2d713a2 0x11e2531c39f04a6) (w 0x1bca532c8911182 0xd3c1214a678dc6 0x23bc3764a69867e 0x29ae46a848691df))) (q (q (w 0x299c3554a6d8a1e 0xda41b68a488d57 0x16c1894a49861e 0x96c0b64a6780b2) (w 0x29c62c7850c94df 0x29ce2bc88fd0a11 0x84a53ac71f0e15 0x168449b831104fa)) (q (w 0x29e6026814894ef 0xf1445788c1090d 0xb417b48c188c6 0x1432016c0ef0296) (w 0x1b3c2c886e30de6 0xe7c1b68a688d9f 0x1b3c1854a7b873a 0xae41b5430b890e)))) (q (q (q (w 0x1bc2367c399073e 0x46449f46f18e1e 0x1bb651386ec94fb 0x1564513c3bf0a35) (w 0x176428a830e94ff 0xac0a24a8186e2 0x3b417d4a838292 0x1a9e53a86a6950b)) (q (w 0x1d422583e90b02 0x2a1e13a839c94eb 0xbd2544c0a30511 0xae41214a8b8b36) (w 0xe641cf836906da 0x2a3e5388486951b 0xca2548c3690485 0xdc41874a9382a2))) (q (q (w 0x2a5e29e8502952b 0x214254cc5470b99 0x215a54dc84308c6 0x9dc31c4a9d878a) (w 0x170445b85808c73 0x2a862cf82f2953f 0xbda551c44b07d1 0x9ec2ec4aa58b3e)) (q (w 0x22553c36b073a 0x95c28146138c26 0x1aa449284749553 0x249603a83e88d53) (w 0x2a1e1b68a87061d 0xc2a555c20d0625 0xf14287430b878a 0x2abe0518182955b))))) (q (q (q (q (w 0xc3a558c38106f5 0xe042ec8ab38502 0x9f41894ab58b62 0xbda55bc2d7111e) (w 0x15642ef49d393a6 0x1a6e34e869a9573 0xdfc18a827f0305 0x9d613a83149577)) (q (w 0xb0a55ecab1111d 0x2adc1bc4abf84a6 0x2b061b8888e86f3 0x2b0e02680530169) (w 0x29f2562c057061d 0x9ec4cd4a7d85fa 0xd441a08242958f 0x2b2e2cd85d89593))) (q (q (w 0x9d61b682750739 0xc52532c46314c9 0xa7c40b4acd86de 0x176c2b4899a959f) (w 0xd7c2ed4ad18bba 0x16342d4830515a7 0xfac4b886a095ab 0x2b5e08888d892e3)) (q (w 0xdf42ed4ad985ae 0x288256dc99b0486 0x7141084a2180a6 0x15c629c85708423) (w 0x11c21ebc3ad07ad 0xeac1de4471875e 0x83e0e2820e877b 0x155a109c1c50425)))) (q (q (q (w 0x70c0f345378a6e 0x32619380c883cf 0x1512193c1c30c71 0x14bc2a145458a5e) (w 0x7f60de81fc8a87 0xee20fdc1bd03f5 0x14c42b043b98746 0x158629885628aaf)) (q (w 0x74227dc53309f5 0x6ec0e941d18376 0x158e3c789c883a7 0x293a31cc1a9118d) (w 0xa7c53a48c78346 0xdd613c83749393 0x22308c6110011 0x183c00446098c12))) (q (q (w 0x11e30f80468013 0x8ca062c62d0189 0x199c119460f8cca 0x8ce33582328c3f) (w 0xfaa316c6af07d5 0x1ad41f546658d62 0xfae35b83ea8ccf 0x13ea214c6b90851)) (q (w 0x1bac27d466b8dd2 0x13ee37384fa8d5f 0x1652358c7170b29 0x1c6c2ca46b58e32) (w 0x1ade39485ae8b2b 0x16ba35cc7230b5d 0x1ce402345af8e4e 0x1ac639786b0808f)))))) (q (q (q (q (q (w 0x1ad2313c70f0c4d 0x1b8c31446b58e3e 0x190e37186428c53 0x312315c69d0c55) (w 0x1c8430740c58d3a 0x18b6390862c8c1f 0x187a304c7250c11 0x1c94332461f8e4a)) (q (w 0x13ee39284fa8ccb 0x193a34ec7250d71 0x1c7432a464f8e3a 0x1a8638e86a08cab) (w 0x22335c71d0cd5 0x1c0c11940098e06 0x184636b86108467 0x195a333c6d70ccd))) (q (q (w 0x1a3c31946578d1e 0x192e347864a8c67 0x621f9c3f30031 0xeac00c43af875e) (w 0x1a3e3c980188757 0x6235cc8310031 0xeb400c43a18742 0xec61d88018875b)) (q (w 0x621f7c3ef0031 0x1f0c00c43f987f2 0x1b8e40f80188daf 0x62373c8090031) (w 0x20d400c46e9907a 0x1c0e41180188dd7 0x62387c7f30031 0x1db400c47179056)))) (q (q (q (w 0x1c6e41380188e33 0x6238ec7dd0031 0x5c1fd40198e96 0x3e00783fa802f) (w 0x322009c01307f5 0x6e434740c9838e 0x1a3e3d586b887f7 0xec21d0c7950741)) (q (w 0x70435743b18392 0x13ee0e084fa8d5f 0x1b5a335c1c10cd5 0x1e6437146b98f06) (w 0x1b8e3c786e68daf 0x1baa373c7b90dd1 0x1e7438146e98f62 0x1c0e3c5870e8dd7))) (q (q (w 0x1c62387c7a50e2d 0x1e8438d47178ec2 0x1c6e3c3871c8e33 0x258200cc73f0031) (w 0x73c38ec2d1059e 0x20e238fc2f105da 0x21e40078013002e 0x45408588388e43)) (q (w 0x1c9634483048e47 0x1c9e0ed82db05ed 0x1f92394cab10621 0xf1c305472f878a) (w 0x1ce6242848908d6 0x177439fc255158d 0xddc1ce83990bb6 0x1db649682ea8e97))))) (q (q (q (q (w 0xe6415582b71521 0xdb41ce4793873e 0x1e4c56482ab0f87 0x1fce0c689948fbb) (w 0x257a404c03505e5 0xfa240fc46708ca 0x27a423e4823888e 0x25641f448278276)) (q (w 0x236c49c82ec9057 0x95c4874831922e 0x183212bc5d30b9e 0x7cc4b0460d937a) (w 0x16c42ed483583da 0xadc1558242907b 0x24b607b860a921f 0x24e621f844507d5))) (q (q (w 0x256627588fb0b01 0x88a4afc2d91525 0xe52180c1390602 0x14c42bc49bd853a) (w 0x6ec10e4a4f8a5e 0x11b44bd4a75837a 0x1914389497b8b66 0x11bc08e80cc9523)) (q (w 0x2b1e074814f05b6 0xc0633186450601 0x151633386fb0a89 0x3dc56ec2d50609) (w 0x2b8625c847495bf 0x1a6435e86e112b1 0x60a571c3930d2e 0xddc41e4ae5813e)))) (q (q (q (w 0x18c2574c5e715cf 0x65c3a346318012 0x2bb60f8850c95d7 0x3c00980170dc5) (w 0x2bc60f7830695df 0xe6a579c5e71079 0x11142754af586ee 0x24b607d892c888b)) (q (w 0xe5a57bc4c109d5 0x4b423c4af986e2 0xd94119868c95f7 0x14d42e04afd8636) (w 0x2c062d685c495ff 0x2c0e08e81231071 0x2c161d383a308e9 0x2bd2583c5930605))) (q (q (w 0x17c457a4b098332 0x19c6307867095eb 0x2a22585c2d705e9 0x178c4ae4a8986fe) (w 0x2c3e1c1883c961b 0x2bfa588c5910a19 0x6ec1104aff8a5e 0x9242e34b13837a)) (q (w 0x2c5e1978b00962b 0x1432071c63101c5 0x36409d4631808a 0x11c31d4b1980d6) (w 0x18c60218630808f 0x882339c60b0ce5 0x15942ee4b1b80ee 0x2c7e03b83e6963b)))))))) (q (q (q (q (q (q (q (w 0x38a590c43b07cd 0x18c4ff40e38182 0x2c8e011822093ff 0x30e06980c308f1) (w 0x180a58ac24b1629 0x2c962ed85df0aca 0x892593c65f0445 0x2bba594c13b13de)) (q (w 0xefc2484aef902a 0x15344744b2b81ea 0x114c05c435786ae 0x100c44a454d814a) (w 0xae41cd4b2d87fe 0x17c41bb819915a2 0x2cc64458138965f 0xa3614682930cd9))) (q (q (w 0x5c00780130dd5 0x1a341b3429390aa 0xe4c4a6822286cf 0x256e4ad84ea929b) (w 0x4ea599c46508e9 0x13243904b359402 0x191458c4b37899e 0x19044eb83e89673)) (q (w 0x2cf61bb85dc9677 0x2e259fc08d0171 0xa1456d4b418816 0xd5e1ab883d12ba) (w 0x1bd25a1c46f0925 0xe145684b458d12 0x2d261aa89c7168f 0x2362570c46515c1)))) (q (q (q (w 0x17844744b4b824a 0x88c4f78138969b 0x1a6c180839293df 0x2d4626084e6969f) (w 0xab615c82ad0485 0xbca15cc53b0bad 0xae25a9c1c70386 0x166c17b42b98a72)) (q (w 0x3d41df849296ab 0x4ec44584e896af 0x2d6e260880496b3 0xc125aec34b16a5) (w 0xe525afc6911136 0x272e19b85411396 0x88a4f0c63f13c1 0xa6c5674b618cba))) (q (q (w 0x2d8e0f8894c959f 0x2d9627388dd08f1 0x15c2404c80905e9 0x20f44ae8b67850a) (w 0x243625b890c96d3 0x2d2a5b5c46f075d 0xe142ec4b6d85ae 0x27c05a4b6f8ad2)) (q (w 0x57e0af80b696e3 0xa8a5b9c3bf0915 0x7dc18146718ce2 0x7e41834b7586c6) (w 0xe941d183e096ef 0xa5e14b839496f3 0x16242ef85590a15 0x2df619a85c296f7))))) (q (q (q (q (w 0x144c5bfc43107ad 0x2e0624c85a68a27 0x169a5c1c44709c9 0x17ac2d34b858bea) (w 0xdac1a48a62970f 0x43c35c4a638be6 0x11c42d14b898212 0x2b2415687c29717)) (q (w 0x5121a0ca8d0682 0x126c5c347c38232 0x2e362f685a6951b 0x12125c7c58b0909) (w 0x1732363c4e70d8e 0x17ec1a04b918aa2 0x17ee040814a8683 0x123a5c9c5f70b4d))) (q (q (w 0x29a25cac119126e 0x1232553c34f154e 0x43c0a44b9788de 0x14225ccc07b033a) (w 0x13aa5cdc55b0786 0x52a386c57f0e1a 0x5125cec1450096 0x17c44834b9f8226)) (q (w 0x262e4c585c69743 0x143a5d1c0910179 0x29c44424ba591fa 0x16e62ac85b894e3) (w 0x176a280c5010b99 0x2040a04ba7870a 0xa145594ba981d6 0x46c09086b89567)))) (q (q (q (w 0x2eb607486b89757 0x2b1616b8ac5111d 0x8242b68acb1529 0x2ebe02b82129597) (w 0x2ec619f890f1355 0x1ce407c80fd0c25 0x14325d9c6b307d6 0x2ec44634bb591aa)) (q (w 0x177413d8a68918f 0x26ac0cc83770732 0x176c559899a9763 0x27125dbcab10bba) (w 0x243c1cb4bb981e2 0x17b42ed4bbb8346 0x225c49a8a4c977b 0x2efe35183e6949b))) (q (q (w 0x1f725e0c07314a5 0xd544dd41b7836e 0x2eb60788bac8fbb 0x12ec26984690d8d) (w 0x265445185c69787 0x2f1626188a38a7e 0xcdc58acb150729 0x129c2548478978f)) (q (w 0x6f40df83028953 0x2f2e07f84869793 0x252a5e6c2cd05d9 0x1304582494b810a) (w 0x2f3e1a985ce960b 0x13d25e8c18d0269 0x2bb43e04bd38bd6 0x20cc291852b1052)))))) (q (q (q (q (q (w 0xe8c1d283e1088e 0x14ae37889d70752 0x14ac40e86c11609 0x126c0d084f48a57) (w 0x247648e82ec97ab 0x60a5ebc5690bb9 0x13da5ecc5dd050e 0x2ac0c14bdb88b6)) (q (w 0x2f7e0ed82fa97bb 0x22a25f0c5650bad 0x159c2ee48a98b62 0x5c00783a097c7) (w 0x60a5f3c44f17cb 0x67c0a24be9885e 0xea41d28aec97d7 0x2f3e2f38bce97db))) (q (q (w 0x17325f3c45517cd 0xd462a885b106a2 0x1b4249ec5b11279 0x153c2e847258e4a) (w 0xd1c2a88b4c97df 0x1e540a88ba70486 0x2fc62d885e1105e 0x2e7a5f9c5b116dd)) (q (w 0x2fc441b4bf58932 0x2fde2d88ba697e3 0x13344754bf98bea 0x2fee0cf839891d7) (w 0x2ff624d81b50289 0x2ffe0ce80870281 0x20f2600c5290f81 0x79401c4c038bc2)))) (q (q (q (w 0x301e28f8828980b 0xcd4604cb5f0721 0x303614d83929817 0x2092607c5590a11) (w 0x20ec41b87f10a56 0x20bc5f3452b97e2 0x20dc546852a97cf 0x1bcc4c28bca97e3)) (q (w 0x147c3e0882917da 0x30461d383a50a52 0x17ac6088a511041 0x20dc2958bf10ed6) (w 0x69427c452b8fe2 0x122c02c848c97e3 0x24d45f68c069827 0x132c27a4c078d46))) (q (q (w 0xe8c1d289c0982b 0x305e1e884909383 0xcd421b4c198246 0x307609184929837) (w 0x11c260fc19b09e9 0x30443b544718966 0x6b40a544b38936 0x308603981389823)) (q (w 0x2d9e2eb8b670bb5 0x308e1af809b0305 0x502612c5991825 0x4c5f34c27821e) (w 0x2f960098be497cf 0x2f9e227882f17cd 0x161a417c82f17c9 0x45c60b4be584ee))))) (q (q (q (q (w 0x30a61308536982f 0x12d248ec91d08f5 0x10b42ee4c2b8b6e 0x267e19b899e985b) (w 0x30be265819b09e5 0x30c6150844b0afd 0x12d2619c19b09f1 0x17ac61944b5898e)) (q (w 0x66c5e94c35906e 0x30de263883717a7 0x2fb40f4851b1051 0x1a8c33189350446) (w 0xa7c03a83e30d5a 0x10b421588330e92 0x30dc4178be708a2 0x10e43f883a3074a))) (q (q (w 0x301c1f14be7986a 0x11443a483e380ea 0x10e41d183a5105e 0x165c2ce84b4905f) (w 0x30d4417852b17ce 0x20da295c7f1106e 0x14ae29587c10a52 0x20be37989a116f1)) (q (w 0xf8a5f3c9570d29 0x14a43e083a3074a 0x1d2421c88370fe2 0xf8e61a852b08ae) (w 0x1fc424a84b31041 0x2fb21f1c83707c6 0x1fc428f8829105e 0x30041f18825088e)))) (q (q (q (w 0x12ce14e857e87c7 0x2de2295c33505d5 0xe9c22388851132 0x1fc607681448e93) (w 0xf8e1f185251065 0x20be22c80930179 0x2de62d883591531 0x19c25f6c5e317e5)) (q (w 0xd5a338c82d0f22 0xf5c24543578bc6 0xf8e1f18836905b 0xc4a5f9c46d0919) (w 0x2e1c4124c0185be 0x301e36089d71382 0x209461ac1ad0289 0x301c23d8b05019e))) (q (q (w 0x20ec08883a3074e 0x20741f185a70bc2 0x2c1641b85251066 0x20da603c11107c5) (w 0x33c0a04c378a3e 0x151c2f185ca9873 0x7a42864c3b8b62 0x2704351893511ae)) (q (w 0x126c41285251066 0x301c61b8829106e 0xf8c1d483a5160a 0x27062f085a69053) (w 0x2c16026804f1729 0x2e560ed80e705ed 0x25ca603c1870291 0xcd41c84c3783b6))))))) (q (q (q (q (q (q (w 0x30fe06d88a4987b 0x4c00780170dad 0xdf44af4c41908e 0x90c4cd89c712bf) (w 0x2daa621c2bb055e 0x3116248848d07a6 0xc1c1b080c112c1 0x23d24b0c30316ea)) (q (w 0x69c3a548f5854a 0x3743094c478be6 0x17842ed4c4981aa 0x185a625c5b1070a) (w 0x5c38b4c4d8982 0x313e3bc800f0026 0x97c628c31f0485 0xc52629c5cf0b96))) (q (q (w 0x1c741764c558222 0x315e08789128e3b 0x51262cc3cf0925 0x125c2484c5b893a) (w 0x154c2814c5d8232 0x40c57881d098bf 0x19b433486110c9e 0x318e12785c698c3)) (q (w 0x319614384350ae1 0x245c19c8c6305d5 0x166c5434c639142 0x8d411e835c98cf) (w 0x14343768a74847b 0x1e8c3d783c5053a 0x7040de851f0a4a 0x31ae24c879b18d3)))) (q (q (q (w 0x18b4317852b01bd 0x13942d583b509aa 0x111c2ca847908ea 0x1edc3d7878d0982) (w 0x1b842f085e90bda 0x1a1c344891711b6 0x1c00081bf0d06 0x1e9c3c881c10376)) (q (w 0x6fc295400188c6 0x2a0c5b5452b8376 0x126408988b11732 0x2f24340821a8f23) (w 0x1cf43c4878100ea 0xd7c463836f135a 0xe7c1cc828b04ee 0x1ea40dc81bd0656))) (q (q (w 0x2b4c5e447a78376 0x21c3c049ad8b52 0x2b4e150829d0e7a 0x1e02515c0cf1455) (w 0x21c39e4b6b8a52 0x86c2758781031e 0x19ec33e865f0dc2 0x31b602f81bb037a)) (q (w 0x1fc042872707f5 0x31c628f87a298df 0x31bc3c089a7078a 0x1304636852b0f0a) (w 0x12643cd8797088e 0x6f402f8ad31456 0x1ebc06785ed0f1a 0x28ae2f087b70bd2))))) (q (q (q (q (w 0x1e145ef8a750f01 0x19fc1ca852b0656 0x13ac372869b0cc6 0x1e5c0c384470982) (w 0x31b62f6878d0282 0xa8439e81a90281 0x1ebc3db8a2b18da 0x17b43c685e90bc2)) (q (w 0x126c61a4a2b819e 0x28ae0678a2b0f3e 0x1a143c0865f0435 0x1e241fd8307010a) (w 0x6fc0de81110212 0x12c02f80f50376 0x2b4c2f487ae986b 0x2b4e2f6878d186a))) (q (q (w 0xc1c09580010f2d 0x3042000c1bf037a 0x1e6c000879f0936 0x3d408881130f12) (w 0x60678a2b15a6 0xfea515cc370f01 0x2b4e4e882f5018e 0xfea1bdc1e106f5)) (q (w 0xfee063812101e2 0xf14535ca6b0a19 0x1e5c231851f0f46 0x6f42f58a510f36) (w 0x197c1104a518382 0x6f403b81390c82 0x29443cf818d0376 0xfee1fd8a2b01ea)))) (q (q (q (w 0x1e32515c44712b5 0x15c56983fb0696 0x1ea40dc8a4905ae 0xfee1fd878d05ae) (w 0x2adc3d481b9138d 0x6e41bd4a4987f6 0xb5c52482f30f52 0xdee1fd888f156e)) (q (w 0x7040de83c50a19 0x24d4524cc7107f7 0xdec56c875e94a3 0x6ec0de8b1a86f7) (w 0xdee1bd87b295a7 0x1d7a608c29f14e9 0x1ebc0388341036a 0x6ec0de8c110442))) (q (q (w 0x6e42fe81b70e7a 0xfec3d141b78f52 0x1cf6038813a8683 0x29d2582cb050291) (w 0x168417b4c11853a 0x30de07f8306986b 0x2c6a4cec99d0909 0x3fc18386850cbe)) (q (w 0x1e040dd81bf037a 0x2c6e1bd87890a52 0xa2c1a6819f073d 0x1ebc291834098db) (w 0x29d4636878d053a 0x1e04342865f0de2 0xd0658d875f0a52 0x2fea635cc6b0b4d)))))) (q (q (q (q (q (w 0xd7c635878d069a 0x14a43c083411792 0x2c6c3af837b0f12 0x15641af8a068683) (w 0x226c49a850b1792 0x2c4c28f86590f46 0x6f45c0875f00ee 0x1e041bd87890382)) (q (w 0x1ecc1a0879b0a52 0xd042f087b28683 0x29d44b3857e8683 0x291a4b3c447053a) (w 0x111c2bf4b1b8cbe 0x14944b387ae98d7 0x31b632d8a7492cf 0x124a4b3c96716d5))) (q (q (w 0x1232637c5df0b32 0x17742ef85a50b32 0x2f24183835f01ea 0xa7453a86591136) (w 0x259c2ac85290f02 0xdec3c481bf037a 0x259c29287ae92cf 0x31c624a8b8692cf)) (q (w 0x259e63889670f3d 0x1b8427581870e95 0x2c4c3d78661088e 0x14a43c080770a4a) (w 0x2e043af87970982 0xd043db81b90bda 0x1e7a589c9670f1a 0x259c3c68b1314c2)))) (q (q (q (w 0x2a3461b875e92cf 0xdec3c481bf037a 0x2922589c9670f36 0x2c4c61bc6850de2) (w 0x522589c9670f36 0xd7c07a839d0b4a 0x6fc0de8bc9060e 0x196c46d88ae9793)) (q (w 0xa2c3cb8a750982 0x1edc0a08bc9019e 0x3d4589879f0682 0xc1c07f875f033e) (w 0xdec3c481bf037a 0x19621a0c9670f36 0xd0402f822114a2 0x1e6c0dd81bd186e))) (q (q (w 0x26844da41bd92ce 0xd061fd83c50de6 0x1e6c0de8c690f19 0x22ba0decb6b12ce) (w 0x6f43d9437b8982 0x259e22484ea837b 0x1962528c28b14e9 0x1bbc5244a758c42)) (q (w 0x198c5288bc89493 0xd0437a805f0356 0x31a43d1878d07f6 0x1e7c29487810a3e) (w 0x1ecc29287af151a 0x1e340d587a68683 0xbbc175852b0002 0x6f43c281bb037e))))) (q (q (q (q (w 0x1ecc1a08683122e 0x14ae29487b28683 0x16a41b88aa70731 0x31b23d3c7a90372) (w 0x29ec14587a70d62 0x7043d481b9037e 0xd043c484630bda 0x67c3d9852b0f02)) (q (w 0x31a43c041b98f2e 0x6e41a0c78d0a52 0x2b4c3c041b98f66 0x27ec33d865f0a52) (w 0x6e43af81bd0f0a 0x1ada0dcc7b30f2e 0x1c00284d3020a 0x12fc22240058462))) (q (q (w 0x4162f18a98800f 0x7040df86b11491 0x1e7a118c7b308c6 0x2b4c2438483000a) (w 0x1bcc3318985036e 0x1e041e283fb0dea 0x1edc28f85290f46 0x1ecc17e84630372)) (q (w 0x26b435840058462 0xfec37a86ef0d12 0x7040df851f0f46 0x143c487b308c6) (w 0x6de60887ae800b 0x163d980050681 0x27ec17780010ebd 0x6f43c281bb037e)))) (q (q (q (w 0x1ecc2f080048003 0x163cb81b90f6e 0x1e120dcc2dd1525 0x2e020ddc1bd13f6) (w 0x14940db41bd8bda 0x18320dbc67b0cbe 0x6dc5b541bf8982 0x2e04569875e836f)) (q (w 0x19ec32f80050f36 0x1e342f685290f02 0x43cb41b7836e 0x6ec3cb4001836e) (w 0x2e043cd41b7836e 0x6dc3af8001000a 0x1626785ca8003 0x1eca0dbc6210ce9))) (q (q (w 0x20a43b540018002 0x7061d4866a8377 0x13ea118c3a90d5d 0x106461443418752) (w 0xd462f383508753 0x15121fdc5e316f1 0xa644e544fb8a5e 0xb1c11a82c88a57)) (q (w 0xb2616d8b94858f 0x2cb22a2c3811595 0x12fc1f54621898a 0x297c23a466b8972) (w 0x1ac62f2895c8d5f 0xc1a35bc5ef17b5 0x22ac5e546f383e2 0x3fc03b83c5026e))))))))) (q (q (q (q (q (q (q (q (w 0x11ac07c84868ebf 0x128427a476b878a 0x1e161c185da8f03 0x1e2609a88ab1121) (w 0x19ca3c6c0ff1181 0xa8e00082a30ce2 0x19c618d831d0605 0x4da284c3c50a11)) (q (w 0x1b4c26b467381fe 0xf1424346658cca 0x1e5e23684928da7 0x4043cdc2d5060d) (w 0x13144d784748f3f 0x15823d1c8a111b6 0x18bc06f47a784da 0xf9a3d4c0010c0a))) (q (q (w 0x1ebe1e08991083e 0x74a3d9c24703a5 0x3bc2fd47b78c9a 0x20a62b685de8bf7) (w 0x26b628d853914b5 0x1ea24d7c5e112b9 0x272e07f81010206 0x115622a84cb09ed)) (q (w 0x99e133826d0afd 0x13ea4fdc3770bb5 0x29262bb857f0496 0xa5a528c3370b89) (w 0xe1452a42978312 0x296e5af838e94ab 0x5a4141825d18a1 0x9760bf88f702ce)))) (q (q (q (w 0xc141818043020d 0x12c02784908507 0x115c228800e954f 0x2b4e2f28b0e9597) (w 0x20d238fc0010e3d 0x430248358002 0x2600080088c0b 0x207a304c0010c11)) (q (w 0x4309481f8002 0x182e000860a8c27 0x19b2308c0010c21 0x4337466d8002) (w 0x19a600086688cdf 0x187a307c0010c1d 0x4119461f8002 0x1ce600087388467))) (q (q (w 0xa3247fc00111fd 0x4071428d8002 0x2bf60008afc81c7 0x2eca496c0011259) (w 0x44b04b138002 0x1c76000871c92c3 0x3182596c0011891 0x39441c40018002)) (q (w 0x20fc24c876e96bf 0x394075883896d7 0x2e56308866c96f3 0xfaa5d9c3c90a19) (w 0x7fc1214bc9965a 0x16d62cd85b50626 0x2f6e0e886110ca1 0x2d925c2c4951709))))) (q (q (q (q (w 0x1e22608c4d30972 0x4c38c4c2981fe 0x30de4308017001e 0xa32624c61307d5) (w 0x31461c8839506c2 0x318621d83c107c1 0x24d418385910a15 0xdaa636c68918d3)) (q (w 0x1d843bc8af306a2 0x31ce2cd85ca95e7 0x986130825f02d9 0x31d608b8aa70285) (w 0x31de2d081190621 0x31e662283d70921 0xbac176802317b5 0x23c630488f098f7))) (q (q (w 0x1ea21b3c23306cd 0x134c3594c7d8182 0x3bc4e24c7f89aa 0x320e55885de9903) (w 0x321620a840d09e5 0x52a643c3b51891 0xbe1de802f006e 0x289a01bc3bd0a05)) (q (w 0x3fc1824a2783d2 0x7a428d4c89859a 0x7060e086b29917 0x146a60ec3d31839) (w 0x1a041114c8d87aa 0x25f2647c1f112fa 0x36c09b4c9183e2 0x325632281369927)))) (q (q (q (w 0x142264bc54111fd 0x26043884c998b22 0x326e2f685d89303 0x2ebe1878baf0621) (w 0x14e41bb8c9b10f1 0xf141f04c9d8a76 0x32860388222993f 0x2f2a0afc15f09ed)) (q (w 0x1212651c3070b26 0x14c5174ca58202 0x3b40a04ca780ae 0x29e602b8a789953) (w 0x1232655c0f10759 0x23941c74cad926e 0x32be07682f691cb 0x32c616782d11069))) (q (q (w 0x2532659c4c10d85 0x20b24a6c18d00ee 0xf145384cb59826 0xf340818a8e94e3) (w 0x32de0c68392951f 0x2dc0a0815711ed 0x19a265cc09f021e 0x12f42e0464f8c9e)) (q (w 0x2c441814cbb8b56 0x32f634489351623 0x21e429485250585 0x8e664e823f0472) (w 0x89264ec1130921 0x24d45384cbf80ee 0x19bc3824a71912e 0x330e2ae88fe9983)))))) (q (q (q (q (q (w 0x326a662c2e90729 0x326e29c853b06ee 0x211a663c8970da5 0x149443a48478982) (w 0x20c606d883090eb 0x1f3a664c8fd0a11 0x141c63547cf8a52 0x1a5c4ab86bd163e)) (q (w 0xd7c4a683930d2a 0x14ec28f886b0bbe 0x21d4223829d0a72 0x326c40a818d0f9e) (w 0x333629c89ae9997 0x1a64370884709d5 0x21f42ef835f0726 0xa7429c853b199a))) (q (q (w 0x111c64d88150f9e 0x29e4109484790ea 0x4442ec88d70b4a 0x8fc29c853b0706) (w 0x52211fc7cf042a 0x177c05d85a502f2 0x14ec4d3805f0572 0xfc422e82390a72)) (q (w 0xfdc26d88750ae6 0x1d5c3c88855078a 0x1ffc0f887ad031e 0x61c64d8815047e) (w 0x1f3c6658779108e 0xe5211cc51f10d6 0x17ac15c423f966a 0xfc63538b1e8573)))) (q (q (q (w 0x8e611c82b910c1 0x6840898a831889 0xfde4d489948573 0xf5a29cc32b0c19) (w 0x344624453b80aa 0x1de616782ea8eaf 0x1bda3c8c4bd1665 0x20d428647ad8c1e)) (q (w 0x1ffe06981368f9f 0x11041f4840509d5 0x211e03b83e8902b 0x215633481ef0c15) (w 0x24e2430c29d071d 0x139e27384e90976 0x21ae07c80fd0c25 0x21d619b8299071d))) (q (q (w 0x15da43ec93909d1 0xe7253cc57f0496 0x12fc2754b3386de 0x326e21384d8966b) (w 0x3fc020803f1945 0x107c21183e09947 0x333616589c49997 0x262bc07b18ad)) (q (w 0x3b462d4ccf86c6 0x334e2c4850a99a3 0x182a66ac1f114e1 0x7e45474cd78206) (w 0x336626f8394951f 0x9c613482710a15 0xe3c4be821705d5 0x85e34d86890cfe))))) (q (q (q (q (w 0x2614180090c6d 0x11f2141c2df143d 0x9442c04637876e 0x30360c78c0c943f) (w 0x21e266dc0dd0c15 0x3f409b42398472 0x107c2bf487980c6 0x179441e441f884e)) (q (w 0x184c1e6848699bb 0x24f44384cdf90d6 0x338e2bb887299c3 0x1c52672c29d0445) (w 0x1ecc11145af8b5e 0xf6c09b47b38442 0x339e231847b090e 0x204a674cc2d08bd))) (q (q (w 0x33ae297853516fa 0x2b46597834f15a1 0x24a249ec5e51279 0xf04624492981da) (w 0x2bcc3bf4b2f876e 0x2f3e2d88bce95e7 0xda41b681c50485 0x33b611c83110626)) (q (w 0x892591c01d1645 0x1ada677c01d0046 0xccc17846b78362 0x92c1124cf1839a) (w 0x23c60dd88f08497 0x17263ec1bb18f9 0x9b42bd4cf3813e 0x702136c28f0446)))) (q (q (q (w 0x16ba0e0c3c1078a 0x7061e081c10cce 0x15ee26284bd0d65 0x1de22d7c4cd101d) (w 0x30447847798662 0xfac32b81fc91e3 0x17020fec3c1078a 0x14c10946578b1a)) (q (w 0x166c2b48565062e 0x217a2b2c5db0bba 0xf1c5974cf5899a 0x10d42ef4cf7876a) (w 0x15940c14cf98306 0x16022b2c1110706 0x33ee49c83eb080e 0x4444fd859b1305))) (q (q (w 0x71c0e2830e99fb 0x340658787ee99ff 0xf92681c3710bb5 0x143a682c3c700ce) (w 0xcac4ac4d0783e2 0x2b760808adc92b3 0x8e40da8a630731 0x342614e858094c7)) (q (w 0x90a1b5c23906d5 0x8e41bc42438472 0x26ae11c89aa86f3 0x271a1a3c239068d) (w 0x8e44c349c78472 0x29a611c8a68930f 0x1b3a53dc23914f5 0x8e419346cf8472))))))) (q (q (q (q (q (q (w 0x2ac611c8ab0864f 0xd12564c2391591 0x8e456d43458472 0x2af611c8abc95b7) (w 0x3a394c2390e51 0x8e43c9400f8472 0x95e11c82568f27 0x4a487c239121d)) (q (w 0x8e400b40138472 0xd5e11c8356802f 0xab25a4c2391691 0x8e45db42ad8472) (w 0x2eee11c8bba976f 0x2ec2463c239118d 0x8e46294bb18472 0x23d611c88f498a7))) (q (q (w 0x2b2a621c2391885 0x8e412e4acb8472 0x320e11c8c8284bb 0x1c5211cc2390b69) (w 0x6ec3d445b585a6 0xd0434e87148f53 0x1a7657f887a8683 0x150a38ac24f03a5)) (q (w 0x4243734d0b84a2 0x16d62d685b49a1b 0x30636980c101bd 0x19b206fc00f0e35) (w 0x2a543814d0f86c6 0x344e00b86e69a23 0x2baa68ac199102d 0xdac1cc4aeb8332)))) (q (q (q (w 0x23d44cd81b89a2f 0xddc57c82a50562 0x4c06f4af98332 0xac41b540df802e) (w 0x346e1cc8d19873e 0x344268ecc6318f5 0x71c0068011038a 0x166c2ed4d11802a)) (q (w 0x44468fc38311b2 0x348e47a83969a43 0x349600780170d71 0x349e1b588f50739) (w 0x2f5a5b7cb6f15b5 0x34a61a28bd7870a 0x23a2695c3850485 0x24042ef4d2d8aa2))) (q (q (w 0xe2480c59b05b2 0xcd42e34d2f811a 0x34ce2c682ea9a63 0x344e00780131a25) (w 0xbac63d8247071d 0xcb4199866c9a6b 0x1dcc06d87e29a6f 0x34ce69985c49a73)) (q (w 0x121a69dc38d0b01 0x70c17b4d3d878e 0x31940c14d3f838e 0x2f626a1c5dd1a83) (w 0x2e4456d4bd9870a 0x6845ec83451723 0x2a626a2c5e50b62 0xe144144a999a52))))) (q (q (q (q (w 0x351e1c283469a53 0x2b6a6a4c5590bb9 0x40c69e4d4b97b2 0x35361a388c89a7b) (w 0x23626a7c1db1365 0xd3c6934d5181ea 0xd3e2f98d1b067e 0x5cc1a382a70169)) (q (w 0x346e046816702da 0x2d2693c49d1295 0x17946a64d538146 0x242608a89089aab) (w 0x1c6607280eb0e31 0x5a404881510485 0x28ba6abc34702da 0x66c1a74a2f98ca))) (q (q (w 0x356632681d0869f 0x348a6adc7dd1561 0x2bcc3b44d2382a2 0x357621885d695e7) (w 0x26ca668c19519a1 0x28c0bd41d583aa 0x35860a7825c9abf 0x17426b1cbd91aa9)) (q (w 0x8aa6b2c55106b6 0x13346b14d678096 0x25f26b4c5e51ac7 0x35ae2b087a706c6) (w 0x2f6a692c0131a49 0x90a5edc0270666 0x15742bf436986d2 0x2b7413481fa9adb)))) (q (q (q (w 0x1440bf4d6f8f3e 0x2a2c4824d718302 0x1fc6134905869a 0x309e0848d609517) (w 0x2fea6b0c1010da5 0xdb41b44bfb9a32 0xdb61db8c8686d3 0x321e06980d90c25)) (q (w 0x13da68cc015184d 0x19e41214d73889e 0x29a46914d759562 0x2b2656483989a47) (w 0x35406e860b0af5 0x2e526bbc47b08ea 0x7426bcc0d501ba 0x65462d41d1849a))) (q (q (w 0x70c4b987869af7 0x48408d88389afb 0x235646a86d29aff 0x2af26c0c5290fd5) (w 0x127c5c94d838e46 0x2ac44e381d49b0b 0x271c0ff830f06fe 0x33fa0eacd4f05ae)) (q (w 0x6020eac1d50706 0x2540b24d4f98ca 0x23262f088c89b0f 0x36026c4c5e1161d) (w 0x12c09441d583aa 0x42408788389b17 0x363e26387209b1b 0x13e427a8455089e)))))) (q (q (q (q (q (w 0x114422b87209b23 0x90c4cd895e9b27 0x259e0c7896692bf 0x257a5dacbb51795) (w 0x6641cb82b1054a 0x8aa6cac34b06ee 0x177c042828104f6 0x166c54583851072)) (q (w 0x3b417d82f7138e 0x76c3da82c9035a 0x60c6c5822a9b2f 0x177c632828104f6) (w 0x1c9c17b859b1a52 0x20e2393c38503b6 0x3a407881591ae2 0x271c0cd83850e4e))) (q (q (w 0x21940acc47f0f6a 0x35c64c28ce68e4f 0x1a0c34388db0c86 0x15c428281fa9b17) (w 0x23fc334841d0caa 0x60a6ccc95f048a 0x3664053827b1ace 0xd8c0f4819b0bbe)) (q (w 0xc14183835f06c2 0x166c41c803b1b16 0x76406780e90596 0x1df439382fb05e6) (w 0x131425e85271b2e 0x1ed440183e3042a 0x19920ecc86503b6 0x171c20f85ab0a7e)))) (q (q (q (w 0x1cd41c6838b0b8a 0x1b0449783050d7a 0x299423c89f91b16 0xbec17980cf0596) (w 0x1df4293887f02b2 0xf8c23181d91b2e 0x56643281db1006 0x2a2c0a080851071)) (q (w 0x68416480ed03b3 0x56407a80ff0efa 0x36320acc80310ca 0x33440ca82c99a4e) (w 0x176a393c4db08fe 0x166c1c289010c06 0xbec17b89c706aa 0x1df40c689f9019e))) (q (q (w 0x76c3da84630e4e 0x130426d83870b76 0x3fc668877c8e4f 0x56426d872701ea) (w 0x5660ea847f1006 0x56440c87b51b29 0x1c9e6c5830482b3 0xd6418282cb05e5)) (q (w 0x349e49e888299a3 0x76c542c3591509 0xd7c55c8a489acf 0x334421184dd0d7a) (w 0x27cc61484bf0c82 0x30444fc8bd11b16 0xfec17d887f019e 0x118c0c685b106b2))))) (q (q (q (q (w 0x2062668c77d1106 0x359c6688d9595d2 0x200c1f18d2710ca 0x1df2668c88303b6) (w 0x220c66880ff1ace 0x5660ea880302b2 0x1c0a0eac10106d9 0x2a3c3094cd18212)) (q (w 0x562547c88707d6 0x271c17d41598a52 0x182c63f4d2781da 0xf8426981d49acf) (w 0xf1444288870da6 0x1c4a6cbc4631a7a 0x32543684d998d36 0x366e4f088a4992b))) (q (q (w 0x2a3e44b8935151d 0x28626cecca30271 0x367e26a843f0796 0x20426d0c4c113f1) (w 0x53c0c04da38bda 0x325e29f8c969b4b 0x369e26384cb002d 0xe4a0acc1591b01)) (q (w 0xddc5de4d819b32 0x36a60c787429b33 0x1c826d5c3530fb1 0x10842bc4dad82a6) (w 0x278409c44218b02 0x36be148839293c3 0x1c846d8c56f0bbd 0x4e24bcc5a112f2)))) (q (q (q (w 0x275c1f34b3b9676 0x13341428d549b67 0x307e2668c1e9b6b 0x169a5a3cb4715b5) (w 0x132c6c74db78936 0x36e654688629b1f 0xc126ddc49f1719 0x1b3434486f11932)) (q (w 0x4da64cc6d30da2 0x43c6864dbd80ca 0x36fe43583ea9a1b 0x258a6e0c1890eb5) (w 0x60c188820318ca 0xe0c08881a118aa 0x35dc01f8a6c92c7 0xf841f2843d0aea))) (q (q (w 0xcd45be85c508e6 0x1b2445088db078a 0x118c36986cd13ae 0x258e2f789628aeb) (w 0xb445becb9b06d9 0x4dc17680650b22 0x191433f88310de2 0x1b4c36886c90d9a)) (q (w 0x36c41b846310de 0x315607a85211063 0x370e0c18c650bbd 0x35442cd83830336) (w 0x3154290887f1062 0x1992418c5ef10fe 0x12f44184c55883e 0xcd44b1877d0d86)))))))) (q (q (q (q (q (q (q (w 0x20e2418c1591106 0x13b46134963829e 0x66c3da814503b2 0x1bc45cd8d7683b3) (w 0x1b342c481f911b6 0x1b4c2ba89f50d92 0x309e1668463078a 0x2df26e2c52110dd)) (q (w 0x16242d581f90de2 0x15d461389f50d9a 0xb3423183c50da6 0x245c68e457581aa) (w 0x20dc2ba8dc496fb 0xf04332457582b2 0x19d444b84871122 0x183417684c5097a))) (q (q (w 0x20dc2ba8c2788c6 0x15d60ac82cd066a 0x7643be4d1d81ea 0x1e20ecc0cf01b6) (w 0x1ebc21386231862 0x2cbc1b686091322 0x1af4497847b076e 0x404597c89713ae)) (q (w 0x19ec33e80ff0206 0x309c26284bd0cea 0x34740ec860d05da 0x136c23185ef10fe) (w 0x56441b8335059a 0x2c5c66741d9842a 0x2284631830505d6 0x1b4436486890cfe)))) (q (q (q (w 0x34d2613c2cd066a 0x107a667c69b0cfe 0x1c4463d89910532 0x1a8c4d0867f112e) (w 0x10f41e083e10d5a 0x854596847307d6 0x19f26e3c159059a 0xbb433a867b165e)) (q (w 0x118c26284bd1b8e 0x5641668335042a 0x371e1e28dc4965f 0x200a6e4c8d10e15) (w 0x24bc67341d983b2 0x19d433e88970c86 0x7626e5c43719cf 0x372a0ecc8831062))) (q (q (w 0x762418c0db01fe 0x43c66841d98bd6 0xe1c293860299a3 0x33c30641d983b2) (w 0x373644c83e09b97 0x1fea0ecc52903b1 0x367c47f4dcf8a3e 0xbb41b083330716)) (q (w 0x7dc344867f060a 0xb3436989f50da2 0x275c6cb4dd1878a 0x19d433d8d97912e) (w 0x1aec6cb86c09ba7 0x37562f988189b2f 0x37526ebc5ed101d 0x12f447f4dd583b2))))) (q (q (q (q (w 0x17ac6ea4dd9898a 0x37546eb88649bab 0x23046e24dd583b2 0x1ed41958af89baf) (w 0x1df406d8dd695f3 0x3d444184c10222 0x67c4a58d8c9baf 0x376e26d847f093a)) (q (w 0x37540ec88190efa 0xc1c1348afc9bbb 0x1b1419c86891912 0x377406d84790c1a) (w 0x118c6eb8803059a 0x375407a88830982 0x22f26ebc1d902b2 0x21426d847f093a))) (q (q (w 0xb7c1b889091072 0x375c6ea877d1306 0x522484c1d91032 0x33dc24e86af00be) (w 0x136c231847f088e 0x121c0a680c5106e 0x1aec269889702fe 0x33c23c8a650d8a)) (q (w 0x11fc1bb819f18b6 0xb3426084db08c6 0x24244018ddd82b2 0x220c40c85f110fe) (w 0x1df40ec8dd71baa 0x377e57c860c9213 0x20640cf8c5b019e 0x130423f84db0efa)))) (q (q (q (w 0xdb41f24de19106 0x1354269848100be 0x111c24e84e50292 0x40c41b84db08fe) (w 0x1b6c6f088030202 0x11e436088db13ae 0x11fc0cf8c5b019e 0x220c26084db08c6)) (q (w 0x1df42f8887f1212 0x20640ac8dd51bae 0x2dec437490983b2 0x7a4101859b0b8a) (w 0x220c46b88d915f2 0x99c57e4af986ee 0x10dc18384e10672 0x200c1668c89187e))) (q (q (w 0x1a246eb8a6515f2 0x24d4362867f0c8a 0x1cd436086bd0d76 0x118c06d8479125e) (w 0x17c443f88830982 0x20640ac8dd51212 0x377c40144e183b2 0x130406d84e101fe)) (q (w 0x5646ea89091106 0x150a270c1d91032 0x28c444247ad8f5a 0x25dc6bb4909888e) (w 0x1354269848106da 0x76446f497788c6 0x36320ecc4e10bda 0x76469044e181d6)))))) (q (q (q (q (q (w 0x347443f48df8efa 0x200c40c88830a4e 0xdf433c4a3191be 0x159c2a485868cf3) (w 0x107c2af842894cb 0x371c148826b087a 0xed42d5866d0d66 0x171458b86110c16)) (q (w 0x24bc39b80dd08ea 0x234430d86830e12 0x2cbc5be867d0cfe 0x15d4080810318f6) (w 0x90c122852710fe 0x76410a8bd90cf2 0xb3419a87b5106e 0x206446f8803035a))) (q (q (w 0x219423181591106 0x3712135ca310efa 0x183406a8c270da6 0x4446c688030036) (w 0xcd441b846301ea 0x35ea214c4c102b2 0x11fc214860d019e 0x136c3be8159066a)) (q (w 0x220c40c826b0982 0x1cc150823e84d7 0x4ac3c0423f8312 0x11fc36184b70336) (w 0x200a214c86502b2 0x764214455f8706 0x32cc40c826b1106 0x220c0ac881904d6)))) (q (q (q (w 0x10a63da89aa84d7 0xcfc5fd4575857e 0x6d43da842911ea 0xcfe0ec826b0efa) (w 0xe1c3be81111bc1 0x11e446e84e48853 0x40408189770c37 0x118c5f58ddd019e)) (q (w 0x111c260883702b2 0x127421488031bb6 0x1df423f833f10ca 0x220c135857510fe) (w 0x364219fc15903b2 0x4ac23f84a1034e 0x200c19584368853 0xafc5998af50aeb))) (q (q (w 0x11e4362867f0332 0x2194260846301b6 0x220c0ec81590852 0x27ea15fc33f04d6) (w 0x102c61687210b6e 0xddc0d384f509f2 0x76423f84a10853 0x1e0619f812b04d6)) (q (w 0x68c59985750735 0x18643ad8377057a 0x1b1446d867f0db6 0x1e0443284c108f2) (w 0xcfc06d82bf10fe 0x7640ac846304d6 0xe7a0ecc5291106 0x31fa135c1ab14d2))))) (q (q (q (q (w 0xf2c62442bf8caa 0x276c411433f879a 0x316c03f8b5e8737 0x6544a58d8d0292) (w 0xfe01f83e68aeb 0x11fc2f2849d0ae9 0xe4a2bac77d03b2 0xfa32ac18f0542)) (q (w 0xf1c36689f513ae 0xd8c0fd403f9a7a 0xd0418283070ca6 0x1aec6cb832d0d12) (w 0x85423d891d0d8a 0xb3401f81d90b76 0x371201fc46302b2 0x118c01f83b51ba2))) (q (q (w 0x134c2238159106e 0xbb41c584e8807f 0x1a2433f86d9060a 0xb3444886d1112e) (w 0xd06392889083f7 0x11340c788e30ca9 0x1c962dd88d28ca7 0x27523c0cdad02fd)) (q (w 0x234606d82ed17b6 0xf94221806d1b7d 0x11ec36089d707c2 0x237607c846306da) (w 0x237e0ec85e510c9 0x200a48ec0071acd 0x29242ac8a11007e 0x190425f84dd0d7a)))) (q (q (q (w 0x16ec231813513f2 0x13540ac80db106e 0x1c942ba818d09a6 0x237c2f1887f0b62) (w 0x120446e403f83b2 0x178c43f803f01fa 0x76446f84d509a6 0x5642ba80db106e)) (q (w 0x348c11c8a04807f 0xe5c49582b111ea 0x1e2211cc36f0332 0x16ec46980db031a) (w 0x236c36d898889bb 0x120c49c8a168f13 0xf6e01083db10d6 0x18ec44b8cf70905))) (q (q (w 0x20dc23183db0276 0x21fc3c4847b01f2 0x36c0c68c110bc6 0x8e21edc4dd08c6) (w 0x200c1ed881906a6 0x237c26e80f501fe 0x7640ac8575007e 0xf344fa403f8f6a)) (q (w 0xd8c5ca423983f2 0xd8468743db86c2 0x153c1c28ce889bb 0x22a42e58d551a36) (w 0x16c426680eb09ee 0x35522bacd8d010a 0x2b4c4324789899a 0x1ed40d0857491bb))))))) (q (q (q (q (q (q (w 0x15d40d08d628aeb 0x7643be803f0f6a 0x2e9c1a3457590ca 0x16c43da88df8b9e) (w 0x11fc26d82c891eb 0xb262ba877d032a 0x19e41a38d2d0485 0x7640ca82c917b2)) (q (w 0xb263be803f0f6a 0x11fc09584a1183d 0x76458788028aeb 0x15d4432492b807e) (w 0x1b4433f84368aeb 0x30a444883410716 0xd0607f82cd01b6 0x245c3378333086d))) (q (q (w 0x18f4335836106c6 0x2f4426a889f13f2 0x3fc1a08575031a 0x20dc0ec84631256) (w 0x56416480db007e 0x764164cd95007f 0x318433584e483b3 0x7c4eb86db0c26)) (q (w 0x248c1cd86c111b6 0x404081846308f6 0x13e200fc44703f6 0x2fe43c443418936) (w 0x34e43b087888717 0x53c5c5439b97f2 0x154456d40c98192 0x16c41a38b908aeb)))) (q (q (q (w 0x40c11c466b8ec2 0xe6413b82568473 0x261424142579356 0x227e48f84789123) (w 0x247e0f783c713e9 0x2a8a02ac05507a9 0x112449243d580ea 0x176c1a8836a9247)) (q (w 0x345a495c5b10ec2 0x252e1a883530356 0x1a1c1da8c7f1121 0x8e44be84750c16) (w 0x118c16681f11b2e 0x71c5c54891878a 0x13241cc836b002a 0x13fc45f85b10356))) (q (q (w 0x26d227fc8e906a2 0xd4c27f48bf80ea 0x24ae49584ff88fe 0xd7c55888910fdd) (w 0x205c4088447107a 0x16bc292851f0aa2 0x1e3c47485cf096e 0x1efc06e80d50b62)) (q (w 0x2fdc1a345af8a52 0x1fba2d7c78f0b5e 0x176c2ac8ab11a0e 0x11e435d89350bae) (w 0x23a42e78551096e 0x22462d8878f08c6 0x25de1668dd305d9 0x1e3c1a383811079))))) (q (q (q (q (w 0x205c22389770fde 0xcac5468525101e 0x147c40883c51122 0x24ac3b487bf0b5e) (w 0x14022d7c1bb0a52 0x140617d82f50b36 0x13fe2dd84ff15e5 0xd12448c0ed0a01)) (q (w 0x1f643c7889117ee 0x13fe2d784ff0ed2 0x1d1a2d7c6bd18d5 0x231427f492b80ea) (w 0x62c35f44ff8b76 0x26260c5873c8d7f 0x2b224eacc950da5 0xe8c1b64a0599fe))) (q (q (w 0x69c13a8a04942f 0x1dc4ea4a0586de 0x28c6140831493ab 0x23e40f581cd15f9) (w 0x339c18383051062 0x36c07f82cd1b16 0x2a8e2fb8ae69493 0x2b261668d8b060d)) (q (w 0x13fc5518a490f7d 0x231468044ff8a52 0x13fe55185bb09fe 0x2b6a524c3451375) (w 0x20f41c283451a5a 0x13fc3ec878f068b 0x16ec46244ff9546 0x1eac4a544ff89fe)))) (q (q (q (w 0x252e27f88130bee 0x252c26d847f1b09 0x2e4a4a5c4ff1026 0x27544344aa38936) (w 0x2756294851f0f9a 0x2a8c3bb80db08c6 0x3fc50287fc95a7 0x2a8c3bb85f701ea)) (q (w 0x33c67a8904940b 0x1ddc2fb846313aa 0x17de42f8a051546 0x28142fb8ad30fcd) (w 0x13fc409894b10be 0x17de549824289ff 0x20f2482c0a70485 0x1ed44a5c35106d6))) (q (q (w 0x40c0f7899c93ab 0x1c9427f89d4933b 0xc5c10485f68e4b 0x1b1463686ba8bef) (w 0x74421b49d588f2 0x33fa0e8c64d11f2 0x1c9440c48f986de 0x2ac42fb44ff89fe)) (q (w 0x1c961578a568bef 0x5b40a980990e41 0x6e41214a0582d2 0x36c0c68b648373) (w 0x1e7c1b0800094af 0x73c3448c9116ea 0x11e444f86c5039a 0x2a4e0f882cd08c6)))))) (q (q (q (q (q (w 0x16ce2d984c90ba1 0x164416882cf0f9d 0x5ea551c2ed0f9f 0xdf4695417b829e) (w 0x2b4e2a388e886fb 0x65447a81630289 0x7c44fa877d01ea 0x2c3c40182cd1062)) (q (w 0x21bc1e28ad30656 0x1fac3e984630a3a 0x178c23f8525093a 0x17e426688a882c7) (w 0x7245c5416382c6 0x5222fcc015038e 0x2c6448e48318222 0x3f407c86450db6))) (q (q (w 0x11e44fc86c511b6 0xd1c5a648a988c6 0xe1448ecadb0aa2 0x2ac40dc4ad39806) (w 0x120dcc5d10aa2 0xd7c60140058a9e 0x2bce031813895cf 0xedc2e7832b1545)) (q (w 0x33c4457847b096e 0x1b3433f88db0de2 0xf1444286d10d92 0x20cc2d8851f10da) (w 0x2a8e23184ff10e6 0x2bd60c6807716b1 0x173c3fd832b1799 0x221425b85b1161e)))) (q (q (q (w 0x19fc46d8897115e 0x118c38987090e0e 0x13ec33f8cf095f3 0x156c25f84b90da2) (w 0x118c2dd8909110a 0x13fc2238af50376 0x2d346a38a069633 0x14f42ac8b190f4a)) (q (w 0x147c57c85810afe 0x13fc5518447053a 0x2be61af8c909547 0x2c3c4004b2f907a) (w 0x22143688689165e 0x2cbe231851f10da 0xf1444284731b99 0x2cce22384631212))) (q (q (w 0x14f425b89810b01 0x173e2d88b4d0b9e 0x1e942e78c4b068d 0x111c14e851f1666) (w 0x173e27f8aa3165e 0x22ba4c0c7b115a5 0x1a6c46d839309be 0xd7c25987130e12)) (q (w 0x2a8e4d78c030ab2 0x19c1b687ab0ae9 0xba423a8b4d044a 0xe4c1c784df0656) (w 0x1c2434d866311b6 0xb822bac4b30e26 0x75423d42e1831a 0x7c46cb823913ea))))) (q (q (q (q (w 0x7561e28463059a 0x13fc14e84471545 0xd7c14285749547 0x6ec4d78c030ab2) (w 0xa7455180db01aa 0x13542698981088e 0x15d627f84630b9e 0x15d62ba878315a5)) (q (w 0x2a4c2a88ab10ff1 0x314c1a384b7169a 0x21744d78c03050a 0x13fc41287a110be) (w 0x13345ea45cf8b62 0xfd42fc87889303 0x26bc6018b67050a 0x173e2d8847f0b9e))) (q (q (w 0x24722fcc3b70f9d 0x1e844d78b670ade 0x36c1cd47898b62 0x173c3c489810f12) (w 0xe2a1cdc5750a3e 0xe6c2ba87c90f06 0x15d629e8d088737 0xd1c12185550ba5)) (q (w 0x293c66488688b9f 0x16022e9c5310a66 0x1b3435e8c6b1632 0x13fc14e8463110a) (w 0x31845e44789888e 0x11cc25f84b91a0a 0x247603389b48f9f 0x1354269836d19ee)))) (q (q (q (w 0x1b843e7847509ca 0x1c2c38888db12ae 0x35422384630e12 0x1f3e1488d3686db) (w 0x341a1cdc5e10735 0x12cc3eb8707126a 0x26bc60185590706 0x147c22387e50e5e)) (q (w 0xe2a4c0c4ff0fd2 0x1eec4c087e30f0e 0x208a1c5c1630736 0xe6e00e8cef1346) (w 0x12ca4c0c4cd1a99 0x22a452b43f187e2 0x2842454c18d08c6 0x132426787210ad6))) (q (q (w 0x156c6614a578b62 0x4446a08a109527 0x238c1ca4aa38706 0x2b4e0e682ea91c7) (w 0x18ea4eec0eb13b9 0x304425f82e50382 0xb844548b290276 0xa742dd8077031a)) (q (w 0x70627f832d08c6 0x16c43da8d290371 0x172428141b994ae 0xbc2b581cb12ba) (w 0x12dc2678b37113e 0x13840b4402f89fa 0x154412181510cf2 0x654694802f0ba2)))))))))) (q (q (q (q (q (q (w 0x1df40dc8803059a 0x11fc26d849d0382 0x21fc3da883710ee 0x16c423187d302c6) (w 0xbe1c587eb0656 0xbc0b4c8eb10c9 0x280a017c38b0656 0x6341708af50902)) (q (w 0x20a2172c447053a 0xd6c1a388299562 0x6e62d887b50372 0x1ebc6b5489f8716) (w 0x524304805f0dfe 0x7ec1db80f50202 0x111c231801f133a 0x31ac4578cd9059a))) (q (q (w 0x275c35e892f0d26 0x245c0ca889b112e 0xbb433a867b0cfa 0x1df444f8803059a) (w 0x11fc26d849d05ca 0xa743f5883710ee 0x58c43f87d309fe 0x7e01785050716)) (q (w 0x21942f284cd11e9 0x7e1c5801f005f 0x7ee40181951545 0x1df426a84d303aa) (w 0x21dc22381c10f12 0x21bc2d8887f106e 0x1df20b4c32b02d2 0x111c172897703f6)))) (q (q (q (w 0x21fc27f883710ee 0x5a4017886f0b62 0x1fac3e98163003e 0x25401b401f8716) (w 0x11c2017c09904b6 0xb744bf83290196 0x5a603382228197 0x5920e0c8e505d9)) (q (w 0x52c0648d8d0052 0x14f40ca85b3028a 0x1274223836d1a12 0x11fc27e88eb10ca) (w 0x21fc3e9883710ee 0x36c3be80cf02c6 0xe2c2d887eb003e 0x19c4d3402989fe))) (q (q (w 0x75603d88388193 0x34a20fdc103123d 0xa43da83470b62 0x2842014c38b0372) (w 0x21dc1b68c6b0ab2 0x13fc14e88dd106e 0x316a0dcc5b110fe 0x27d407a81951ad2)) (q (w 0x6e440182cd03e2 0x11fc014886f078a 0x1f4c3da816308c6 0x7c06d877d019e) (w 0x3232014c38b0fd6 0x29e05580a7050e 0x3342055c2d71901 0x17cc4fd41638222))))) (q (q (q (q (w 0x96e1d3881e8373 0xde2143c9c712bd 0xe9467b43299a7e 0xde62f98a6286db) (w 0xcfa238c52f192d 0x17cc214433f874a 0x16ce2988a928853 0x972053c27f014d)) (q (w 0xddc568425d832a 0xe0018d6e8dff 0x7f23c4c1971971 0x166c4bc41fd878e) (w 0x207e1d18cfa8f5f 0xae244fc3591205 0x71c48042b9892e 0x23960728d189153))) (q (q (w 0x1e2237fc5f10dfd 0xe940fe478980f6 0x1ebe1c287ae83fb 0x27e240fca4f103d) (w 0x19ca475cc53096e 0xe0c5d7467380ee 0xe2c16b85e1156a 0xa1447548f58a3e)) (q (w 0x1e940c689af107a 0x16c427f846310ba 0x26ba475c0ff0bc2 0x3fc23189d50ab2) (w 0x16c4475890d03e2 0x1e0c1a248eb8bc2 0x22461ac88909203 0x1e2c486c5e10689)))) (q (q (q (w 0x1d7c67088ea8f17 0x1e2c2f084630b76 0x17843b083448ebf 0x1d7e3af85e11122) (w 0x23d43af85e11201 0x31221c5c38b0a3e 0xe2a221c44300de 0x1cc09d438b8a52)) (q (w 0x166c18b475f8312 0x7c43b82c88f17 0x2abc6ba401f8716 0x32f435d42c99562) (w 0x2d1428648918d8a 0xf8422183e491d7 0x23d625b8c3a8887 0x178c2d887b51531))) (q (q (w 0x24061c5801f10fe 0x34a443781f10439 0x23fc122824d050e 0xd8c32f86e5000e) (w 0x280c320864506c2 0x21dc0c68bd11b36 0x247e14e87b5106e 0x2af249ec93d10c9)) (q (w 0x25763da8ab71492 0x257e07a801f0716 0xd8c1e08cc10ac1 0x31ac684825106c2) (w 0xe541c988851322 0x1b7c34d88970d7a 0x118c27486e50db2 0x23da4bbc447053a)))))) (q (q (q (w 0x20e4459814f0162 0x3b40a1807b0102 0x61c0c7875b06b2 0x1b7c4ac83948163) (w 0x26844eb869b0e22 0x134c50b84430d5a 0x2c44bb848109aa 0x11fc26d8447093a)) (q (w 0xa742d8883710ee 0x40c08080f509fe 0x2192459c0ff0efa 0x3fc3be88b31a8a) (w 0x1ed407a895f1006 0x2566480801f0716 0x1af40fe84fb04d9 0x19041da824d0cbe))) (w 0x13542698b3b1652 0x1dc09a82e1148a 0xa740c68af505ca 0x1fd888e))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,3456759799952514301659015063176339587286056964),(1,93702598165064096694992915),(2,140754468946125),(3,12987016787981436035104),(4,51509329287318229683920247373133037572),(7,119860593524869),(9,119860593524871),(11,119860593524883),(12,657604719426961424),(15,1139509667610402836),(20,1139509673046237269),(22,7969808689242353901701),(23,129757540098189),(27,1062973770564927620),(31,9150346227176918655041),(35,84929621543246900267909127),(42,117661570228367),(83,1040455773099253903),(85,100617461899397),(88,5132063713272030835552875702657057),(96,6937267458483606772770989324541956),(97,12544200348019135275027),(98,130869245464505973024653331),(100,34155733387751284634075143),(101,75566202618110426616389815),(111,981897982156111924),(113,25389877416324768745963524),(130,139105000104124),(172,761166616981053492),(175,633893309866034219464864678024),(177,84122774044726),(180,1333091880732508167),(189,855768051907453070),(219,1391642524783001622),(220,16779059393),(221,548888),(222,136903627645081),(223,4612122914324513988628),(224,19647332235247982129578004),(232,960734560909759639418044620804),(233,1315079681447600132),(234,9150274191577006022788),(236,1116985623434682453),(243,810742502202318980),(253,3210102794234831904775),(254,11327897825714056824992960109111575364463067578388),(263,819750800968704134),(264,1035927981531660455),(265,1035923583082487942),(267,1072075721353374567144484126761),(280,27381252195),(281,1806001728584532012),(284,3800421137435417001991),(286,1135012671898681519),(287,4169256927621164466193),(289,102266259734690),(293,10920963408737201324040),(299,77380587498735597725696160),(301,32039670540121858879045636),(302,8117297060244500955284),(304,1067474069577007252),(307,1657386790648406055),(309,9445602257236074447001),(312,1612345298024652847),(314,9445602261084432236694),(321,945856537129287827),(323,99517480665250),(326,14905446628855839596585),(329,981902380337037398),(331,11806208974138261053457),(337,18610368442077862137924355328336510980),(342,1085473625552068770),(348,1040455223410442393),(351,89162190343223924555874370),(355,1080969475564830864),(356,6752283039184784113809),(368,34155733387751284633968660),(384,1072075116632156291904443719688),(389,31133049957874784706805782),(403,105015844151461),(404,100617461874836),(415,262474421489161483201370275844),(416,9445854485755523760281),(418,140754468380834),(419,139100905914530),(423,123708011520162),(424,16980123821),(427,139104395632802),(435,3910993502292410744876),(436,869299743725289634),(437,106115691282594),(438,32039855025580842439712786),(442,7674777877104563585159),(444,68009198643311589585002644),(445,12544348973408069525524),(446,12819202210),(453,1139547600761561108),(461,34155733378734739530358789),(464,80273342496835),(468,138554573168781),(469,887298196832829572),(470,896305396087570564),(471,950348591616016516),(472,124804368744580),(476,1459212463857246212),(478,13691822212),(490,1477242804748230673),(491,126457663250566),(493,2150098845719631841347876782391300),(497,1491011),(501,15053020595190753755202),(503,923326993851793540),(504,34156213048135947745828889),(505,932334193106534532),(507,34155733486812333420478472),(508,986377388634980484),(509,16980517045),(527,1657386791655301168),(528,1657386792527716400),(532,136354543108289),(539,11363577188362450542617),(545,446469242895869996771437017549746372493318),(546,12987016787981905797152),(554,1153054010859167904),(568,309519165997544756919495245870),(571,12544200349122673803284),(596,1531276106215890964),(601,13577312605486631624745),(602,1126023616599310490),(620,32040039506532928642973762),(622,14905446628856175190060),(624,136349710737557),(627,8276094665860639745236720700375072),(639,139094060081216),(640,1153060605445709972),(644,1612349146651181143),(649,16040648838),(661,4612194975767178092576),(667,1135039063399170220),(668,6973432260398871388180),(669,126457663250575),(673,1639371844329504812),(674,1153048511153365167),(678,8892262985418631422092),(683,1648379043718479918),(687,16644562998),(688,1648378493358686254),(689,864795044452089920),(690,9445818433866076258457),(696,1080995317645164718),(698,13577871053489693007913),(701,119688268305299409180672066),(714,1945622115810689074),(727,1914091971422199856),(729,279808000370424893023302664236),(730,15237573608719084118071),(732,1532015),(743,77380587498742194661343394),(745,1035890043883544624),(763,619039842045572910599080525974),(764,487301963791026689956416772804038889930793),(765,7969808679346279424133),(770,1751936540138848260),(771,104464343285907),(772,1769950938648330244),(773,1787965337157812228),(774,4612100396326377136148),(775,1751958533056086060),(776,1823994134176776196),(777,1842008532686258180),(778,7748447747163028619411),(779,15385147558010427047996),(780,12987016787981905371153),(781,29319919527918515348176916),(782,1445717610041311280),(783,1769972931565568044),(784,14021056788617746849869),(787,3481873),(788,3514641),(789,3547409),(790,14352044320389790793794),(792,1612345298024325127),(793,3350805),(795,1531274456545263621),(796,936832844864536709),(799,3449113),(801,3514649),(802,3547417),(805,3350817),(807,1319612968828518444),(809,4169401061503622692881),(810,11806425167262682431505),(811,1711436585126035507),(814,2892073),(815,3481897),(817,3547433),(818,32040076422541273222185026),(819,14942340130748496445506),(820,1783483730447679532),(821,1153060604505948184),(822,1819512527466643500),(823,1842030525603495980),(824,1396149423549374502),(825,10330568524684251570196),(827,2531609),(828,12550668438),(831,3547445),(832,2548009),(836,3547447),(839,80273342496875),(845,3547457),(846,208924121587804),(848,3252549),(851,3023177),(852,1481734860644696132),(853,2941257),(855,3394583760616229994504),(856,16980492513),(857,14610298737421724516418),(858,1896082519909613618),(859,132506252443793),(860,756685010740740136),(862,3481969),(863,10330613552982870114321),(865,4612100396326712680473),(867,29319919527919614859411478),(869,3449175),(871,9445818439364976591008),(873,1540287703248683030),(875,80273342496852),(880,3514721),(881,864771401797632064),(883,1134987379439861884),(884,1080944183911415920),(885,963850593599782998),(886,2941225),(888,3481959),(889,11437445226701466705942),(895,16174817442),(897,819735405523927094),(902,34156213124709237045723168),(903,1035908187637710950),(906,1315111018065862660),(907,684627416702812184),(908,1008890439170834528),(909,810728206269186100),(910,51177427936563469212387987540404125700),(911,51177427936563469212387987541813526534),(912,136354073264332),(913,1116993323170717828),(914,8892267488468502978696),(915,215427258796966969311368495124),(916,824256599887724694),(918,34156139337732942207516704),(919,1035926876180766772),(924,119998505593084561080893444),(926,10330361346455935025169),(927,1130534910794539170),(932,4169428084752600719427),(933,140750441693344),(939,17614096554156082120614521895129235460),(943,1261043631469527057),(949,1540287703248216083),(950,19647258416744840498020384),(956,1387177408666705956),(960,9150512914246113951894),(962,17181917367),(964,114359478132871),(965,1130507972356915350),(966,31133234447846164322787348),(968,1531292598890307652),(969,77378373745326065200660625),(971,120410953269398),(973,1396146123604934675),(975,1396163716931960851),(977,15385147574503101579341),(979,1648378493358686247),(980,1918569481602930360324),(982,33853944816841031409844268),(983,1117013667558613167),(985,89471283784231328468238340),(987,1747425245675167748),(993,7969961814378463568020),(999,122105677222655503727239217),(1006,12282405037),(1016,972877036053012630),(1017,12987016787981905698841),(1023,10330559500991047294984),(1028,103366241173637),(1034,12987985061900783452168),(1039,1010270297401675909507230244912),(1041,1477242806694608904),(1043,27808430103891370167140360),(1044,9224412468985757794466),(1045,3579082725450399875080),(1046,8486475169637500305542),(1047,8892253978219376681096),(1048,972878135564640392),(1050,2150190453584585897409895756611588),(1052,136349240836228),(1054,17181941950),(1059,1477224662806372377),(1066,17613609726801645310645872814238875652),(1072,11806425149670295044137),(1077,15089828501747556081668),(1082,11806479219254303899693),(1084,10330568516986596392967),(1086,8276094662233603991441755060322336),(1090,1540287703718486098),(1091,12618036870511105556559),(1092,1950085029682266120),(1093,2892057),(1094,12148121733),(1095,104465887043734),(1096,12581143367518601535526),(1097,779213455983067284),(1098,114860497212369227316109380),(1099,3383639),(1100,2810185),(1101,3383607),(1102,18740379517029239962648584),(1103,16980025491),(1104,3416445),(1105,37783101264017566625923104),(1106,10330568524683647590420),(1107,17181819091),(1108,1085471975949099180),(1109,2810137),(1110,139104932954332),(1111,1531274456680013844),(1112,118761685926041),(1113,42041865852448120049620020187522998295),(1114,84122774044758),(1115,3121521),(1116,37783433377478385121067088),(1117,1062970470419103796),(1118,972883632652992648),(1119,12101573072442370629649),(1120,3800443658184345960468),(1121,3121473),(1122,141303955292224),(1123,140750441693329),(1124,139104932823228),(1125,29319919527919614859722784),(1126,1544781406935744532),(1127,1013430876934512800),(1128,419242000493701092102178197566111518703622),(1129,17247993920),(1130,1616848896913981462),(1131,12282282134),(1132,12282380438),(1133,3416405),(1134,139104865411168),(1135,1153060609606779042),(1136,1445708812874547232),(1137,29319919473864323226796064),(1138,120957017727123),(1139,3449173),(1140,140754468831420),(1141,1400676115538296870),(1142,118757524684936),(1143,3121511),(1144,1992356458997481521156),(1145,2629943),(1146,16980516957),(1147,84672664223886),(1148,12953510051),(1149,1139548157295566941),(1150,3023207),(1151,262470492037476332793191841836),(1152,1139472284215058452),(1153,12617949331),(1154,837764099563708551),(1155,140750441808025),(1156,34155954870293305429254226),(1157,123708011364494),(1158,139104932503714),(1159,869296994543485073),(1160,1441256888481480736),(1161,972861642219094152),(1162,84122639433780),(1163,3416373),(1164,1153060609002676412),(1165,1265544484197122068),(1166,12101573072442370629639),(1167,1532681133032287983541359045679122632741963224627256934420),(1168,25692699239112873404039188),(1169,1477234008655208465),(1170,1477224662806372369),(1171,29319845709414273399390228),(1172,139100503318681),(1173,864770297587638281),(1174,14647012062339038109700),(1175,3514709),(1176,1391659019605147668),(1177,9297843613625530097688),(1178,3383655),(1179,116010759012502),(1180,123314603042287727034376258),(1181,1153045214162190489),(1182,139104865394784),(1183,10939973686),(1184,37781330218940160975093792),(1185,1445688469291941908),(1186,972865490711117833),(1187,1711489362825265212),(1188,141303954964544),(1189,140754468479138),(1190,29318849481633907656146969),(1191,1445724208050700348),(1192,1387154318989631508),(1193,11438107356452339728422),(1194,13540387581146570522690),(1195,3449161),(1196,9334444361196610183188),(1197,3579082725450534092808),(1198,1139547057448984726),(1200,3456759802610970310560007358970267057571020804),(1201,136349844816004),(1202,3449129),(1203,1585320401322909713),(1204,1878069772278267964),(1205,1589839396126556220),(1206,37783433305410893599178784),(1207,1387141674270367780),(1208,11990861078954968186946),(1209,100617461989524),(1210,2793801),(1213,16980336855),(1214,1396149973036736550),(1216,1153060607928680610),(1217,106115154460822),(1218,3514711),(1219,869298644079460514),(1220,10330613552982870097937),(1221,37782916796576829731733536),(1222,29319919527907518889558048),(1223,37783433354950489835978772),(1224,1540282755446382662),(1225,19647332235247982129446932),(1226,1585329197751697440),(1227,123159866179671),(1228,37783433305411993916112928),(1229,138000387637410),(1231,14020088513050473668653),(1232,3514697),(1233,2695465),(1234,2951794330158475034632),(1235,34155733387751284634075144),(1236,1589788262325714952),(1237,140750441808034),(1238,69823804902881143901438114),(1239,16980582638),(1240,277331515939624790701357154348),(1241,103366375415972),(1242,1477242806694625288),(1243,12101573072442370629657),(1244,990895284665188492),(1245,103366375415981),(1246,11806425149670160670752),(1247,475423382946137693177195593753),(1248,16980582616),(1249,1477219165248233497),(1250,99517748904069),(1251,103915996954786),(1252,508966136084504593),(1253,26296571794562482562048004),(1254,1711436584052219964),(1255,141303955292272),(1256,103366375415941),(1257,99517749108884),(1259,3481929),(1260,1481701871268839432),(1261,1481731012152557588),(1262,8117414157133347430533),(1263,1139548159443697837),(1264,19647332181193240051105800),(1265,1265564827779727392),(1266,29319845686869884097691656),(1267,1531332180906229780),(1268,2793753),(1269,12544222866021097775172),(1270,2810165),(1271,14508622639543973983731720),(1272,1265559329550417942),(1273,26297272838392927807021076),(1274,26297162157928486757777430),(1275,12282405014),(1276,27808430166941764950343700),(1278,1531332181376016466),(1279,10330424401798990340103),(1280,2629913),(1282,74961518311344329976971412),(1283,140754468847806),(1284,1396146124611698710),(1285,1261030437799796758),(1286,1445673074249875464),(1287,19647258394216945212899336),(1288,16779165879),(1289,7674638263316085088398),(1290,1396198901304148006),(1291,32039855016569794759639046),(1292,29319919505397767626555414),(1293,1261030437799796756),(1294,104464343220247),(1295,13577312588992682000429),(1296,113260906021007),(1297,594278926303732231058777817224),(1298,62870046267194771252543621),(1299,1071983720074371111),(1300,972865490711134229),(1301,4169401060404446363656),(1302,972861642219094049),(1303,8855513642148115456150),(1304,1076464776828543126),(1305,720660063086346249),(1306,720660062951104521),(1307,9298023808193998979227),(1308,11806208974137992675345),(1309,19647332212727234408218646),(1310,2582850441485029261320),(1311,8302025743848468701344),(1312,1661854653530554376),(1313,104465887019161),(1314,1771072099553707761684),(1315,1333091880732508185),(1317,1612349146651058246),(1318,15237506057473788264470),(1320,14020088513049064382509),(1321,1477242804882251784),(1322,113811198836890),(1324,8117414164280642797713),(1325,19647332235249081641205782),(1326,633897844481704544924962390160),(1327,187472101801992),(1328,136904298913985),(1330,9445818447612588982445),(1331,109413689344135),(1332,106115557081250),(1333,31133455808773400576704534),(1334,33249260460539738727956502),(1335,8117414164280978440340),(1336,1860043277261791270),(1337,34156213174254881468891184),(1338,1337599329254555670),(1339,69521019978091384634785926),(1340,1657386792661942317),(1341,9445602261084499361952),(1342,118209782243481),(1343,1040455769877504071),(1344,9445858992652679569586),(1345,972865490711134341),(1346,139100368961689),(1347,9445602261084633686176),(1348,8781474434586324025489),(1349,761196308224704647),(1350,16711950489),(1351,4605248180335926218953484603356482119204487172),(1352,3023129),(1354,106115154460838),(1355,124257968619629),(1357,126458199326803),(1358,1080981565830127687),(1359,37783433377477284535599152),(1360,124807187701924),(1361,9224453027221464154265),(1362,124806717800596),(1363,118761685328007),(1364,1017921279804940452),(1365,1040432131183132807),(1366,1612349146651090982),(1368,105015642783906),(1369,131403921899695),(1372,16778772591),(1373,100617059303574),(1375,8855301943827497287845),(1376,106115154485398),(1377,6494006103054195196039),(1378,104465887043719),(1379,14429888659),(1380,215427258538703538483110264852),(1381,1013429776952729733),(1382,106115154362518),(1383,1080969466973855761),(1385,11363464594523139973161),(1386,1396256630228049942),(1387,12282380441),(1388,12282405017),(1389,140749166706850),(1390,1396163717401862163),(1391,1396149973036507155),(1392,1531277205727518788),(1393,42041906434598487902924655738575257632),(1394,855771900198133895),(1395,16980582463),(1396,2072769),(1397,10805051408),(1398,13208332681418425950249),(1399,981897982156210240),(1400,11437229051169969717255),(1401,10330361346455935041543),(1402,29319919473864321951539220),(1403,12987070831176964505632),(1404,11437841569857290018857),(1405,102762089251004092925550615),(1406,3910998008641286946860),(1407,208915598762076),(1408,1711436584052031547),(1409,136353871487108),(1410,65289927183388373549236359),(1411,1396161518378606630),(1412,140750441906352),(1413,103366375415956),(1414,16980517102),(1415,17181941943),(1416,108210298300744259745538086),(1417,56826646987983072070380302455355416580),(1418,940931148534558564588571697184),(1419,1711436584052072507),(1421,1914056232663302169),(1422,140753663484094),(1423,1477224662940590105),(1424,1477234009393643528),(1425,1333088032240345093),(1426,76171551124778208997146814),(1427,1914056232663302152),(1428,14508622630536774728974344),(1429,118761684787223),(1430,15089819494550180372486),(1432,1589788262325731336),(1434,12986944723789992796192),(1435,139104865722574),(1436,15975263196342934249477),(1437,2951785314162053398536),(1438,17181819073),(1439,7674638256168252850309),(1440,66800715491499987898056844),(1441,118210788769939),(1443,140753663000738),(1444,1153054008443052194),(1445,14429905074),(1446,139104932954300),(1447,1072075721095066099219031072776),(1448,12987070831177568526368),(1449,12617949347),(1450,138000857333908),(1451,118211593429015),(1452,29319919473846178935898120),(1453,9297978721614351212598),(1454,12953493667),(1456,1589797059492626440),(1457,255035295425001063863829135368),(1458,29319919527918515347783700),(1459,1153058959668330702),(1460,1153060608935772366),(1461,1121515609998917656),(1462,14429905077),(1463,1153058959734964386),(1464,6493974569610130817159),(1465,118761685925959),(1466,11437445232199360462895),(1467,11437445226701466550279),(1468,136349710721158),(1471,131407076188294),(1472,140754200223897),(1473,1585329197751713884),(1474,139104932864215),(1475,16711950552),(1476,756688860172288040),(1478,16711876801),(1479,1540298698834763798),(1483,118761685434515),(1484,118757524643975),(1485,1612350795918622799),(1486,972865490711117959),(1487,972895727750684820),(1488,132504104599705),(1489,7674638263316085088392),(1490,1661888742552027174),(1492,720660063086321797),(1493,824251100920053800),(1494,815243901531111464),(1495,8486358058452854882472),(1496,17181450402),(1497,1612345298024448007),(1498,255045269985471697525504524313),(1499,1153022121867575458),(1500,12148162693),(1501,7121298999747663904913),(1502,137455665160382),(1503,226504764604424),(1504,1477242804882317329),(1505,4612122917624860639254),(1506,4612194978516762591264),(1507,114859759342597481028755488),(1509,12617964804669589348377),(1510,1387141674270367764),(1511,16980345025),(1512,10330613566177009647636),(1513,136904298954968),(1515,17181843631),(1516,140749233717398),(1518,932349588215693462),(1519,103366241099924),(1520,140754267545831),(1521,140753663287486),(1522,77380144857966262831538351),(1523,2695489),(1524,941366134325903510),(1526,16980517039),(1527,1139548159443837116),(1528,1153045214162190481),(1529,120411020517526),(1530,1121514515453911188),(1534,9187491964736656031892),(1535,761192459732680849),(1536,100616455241875),(1537,16980582590),(1538,7231938909799955103877),(1539,972861642218995745),(1540,19647332235249081641074710),(1541,309504657153557798708773650454),(1542,11806353092076256960529),(1543,1612420065151172678),(1545,118761685926023),(1546,1153045214162165920),(1547,972895730904801415),(1548,118761685901447),(1549,93091900179186579986096153),(1550,127008023134343),(1552,1261025489527685137),(1553,87970997067791),(1554,138003206561927),(1557,120960977617050),(1558,140751515803838),(1559,123709555343565),(1560,1657386792661819409),(1561,140752589619408),(1562,116010624778388),(1563,1008926177124515936),(1564,720660063086247957),(1565,16980517084),(1566,11806479192865823432736),(1568,119860593524820),(1569,1085467027878199441),(1570,8523368657781697724548),(1571,15101075618),(1573,16980582575),(1574,15385147560759206117436),(1575,981897982155882520),(1576,1000352269719158943043713048608),(1578,7464206540632769634495988763213872),(1579,972861642084851847),(1580,1040449725517127830),(1581,74961665921310322167300244),(1582,1013428126947401881),(1583,1017926228882333860),(1585,15385147558008279416877),(1586,131957436235919),(1587,9445863475360914858144),(1588,124833028351988749761298454),(1589,1657386792662081584),(1590,130881457479341079802462230),(1591,1071974922103275670),(1592,16711950551),(1593,1153060608667254963),(1594,7969961801733610045575),(1595,968389931113570457),(1596,65289927286972264288927876),(1597,6247145584145743035067464222392326),(1598,1918569482702643314692),(1599,119687567288493311217205314),(1601,1126030761008660642),(1602,1067476821242126496),(1603,15089819494548301324294),(1605,1071983720075411495),(1607,31132127499068961018159112),(1608,11437445230550093045801),(1609,10330559516384411435016),(1612,33249260460539738191224854),(1613,33551602631941034418470978),(1614,118761685827737),(1615,1477237308465479748),(1616,10920688686960707051537),(1617,103374594950219900188172295),(1618,12617996332616565317651),(1619,104464813072519),(1620,815239503753166984),(1621,7342619381939397869702),(1622,972895729294295190),(1623,99517749035161),(1624,2150190453584401461496005454520324),(1625,4612122914324849532953),(1626,1035946675981140174),(1627,11806353092076257017881),(1629,1711436585126027349),(1631,1333091880732491801),(1634,96716463884617087231197205),(1635,1860043276791988246),(1637,180326282944580),(1638,99515735515187),(1639,71945804071843358302318007261224648710),(1641,1612356293946564646),(1642,15237474527328594223145),(1643,119989097627488584571437060),(1645,119989023840511190087385094),(1646,16980385982),(1647,8296352310013454361379438493581316),(1649,13577884562641187070032),(1650,10920981434130827100168),(1651,11400479697451006214164),(1653,1711473419906539573),(1654,869295345343234198),(1655,1333091880732368901),(1656,11363487112520941248532),(1657,7305658333200229924999),(1660,1126013719048093846),(1662,140750441865369),(1663,12752183459),(1665,140754267152567),(1667,13208364209364596613161),(1668,13577312604387119996969),(1669,1639371844329504829),(1670,1134991228871409788),(1672,12953346102),(1673,1135026966690889852),(1674,131952200777792),(1679,17181368470),(1680,17181368473),(1682,981897982156013608),(1683,815247201072857241),(1684,16779108527),(1687,7231862348606625349765),(1688,14020088505352482988085),(1689,114859316620739711664037924),(1690,435612606275438937280907693534607654928390),(1691,14905446628856040955950),(1692,8264952076524132671509),(1693,111225344855139287015350305),(1694,1540278906819895303),(1697,9445813956106448535702),(1700,17181425775),(1701,1153016073479782550),(1703,8855513642148115513498),(1704,12282380311),(1705,6494042131851214160008),(1707,76472675441733133845823633),(1708,1747420847360221188),(1709,105015642857634),(1710,140754267267271),(1711,7010550962617083674769),(1712,12618036865013211652115),(1714,139104999932077),(1715,2150175607069896720337864199553028),(1718,13577312601638340788271),(1720,1062255322732092060519150829588),(1721,9445818456959310487712),(1722,6752292051881731293334),(1724,2150145887743171664255145149112326),(1726,100616253898804),(1727,136351724003460),(1728,1661864000788758560),(1729,74960153139684087954612356),(1730,9335174020763913560216),(1731,6936754982421592703109),(1732,16980582583),(1733,11474266673745844420628),(1734,136349710737540),(1735,136354543149262),(1736,9445849990953130721440),(1737,1117016417277452433),(1738,16980574272),(1740,16779256001),(1742,6937351691901245574968838457573383),(1743,34155954870289456265691158),(1744,309514329408786528776199782420),(1745,1157562008867749952),(1746,104464343261326),(1747,123709890871443),(1748,6641476438212456382497),(1749,1139514621653680180),(1751,11806425149670294937632),(1752,137452846563503),(1753,233651590184968),(1754,1139542112465313954),(1755,140754200305817),(1756,1121528258879160416),(1757,1121519466880442520),(1758,1261021641035644935),(1759,2150158273491163044391430960373764),(1760,1116971876787429401),(1761,9224453027221933916310),(1764,3023157),(1765,5497692734502107316277),(1767,136901412306998),(1772,2535563671855448907461402672087084)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2613087,get4 s2613087 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2613087 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1df44ae80ab0e45 0x20dc43b85bb03fa 0x2564480801f09fe 0x200c46e838b1006) (w 0x247a0fec38b0fa6 0x111c57a84d509a6 0x13941ac88fa849b 0x225c35e86d91a12)) (q (w 0x13fc23184850d9a 0xd8c337426d888e 0x11dc40f825106c2 0x236c35e83950726) (w 0x1b9436d86df0d36 0x21ba128c4eb0e5a 0x16046948707198e 0x1744130853d050e))) (q (q (w 0x1ed41ac80ed032a 0x118c25b82e58b62 0x10b42ef4477888e 0x5940528175016e) (w 0xb94040808d166e 0x1d6c6c6835901da 0x9440c3818f0162 0x9b426a84d308ee)) (q (w 0x111c24e824d0efa 0x21dc231847f09b6 0x13fc14e85b1003e 0xe2c3e989591202) (w 0xe2c00f893d03fa 0x13fc1c58877007e 0xfe0a9817e803f 0x27d2058c1cf05dd)))) (q (q (q (w 0x7f607f8bb50b22 0x225c25c86d910f9 0x93623184850d8e 0x1b44643864513fd) (w 0x3fc2318485049a 0x1c40c489e0849b 0x33c1ac850080e3 0x1784128c029003e)) (q (w 0x32c414824284db 0x269a065cab109fa 0xc4c0f48077078a 0xb5c065886f1afe) (w 0xd643da85b108fe 0x32e27f83fb10fe 0x15bc1fe8b370f5d 0xe1464385df07d6))) (q (q (w 0x20e416c803b0486 0x240c17a84d509a6 0x21fc0658803049a 0xbec1fd81e103ca) (w 0x33c3be818d06b2 0xa427f85b1003e 0x1f4c3da883710ee 0x238432a40cb84da)) (q (w 0x36c2126c18f089a 0x274c6c1438b870a 0x11363da82d70156 0x5d423bc0810285) (w 0x5942ef83bd058e 0xbc2b5850304c6 0x2cdc26785c903c2 0xd1469482e5050e))))) (q (q (q (q (w 0x65424e84471166 0x1ed42d8846308fe 0x200c1fd887f053a 0x7c06780cb089a) (w 0x13fc1c3826d0fa6 0xbe27e802906b2 0x19c03782d50f51 0xf1445989a713ea)) (q (w 0xb8c27f801f08c6 0x4ac017886f03e2 0x33c065844d1006 0x1f4c1fd887f003e) (w 0xa200fc26d0052 0x7c43287a1121a 0xa60cd84f6803f 0x2c42017c1f10615))) (q (q (w 0x1b4436686890de2 0x7c2f282508197 0x94635e8684803f 0x226c44b863f1b39) (w 0x7a136c6910d2a 0x76400f42c78a52 0xef200fc2c710ee 0xdc441e41d98812)) (q (w 0xb964458134858f 0xc4a185c0771351 0x90a1a2c1c7038a 0x1f3c1c943fb8412) (w 0x2b2c05b444d8722 0x60a27dc15302e6 0x9dc12144ff814a 0x112c6d9864084ef)))) (q (q (q (w 0x13ea280c75f00e6 0xbb227dc08d0336 0x91c1ca45c9859e 0x2652123c33305e2) (w 0x19430843339116 0xe941d384828cab 0x95e0d98256874b 0x23d7c0fd15e5)) (q (w 0x17f412b4001839a 0x3314112425786a6 0x190c32f869906a7 0x17f614e81390c82) (w 0x308212bc4cd04ad 0xb3400047cf8312 0x17f2000c2fd07c6 0x155412145fd80ee))) (q (q (w 0x1a6c3318352903f 0x26dc24084e886a7 0x17f41a986ad0dca 0x1dc223818d053a) (w 0x181431780e08bfb 0x11ac65240e18376 0x20a60cb8d568c5f 0x384478846b0909)) (q (w 0xe6e012839a90fb 0x22ce223829d11c5 0x2bc246ec09f016d 0x19dc5e648e38206) (w 0x246c09a4677826a 0x1afe07f86be91e3 0xf9a039c0730eb5 0x163c47548fb93b2)))))) (q (q (q (q (q (w 0x164c475c9f5060e 0x3d43c541fd83fa 0x246e1bb8be29203 0x7c40fec0ff03f9) (w 0x7c41e281fc923f 0x25661af8d48927b 0x90a4aec0750ea1 0xd646d542af855e)) (q (w 0x25de57c85dc92bf 0xb0a4bcc62f01c1 0x834187497f84aa 0x26a65a98786933b) (w 0xe541c8829909b9 0x276603d814093ab 0x204a4f0c06b10d5 0x13f429649fb8bce))) (q (q (w 0xecc29e81cb0a06 0x1d44928581044a 0x181434f4925853e 0x15dc2dc82429407) (w 0x16c4694853d0aa2 0x29261c187bc8b73 0x338a527c10119ad 0xee252bc52f0a62)) (q (w 0x298e1f383e10042 0x2a4e53186a118fd 0x2a663338d3713a9 0x2abe06b80d10c25) (w 0x2dda4e1c3c51385 0x13743348611149e 0x17f41704ab586c2 0x2ade21885708bfb)))) (q (q (q (w 0x1e2c24982810a32 0xa062ed85dd0b32 0x295a258c4b109a1 0x21da55ec873088e) (w 0xb1a568c8690a3e 0x4ec0c6881313f6 0x190435e8a56858f 0x22e2163c7fd058e)) (q (w 0x111c163887b0982 0x1f3403b852510e6 0x14bc42280db0a52 0x1f9a163c5310a6a) (w 0x31c442f82c716da 0x1ddc42987fd10ee 0x14d624c89c0858f 0x31c443b48b990ee))) (q (q (w 0x1444477869c93f7 0x21141df81e90982 0x14cc2988491195a 0x27ec42f887b0232) (w 0x144424c88768a23 0x1ff456882c71172 0x118424942c790a6 0x1a764a884788a23)) (q (w 0x4d245cc29d14e5 0x7ac42a48ef81b6 0x19fc00082ea90ab 0x13ca4a8c2cd0d12) (w 0x101c2a149fb97d2 0x29ce0c784e894af 0xc4a578c1951061 0x1fc36b82df044e))))) (q (q (q (q (w 0x2bc60888af1010a 0xbae10e8cb105d5 0x2bce321892f1ae1 0x24860e783b71241) (w 0xc5a57ac5e516d1 0x7c3f0405b80b6 0x28843c54af98fbe 0x146c0e283fa9623)) (q (w 0x7c3cc43fb89fa 0x7c6204b198f3a 0x167428d4b2f8526 0x4c1eb4b338916) (w 0x1dc5984b378856 0x4ec010847c9663 0x236c372864501b2 0x7409a40218db6))) (q (q (w 0xf340fe401d8272 0x35fc18b4b4583f2 0x743094b5385ae 0x1a5444d863f15be) (w 0x2c5c334401d8d22 0x137452d4b5f978e 0x107c25384d894b7 0x17425b4c4e909d6)) (q (w 0xce45694b778b62 0x21f64bc887c95a7 0x122a4bcc5a10915 0x1b5a5bdc3ad075e) (w 0x7c3fa4b7d8982 0x112c4924b8b8fee 0x2e4602f8c06924b 0x90c4cd83211501)))) (q (q (q (w 0x15141ce839904aa 0x16ac238432186e2 0xcd41c745458b5a 0xc5402686d68b5b) (w 0xdbc45e82df1506 0x31aa45ec983033e 0x6743a64a81974a 0x269c02f80750292)) (q (w 0x2104458883f078a 0x235c54685a103d2 0x1f1445e880b15ae 0x212428f884315e2) (w 0x2ae454048bd8a4a 0x22f42d28d209573 0x16cc2bb48bd8222 0x2e4e534839895e3))) (q (q (w 0x62451c4b958366 0x2c665c28b18974b 0x2e160e181c7195d 0x88c1ca88b51721) (w 0x19ec48b865f0d26 0x17c45a81469723 0x22d45164ba7801a 0x88c32f8697072a)) (q (w 0x2e4417680cf174e 0xa7428f870f03e2 0xb34008800d002a 0x14a43c14a2d866a) (w 0x1ec423f8a2d1723 0x29f438187b90a4a 0x12644e08b850e36 0x4400680150dc6))))))) (q (q (q (q (q (q (w 0x29f629287b4945b 0x15642d689af0f71 0x1bc434883c50a1e 0x1e7464886851136) (w 0x1ed45c2871b145a 0x54371829d03e2 0x29f43d88011001a 0x19a452788ea974f)) (q (w 0x19d410e8ad3039e 0xb343d587950cb2 0xf141b0836303e2 0x24d46a4850e976b) (w 0x130c54f4bc9878a 0x134c0378471151e 0x1e842238885134e 0x17ac2ad85890b1e))) (q (q (w 0x2f243cf850f0a1a 0x2ed444d8897126a 0xd8460187b9078a 0xa745d3835f06c6) (w 0x1ec43d5879503e2 0x1c6c516879d14fa 0x1b8c3b087b5170a 0x2e44008800d002a)) (q (w 0x2b5c3814a2d8f6a 0x3400881c7145a 0x1e92516c761002a 0x1ed45168a7d8a3e) (w 0x2a3e24b84f8945b 0x41254fc457185d 0x133c5f741058b62 0x35406e8008970b)))) (q (q (q (w 0x10d46374009859a 0x336a5d3c1830866 0x119c23c4bb581aa 0x119413888fe97ab) (w 0x9c63d587950b1e 0x33c29c85ed0731 0x1d84516819f028a 0x2f6e24c88388a73)) (q (w 0x2fa651681bd0ec1 0x4400a86eb0f6a 0xf144fa4beb801a 0x2fbe0f88463059a) (w 0x171c2e2855d0a89 0xa2c395832b1502 0x241c5e483990f62 0x1e5426083770a4a))) (q (q (w 0x1ee45168761033e 0x2f261e281f1003e 0x11e429c835f1121 0x33c490860b0af6) (w 0x1eac3ca8bfd0936 0xb3411c801f0f72 0x3d408081f108c6 0x1d843cc86b917de)) (q (w 0x4400683c5145a 0x2f2229ccbeb002a 0x1ae429c87a10bda 0x1e6400a8011001a) (w 0x1ed42948a2d17d6 0x2f2621583d68a73 0x1c0c1b781630629 0x4400680150a72))))) (q (q (q (q (w 0x58e5168761038a 0x28b40b18b5d0f0d 0x2a04145890682c7 0x7c40b183c30ab6) (w 0x28b42f687611a22 0x20e45c885250f62 0x58e008800d002a 0x58c3d08a8d0ec1)) (q (w 0x4400680151072 0x7162f98a8e82c7 0x14e619583351351 0xa742598b4f0e25) (w 0x6342238b9100ee 0x1d862ac8387145a 0x20e24d4cd8118d5 0x2a3e0088015001a))) (q (q (w 0x26bc58787610e05 0x4400680150bc2 0x14e41c847618f6a 0x28b40c686e50d36) (w 0x14e63b087b9070e 0x1ee429c8b7d1329 0x4400680150ec2 0x14e61c38a2d031a)) (q (w 0x1e623b0ca7d151d 0x33fc067870313e6 0x71c00a878705ee 0x28b40e18011001a) (w 0x1daa4f9c3c5070e 0x1b4348860b112e 0x367c47d8a9918fe 0x3fc5a28bc31432)))) (q (q (q (w 0x111c3d5879506c6 0x27cc19a8bc5078a 0x1ee41c38a2d031a 0x14e41af8a8f1806) (w 0x33fc38147618ec2 0x3400a876113e7 0x1d8629c835f0022 0x2a3a50cccb30dad)) (q (w 0x20545b44a7d8a52 0xc0435686e50e26 0x29f435c8077053a 0x63422387ab0f2a) (w 0x343b08387145a 0x27cc29c8011002a 0x3400a853906be 0x23e43c745398022))) (q (q (w 0x3400a87030a72 0x24f40b147618022 0x14fc44a47958d72 0x1dc35c47ab876a) (w 0x147c38781630a52 0x440068015151e 0x1c3c2948794902b 0x4400680150a3e)) (q (w 0x4400680151072 0x2ba43c747958ec2 0x17b459e48958a72 0x15cc29b83ed0ae2) (w 0x9c24f9c23b046e 0xc0c52382490ce2 0x198c30b89351736 0x1a8c2c9858f0d12)))))) (q (q (q (q (q (w 0x1abc1fe86ad0d4a 0x140c1d983bd1046 0x1ae438781f113e6 0x1ee426085290a3e) (w 0x1bac5478be9112a 0x1d843cc88150f2a 0x3400a85390f1e 0x111c0e481c30022)) (q (w 0x63414e8b2884e3 0xcd44d987868a73 0x2f2a338c1c30656 0x29843d0476193da) (w 0x23e4381478f84e2 0x1ae43c7879d127a 0x3438781630a52 0x1e3e28f80150022))) (q (q (w 0x5b41d48093006d 0x8fc25b80190362 0x3cc19a80db0d86 0x8dc2b9871b06ba) (w 0x1e8412081c90386 0x1b8c3dc812b04e2 0x54008800d0f32 0x102405e4241945a)) (q (w 0x2f21aec3bd0826 0x140c29b83a9081a 0x291a1aec1b106ba 0x35f44b2870303e2) (w 0x8fc5d280cf0d2a 0x1b8c14e851f0e1e 0x9041ae801905c6 0x28b4095808b0d72)))) (q (q (q (w 0x1e3c11d85290586 0x70c0e482710f42 0x3400a8573046e 0x7c452247958022) (w 0x19c417c8703019e 0x640c487950656 0x70c0e3824106ba 0x1ee428f870f0392)) (q (w 0x8ec16182710f42 0x28b4095808b046e 0x15cc29486b9053a 0x3400a878f0dc6) (w 0x9c43d08b190022 0xa840c48394838f 0x8de0c4873c8393 0x5400681c71071))) (q (q (w 0x49416441c78022 0x90624a848a8477 0x71c1d783ad1072 0xb0e24b8c9c84e3) (w 0xebc1d68bdb091d 0x63462788b5038e 0xfcc1fc8271186e 0xd7623f81c707de)) (q (w 0x1372338c4bd0b89 0x1e3e4ea873d866e 0xfbc1f985290e41 0xa7435c81c707f2) (w 0x2d9a3cac35d0726 0x1fcc25b8c730b72 0x30dc24c8717088e 0xfe41f783f304e2))))) (q (q (q (q (w 0x178434b86bd0ae6 0xec40e383af0b46 0x270434c86e10b62 0x302a2d1c8390f2a) (w 0x14a435c45b9859a 0x1b9434d8393053a 0x1b9c5be835d132a 0x1c842d18271186e)) (q (w 0x71c1f783f907e6 0x126450c87168b47 0x4e406986548f2b 0x14ac32284dd17a2) (w 0x1b5c4ca80210dca 0x30dc1ae83a10d1e 0xfe41f783f304e2 0x124c089871701ea))) (q (q (w 0x168c0e383af075a 0xfcc1388c3716fa 0xd760e383f907de 0xeb63738c031071) (w 0xd762d1835f06ba 0xd761ae8b6d0e05 0x20e232ac1c716f5 0x9c461b86550f2a)) (q (w 0x71c1fc83ef07e6 0xd7c1d6835d0e36 0x13143d542718b46 0x34c06c861086bb) (w 0x168e03b8c92875b 0xe7a32ac0a314d1 0x140a193c399064e 0x1304272439f8a6e)))) (q (q (q (w 0x9c45d88aee8f2b 0x71c1f783f907e6 0xfcc1388aef0bda 0x20e40e383ef07f2) (w 0xe7439f839884e3 0x2440b2473f8bba 0x1e8655d82128f33 0xb8c34781590dad)) (q (w 0xfbc1f982710526 0xfea3d5c1c707f2 0x226436948159566 0x236438b80f5136e) (w 0xf1416b846315b2 0xfbc1f982710526 0x2eda44ac1c707f2 0x30dc2f587dd05ae))) (q (q (w 0x1eac35c870f112a 0xfcc1f783f90dae 0x30da44ac51f038e 0x2cbc37384c1151a) (w 0x1c0c1e2891f189e 0x1c3c3d586b9112a 0x9c414986d70a3e 0x71c1fc83f307de)) (q (w 0x23e65468c4e9133 0x225438183c5123e 0x147c38787ab0d72 0xfcc1f782710526) (w 0x25124f6c1c707f2 0x275c2ee89b50b4a 0x29b4366835f0ab2 0x7c41e286d3005e)))))))) (q (q (q (q (q (q (q (w 0x285c02f86ae805f 0x3d408181010282 0x13542698195005e 0x27b461b84471212) (w 0x313c231868f01da 0x225438183c5123e 0xa4c28f870f1132 0x9c436b87ab0d72)) (q (w 0x71c1f783f307f2 0x285c3548442805f 0x110e23181030202 0x9c414980ff11f1) (w 0x71c1fc83f307de 0xfe41f983ef186e 0x84c56646a9838e 0x14142ff81b304ea))) (q (q (w 0xe7e0f3839e8f57 0x984281825914dd 0x12dc00c81b1112b 0x3cc06d86c30a02) (w 0xf141d583b10e2e 0xa4c00f86e70e36 0xfcc1fc83ef04e2 0x1b8c1cf8a8d038e)) (q (w 0x1aa438185290f56 0xeac1d88573186e 0x9c4149801f005e 0x71c1fc83ef07e6) (w 0x1e2c508401981ea 0x1c0c2b882130706 0x1ae41cf8443046a 0x1a3c1d885730a52)))) (q (q (q (w 0x3d401783ab0742 0x134c26a83c50a0a 0x7c37384c11212 0xfcc138829308c6) (w 0x640e383f907de 0x6428f870e8033 0x3ce1298aa88033 0x8d40e385ed04d5)) (q (w 0x11ec2fc82ec84a7 0x72c54b8d3084d7 0x37444a82eb096e 0xe540c3826b019e) (w 0x94c3718335053a 0x1bc407985a3189e 0x198c33f88db1142 0x1b24366869b0c8a))) (q (q (w 0xf1436982450da2 0x14a438786b9073e 0x1a3c1d885730a3e 0x1c6c23183ab0742) (w 0xa4c00f86e7005e 0xfe41f783f304e2 0x20e436b8019038e 0xbe0da88ce8033)) (q (w 0x2d4a129c58b090d 0x9ae10687b51562 0x118c23a8975193d 0x42c08a86ea84e3) (w 0x20403d86ea8527 0x118c3b0843685d7 0x171c46189bc873f 0xeae0c78a388743))))) (q (q (q (q (w 0xec648b88a11a65 0x18ba1f7c5890b89 0x13aa001c003057e 0x7c450442bf8986) (w 0x2f421780b487f3 0x17e61558a68885f 0xeaa347c29d0439 0x23aa354c44911c2)) (q (w 0x16b236bc1f1078a 0xb741214703853a 0x10c4248470f99da 0x1c6e1e7848a8e2f) (w 0x21522abc4270aad 0x65447247618662 0x59c51b816c8f57 0x86450a81429133))) (q (q (w 0xffc1dc421980be 0x79e44981e68773 0xffe22b845101bd 0x26ba449ca5d0bb1) (w 0xd1c26480df0ade 0x1e1c45d8b4d000a 0x163f685e10b62 0x300c4d7828515b5)) (q (w 0x1fb42f087870aa2 0x278c3af4005800a 0x4745bd48bb8892 0x14ea461cc450246) (w 0x293c63f44338866 0x26dc355850e8a77 0x233e09287d68a1f 0x1fac472c5ed1761)))) (q (q (q (w 0x25ac27248f98f0e 0x1cdc636872a923f 0x25ae1698854928b 0x1fa2185c30b1329) (w 0xa7c65049e38a4a 0x27ce0a9818093db 0x1e4a14ac2950b01 0x22ba2fcca7b0bf2)) (q (w 0x1eca339c67313d2 0x1943054793876e 0x19540c049e980da 0x21541834655872e) (w 0x177a504c59308ce 0xf0c50b4a159a9e 0x229c2454a198792 0x2d9a215c42d0856))) (q (q (w 0x1342453c51f0a4a 0x1a845314a3787ea 0x252e2f3894a8d43 0xc362d0830d0925) (w 0x28e63588db519b9 0x2c3204bc0970835 0x8c23d4a5d8ace 0x27aa0e9c1d3076e)) (q (w 0x1ec46e49eb876a 0x8ee0cb823a94c3 0x29b606c825b08e9 0xee61f383b907c9) (w 0x26e205cc09f0171 0x26e6155890f14d2 0x2c72537c5b716cd 0x16c446f4a7b8be2)))))) (q (q (q (q (q (w 0x103c20b84f291bf 0xc961928276882f 0xce01984130779 0x9de18f825504ed) (w 0x12cc11185591915 0xa1418b4413853a 0x1ba600c86e8862f 0x2ac20e3c1c70f61)) (q (w 0xeec28147b193a6 0x28344de4a7d83ca 0x71c16b87b0941b 0x1ec40638caa8f63) (w 0xb5c1878a670626 0xc3e28e81c70a2e 0x90c1fd8209062d 0xc3c28e81c705ae))) (q (q (w 0xcf440a89868413 0x71c16b8b0b13a6 0x215a18bc30f0a3a 0x317a1fdc7c719ca) (w 0x261c4dd451783c2 0x454555436986d2 0x267455983688f63 0x146c28e81c705ae)) (q (w 0xda618784fd041a 0xcf44c383491029 0x2b0406386e91012 0x71c16b831706d2) (w 0x1ba2063c30f0a3a 0x1ec4374431781e2 0xcf628e82d70156 0x8261a183550411)))) (q (q (q (w 0x39c19e434985f2 0xc5e0748316867b 0x2ac391833d0651 0x16642fb433d8a3e) (w 0x53c17c80cd03c2 0x14740e382d70412 0x78413586e88413 0xd2428f851d03ca)) (q (w 0x35fa104c2d70412 0x147c104897303ca 0x14f401985028413 0x12c0288579016e) (w 0x219418b85590362 0x10e422381cb0a36 0x104c65f875b03d2 0x275c35e8925148e))) (q (q (w 0x3d409b86410cbe 0x1dc43f829d09fa 0xc5a135c0cf0fa6 0x1df4104826b1556) (w 0x147416b8819067a 0x31c18785210a3e 0x1f1400f87c6818f 0x212c00f88588413)) (q (w 0x83610688d684d7 0x62187c10f13b1 0xbec0f282f505b6 0xcf6536847c8033) (w 0xd265af82911ad9 0x16a42c48c0f0bbd 0x104e0a8818086d3 0xa4a2fbc5f11235))))) (q (q (q (q (w 0x6a44ee42938232 0x1ec60d284fe8e47 0x173a0dac1b50389 0x45458241c5899e) (w 0x20260e38d4a8b9f 0x2e12164c1970591 0x6bc4dc48158b62 0xe961d287389237)) (q (w 0x22ea038c29b00e1 0x37449047398316 0x1aa60c786a89177 0x2d7a1d1c3a311a1) (w 0x6ec00448d195fe 0xe9e1d38a088013 0x1fb2490c2151249 0x2262492c77f01b6))) (q (q (w 0xa24c3c3a904c2 0x16dc5f04029898e 0xcdc14b499d8bde 0x26e600786e8852f) (w 0x17124ddc153029e 0x2cd2253c5ab094e 0x13744c649d98882 0x184419a82cd18c6)) (q (w 0x236c23a80251396 0x1b1c36d81030202 0x13042318b5116ca 0x5b412c8038931b) (w 0x272e20584091132 0xc6e18e831b0609 0xc76427893d10b9 0x2f2c24284230cc9)))) (q (q (q (w 0xe4a4eec0ff112e 0xeb41468c510e7a 0x191434d87af114a 0x1ac06c81368e7b) (w 0x5240278c7880d7 0xb0c24b81a11506 0xf5c1204a098226 0x30944164241984a)) (q (w 0x1fca416c59907da 0x2842533c18d1662 0x14c2cd82130a2a 0x60c46b88d91576) (w 0x14e0ca81110706 0x13e228ac195007d 0x16641204a6d8856 0x17ac24a851f114e))) (q (q (w 0x11b40b78c2a8483 0x13c42158d1317e6 0x9020b7c5eb092a 0x10ac619424187da) (w 0x12542638d13151f 0x5bc27a4a978bd6 0x9042f58495152e 0x118c46686d282df)) (q (w 0x13d629487d48483 0x7c41e280cb1109 0x147c43840cb88c6 0x2a5e27a893d119b) (w 0x17ac54b8db70efd 0x2a1c1098a94952f 0xc2208ac1150642 0x216a190ca470d02))))))) (q (q (q (q (q (q (w 0x223a0b7ca9702de 0x1a063dc80f51ab6 0xa6c0f48a890eb9 0x88440d8ab30516) (w 0x72c1a589c7044a 0x4dc067897305ea 0x1b4c44b863b0cb2 0xb5c06388710d02)) (q (w 0x5bc40287b9000a 0x2a343bf84f500ee 0x213424a885b08c6 0x1b4c45585a28443) (w 0x166c46c468188c6 0x23662f58d1e9157 0x25ce23189db1385 0x3d40b788d91009))) (q (q (w 0x216c27a88710d02 0x2134546877f092a 0x5be5c382210a3e 0x1e12110ca030771) (w 0x13d62cd83b98bd6 0x175a25ac1530969 0xb7c52148d98b36 0x280e0b7888293b7)) (q (w 0x290e07f81f11591 0x2a1e4358b390d89 0x31fa466c8cd1105 0x236c5388a8993d6) (w 0x2a5e231865b0cb2 0xa7440d88d3120d 0x2a5c10e89078516 0x22ec3bf81010c16)))) (q (q (q (w 0x20ec43d893d0dae 0x233411c87d503e2 0x280c43387ed059a 0x17b4463421d88c6) (w 0x2a240654aa98f72 0x2aa440d84dd1122 0x241c11180750eba 0x4045278611152e)) (q (w 0x24f436b83c50efe 0x7c4441883b10f6 0x219c16682390faa 0x73c0e684631406) (w 0x1fb4466821d0faa 0x8765ba8ab48197 0x22043f6c5251105 0x54c50a40cb8196))) (q (q (w 0x24f43ea487b8b6e 0x40c5354891919a 0x34340a44907879a 0x1d43ae819d0bf6) (w 0x169c4e789a700be 0x343466686d68b4f 0x67465480f5027e 0x269c02f80750eba)) (q (w 0x22443bf83c50b4e 0x1f5406588cd03e2 0x32e50188671106 0x220c06585251101) (w 0x206c4698bb08197 0xb12065c7b90196 0xe6412a889318ce 0x260a2d3c371073a))))) (q (q (q (q (w 0x169c48782dd022a 0xdc43dc819f073a 0x23146dd80cb100a 0x220c40d8a0308fe) (w 0x176a08ac8830a4a 0x73c30947b98b6e 0x32c02988049123 0x21c41e285fd0efe)) (q (w 0x22043ea88830a3e 0x280c43381150fda 0x26dc56b877e80a7 0x20143ea86cd13ae) (w 0x219c3f688810196 0x1b4a08ac3c51406 0x201423181151aa2 0x14c00282d70196))) (q (q (w 0x45606588051106 0x1408a80c710e1 0x32c402888300a6 0x14c294888280a7) (w 0x20403d86e680a7 0x32e0ce830e818f 0x11e42328467142d 0x4345cb411588fa)) (q (w 0x1fc23f6c4970dcf 0x14c42d88830932 0x14c42d8113109a 0x1eba3f8c195109a) (w 0x321c4358063008e 0x2a1c6d0404781b2 0x9a4137804708f2 0x199c47f828d196e)))) (q (q (q (w 0x1354231818d07d6 0x16a43c2404789a6 0x1cf42e085e90fae 0x2c5c20187e90fd6) (w 0x1b6c39a8af7000e 0x1f9c36288db125e 0x118c4f5818d0fb6 0x1f7c3f08af900a6)) (q (w 0x1dc0e9821a800f 0x19b41468cb704d2 0x2f1c3d783ad0ca2 0x1f9c34d86450cc6) (w 0x118c23c818d0fb6 0x2be43ef8053162e 0x299c3f440638fc2 0x337c43587e50a46))) (q (q (w 0x135426987eb07d6 0x18c36886e516a2 0x1c0c687db0fce 0x14c23c80d901a6) (w 0x1f7c3f0846315f2 0x1ebc6b38b5080c7 0x1cdc39a86450dc2 0x11e406980d900c6)) (q (w 0x118c0c687db0fce 0x1f7c3f08af900a6 0x321c09a4063800e 0x1354269848107d6) (w 0x1ebc5a88b17008e 0x191436d8735178e 0x1b1446d892f0d36 0x2be4029800700c6)))))) (q (q (q (q (q (w 0x6343ed87e70fbe 0x278409d40078fc2 0x24e415f4047826a 0x139c26a84d307d6) (w 0x22844d885c080c7 0x9a62d985088437 0x2bda003c4c1000d 0x7b4285426f831a)) (q (w 0x13043ef42bf8aba 0xf061e08b208807 0x1f5c49e851f0fc9 0xcbc1698c0889cf) (w 0x1b8400e80628a13 0x28ec34c81f5003b 0x63407f8291196e 0x3fc00e869883eb))) (q (q (w 0x9b607f826c803b 0x139c291c5290f75 0x147c2b78bae8e7b 0xffc27b84cb01be) (w 0xe0c2cd85b70bba 0x61c0c487430772 0x2a343b286950726 0x23e43ec829d042a)) (q (w 0xe0c48040df8bd6 0x1f940f486d30772 0x1b2c4b2851f0446 0x118c39e807701be) (w 0xa7454687650fbe 0x1eea06fc8f90fb2 0x1f7c06f815982b2 0x17ac2ee40df8fce)))) (q (q (q (w 0x2eba1ffc0df06be 0xffc27a873d9566 0x147c27380df06be 0x2a3429487bb0eca) (w 0xffe1d6847881bf 0x278a157c2bb055d 0x31c43f040df81be 0xeb433640df81be)) (q (w 0x23443c78dae8577 0x34c03289e90c22 0x19144508bd10272 0x265437286db0d36) (w 0x1f8c201800489cf 0x2cac4ad440381be 0x13d6223818d14ce 0xefc0408da912b5))) (q (q (w 0x12342488b97075e 0x100c47c87d90f0e 0x2a9c02f80df0fc6 0x17c27a87650226) (w 0x1eec47c87d90806 0x37c3f184470a52 0x45406781468f0f 0x156c36d806711b6)) (q (w 0x1f9c38684eb12b6 0x37c3f184470806 0x12441df87df0f0e 0xa7428f87e50226) (w 0x1eec47c87d90fd2 0x1e1c0898c070a52 0x1dc27a47878fd2 0x1f643f487870eca))))) (q (q (q (q (w 0x14a43dd840311f2 0x13d629280df0fc6 0x28da20ac41509a1 0x1c3ef43ed87da) (w 0x1427a88f90fb2 0x1e29180df0fc6 0x1d43a1819d1061 0x1d943eb85290f76)) (q (w 0x1b5a3a1c05f000e 0x134c50b844305aa 0x1cbc484827109aa 0x13043ed87e70fca) (w 0x1f8c2238463000a 0x19c28f844381be 0x56427a87e10e86 0x278c27a87e10fce))) (q (q (w 0x235457641598fbe 0x1d0e36b85910b26 0x1e1e260846308e9 0x225c31980c1115d) (w 0xed41db83eb11b6 0x135426986a50d46 0x111c48489b50d5e 0x130423185250fd2)) (q (w 0x1c00287db0fce 0x1f9406f87e302b2 0x13d43f0851f0e5e 0x162c4b440078fbe) (w 0x7c406440c18db6 0x147c3f2872f0886 0x12643f085250fd2 0x37c3f180070fbe)))) (q (q (q (w 0x2ae2064c8f90fb2 0xe0c46b859b03d2 0x1f943978ad70222 0x14943f4829d0a3e) (w 0x23e43ec80c90fae 0x12643f080df0fc6 0x2762064c523000e 0x32da0acc7a30db6)) (q (w 0x24b4334829106c6 0x1a6c295802109ce 0x1b6c4508b170dca 0x249a221c18d132a) (w 0xf24643882707ba 0x134c23488ca87bb 0x3244cb800689cf 0x111c4f1400781be))) (q (q (w 0x14a43dd807712b6 0x1f8c0648765031a 0x100c47c87d901be 0x32ec5e3854289eb) (w 0x1bf41f5869b0e6a 0xcf41ee86c5125e 0xf240c6844107b2 0x150c65d433d8786)) (q (w 0x124a1eec6fd07d6 0x164c2308b75119e 0xeb433683dd13d6 0x45458b8bc7190e) (w 0x1a6c34488db1142 0xcf413786e50db6 0xf0c1e483bf031a 0x37c3f184030fbe))))))))) (q (q (q (q (q (q (q (q (w 0x1f6c00288f90fb2 0x182c1a4433d8fce 0x1af408a80d901a6 0x1b7c34d88db1142) (w 0x111c4ca86e50db6 0x13d41e483c3067a 0x1c3f084030fbe 0x1d940c6851f0fca)) (q (w 0x1f8c3ed87e70192 0x23e43ec800501be 0x1e1e78c5c800b 0x177a064c1250501) (w 0x180a06fc4930a32 0x156463542818b62 0xd260758476867b 0x17cc1a785f90b4d))) (q (q (w 0xc1c5ab850c869f 0xf762c984610b1e 0x23fa201c3630c1d 0x150414a4477962e) (w 0x11ac3698002852b 0x1442001ca4f0c26 0x15545bb446b877e 0x44c1bb8ba689eb)) (q (w 0xfa603683e88a23 0x15e228cc0fb1b79 0x29ba291c5c30492 0x44c0a1455587ea) (w 0x4bc18d86688b4f 0x1faa18dcadf13d2 0x5445dd4005800a 0xd3400245f982ca)))) (q (q (q (w 0x184e33187b2869b 0x18ce534891b1aa5 0xa4647f82911361 0x104a1b9c37314d1) (w 0xade48782b706d6 0x213237ec2d512d5 0x11e2397c85b00a6 0x36c0df47658982)) (q (w 0x9d613a8b92837f 0x1e8e026804b0629 0x1d9a3ddc7f10efd 0x35c3ab47d79966) (w 0x1f664ba847c8eaf 0x21223edc8bd0edd 0x1f7e3bd88811966 0x219a3f0c3bb001d))) (q (q (w 0x66c44c416f82de 0x248c1a986ac8fc7 0x19ba3f2c075031e 0x6cc1a747e7866e) (w 0x1fa64e382f4869f 0x23ea29ec53d1699 0x1dc24680f516e6 0x1fa606787e88fd7)) (q (w 0x2772435c62111fd 0x19cc31d84c5097a 0x118c17e83e30b46 0x36c07f801f00a6) (w 0x7c1bd80529127 0x12c62588164919b 0x50c1a4807b075d 0xa361468cb6919f))))) (q (q (q (q (w 0x7d2468c3351799 0xf8c031866f06c6 0x2c52469c18d05fa 0x18f432188a10d32) (w 0xd8446948d5866e 0x1a64136801d0dc2 0x760c682fd07c6 0xe42136c3610a11)) (q (w 0xbf41f181f50636 0x1a243228139003a 0x63413688d30dca 0xf1c244401d81fe) (w 0x14fc14841f58206 0xa4614c85c7162e 0xc6e25d85ab123d 0x31fa1c8c0230c21))) (q (q (w 0x10c00443c7976a 0x12262f088de8013 0xb3418280090605 0x1ba2284c6890013) (w 0x1bf418448f9822e 0x240617e83e3060a 0x85a48dc56b0bb9 0x23e46224217859a)) (q (w 0xf8c19c876091f3 0x434622476185fa 0x67453048f991f2 0x248e17a8004923f) (w 0x1a2410b88e307b5 0xf6e16682fd07c6 0x24e605183850301 0x24e414389c70f31)))) (q (q (q (w 0xa1a074c0e9029e 0x1e6649c81650122 0x131c4b4c0131371 0x25a24b5c4cb1b4e) (w 0x13042214969802e 0x59c046845e8887 0x20324bac00b1376 0x20324cbc80b003e)) (q (w 0x110a4d8c80f092a 0x237a221c2fd07c6 0x45246fc5f50f3a 0x133c4b449b991b6) (w 0x190c09b49cf8992 0x32cc41f49dd8d0e 0x1f141cf87c693c3 0xb961728af6873f))) (q (q (w 0x2b4c3b28331074d 0x245c46d889b086e 0xb342d1863d0c76 0x222c30c43a781b6) (w 0x4e2445c989086f 0x35745b3498993d2 0x160420085b293c7 0x4742464a038af2)) (q (w 0x7243a24a1588de 0x48c37141c99002 0x7c434746e3823a 0x100e1b084028d1f) (w 0xee42ee859b0e79 0x1cf628f85eb0706 0xc44189837f0425 0x28de5d586b905be)))))) (q (q (q (q (q (w 0x29860cb81111751 0x130424f8b6d137d 0x299e3e487630f8a 0x7421a5c34b0009) (w 0x7dc1db867d0c1e 0xce44fa824115e6 0x118c02980db0662 0x1f343e28209073e)) (q (w 0x1f1c1e280ff059a 0xe7e3c18bb08483 0x298a307c51f0aa9 0x17b41cf49f58a7e) (w 0x29ae6e5814a873f 0xfd61fa846d1969 0x10fe21f84d509c9 0x6641bb811d0c0d))) (q (q (w 0x2a1e1cf87d294df 0xaee0fb81f90575 0x284c05a804f1791 0x1e32509c4330122) (w 0x156c16982bb1bb2 0x7dc43a8c99060a 0x121c368868903fa 0x2a2607f83c508c6)) (q (w 0x4dc0a680c513d1 0x319415d86690302 0x17ac1b485dd133e 0x2a241af836105fe) (w 0x1b4436681b10de2 0x7f43a0848703ee 0x1f141e287cf08c6 0x18ec3e9851f0f96)))) (q (q (q (w 0x1f343e086910e56 0x135a062c0ff0fa2 0x147c3e9414d894e 0x199c261852a85ff) (w 0x1a64372878f11a6 0xd840c686430c8a 0x135e2a68d24894f 0x310c01484550122)) (q (w 0x116c0d88bd7050e 0x1b4432287cf0e82 0x90407f8bcb000a 0xf141cf87bf0f06) (w 0x1f14231851f0f96 0x2f942ec40298f8e 0x299c3de42418ad2 0x1f3424c87630886))) (q (q (w 0x1f4426d839f0f7e 0x2db43de45698f8a 0x26fc3df87cd0886 0x14943e8839f0982) (w 0x2a0a2ecc7c50faa 0x27a635c878f832a 0x44c4f48aa711d9 0x14942b488b108de)) (q (w 0x17662ec87630faa 0x27a63de80f513ed 0x3d407f83290f79 0x139e25d84e693ef) (w 0x31ec11c88d70f79 0xec42e382e7049e 0x118c3e089171142 0x130419a860d01aa))))) (q (q (q (q (w 0xe7c3df851f0f96 0x5fc5278a48849f 0x1b2444286d318fe 0x59411e8213049e) (w 0x1f343e086b9029e 0x24c0c3846307fa 0x374171818f0e82 0x1f2c26083350c1a)) (q (w 0x1f1c3ea87c50a3e 0xc3c1cf87bf0bb2 0x63c3a081871712 0x2ea211ec39f0f7e) (w 0x1efc0c78741030e 0x14944bf424f873e 0x9e4127817302ca 0x2044e58a25017a))) (q (q (w 0x24c0c382e3047a 0xe7c3df818f0e82 0x2dc2048c0482e7 0x20444682870146) (w 0x1ae211ec0930f06 0x32c3c1823d01d2 0x1d040b98005047b 0xe7c3df8187031e)) (q (w 0x93e11c8bb482e7 0x1b1c3de8c7f059a 0x1f343e080f50222 0x8e41e3427988c6) (w 0xb9e23182cd131a 0x1ef401d87a111ad 0x6541738279176a 0x1f343e083350c1a)))) (q (q (q (w 0xe7c3df851f0f96 0xedc00142798982 0x1a2462688970472 0x1b9436d86d90b1a) (w 0x31fc224896712da 0x130446584d507d6 0xe1e284e708c6 0xc3a0819d0479)) (q (w 0x9e40028ad90f7a 0xff43e687c118fe 0xf14465839f0f7e 0x1f54260851f0f96) (w 0x1f1c3e2846302e6 0x1b844b340038bb2 0x8f45ba87410d0e 0xbd40ca88ff0596))) (q (q (w 0xc1958337065e 0x9e40028ad90f7a 0x139c46584d518fe 0x1f343e08173078a) (w 0x1f2c1fe839f0f7e 0x1f5426084630a3e 0xe2ec87c70f8a 0x121c36886451311)) (q (w 0x364069833f18fe 0x27dc4fc8bc30d8e 0xc3b1818d137e 0xe7c3df87cd0f82) (w 0x118c28f87cb07fa 0x1f1c3e287d50982 0x22944f440038bb2 0x19140c689bf026a))))))) (q (q (q (q (q (q (w 0xe7c3df88cd0d8a 0x120b9c7c70982 0xcd4306423d81da 0x3b6076800505cf) (w 0xc06781730ec6 0x1f542ec87c50982 0x3b2001c39f0f7e 0xe7c3df87d50982)) (q (w 0x2eb2076c7c5019e 0xf445d642f58246 0xbd45f98d250922 0xc3ea8cb3000a) (w 0xe7c3df80ed0ec6 0x223c00242f58f8a 0x6140aa8182867f 0x33c0b987c482ab))) (q (q (w 0x54c0ab84d6830b 0x2eb40cb809f02fa 0x3d44df87831886 0x1f1426087390e82) (w 0x1d8c067839f0f7e 0x15a43ea800301da 0x3b43b1818505ea 0x235410d41578faa)) (q (w 0x162c232843b0c7a 0x55c6d082e5026a 0x1f343e085690ae6 0xe7c3df818d019e) (w 0x61417a87c50982 0x55e3ea80ed0ec6 0x55c1da8441124d 0x1d8c0c687c50982)))) (q (q (q (w 0x1efc3ea80cf01da 0xb6c00240ed873e 0x53c5c4861482af 0x26620c2c18d0ec6) (w 0x1f1210dc5ab0976 0x1ae216dc7d50982 0x6343b182f58196 0xe7c3df818f0e82)) (q (w 0x9c41d98c04878f 0x2d421c82551132 0x20404687230c72 0x1f141f687ab078e) (w 0x136c28f87cb014a 0xb6c07685d90f8e 0x1d8c0c78741030e 0xf1e1cf87bf031a))) (q (q (w 0x9de0c082770169 0xc7c3dc85e910f5 0xc7e28f87830486 0x177c3dc858510f5) (w 0x8e45ba82a28883 0xe0c1c787bd0522 0x17142c6844106be 0x1b2439a8887162e)) (q (w 0x185c49786930d06 0xe405e83b30f0e 0xc7c122825904aa 0x271c00282e701aa) (w 0x12bc19582770146 0x204046816702ca 0x1e0c3e687c10036 0xe7c3df851f0f96))))) (q (q (q (q (w 0x118c0a984a50e82 0x97c01b41678f8e 0x167c1be809102ca 0x1ae40c280cd03ce) (w 0x5f412e809f095a 0x1f140b38b890a2a 0x63c3a081870f06 0x34940a9818d0ec6)) (q (w 0x1f541e3839f0f7e 0xb6c2ec80ed0006 0x16dc2f488a6806f 0x1b4c012853a819b) (w 0x225c3c3837b13d6 0x118c36d86d911b6 0x2dbc1aa8798804b 0x1f4413c85e9000a))) (q (q (w 0x2764223874118fe 0x1f343e084eb12ce 0x118c46581950f06 0x1efc28f87cb078a) (w 0x44428a4165873e 0x59401287bd0706 0x1f041e288cb0b6e 0x54c28f87cb0f9a)) (q (w 0x5963e387c508c6 0xeb434488971945 0x137437286d90272 0x14ac00e88d3094e) (w 0x3343e8416781fe 0x5cc4c684d502ce 0x1f0407f826d0f8a 0x12941cf87bf0f9a)))) (q (q (q (w 0x3363e381650ec6 0xdfc55985b70bbd 0x5cc4df82d70fd2 0x1f143b1839f0f06) (w 0x34940b280cd0f7a 0xe0c00e87bc819b 0x28da00ec7cd06be 0x147c16b8ac51772)) (q (w 0x1ef4136816682cb 0x1f04295801d02ca 0x27dc5e187bf0f9a 0x1f4200ec39f137e) (w 0x1d8c0b9801d0a4a 0x161a00ec7c7083a 0x10e43a080051886 0x31fc275896704f2))) (q (q (w 0x9844c68159004a 0x175c1be87bd0b52 0x159c2f48be30aca 0x1efc3c187cd0f82) (w 0x118c28f87cb073e 0x942754159832a 0x2b643de898d088e 0xe7c3df87cd0f82)) (q (w 0x1aca012c51f0f96 0x228c13c8c7f0436 0x1f440128005066a 0x1efc3e687c102b2) (w 0xfb400e841d073e 0xdc06687c709b6 0xc07685d905b6 0x12001c7c50faa)))))) (q (q (q (q (q (w 0x27c4dd401d93a2 0x1ec40bf8183153e 0x6d42f9842a804b 0x3361aa8004806f) (w 0x12076c1df0009 0xbdc002415985e6 0x59e446800482cb 0x120b9c2f90009)) (q (w 0x3c4002418585f6 0x39e073800481e3 0x12077c0ef0009 0xb6400241df85ae) (w 0x86e1a1800483cf 0x120edc1db0009 0x79400241e183c2 0x97e1ac800483cb))) (q (q (w 0x26fa130c9b30009 0xca4002427785c6 0xa462b1800484f3 0x12151c9c70009) (w 0x274c00242d795b2 0xb6016800485b3 0x1216dc9c50009 0x2a9400242f39542)) (q (w 0xbe6563800485ef 0x1217dc3570009 0x2b14002431f9692 0xd0e3ee80048653) (w 0x121aacbdf0009 0x310c00243579772 0xdee2fd800486b3 0x12055c0ab0009)))) (q (q (q (w 0xde400243c79252 0xfb61718d3886f3 0x12220c8a90009 0x240c0024287850e) (w 0x129e6938004894b 0x12256ca850009 0x227c00244af921a 0x14ee171889889af)) (q (w 0x122b1c2e31249 0x145c002456594fa 0x15a617189ca8a2f 0x1218bc3170009) (w 0xb8c4c340198032 0x161e3f880048b0b 0x122eccb550009 0x1eec00245e9986a))) (q (q (w 0xb8e17187e28bf7 0x12074c0e90009 0x147c42140058f32 0x125c1fa46159096) (w 0x1ae60e787608c73 0x1b1e1118a2707cd 0xbc23b0c0eb1a5d 0x46c3754799839a)) (q (w 0x277418347a18242 0x2c606b80b08f77 0x17b406bc79d1761 0x177c14085dc8fbb) (w 0xa8c52c82868503 0x1fa655985708fc7 0x86e0f3821b02e5 0x1f9a3f8c19b1b49))))) (q (q (q (q (w 0x24e415147e7865e 0x308c1c94005800a 0x5a4308488d815e 0x193c38a416990aa) (w 0x66c22a464f8a82 0xc0c2c88aec911f 0x7c0294899926a 0x14e28f8818803f)) (q (w 0x1a72236c46d0969 0x92a34ec91711b6 0x102c017424b839a 0x44c249402f836a) (w 0x214428f8858836b 0x9e611e8278913f 0x2162451ca8d10b1 0x1af469d48a58a52))) (q (q (w 0x262c39b87330a12 0x130417383350b8e 0x23362018d589153 0x17344e7838b068d) (w 0x26a22e5c5b10b96 0x1baa2e6c2a1031e 0x1e741878a770506 0x4440ca88a50a3e)) (q (w 0x2162187c85914c2 0x3d46e146eb9b12 0x1a244be830706be 0x228c4278c6b0e26) (w 0x147c42881f1032a 0x16c437587f7059a 0x1f1c42b829d10b2 0x14f42c048d3914a)))) (q (q (q (w 0x1a4443084470656 0x3244342889b0d7a 0x234c2ac8a0706be 0x147c4288857053a) (w 0x22943e388a3109e 0x21642f086eb0fee 0x2162375c8590a4a 0x19c1fd48d38a4a)) (q (w 0x214c341865b12c2 0x240e3e381f11042 0x16cc63588fd19a5 0x2c5c2e2890d8b56) (w 0x150429f89031142 0xb9c22380dd1152 0x4ac4108b6b0982 0x216c19a88a3109e))) (q (q (w 0x147c42881f10dd6 0x215c14e82cd10b2 0x22a645287c711a6 0x2c5c2e284071219) (w 0x22846268c631a62 0xcd428f88511042 0x1a3a203c4c1053a 0x1a0c32d83fb0432)) (q (w 0x130417380cf080e 0x213c375885b032a 0x22943e381f11146 0xb3442c851f10a2) (w 0x20fc45488d310ae 0x213c260883e8433 0x22a642d84079146 0x20fc17380cf061d)))))))) (q (q (q (q (q (q (w 0x1fdc45486a90e9e 0x1bac42d83350432 0x22943e388a3109e 0x77c37987f68433) (w 0x215a187c7c70596 0x23cc1d546eb91a6 0x1d3c07a83070656 0xdec54182cb0032)) (q (w 0x654005802d01de 0x228c42786eb0432 0x147c42887c703e2 0x512016c8a510b2) (w 0x65401688b5047a 0xbaa016c7f70432 0x15743368611017e 0x31ac14a839b0e9e))) (q (q (w 0x1c4c08a8b1712ce 0xf0c46d88a10dc2 0x196c33086630792 0x214c02f83fb134e) (w 0x111c14e85731042 0x101c451884f0dd6 0x147c42887c703e2 0xb45b588a50fee)) (q (w 0x34ba05fc12b10b2 0x1aa430b874f0766 0x64187832b0d06 0x22d400582db03ca) (w 0x8f405f814101ea 0x2144095802d16d6 0x1f1c42c81950a3e 0x228c42786eb114a)))) (q (q (q (w 0x2ac016c219080e 0xa4c13c40ab8432 0xb610c802d0156 0xb442d8219078d) (w 0x97c11e89228157 0x1c4c29e8d08817f 0x12b40e5868f0cc6 0x1bac223821904be)) (q (w 0xb442d88a3109e 0x216428f88510f8e 0xb645280ab0fee 0x17b401680d71019) (w 0xb642c802d101a 0x2ae119868d06c9 0x52a06bc1571245 0xafc38e4219847a))) (q (q (w 0xbb40e681cf0b22 0xa3c6b6423385e2 0x16e02c805a84f3 0x18c02387af155d) (w 0x24d45258482808f 0x13542ad83cb112e 0xa4e2f78be280c7 0x3b606680ed02e5)) (q (w 0x153215fc44914e5 0xbd2175c359011a 0x53c0ca81751752 0x24c040856885eb) (w 0xd9654387be861f 0x1e0c3e984890005 0x2d9c4168d248757 0x12542aa84f10856))))) (q (q (q (q (w 0x36c3af43c78a4a 0xfee54687d28797 0x5b2203c5b708d9 0x1e52236c08d01e2) (w 0xd6c1644569888e 0x10f42bb461796ee 0x1ec08b81408d1b 0x2606d80088dd7)) (q (w 0x122c278882d166d 0x66c64246f38b32 0x1e5600187d28ebf 0x1f2417f85eb078d) (w 0x31217fc7d30756 0x1ef40148bcb112e 0xf141fd87630e7a 0x1f1c231801f0bd6))) (q (q (w 0x1efc28f87cb0f8a 0x1f4c00187c9073e 0x3492001c2ff0412 0x17ac2aa8c1514da) (w 0x124a014c4950a3e 0x3062062c46f023e 0x1374544411f892a 0x16ac65d8a510a86)) (q (w 0x228423a83b5142e 0x1b2437d869b11b6 0x2f2c06983ad0da2 0x8261e284630f1a) (w 0x1ef419483431561 0xec08f87c70412 0x10743e087830f9a 0x9dc26584c71a4a)))) (q (q (q (w 0xc25b84cd0faa 0x1f2c3e283870ec6 0xd5c51b411f8a3e 0x13343ea827703be) (w 0xe1c3b18003096e 0x47e3e2811f0a3e 0x47c3de8b450411 0x10743e087cd0f8e)) (q (w 0x1f2c26584c71a4a 0x13343ea87d30a3e 0xfec3b18003096e 0x66c014411f8f8a) (w 0xd943e9811f0a4a 0xcc20884b08053 0x1f242dd8794823f 0x56c17a42098052))) (q (q (w 0x294089818311ee 0x1fcc3a081870ec6 0x1efc25b896709d6 0x14f213bc447150e) (w 0x15641428577068e 0x1af43e98c03135e 0x1f4422382770dbe 0x13242678d2514ba)) (q (w 0xa43e480030f06 0x82400f87c70faa 0x2ed408a40038f8a 0x82612083468053) (w 0x188c66582bf00f1 0x3545da86090d66 0x208c25f83e10082 0x19b2020c44715c2)))))) (q (q (q (q (q (w 0xd8417e83e302d2 0x1eac41c407986c6 0x906558883c82d3 0xc041807d1071) (w 0x9de145829d016a 0x1dec3bf83351379 0x16ac33842858ed2 0x8cc41a8bb2857f)) (q (w 0x164416782d1039e 0x1812119c2ed05e2 0x1fd2167c0f701f6 0x130430a42d196b6) (w 0xbc6282851f1106 0x74217ac7df102d 0xb9437282cf0cfe 0x36c17e83e309d6))) (q (q (w 0xb9608f816c83a3 0x740f087a10e51 0x97c3ce81df04c2 0x76e0ed8002803b) (w 0x1e7412b802d1b09 0x1c3425b848884af 0x1e744d784470ab2 0x149442b8003053a)) (q (w 0x20340168771031a 0x16bc320426184ae 0xb84522813b0a0e 0xb860c6829d00ee) (w 0x12dc4de869d0d25 0x178447488ad0656 0xbfc2a8824085ff 0x203429288570f3a)))) (q (q (q (w 0x213c2fa800304ae 0xb43b880db04c2 0x1e8200ec01d107e 0x13dc16489f31596) (w 0xdfc05182350f3a 0x1d3c266879d1302 0x203401687710312 0x17d400e818704ae)) (q (w 0x237a00ec261109e 0x2b9c4a64241899a 0x7c414e802d0ee2 0x1fdc001851f10a2) (w 0x215c120884f003a 0x14a412b880d0a4a 0x90606d88f0803b 0x95e07781e50309))) (q (q (w 0x248a06bc0e701ad 0x58c3d242618b42 0x39c0ab816482c7 0xb260f0818482cb) (w 0x43608681171071 0x124a17fc3d712f1 0x16840d58141009e 0x20e4086823d1246)) (q (w 0xb40de825701ae 0x98424740d78696 0x6f608b8147009e 0x244c027c04f1939) (w 0x4142c34261822e 0x986130802c8653 0x65414d80751119 0x1a6c31583550006))))) (q (q (q (q (w 0x63c22489670dca 0xca426080cb0eb6 0x219442581171032 0x35c0168261092e) (w 0x31ac4ac83928653 0xd5435e8003053a 0x13ac37286df0d36 0x13421aac87f088e)) (q (w 0x1f8c0a988dd0816 0x20245ec80050122 0x61c0c7875b00f6 0x16ec260860306aa) (w 0x45c40c812b145a 0x5ca1aac8651096 0x2442d08ac3157e 0xe2c1be849300ba))) (q (q (w 0x27c390818307a2 0x20544bd8bff00f6 0x28b40c3818f0eb6 0x16c408b88190256) (w 0xa741af8ae280bb 0x2ffc04f80030306 0x12e425f8c9a86cb 0xe7e2e6824d0ca6)) (q (w 0x2bc25986290e21 0x60c2ef809b0ab2 0xc03a839f06be 0x1d6c54582a1088e) (w 0x206409581bb06ca 0x21fc223811710ee 0xd542c3805d0b62 0x125c432884b0652)))) (q (q (w 0x65406b802d04c2 0x26e3c3801e80bb 0x1c941ac8ba3050d 0x20e46c68ae4822f) (w 0x11fc6c68c5a84c3 0x17b412b819f01ae 0x6140e18379064e 0x35e0cf892303ce)) (q (w 0x35a0e1c5290005 0x1f6c42540d78696 0x95e44486c483cf 0x35a03fc07f0005) (w 0x58c47240d7847a 0x2ef20b1c51f0256 0x193c5ed0e7e 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,421967749017621098016838501415330152333316),(1,1376296),(2,5977465740494602641460),(3,8523409190181364228249),(4,93694924242954495960981525),(7,119860593524869),(9,119860593524871),(11,119860593524883),(12,846758102799622196),(14,139104932773974),(15,8322211925),(16,13023815693936053395461),(18,72543851184592903635910801),(20,8052958443916356020440079561826310),(22,14362550358),(23,8302007728900069138585),(25,1613965),(27,8302007728900203356313),(31,120409275236502),(32,17678402926233532643996652875511517460376007796222298448633860),(35,3925312291963820732886496538083335138504343577),(39,972895727280791687),(41,15503720512),(42,117661570228367),(45,896320791733747847),(46,74960337481010839531733044),(49,15237519568273341603919),(53,10330559509787341668357),(56,2398355975300804952081),(57,136349105725449),(60,49183585940411122092622210867568721924),(63,84121834545192),(75,8707854109071898083461),(77,1531277205459083332),(83,1040455773099253903),(85,3910998008641085620268),(88,11363433067675876794373),(92,7674638256168252833927),(95,139100167544884),(96,1589839394113216572),(97,12544200348019135275027),(98,118210789040275),(99,9297848144166682435708),(100,1153053460432142519),(101,84122572824711),(102,12684992564),(107,12953264180),(111,75566387090065758589608086),(112,3099161102320341663748),(113,25389877416324768745963524),(115,84122639949876),(116,729671110430433332),(118,801735851360952372),(119,84122639835188),(120,10000310324),(121,124257968726189),(130,16980517052),(134,1117010915356762244),(138,102762605791365006471888902),(139,72845455206987181245661236),(143,76170591772470492047605908),(166,114860866147244104638644284),(170,104463672189070),(171,12013690932),(172,103366039732276),(175,633893309866034219464864678024),(177,16711688345),(178,90170222338100),(179,11610923060),(180,1117013664135692420),(183,138555176222816),(185,846774597487591476),(189,855768051907453070),(194,103365100077108),(218,118211594469529),(219,1391642524783001622),(220,16779059393),(221,548888),(222,65289927205902523059724340),(223,4612122914324513988633),(224,19647332235247982129578004),(225,2039848),(226,9445872489157440684194),(227,1966243),(228,792354167407083650600694890521),(232,170157302216110281359824228879834150019076),(233,102769467948633578021421093),(234,9150274191577006022788),(236,14027366532),(237,11073388584),(239,12282388532),(240,11611185204),(242,11074052148),(243,12281610264),(250,1540282755446136839),(253,3210102794234831904775),(254,3800421130838347137049),(260,633901773896662860164956135586),(262,127005875159175),(263,819750800968704134),(264,1035927981531660455),(265,1035923583082487942),(267,130868618329269356340879401),(268,972865490711019572),(269,102815344263220),(270,3456759802611396243640586916833859183545827332),(272,812114055796262785337379569668),(280,27381252195),(281,487335527000796358573901588477979444715540),(283,10330469437794794242065),(284,3800421137435417001991),(285,968374536742650001),(286,10268876852),(287,4169256927621164466193),(288,25691887514817985297719318),(289,102266259734690),(291,96725429056282854917668884),(293,10920963413135516311560),(294,4169401060404111065105),(295,65965028594442885849791366539604541461),(296,3023159),(297,1540298698364862486),(299,1535753863964180488),(301,32039670540121858879045636),(302,8117297060244500955284),(303,16980090932),(304,74960411299515081279283332),(307,1657386790648406055),(308,59485244978705468047377955252112670764),(309,16980574422),(310,4611978784842451255318),(311,106390084249001693230407705),(312,3800443658184346435652),(314,77378373754333264455401622),(315,5030433766649328198130347169816625),(316,13577312601638340780073),(320,9150666055327424184510),(321,945856537129287827),(322,6490995067490967778500007690502168),(323,95669055668276),(326,8194885793540530675556662273974297),(328,864795043981426740),(329,132506252337342),(330,13577366650331427348521),(331,11806479192864682352657),(337,103915527094324),(342,1085473625552068770),(343,1085469776657268881),(347,7121240438657111957646),(348,1040455223410442393),(349,17614360242809067532637432951517421589),(351,1711436583985127484),(353,123709488152729),(355,7181353014),(356,103365704056884),(359,14351864157159685283844),(360,1135007168165814326),(363,12282175540),(364,97868145918004),(365,97866468073524),(368,34155954870277359087591444),(369,623989789994617159568826925109),(370,76170591664379151309242508),(371,4612100396326712680468),(373,72845418313499033826533428),(376,138553968042077),(377,124807187562548),(378,76171181937651717447098421),(379,124805576818740),(380,14429610036),(381,139104395477044),(383,8486475169637231648902),(384,1072075116632156291904443719688),(389,34155733486817281692606484),(390,968382783818195111),(391,41874921398445463645583177987012993077),(395,131951395651636),(397,4612122919274396909628),(398,69521499733009299931471897),(399,1153054008442896436),(400,18740379562070184911118358),(402,860284847150874779),(403,1121502422839345312),(409,1265573624208392224),(414,1657456062095958064),(415,104465886789684),(416,9445854485755523760281),(417,12282339380),(418,12282257558),(419,139100905914530),(420,7969714099905612619909),(421,12953559092),(422,139101174472756),(423,1080987618580553890),(424,16980123821),(425,1072075721021279122924192833544),(427,11946467380),(428,1085464827848171572),(430,14021056788619625930829),(435,3910993502292410744876),(436,1612393128458510406),(437,106115691282594),(438,32039855025580842439712786),(441,106115691421858),(442,7674777877104563585159),(445,7969714099905276977204),(446,12819202210),(453,16778911919),(456,14942159957622517809158),(461,4169401036213244305413),(463,2292174757820591607002010111950865),(464,309519165960660268824102510624),(465,51177002013390943920313896783812116486),(466,14648255077280829849604),(467,20771337609743356915598069355876892676),(468,138554573168781),(470,14942245541958624911366),(471,950348591616016516),(472,15385147558008749203492),(476,137455665422519),(478,13691822212),(480,1477234009930588168),(485,10330559522983360274449),(490,1477242804748230673),(491,126457663250566),(493,589386673542740154712599896617036934168580),(494,108210298805165561362178086),(497,1491011),(500,1477224662806241285),(501,15053020595190753755202),(502,8264825944947502260245),(503,1711436584522055740),(504,34156213048135947745828889),(505,932334193106534532),(506,126458535805143),(507,34155733486812333420478472),(508,11437445226701668032534),(511,1002834193910409026763430764550),(513,14352044306644888641580),(515,15101288663),(521,104466155307150),(522,1135037413259452634),(523,1013428677172789389),(527,1657386791655301168),(528,1657386792527716400),(532,136354543108289),(533,1153040266292764879),(535,7637744768020833730696),(537,15436669071),(539,10367579129515149041681),(543,12987016787981905879119),(544,1085471975814823988),(545,309519165886895821522853093401),(546,12987016787981905797152),(550,1000352269977598010409617891360),(554,1153054010859167904),(565,118207566995527),(566,8117414157132810461236),(568,309519165997544756919495245870),(571,517249969057423829932858075905109684240428),(580,139104932823202),(594,12617670708),(595,783716505988833332),(596,1531276106215890964),(598,139099228020788),(599,139104932347956),(601,13577312605486631624745),(602,137454054760658),(619,16979746868),(620,32040039506532928642973762),(622,14905446628856175190060),(624,136349710737557),(627,4612122917624860950560),(634,1139531665762648237),(637,8301732974134400450693),(639,932349587208978577),(640,4169279448368080388113),(644,1072082069062486778537545236501),(647,279807698139001511263187812377),(648,968387732291453081),(649,16040648838),(650,120409275179158),(651,1017926228882333748),(652,1261038133911388167),(657,940945655644529074519124312109),(661,4612194975767178092576),(666,139104932782233),(667,1135039063399170220),(668,279803767727882993844539785224),(669,623988277804234894565006475317),(674,37783470270965980770877486),(678,8892262985418631422092),(683,1648379043718619182),(687,16644562998),(688,1648378493358686254),(689,9297843628468399939605),(690,1062973770631782452),(692,12987070839973862948949),(696,1080995317645164718),(698,13577871053489693007913),(701,119688268305299409180672066),(706,623994324093756124719844851765),(714,1945622115810689074),(721,10330559516385485201430),(723,7969961801733610045576),(726,11806479192865823432752),(729,279808000370424893023302664236),(730,15237573608719084118071),(732,37781330218940160975044630),(740,1387141674538803220),(741,1153060608935821474),(743,7969961814378463568007),(745,1035890043883544624),(748,137999716352052),(756,116009483796532),(763,16174932161),(764,477902286077293923822149443724),(765,138546787024920),(766,279803768539670353421751623705),(771,104464343285907),(772,1769950938648330244),(773,1787965337157812228),(774,4612100396326377136148),(775,140754200428763),(776,1823994134176776196),(777,130876993106032377701924868),(778,835668),(779,76473265944720620416843921),(780,12987016787981905371153),(781,29319919527918515348176916),(782,1445717610041311280),(783,1769972931565568044),(784,14021056788617746849869),(787,3481873),(790,14352044320389790793794),(791,1540282755446136851),(792,1612345298024325127),(793,544751954929962657785800917128),(795,1531274456545263621),(796,1035951624051941529),(799,3449113),(801,3514649),(802,3547417),(805,3350817),(807,2535581007852476854415173825634308),(810,58337681351876472906924177),(811,1711436585126035507),(814,2892073),(815,3481897),(817,3547433),(818,32040076422541273222185026),(819,14942340130748496445506),(820,1783483730447679532),(821,1153060604505948184),(822,1819512527466643500),(823,1842030525603495980),(825,27808503967441504128147476),(827,18135916674775919785852948),(828,12550668438),(831,3547445),(832,31133049971380634846961686),(836,3547447),(838,1657386792662171727),(839,89464680079549716725309476),(845,3547457),(846,15384998935372755279892),(848,14648192021388019204166),(851,3023177),(852,3579082717203525869585),(853,2941257),(855,3394583760616229994504),(856,16980492513),(857,14610298737421724516418),(858,1896082519909613618),(859,132506252443793),(860,2535563662182935433296210846588946),(862,3481969),(863,84628386433217748785111057),(865,4612100396326712680473),(867,6653363282440614524867427883622408),(869,3449175),(871,9445818439364976591008),(873,1540287703248683030),(875,3800421122591674408982),(880,3514721),(881,968379483135443008),(883,118761685459091),(884,131951194325124),(885,7932820611758059298951),(886,2941225),(888,3481959),(889,633901168695811223512527077591),(894,262463237633895815541051154436),(895,16174817442),(897,96718677764131257546350633),(902,34156213124709237045723168),(903,7121267466852751392918),(906,1315111018065862660),(907,1076479072627450006),(908,1008890439170834528),(909,1040450275608510671),(910,51177427936563469212387987540404125700),(911,51177427936563469212387987541813526534),(912,136354073264332),(913,990895282383364229),(915,215427258796966969311368495124),(916,824256599887724694),(918,34156139337732942207516704),(919,16913186940),(924,3579082717201176887313),(929,3800421130838347161622),(932,4169428084752600719427),(933,140750441693344),(939,2150158270771006118239077379776518),(943,130307229155533),(944,7231862351355404419205),(946,12544348973407935283220),(949,1540287703248216083),(950,19647258416744840498020384),(956,1387177408666705956),(960,9150512914246113951894),(962,17181917367),(964,114359478132871),(965,1130507972356915350),(967,118757524684933),(968,1531292598890307652),(969,732948757978034260165001527304),(971,120410953269398),(972,11363464594522804396052),(973,1396146123604934675),(975,1396163716931960851),(977,104465886683271),(979,1648378493358686247),(980,1918569481602930360324),(981,14765203603),(982,33853944816841031409844268),(984,1013423728363749521),(985,89471283784231328468238340),(987,1747425245675167748),(988,17181663422),(989,16624574865259053319356424),(993,7969961814378463568020),(999,1261043631469543441),(1003,450656118093146690296769593397),(1004,1481734860644581396),(1006,136903560536150),(1007,76171181757485741112827957),(1008,119860593467525),(1009,66497340275413366030344244),(1010,240180921758612668779923152913),(1011,15089999660526313381934),(1012,8855513642149189443762),(1013,65289927304941575505969177),(1014,123709487784083),(1016,123707810013326),(1017,12987016787981905698841),(1023,10330559500991047294984),(1028,1153053457546215574),(1034,16980222140),(1039,9335119967121145446562),(1043,27808430103891370167140360),(1044,9335043388883439091857),(1045,3579082725450399875080),(1047,8892253978219376681096),(1048,972878135564640392),(1052,136349240836228),(1054,17181941950),(1059,1477224662806372377),(1066,2150098843603716459575852614696964),(1072,11806425149670295044137),(1077,4237604392511168465614293986215336967884095532),(1082,11806479219254303899693),(1084,10330568516986596392967),(1085,1080990369104511136),(1086,846779399838072836206316535812),(1090,1540287703718486098),(1091,12618036870511105556559),(1093,34155733486817281222803473),(1095,140753663434957),(1096,123615100264526885496700934),(1097,262472305758287674412722626585),(1098,8338919220998489505940),(1099,3383639),(1100,1022632168001088806074351689766),(1101,3383607),(1102,18740379517029239962648584),(1103,14362132566),(1104,3416445),(1107,140754267611342),(1109,16845824150),(1111,1531274456680013844),(1112,118761685926041),(1113,34155733495837676966060064),(1115,3121521),(1116,279807698323495988993156718633),(1117,3136315816840482070533),(1118,136901479833684),(1119,12101573072442370629649),(1120,3800443658184345960468),(1121,1040450275608117380),(1122,141303955292224),(1123,140750441693329),(1124,139104932823228),(1125,29319919527919614859722784),(1126,262462935697606831461552660484),(1127,4381522934052738583677898633396369),(1128,11363757335096324431892),(1130,10367633169960086642720),(1131,12282282134),(1132,17181819059),(1133,3416405),(1136,1445708812874547232),(1137,11437373169107428777991),(1139,3449173),(1140,140754468831420),(1141,31133049903827740552118294),(1142,118757524684936),(1143,10330559516384881221654),(1144,18135842874288826065534996),(1146,16980516957),(1147,84672664223886),(1148,72544072545535532180119684),(1149,2951794321361308139528),(1150,3023207),(1151,262470492037476332793191841836),(1152,767554863178799545422083964932),(1154,837764099563708551),(1155,31133455808773399570071559),(1156,34155954870293305429254226),(1157,123708011364494),(1159,869296994543485073),(1160,1441256888481480736),(1162,84122639433780),(1163,3416373),(1164,1153060609002676412),(1165,140752992198846),(1166,12101573072442370629639),(1167,936832844864520327),(1168,911223011752837798210702745617),(1169,103366039601204),(1171,29319845709414273399390228),(1173,864770297587638281),(1174,14647012062339038109700),(1175,3514709),(1176,1391659019605147668),(1177,9297843613625530097688),(1178,3383655),(1179,116010759012502),(1180,96218006110353),(1181,1153045214162190489),(1182,463918594066292761),(1183,10939973686),(1184,37781330218940160975093792),(1185,1445688469291941908),(1186,14056914436754229215254),(1187,1711489362825265212),(1188,141303954964544),(1189,16980123810),(1191,1445724208050700348),(1192,589386673542727774707744133008072867201028),(1193,11438107356452339728422),(1194,13540387581146570522690),(1195,3449161),(1196,17180778559),(1197,3579082725450534092808),(1198,1008885487810977801),(1199,139100905013300),(1200,3456759802610970310560007358970267057571020804),(1201,136349844816004),(1202,3449129),(1203,1585320401322909713),(1204,131956026753228),(1205,131956496638158),(1206,37783433305410893599178784),(1207,1387141674270367780),(1208,11990861078954968186946),(1209,31133049971388881184170004),(1210,594277717488728213050944028805),(1211,93701196825012840184586281),(1212,118761685827763),(1213,16980336855),(1214,1396149973036736550),(1217,106115154460822),(1218,3514711),(1223,37783433354950489835978772),(1224,1540282755446382662),(1225,19647332235247982129446932),(1226,1585329197751697440),(1227,139102583783488),(1229,138000387637410),(1230,132506655138011),(1231,14020088513050473668653),(1232,3514697),(1233,2695465),(1234,2951794330158475034632),(1235,34155733387751284634075144),(1236,34156213124694392430788640),(1237,140750441808034),(1238,69823804902881143901438114),(1240,9187455935386055524416),(1242,1477242806694625288),(1243,12101573072442370629657),(1244,126034427818946618084982790),(1245,1080977173958058118),(1246,11806425149670160670752),(1248,16980582616),(1249,12101528030948404568089),(1252,508966136084504593),(1254,1711436584052219964),(1255,139104328851662),(1258,1000352269977598010409483690016),(1259,3481929),(1260,1585320400853245984),(1261,104465886814355),(1263,1139548159443697837),(1264,64682143472297535452127257),(1265,1153058959668330695),(1266,29319845686869884097691656),(1267,1531332180906229780),(1270,10920981420936486133777),(1271,14508622639543973983731720),(1272,1265559329550417942),(1273,120409275236494),(1274,812186593374793230411278975046),(1277,68010194893606654997430422),(1278,1531332181376016466),(1279,10330424401798990340103),(1280,2629913),(1281,61146779985817524549330004855967055916),(1282,74961518311344329976971412),(1283,140754468847806),(1284,1013428127484100761),(1285,1261030437799796758),(1286,279794096136858633875023380488),(1287,19647258394216945212899336),(1288,16779165879),(1289,8486398587000874860689),(1290,14497276051),(1291,32039855016569794759639046),(1292,32040334654437557770166290),(1293,1261030437799796756),(1294,104464343220247),(1295,13577312588992682000429),(1296,113260906021007),(1297,594278926303732231058777817224),(1300,972865490711134229),(1301,4169401060404446363656),(1303,8855513642148115456150),(1304,1076464776828543126),(1305,720660063086346249),(1306,720660062951104521),(1308,16980385954),(1309,19647332212727234408218646),(1310,2582850441485029261320),(1311,8302025743848468701344),(1312,1661854653530554376),(1313,255041945365559174463708405780),(1315,1333091880732508185),(1318,15237506057473788264470),(1319,14647106643980540108804),(1321,1477242804882251784),(1322,113811198836890),(1323,1639371844329447468),(1325,8194355942810861777645007886712854),(1326,16980517071),(1327,187472101801992),(1328,100615582785669),(1329,12102523324817591599174),(1330,9445818447612588982445),(1332,106115557081250),(1333,4381396661447762810908725589016629),(1335,14429986963),(1336,1860043277261791270),(1338,1337599329254555670),(1340,1657386792661942317),(1341,132506654875838),(1343,1040455769877504071),(1344,34156213151733582917926950),(1345,972865490711134341),(1350,16711950489),(1351,1153045214162247887),(1352,3023129),(1353,54500498002788620685812463833186877506),(1354,106115154460838),(1356,3568273057008844520987282489614878585668354080),(1357,126458199326803),(1358,1080981565830127687),(1359,123709555318929),(1361,9224453027221464154265),(1363,118761685328007),(1366,1612349146651090982),(1368,105015642783906),(1369,131403921899695),(1371,1080995317645107374),(1374,202326246514785),(1382,106115154362518),(1383,1080969466973855761),(1384,876646),(1385,11363757328498919055401),(1386,1396256630228049942),(1390,1396163717401862163),(1391,1396149973036507155),(1395,16980582463),(1396,2072769),(1397,10805051408),(1398,13208332681418425950249),(1400,61146779985817524438604509915531132972),(1402,1139542662556950734),(1405,102762089251004092925550615),(1406,3910998008641286946860),(1408,1711436584052031547),(1409,136353871487108),(1411,1396161518378606630),(1412,140750441906352),(1416,75867696095160893629923471),(1417,56826646987983072070380302455355416580),(1419,1711436584052072507),(1421,1914056232663302169),(1423,1477224662940590105),(1425,1333088032240345093),(1426,76171551124778208997146814),(1427,1914056232663302152),(1429,118761684787223),(1430,15089819494550180372486),(1433,8781690629361354981542),(1435,1035947775090065607),(1437,2951785314162053398536),(1438,17181819073),(1439,7674638256168252850309),(1440,66800715491499987898056844),(1441,118210788769939),(1442,463918594066161671),(1443,140753663000738),(1445,14429905074),(1448,12987070831177568526368),(1452,29319919473846178935898120),(1456,1589797059492626440),(1457,255035295425001063863829135368),(1459,1153058959668330702),(1461,1121515609998917656),(1464,6493974569610130817159),(1466,11437445232199360462895),(1467,139104060407996),(1468,136349710721158),(1471,131407076188294),(1472,140754200223897),(1473,1585329197751713884),(1477,139102583701558),(1478,16711876801),(1479,1540298698834763798),(1482,9445746381771072979106),(1484,118757524643975),(1486,972865490711117959),(1487,972895727750684820),(1488,132504104599705),(1490,11806208974137992618001),(1491,968387732090126486),(1492,720660063086321797),(1496,17181450402),(1498,14647097636781151133702),(1501,7121298999747663904913),(1503,226504764604424),(1504,1477242804882317329),(1506,4612194978516762591264),(1507,114859759342597481028755488),(1508,126457864577158),(1510,1387141674270367764),(1511,16980345025),(1512,10330613566177009647636),(1513,136904298954968),(1514,1531274456545263635),(1515,17181843631),(1516,140749233717398),(1518,932349588215693462),(1523,2695489),(1526,16980517039),(1528,1153045214162190481),(1530,1121514515453911188),(1536,100616455241875),(1537,16980582590),(1540,19647332235249081641074710),(1542,11806353092076256960529),(1545,118761685926023),(1546,1153045214162165920),(1547,972895730904801415),(1548,118761685901447),(1549,93091900179186579986096153),(1550,127008023134343),(1554,138003206561927),(1558,140751515803838),(1560,1657386792661819409),(1564,720660063086247957),(1565,16980517084),(1566,11806479192865823432736),(1571,15101075618),(1573,16980582575),(1574,15385147560759206117436),(1578,7464206540632769634495988763213872),(1579,972861642084851847),(1580,1040449725517127830),(1581,74961665921310322167300244),(1585,15385147558008279416877),(1586,131957436235919),(1588,124833028351988749761298454),(1589,1657386792662081584),(1592,16711950551),(1594,7969961801733610045575),(1595,968389931113570457),(1596,65289927286972264288927876),(1597,6247145584145743035067464222392326),(1598,1918569482702643314692),(1599,119687567288493311217205314),(1601,1126030761008660642),(1603,15089819494548301324294),(1607,31132127499068961018159112),(1608,11437445230550093045801),(1612,33249260460539738191224854),(1614,118761685827737),(1619,104464813072519),(1625,4612122914324849532953),(1629,1711436585126027349),(1631,1333091880732491801),(1639,71945804071843358302318007261224648710),(1642,15237474527328594223145),(1651,11400479697451006214164),(1653,1711473419906539573),(1655,1333091880732368901),(1656,11363487112520941248532),(1657,7305658333200229924999),(1660,1126013719048093846),(1662,140750441865369),(1665,140754267152567),(1667,13208364209364596613161),(1668,13577312604387119996969),(1669,1639371844329504829),(1674,131952200777792),(1680,17181368473),(1684,16779108527),(1688,14020088505352482988085),(1689,114859316620739711664037924),(1690,435612606275438937280907693534607654928390),(1691,14905446628856040955950),(1694,1540278906819895303),(1697,9445813956106448535702),(1700,17181425775),(1705,6494042131851214160008),(1711,7010550962617083674769),(1712,12618036865013211652115),(1714,139104999932077),(1721,9445818456959310487712),(1722,6752292051881731293334),(1724,2150145887743171664255145149112326),(1731,6936754982421592703109),(1733,11474266673745844420628),(1734,136349710737540),(1735,136354543149262),(1736,9445849990953130721440),(1737,1117016417277452433),(1738,16980574272),(1740,16779256001),(1745,1157562008867749952),(1752,137452846563503),(1756,1121528258879160416),(1757,1121519466880442520),(1759,2150158273491163044391430960373764),(1760,1116971876787429401),(1761,9224453027221933916310),(1764,3023157),(1767,136901412306998),(1772,2535563671855448907461402672087084)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2613087 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1712194c1f11349 0x126437343558e66 0xde6292884886cb 0x258a1d5c0f102e5) (w 0x125c01b43c7813e 0xf462048038806f 0xfee39d818d0ea1 0x10460c4818f0ee5)) (q (w 0x20e223ac1a91751 0x368a247c6e90a4a 0x17ac30744b18a3e 0xfee20883fa8993) (w 0xd22208c19f0a21 0x17bc6b943498352 0xa0e08d82828997 0xba288c0810ec1))) (q (q (w 0x147c5b3402f892e 0xd161a2870e8a53 0x1eb229ec1c711f1 0x147c59245438a5e) (w 0x15de0fc89068aab 0x3a215bc199056d 0x147c14040e9802a 0x161e297864e8503)) (q (w 0x233a2d7c1a30c65 0x65c00245cd8352 0xbae00682ea800b 0x172a2fac1970fc5) (w 0x73c00045cb838e 0x68e0d186548003 0x296a2fcc1970bf1 0xa6c3f24605859a)))) (q (q (q (w 0xac615880028c1f 0xa159c2b30005 0xa9400142b5856a 0xaf615e8002854b) (w 0xa293c5270005 0xb0400145218a42 0xaa615480028583 0xa153c2a70005)) (q (w 0x2140014087810e 0x20e0418002810b 0xa03ec07d0005 0x7fc0014227844e) (w 0x816102800283ff 0xa101c2030005 0x77400141d783ae 0x8a6114800283bb))) (q (q (w 0xa100c2010005 0x85410840038456 0x83e10a820e8423 0xb12109c2150425) (w 0x854296422b842a 0x22610a8088858b 0x2482045c2150115 0x9f410742158ae6)) (q (w 0xe5c0ff8a6884fb 0x4941b7893f062a 0x75c001452d85fa 0xacc04180bc8c47) (w 0x80c46b408f811e 0x260c2cd80de8c53 0x1242315cc77159a 0x3c407646338946))))) (q (q (q (q (w 0x15b414040ed8b36 0x3346c34281870a 0x3c40b8837d02ea 0x17641c5828682eb) (w 0x1842327c0f102ce 0x211a329c3ad17aa 0x21dc47f84050802 0x58c4084405906e)) (q (w 0x90a32ac51f0eea 0x15d2154c2b50552 0x219443f8b77088e 0x166421981b48aeb) (w 0x6540898dc30306 0x1b9e2608d308ce3 0x34ca37dc94313a9 0x1b14497867f0e6a))) (q (q (w 0x89c600848e8e1f 0x294a113c08500fe 0x84a392c75b00e6 0x9c110473d813e) (w 0x1dac523822503e6 0x1dc1e286cb12ca 0x1a32013c9571386 0x1ed462342218ab6)) (q (w 0xc4281468d9032 0xac04540318832 0x20c43d1848e8057 0x173c072848e8833) (w 0x123a072c7c31506 0x62087c10f0212 0x1e3c24741bd837a 0x13e08988ed009e)))) (q (q (q (w 0x13a2e7c6910e05 0x175a027c86506ca 0x1b2e08985290e2e 0x1c5e03b829d16c5) (w 0x191c5da80610325 0xd8c1b0861f0cd2 0x21841118ad3179a 0x1a4432c8675137a)) (q (w 0xcd4166885f104a 0x293c3024061853a 0x16ac29f86b30cce 0x187e19a85c50b8e) (w 0x2dd434783610001 0x226c32f83030f3e 0x7c416686750cf6 0xc40f280388c8f))) (q (q (w 0x1cdc1f78aec8063 0xfbe33a867f126a 0x2bb42ac859112a5 0x7c444d89351a0e) (w 0xe14580028ccf 0x1cfe24884330305 0x88a16dc0ef05b5 0x372425947418cb2)) (q (w 0xc540ff82428ec3 0x7fe3948ab105ba 0x123a16ec93111a1 0x60c0a78151120a) (w 0x1d8e1be872982fe 0x341a200c4010cc9 0x24d45ba89910aae 0x19d4323889b112e)))))) (q (q (q (q (q (w 0x173c4314557859a 0x258426e85251136 0x18442ab88d115a6 0x7ec52781010e02) (w 0x209416688bb0dae 0x21740f883c510be 0x155e231801f0a3e 0x14340e98589133d)) (q (w 0x228432f86f10d1e 0x7c4341868511b6 0x33c51982228b9f 0xe844c78663030e) (w 0x156c4cf857b0e6e 0x7c42868d070b12 0xe8619b8541053a 0xd7465d82210d65))) (q (q (w 0x24d446d88a10e0e 0x8742a083a10dde 0x184432885cf0606 0x118c0f883c5149e) (w 0x1b5c08080f5003e 0xedc0378a3c843b 0x1a3c4cf81d28443 0x194433188db1142)) (q (w 0x2bb430886f50dde 0x8742c6859105aa 0xa74110801f08c6 0x8e20e9c3c503e2) (w 0x218c0e985770b22 0x210423185570a4a 0x58c407885f104a 0x74e28f885d0386)))) (q (q (q (w 0x8760e982d70ff1 0x84c17687a31871 0x61c18883150596 0x19fc38189bd06be) (w 0x3152110c3350d36 0x1cdc442835d057e 0x209436286d10e26 0xb5e231801f10be)) (q (w 0x81c11187191465 0x8841c0831503d2 0x26f40c38663053a 0x1712103c3350d36) (w 0x444103422186d2 0x7c10e833505ae 0xa7428f885d1082 0x74c3fc852510c6))) (q (q (w 0x21940e18163101e 0x81e16f898283a7 0x121210ec3310b91 0xfaa16fc4870846) (w 0x11c429f87791122 0x81e085820686d3 0x2141148165091d 0x1f45b8416580fe)) (q (w 0xf344f888788453 0xf5c31943a181fa 0xf5e1bb8a7a879b 0x3c0098017091d) (w 0x5e227893a801f 0x3a22ac1b308a9 0xbe01780370c72 0x1cf201bc44f14c9))))) (q (q (q (q (w 0x2c4589444f8146 0x11a6442859308d2 0x75c04882b304c5 0x1fc042848e890f) (w 0x14361c18dc280ff 0x1684218805b0799 0xe0c2468a110922 0x74e0e9884e80b7)) (q (w 0x102064c3830191 0x92450f404188e6 0x30945bf848a8493 0xf362ed85dd0b32) (w 0x10e40468083016d 0x3194091857f091e 0xe342ef8dc30ab2 0x3a1c6c18706be))) (q (q (w 0xfc0074431905e 0x33c172448b974e 0xcc626847d0656 0xb9626088db0766) (w 0x22aa2abc1c71471 0x13da2bbcaa30222 0x2bd435884cd085a 0x48c24744cd8bca)) (q (w 0x28c1538183167e 0x2844b445c9834a 0x28605c80bb0126 0x28422b845112d1) (w 0x166421984928143 0x17966e185cf8306 0x3a2bbc1a10aed 0x18e400b81ad182a)))) (q (q (q (w 0x3a00bc5ef092e 0x18ce2f782930f72 0x123a31cc0a5001d 0x3600a800d0022) (w 0xa1a008c3770ce1 0x6641cb82b1054a 0xf3200ac34b06ee 0x3462346b186ee)) (q (w 0x16bc041848e8ddf 0x68c0b0815d0452 0x5760d782bd072e 0x12ec26185bf15e1) (w 0x32630180c882c3 0x67428a84ff001d 0x68e2a88486833b 0x6be25e85bf1405))) (q (q (w 0x32ec210886b0b01 0x1acc29f85c6857b 0x86215fc57b057e 0x27343b24219835a) (w 0x121e26088db1142 0x88645089350441 0x2e520e3c1c71295 0xe760d9839d054a)) (q (w 0x1172001c1e90005 0x2f42178263081a 0x74c3b942638122 0x10363eb87f883a7) (w 0x2f227fc9550ac1 0x15860cb80910566 0x81403e812319e5 0x98c121420587a6))))))) (q (q (q (q (q (q (w 0xe045188c828b5f 0x2adc1864381846a 0xe0418a83110bbe 0xe061e4891c861b) (w 0x2882186c59b0619 0x2e9c0c1878b089e 0x199a227c1250a1a 0x12342488599077e)) (q (w 0x113e1c1844e8923 0x60c653827f0425 0x9fe55181110f16 0x32408c83710c55) (w 0x14361248afc8193 0x37a315c81f0ba1 0x4942cd88d70b42 0xd7c6e140df9696))) (q (q (w 0x1bd64de8861030e 0x1e6a02dc12500b5 0x304a380c7a918fa 0x3a38cc6e90946) (w 0x1c6e2cc85b70e36 0x1cf640881130921 0x623bcc44f1009 0x11cc4234019862e)) (q (w 0x1e0e22387f305c2 0x18da3c3c34b0031 0x1e603c863799de 0x13fa3c6c43d0529) (w 0x342421085790c42 0x109425944ff853a 0x109603b843d07ce 0x98a222c4c30889)))) (q (q (q (w 0x90c24781e30102 0x19e45378a69121e 0xddc0c1809f0146 0x1eca0f1c19f0226) (w 0x2c8c167812f0c9a 0x98e5418418825f 0x33f220cc1530009 0x100424245798be6)) (q (w 0x16ac68484210b8e 0xcdc4cf85410b16 0x2944b54401853a 0x53620f814c8843) (w 0x12163f780d70ecd 0x171a201c4030f6d 0x13044508c4d14ae 0x1d40c884ea8b17))) (q (q (w 0x13142a1419187be 0x18ca1efc5c50b86 0xe0c4024543911e 0x171e0338a168b87) (w 0x2c02310c2cd15a5 0x3dc5e846338662 0xbf41f18611075a 0x676088819c8f1f)) (q (w 0xbae17580810861 0x150e2f783830a85 0x1ba210bc335042d 0x1c7203ec07d0106) (w 0x3400a40839a6e 0x341868310802b 0x1bfa374c125061b 0xe0c06f471d801a))))) (q (q (q (q (w 0xa540b0823281bf 0x5020b0c21d088e 0x18e405d421d8232 0x3a05dc197105e) (w 0xb0441780bb08a6 0x5fc0a7807e8177 0xa9409283448467 0x154411d42c18562)) (q (w 0x171c1f34345801a 0x12243be43e187c2 0x7fa229c00d0232 0x342d884531aca) (w 0x16c092862883ff 0x342d884890946 0x12dc26d81ff0256 0x7fe1a3862a80b7))) (q (q (w 0x12dc02d84891005 0x170c374405b801a 0x130402d82f1100a 0x2322229c2fd00b7) (w 0x63416689930656 0x1e3c12384dc8b87 0x1b434d86450cfe 0x13a45ac86e500ca)) (q (w 0x170a123c18d01b6 0x11322e1c0db15ce 0x1b434d86450f1e 0x13a45ac86e500ca) (w 0x1960c680db088e 0x9dc01a80a30b5d 0x53c0a8848f00fa 0xa2c0b6816b0452)))) (q (q (q (w 0x109c39089a90126 0x65c03284d9083a 0xcac1cf875b12f6 0xb3426d847f1326) (w 0x170c43b818d01b6 0x12fc22983e300b6 0xd600684b70972 0x3d4496801b18f1)) (q (w 0xe24114866911e2 0xd8c166828b0532 0x1e3a032c00d06c2 0x146409d8d3700da) (w 0x1c4c34d8645072a 0x24c0cb806518d6 0x109c28087210eb6 0x1364211897b083a))) (q (q (w 0x128c01a8363048e 0x36c0c685c310ee 0x136c25b847f0256 0x114c1f184bf0972) (w 0x122201ac05b088e 0x1b625b8065801a 0x8a40518b791051 0x546006828b04ee)) (q (w 0x8a433882b30649 0x1c8c0b5848f040a 0x5ae00687ab0656 0x7063d581510382) (w 0x3404680910ec5 0x255c3708040840b 0x1a4c34a869911b6 0x5ac0e0838f01ba)))))) (q (q (q (q (q (w 0x44c3d5820502a2 0x11fc1cf875b032a 0x1df443b82cd096e 0x114c1f1805b00da) (w 0x7fc2454041806a 0x44c3388d290cf2 0x16c4020835f032a 0x12dc01a806d0efa)) (q (w 0x373c4014035801a 0xd4032887e8083 0xd625b8c3b096e 0x212a02dc59b0ba1) (w 0x212a01ac06d006a 0x5ae44181518982 0xda201ac1c3006a 0x107c022826701a2))) (q (q (w 0x26d4523813b0b02 0x255c4b2863f0d7a 0x1a4c34a8697122e 0x111c50689bd1166) (w 0x63403b8335053a 0x11429287de808b 0x16ec2608845103a 0x130442584bb0256)) (q (w 0x21844244045806a 0x12441af86910a4a 0x327428f84330306 0x79c16881950226) (w 0x1145b586150ede 0x16ec26083351096 0x1b92022c03508fe 0xcac2ba40d186a6)))) (q (q (q (w 0x1a6428e887f137a 0x286c32086430d7a 0x21bc06d818d09b6 0xd402288831096) (w 0x30ec43f41c1896e 0xd406d84b705c2 0x70442580451106 0x32c23a848e8383)) (q (w 0xd1c4ef824283cf 0x342d882810cf2 0x12dc0ca811303ff 0x11444184db070e) (w 0x91e43781c10efa 0x99e02288f51105 0xe143384247848e 0xdf41a389de84ef))) (q (q (w 0x342d8867104ee 0x1df40228883096e 0x99c12385050382 0x39624c80e48383) (w 0x147c022806d10e1 0x19442642478382 0x99e0e08045096e 0x169a14cc2e10efd)) (q (w 0x183c3ae81a9018e 0x158c24c80cf06ca 0x46407240c788e6 0x31e03680c681cb) (w 0x12ca072c19501c9 0xcb41c985b309c6 0x370c37a8cf106be 0x166434886750e0e))))) (q (q (q (q (w 0x22c40ca81130922 0xa6424c80e505a2 0x12fc25c851f1076 0x12dc032829d018e) (w 0x31c0328880818f 0x11401a8267096e 0x70429282470382 0x10ac3798528806b)) (q (w 0x12542f584c909e2 0x12dc292851f1082 0xd6c0d14045806a 0x4665008ba4818f) (w 0x46411b41a38796 0x70629288628233 0x23440f88b1b0cf5 0x1dcc28f885d0ff2))) (q (q (w 0x65c2274237853a 0x1d4411b85730a3e 0x1dcc1f683350232 0x28c0aa411982de) (w 0x19e429d824306fa 0x70a11bc00d032e 0x11403681c10232 0x12640274045806a)) (q (w 0x3a022c035008a 0x2f4a027c45108ae 0x91e25b8119892a 0x28fc5044045808a) (w 0x11442542678586 0x284c062807c8533 0x3411d82b30ac2 0x284046848e818b)))) (q (q (q (w 0x8ee03e81b1085e 0x8ec05e8093001d 0x24e03e81b11b26 0x132c2f7888f001d) (w 0x4c44de423b8336 0x197c34983f90446 0x19d433d89171136 0x220c0f88c1b066a)) (q (w 0x21bc22784cd1006 0x4c643f829d0336 0x13fa192c00d1471 0x1dc21284050496) (w 0x12f4282883710ee 0x19ec35e89d70cbe 0x19fc39b867d125e 0x1a4c381836306c2))) (q (q (w 0xc944418c1b122e 0x4c406f880310fe 0xa6425b84070476 0x11401a88650efa) (w 0x17244cd838c81bf 0x2c0c08e8677011e 0x200c1af85e501ea 0x66c2038d93018a)) (q (w 0xcd443f823f0eb6 0x23e00685571106 0x8dc0498a131685 0xe3c07a828b040a) (w 0x1af4349808f060a 0x19d433d89171136 0x31440182cd1836 0xe1c11f875b1b26)))))))) (q (q (q (q (q (q (q (w 0x21fc0cd877d01b6 0x8ec2ab8883066a 0x12dc06f8521080e 0xd402288650532) (w 0x6b424b8266811f 0x12dc04780c5801a 0xd601a804510ca 0x11640784c11035)) (q (w 0x2f2405b408f9016 0xa9c6a940df8866 0x22042608848823b 0x21c426088428263) (w 0x92e499876e846f 0x2f3a133c3390f31 0x84c54a4299896e 0x1774093859b1566))) (q (q (w 0x17b428f830d1a06 0x31942ee412786e2 0xddc0cc8d42854f 0x1d5a186c7bb01ea) (w 0x25da196c3c30792 0x143c35685590d12 0x1dc186832d136e 0x213442284c30976)) (q (w 0x8dc0f882cd0262 0x36c03b830c865b 0x8dc0f882cd065a 0x17b409383e305a2) (w 0x2ec2196c51f0e3a 0xcb40e1435b801a 0xd4036824b011e 0xcb629281268497)))) (q (q (q (w 0x6646cc83770b9d 0x7c403b87bb01ea 0x217419687f9059a 0x70c3b980db0a3e) (w 0xd4125880f1082 0xd414c88188497 0x14b2196c24b0533 0xcb40b543698332)) (q (w 0x21ba0b5c24b10ca 0xedc1f4424b8a3a 0x197c4eb86c6865b 0x5ac01a868c871b) (w 0x220a0b5c16b048e 0x21408642478532 0x21940a88246821b 0xd440c802f048f))) (q (q (w 0x3415c402f82d6 0x5ac123802f0533 0x58c036808e805f 0x46401a816b005e) (w 0xda2017c4b7005e 0x74201ac8030582 0x212c22389950042 0x1b63be802f10fe)) (q (w 0x1d6c1bb8a6f02b9 0x220c3be806d0316 0x1b6006886515d2 0x57623384651431) (w 0x279201ac06d0069 0x1b63ad80730892 0xd600686ff0069 0x5ae19883390cd1))))) (q (q (q (q (w 0xf406185930745 0x249c47784790276 0x19fc46d884b01b6 0x1fcc37286db0c8a) (w 0x21fc0c6802f088e 0x1df401a88651032 0x246422c820883a3 0x16c44bd87210a96)) (q (w 0x1b444185e314ba 0xbc42580db1966 0x344328819031a 0xd63be803503a2) (w 0x1a942d18b2b136d 0xe9c401406d8c7a 0xedc24680f5024a 0x236c23c847d08c2))) (q (q (w 0x21dc01784a300da 0x212c06d8865006a 0x20640e388830efa 0x3443f9406d90fe) (w 0xa740c6830b00ee 0x219401a887f00da 0x1bfc036c02f0efa 0x2062092c819001a)) (q (w 0x4120e8c00d0dfe 0x286c31e869d0656 0x32cc441818d01b6 0x1b44258125005e) (w 0xd601a88650efa 0x1b61db87d90659 0x41640c86ef0069 0xdaa092c00d0485)))) (q (q (q (w 0x344d54209801a 0x91e00683468487 0x29a2151c00d0545 0x3436742b9801a) (w 0xc2e0068ab08583 0xeba1a3c00d0e95 0x341f94369801a 0xc7e006831e86d7)) (q (w 0x2eea156c00d0559 0x34463439f801a 0xd6600683588747 0x9721d3c00d1359) (w 0x34143425d801a 0xebe00684a6850f 0x12ba1e5c00d1ae9 0x340e243e9801a))) (q (q (w 0xfce00688c2838b 0xaba1bec00d06f9 0x342fc42af801a 0x108e00685cc880b) (w 0xdca15bc00d056d 0x345a34373801a 0x1600680048857 0xd3a226c00d0be9)) (q (w 0x3413a434f801a 0x1146006861684eb 0x45a193c00d064d 0x343944117801a) (w 0xe76006839c88a7 0x193a154c00d0551 0x340ba4457801a 0x78e00681e282eb)))))) (q (q (q (q (q (w 0xbea20cc00d0831 0xc9401a400d801a 0x220c361884a806b 0x1df4082802f006a) (w 0x102c3cb8720806b 0x41605a80bd0866 0x53c249843311ed 0xe6217dc11308de)) (q (w 0x4440c43998412 0x5dc12e4011806a 0x8a408280b516f2 0x1d6c10282b3085e) (w 0xdf417d807f049a 0x654338811306be 0x4443f8035005e 0x108a008c2c510ca))) (q (q (w 0x26e2082c48d08de 0x1b6c1e483c306a6 0x63c4b3895b0dca 0x93603a84490536) (w 0x25ec5f681c50e41 0xec20e2ca5d0bc6 0x1b6c2848c63119a 0x37416683350dca)) (q (w 0x8a406f435385ce 0xaa405d82050f2e 0x87440140bb8cf2 0x1b6c2438353019e) (w 0xcd405d875b12ce 0xbec03f81c51106 0x11fc0ca81130cf2 0x7440958877005e)))) (q (q (q (w 0x20e205dc0351096 0x1d6c10ec0cb08ea 0x220c173824d019e 0x44c33c82fb038a) (w 0x21bc43b802f032a 0x74405d80351096 0xec40e6858a8177 0x219405d8010838b)) (q (w 0x305c5bc8b9e8023 0x125c0d680c51b1e 0x1484008c011006a 0x273c27a80128177) (w 0x19e40548247024a 0x4e1e987970502 0x1174187840b02d1 0xacc1028561085e))) (q (q (w 0x1af410a40c596f2 0x107c128830282d3 0x73c23384d910aa 0xb3417784790952) (w 0x1a1442a8b26848f 0x2600480dd01aa 0x119c2b4885516c1 0xbbc23c8247039e)) (q (w 0x318c46d89170012 0x264508633059a 0x1c4c45f8a7f18d5 0xa7c33086631342) (w 0x1c2419e86c6848f 0x2aa128c4470d4a 0x94445080090c66 0x88c11281eb039a))))) (q (q (q (q (w 0x288403a829f048e 0xff427e81e30eb6 0x14540c187211006 0x10441bb88830192) (w 0xbc23f811315d2 0x21940088877106e 0x212c40c81ab10fe 0x5f2004c0bb006a)) (q (w 0x134009814102b6 0x15ac1e7851b041e 0xbf40ff8281139e 0x65400884fd070e) (w 0xe32009c0350226 0x259c38686df0ab2 0xa742238075031e 0x133c1c1819c809b))) (q (q (w 0x4c401834508a2 0x21fc27e804d0eb6 0x44c017801110ca 0x2f9c3814013806a) (w 0x5fc1df835f07ce 0x17c237814f036a 0x6542238141043a 0xb9c06780350226)) (q (w 0x1d6c42580131106 0x219443f84fd009a 0x2ec004802f0022 0x2428e80108013) (w 0x2414c80108013 0x9f45994009806a 0x1c2b583cf0bbe 0xac41cc4007892e)))) (q (q (q (w 0x2902008c2430332 0x4e13c828f03da 0x11f201ac6bd14f1 0x57458f40ab94be) (w 0x190446d89d708f2 0x2ee03b80ab0c7a 0xf2431886ab07c1 0x30c08a858f08ca)) (q (w 0x25241ad40c388f2 0x15441be40c99016 0x178441e85cb02bb 0x7361be8452833b) (w 0x3420f1c1c30011 0xfda068c2e1053a 0x7fe408886d031a 0x281a107cc4b0cd5))) (q (q (w 0x1b942ac869b1222 0x2bb2123c4eb0e1a 0x21cc40080bb07b2 0x24d423c858f0666) (w 0x209c31e863b11b6 0x15c209dc0770276 0xddc5ec85dd174e 0x9f62f6835a84a3)) (q (w 0x202c3f9818d01a1 0x1fba068c0771086 0x168c0b5844f125a 0x206c0c380bb037e) (w 0x279400988071026 0x36c0ff82e100da 0xbd4223807701a2 0x5ae470828481a3))))))) (q (q (q (q (q (q (w 0x2ed40dfc8a1057d 0x88c1e483c30cb6 0x7fe14e8335134e 0x18141fc8c630d05) (w 0x18243088635020e 0x7c4083c1ff00ce 0x61c227840d059a 0xb9c06a80dd02d6)) (q (w 0x1da43bf8335053a 0x6ec3bb877516d6 0x9f417a844701a2 0x147c24a847f033a) (w 0xb340f8830c850b 0x21742f681270ff2 0x1b0c43341278a3e 0xfb409389b1033a))) (q (q (w 0xa143b9884100ee 0xbc23f849503c6 0x30641b542858012 0xa662f686b0851f) (w 0x3460ce851f01a2 0x41a14cc51f0531 0xcd417380d501ba 0x7c414c8769053a)) (q (w 0x1ddc0dd847f059a 0x113a083c51f0eea 0x1d9c5c6816b030e 0x1dbc4e0877f020e) (w 0x78c068877b088e 0xa14004851f005e 0x2044361884281a3 0x49c361880e820f)))) (q (q (q (w 0x6740b7884107da 0x24017877300ee 0x2463881e301a2 0x49e45e87f481a3) (w 0xb0c27c8c15166d 0x1784365416b8342 0x35e20d0c4990b62 0x18cc310838104f2)) (q (w 0x1a8c35d87070eca 0x1cf4230872b0cea 0x68440d880b1162 0x204409581bb0932) (w 0x203c22388130a3e 0x3943f7427982c6 0x41213cc16304f2 0x1aa406787530226))) (q (q (w 0x21c4421833505ce 0x454426428590ba 0x88c19a82e900ce 0x14c42ad86f50d1e) (w 0x2a0434886590d76 0x22c41df85990922 0x7c414e8113193a 0x44c24880608533)) (q (w 0x4ac14c884110ce 0x12640d0828503e2 0x412030c2790a3e 0x1d141738105819e) (w 0x44c0ca844f0ef2 0x49c23f82c7049a 0x9e403081a1050a 0x1fe213cc51f0932))))) (q (q (q (q (w 0x186030827901ca 0x18603085eb1701 0x9343b281050eb1 0x124442484610d76) (w 0x21cc43681131162 0x147c43181a11102 0x20040b188170932 0x5aa030c06101ca)) (q (w 0xbc1fa80610bd6 0x2406884990a3e 0x236c329402f83c6 0x210c659887080c3) (w 0x24292802e81a3 0x441b9839c8013 0x241358882805f 0x416377886481cb))) (q (q (w 0xbc40b5c42910c9 0x16ec00488190942 0x26da0f1c86f01ca 0x10a443285690902) (w 0x275c36d85210b46 0x1b1436088db0c8a 0x212c25080db115e 0x2440c887f10b2)) (q (w 0x78c43780e50efa 0x134c26a8dbe83c7 0x186c03688c1076a 0x118c22384c104e2) (w 0x212c25080db02d6 0x21dc41b80e503c6 0x21fc3be800910b2 0x154c20d416b9032)))) (q (q (q (w 0x32cc00f40998132 0x240f1c8591096 0x1d6a13cc16b0efa 0x21fc14582a10126) (w 0xa1630e83948127 0x36c4018ce71835 0xa660048859003e 0x14842d18a910965)) (q (w 0xaa614c8a110ab2 0x3d407f855f02fd 0xaa41c1887a8563 0x16dc0a982b10532) (w 0x13cc3ad84391b26 0x36c43f84a1047e 0x1b0c0cd84b7066a 0x212c00f816b0efa))) (q (q (w 0x9e4432800910b2 0x8fe40c871d02d7 0x9e630084550f01 0x1df411f81e310c9) (w 0x90442541e38012 0x216440182cd01fe 0x39419a877d0012 0x12845f84241847e)) (q (w 0x90214cc45b0bde 0x242a182991b82 0x78c11f816b0efa 0x78e6ca888282d7) (w 0x8fe16681f111d5 0x90c00882a50571 0x1fc08486068023 0x165c053410982d6)))))) (q (q (q (q (q (w 0x13840a542419a52 0x136c24e81090292 0x241bb816b033e 0x156c4b841099032) (w 0x90e2c0857f13ea 0x228444b8b8f0b89 0xa665c186db0db2 0xf14152c23f1005)) (q (w 0x2442c886f04fe 0xbc453542a982d6 0xaa42dd884b093a 0x240b5819f06ee) (w 0x1240aa42b189b6 0x2cb209ec13d16f2 0x200c166860d03f6 0xfac09e81450222))) (q (q (w 0xbc423186af076a 0xac402f884b093a 0x20dc26984d50552 0x2442c85bb10ee) (w 0x67c43f844709b6 0x78c084837702d6 0x54414c413d9032 0x21fc0048859027a)) (q (w 0x1b5c125413d83c6 0xf1469082a483c7 0x21641eb886f0be2 0x42409e816b0012) (w 0x285c138413d9032 0x139406089088533 0x2041b440c1888e 0xd44404407b80f6)))) (q (q (q (w 0x33545df42a58bce 0xac62248075078a 0x1b6c39a843f057d 0x130404d8c4d125e) (w 0x5ac0cf82a48137 0x220c09e80f51032 0x1274514860c854b 0x5ac0cf81511096)) (q (w 0x136c09e80f51032 0x98a152c2a50012 0xc8c0bf4263893a 0x2e841bb82c1055a) (w 0x3d40b5819f0be2 0x4f609e8819054a 0x95a0cfc20908a5 0x31fc47f802903d6))) (q (q (w 0x1d414f86af076a 0x7ec26a84d3088e 0x982104c2cd08c6 0xf1a12bc7ab0e46) (w 0x9860c1817f0692 0x198c11186b90449 0x1d414f88bf0d5a 0x88c0f58000854b)) (q (w 0x603a829f044a 0x9941d980f30455 0x130c2df88ff1392 0x1d6c43f8877106e) (w 0x824425422589fa 0x21dc41b875b044a 0x134c43f83390662 0xaa4195839709aa))))) (q (q (q (q (w 0x4f407281ab06ee 0x2442c816b1032 0x2de420242098212 0xadc33c80510166) (w 0x6ac1bb8397073e 0x40424082a48167 0x42443f88770412 0x2442c80b30eb6)) (q (w 0x206409e832b01ca 0x166c67c420982d6 0x260c0c18a210457 0x8244018111062a) (w 0x6ac19583770166 0x8260b58819027a 0x2112c4bb0449 0x1a2433188970c5e))) (q (q (w 0xf02000c6e50db2 0x16fc11285810d4e 0xac443780011706 0xcc443b875b00ea) (w 0x216409e80e50672 0x21fc08484470012 0xe5c059828b0412 0x4f40d5832b06ee)) (q (w 0x98a000c16b1032 0x81c0d584db0222 0x24000880306e2 0x206438e816b1032) (w 0x2ce04081d48003 0x28ba072c91718f5 0x166c6908a110b06 0x235c10183830622)))) (q (q (q (w 0x2413541098222 0x1b642228a98827b 0x302452683630d22 0x31941e2818301ea) (w 0xb3443b883710de 0x5ac43f8803032a 0x2442c84d509a6 0x6ae2ac8001066a)) (q (w 0x15542d482f112d9 0x21fc22385dd0356 0xcd41c384db0c06 0x3920d5c0011106) (w 0x91434980430202 0xdf461e89410b72 0x220c19a81ab06be 0x200c1668837027a))) (q (q (w 0x39600488590002 0x26c3648d3d1769 0x77428883b305ca 0x118c17382611b1a) (w 0x21dc41b884b093a 0x9ac4418335032a 0x5ac26d885910fe 0x3120eac0010012)) (q (w 0xacc11480b502f2 0x754048c37d0122 0x137c3ad808704d6 0xe1c26d80e5031e) (w 0x240008803032a 0xe444ea40b582d6 0x220c19a88d112de 0x225c31781f5027a))))))))) (q (q (q (q (q (q (q (q (w 0x1b9436c869b0cfe 0x216443b883709d2 0x200c43f84470012 0x75205ac0b50002) (w 0x1d6c135888302a2 0x440180b5031e 0x6541c380910012 0x63c3ad826b010e)) (q (w 0x5ac26d8001016a 0x21e0b581090012 0xd7c44d8a4f1201 0x14fc2a081cf0d66) (w 0x134c26a81ab0d22 0x22cc4de82850eda 0x111c42c8877106e 0xcd443f8087053a))) (q (q (w 0x24000813d1106 0x1842048c803059a 0x234426e862f0736 0x85c44b88e30c42) (w 0x1c4c38386890cfe 0x363205ac2cd053a 0x316c0a580818102 0x127426082e7019e)) (q (w 0x2440c7875b1096 0x136c004816b032a 0x24609e88830002 0x1af41c18d4918d5) (w 0x31614e89bd0d2e 0xe0c088849d04c1 0x3140c3818f0eb6 0x220c30183350122)))) (q (q (q (w 0x5ac43f8087027a 0x136c0048001070e 0x2040a240878a4e 0x1aa4067875b0296) (w 0x212c24e84c105ce 0x220c19a8195010e 0x2426d816b04d6 0x17cc00840018002)) (q (w 0x434688648023 0x19a452782de8103 0x118c1b183611bb2 0xc2d64087803e) (w 0x11ec1db808712fa 0x226c44b892f0d26 0x19f448b824503ae 0x234417388090cea))) (q (q (w 0x7c23180cf027e 0x2b7469e8c7a8007 0x1a4c44d8897122e 0xcd416685ad0d22) (w 0x30b429085708123 0x24c048835f0bba 0x202412e824502a6 0x13dc3d5846317b2)) (q (w 0x2442c801f106e 0x6b442588030102 0x3160b5800110ca 0xbb469e80d51a69) (w 0x226c48b89850d22 0xb3418286830d0e 0x39600f833508c6 0x30b44ba840f07a1))))) (q (q (q (q (w 0x36340ee80e506be 0x13dc00180c501ea 0x20dc3d5807f035a 0x216443b800110ca) (w 0x212c40180810012 0x1cdc15f400382d6 0x3940818a4f199e 0x31600f8335059a)) (q (w 0x24c30882450c09 0x1fc411c812501ea 0x10d443784130306 0xd7c2ee891b0ade) (w 0x107406a80dd018a 0x12dc4b584c70c1a 0x6b443f82cd0006 0x219441b816b08c6))) (q (q (w 0x7c19a88770002 0x200c040800910b2 0xa842d640039096 0x1e2448b875b0d26) (w 0x5ac0678b7911a2 0x426000886509de 0x2f7404b800b1375 0xdf4092803308a6)) (q (w 0x24c048824505c6 0x4242c2825d02a6 0x21fc07280f50cf2 0x118c13581ad070e) (w 0xc27687ab09de 0x4432883702d6 0x2040048859003e 0x262048c84b1006)))) (q (q (q (w 0x19f4390892f13ce 0x234422985150152 0x3ac5bc813f02aa 0x118c0b581ad019e) (w 0x21940048859003e 0x1c3c4fe40e58002 0x91446680391bb2 0x49400d81dd012a)) (q (w 0x10740548bdd091e 0xd841b1835f066a 0x25c04c84528073 0x19a45da82dc812f) (w 0x14ec41c82450076 0x25c1d980330fc2 0x14540c180390e42 0x1eac03f84630cf2))) (q (q (w 0x3942c2836106c6 0x20dc277809106be 0x212c42c801f10ee 0x13b40b581ad1006) (w 0x9ac00088650006 0xe04083870012 0x15ec44b86650749 0xb9c33a84c5097a)) (q (w 0x1b22019c01f11a2 0x8e43698bb5037e 0xe600f8463059a 0xcc01c852110dd) (w 0x441b887f083a 0x216400f833510ee 0x212c40180810012 0x19d444b82de812f)))))) (q (q (q (q (q (w 0x7c23188d10066 0x156c01a86688067 0xe45da86cd087a 0x148443782390da6) (w 0x3d46c6801b0066 0x2441b183610006 0x20dc231887f059a 0x7c19a88770002)) (q (w 0x200c040800910b2 0x1372001c16b1096 0xa842be85ad0a82 0x1bec2418193084e) (w 0x184450b836d0c92 0xedc0198101149e 0x1af4497869308f6 0x19f448b84bd112e))) (q (q (w 0xb9c01d86750cf6 0x40678b7911a2 0x7c19a8463059a 0x2442c816b0256) (w 0xf4201ac83710ee 0x77404b8975082e 0x50c07a8d8d0036 0x13cc03f8439006a)) (q (w 0x5ac0d6887f0f56 0x212c001800110ca 0x50a01cc8030102 0x3d404b40918466) (w 0x374062835f0122 0x183420e80cf01aa 0xc01c84b712d6 0x20dc425801f066a)))) (q (q (q (w 0x21fc401885910ee 0x21940d680090102 0x972001c16b0002 0xa01cc23b02a6) (w 0x18a42bb40038a4e 0xc00088650222 0xad4311408182d6 0x2de410083150616)) (q (w 0xc04081950282 0x5ac001811102d6 0x1fc08582268103 0xe0b580030102) (w 0x1fe0ad80a902f9 0x412040c96b1409 0x293c2bd40918002 0xd41738033087a))) (q (q (w 0x22ec43b8837019e 0xb34000800308c6 0x2442c801f1006 0x25e1e28328806b) (w 0xe341af86970e05 0x2a614e856b1236 0x96422f84090a05 0x25ac04084f70b0a)) (q (w 0x13f413588090152 0x1d6c225809710de 0x6b401a814100be 0x24440c829d02d6) (w 0x7c401800110ca 0x21fc00488591096 0x188404340a98006 0x19ec43082bf0052))))) (q (q (q (q (w 0x1a5c39986c10d9a 0x7ec20e856b071a 0xa7416684631176 0x2b2014c01f066a) (w 0x1a5a024c0490482 0xd7c2ea8703071a 0x2a401480490306 0x112c04b886f09fa)) (q (w 0x21dc14e88370eb6 0x206401a814100be 0xc0d6887f0122 0x2164425801f1006) (w 0x5ac00088650012 0x1eac210817c8053 0x50401480b3029e 0x6b40488819006a))) (q (q (w 0x4432816b1096 0x1cdc200402990fe 0x8b44a886d10e26 0x3543088605045e) (w 0x22ec19a81fb0066 0xa744258463003e 0xa407a80911032 0x216443b883710fe)) (q (w 0xb3400480010006 0x17dc13c40299006 0x78c014403386ee 0x2442c8803059a) (w 0x3d401940358006 0x21940d68029006a 0x21ba019c16b0002 0x10e403a829b012e)))) (q (q (q (w 0x8ec27b875b133a 0x2de201ac5ef0d6e 0x78c001407f80fe 0x2442c8803059a) (w 0x1474647886e810f 0x2461af88030006 0x17c048828b006d 0x19e4092807f0282)) (q (w 0x363c14985ef17ae 0x6b40198819006a 0x2164401800302d6 0xa400088650012) (w 0xcc07a80868067 0x246c58840298052 0x2de2019c3830f0a 0xf5201ac111041a))) (q (q (w 0x7a41d982231346 0xde03a878b112a 0x1c2c1d9895707a9 0x156439084b30132) (w 0x13bc01b8a1119f2 0xa743ad80330896 0x13f41c1803f0306 0x95c12a80bc8067)) (q (w 0xcc6c980b3040a 0x53c01f85791032 0x4441c181ad02fe 0x13b448d4033806a) (w 0x9fc43f803312d6 0xbb2019c1ad0706 0x33c16585590ec2 0x28840a183130a36))))))) (q (q (q (q (q (q (w 0xe0c0c1804900aa 0xe341aa40358222 0x33e42b584b70b52 0x1d4225803513f6) (w 0xf2c01982610eb6 0x9fc0c184fd0482 0xa740d681110706 0x21942bc8819066a)) (q (w 0x21fc0b580290002 0x2442c884b003e 0x22841ef40038006 0xc2a180288067) (w 0x204a000c00110ca 0x202a001c77702c6 0x1dc2014c76f02c6 0xddc153402d805a))) (q (q (w 0xde07a80359216 0x24d464889591a0d 0x58c3bd403f9136 0x2a343b34049902e) (w 0x2f3407f81b680ab 0x216a03fc2cd03e2 0xf142fe401d803a 0x18446788082810f)) (q (w 0x2a04037855d01c2 0x40c04b81010c8e 0xf140dd829d03e2 0x674426406f888e) (w 0x24000801d003e 0x2460cc83268107 0x26667588b71579 0x2a640884b106b5)))) (q (q (q (w 0x94c05880fd0c15 0x19a423885c10cae 0x134c02384df0c66 0x201c1b78090808f) (w 0x11a2023c04707c6 0x11c3a48b830986 0x1b7c3b58abd052a 0x228444b80630e22)) (q (w 0x26844eb86450cfe 0x4c35686a50d46 0x111c03b8087136e 0x9f43b44047878a) (w 0x2b60e180008123 0x1be166806f0dad 0x1a5463f89570d41 0x2c622389bd178a))) (q (q (w 0x2f635282210d45 0x14fc68488b71a61 0x2c426f80bd1526 0x2c619a83c5088e) (w 0x1a7c38380630c59 0xf142238a630486 0x7cc1cd887c80c7 0x24d4538871102c2)) (q (w 0x1a8c4d0867f112e 0x30426180630d5a 0x6ec1c180b10636 0x1d9c14e8335088e) (w 0x24016877700de 0x17fc01740638106 0x2c6526872a805f 0x2b3c5d280270d29))))) (q (q (q (q (w 0x93c46040bd870e 0x30623182cd149e 0x127c0008b8d1019 0x2042062c0090256) (w 0x203a070c51f171a 0x3140708047171a 0x4004812b093e 0x9fa023c0ad0106)) (q (w 0x3043f780c58706 0x24463f8163032a 0x9c448483b5076e 0x195422384630982) (w 0x74c01680290006 0x2405680470376 0x11e04180010a3e 0x2172070c9e1109d))) (q (q (w 0x7b438f40d181a2 0x198c33f8a4704ce 0x118c06d82d70742 0xa74412885f1082) (w 0x38406880ad010e 0x16ec000851f0012 0x21e0418047066a 0x18cc2a0858904d1)) (q (w 0x228437886e70b8a 0xed419a86c90d9a 0x2424269844704e2 0xf6a068c4c108c6) (w 0x15a405a86e5052a 0x2ed404d83b518fe 0x111c19a82cd03f6 0x24da04dc0dd01aa)))) (q (q (q (w 0x276c141837f0426 0x298408880cb091e 0x33c3a9809b0ff6 0x2a6c3ba82e70d52) (w 0xcd42dd82371086 0x264004802d0376 0x20c1c380010a3e 0x18c03781268137)) (q (w 0x20c1c380010132 0x18e004802d0136 0xa6401e804303fd 0x221c36980d509a6) (w 0x130406882e71212 0x6ec223806308c6 0xe1c04c8009005a 0x74c056809b0106))) (q (q (w 0xf60048047010e 0x440b81631b75 0x1a0a021c03d0012 0x2b4c4b086f9038a) (w 0x8e40f883ef0182 0x37419a8463059a 0x314400404785ce 0x9343ac81a9008e)) (q (w 0x428f886d153a 0x212409888731066 0x218c3ef800910ae 0x2b401e80830b76) (w 0xbc000403d8086 0xd3c3fa4043807a 0x10c28f8843127a 0x2441f80291016)))))) (q (q (q (q (q (w 0x1fa2021c03d0002 0x13dc2ee859b185a 0x147c2f587850706 0x400487dc808f) (w 0x1fea031c009101a 0x21a44088893069e 0xd2037c51f09b6 0x1a043f780f50bfe)) (q (w 0xf4000851f127a 0x18c0378043015a 0x401e8043015a 0x21e1b78274806b) (w 0x17ac04cc3831a85 0x1a0407a819b0a3e 0x4031806f006a 0xd60568043007a))) (q (q (w 0x17fc3b38037047d 0x19541e2851f02c6 0x13c49583e68087 0xfc1a086a30872) (w 0x1da40d685eb0992 0x19541e280430fde 0xd3c5468768807f 0x2401a802d007e)) (q (w 0xd6056803d0002 0xfe02781b109ed 0x17ac26484b70e9e 0x2441f86c30346) (w 0x20c01a83350002 0x1d4a021c03d015a 0x12dc2f584c9007e 0x147c42181070346)))) (q (q (q (w 0x251a01fc335070e 0x1cc41dc84f70b52 0x9c3a6804f0336 0x2f42f584c90fea) (w 0x9e14e881d127a 0x285c21e855b07e1 0x1a044b985d301f2 0xe8406d829d078a)) (q (w 0x1b0c23180db097a 0xcd4021803f004e 0x2b401a8083007a 0x1dba013c0010a3e) (w 0x2a343ba403f824e 0x9c01e80010a3e 0xd7c10b87368087 0x25ac20e8c2d0c3e))) (q (q (w 0x2f4c49d8023096e 0x191c31088d112de 0x1dbc01f849b0bd6 0x6ec14e8335108a) (w 0x1cdc0a688848047 0xf6c36a86d10e26 0x191c0808a4f0c42 0xf142e9823f1176)) (q (w 0xcd41668463053a 0x8c0dd851f09b6 0x9c004802d0086 0x20c01e8035015a) (w 0x11c3b340238002 0x3d4058403f8936 0x319425b81830b8a 0x16a42ee803f0ab2))))) (q (q (q (q (w 0x126c3b383b90706 0x253a01fc5eb0a3e 0xd7c2eb87030b52 0x12dc4b58c2d085a) (w 0x66c01f8bd309f2 0x8c1e283350bd6 0x24013802d0086 0x20c056803d0002)) (q (w 0x3d40434023806a 0xbc52186811002 0x6cc06d851f10da 0x262013c8170bfe) (w 0x200434080f50336 0xcd42f580ad00fe 0xf404180db004e 0x428f886d1092))) (q (q (w 0x26004802310ae 0x8c0048a8d0ef5 0x42928001007a 0x2601d848e8003) (w 0x123a011c5f31679 0x574474402785f2 0xa6c04b402f907a 0x226201ac44900ea)) (q (w 0x16ac4cf403d9136 0x67a01fc6b30cd2 0xf143a140439606 0x18e44d8c68808f) (w 0x14840008277075d 0xb4293800103b6 0x2d844b3406f8efa 0x10c203fc0750536)))) (q (q (q (w 0x106410280b30a9a 0x6a4157811305f2 0x20e000823d0436 0x6a40f286eb004d) (w 0x1fc3ad823d0106 0x7c4000884b0982 0x200c2fd851d10de 0x1baa013c00100de)) (q (w 0x7c403f875b0352 0x123c25b851d10de 0x2fc26b81e500b6 0x151c11e84ad04be) (w 0x1bc40180270002 0xeba013c77d10b2 0x6544048bd903c2 0x180c00088590226))) (q (q (w 0x16e3be838709b6 0x6d462c80b301bd 0x303404a85a10eb6 0x7941af837d02e6) (w 0x2054247800f0916 0x25ec17c819500ba 0x2164089823d04be 0x44c10e405d8002)) (q (w 0x8543ad823d05f2 0x1a5c4ab89650d7a 0x21fc02d805d0d2a 0x1bc013877d10b2) (w 0x2408a40278002 0x406780ef01ce 0x1df406b88188013 0x9e000802700b7)))))))) (q (q (q (q (q (q (w 0xb64143837d1abd 0x123c6c68157029e 0xd6420c8c5705d6 0x1760008195047a) (w 0xd640180350495 0x127401a805d0eb5 0x11fc3be84db0a4e 0x5c42ed4035804e)) (q (w 0x33c0a385d90296 0x31fc0b28a4f1182 0x9c448483b7076a 0x1274290844710de) (w 0x130423183e303b6 0x212c43b8803003e 0x11fc135860310fe 0x17600084db070e))) (q (q (w 0x134c0338101142d 0x25c023827109aa 0x7c26084631212 0x47c28b406f888e) (w 0xa8c143844d09a2 0xa04041c0010832 0x21bc27e804d0eb6 0xa7411e819500de)) (q (w 0x130401a887f00ba 0x200c3be826b003e 0x136c1c3884b10ee 0x16c000802708fe) (w 0x65c08b40278002 0x149c43f40358002 0x360068882809b 0x16e000884b0982)))) (q (q (q (w 0x2c5c5e384dd0519 0x191445089ff0f1e 0x1b9436d80210d36 0x81405c405d831a) (w 0x1102043c1970096 0x2cfc1ab816702ee 0x21c015848f000a 0xd6401a819701d2)) (q (w 0x9bc21c89670eb6 0x16c43b884b00ba 0x200c43f804d0256 0x21fc0068001004e) (w 0x342c2e240058002 0x742006c8a10b82 0x1c62002c87f000a 0xbe42cf859d0756))) (q (q (w 0x36c4007402b8002 0x16c44bd837d050e 0x66402140358002 0x13621b86be8087) (w 0x2ddc2a8854f0069 0x212c00f8859096e 0xd6000888304be 0x474511808d051d)) (q (w 0xc6414581250146 0x92426e833b0726 0x31c0cb868b13aa 0x17c07b892d0c22) (w 0x279409a85190eb6 0x128c2b988770e72 0x220c22384db0256 0x8400f885905f2))))) (q (q (q (q (w 0x191434d818d1096 0x1fcc36f86bd0dca 0x5d42ef40218002 0x25e438c8c130a26) (w 0x5cc2cd85a1091a 0xbe401a8021019e 0x15cc40183e304be 0x9c09580050946)) (q (w 0x7c42c888309b6 0x440c81db1096 0x128c60987868043 0x7c42c84db0256) (w 0x5642d085731096 0x40ed8883069a 0x8600280270042 0x248c0e580cf0a71))) (q (q (w 0x97c3f585a102b2 0x220c22384db0946 0x1dc425801f10b2 0x6340958021000a) (w 0x8600080271032 0x842b981c71105 0x400a4021800a 0x212c43b84431032)) (q (w 0x11b420c8414802b 0x140c16283f301e2 0xae00084a30056 0xd60f081e50085) (w 0x2ac3ad83b30056 0x15cc09584db1116 0xd2c03b85bb088e 0x206426080150332)))) (q (q (q (w 0x442588770886 0x177c60985128057 0x5cc2cd85a112f2 0x426d812b0946) (w 0xac0678377006a 0x21dc22188190696 0x5b2015c0011096 0xd61d485371682)) (q (w 0x22c0a78a551445 0xd428181e5091e 0x28c2b682890416 0x13f404182350556) (w 0x33c3ad83770766 0x19cc02686af10de 0xac42c8463127a 0x4ac26d834b0332))) (q (q (w 0x20642dd84470ae6 0x5403b88770886 0x84000884b0982 0x160138803000a) (w 0x17ec29285350ef5 0x141bc801f005a 0x28c47b40158002 0x79c252814f0546)) (q (w 0x12010c001047a 0x70c00240278a4a 0x11c07a80208057 0x860f8807f0eb2) (w 0x6a45ce837b091d 0x126401ac001047a 0x1d64010802d06ca 0x4c401581f100fe)))))) (q (q (w 0x1243bd880110da 0x147c00a85bb004e 0xfa44404015800a 0xe2401940218002) (w 0x27bc31e88d506c6 0x1304505826d113a 0x32019c077031a 0x4bc167865b0dee)) (q (w 0x10ec26c84ab0066 0x3641378b5113b2 0x7c449e813b00ba 0x21b4439818d0056) (w 0x200401084c10a3e 0x21241f18005002a 0x6c001004e 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,53),(1,136896378830872),(2,16644489313),(3,619039843410776103183306506281),(4,102764340042024659742007374),(6,100063075115073),(7,14631420108),(8,15101075496),(9,4169428075403597389832),(11,1085493969134739609),(12,1080967273655443508),(14,136903559970902),(15,8322211925),(17,15973753025),(18,72543851184592903635910801),(19,16174727265),(20,136894835327000),(21,12214607912),(22,14362001432),(23,17181941948),(24,68311872856083669240029236),(26,118757524652177),(27,9445813956108797616151),(28,8892344074400710181012),(30,124825391219775708923764774),(31,539070410068147316574697862115849522331694),(32,12214648886),(34,9298167925025503092800),(35,463918594066292758),(39,123709689569425),(41,15503720512),(42,1121520014487633944),(48,1032564399897826882286254080004),(49,15237506057471640518678),(50,16980582620),(53,10330559509787341668357),(54,3394583759513026985989),(55,2292174759634386173811219428147241),(56,2398355975300804952081),(57,136349105725449),(60,3791529595686777461504938059160729480493080594),(61,950343643813781641),(62,1080944184649654312),(64,614090803336688172158688690324),(66,84121834528808),(68,648593671881523241),(71,1135030264285339712),(72,136899398729752),(73,614090803336742192257224286248),(75,31133049948863736691630088),(80,594279228977908992485100683399),(83,1040455773099253903),(84,136904633532480),(89,1116976830026489993),(93,5699619573047682328583671575158804),(97,462801633372736456281481502353877895405588),(100,16710795328),(101,84122572824711),(102,12684992564),(107,12953264180),(113,25389877416324768745963524),(116,87970796412980),(118,138000320208948),(120,10000310324),(121,124257968726189),(134,9150553418602596343848),(135,10268893316),(138,102762605791365006471888902),(140,136904298954967),(142,6457081081462711713832),(172,103366039732276),(175,633893309866034219464864678024),(179,11610923060),(180,128460470731368540005539857),(183,138555176222816),(185,846774597487591476),(189,855768051907453070),(194,103365100077108),(200,7140121263267862005615655804665865),(208,1139547611030282393),(215,500916415587222886499994640171321642057772),(220,16779059393),(222,65289927205902523059544116),(224,136904230961248),(225,2039848),(227,16980508865),(228,792354167407083650600694890521),(230,94568738635908),(233,123159664394264),(236,14027366532),(237,11073388584),(239,12282388532),(240,11611185204),(242,11074052148),(254,3800421130838347137049),(258,87970997739661),(263,1153060609539112984),(264,1035927981531652137),(268,1013428673682931764),(277,932349588484128918),(280,27381252195),(286,10268876852),(291,5192923290350439517788319670206496),(293,16644972646),(296,77380107928437772514492566),(301,32039670540121858879045636),(309,16980574422),(310,4611978784842451255318),(311,106390084249001693230407705),(312,3800443658184346435652),(315,1080990368835952793),(318,2040001),(323,11678351412),(328,864795043981426740),(331,11806479192864682352657),(332,17614360260147482707596728632954994694),(337,12685000756),(349,17614360242809067532637432951517421589),(350,34714767686530264434085719270672340702952971157548),(351,8032775075259019681438149892390972),(356,103365704056884),(359,14351864157159685283844),(360,1135007168165814326),(364,97868145918004),(365,97866803617844),(368,34155954870277359087591444),(377,124807187562548),(379,124805576818740),(380,14429610036),(383,8486475169637231648902),(384,1072075116632156291904443719688),(389,12819292332),(395,131951395651636),(398,69521499733009299931471897),(399,140753663139892),(400,18740379562070184911118358),(402,2072801),(403,136902151225504),(406,1477227412390617093),(415,104465886789684),(417,12282339380),(419,17181450400),(421,12953559092),(427,11946467380),(429,2097345),(430,14021056788619625930829),(434,136903627317395),(435,3910993502292410744876),(442,7674777877104563585159),(446,1564844),(453,16778911919),(461,4169401036213244305413),(465,17181450385),(467,8523413684433733386406),(470,14942245541958624911366),(471,95668518723636),(478,13691822212),(486,1153047962941317310),(494,108210298805165561362178086),(497,1491011),(500,16980582452),(501,15053020595190753755202),(506,126458535805143),(509,1008889889078911009),(511,1002834193910409026763430764550),(513,262462935697606835859867607044),(515,15101288663),(521,104466155307150),(524,120406456541236),(530,111233276977608430503403545),(532,136354543108289),(533,17181843628),(545,309519165886895821522853093401),(553,855778497939030148),(555,113810460418100),(565,118207566995527),(568,309519165997544756919495245870),(571,517249969057423829932858075905109684240428),(578,819690320177823768),(583,9798992004),(602,137454054760658),(612,136905305628891),(622,14905446628856175190060),(627,4612122917624860950560),(637,8301732974134400450693),(646,911158024979514062385155907630),(647,279807698139001511263187812377),(648,882795697186939013),(651,1017926228882333748),(656,1892392),(657,940945655644529074519124312109),(659,1974312),(660,1153058960272392398),(661,4612194975767178092576),(670,8855477605656192819332),(674,37783470270965980770877486),(688,936843839980765224),(690,1062973770631782452),(701,119688268305299409180672066),(707,309519165997400627436425879556),(714,1945622115810689074),(730,15237573608719084118071),(748,137999716352052),(754,8855473101505131970710),(756,116009483796532),(765,138546787024920),(773,1787965337157812228),(776,1823994134176776196),(777,130876993106032377701924868),(778,835668),(780,12987016787981905371153),(787,3481873),(795,102769615554113014088409093),(799,3449113),(801,3514649),(805,3350817),(809,1002834193910409017964586123268),(810,136896043286552),(814,2892073),(815,3481897),(817,3547433),(819,15238136561420479160361),(822,1819512527466643500),(823,1842030525603495980),(825,27808503967441504128147476),(836,3547447),(839,89464680079549716725309476),(845,3547457),(858,1896082519909613618),(862,3481969),(873,1540287703248683030),(881,968379483135443008),(886,2941225),(894,262463237633895815541051154436),(896,767539449005588005235791544324),(902,34156213124709237045723168),(906,1315111018065862660),(907,279805581116707001826910928921),(909,1130530514560278732),(914,12102181084233474818073),(915,215427258796966969311368495124),(918,34156139337732942207516704),(919,16913186940),(927,8486475169636157751446),(928,1855509437507485704),(943,130307229155533),(949,1540287703248216083),(961,7140220303307114068978122092781593),(963,1080970022434512948),(966,13577366650331360239657),(968,1531292598890307652),(969,732948757978034260165001527304),(979,1648378493358686247),(984,1013423728363749521),(985,89471283784231328468238340),(999,1261043631469543441),(1008,119860593467525),(1011,15089999660526313381934),(1014,123709487784083),(1016,123707810013326),(1023,10330559500991047294984),(1028,1153053457546215574),(1045,3579082725450399875080),(1066,2150098843603716459575852614696964),(1072,11806425149670295044137),(1082,11806479219254303899693),(1095,140753663434957),(1099,3383639),(1101,3383607),(1103,14362132566),(1104,3416445),(1107,140754267611342),(1112,118761685926041),(1116,279807698323495988993156718633),(1119,12101573072442370629649),(1122,141303955292224),(1125,29319919527919614859722784),(1132,17181819059),(1133,3416405),(1139,3449173),(1149,2951794321361308139528),(1150,3023207),(1152,767554863178799545422083964932),(1156,34155954870293305429254226),(1162,84122639433780),(1167,936832844864520327),(1169,103366039601204),(1174,14647012062339038109700),(1178,3383655),(1180,96218006110353),(1182,463918594066292761),(1186,14056914436754229215254),(1195,3449161),(1198,1008885487810977801),(1199,139100905013300),(1205,131956496638158),(1206,37783433305410893599178784),(1209,31133049971388881184170004),(1226,1585329197751697440),(1227,139102583783488),(1231,14020088513050473668653),(1232,3514697),(1235,34155733387751284634075144),(1242,1477242806694625288),(1246,11806425149670160670752),(1259,3481929),(1265,1153058959668330695),(1270,10920981420936486133777),(1271,14508622639543973983731720),(1273,120409275236494),(1287,19647258394216945212899336),(1290,14497276051),(1294,104464343220247),(1301,4169401060404446363656),(1306,720660062951104521),(1309,19647332212727234408218646),(1315,1333091880732508185),(1319,14647106643980540108804),(1338,1337599329254555670),(1345,972865490711134341),(1350,16711950489),(1351,1153045214162247887),(1357,126458199326803),(1359,123709555318929),(1363,118761685328007),(1366,1612349146651090982),(1374,202326246514785),(1384,876646),(1386,1396256630228049942),(1391,1396149973036507155),(1397,10805051408),(1398,13208332681418425950249),(1405,102762089251004092925550615),(1409,136353871487108),(1411,1396161518378606630),(1412,140750441906352),(1419,1711436584052072507),(1437,2951785314162053398536),(1442,463918594066161671),(1472,140754200223897),(1477,139102583701558),(1484,118757524643975),(1504,1477242804882317329),(1515,17181843631),(1516,140749233717398),(1530,1121514515453911188),(1537,16980582590),(1545,118761685926023),(1548,118761685901447),(1550,127008023134343),(1554,138003206561927),(1560,1657386792661819409),(1586,131957436235919),(1594,7969961801733610045575),(1599,119687567288493311217205314),(1603,15089819494548301324294),(1612,33249260460539738191224854),(1614,118761685827737),(1631,1333091880732491801),(1657,7305658333200229924999),(1674,131952200777792),(1684,16779108527),(1712,12618036865013211652115),(1733,11474266673745844420628),(1735,136354543149262),(1736,9445849990953130721440),(1756,1121528258879160416),(1761,9224453027221933916310),(1772,2535563671855448907461402672087084)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2613087 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x205c2f68d15068d 0x360028027001a 0xb40238a35012d 0xa7448a819517ea) (w 0x1dbc01484470056 0x4002800d0c2a 0x19425b8246802b 0xa7422380218bc2)) (q (w 0x3400285fb0386 0x8c435a40278002 0x19bc16a84670d1e 0x16f41b180790806) (w 0x26f41c98637162e 0x1a6c33188db1142 0x1b9436d86dd0a5e 0xa7422384eb0e5a))) (q (q (w 0xac00084c10a56 0x9e00a800d004e 0xa62b981a10009 0x17841074033801a) (w 0x17ec00f802d0066 0xce0008015000a 0x2a0c03d8aa70111 0xd9408988b10292)) (q (w 0x1f82021c1870932 0x10640f2851108ae 0x5ea024c001047a 0x28c024848f021e) (w 0x6406682a306fa 0x411e85730196 0x1d5403787528033 0xa74021802d0032)))) (q (q (q (w 0x34002851f0056 0x12600a8027031e 0x226c08a839b0e01 0xf2432d865911b6) (w 0x13044d382230786 0x13600081f1053a 0x16e60c8c250a51 0x2dc0ec851706f9)) (q (w 0x81439f800f0b3a 0x48c60c8c13013e 0x428f83f50016 0xd5c22b82fe80bb) (w 0x147c02e848f03ca 0x278a02ec00105f2 0x8440ac8cf30b36 0x20245ec81e1019a))) (q (q (w 0x15cc002851f0246 0x14a203cc001001a 0x123c0f284570bb2 0x1742d28079062e) (w 0xb417c804d00be 0xfec0e1829d00de 0xcc02487770eea 0x147c26d8027030e)) (q (w 0x540068573000a 0x2e643a340278002 0xefc16d88bf091e 0x255c4588c9d0b42) (w 0x178404784eb0dba 0x35c5c0849906ca 0xce00084db088e 0x1b6414c88971ac1))))) (q (q (q (q (w 0x28ac27584d500ce 0xf1404788cb09ce 0xb44cb801f08c6 0x1954001802b0066) (w 0x136c223801501ae 0x40068027000a 0x61c11e8bf48067 0x6444da40498002)) (q (w 0x1b3444b89d70db2 0x31fc3258a4f0da6 0x134c1db83b507d6 0x23c484827109aa) (w 0xb44cb8463078a 0x111c019802b0092 0x3426d83e301ae 0x9c32a8003002a))) (q (q (w 0x20aa001c001000a 0x13ac37286630f26 0xc04840158002 0x1d9a001c005004e) (w 0x9e001800d0052 0x244b6832b0379 0x15742ad854511b6 0x13ac386872d0db6)) (q (w 0xf8c01385fb05a2 0x1fec22387fd0fea 0x70c14e84990a3e 0x12140068767000a) (w 0x70c02180010006 0x260018767000a 0x22842ae854108ed 0xa7436d870d0e5a)))) (q (q (q (w 0x1ff41f1802b09d6 0x118c48484d309aa 0xb4413883b5090a 0x7c28f87fb1716) (w 0x111c0028009005a 0x400187f5001a 0x63c00c87448013 0xc24287670012)) (q (w 0x27b2001c001001a 0x72004c6190cba 0x3ec0714019803e 0xb8403b839b13de) (w 0x40c681f1053a 0x1ab43728782803b 0x63438b80770602 0xf8c015801d053a))) (q (q (w 0x8200ec003001a 0x110c43881c3053a 0x745688843088e 0xc0c680050a3e) (w 0x2c5c1b3401d801a 0x157434d88a10726 0x9bc38686e50db6 0x634260852b053a)) (q (w 0x6340108804804f 0xa740018005088e 0x9c00e800d0056 0x1ff43fd84470056) (w 0x1428f801d0fea 0xbe200ec003001a 0x23f428540218002 0x112013c533157a)))))) (q (q (q (q (q (w 0xba014c4b700ca 0x4462881b12be 0x1b143268612805f 0x2ec09b80c3059e) (w 0x403b81f100da 0xf2403086508067 0x265451580150db6 0xc2200ac077088e)) (q (w 0x226c38982bf0a1a 0x4b432c8663128a 0x194400a860b0f66 0xcc1d680d901a6) (w 0x7c428783c30792 0x422380770026 0xd5c37184528087 0x42ef859b05b2))) (q (q (w 0xdf414882c8808b 0xcc0678045070a 0x2bac02185590ab6 0x2034014802f0012) (w 0x136c4098447127a 0x2600081f10192 0x1304014c8c506b5 0x4b453a87b2805f)) (q (w 0x248c00a86510596 0x7c406780d9075a 0xca00ac00100ee 0xce22380430ab6) (w 0x540198531004d 0x1e1c01d802f0052 0x15cc06480090696 0xac054800103e2)))) (q (q (q (w 0x34002851f07c6 0x1c52004c01d0006 0x236c10f86530ca2 0x1b6c1db85070cc6) (w 0x20ac396870d0dca 0x62c14f86191456 0x1e1c1d1803b0e8a 0x111c2f687fb07c6)) (q (w 0x71c168802b00ee 0x1fbc002851f0006 0x1fd40068573003a 0x332001c0010012) (w 0x40ac40058002 0x3600081668013 0x61200ac00102e5 0x40ef401d8002))) (q (q (w 0xa600081e0804f 0xcfa015c00103c9 0x4151402f8002 0xee00082d88067) (w 0xbda021c00105e5 0x418f40458002 0x136000834a8093 0xd5a02ec0010685)) (q (w 0x414340618002 0x19e00083ae80cb 0x1592036c00107d1 0x42ec406f8002) (w 0x1ee00085e880f3 0x3a203fc0010479 0x418b40838002 0x22600080f0810f))))) (q (q (q (q (w 0x76a045c0010b0d 0x406b408d8002 0x2460008218811f 0x3b2018c0010061) (w 0x416d40958002 0x600084188133 0x219204dc5250ef9 0x5a04fc0030a4a)) (q (w 0x17bc6c840178a0a 0x2362051c1ad0a4a 0x1946c7803b0ace 0x11c07a8bd70072) (w 0x1fc051849b0bde 0xf60f8803c8073 0x27c00b80390059 0x21fa00bc09b0a4e))) (q (q (w 0xc00b877b1b72 0x5c292824a802f 0x21b428f887e8073 0x219200bc0170072) (w 0x140a01cc0030382 0x152400683bd0086 0x10ac024888f0052 0x20fa021c0390bde)) (q (w 0x24f442c4049927a 0x14e02988108137 0x2404385a11839 0x2a3c4b54087803a) (w 0x46404fc5eb092a 0xe6021803910fe 0x147c436893d0385 0x10c01c885710fe)))) (q (q (q (w 0x14944014017802e 0x18a00bc0171002 0xaec08a4039943a 0x376423885228087) (w 0x2a60b788828147 0x1702055c0f70ffd 0x182c336857b0a82 0x10f405140ad8c22)) (q (w 0x364196847d0f22 0x1e3405640a3876e 0x7ac0f780a310aa 0xf94235847a8147) (w 0x9aa058c3b701b2 0x2b7a00cc72f0032 0x2d607f80d31b16 0xaec30880690265))) (q (q (w 0x2b7c2c6899f0cda 0x226c450863f060a 0x1a4c34a81f703f2 0xa841c98a3b0d22) (w 0x512034c18904da 0x1fc0d68091021a 0xc432877d092e 0x474032409190b2)) (q (w 0x1f402782050ac2 0x189404e40b98336 0x30c449683c304e6 0x1af40588725015e) (w 0x1a5c46d89570c4e 0x112c1c986930d2a 0x2e4039875b0312 0x101c04980f501f6))))))) (q (q (q (q (q (q (w 0x24e204ec5730042 0x1584581806509f6 0x8403e804f0172 0x1a2057c4070336) (w 0x21bc057875b013a 0xffa034c57310ee 0x1af426e81af04b6 0xed41e183c911b6)) (q (w 0x6c31e8641066e 0x4e45078b3b11f6 0xd842f280f51606 0x624225806906be) (w 0x24c05780730eb6 0x21bc010819b080e 0xf8c29088770ae6 0x24442c884b002e))) (q (q (w 0xc43283250152 0x6c00888188037 0xc2008c00310ca 0x3c08783bb010a) (w 0xe141c584b51b86 0x19c022807b00f2 0x1484046807f035a 0xc43280170ae6)) (q (w 0xb4c6ec80428037 0x326443a83050ab6 0x7f40fb8b45003e 0x1b44344869b078a) (w 0x118c36986c911b6 0xdd4032401f81fe 0x13c050800f0ac2 0x94094805113e6)))) (q (q (q (w 0x1f454f801f06be 0x66c4eb87250106 0x21bc1e286d30d9a 0x118c23f857307c6) (w 0x14843be80ff10ee 0x11fc2508865002e 0x44001884b0036 0x3c2148818801f)) (q (w 0x11fc432801b0942 0x3e0e180030022 0x9dc2d080330029 0x31d4247802b1162) (w 0x14143f6807f035a 0xc4328573092e 0xd422f4011802e 0x1c6c003896b09e6))) (q (q (w 0x125c29e800b0fda 0x1d7c0374007835a 0x125c29e84fd000e 0x5c2b9801110de) (w 0x2164007800310ca 0x112c04b40078efa 0x1f84288401180ea 0x2dc24780a50056)) (q (w 0x13c10280b3123e 0x443ad80010106 0x206414e804701ea 0x60d6807f011e) (w 0x228435e85bd0579 0x1a14344859511b6 0x240437e82310d06 0xe3c43a832f0fce))))) (q (q (q (q (w 0x5a200ac1eb053a 0x73200dc65f13ae 0x20200fc0290056 0x194019803b0456) (w 0x8627e8183014e 0xac03c8d2900cd 0x19a015c07f021e 0x841be83850052)) (q (w 0x6b4000886f0056 0x5c2b9800f00fe 0xc432877d08fe 0x6bc23c4001800e) (w 0xc2443a812d065e 0x196c46d871710c2 0x197c34b86591136 0xa7452386630e26))) (q (q (w 0xb2c030400783e2 0x179407a8b03060e 0x24d41ee800706be 0xa7452386591136) (w 0x442583e31032 0x21940cd83250152 0x7c400180170ae6 0xea010c00f10de)) (q (w 0x166c58180650112 0x1341288b0904f6 0x842f980230372 0x5c2b988650336) (w 0x166c03040218006 0x141c28d2908a6 0x7c04340238066 0x34a4032401f8046)))) (q (q (q (w 0x2c0c030800d0b36 0x21940cd8021003e 0x3600180170ae6 0x4007809b10dd) (w 0x6c320401f801a 0x3cc1d3401b8f9e 0x27cc20983bd0142 0x2c02c80570096)) (q (w 0x15cc012812900a2 0x66c04184fd002e 0x33c393400b953e 0x14004801d0596) (w 0x2c1af837d0052 0x2064250801b0eb6 0x216407f800f0256 0x3400f884b0002))) (q (q (w 0x16001801710ca 0x3400284a10851 0xc000812b10ca 0x88c5cc895c8003) (w 0x199c04c8659091e 0xefc2cc85a1053a 0x126464e88b1101e 0x21740f8808f06ca)) (q (w 0x3c00b80010a3e 0xd8401f40058006 0x1094003860b06c6 0x1b4433835d0162) (w 0x217c1f180f501f6 0x268432d88a111b6 0x226c1ee86630e26 0x190c0558659126a)))))) (q (q (q (q (q (w 0x21740f88a470cc2 0x203c14e80010a3e 0x1dcc4208077002e 0x260078003000a) (w 0x2bb443383c90159 0x156c2c685911806 0x1ac1af836306c2 0x241908063060e)) (q (w 0x226c49a86430156 0x196c32c86611142 0x21041f18077148e 0x147c42e81f110be) (w 0xa7400287730002 0x3c00b8003101e 0x27a002c00104fa 0x1400b81190ae6))) (q (q (w 0xf43a040058002 0x1ec405b835f00be 0x7c44b58205014a 0x69402784f7034a) (w 0x1da414e80110e76 0xf1402380f5006e 0x17ac2648a8d0eea 0x15cc00181d3005a)) (q (w 0x428f800f002e 0xc18e4009800a 0x2400280010a3e 0x2c1c003400b801e) (w 0x7c452386591136 0x319401c4007853a 0x1c1af85dd0ab2 0x12452386590336)))) (q (q (q (w 0xa742b983e303e2 0x242f5832502de 0x5c007851f000a 0x1e00080030016) (w 0x255c35e8ad50145 0x16d444d88db1142 0x1a4c34a86970f4e 0x5438282310d22)) (q (w 0x19cc20e80d9190e 0x13c27b84b712d6 0x15cc05a80710ea6 0x360f780ff10d2) (w 0x62461883010e25 0x57a008c077053a 0x12c0088753009e 0x1fc40c081830252))) (q (q (w 0xd7c2ee855918ca 0x460cd812b0ae6 0x66c008800d0641 0x227c4218a9b01fe) (w 0xa74192816f000e 0x24002800307c6 0x3c00585eb0992 0x5c2b980010a3e)) (q (w 0xddc0d38326800f 0x203449e8052801b 0x240058007001a 0x60078001000a) (w 0x123c04a8a8f114d 0x28541e6805b06fa 0x141440184950bd6 0x43fc80170ae6))))) (q (q (q (q (w 0x1600080410006 0x1e00081c31005 0x43fc80551005 0xcbc1b340098006) (w 0x1a6c0e482970726 0x112c5e080130d5a 0x1ff42b987450312 0x22e2005c077053a)) (q (w 0x16242a285d70ab2 0xedc4b9400f8b52 0x1dac07e83ad0c22 0x1702008c4630da6) (w 0x228465f86370116 0x1b44364866311b6 0xa74336800f0022 0x461978337078a))) (q (q (w 0x157452386ed1559 0x1b4a009c29d03da 0x225c47389bd15f6 0x1cdc39587310d36) (w 0x107400780110b8a 0x66c27b84b712d6 0x4c1e284630ae6 0x17ac264800b009e)) (q (w 0x5c2b983e3078a 0x147c3fd80190ffa 0xc3fc80071006 0x1fd400287f70012) (w 0x343f740058002 0x43fc8803000a 0x17418540018006 0xe000802f0002)))) (w 0x48408d8061091d 0x80270006 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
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
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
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
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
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
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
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
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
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
  intro h15 h28 h36 h44 h58 h59 h64 h78 h79 h92 h100 h106 h111 h114 h116 h122 h123 h127 h188
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u63 := (R u127 Z3211 127)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2613087 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4061,(R u1 Z6 1),(R u1 Z6 1)⟩,Z970,(R u37 Z1907 37),Z3310⟩,⟨⟨Z178,Z4163,Z178,Z178⟩,(R u85 Z1168 85),Z2188,Z3572⟩,⟨Z528,Z1358,(R u116 (R u114 Z2580 114) 116),Z3821⟩,⟨(R (R u79 Z774 79) u111 111),(R u127 Z1597 127),(R (R Z2885 u52 52) u64 64),Z3981⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4083,(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R Z1013 u28 28) u52 52),(R u37 Z1961 37),Z3341⟩,⟨Z333,Z1202,(R (R Z2273 u100 100) u106 106),Z3635⟩,⟨(R u79 Z555 79),(R u85 Z1478 85),(R u116 (R u114 Z2677 114) 116),Z3866⟩,⟨(R u79 Z810 79),Z1659,(R u121 Z2944 121),Z4000⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4115 u106 106),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1069 85),(R u36 Z2022 36),Z3436⟩,⟨(R u1 Z408 1),Z1227,Z2341,Z3712⟩,⟨(R Z612 u92 92),Z1530,Z2768,Z3900⟩,⟨(R u21 (R u1 Z849 1) 21),(R u36 Z1770 36),(R (R Z3179 u58 58) u64 64),Z4020⟩⟩,⟨⟨⟨Z147,Z4136,Z147,Z147⟩,(R u85 Z1112 85),Z2064,Z3514⟩,⟨(R Z481 u14 14),Z1282,Z2444,Z3762⟩,⟨(R u78 Z707 78),Z1554,(R Z2830 u63 63),Z3921⟩,⟨(R u114 Z927 114),(R (R (R u36 Z1839 36) u44 44) u52 52),(R u127 Z3291 127),Z4040⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4066,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z980,(R u101 Z1932 101),Z3319⟩,⟨(R Z190 u100 100),Z1180,(R (R Z2195 u44 44) u59 59),Z3579⟩,⟨(R u79 Z539 79),(R (R Z1366 u28 28) u59 59),(R (R Z2615 u52 52) u59 59),Z3827⟩,⟨Z794,Z1608,(R u57 Z2923 57),Z3985⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4089,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u116 Z1031 116),Z1983,Z3397⟩,⟨(R u79 Z344 79),Z1215,(R u37 Z2287 37),Z3656⟩,⟨Z562,Z1496,(R u116 (R u114 Z2688 114) 116),Z3872⟩,⟨(R u78 Z814 78),(R u37 (R u1 Z1678 1) 37),Z3105,Z4006⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4120 u106 106),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u21 Z1078 21),(R u36 Z2029 36),Z3471⟩,⟨(R u65 Z449 65),Z1234,(R u78 Z2365 78),Z3718⟩,⟨(R Z616 u92 92),Z1537,(R u114 Z2792 114),Z3904⟩,⟨(R u85 (R u65 Z875 65) 85),(R u36 Z1775 36),Z3198,Z4025⟩⟩,⟨⟨⟨Z152,Z4148,Z152,Z152⟩,(R u21 Z1140 21),(R u57 Z2076 57),Z3521⟩,⟨(R u78 Z491 78),Z1305,(R (R Z2460 u44 44) u64 64),Z3769⟩,⟨(R u78 Z720 78),Z1580,(R u127 Z2841 127),Z3925⟩,⟨Z936,(R (R (R u36 Z1844 36) u44 44) u52 52),(R u127 Z3295 127),Z4046⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4072,(R u65 Z26 65),(R u65 Z26 65)⟩,Z984,(R u101 Z1936 101),Z3325⟩,⟨(R u78 Z287 78),Z1191,(R (R Z2221 u111 111) u123 123),Z3614⟩,⟨(R u79 Z544 79),(R (R Z1390 u92 92) u123 123),(R Z2620 u59 59),Z3831⟩,⟨(R (R Z798 u14 14) u15 15),(R (R Z1629 u28 28) u64 64),(R u57 Z2927 57),Z3989⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4093,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1053 21),(R u101 Z1996 101),Z3417⟩,⟨Z380,Z1219,(R u101 Z2311 101),Z3663⟩,⟨Z570,Z1507,(R u37 (R u21 Z2716 21) 37),Z3876⟩,⟨(R u78 Z818 78),(R u101 (R u65 Z1704 65) 101),(R u127 (R u121 Z3132 121) 127),Z4010⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4126,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u21 Z1085 21),Z2046,Z3495⟩,⟨Z462,(R u57 Z1245 57),(R Z2376 u106 106),Z3724⟩,⟨(R u79 (R u78 Z647 78) 79),Z1541,(R u114 Z2797 114),Z3909⟩,⟨(R Z906 u50 50),Z1809,(R Z3209 u122 122),Z4030⟩⟩,⟨⟨⟨Z158,Z4152,Z158,Z158⟩,(R u21 Z1144 21),(R Z2112 u106 106),Z3545⟩,⟨(R u78 Z502 78),(R (R Z1314 u28 28) u58 58),(R Z2482 u111 111),Z3789⟩,⟨(R u79 Z756 79),(R u127 Z1586 127),Z2855,Z3930⟩,⟨Z945,(R u101 Z1892 101),(R u127 Z3299 127),Z4051⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4076 u60 60),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z992,(R u101 Z1941 101),Z3333⟩,⟨(R u78 Z293 78),Z1197,Z2259,Z3618⟩,⟨Z548,Z1447,Z2639,Z3837⟩,⟨(R u79 (R u78 Z806 78) 79),(R Z1655 u92 92),(R u121 Z2940 121),(R Z3996 u106 106)⟩⟩,⟨⟨⟨Z87,(R Z4098 u60 60),Z87,Z87⟩,(R u85 Z1064 85),Z2011,Z3430⟩,⟨Z403,Z1223,Z2330,Z3683⟩,⟨(R (R Z590 u28 28) u44 44),Z1518,(R u101 (R u85 Z2742 85) 101),Z3881⟩,⟨Z830,(R Z1737 u50 50),(R u127 (R u121 Z3144 121) 127),Z4014⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4130 u60 60),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1107 85),Z2053,Z3508⟩,⟨Z474,(R u121 Z1268 121),(R (R Z2408 u15 15) u63 63),Z3758⟩,⟨(R u78 Z703 78),(R u78 Z1545 78),Z2806,Z3914⟩,⟨Z923,(R u36 Z1819 36),(R u127 (R Z3259 u123 123) 127),Z4035⟩⟩,⟨⟨⟨Z162,(R Z4157 u60 60),Z162,Z162⟩,(R u85 Z1158 85),(R (R Z2140 u44 44) u58 58),Z3566⟩,⟨Z516,(R Z1339 u122 122),(R Z2486 u111 111),Z3813⟩,⟨(R u79 Z767 79),(R u79 Z1591 79),(R (R Z2881 u52 52) u64 64),Z3935⟩,⟨Z956,(R u101 Z1898 101),Z3304,Z4056⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4062 u60 60),(R u1 Z9 1),(R u1 Z9 1)⟩,Z971,(R u37 Z1908 37),Z3316⟩,⟨⟨Z179,(R Z4165 u60 60),Z179,Z179⟩,(R u85 Z1169 85),(R (R Z2191 u44 44) u59 59),Z3574⟩,⟨Z532,(R (R Z1363 u28 28) u59 59),(R (R u114 Z2592 114) u122 122),Z3823⟩,⟨(R (R u79 Z775 79) u111 111),(R u127 (R u79 Z1598 79) 127),(R u116 Z2890 116),Z3982⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4084,(R u1 Z43 1),(R u1 Z43 1)⟩,(R (R Z1014 u28 28) u52 52),(R u37 Z1969 37),Z3352⟩,⟨(R u79 Z334 79),Z1205,(R (R Z2275 u100 100) u106 106),Z3652⟩,⟨(R u79 Z556 79),(R u85 Z1481 85),(R u116 Z2678 116),Z3867⟩,⟨(R u79 Z811 79),(R u37 (R u1 Z1666 1) 37),(R (R (R u121 Z2945 121) u122 122) u123 123),Z4003⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4117 u106 106),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 (R Z1075 u69 69) 85),(R u36 Z2023 36),Z3437⟩,⟨(R u1 Z421 1),Z1230,Z2343,Z3713⟩,⟨Z613,(R u78 Z1532 78),(R Z2776 u50 50),Z3901⟩,⟨(R u85 (R u65 Z862 65) 85),(R u36 Z1771 36),(R (R Z3180 u58 58) u64 64),Z4021⟩⟩,⟨⟨⟨Z149,Z4137,Z149,Z149⟩,Z1128,(R u57 Z2067 57),Z3515⟩,⟨(R Z484 u14 14),Z1288,Z2450,Z3763⟩,⟨(R u78 Z716 78),Z1558,(R Z2832 u63 63),Z3922⟩,⟨(R u114 Z928 114),(R (R u36 Z1841 36) u52 52),(R u127 Z3292 127),Z4041⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4068 u106 106),(R u65 Z19 65),(R u65 Z19 65)⟩,Z981,(R u101 Z1933 101),Z3321⟩,⟨(R Z191 u100 100),Z1182,(R (R Z2217 u111 111) u123 123),Z3601⟩,⟨Z541,(R Z1367 u59 59),(R (R Z2616 u52 52) u59 59),Z3828⟩,⟨Z795,Z1609,(R u57 Z2924 57),Z3986⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4090,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z1036 u92 92),(R u101 Z1985 101),Z3399⟩,⟨(R u79 Z346 79),Z1216,(R u37 Z2290 37),Z3658⟩,⟨Z565,Z1500,(R u116 Z2691 116),Z3873⟩,⟨(R u78 Z815 78),(R u101 (R u65 Z1692 65) 101),(R u57 Z3111 57),Z4007⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4121 u60 60) u106 106),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1080 21),(R u36 Z2030 36),Z3475⟩,⟨(R u65 Z450 65),Z1235,(R u78 Z2370 78),Z3719⟩,⟨(R Z617 u92 92),(R u78 Z1538 78),Z2793,Z3905⟩,⟨Z883,Z1782,(R Z3205 u122 122),Z4027⟩⟩,⟨⟨⟨Z155,Z4149,Z155,Z155⟩,(R u21 Z1141 21),(R u57 Z2080 57),Z3522⟩,⟨(R u78 Z496 78),(R (R Z1310 u28 28) u58 58),(R (R Z2461 u44 44) u64 64),Z3774⟩,⟨(R u78 Z721 78),(R u127 Z1583 127),(R u127 Z2849 127),Z3926⟩,⟨Z941,(R u37 (R Z1888 u5 5) 37),(R u127 Z3296 127),(R Z4047 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4073,(R u65 Z27 65),(R u65 Z27 65)⟩,Z985,(R u101 Z1938 101),Z3327⟩,⟨(R u78 Z288 78),Z1193,(R (R Z2222 u111 111) u123 123),Z3615⟩,⟨(R u79 Z545 79),(R (R Z1391 u92 92) u123 123),(R u116 Z2626 116),Z3832⟩,⟨(R (R Z799 u14 14) u15 15),(R (R Z1631 u28 28) u64 64),(R u57 Z2928 57),Z3990⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4095,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1997 101),Z3420⟩,⟨Z382,Z1220,(R u101 Z2320 101),Z3665⟩,⟨(R Z586 u28 28),Z1511,(R u37 (R u21 Z2719 21) 37),Z3877⟩,⟨(R u78 Z819 78),Z1712,(R u121 Z3137 121),(R Z4011 u60 60)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4127,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1103 85),Z2047,Z3500⟩,⟨Z463,(R u57 Z1248 57),Z2383,Z3752⟩,⟨(R u79 (R u78 Z648 78) 79),(R u78 Z1542 78),(R u114 Z2798 114),Z3911⟩,⟨(R Z908 u50 50),Z1811,(R Z3210 u122 122),(R Z4031 u60 60)⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4154,(R u36 Z159 36),(R u36 Z159 36)⟩,(R u21 Z1145 21),Z2135,Z3547⟩,⟨(R Z509 u106 106),(R (R Z1336 u92 92) u122 122),(R Z2483 u111 111),Z3791⟩,⟨(R u79 Z761 79),(R u79 Z1587 79),Z2859,Z3931⟩,⟨Z946,(R u101 Z1894 101),(R u127 Z3300 127),Z4052⟩⟩⟩,⟨⟨⟨⟨Z35,Z4077,Z35,Z35⟩,(R Z1010 u28 28),Z1957,Z3337⟩,⟨Z300,Z1199,Z2268,Z3619⟩,⟨(R u79 Z550 79),(R u21 Z1449 21),(R Z2646 u123 123),Z3841⟩,⟨(R u79 (R u78 Z807 78) 79),Z1656,(R u121 Z2941 121),Z3997⟩⟩,⟨⟨⟨Z88,Z4099,Z88,Z88⟩,(R u85 Z1065 85),(R u36 Z2016 36),Z3432⟩,⟨Z404,Z1224,Z2332,Z3707⟩,⟨(R (R Z591 u28 28) u44 44),(R Z1525 u14 14),(R u101 (R u85 Z2746 85) 101),Z3895⟩,⟨(R u21 (R u1 Z836 1) 21),(R u114 Z1757 114),Z3158,Z4017⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4131,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1108 85),Z2057,Z3509⟩,⟨Z475,(R u121 Z1271 121),Z2435,Z3759⟩,⟨(R u78 Z704 78),(R u78 Z1546 78),Z2812,(R Z3915 u60 60)⟩,⟨(R u114 Z924 114),(R u36 Z1822 36),(R u127 (R (R Z3260 u111 111) u123 123) 127),Z4036⟩⟩,⟨⟨⟨Z172,Z4158,Z172,Z172⟩,(R u85 Z1159 85),(R (R Z2141 u44 44) u58 58),Z3568⟩,⟨Z520,(R (R Z1340 u92 92) u122 122),(R Z2511 u50 50),Z3816⟩,⟨(R u79 Z771 79),(R u127 Z1592 127),(R Z2882 u52 52),Z3936⟩,⟨Z959,(R u101 (R Z1904 u69 69) 101),Z3305,Z4058⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4063,(R u1 Z10 1),(R u1 Z10 1)⟩,Z972,(R u37 Z1910 37),Z3317⟩,⟨Z181,(R u85 Z1170 85),(R (R Z2193 u44 44) u59 59),Z3577⟩,⟨(R Z533 u15 15),(R (R Z1364 u28 28) u59 59),Z2594,Z3825⟩,⟨(R (R u79 Z776 79) u111 111),(R u127 (R u79 Z1599 79) 127),Z2893,Z3983⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4085,(R u1 Z44 1),(R u1 Z44 1)⟩,(R (R Z1015 u28 28) u52 52),(R u37 Z1970 37),Z3385⟩,⟨(R u79 Z335 79),Z1213,Z2276,Z3653⟩,⟨(R u79 Z557 79),(R u85 Z1487 85),(R u116 (R u114 Z2684 114) 116),Z3868⟩,⟨(R u79 Z812 79),(R u37 (R u1 Z1672 1) 37),(R u116 Z3095 116),Z4004⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4118 u106 106),(R u1 Z103 1),(R u1 Z103 1)⟩,Z1076,Z2025,Z3439⟩,⟨Z429,Z1231,Z2346,Z3715⟩,⟨(R Z614 u92 92),Z1533,(R Z2778 u50 50),Z3902⟩,⟨(R u85 (R u65 Z868 65) 85),(R u36 Z1773 36),(R (R Z3181 u58 58) u64 64),(R Z4023 u106 106)⟩⟩,⟨⟨⟨(R u36 Z150 36),(R Z4138 u60 60),(R u36 Z150 36),(R u36 Z150 36)⟩,Z1129,(R u57 Z2070 57),Z3517⟩,⟨(R u78 Z486 78),Z1293,(R (R Z2456 u44 44) u64 64),Z3764⟩,⟨(R u78 Z718 78),(R (R Z1577 u15 15) u63 63),(R u127 Z2837 127),Z3923⟩,⟨(R u114 Z929 114),(R (R (R u36 Z1842 36) u44 44) u52 52),(R u127 Z3293 127),Z4043⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4069,(R u65 Z22 65),(R u65 Z22 65)⟩,Z982,(R u101 Z1934 101),Z3322⟩,⟨(R u78 Z284 78),Z1187,(R (R Z2219 u111 111) u123 123),Z3610⟩,⟨Z542,Z1381,(R (R Z2618 u52 52) u59 59),Z3829⟩,⟨Z796,Z1614,(R u57 Z2925 57),Z3987⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4091,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1044 21),(R u101 Z1987 101),Z3410⟩,⟨(R Z349 u69 69),Z1217,(R u101 Z2307 101),Z3660⟩,⟨Z566,Z1501,(R u116 (R Z2698 u100 100) 116),Z3874⟩,⟨(R u78 Z816 78),(R u101 (R u65 Z1698 65) 101),(R u57 Z3112 57),Z4008⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4122 u106 106),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1081 21),Z2031,Z3488⟩,⟨Z455,(R u57 Z1239 57),(R u78 Z2371 78),Z3721⟩,⟨Z618,Z1539,Z2794,(R Z3907 u106 106)⟩,⟨Z894,Z1785,(R Z3206 u122 122),Z4028⟩⟩,⟨⟨⟨(R u36 Z156 36),Z4150,(R u36 Z156 36),(R u36 Z156 36)⟩,(R u21 Z1142 21),(R u121 Z2102 121),Z3524⟩,⟨(R u78 Z497 78),(R (R Z1311 u28 28) u58 58),Z2473,Z3784⟩,⟨(R u78 Z723 78),Z1584,(R u127 Z2850 127),Z3927⟩,⟨Z943,(R u101 Z1889 101),(R u127 Z3297 127),Z4048⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4074,(R u65 Z31 65),(R u65 Z31 65)⟩,Z989,(R u101 Z1939 101),Z3328⟩,⟨(R u78 Z290 78),Z1195,Z2255,Z3616⟩,⟨Z546,(R (R Z1392 u92 92) u123 123),(R u116 Z2627 116),Z3833⟩,⟨(R u79 (R u78 Z804 78) 79),(R (R Z1632 u28 28) u64 64),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3991⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4096,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1060 85),(R u101 Z2000 101),Z3424⟩,⟨Z400,Z1221,(R Z2325 u111 111),Z3668⟩,⟨(R (R Z588 u28 28) u44 44),Z1513,(R u37 (R u21 Z2720 21) 37),Z3878⟩,⟨Z822,(R u36 Z1723 36),(R u121 Z3138 121),(R Z4012 u60 60)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4128,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1104 85),Z2051,Z3501⟩,⟨Z469,(R u57 Z1251 57),Z2387,Z3753⟩,⟨(R u78 Z698 78),(R u78 Z1543 78),Z2799,Z3912⟩,⟨Z920,(R Z1813 u100 100),(R u127 Z3246 127),Z4032⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4155,(R u36 Z160 36),(R u36 Z160 36)⟩,(R u85 Z1156 85),(R (R Z2138 u44 44) u58 58),Z3563⟩,⟨Z512,(R (R Z1337 u92 92) u122 122),(R Z2484 u111 111),Z3792⟩,⟨(R u79 Z762 79),(R u127 Z1588 127),Z2862,Z3933⟩,⟨Z953,(R u101 Z1895 101),Z3302,(R Z4054 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z4081 u106 106),(R u1 Z37 1),(R u1 Z37 1)⟩,(R (R Z1011 u28 28) u52 52),Z1958,Z3339⟩,⟨(R (R Z326 u5 5) u15 15),Z1200,(R (R Z2270 u100 100) u106 106),Z3620⟩,⟨(R u79 Z551 79),(R u21 Z1452 21),(R u116 (R u114 Z2674 114) 116),Z3854⟩,⟨(R u79 Z808 79),(R Z1657 u92 92),(R u121 Z2942 121),Z3998⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4100,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1066 85),(R u36 Z2017 36),Z3433⟩,⟨Z405,Z1225,Z2335,Z3708⟩,⟨Z593,Z1527,Z2753,Z3898⟩,⟨(R u21 (R u1 Z842 1) 21),(R (R Z1760 u100 100) u106 106),Z3167,Z4018⟩⟩,⟨⟨⟨Z139,Z4134,Z139,Z139⟩,(R u85 Z1110 85),(R Z2058 u100 100),Z3510⟩,⟨Z479,(R u121 Z1274 121),Z2437,Z3760⟩,⟨(R u78 Z705 78),Z1548,Z2813,Z3916⟩,⟨(R u114 Z925 114),(R u36 Z1825 36),(R u127 (R (R Z3262 u111 111) u123 123) 127),Z4037⟩⟩,⟨⟨⟨Z173,Z4159,Z173,Z173⟩,(R u85 Z1166 85),(R (R Z2143 u44 44) u58 58),Z3569⟩,⟨Z521,Z1341,(R u121 (R u114 Z2516 114) 121),Z3817⟩,⟨(R (R u79 Z772 79) u111 111),(R u127 (R u79 Z1595 79) 127),(R Z2883 u64 64),(R Z3937 u60 60)⟩,⟨Z962,Z1905,Z3306,Z4059⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4065,(R u1 Z15 1),(R u1 Z15 1)⟩,Z979,(R u37 Z1911 37),Z3318⟩,⟨Z184,(R u85 Z1171 85),(R (R Z2194 u44 44) u59 59),Z3578⟩,⟨(R Z534 u15 15),(R (R Z1365 u28 28) u59 59),Z2613,Z3826⟩,⟨Z777,Z1606,Z2909,Z3984⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4086,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u116 Z1025 116),(R u37 Z1972 37),Z3395⟩,⟨(R u79 Z343 79),Z1214,(R u37 Z2278 37),Z3654⟩,⟨Z558,(R u85 Z1490 85),(R u116 (R u114 Z2686 114) 116),Z3871⟩,⟨(R u79 Z813 79),(R u37 (R u1 Z1677 1) 37),(R (R (R Z3101 u92 92) u122 122) u123 123),Z4005⟩⟩,⟨⟨⟨Z113,(R Z4119 u106 106),Z113,Z113⟩,(R u21 Z1077 21),(R u36 Z2028 36),Z3470⟩,⟨(R u65 Z434 65),Z1233,(R u78 Z2359 78),Z3716⟩,⟨(R Z615 u92 92),(R u78 Z1536 78),(R u114 Z2790 114),Z3903⟩,⟨(R u85 (R u65 Z873 65) 85),(R u36 Z1774 36),(R (R Z3184 u58 58) u64 64),Z4024⟩⟩,⟨⟨⟨(R u36 Z151 36),Z4139,(R u36 Z151 36),(R u36 Z151 36)⟩,(R u21 Z1130 21),(R u57 Z2074 57),Z3519⟩,⟨Z488,Z1296,(R (R Z2458 u44 44) u64 64),Z3767⟩,⟨(R u78 Z719 78),(R (R Z1579 u15 15) u63 63),(R u127 Z2840 127),Z3924⟩,⟨Z930,(R (R (R u36 Z1843 36) u44 44) u52 52),(R u127 Z3294 127),Z4044⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4070,(R u65 Z23 65),(R u65 Z23 65)⟩,Z983,(R u101 Z1935 101),Z3323⟩,⟨Z285,Z1189,(R Z2220 u123 123),Z3613⟩,⟨(R u79 Z543 79),(R (R Z1389 u92 92) u123 123),(R (R Z2619 u52 52) u59 59),Z3830⟩,⟨Z797,(R (R Z1628 u28 28) u64 64),(R u57 Z2926 57),Z3988⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4092,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1046 21),(R u101 Z1988 101),Z3412⟩,⟨Z378,Z1218,(R u101 Z2310 101),Z3661⟩,⟨Z567,Z1504,(R u37 (R u21 Z2710 21) 37),Z3875⟩,⟨(R u78 Z817 78),(R u101 (R u65 Z1703 65) 101),(R Z3129 u63 63),Z4009⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4124,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1083 21),Z2045,Z3491⟩,⟨Z459,(R u57 Z1242 57),(R u78 Z2375 78),Z3722⟩,⟨(R u79 (R u78 Z645 78) 79),(R u78 Z1540 78),(R u114 Z2796 114),Z3908⟩,⟨Z897,Z1808,(R Z3207 u122 122),Z4029⟩⟩,⟨⟨⟨(R u36 Z157 36),(R Z4151 u60 60),(R u36 Z157 36),(R u36 Z157 36)⟩,(R u21 Z1143 21),(R u121 Z2106 121),Z3525⟩,⟨Z499,(R (R Z1312 u28 28) u58 58),Z2478,Z3786⟩,⟨(R u79 Z751 79),(R u79 Z1585 79),(R u127 Z2852 127),(R Z3929 u106 106)⟩,⟨Z944,(R u101 Z1890 101),(R u127 Z3298 127),Z4050⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4075,(R u65 Z32 65),(R u65 Z32 65)⟩,Z990,(R u101 Z1940 101),Z3331⟩,⟨(R u78 Z291 78),Z1196,Z2256,Z3617⟩,⟨Z547,(R Z1393 u123 123),(R u116 Z2630 116),Z3835⟩,⟨(R u79 (R u78 Z805 78) 79),(R Z1653 u92 92),(R u121 Z2939 121),(R Z3995 u106 106)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4097 u60 60),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1061 85),(R Z2009 u111 111),Z3427⟩,⟨Z401,Z1222,Z2329,Z3670⟩,⟨(R (R Z589 u28 28) u44 44),Z1515,(R u101 (R u85 Z2736 85) 101),Z3879⟩,⟨Z823,(R u36 Z1727 36),(R u127 (R u121 Z3143 121) 127),Z4013⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4129,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1106 85),Z2052,Z3506⟩,⟨Z473,(R u121 Z1265 121),(R (R Z2406 u15 15) u63 63),Z3756⟩,⟨(R u78 Z702 78),Z1544,Z2803,Z3913⟩,⟨(R u114 Z922 114),(R Z1814 u100 100),(R u127 (R (R Z3258 u111 111) u123 123) 127),Z4034⟩⟩,⟨⟨⟨(R u36 Z161 36),(R Z4156 u60 60),(R u36 Z161 36),(R u36 Z161 36)⟩,(R u85 Z1157 85),(R Z2139 u44 44),Z3564⟩,⟨Z515,(R (R Z1338 u92 92) u122 122),(R Z2485 u111 111),Z3810⟩,⟨(R u79 Z764 79),(R u127 (R u79 Z1589 79) 127),(R (R Z2880 u52 52) u64 64),Z3934⟩,⟨Z954,(R u101 Z1896 101),Z3303,Z4055⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z4082 u106 106),(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z1012 u52 52),(R u37 Z1960 37),Z3340⟩,⟨(R u79 Z331 79),Z1201,(R (R Z2271 u100 100) u106 106),Z3632⟩,⟨Z554,(R u85 Z1475 85),(R u116 (R u114 Z2675 114) 116),Z3861⟩,⟨(R u79 Z809 79),(R Z1658 u92 92),(R u121 Z2943 121),Z3999⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4114 u106 106),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1068 85),Z2019,Z3434⟩,⟨Z406,Z1226,Z2340,Z3710⟩,⟨Z595,(R u78 Z1529 78),Z2767,Z3899⟩,⟨(R u21 (R u1 Z847 1) 21),Z1765,Z3178,Z4019⟩⟩,⟨⟨⟨Z141,Z4135,Z141,Z141⟩,(R u85 Z1111 85),(R Z2060 u100 100),Z3512⟩,⟨(R Z480 u14 14),(R u121 Z1277 121),Z2439,Z3761⟩,⟨(R u78 Z706 78),Z1553,Z2816,Z3920⟩,⟨Z926,(R u36 Z1831 36),(R u127 (R (R Z3263 u111 111) u123 123) 127),(R Z4039 u106 106)⟩⟩,⟨⟨⟨Z175,(R Z4162 u60 60),Z175,Z175⟩,(R u85 Z1167 85),Z2170,Z3570⟩,⟨Z522,Z1352,(R u116 (R u114 Z2568 114) 116),Z3820⟩,⟨(R (R u79 Z773 79) u111 111),(R u79 Z1596 79),(R (R Z2884 u52 52) u64 64),Z3938⟩,⟨Z967,(R u37 Z1906 37),Z3309,Z4060⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
