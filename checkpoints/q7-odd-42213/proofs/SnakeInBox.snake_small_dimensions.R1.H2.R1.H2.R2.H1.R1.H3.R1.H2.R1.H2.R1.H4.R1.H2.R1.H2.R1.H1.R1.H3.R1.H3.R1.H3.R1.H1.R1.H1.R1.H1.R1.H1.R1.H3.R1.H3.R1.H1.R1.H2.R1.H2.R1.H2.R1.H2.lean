import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s2649128 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 14228455508) (lf 57349) (lf 57349)) (lf 125906229436549) (lf 5839052807) (lf 141304224653501)) (node (node (lf 918828891648401540) (lf 138553766936676) (lf 918828891648401540) (lf 918828891648401540)) (lf 4228259887) (lf 14430134419) (lf 3227943)) (node (lf 47830433718291) (lf 100617327796375) (lf 139103053766869) (lf 3539287)) (node (lf 121508719730829) (lf 4362592311) (lf 8389501029) (lf 125353990062096))) (node (node (node (lf 2483101701) (lf 16644472884) (lf 2483101701) (lf 2483101701)) (lf 128104447402149) (lf 1679555) (lf 3162371)) (node (lf 7674638256168252833928) (lf 3288702993) (lf 990910679573217428) (lf 3391797)) (node (lf 118209782161559) (lf 16845873339) (lf 6376087639) (lf 3539301)) (node (lf 855771900466610318) (lf 35738221944865) (lf 3014704) (lf 10201423896))) (node (node (node (lf 2617319431) (lf 12885778496) (lf 2617319431) (lf 2617319431)) (lf 10994736881380318609442) (lf 15906513101) (lf 3178761)) (node (lf 29139004497941) (lf 3691405331) (lf 9076770979996205891734) (lf 3375425)) (node (lf 1261025489527685128) (lf 68723839311917) (lf 59930162520133) (lf 3539313)) (node (lf 4362346513) (lf 1153027620096835744) (lf 1859795) (lf 15771861020))) (node (node (node (lf 1677795333) (lf 16912449603) (lf 1677795333) (lf 1677795333)) (lf 4094009381) (lf 16040845519) (lf 3408153)) (node (lf 86321931657349) (lf 11363464594523139899412) (lf 16846135515) (lf 3260747)) (node (lf 12550643867) (lf 106115557138589) (lf 24025776166) (lf 3408255)) (node (lf 1368227) (lf 6778560517) (lf 1024123) (lf 14362001443)))) (node (node (node (node (lf 1204357) (lf 1925288) (lf 1204357) (lf 1204357)) (lf 3691372583) (lf 22012280900) (lf 1153060609606779068)) (node (node (lf 13892722831) (lf 16913358972) (lf 13892722831) (lf 13892722831)) (lf 11142112670088899641358) (lf 51132995510293) (lf 3244331)) (node (lf 47832446984211) (lf 1107989974220161174) (lf 121510330736797) (lf 3375457)) (node (lf 8117414157133615939724) (lf 106115691405495) (lf 8389500973) (lf 138548129792016))) (node (node (node (lf 4630814725) (lf 116560447045686) (lf 4630814725) (lf 4630814725)) (lf 97318121808009) (lf 1794255) (lf 3252619)) (node (lf 5570224147) (lf 97318524493969) (lf 1761367) (lf 3522869)) (node (lf 12282159239) (lf 9224227824150620029082) (lf 122610177982670) (lf 3457383)) (node (lf 999903581619536014) (lf 1441187619047604256) (lf 1007667) (lf 10469269532))) (node (node (node (lf 4765048839) (lf 14227767363) (lf 4765048839) (lf 4765048839)) (lf 1925293) (lf 13758931085) (lf 3293453)) (node (lf 46732801155093) (lf 12148170899) (lf 119311441764505) (lf 3506497)) (node (lf 119307817394325) (lf 68723570810909) (lf 1603336999258325028) (lf 3449251)) (node (lf 10805780625) (lf 680003) (lf 16712130775) (lf 1376419))) (node (node (node (lf 92918464454791) (lf 14227955796) (lf 92918464454791) (lf 92918464454791)) (lf 11879686309) (lf 14027440272) (lf 3522841)) (node (lf 117108257235077) (lf 103366241173668) (lf 6241869909) (lf 3490127)) (node (lf 981886983818403986) (lf 139101174472861) (lf 136904835899561) (lf 3539327)) (node (lf 55528894341157) (lf 125908377247941) (lf 1007675) (lf 1925155)))) (node (node (node (node (lf 1335431) (lf 105565196386356) (lf 1335431) (lf 1335431)) (lf 96218610196615) (lf 22012264456) (lf 25636585534)) (node (lf 26940249612297) (lf 11745419407) (lf 12544200348022960848916) (lf 3457327)) (node (lf 10268893331) (lf 1531963) (lf 995415378645057692) (lf 3490145)) (node (lf 10403111055) (lf 12953575599) (lf 139104127590573) (lf 11275534360))) (node (node (node (lf 13221568645) (lf 15772074038) (lf 13221568645) (lf 13221568645)) (lf 1044931881915957412) (lf 1053962173398220994) (lf 3326211)) (node (lf 10403111059) (lf 106114751766673) (lf 1540278906820018198) (lf 3473719)) (node (lf 1253401) (lf 68723839311931) (lf 193520355475488) (lf 3342701)) (node (lf 35736342732825) (lf 106115557105825) (lf 1666398938913718322) (lf 100066027552796))) (node (node (node (lf 11208351879) (lf 15301640259) (lf 11208351879) (lf 11208351879)) (lf 1532067) (lf 6375989319) (lf 3293461)) (node (lf 83417800140907063963435012) (lf 6863008549520194945170) (lf 119311374647448) (lf 3227973)) (node (lf 7969714099905612644488) (lf 95509714816837451367415836) (lf 128108474179749) (lf 3391869)) (node (lf 106113677893785) (lf 1728707) (lf 141303956299993) (lf 12215148598))) (node (node (node (lf 92919001325701) (lf 125358687682646) (lf 92919001325701) (lf 92919001325701)) (lf 12684992677) (lf 6107603027) (lf 3440925)) (node (lf 117110136348821) (lf 103366241058964) (lf 8389369941) (lf 3473749)) (node (lf 85837127537679366701088780) (lf 139100905906333) (lf 893035) (lf 10939924496)) (node (lf 99517413531813) (lf 1026932878448541828) (lf 1135045110511911098) (lf 2031779)))) (node (node (node (node (lf 873787397950718084) (lf 117659824472116) (lf 873787397950718084) (lf 873787397950718084)) (lf 783718705347707014) (lf 876623) (lf 141304224751809)) (node (lf 7674566190327676371080) (lf 1450033) (lf 121510599237829) (lf 3309873)) (node (lf 12282175639) (lf 4228341787) (lf 778331) (lf 3391845)) (node (lf 14966841499) (lf 1581121) (lf 16040935598) (lf 13087473688))) (node (node (node (lf 13221798021) (lf 13087801408) (lf 13221798021) (lf 13221798021)) (lf 1044931881915941000) (lf 5167947789) (lf 3482023)) (node (lf 29138736029715) (lf 3691421747) (lf 118211661586583) (lf 3244349)) (node (lf 18143619751945) (lf 35738221977645) (lf 1859683) (lf 3441009)) (node (lf 4362346525) (lf 1153027620231151792) (lf 2023603) (lf 116558702215196))) (node (node (node (lf 13356032135) (lf 1597547) (lf 13356032135) (lf 13356032135)) (lf 3288703013) (lf 16040730831) (lf 3277079)) (node (lf 117108257235091) (lf 11363464594523139899412) (lf 6376087579) (lf 3457353)) (node (lf 972865490711117960) (lf 103916399665309) (lf 1044961022799544484) (lf 3506557)) (node (lf 319523) (lf 6778626117) (lf 140754200477912) (lf 1335363))) (node (node (node (lf 95118293082253) (lf 138552827412566) (lf 95118293082253) (lf 95118293082253)) (lf 15906218125) (lf 14430150867) (lf 3195173)) (node (lf 7822230218758660702340) (lf 1396149973036711958) (lf 8389369885) (lf 3408215)) (node (lf 103914386186381) (lf 1564735) (lf 1958123) (lf 105562780467216)) (node (lf 125906229469349) (lf 712775) (lf 1711436586065690716) (lf 12215189558))))) (node (node (node (node (node (lf 155653) (lf 14362673238) (lf 155653) (lf 155653)) (lf 8412490009117514285188) (lf 118211393151111) (lf 141304224522429)) (node (node (lf 1215997189231337478) (lf 2031723) (lf 1215997189231337478) (lf 1215997189231337478)) (lf 4228243495) (lf 14698569875) (lf 3326247)) (node (lf 30238247673863) (lf 105015642742935) (lf 121510733455517) (lf 3277149)) (node (lf 6936696433977169445004) (lf 4362592303) (lf 7315693645) (lf 9664552976))) (node (node (node (lf 4630585349) (lf 138550545711156) (lf 4630585349) (lf 4630585349)) (lf 97318121824393) (lf 1794253) (lf 3187075)) (node (lf 1204243) (lf 4362477585) (lf 972894631594852500) (lf 3424565)) (node (lf 12282159251) (lf 12819325107) (lf 6376054863) (lf 3359079)) (node (lf 999887088542466190) (lf 1441187619047702576) (lf 24696946736) (lf 15771828248))) (node (node (node (lf 4764803079) (lf 15772155968) (lf 4764803079) (lf 4764803079)) (lf 1433773) (lf 14027432077) (lf 3211529)) (node (lf 46731190542357) (lf 92484965266054652776169490) (lf 9076798002144061472918) (lf 3408193)) (node (lf 1261025489527668744) (lf 68723839311901) (lf 59930162274341) (lf 3359091)) (node (lf 10805813401) (lf 1597507) (lf 1859763) (lf 16644276252))) (node (node (node (lf 1677860873) (lf 16913031292) (lf 1677860873) (lf 1677860873)) (lf 3020201997) (lf 14966972559) (lf 3424537)) (node (lf 99516339658901) (lf 1387141674136010772) (lf 14967070875) (lf 3293515)) (node (lf 14698127515) (lf 139101174472885) (lf 196819158614054) (lf 3441023)) (node (lf 1466531) (lf 55531042086981) (lf 8389615707) (lf 14362632278)))) (node (node (node (node (lf 1335429) (lf 2031784) (lf 1335429) (lf 1335429)) (lf 3691307015) (lf 180324605132808) (lf 1139548160517701820)) (node (node (lf 11745222791) (lf 16913465468) (lf 11745222791) (lf 11745222791)) (lf 11879702695) (lf 1531274456545771588) (lf 3260715)) (node (lf 47832446984199) (lf 1107986125593821334) (lf 139103053717661) (lf 3408225)) (node (lf 8117414157133615890572) (lf 12953575611) (lf 68726792429645) (lf 85772107743256))) (node (node (node (lf 9463472261) (lf 117659958689846) (lf 9463472261) (lf 9463472261)) (lf 128104447385737) (lf 1925327) (lf 3260675)) (node (lf 82814444134824463330082835) (lf 106114751783057) (lf 52232641470487) (lf 3359031)) (node (lf 14429642887) (lf 1548349) (lf 6376103969) (lf 3506535)) (node (lf 999903581216882830) (lf 1441187618913386528) (lf 811091) (lf 10940022812))) (node (node (node (lf 10134560903) (lf 14228676692) (lf 10134560903) (lf 10134560903)) (lf 1433763) (lf 15906611405) (lf 3244303)) (node (lf 46731190509573) (lf 12550856883) (lf 136903762043033) (lf 3522881)) (node (lf 119307280490633) (lf 68723570745373) (lf 1603340847750348836) (lf 3187075)) (node (lf 12953329817) (lf 811075) (lf 16712130743) (lf 12080021539))) (node (node (node (lf 92919001325703) (lf 15772319828) (lf 92919001325703) (lf 92919001325703)) (lf 12685025453) (lf 14027423888) (lf 3244315)) (node (lf 117110136316053) (lf 103366241173652) (lf 8389369947) (lf 3375445)) (node (lf 1286173) (lf 103915996946589) (lf 16644907236) (lf 83572547584016)) (node (lf 55528894275589) (lf 117111747289221) (lf 16980599003) (lf 1335403)))) (node (node (node (node (lf 1597575) (lf 12080144436) (lf 1597575) (lf 1597575)) (lf 100616656707719) (lf 745549) (lf 210014908956734)) (node (lf 97316510998665) (lf 12819226767) (lf 1531274456545656852) (lf 3506479)) (node (lf 100615582834835) (lf 4228358203) (lf 1135028616763637916) (lf 3514795)) (node (lf 12819062935) (lf 12819325111) (lf 139104127393965) (lf 98966247473176))) (node (node (node (lf 13221601413) (lf 16644489270) (lf 13221601413) (lf 13221601413)) (lf 8560081976655523119240) (lf 1679437) (lf 3350935)) (node (lf 7748434236364146507923) (lf 106114751733905) (lf 1540282755446259734) (lf 3506487)) (node (lf 18143619768341) (lf 33539064504349) (lf 193520355475488) (lf 3285391)) (node (lf 2214830105) (lf 141300197728433) (lf 2056439) (lf 105563585773596))) (node (node (node (lf 13355835527) (lf 15302418532) (lf 13355835527) (lf 13355835527)) (lf 1925307) (lf 1504253957890424846) (lf 3326229)) (node (lf 83418980732527781374738436) (lf 1482805) (lf 136354006204568) (lf 3375433)) (node (lf 972865490711134356) (lf 106115557187765) (lf 130307497435301) (lf 3416479)) (node (lf 106113677893777) (lf 1859779) (lf 141303956185305) (lf 12885426211))) (node (node (node (lf 92919001391241) (lf 14362173526) (lf 92919001391241) (lf 92919001391241)) (lf 15906218149) (lf 5704933395) (lf 3490077)) (node (lf 117110136283269) (lf 1499191) (lf 6241820701) (lf 3490133)) (node (lf 85837127663781805736280084) (lf 7084401006900703232156) (lf 876643) (lf 11275468816)) (node (lf 95119098552453) (lf 1630279) (lf 2072701) (lf 16912449571)))) (node (node (node (node (lf 1089541) (lf 125356405981236) (lf 1089541) (lf 1089541)) (lf 819750800901554310) (lf 876635) (lf 17249042680)) (node (lf 7674638247921714299016) (lf 4362477615) (lf 121510599237781) (lf 3326257)) (node (lf 14429659287) (lf 12819341499) (lf 6376054863) (lf 3424613)) (node (lf 12819030159) (lf 35738356260913) (lf 3014764) (lf 116558433779736))) (node (node (node (lf 7231862348606289805445) (lf 116561118134336) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 385069) (lf 7315628109) (lf 3514795)) (node (lf 46730922074131) (lf 3959857203) (lf 9076798002144061571270) (lf 3277117)) (node (lf 10330320810210796666888) (lf 35738221977629) (lf 827491) (lf 3457393)) (node (lf 35736342700049) (lf 1153027620231151776) (lf 2056419) (lf 117658213859356))) (node (node (node (lf 7305658333200028598407) (lf 1925315) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 4094042157) (lf 14027448463) (lf 3293463)) (node (lf 99516339626131) (lf 1387141674136125476) (lf 6107586587) (lf 3490121)) (node (lf 1270064576834273307) (lf 139100906021045) (lf 1062975421309026468) (lf 3539325)) (node (lf 417827) (lf 5167947781) (lf 136905708339416) (lf 1597603))) (node (node (node (lf 112710479126669) (lf 15301697636) (lf 112710479126669) (lf 112710479126669)) (lf 8707709976289488437388) (lf 14698586323) (lf 3227941)) (node (lf 7822230220957683957892) (lf 1396146124410372118) (lf 68725718556749) (lf 3424599)) (node (lf 121506572230797) (lf 35738356244535) (lf 1925347) (lf 13087408144)) (node (lf 125905424130181) (lf 5839052807) (lf 1711436586065690684) (lf 12886278208))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 15302197348) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8412526040113556504708) (lf 113263053914246) (lf 1153060609606910172)) (node (node (lf 9731956871) (lf 2031851) (lf 9731956871) (lf 9731956871)) (lf 3154436111) (lf 8043744303020015894674) (lf 3162411)) (node (lf 47830433718279) (lf 855784546461073558) (lf 139103053766813) (lf 3293533)) (node (lf 8117288054694580748428) (lf 4228341815) (lf 7315693613) (lf 15771762704))) (node (node (node (lf 2483200005) (lf 105565330604086) (lf 2483200005) (lf 2483200005)) (lf 128104984289447) (lf 1925325) (lf 3195139)) (node (lf 1543675923) (lf 11215908654132681342992) (lf 990909030104334484) (lf 3473717)) (node (lf 14429642899) (lf 12819325083) (lf 14967070935) (lf 3408231)) (node (lf 999903581619568790) (lf 1441187619047702560) (lf 1007715) (lf 16644243480))) (node (node (node (lf 2617434119) (lf 16644571200) (lf 2617434119) (lf 2617434119)) (lf 1417379) (lf 14832738501) (lf 3293449)) (node (lf 29138736029701) (lf 12282405043) (lf 9076798001593970114710) (lf 3440961)) (node (lf 119307280507029) (lf 33538661785629) (lf 1603340847750594628) (lf 3391859)) (node (lf 10805813393) (lf 565315) (lf 1728691) (lf 138548935098396))) (node (node (node (lf 9739988966106397196292) (lf 117661971955796) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 7315234853) (lf 8781650092566125265038) (lf 3473689)) (node (lf 117108525703317) (lf 103915996995749) (lf 9224371956933029675162) (lf 3342667)) (node (lf 120407060603027) (lf 106115557073053) (lf 24025546790) (lf 3473791)) (node (lf 1859747) (lf 55531042021381) (lf 8389615675) (lf 15301640227)))) (node (node (node (node (lf 1597573) (lf 16912810108) (lf 1597573) (lf 1597573)) (lf 10846928735012479320070) (lf 180324605132808) (lf 1153060608667254972)) (node (lf 13892706439) (lf 12819243183) (lf 1531274456545771540) (lf 3309867)) (node (lf 10256777027746147745798) (lf 1107989974220062870) (lf 139103053652125) (lf 3440993)) (node (lf 12819112087) (lf 106115691372719) (lf 110016824868412175078228012) (lf 10200834072))) (node (node (node (lf 10000343173) (lf 125356540198966) (lf 10000343173) (lf 10000343173)) (lf 128104984289417) (lf 1794243) (lf 3293443)) (node (lf 10134659219) (lf 106114751766697) (lf 1540282755446358086) (lf 3408183)) (node (lf 14429905047) (lf 35738222026805) (lf 23623090268) (lf 3539303)) (node (lf 1318945) (lf 141300197744829) (lf 811059) (lf 11275567132))) (node (node (node (lf 11208302727) (lf 14362001475) (lf 11208302727) (lf 11208302727)) (lf 1532079) (lf 15906480269) (lf 3358995)) (node (lf 46732801187861) (lf 12282388627) (lf 136903762026649) (lf 3547567)) (node (lf 119307817394313) (lf 95507501207548606221221916) (lf 130307766132933) (lf 3219847)) (node (lf 12953329809) (lf 1614019) (lf 16577650871) (lf 12080930868))) (node (node (node (lf 84122371432581) (lf 16644735060) (lf 84122371432581) (lf 84122371432581)) (lf 11879686285) (lf 1728595) (lf 3293467)) (node (lf 99516339626117) (lf 99517749035156) (lf 6241869853) (lf 3391829)) (node (lf 33537319477269) (lf 139100905971885) (lf 15638233256) (lf 85771570872336)) (node (lf 10773132750418740527108) (lf 125908377182341) (lf 16980598971) (lf 1925283)))) (node (node (node (node (lf 1335443) (lf 13087703092) (lf 1335443) (lf 1335443)) (lf 100617059360903) (lf 876621) (lf 25636356158)) (node (lf 114908697043081) (lf 16040583343) (lf 121510599237843) (lf 3178801)) (node (lf 118207768879251) (lf 4094124083) (lf 1826911) (lf 3539297)) (node (lf 14966546583) (lf 12819292335) (lf 1067481769849749676) (lf 100065759117336))) (node (node (node (lf 11074183301) (lf 138550679928886) (lf 11074183301) (lf 11074183301)) (lf 1044928033423917192) (lf 6241755205) (lf 3416479)) (node (lf 1220629) (lf 864788446912544912) (lf 119311441748119) (lf 3522871)) (node (lf 13745439023113) (lf 68723570860085) (lf 23623090208) (lf 3375473)) (node (lf 35736342732817) (lf 141300197728417) (lf 2023651) (lf 10469531676))) (node (node (node (lf 11208417415) (lf 876611) (lf 11208417415) (lf 11208417415)) (lf 1053944579064430754) (lf 14027448519) (lf 3162391)) (node (lf 86321931657363) (lf 33538661834773) (lf 6376104027) (lf 3408201)) (node (lf 972861642219094152) (lf 106115557187741) (lf 1062977070778040516) (lf 3441021)) (node (lf 1335331) (lf 1613893) (lf 1153058410315186392) (lf 12886237248))) (node (node (node (lf 9887797121270329483268) (lf 15772336214) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 12684992653) (lf 6107619411) (lf 3522845)) (node (lf 6641530511650192507012) (lf 34638307581975) (lf 8389369933) (lf 3539285)) (node (lf 85837127663781805736230924) (lf 9298023808194401697964) (lf 1007723) (lf 98965710602256)) (node (lf 125905692598437) (lf 5839118407) (lf 68727732019261) (lf 16912769148)))) (node (node (node (node (lf 872488965) (lf 12080472116) (lf 872488965) (lf 872488965)) (lf 97318121824421) (lf 12175328519692063703106) (lf 17249042624)) (node (lf 7674638256168252850316) (lf 3288719377) (lf 119311307415701) (lf 3309875)) (node (lf 100615582834823) (lf 12685107379) (lf 778327) (lf 3457381)) (node (lf 14966513807) (lf 35738356260897) (lf 24696946736) (lf 117657945423896))) (node (node (node (lf 1105927) (lf 117660629778496) (lf 1105927) (lf 1105927)) (lf 483375) (lf 14027432133) (lf 3547567)) (node (lf 46732801122323) (lf 3557187603) (lf 8191327264458147414166) (lf 3309885)) (node (lf 1261025489527685140) (lf 68723839311925) (lf 1053967672365564066) (lf 3482023)) (node (lf 2214797329) (lf 9445602264933595480224) (lf 2056403) (lf 125354795368476))) (node (node (node (lf 1122313) (lf 2031683) (lf 1122313) (lf 1122313)) (lf 3288702989) (lf 14966972615) (lf 3326231)) (node (lf 117108525670547) (lf 1387141674136125460) (lf 14967087323) (lf 3539273)) (node (lf 1270064576834265106) (lf 139100906021021) (lf 1062977070777794724) (lf 3359103)) (node (lf 811043) (lf 6778691653) (lf 140754200363224) (lf 14227767331))) (node (node (node (lf 95118293049477) (lf 15772450916) (lf 95118293049477) (lf 95118293049477)) (lf 1433647) (lf 14295916691) (lf 3309861)) (node (lf 1237015) (lf 1396149973036613654) (lf 68725718556701) (lf 3473751)) (node (lf 103914386137229) (lf 4362592315) (lf 2056427) (lf 116557896908816)) (node (lf 99517413499013) (lf 581639) (lf 1711436586065559612) (lf 1376323))))) (node (node (node (node (node (lf 1106053) (lf 1376363) (lf 1106053) (lf 1106053)) (lf 1368103) (lf 4765294601) (lf 1153060609606910140)) (node (node (lf 11745239183) (lf 16912449643) (lf 11745239183) (lf 11745239183)) (lf 4228243471) (lf 1744981) (lf 3195179)) (node (lf 47832447000599) (lf 1107989974220161190) (lf 139103053717709) (lf 3318163)) (node (lf 8117414157133615939732) (lf 4228309039) (lf 8389501005) (lf 16644177936))) (node (node (node (lf 4630683653) (lf 13087719478) (lf 4630683653) (lf 4630683653)) (lf 128104447402121) (lf 1695939) (lf 3227907)) (node (lf 1812127763) (lf 106114751783081) (lf 990910679573102740) (lf 3506485)) (node (lf 118209782145171) (lf 16845889723) (lf 14967038159) (lf 3424615)) (node (lf 999903581619568782) (lf 11806208975238779502624) (lf 1007699) (lf 138548666662936))) (node (node (node (lf 4764917767) (lf 138551351017536) (lf 4764917767) (lf 4764917767)) (lf 1532077) (lf 15906480325) (lf 3326217)) (node (lf 46730922074117) (lf 12550840499) (lf 136903762043093) (lf 3473729)) (node (lf 119307280507017) (lf 68723570810925) (lf 1603340847750594596) (lf 3252619)) (node (lf 12953329821) (lf 581699) (lf 1126035161941164210) (lf 1376291))) (node (node (node (lf 84122371432583) (lf 125358553464916) (lf 84122371432583) (lf 84122371432583)) (lf 7315365933) (lf 14027440332) (lf 3490073)) (node (lf 99516071190661) (lf 103915996995733) (lf 1810525) (lf 3457359)) (node (lf 12550627475) (lf 139101174472877) (lf 196819158614054) (lf 3506559)) (node (lf 1351717) (lf 97926681115943859833552900) (lf 1007707) (lf 15302156388)))) (node (node (node (node (lf 1204359) (lf 100067638165556) (lf 1204359) (lf 1204359)) (lf 100617059377319) (lf 22012280840) (lf 25636585566)) (node (lf 26939175854089) (lf 12819226791) (lf 1531270608053633044) (lf 3326251)) (node (lf 10256777044238822162438) (lf 9076653868811560468630) (lf 1135028616763703500) (lf 3473761)) (node (lf 14966841505) (lf 12953575607) (lf 139104127590605) (lf 10939990040))) (node (node (node (lf 11074084997) (lf 12214689846) (lf 11074084997) (lf 11074084997)) (lf 792726454291169416) (lf 1925339) (lf 3318163)) (node (lf 14161191059) (lf 97318390276241) (lf 1540282755446358038) (lf 3424567)) (node (lf 118209782145159) (lf 35738222026781) (lf 193520355475488) (lf 3309933)) (node (lf 18143888220177) (lf 141300197744817) (lf 679987) (lf 98966515908636))) (node (node (node (lf 13355786375) (lf 14362894422) (lf 13355786375) (lf 13355786375)) (lf 1925295) (lf 1695823) (lf 3178773)) (node (lf 46732801122309) (lf 12550824083) (lf 136354006221012) (lf 3178821)) (node (lf 720660063086346376) (lf 95509714830349899919622172) (lf 130307766132901) (lf 3375485)) (node (lf 88521223381137) (lf 1630403) (lf 141303956300009) (lf 12214255651))) (node (node (node (lf 92918464454789) (lf 138552693194836) (lf 92918464454789) (lf 92918464454789)) (lf 15906250925) (lf 5839167571) (lf 3375389)) (node (lf 117108525670533) (lf 846776247694688404) (lf 6241820749) (lf 3424597)) (node (lf 85835946946058649289785356) (lf 139100905971869) (lf 1925227) (lf 9663963152)) (node (lf 10773348923200854310916) (lf 954875284410613892) (lf 16846119099) (lf 2031651)))) (node (node (node (node (lf 1597587) (lf 116560312827956) (lf 1597587) (lf 1597587)) (lf 819750800968704162) (lf 745551) (lf 210014908956734)) (node (lf 6493974569610265067656) (lf 8781505959783715618958) (lf 119311307530389) (lf 3211569)) (node (lf 10268893319) (lf 8254890043) (lf 6376087639) (lf 3375461)) (node (lf 12819062927) (lf 864796144299327662) (lf 1135037413930401964) (lf 105563317338136))) (node (node (node (lf 13221666949) (lf 12885450816) (lf 13221666949) (lf 13221666949)) (lf 1044931881915957384) (lf 7315497029) (lf 3449251)) (node (lf 15944596496403) (lf 1466419) (lf 122610110881943) (lf 3178813)) (node (lf 18143619768329) (lf 68723570860061) (lf 23623073824) (lf 3408241)) (node (lf 2214830097) (lf 869299194305052832) (lf 2023635) (lf 13087506460))) (node (node (node (lf 13355901063) (lf 1925187) (lf 13355901063) (lf 13355901063)) (lf 1417261) (lf 14966989007) (lf 3227927)) (node (lf 99516071190675) (lf 33538661720085) (lf 6376087635) (lf 3424585)) (node (lf 972865490711134344) (lf 139101174472891) (lf 1062977070778040484) (lf 3473789)) (node (lf 303139) (lf 5704884293) (lf 140754200477928) (lf 1597475))) (node (node (node (lf 86321394720901) (lf 16644751446) (lf 86321394720901) (lf 86321394720901)) (lf 15906349229) (lf 5839151123) (lf 3178789)) (node (lf 7822122132367603810436) (lf 1396149973036711974) (lf 6241755165) (lf 3359063)) (node (lf 86322065875085) (lf 9298023808194401632412) (lf 1941739) (lf 100065222246416)) (node (lf 99517145063557) (lf 647239) (lf 68726792364093) (lf 12080971828)))) (node (node (node (node (lf 1409359877) (lf 15772057652) (lf 1409359877) (lf 1409359877)) (lf 92919941079177) (lf 1695949) (lf 17249009856)) (node (lf 7674638256168252850312) (lf 4362477613) (lf 990910679573217476) (lf 3375413)) (node (lf 118207768879239) (lf 12685107355) (lf 778319) (lf 3506533)) (node (lf 14966841495) (lf 35738356162593) (lf 24696946736) (lf 125354526933016))) (node (node (node (lf 1543577607) (lf 125357211287616) (lf 1543577607) (lf 1543577607)) (lf 876603) (lf 14832771277) (lf 3383707)) (node (lf 15944596496389) (lf 3959873587) (lf 9076798002144061571222) (lf 3350935)) (node (lf 1261021641035644936) (lf 35738221912093) (lf 1876069) (lf 3506545)) (node (lf 4362346521) (lf 1153027620231053472) (lf 2056371) (lf 10469859356))) (node (node (node (lf 1677795335) (lf 2031811) (lf 1677795335) (lf 1677795335)) (lf 7315267629) (lf 13893165199) (lf 3375385)) (node (lf 117110136283283) (lf 1387137825643986964) (lf 14832853203) (lf 3244363)) (node (lf 10537361555) (lf 106115557138605) (lf 24025776198) (lf 3383707)) (node (lf 1351843) (lf 5704818693) (lf 2056315) (lf 14228414548))) (node (node (node (lf 112711552966797) (lf 16644866148) (lf 112711552966797) (lf 112711552966797)) (lf 3288719399) (lf 14698602707) (lf 3326245)) (node (lf 30238247673875) (lf 105015642841239) (lf 105181121517887267174711324) (lf 3490135)) (node (lf 121506572181645) (lf 35738356211759) (lf 1941613) (lf 117657408552976)) (node (lf 125906229502117) (lf 5839118407) (lf 1711436585126035516) (lf 1597608))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x12b2446c3f90959 0xc32447c3ff0a36 0x1c32182c3050b72 0xbc2186c6630e92) (w 0x7f607681fd06d6 0xbc2448c2c50611 0x184a449c0ed03ee 0x11bc25748958bc2)) (q (w 0x17e42d3848a912f 0x18e43aa86f11133 0x152c38d871d0c6e 0x184a31cc58107ba) (w 0x1d4c38c489b8b4e 0x12ca44fc737113b 0x50432f863f0dee 0x228e06482dc9143))) (q (q (w 0xd8417548a58572 0x22a63af86f6914f 0x1d7c35548ab8da6 0x4f417c865f115b) (w 0x1d42457c0c90572 0x22ce38588b18ea6 0x1884311867703dd 0x41c09e48b5800a)) (q (w 0x22e62d482f8916f 0x18ec3b186b30c26 0x22ee37d86ff0c6e 0xbe245ec5af095d) (w 0xb341cb48bf8572 0x11bc24648c1859e 0x23163af875c9187 0x45c00c48c78e9e)))) (q (q (q (w 0x16dc26148c98222 0x22c439b44bd897a 0x232e2cd85f90987 0x233616682cb02d1) (w 0x952467c5b30c09 0x55a468c38b0722 0x14ec2af48d38396 0x235e07584a091ab)) (q (w 0x1bdc46cc75f0dd5 0x1a8c3a4867091b7 0xb6616c817511bb 0x1d0e31f87430b61) (w 0x1c2246fc7530d85 0x238e3ae88e18ebe 0x1d2435148e58a6a 0x18ec388853491cf))) (q (q (w 0x1ca439e86fc91d3 0x23b62d5854891d7 0x1c2c477c7530dd9 0x21142b4883e91e3) (w 0x1a8416f48f38ff6 0x238437b48f58c6a 0x23de385853691c3 0x1c2429b48f98c6a)) (q (w 0x23e647c86ec91f7 0x1c4247ec8e10959 0x240636488ff8e26 0x14ca481c8df0d41) (w 0x1734184490591fe 0x24262f0860e920f 0x19c4485c7490ddd 0xb7a486c1750922))))) (q (q (q (q (w 0x243e379863b0d4e 0x1842488c5a70c1d 0x21f412a49138bc2 0x24560ef81f103f2) (w 0x178448bc3810c25 0x246e3af86c09233 0x18fc48ec6c10751 0x70c3d9491f8eba)) (q (w 0x1b02490c15711a6 0xea417b8923915a 0x249e0e181a0924b 0x24a63d780eb0f71) (w 0x53a495c5b905d5 0xab412a492d81c6 0xa1c14282f6925f 0xa1e0e181a2850b))) (q (q (w 0x622498c44d0c15 0xae416f493380fe 0x200407587f6926b 0x24e63af8734926f) (w 0x181a317c62f0cb5 0x3ac0aa465b8b7e 0x19ce31d86729277 0x1b8a49ec7530e6d)) (q (w 0x90420e868d0e0e 0x2506109830a927f 0xbaa4a1c5cb0bb1 0x251e06f89458592) (w 0x1a3a4a4c3630c11 0x1282347c2410c66 0x84c182494b88f2 0x253e1668308929b)))) (q (q (q (w 0x9524a8c36f0c11 0x70c0a849538bda 0x195e3a3865692ab 0x24a407180e5102d) (w 0x255e28584a09253 0x95232ec6330cb9 0x1d4c350495984d2 0x1fc442f801892b7)) (q (w 0x257638986a690bf 0x2ca487c90f091d 0x2586166895f82be 0xc124b1c36f05d5) (w 0x246c3ae4965841e 0x25a647c849292cf 0x1e9a4b5c7130de5 0xe3c184496d89e2))) (q (q (w 0x25c62e284c092df 0x25ce0ef81e10469 0x1c8a4bac57f0c19 0x179c30947238ebe) (w 0x16dc2e2830a92ef 0x25ee0e5814e92f3 0x9024bec5af091d 0x24e43ae468d8d1a)) (q (w 0x13924bfc6111273 0x8e20b2c48302ca 0x18424c0c2ad03e2 0x226c257491f923e) (w 0x74407181589307 0x1f8c42788c8930b 0x13e40ba48c98236 0x26262e6830a930f)))))) (q (q (q (q (q (w 0x262e0f081e30fa2 0xe924b1c2c512c5 0x1aac17d498d9246 0x239c3aa46ab8c7e) (w 0x26463a48754931f 0x17f24c9c98f0bf9 0x186441e499589f2 0x265e1a4833b10f2)) (q (w 0x25a4ccc90305b9 0x22b43a7499b80ee 0x17841c085fd05ee 0x267e1c082f6933b) (w 0x2686147828b076d 0x26361c0898d05ed 0xe9446fc8df0ea1 0x269607081589347))) (q (q (w 0x1174271c4e30a51 0xb724d3c1a90342 0x1d2437d49a98b5e 0x26b625687631357) (w 0x1c344d7c7490dad 0x14d44d9c40f1363 0x1abe3a486ae936b 0x184c17b89b78ec6)) (q (w 0x26ee3a386269373 0x165a4dec0050d12 0x26fe2aa855904e6 0x165c13782730471) (w 0xd6c1b682549383 0x144dd86de9387 0x22cc2fe49bb883a 0xb6a4e3c537138b)))) (q (q (q (w 0xb1417649c98572 0x273628e84ac9397 0x273e37687530da9 0x27460b1850509c9) (w 0x155a4e9c3810751 0x16b417b49d58b1e 0x276615c82f693af 0xd761ae837104a9)) (q (w 0xe5a4edc8e30c25 0x27760d481a3064a 0x25a2318c6330c61 0x1512319c0b5035a) (w 0x1bb438c848b0b56 0x9c412a47198c6a 0x224417682eb0726 0x23fc29649df858a))) (q (q (w 0x15524f1c76713c3 0x183a4f2c48b07aa 0x279e37d86370ec6 0x1acc37fc7130dfd) (w 0x251606d894493d3 0x258a4f5c2cb04a9 0xe7444a49ed81da 0x1d3c3b185310bfa)) (q (w 0x1bec31f86370e12 0x178423784ad0dee 0xe044ec439d89e2 0x13cc066848c8df7) (w 0x27c62f085fc93df 0xe924f9c8b30a6d 0x27d629889019202 0x20fa47ec8fd0a61))))) (q (q (q (q (w 0x160441649f787ba 0x27ee23784ac93f3 0xe924fec9a30bf9 0x280616e89ff9206) (w 0x14c2501c1bf0a6d 0x238429849c5938a 0x281e26385d4940b 0xbea504c8df0bf5)) (q (w 0xae425989e993d2 0x16242fd4a0b820e 0x283e38986da941b 0x50c334c63d0cd1) (w 0xefc1b288d09423 0x124a509c1c70782 0xf742454a1587ba 0x286606187ae942f))) (q (q (w 0x124c50dc90b0ea9 0x15642bf83d50bf2 0x169c2464a1d8aae 0x1d543798a1f8bfa) (w 0x1a8c35386370c76 0x1bce0e383ba8d47 0x189e31486270009 0x1232314c3dd12d1)) (q (w 0x1d542d786370dde 0x18de35185fd05ba 0x692377c1bd0a6d 0xf7440d4a2182c2) (w 0x32419e86369447 0x289e07e813c944b 0xba2514c3dd1059 0x18f435a4a2b858a)))) (q (q (q (w 0x2012516c2f70d6b 0x5840c44a2f8b02 0x24d606489349463 0x90231ec63d0d51) (w 0x7fc51546a9937a 0x28ce4d88536937b 0x16a451ac6a305b9 0x289419e80c9146f)) (q (w 0x28e63fd87f7144b 0x90251dc1ad076d 0x286c24646898d12 0x12342d385f8947b) (w 0x107251fc6eb0e9e 0xd4c12a46df8dbe 0xdac1ac82549483 0x237e46f85fe86b3))) (q (q (w 0x1d4424585a70bf9 0x1cea521c6350dda 0x2916387873b8e7a 0x14dc523c9b10811) (w 0x1022525c3dd1493 0x58c2724a4d87ba 0x29462798968949f 0x294e35087530cc1)) (q (w 0x102252ac89d0da9 0xd41754a57941e 0x296e13882ea94b3 0x175a52ec0c905bd) (w 0xe044924a5f8c32 0x1b6639e86d894c3 0x32450c4a638cca 0x299653181429433))))))) (q (q (q (q (q (q (w 0x62a48bc5a9122d 0x1b141d44a6780ee 0x29ae0b0832894d3 0x14da536c0630ee5) (w 0x29c60a18a6f861a 0x1eca539c5910aad 0x198253ac1bf0366 0x13bc2454a7791de)) (q (w 0x188c310800494f3 0x18d4376848c8c43 0x1bb60d985308c47 0x4f21cec51d0739) (w 0x297253dc48d14ee 0xeda53ec1d703b6 0x1bdc2584a7f839a 0x18fe24686eb0c7e))) (q (q (w 0x1b14331c7490cc5 0xea4541c13d1503 0x2a1e28e88fc950b 0x1ec24e6c46f1399) (w 0x1840a14a8989e6 0x1bda546c0c51517 0x14d237bc3ab1236 0xfb42ac491b948e)) (q (w 0x17841c089fc951f 0x18ec38885369523 0x3140a1463b8d92 0x2a5626385da9527) (w 0x27254bc15f030d 0x16a42fe4a9980f2 0x1a843a88a9b85ba 0x257416e46358c6a)))) (q (q (q (w 0x14d2350c13d0cce 0x5024aec4b311c2 0x14744014a9d94c6 0x2a8606e895e953f) (w 0x2a8e0d581c71199 0x2a6e3ac86a71535 0x119a552c4cd0bb5 0x73c04b809f00f6)) (q (w 0x2aa626585da954f 0x119a555c06d0131 0x2ab604f80970886 0x55a557c163030d) (w 0x33451a4ab18392 0x27fc16d4a358692 0x2ace2c085f893ff 0x17ea55ac479097d))) (q (q (w 0x2aaa55bc589068e 0xc7c1ba4aab80ee 0x1c4c36483aa86eb 0x2902388c5370e22) (w 0x9c41bb4a4186be 0x156422385569573 0x15141ea84a69577 0xeaa55ec5a509ce)) (q (w 0x11e42514a839506 0x28d627e8a34957f 0xc22560c75f0e2d 0x25fc2ce4ac38232) (w 0x12c42d5855e92ff 0xeec1558a40958b 0x153c1744ac7877e 0x17642d985b90c0e))))) (q (q (q (q (w 0x9a41744ac98bba 0x2b2e13786070b7e 0x1d72566c4fd0919 0x24e42d04ac19582) (w 0x1d8a568c60f159f 0x273c2084ad38e92 0x26464c8871a95ab 0x29661628a591455)) (q (w 0x123a56bc4810981 0x217a56cc3dd11da 0x22245204adb824e 0x1c4c3954add86c6) (w 0xd541b2825495bf 0x2b8e334813a95c3 0x13f451eca3d0bf9 0x12c2573c5e115cb))) (q (q (w 0x1b6a574c56511d6 0x298c09d4adf95be 0x29542064a63881e 0x2bb63a4873895d7) (w 0x862577c7270b3a 0x17144bc8309051e 0x2bbe577856095e3 0x18fa579c04d02ad)) (q (w 0x2bba31fc46f07f2 0xbb2577c53b0b02 0x2bd60738159005e 0x157a57bc89f0b39) (w 0x1d2438d4af98b4a 0x2b4e56987268e37 0x2b423aec8d90eb9 0x1cf439448d98bc2)))) (q (q (q (w 0x2b46090898a8e53 0x122a57dc5810bf5 0x1cf438e48db91b6 0x55c01681528e3b) (w 0x2bfe27384a695fb 0xbb4175831b1571 0x2c0607182f09573 0xefa36bcaed0dad)) (q (w 0x29044688aed8516 0xac44684b0386be 0xa5a582c3bb0782 0x23441558b07810e) (w 0x2c141af8a411606 0xb401782f09607 0x256614689589613 0x1b6e38986db081d))) (q (q (w 0xba2585c0eb0945 0x2c3e2ab8b0d8b86 0xbb2588c3d50821 0x11e45854b138b86) (w 0x18c63188004962b 0x2c5e19583790775 0x6a258cc7250ac1 0x13f42fe4b1b810e)) (q (w 0x2c7e1268376963b 0xc2a590c20105d9 0x2c8e1628891051e 0x1b5e2d086d7081d) (w 0xbb2592c53b0ac1 0xde41824a5b94b6 0x1672594c207164f 0x1b2a3a8c751127a)))))) (q (q (q (q (q (w 0xa440d446cb8d9a 0xc12148c395060a 0x14ec2b1493d8516 0x177c3054b2b87f2) (w 0x2c8c4ef4b2d8afe 0x2ba61fc8ae893bf 0x2cbe0268051012d 0x3da598c0af0b8d)) (q (w 0xc1a599c00f000e 0x2b4c30a4b3580aa 0x1c9e3a48726966f 0x1d261b3835704a9) (w 0x24f61c6893d077d 0x155a59cc0310945 0x4640a94b3b84de 0x15362a68604967b))) (q (q (w 0x220259fc5bb0ab5 0x78410b4b4187ba 0xb460f182d0842f 0x16622f8c57d0be1) (w 0xf3c20245798af2 0x14f61e9853c880b 0xfba242c3d10909 0xf341f843ef879a)) (q (w 0x86e0f0821a87e3 0x165210cc1e10431 0x15dc2cb45958aee 0x80e0ef82028b2f) (w 0x2242102c1df0409 0x172450345998b96 0x2d0e2e585d6940f 0x2c5254ac5c91529)))) (q (q (q (w 0x77c4ac4b158992 0x229e07188a692b3 0x8322c6c5710b19 0x76c161420d83b2) (w 0xf9e1e283e68587 0x7ba0f6c1d703d9 0x172c56141ef83ae 0x2aae0e78aaa9587)) (q (w 0x2702565c36d1595 0x73458249c18aee 0x2bc62db8af0960b 0x22d2581c1cd1605) (w 0x18b400248b583ae 0x189631280048c5b 0x2aa002c62b0009 0x1a1412040ab8c9a))) (q (q (w 0x193634382408c57 0xa22120c68b0481 0x1a4c14446858d22 0xb0e34e82c28513) (w 0x1072343c6e10839 0x1b9420e468b8dc6 0x1a463748452883b 0x16c2229c6e708a5)) (q (w 0x1d7c05545b18e8a 0x16c63a985b08157 0x114a342c73d0d09 0x1c4c33344538e7a) (w 0x1a4638986908ccf 0x195233ac6cd0ce9 0x1d2c31546558e96 0x19e63a686788c57))))) (q (q (q (q (w 0x1932312c74d0c49 0x1d1c33d464d8e9a 0x1a063a386808cf7 0x12349c7470da1) (w 0x1ccc12040058e66 0x1a1e39986868483 0x1922322c7070c89 0x1c1c32846498e0e)) (q (w 0x19b6383866c8ca3 0x18b234ec7070e09 0x1c1c345462d8e0e 0x19fe35f867e8d17) (w 0x191a341c6bf0d05 0x1afc32946478d7e 0x1a6e35f869a8ca7 0x6235fc85b0031))) (q (q (w 0xf4400c4427884e 0xf361e6801887a3 0x62366c7d70031 0xf0c00c46d190b2) (w 0xf3e1e780188787 0x621e9c3d30031 0x10b400c44218842 0x1b863ff8018885b)) (q (w 0x62371c8530031 0x20e400c46e59096 0x1ba643180188dcf 0x62382c84f0031) (w 0x1e6400c4707904e 0x1cce40a80188e27 0x6239ec77b0031 0x5c21840198f6e)))) (q (q (q (w 0x1d163ed8430802f 0x10c2006c00d0861 0x1fb43a240138026 0x1afe3f686be8863) (w 0x1b3229ec1e50a79 0x1fac36846cd83aa 0xf0e3ec83c28da3 0x1b821e9c1e507a5)) (q (w 0x1f9c37146e18f92 0x1b963ef86e48dc7 0x1ba2373c7d50dcd 0x1f8c38246e98fea) (w 0x1c1e3e887068e0b 0x1cca389c78f0e25 0x1dc439e47338f9a 0x663d580188e7b))) (q (q (w 0x1aa615e82bb0d51 0xbb452d802f0405 0x4c00b885e8e8b 0xbe23a3c885001a) (w 0x18223a5c7690d6a 0xad23a6c59504ee 0x9a41024753851a 0x1dc616482ec8ebf)) (q (w 0x3a4370477b83f2 0x16042d1479981b2 0x7dc17647b78546 0x18123ebc2c50fa3) (w 0x11f41e6474d8e9a 0x2bea3edc4a711ae 0x227445885ff157a 0x1fb63db85810e6e)))))))) (q (q (q (q (q (q (q (w 0x1ffe08e81130dc1 0x25a40ac38d077d 0xba2413c28d0526 0x11c44dd4839806a) (w 0x30c4b4484b88e6 0x29dc249484f89e6 0x13cc061814310a7 0x216e519841090b3)) (q (w 0x16ac17881e70a91 0x218e249848b016a 0x218a4ddc2730b29 0x26ea519c8ef113a) (w 0x181c30482e90896 0xb724ddc5b30b72 0x25f64ad88ef12fa 0x1834304826f12a5))) (q (q (w 0x18de51b863692a7 0x28de2e484c70bb1 0x29de15882ab04a9 0x25da55ec0ff0c4d) (w 0x16fc30549778a32 0x2d1e2c1859a968b 0x17ac292847f13a1 0x2d26334874093a3)) (q (w 0x2d2e24081250165 0x2d3606d815f0592 0x1fc44428a770f0d 0x2d463a085a0969f) (w 0x2d4e08780050cb1 0x1cbe345872f0b19 0x14644bb88e30a61 0xb0417c4b5589d2)))) (q (q (q (w 0x25ba5abc0ff0583 0x17341628b59825a 0x122a5aec83316b7 0x14642984b5f89d2) (w 0x25d25b1c4e916c3 0x112c2ca497589ce 0x231444d848c8897 0x14c4385870911de)) (q (w 0xd4412086ba96cb 0x2d862768b6096cf 0x1eca5b4c2690405 0x12825b5c779038a) (w 0x14943a34b6d81e6 0x2dc625f8b6f8a4e 0x1b9a5b9c0b70c59 0x2dd60068013002e))) (q (q (w 0x2dde2cd8b2d0c1d 0x166a5bcc5a905ed 0x1e404b4b7b8afe 0x1f925bfc08516fb) (w 0x2e060eb81dd0a8e 0x197a55ec1031579 0x16042a24b83918a 0xf2c4288861170b)) (q (w 0x13c429b4b87878a 0x18ac35b834c9713 0x17fc2fc8575062e 0x1ade2ba85f8862f) (w 0x217a5c5c5e50bf9 0x2b6a5c6c1250256 0xa043084adb825e 0xf241e2848a971f))))) (q (q (q (q (w 0x2e4e05a81429723 0xa0413f8b79171d 0x2c1e1ca8b0696f3 0xbf25cac5730a8d) (w 0x1ada5cbc28104fe 0x96c2ff46b78ae2 0x2e6e1988b8a9733 0x2c925cec0470ac5)) (q (w 0xf8c4254b9f84fe 0x2e465c8848d0926 0x1f125d0c4510abd 0x2e725d1c36306c2) (w 0x14ec2a24b9d808a 0x2ec05b84fe974b 0x1b7c34386270e06 0xbbc2df8608974f))) (q (q (w 0x2eae21d85449753 0x12925cec53b1739 0x147c3074bad88f2 0x2e562b88b94975f) (w 0xf325d8c37d0749 0x2a42464bb38072 0x4c37140a98176 0x2e625dac00d002e)) (q (w 0x3cc3744b9984be 0xd8c3fa8adc976f 0x2ee62d28bae95bb 0x2eee23c80f10949) (w 0xc3a5d9c1df1765 0x145425e4bbd825a 0x2dd64218b74977f 0x18425dfc3f3177d)))) (q (q (q (w 0x11142894bc18bd2 0x5ec04e4bc38946 0x2f1e09586e2978b 0x1c125d8c3311761) (w 0x21d400b800d0026 0x14d44d884109793 0x2f2e19589f09363 0x12fa5e6c4d3097d)) (q (w 0x14da5e7c5cd15b6 0x2e4c5d649b39366 0x2e4e38a83d50cd2 0x122a5e8c5351362) (w 0x1b141d24bd388e2 0x2a040a14bd58cc6 0x143428287469503 0x2f662f6860a97af))) (q (q (w 0x2f6e5c68b6f0979 0x22b4462891705f1 0x199436c8410922f 0x2f7e1f0840c97bb) (w 0x15125f0c8c50c25 0x28cc3854be39322 0x2f9e236848a97cb 0x12f25f4c3870d19)) (q (w 0x11141f84beb87e6 0x37c5f6c4a10946 0x268c4f840098012 0x2fbe2f089c49347) (w 0x1cb25f8c00d07e1 0x27f25f9c2f70d6a 0xe924fec4f90686 0x14643454a099412)))))) (q (q (q (q (q (w 0x146436f4bf58a3e 0x30c5b24bf78a3e 0x11c45af4bf989e6 0x11e426384a096bf) (w 0x2ff63b4861497f7 0x2ffe292852716e9 0x2902600c45508cd 0x2c145818ac7052a)) (q (w 0x13e42984ac7839a 0x78c0ef82e89607 0x30161f984c49807 0x301e0a1830d0a69) (w 0x1c62604c4f11069 0xbc2605c4f10b02 0xd846014c0d86c2 0x22b417c4c0f8f56))) (q (q (w 0x237c1d54c118d82 0x245a46fc3410b12 0x198c53449178702 0x304e478849294d3) (w 0x247229ec57b0a79 0x2bc248ec381122e 0x12e617984b91316 0x2bc629888f10919)) (q (w 0x184241cc83905d5 0x178448f4c15918a 0x305e471860e923f 0x21c04e4c198a62) (w 0x3c41ac82ea9837 0x307e0428096983b 0x308659287270d89 0x14d2611c8e31129)))) (q (q (q (w 0xea2612c40908a2 0x162c2a24b9f973e 0x111c1f84c2787b2 0xf1c1e284089853) (w 0x2e865d085349857 0x23bc2c583e31131 0x82c17d4c2d9162 0x1a34344862d157a)) (q (w 0x30c61f98408985f 0xae04f802b0139 0x1b8a04ec20f060d 0x9940f64c33824a) (w 0xf940638492986b 0x30e619e85fa986f 0x30ee2e484cb0bb1 0xc1261ec1bd0a69))) (q (q (w 0x17844654c3f81fa 0x310e2d887609883 0x31163b088b115f5 0x25fe2c085e112fd) (w 0x311e08881170dc1 0x166a624c4850b8d 0x1d9c30a4c4b8e76 0x1b5e1fc86d6989b)) (q (w 0x12ba627c04f0809 0x552628c7091152 0x14c2629c30b009a 0x4843fc4c5198a2) (w 0x315e09084be98ab 0x56262cc5a71389 0x18642ec4c5b80da 0x1ffe03687fe98bb))))) (q (q (q (q (w 0x317e09089790981 0x318625f845d0809 0x17242408c638982 0x45c03686e098cb) (w 0x319e0a981590222 0x19c0e4811702ad 0x31ae1fb855e98d3 0x31b62d08a450a6d)) (q (w 0x80a637cc4b0e1d 0x562638c0390aa2 0x54a639c1530096 0x2c4c2ac4c758236) (w 0x27ce4f985fe98ef 0x80e1768a5b0405 0x182a63cc3690f59 0x236c4464c7b8b22))) (q (q (w 0xd961b283b691b7 0x1b8263ec7090a59 0x313263fc0d501c2 0xe72626c88d0dfe) (w 0x1b40a7439d87f2 0xa2c04b4c8181c2 0x4a43704c83810e 0x11e42604c858246)) (q (w 0x322606d86e0990f 0x322e07980df0dc1 0xb142e58b350b31 0x32361fc84b2966b) (w 0x284a647c0550431 0x14c2648c35514ee 0x186451b49db93b6 0x3256475855e9927)))) (q (q (q (w 0x2e12625c57f1895 0x24e42cd4b858a76 0x127a64cc60f192f 0x32445824c9b87aa) (w 0x73453b83b69923 0x327e2c088ca993b 0x2b12650c0630821 0x1842562c8a90e46)) (q (w 0xdac4de4ca395a6 0x32960768b2086d7 0x25a653c12f190d 0x14ec2a34ca984d6) (w 0x32260768c889957 0x145c656c47518a1 0x161c4f94caf89d6 0x2e641d54cb189ea))) (q (q (w 0x2562659c3411733 0x32d61e083bb064a 0x128265bc2b905b9 0x216265cc49f006e) (w 0x214c09e48598366 0x214e06181b309e6 0x14da4d2c0711349 0x46c25f4cbb8366)) (q (w 0xbac1648bb2997b 0x6fc09e4bb385e2 0x33065d984a4997f 0x330e06184f30925) (w 0x331628e83811175 0xae42d887610c21 0xe042f083cb0792 0x332630c8948998f))))))) (q (q (q (q (q (q (w 0xb72665c1f905e1 0x72c0a94ccd819a 0x33460e58158999f 0x129265accb505e1) (w 0x142c3054cd38aa6 0x335e31e82dc99ab 0x1c8266cc4cb18e9 0x16dc2514cdb8c7a)) (q (w 0x337e0e583ba99bb 0x117625f845d0981 0x33862e484c7097d 0x1512671c8f11985) (w 0x1cc0a74ac19582 0x23bc6614ce58392 0x11142514ce78d86 0x2f0c2504ce98942))) (q (q (w 0x304660883a49787 0x283c6154ceb867a 0x157a615c55f0e56 0x15c25f4ced95a6) (w 0x100c25e4cef8976 0x33ba679c12b19e3 0x33d62e48479098e 0x176a554c5c91551)) (q (w 0x1542604cf78b92 0x151444f859a99f3 0x102452a8b86913f 0x246267dc3c5078e) (w 0x2d416e4cfd8a3a 0x3406035823699ff 0x255a681c4030989 0x11e42648d0581ca)))) (q (q (q (w 0x342646883b69a0f 0x33ba685c5bd0c11 0xe92686c5b30b7a 0x11f42504d0f8362) (w 0x33c608f8cf09a23 0x2832689c2790b2d 0xe0417c4a0d8682 0x168268bc2b91a2b)) (q (w 0x9dc2cb4d198546 0x346e23f8cee84ef 0xf2e1e583c71855 0x2ff2615c9af0d89) (w 0x239430a4d1d8d6a 0x156424e82ec9a3f 0x348e0dc83a49a43 0x61a692c4050975))) (q (q (w 0x252a693c1d101c6 0x5524a5c0eb0992 0x149425f4d298236 0x11fc25f4d2b88fe) (w 0x34be2e585da9a5b 0xeaa629c11d18a5 0x13342ec4d318d96 0x34d62e283089a67)) (q (w 0x55269bc0eb05d9 0x317a69cc031006e 0x317e2e6804d009e 0x2ad269dc5cb1549) (w 0x35c1764ab58b9a 0x6b40ab4d3d83f2 0xca60b383289a7f 0x15626a0c1f91395))))) (q (q (q (q (w 0xcf41d24d43893a 0x351e45e82fa9a8b 0x352606b80e70dc9 0x26344ce852b1371) (w 0xba24cec3810bc2 0x24ba4dcc1f9058e 0x135420e492f854e 0xe1c49f4d4b8876)) (q (w 0xdbc3d94d4d870a 0x103c09b85349a9f 0x13c42f08c189aa3 0x9541ae8bd89aa7) (w 0x35562788a4297b3 0x3400980170e25 0xc940b44d578f46 0x356618d8254864b))) (q (q (w 0xb726adc1190609 0x45c4aa46a98d52 0xc9619281a292ab 0x26562f083491329) (w 0x260a267c4cf02a5 0x31f26aec3810a3a 0x11bc28e84f10e86 0x132c26687e10fba)) (q (w 0x31f62f081dd03b6 0x44436680710f8d 0x333c0e581590096 0x31f630c87f318fa) (w 0x1c246afc8a91119 0x358e237851d1ac3 0x7043b78ce50f8d 0x1f7428e8d630a6a)))) (q (q (q (w 0x1f4c26584cd0fc2 0x1f2a6b1c0b518fa 0xcec1bc87cf0b32 0x1ad41d583a9133e) (w 0x35960ed81d90d96 0x1ea46b287150a69 0x14740a981ad0386 0x1dbc03987c69acb)) (q (w 0x2d40aa8d650546 0x3194366476f8fa6 0x5543e3806b00e2 0x1dbc3f04d65816a) (w 0x2d463e8d631aca 0x358e2b487c68edf 0x1bfc63e8d5d0fa5 0xbec35a87690d66))) (q (q (w 0x1f3c3f081db03b2 0x1dbc07e81190236 0x35043e3476f816a 0x2cac47584b298fb) (w 0xd0c4e24d6587f2 0x305c29a4d6789f2 0x35ae0df851d1ad3 0x35ac2d38d610a69)) (q (w 0x1b326b0c1bf0a3a 0x270c52c82eb015a 0x166459a8307041e 0x172c16287e903aa) (w 0x35b60738b209ad7 0xbac05681290d99 0x270c6b7ca59058a 0x35c60ea87e9072a)))))) (q (q (q (q (q (w 0x1b3429e83271661 0x7540f8821304aa 0x2cc62e582c50fd2 0x172c6b8830b0f8e) (w 0x270c17482eb14b2 0xb140ea87e9072a 0x35c40fc87c69ae3 0x7541ca89c305d2)) (q (w 0x1f1a6b8c2c50fd2 0x1b326b5cd711ad6 0x1ea46b8c12901da 0x35c26b9c0ad0362) (w 0x2f5409e4d71815a 0x35cc05a80fd17ab 0x1fcc6b887a90686 0x35d659a83791ad6))) (q (q (w 0x1f926bbc26b045d 0x35e60eb85690c72 0x14f42ae857f13e5 0x18fc3f084b50b8e) (w 0x9ac1bb832101fa 0xb146bc85db0472 0x35cc05a83990b96 0xd401b8a590686)) (q (w 0x3cc3ee84fd005a 0x1fcc0568d750d9a 0x1f1c6b887a91ad6 0x2bec4c88b8086ef) (w 0x178463e87e50b02 0xbac1958d6b0fe6 0x35e43e3463f858a 0xddc31f4c7d89e2)))) (q (q (q (w 0x2761c6809c86ef 0x1f4c3e38d6f1482 0xb143f481d506ee 0x35843e943778b96) (w 0xddc5918a410c7f 0x35be0ea87e90b96 0x1c8c26283f30ac5 0x27c45b2874f0a2a)) (q (w 0x1f7427e8d6f0fc2 0x7740ec80df015e 0x6c419583790fe6 0x2ae405a87d30f52) (w 0x1fa4520859906b2 0xddc6b581d51646 0x35e26b7c5cb058a 0xb43ee823909fa))) (q (q (w 0x84c6b786cd01e6 0x2ae43d4830b0fe6 0x35ac52082c506b2 0xc6c12a827104d6) (w 0xddc59181d50b32 0x7563e387e90b96 0xba43e381f91661 0xc2c0ea8a5905d6)) (q (w 0xb141bb85991646 0xfe42b141d58b96 0x2b0a1bbc1dd03b2 0x1ca43b2861106f2) (w 0x17840ee81d90ac2 0x1fcc0ea878d058a 0x26442fc41d59ad6 0x158e3f285811702))))) (q (q (q (q (w 0x1f42366c3dd0a91 0x4bc4a047d181e6 0x7740eb86cc8fd3 0x35ae1c689649663) (w 0x35be10783950609 0xbb20eac1d50fdd 0x14746b24d718b8a 0x34842684d6583b2)) (q (w 0x175c2ee85b50b72 0x35943f2856903f2 0x7543e784a9020e 0x1c8c2b04d218262) (w 0x1f9459887171ae7 0x28dc2eb87dd0ad2 0x76469087e10b92 0x27a42574b3183ba))) (q (q (w 0x174266893a93d3 0x283c526840f0fba 0x2cac1fc80fd0e56 0x7642b487e51aca) (w 0x2cc43c68c3b0fc2 0x348639483769277 0x14741fc89fb0dfa 0x177426687dd13f7)) (q (w 0x1e3461d87e11276 0x24ee3f787c71662 0x1582598c6190fdd 0x7644cf86b10e52) (w 0x2cc43e981dd03b6 0x24ee49d81d50f9e 0x1842598cb370ac1 0x267c1c08d65936e)))) (q (q (q (w 0x1f3c0ed81d90bc2 0x35d649d87f303aa 0x17626bcc44707dd 0x31f43f94d7b8c3a) (w 0x15fc5874c7d9276 0x2c3e2fe85f90656 0x2c3450ec0b51439 0x6cc3d483611996)) (q (w 0x2c3c3ac88ff0a6e 0x18e43f287c703f2 0x1e343ee84f118fa 0x1f4c0eb84cb098e) (w 0x24ec3f985e11aea 0x2c3c63e85da961f 0x3c43d44c7d8b92 0x1fcc27384f917f6))) (q (q (w 0x14543074d759276 0x158e6b185629afb 0x178463e87dd1aea 0x2c3c2ed893b0fe6) (w 0x1c8c1bb4b0f8b92 0x31f438b854698fb 0xe043084c7d8b02 0x15a463e87e49ac7)) (q (w 0x1fcc0ee81d70f8e 0x31f658787e11276 0x1c8c58783770fc1 0x7742c085470e2e) (w 0x35d649d87f303ae 0x35fe2f0851d0c1d 0x122c05a83d518ed 0x17843a14c77891a))))))))) (q (q (q (q (q (q (q (q (w 0x13c42378c770dd6 0x2c3c3f081dd03b6 0x7e449d87f318fa 0x34da49dcd750fca) (w 0x1ac263bcaa50b72 0x76c0ec82fb1a42 0x1f3c58787e1020e 0x1f7463b878d03aa)) (q (w 0x1f9463e81f91276 0x14da0eac7c71aea 0x13c4461493b89f2 0x2c3e0d987a89187) (w 0x31f63f285811701 0x26e2684c1cb1a11 0x6bc0a14d2186a6 0x7560ea87ee835f))) (q (q (w 0x39417083490f51 0x1f2c0eb81db016a 0x1ac0a74d7583aa 0x360e60b852c9b03) (w 0x14746c185f71931 0x1f2c4ad81d705b6 0x31f22fbc1db03aa 0x17842fb4c7d8ad2)) (q (w 0x17dc39283768bef 0x113413c859486ef 0x17de277853684f3 0x1e326c2c51d0a59) (w 0x76c53e82df0ede 0x361e0ea87cb03ae 0x282a6c4cd5f0d3d 0x1f3c3c6851d07f2)))) (q (q (q (w 0x175c2ee85cb099a 0x1f740ea87cb03b2 0x1fcc30c8a0b93f6 0x16f42524d8b86ee) (w 0x36363d4850b19aa 0x1ab231fcd8b0c7d 0x76c0ec899f11ea 0x23d60ea87cb03ae)) (q (w 0x1dbc47a8d3b0f9d 0x1f74505863f0f1a 0x18fe6c587d313f6 0xcac2bf83d51b19) (w 0x2e042a480b50182 0x18f444e82df05b6 0x1f94595872d0e4a 0x75c0ed81d90ad2))) (q (q (w 0x1f740ea87cb03ba 0x18fc1bb87f313f6 0xf5466e8d3286ef 0xb7c2a480b50ede) (w 0x1cb4392863d113a 0x1f943c68b2b099a 0x76c0ec856906ee 0x7543e581dd03ae)) (q (w 0x1f1c4fd87dd0c7e 0x18fe28e853086ef 0x1fba3b7c2cb14d5 0x9bc2ca437786ee) (w 0xf5405a84a28f9f 0xddc54a87e091eb 0x142c587853693f7 0x1fcc1ea849f09ce))))) (q (q (q (q (w 0x227447f8c7d0a92 0x1f942b087250e56 0x7643e389fb0ad2 0x131c23c81dd03ae) (w 0x15224fdc3770fc2 0x18f444e82e111ea 0xcec2b0872d0e4a 0x15a430c87e50fa6)) (q (w 0x75c0ed81d91876 0x1ea40ea87cb03ba 0x1f8426384791a0a 0x1f1c4fd878d06ee) (w 0x7646b9869e83af 0x139c2b141d983ba 0x17840ec8d750942 0x131c23c81d70fe6))) (q (q (w 0x27ec3c683770fc2 0x17244fd878d154a 0x18da0ebc3770fc2 0x361c3ee41db89e2) (w 0x1f2a0eec1d903ae 0x75c3ee81d514fa 0x30ec3f041d583b2 0x7543c681dd06ee)) (q (w 0x75e038815883ab 0xfba0eac1d50fdd 0x2b4c30741d98072 0xdde2268d1283bb) (w 0x3522226c47919c1 0x1734653456381d6 0x1ea62e687e88f1b 0x352a3e3c3611a4d)))) (q (q (q (w 0x13ec61647cb8ae2 0x1f760078c648fa7 0x1cba3edc0eb0fb5 0x6e44fe472f8ae2) (w 0x1f960d9884e8fc3 0x2fe23f4c29f11bd 0x107c23447ef8366 0xb2469e446988d6)) (q (w 0x2623e800888d7 0x2b5a3f9c51d1899 0x13bc20e484f815a 0x2fc5b948df89d2) (w 0x16f466948f583aa 0x142c304860d1752 0x30a24fdc0f106de 0x18342de84a50072))) (q (q (w 0x3c41b789511752 0x4b441249fd8a16 0x183413c818a9417 0x279e4f3889694fb) (w 0xc4c5f44ad78212 0x1adc2fc889504ce 0x1be437f88b10ece 0x42c316888d03aa)) (q (w 0x2b5c4f381d50796 0x1d3c2fe83df08de 0x11bc46d846f1abe 0x279e0f582de91b7) (w 0x351a56bc4470c19 0x12c2587c8ad1152 0x12c61fc84770202 0x2dce16f8cdb0a91)))))) (q (q (q (q (q (w 0x2b325c0c5690461 0x16a42d785fd1436 0x275e4eb856097d3 0x15441f84bf98502) (w 0x16044f94c2d8072 0x1d1403583d0989b 0x1d160ef85c5005e 0x14ec632c3f90abd)) (q (w 0x2ed643e8bb498fb 0x12ba020c0410419 0x84c11a4ca78202 0x1c07d4cd380d6) (w 0x70c0b440fb801e 0x3420b4c1a90356 0x3460ea86210c9e 0x54a327c0e718b5))) (q (q (w 0x334262dc11501ae 0x24ba66dc0eb00e2 0x1e1a66ec3bf110a 0x186c66e4ce1836e) (w 0x234266ec3630016 0xb1c66e4d13910a 0xbc41af87d11a26 0xea66ec00b03ee)) (q (w 0x72c66e437786ee 0x336e0758cdb099a 0x10b41e685130949 0x15ac11a4cdd8842) (w 0x17141648cdd00aa 0xd841b182ed03c6 0x349e1f884a49a27 0xd8c08b811119b9)))) (q (q (q (w 0x51c68981df06c2 0x34f60758cdb099a 0x34f423e811707a1 0x336c0758d1303be) (w 0x33720a3c147099a 0xbb40f185c5022e 0x3ac0a3846b03f2 0x51e1b0836319b6)) (q (w 0x171466e806b12f5 0x11ac0fc82ed03c6 0xd841b18cdb01d6 0x3ac4bd4d13828e) (w 0x1d1466e4147828e 0x21fa3a2c1df01d6 0x1f0a4bdc88b189a 0xd8c195897b19c2))) (q (q (w 0xd843e1497b86c2 0x34f427c888a9a7b 0x344c0a3807312f6 0x34220a3c4cd06c6) (w 0x7c4601824f054e 0x25ee075814705e2 0x300c4bd888504a9 0xbc40f882eb058e)) (q (w 0x51e26680eb028e 0x33424bdc211045d 0x34043a24d138456 0xd841b18cdb046e) (w 0x8a40ac474583f2 0x243a242298762 0x3ac0a3822903f2 0x24bc4bd82548453))))) (q (q (q (q (w 0x2f0c66e842f00d6 0xd840f185c50592 0xbb41af836306a6 0x51c66d80eb05e2) (w 0x3ac10f8cd08763 0x310210fc3b1028e 0x72c63947458b02 0x171416484a3079a)) (q (w 0x51c66d80eb05d6 0x8a24bdc3b103be 0xec410f897b1a26 0x26720a3c0eb028e) (w 0x1cf210fc2b9067a 0x1e14009800d002e 0x42408580d08453 0x9fc2d043b1820e))) (q (q (w 0x1cbe12f872e92f7 0x35624cec59b0b42 0x6140c3829304ea 0x43213ac1a5050e) (w 0xa4e17c82f7008a 0x1dee06f877b0011 0x3346025804f0979 0x24fa567cacf0c29)) (q (w 0x15242a384370b0a 0xaec451443783aa 0x17062e084a499b7 0x12310c1d50c41) (w 0x754312400583aa 0x212e0ea884a8c4b 0x189a318c1d50c61 0x754316462783aa)))) (q (q (q (w 0x1a360ea868c8c5b 0x1a22347c1d50d1d 0x754315468983aa 0x19360ea864c8c57) (w 0x2e42120c1d50481 0x75418b4b9183aa 0x2d4e0ea8b52862f 0x2d9a49fc1d5127d)) (q (w 0x7545d34b6783aa 0x2af60ea8abc974f 0x3532617c1d5185d 0x7543544cdd83aa) (w 0x1aa619e89f083ab 0x21da680c5691a5d 0x1e72689c7a50992 0x344e68984c7099a))) (q (q (w 0x34f60358213046d 0x351e43284cb0f35 0x352606a80e110bd 0x1a32343c6870e05) (w 0x19dc0f747038c5a 0x351e6898d469a97 0x8ba6a6c0c91401 0x81c5924d5980e6)) (q (w 0x1da436583a49ae7 0x190631086409aeb 0x361e0e7807302ad 0x83634486810419) (w 0x342340c06b02ad 0x29402385b105aa 0x225c013816d0a82 0x122c2fe85f9095a))))))) (q (q (q (q (q (q (w 0x23bc45889ab091a 0x354c6bf87610ec6 0x147423783cb0bc2 0x5b6318841c81a3) (w 0xb5628685051aad 0x2762256c1b91605 0x150610483871aca 0x1ee2222c44515ad)) (q (w 0x15124ecc0c90182 0x48455a4ad795d6 0x2bae20284bc956b 0xb6c16e80251169) (w 0x90c12683729607 0x146c28b86de9acb 0xc2410789ea9b17 0x33324f5c5cb060a))) (q (q (w 0xf5c0b64ccd8676 0x15540ec85569b1b 0x7662bd8577084a 0x2c2a6c7c55d10f9) (w 0x31cc1758bb30b8a 0x38c3d14b0b81d6 0x15dc2be86069b23 0x178428e88da9b27)) (q (w 0x1b5e36b887491b7 0x36560ab80ad02b1 0x1fce43a846f0fe5 0x365e26684cb10d6) (w 0xf542494d9986f2 0x2a540ec4d9b8aba 0x33d423c8d249b3b 0x2fac2b24d9f8b92)))) (q (q (q (w 0x36862c4893e97d7 0x368e2d089e10e7d 0x364a6d2c3f311a9 0x323c1844da78c32) (w 0x2b746c94c8f860e 0x144256ec24f1112 0x14746d14da986d2 0x15f42bb860509ce)) (q (w 0x14426d1cc3b10ea 0x368a6d5c42f084a 0x222444286190532 0x36ac51b86d69b47) (w 0xda46d18d5700c6 0x221430c8da70c0a 0x15dc2be82991112 0x10bc21582b30452))) (q (q (w 0x24fa114c809084a 0x151c130831309aa 0x2bec63582830bf2 0x14ec5778581184e) (w 0x1b5e2f088570ade 0x21d4577c3f90811 0x15a42aa8d9d07aa 0x2ed2613c57b0aee)) (q (w 0x26bc3088c270dae 0x22744588723118a 0x168439b87350e72 0x10bc215842511b2) (w 0x8a414c88850bc2 0x41c58742299012 0x2c3e08384b28daf 0x33564448cd50f81))))) (q (q (q (q (w 0x368e2bb857d0c09 0x53a2d8c4770b61 0x1440b44da781c2 0x2bca0b4c00f00aa) (w 0x4840ab4af380aa 0x122c01383b09b57 0xf541ee8d8e804f 0x41c3d143b18aee)) (q (w 0xa640d681c9123a 0x24726c7c2291086 0x247628e81bf020e 0x36b63e0836f1111) (w 0x21d423c84c91979 0x14540df851d0f46 0x21f448a8556997b 0x15ec2bb8253049e))) (q (q (w 0x36466c887c0922b 0x31926d7c979097d 0xcf466a4db18b4a 0x15dc2be832b0676) (w 0x36ce01281ec99ab 0xc126dac11b029d 0x1cec2d04db78242 0xea46ddc6c71b73)) (q (w 0xe0414c81bf1b7b 0x1fca6dfc2291086 0x36fc3d147f38996 0x8a442183810fe6) (w 0x1742084dbf90d6 0x26bc2a481e7046a 0x14ec36186c5113a 0x370e09683049b83)))) (q (q (q (w 0xf746e083a906f2 0xa642688d9d10fa 0x22146df883110d6 0x8a442181bf0262) (w 0xcb419c868e9b83 0x1fcc1bc8d5a9b8b 0x36fc4188dc10f46 0x1bda3f9c88510d6)) (q (w 0x3f440f84b319aa 0xa641838305058a 0x223237bc2291086 0x1b0445488c51136) (w 0x172c37b83790752 0xfe40df891d1062 0x133443a87a30a3a 0x210c14c87f3098e))) (q (q (w 0xe8a37bc8850452 0x247443a47f39206 0x210c14c85db0b92 0x368c44449038452) (w 0x34bc4818830923b 0x1afa481c8850dee 0x31a40ac8d95006a 0x21d411a851d1b1e)) (q (w 0xad441885c900e6 0x93c1248d2f0bb6 0x221448187a30452 0x13c451242498dee) (w 0x1bde6778d24856b 0x240e27384f11239 0xea2124c2491011 0x6e46c8491d837e)))))) (q (q (q (q (q (w 0x31a44d286be9a4b 0x4446724d8f9b2a 0x285c4354d9181aa 0x184465e852b0b4e) (w 0x1b2c47788c50752 0x2b3c3a087370e6a 0x15a443e82990b42 0x92440482291086)) (q (w 0x370c4184cbd8b92 0x32f46d1c3790702 0x168265ec2291086 0x31943918dbf8e6a) (w 0x15a443e853b0532 0x12f2124c2491012 0x21d26e0c4cb0236 0xba2124c249197a))) (q (q (w 0x313c0a84cbd8b72 0x9244424dc38982 0x30fe1bc8c3e8493 0x55c57981210435) (w 0x13411182189b8f 0x85c02c878c8447 0x16467c42178432 0x89410e85568f1b)) (q (w 0x33e6124857b0aee 0x1f026e4c0590809 0x6fc0dc87a3125a 0x88c1148843035a) (w 0x18a2496c24f0492 0x12d43e0892d09e6 0x21ac35f848501da 0x171c05a8497015e)))) (q (q (q (w 0x172c69782c51396 0x10bc127857d0436 0x2454442821d0af6 0x5a2057c249044a) (w 0x3dc1c08b650a2a 0x94c127836f072e 0x3c1148843085e 0x2bc1098831000e)) (q (w 0x5a61248487016a 0x210c0b48a911111 0x2bc10988310452 0x36b20b4c32b0492) (w 0x5a60b484f309e2 0x21d43d181071505 0x5a44358a9518ee 0x221411488430532))) (q (q (w 0x84c418821d044a 0xcac05a8249015e 0x12160df8d2482d3 0x5a6114884302d2) (w 0x20c410382991249 0x210c24280af0426 0x5a417482b70452 0x210c1c08249043a)) (q (w 0x2bc10988310452 0x6fc53041698492 0x81c11488430532 0xadc05782131062) (w 0x92410e816905da 0x2cac698872c890b 0x53c43a81ad092f 0x176c24287a30996))))) (q (q (q (q (w 0xbc4176832b0b72 0x2454057805502d2 0x81c11488430532 0x894442824f0446) (w 0x274a057c249043a 0x5a611488430532 0x81c36088ad133d 0xae411488430492)) (q (w 0x3122242c0af103e 0x2bcc2e884cd0996 0xb442428169035a 0x15f4179821b001e) (w 0x15ec2178253049e 0x5a60578249110a 0xfe45958a570e55 0x81c67c887d07ba))) (q (q (w 0x20c42e58aa510d6 0x2214124822502d2 0x132c6e3425390ea 0x93c11181ad04a6) (w 0x34ba127c249110a 0x20c412482250996 0xeaa129c88502d2 0x2274247854905ae)) (q (w 0x1cb439286cb11de 0x21f41ee8b2b0a76 0x94c43a846f19f2 0x172c552886b049e) (w 0x210c14c81691062 0x89444282070452 0x5a6057881f0492 0x122c37588a91399)))) (q (q (q (w 0x240c23783f90762 0x1334265886b10ea 0x89444281690bba 0x25a20b4c249043a) (w 0x2bc127c81f0192 0x87454a886b0762 0x22140df8249044a 0x5a43d182291086)) (q (w 0x25f439b85a084a7 0x13c4444860b0656 0x15dc2be825309ce 0x2bc40f80c90532) (w 0x21ac1d881690f46 0x924112821d152a 0x1c2c31f421d910a 0x210c0df848d11de))) (q (q (w 0x2bc40f80c90452 0x21d423781690f46 0x30841d54253843a 0x13c4444860b0656) (w 0x15dc2be825309ce 0x21f412482070532 0x8a442181bf19f2 0x125a129c1690f46)) (q (w 0x6fc129886b19aa 0x1e8c12482070532 0x207c114884302d2 0x21d467c887d015e) (w 0x131c10b40af843a 0x2be057880882d3 0xfe41df81ad150d 0x21d46cc890308de)))))))) (q (q (q (q (q (q (q (w 0x2bc26684cb10d6 0x6cc09e40af8bba 0xfe40838ac50cbe 0x1f042e480c110ea) (w 0x364c1b4881f0bae 0x323210bc88915ba 0x41c6bf87631356 0x175c2e488750a3a)) (q (w 0x2bc3d18217043b 0x85e6cb85dc815f 0x17244fa851d10e9 0x18142eb832b09ce) (w 0x6fc2bb857d1b26 0x210c1c082170f46 0x8744444229815e 0xe0410b87a30452))) (q (q (w 0x20c2057c0af1086 0x2f0a057c0af1686 0x13342db85b9114e 0x279210bcaa501d6) (w 0x3443b0887d11de 0x15ec2bb846f1afe 0x2bc30c888909e2 0x269461383f081a3)) (q (w 0x3942518809084a 0x207c4ca87c103a2 0x2a9426682170b6e 0x1d8c43588b1135e) (w 0x21d46bf80d10ec2 0x1864444842f1552 0x12ca068c7a3015e 0x1d9c47f83f91aa2)))) (q (q (q (w 0x35fc3b189ab135e 0x34428e86191112 0x327c43e40d1815e 0x21ac27885e11b3a) (w 0x2bc30c8889152a 0xbaa068c0d110ea 0x335440f821781d6 0x6e436583a50656)) (q (w 0x341430a87c10ed2 0x20c42db85b90702 0x210c2668d3b154a 0x2aa443a851d01a2) (w 0x21f44558a4c843b 0x11bc0ec83f9111a 0x2aa443a851d10d6 0x1c8c63241d9843a))) (q (q (w 0x35a438485a5043b 0x92628e82298a6a 0x331445e874b0c29 0x94e28e81070702) (w 0x210c0ec8d610f45 0x2f9429b42d781a2 0x15f41b7860b09ce 0x24fa1d8c3dd0aee)) (q (w 0xdf41c18485853e 0x1c2c1d283ab184a 0xcac4be86c30daa 0x139c277860b09d2) (w 0xec440f80c912d2 0x21f41ee87e50f82 0x21d454a886b1b3a 0x15dc2b7857d05ae))))) (q (q (q (q (w 0x7643d181bf10ae 0x2bc30e80d11086 0x29458140af81a2 0x82c15c82dd05f2) (w 0xcf437d8a0d15f6 0x1da431e86b50bc2 0xe0448987611162 0x21ac69987a281a3)) (q (w 0x157a0ecc0cd0182 0xadc16e869f0e46 0x125443a85c707f2 0x10942be8511146e) (w 0x1f040ec857b085e 0x207c195853b0bb2 0x18146c9836906c6 0x76630c857d0aee))) (q (q (w 0x21f416bc5691011 0x76605781d9092b 0xfe446a89e10e55 0x181424bc4e70a3a) (w 0x172443a857d0aee 0x2ba0ecc61903b2 0x76443e42d785ae 0x1c742a241d985ae)) (q (w 0x15ee1f8849e85af 0x147431fc5811931 0x240c3a246bf8bc2 0x1afc43a84c710d6) (w 0x20c60ec88890bb2 0x13c428a8d9f10d5 0x178421587451932 0x174c35f88750b02)))) (q (q (q (w 0x76444480af1062 0x172435f88749063 0x12540ec88891062 0x16ac63241d9815e) (w 0x1d8c4d58727111a 0x86224ac51d1afe 0x311430846bf8f1a 0x6fc12748318bc2)) (q (w 0x14443d183dd06de 0x21d451b8c3b10d6 0x364c30284e7092e 0x15dc21784250afa) (w 0x15a443e81d91086 0xe6c308424f815e 0x1cd43b28afb0b3a 0x1c9439187291162))) (q (q (w 0x2b02212c5e10b02 0x368c435891307ba 0x2c9443a8207146e 0x22242c0842518fa) (w 0x14ec0ec8843049e 0x93e057856910fa 0x10be2a28a550811 0x1e143e080731b1d)) (q (w 0x6fc0e081b90f46 0x81c6d14497835a 0x1c8c4628b250c2a 0x1023c2c5350e12) (w 0x50c59283810706 0x1b0c3308725074a 0x182c341832b12fa 0x3244b484e711be)))))) (q (q (q (q (q (w 0x1f943e083b1103e 0x215c2bb856f0afa 0x92443a87850a3e 0x2b7c52643b187ba) (w 0x46c25e83f311aa 0x367c43583b10f46 0x21f421587850a2a 0x125c12488750ad2)) (q (w 0x93c0ec88430ba6 0x244a127c0af1012 0x21d41038da3192e 0x16042128c7d164a) (w 0x15a443e824f1112 0x76442180af1012 0x7660728152815f 0x93e2c28583127d))) (q (q (w 0x1d2a1d8ca810755 0x2464212c8bb117a 0x183a215c381020e 0x1c9c6324497935a) (w 0x183c24b87630b56 0xf5457f449787f2 0x15de6dd83aa8adf 0x14c202457d837e)) (q (w 0x1d2e1ee848e80a7 0x18455e47858192 0x1f0655e86888f47 0x4f2404c51d161d) (w 0x30d42a2481f81fe 0x2e40b648438a92 0x21ae15d82da90af 0x21d606483dd12f9)))) (q (q (q (w 0x11f416681231541 0xf645d5853690fb 0x229e1be8bc09113 0x22ae08081050c61) (w 0x22ee2f283350bf5 0x166a481c29f0745 0x14d248ac5a104be 0x6fc6a24919837e)) (q (w 0x1bb627c86ec924b 0x1022496c0a702b9 0xdf4346499f88a2 0x2be430849ad8706) (w 0x279601884a693c3 0x15924aac06712a9 0x283618289f5840e 0x158252ac0330315))) (q (q (w 0x2a0e3078a818b4a 0x189a543c0711b4d 0xdec344410b8216 0x2b0614185609543) (w 0x1614980050cb1 0x7622d1c2670b45 0xf7451941d983a2 0x23b61ee88ec8cb3)) (q (w 0x28ce66685af13dd 0x28ca56ec04f0989 0x189a519c63d11de 0x2bc4424adf819e) (w 0x22161a18b1c815f 0x183a579c3631a9d 0x68257fc60b0bbe 0x90435d4b0f82c2))))) (q (q (q (q (w 0x18b41614241869e 0xce40f482e28587 0x258e07189628d77 0x18520b6c3f502d9) (w 0x237a595ca831652 0x78412a4b658c62 0xc241858389071a 0x15cc3a14bab815e)) (q (w 0x21402d4be58aea 0x309621d858c9843 0xc1a435c33510d5 0x5ba613c1e303c2) (w 0x424160407580ea 0x956057825482df 0x277a160c0af11a1 0x2bc50948d1815e))) (q (q (w 0xd76057835c93bf 0x26fa1acc0af06b1 0x2bc52049bf815e 0x29060578ae09427) (w 0x2c124acc0af12b1 0x2bc3a44ae1815e 0x270e05789c28e93 0x254a006c0af0019)) (q (w 0x2bc53b4953815e 0x4e057801294ef 0x2fc200bc0af002d 0x2bc60e4b05815e) (w 0x2b1e0578ac697e3 0x32d260ec0af1939 0x2bc6484c35815e 0x24be057892e988b)))) (q (q (q (w 0x9d25ecc0af17b1 0x2bc6844275815e 0x2be05789ea9893 0x1a324f5c1290609) (w 0x71c3b64c6586fe 0x1b825b5cb6b039a 0xefa63bc00d002e 0x7d411c4c7d925e)) (q (w 0xeec1c4892e9923 0x24bc40a4c9d8782 0x205664e83570e92 0x45c04683250351) (w 0x327619e85fe864b 0x122a64fc5a905b5 0xce43464cb587ae 0xd0c3d64cd5865a))) (q (q (w 0x327e64f85fc99f3 0x34260f181df05d9 0x1e4a2a4c53b0a91 0x286650c878b019a) (w 0x182c03c807b0b29 0x7243b64d258316 0x70c3d64d318386 0xd7415480969a77)) (q (w 0x1dc0c2818b0322 0x353e04380969a8b 0x9524a6c11d1299 0x61c03c8d5182c2) (w 0x28aa6c7c35d0316 0xe4c12a4d9383f2 0x7e46924d97872a 0xdbc17582f10b7e))))))) (q (q (q (q (q (q (w 0xd9615683649a4b 0x626ccc1bd0ef1 0x367600680170026 0x9d26d1c1c10a69) (w 0x3b43894dad82be 0x31da6e3c78b01b6 0xce445a4c778026 0xe2412a4dcb8052)) (q (w 0x2042df89308713 0x62c1758d2503e2 0x27aa040c89305e2 0x4446d649318426) (w 0x53c107822293d7 0xe3c08c8d5b076e 0x349615682c08447 0xe2266fccdf0782))) (q (q (w 0xf7c6c64389871a 0x2ec06386309b1b 0x36361e28d8c9b5b 0x9524f5c01513d5) (w 0x2832510cd971442 0x9840f74a0d86f2 0x15cc10385609b9b 0x37461538a409b9f)) (q (w 0x374e094812310bd 0x37563e180c30f49 0x176a56bc58115ad 0xddc2ae4dd78ad2) (w 0x376652285a086ef 0x2aca475c8eb11a9 0x284a50dca171436 0x35dc65e409d813a)))) (q (q (q (w 0xd0c5724d7783e2 0x2b4c2b24ae58bc2 0x303c3ea4ddb9226 0x276162809c981f) (w 0x35fa6eec61d1685 0x29ca6bfc6eb118a 0x130c57d4ddf83ea 0x2bee03187868987)) (q (w 0x14da6f0c28f0351 0x23e450b4de38382 0x379e035885e9bcb 0x379627981b91bc9) (w 0x225e28e8cc5112d 0x1c2c2964de9820e 0x37b624688ef1bd7 0x2c025bfc06916fd))) (q (q (w 0x164412a4b0186de 0x37c614681a89bdf 0x1232539ca7304a9 0x2c3453948f991f2) (w 0x8e414589c31372 0x74c1db49b9846a 0x1bc42d282d694e7 0xb5e2c08a171436)) (q (w 0xb5a46dc4f111b5 0x286e1ee84f108de 0x37ce038806b0dd1 0x244a6fac1110dc5) (w 0xbc26fbc74f118a 0x1d026fcc0e306b2 0x23c450b4dfb8d96 0x37f639a8d1891e3))))) (q (q (q (q (w 0x25ce0fc89731371 0x280a4dcc581085d 0x9642ce48e191c2 0x155c01b8d789bff) (w 0x16e417680378ab2 0x310c5e04d798b6a 0x952621c5e9057e 0xbac17882c703e2)) (q (w 0x2dfa701c3591c03 0xffc4ae4b7f855e 0x8242b043ff8a36 0x36862c38da09c0b) (w 0x8e4703c28b0435 0xfe44e64e09846a 0x1d9c6d8860e939b 0x273437e86ff0e52))) (q (q (w 0xda440849cd8a3a 0xf7416b4db18f5e 0xa8c534814085af 0xa6c1d44e0b80c6) (w 0x2f765ee81409c1b 0x382a707c3ef137d 0x35e42eb4e0b8376 0xb02708c56903f2)) (q (w 0x384e30383bb0b22 0x4fa70ac29b0b39 0x2cec1194e1780be 0x22f416e4b3b83ea) (w 0x386e47387389c33 0x1562057cd97015d 0x1b545264e1d8b6a 0x328e6518b249c3f)))) (q (q (q (w 0x2a1a710c1e71955 0x33743084a878386 0xe3c1b280ae9c47 0x28ee1958a3a86cb) (w 0x13c42378d7f0919 0x22342d28c949aff 0xd92446c49707f2 0x231c67e4365838e)) (q (w 0xa8c1d84c9593e2 0x188a712c1bb00c6 0x58c0c2462389ce 0x38a626885d89c4f) (w 0x1772715c5690bad 0x10040b64e2d8ad2 0x10062dd8dde82db 0x38be0e082a30751))) (q (q (w 0xb7416f833903dd 0xabc15482549c63 0xb746e58a5c9c67 0xdec6324dcb8192) (w 0xd5c1608c7c98cb 0x31f60e58cdf06ce 0xc4c71ac2610481 0xa8c6ec8da29c6f)) (q (w 0x166c52285349c73 0x277c69283ba9c77 0xa344a94d25838e 0x23c6478852c9c7b) (w 0x38fe30c83631375 0x2a0a045c08b04a9 0x2292541c723118a 0x19dc720c9351b9a)))))) (q (q (q (q (q (w 0x391652982e29c87 0x32aa723c76f04a9 0x4640ab4af795ee 0x37be2f68dee9957) (w 0x182c2c88d971c8d 0x163c28686049c8f 0x392e34589ac9c93 0x1832726c2bb127d)) (q (w 0x37be1ae86091bde 0x18321b9c31b06e5 0x393e1ae82550b26 0x2b0a0adc4d902b5) (w 0x39466cb82550596 0x3352729cdfb0745 0x3845334e558536 0xe043f982dc94cf))) (q (q (w 0x132455a47f38572 0x35b61628d6c956b 0x367a1e4c3c91095 0x17346d7484b898e) (w 0x36be6848e029b3f 0x2342700cc031c01 0x13f45f44d099a12 0xc96007832497d3)) (q (w 0x368266fc1cb19bd 0x15c41274da18ae2 0x5b61e3816c849f 0x2fe213ac1c304e9) (w 0xdbc04043c78412 0x2fe61c28c428103 0x10da621c00b1a89 0xdbc4a24437972a)))) (q (q (q (w 0x33040038c28972b 0x182c2e284a50aa6 0xbc428582eb0b7e 0x27f22a9c36f01e2) (w 0x7145bf49fb93f6 0xc96214832493fb 0x27aa111c1cb0445 0xd7472349eb81aa)) (q (w 0x310e0e28c4296ff 0x2cc43b485ad1459 0xb1456145ad8c2a 0x17b46ef8254945b) (w 0x50a660cb7f0b76 0xf026a2c1bb00c6 0x28823e7c6070f9e 0x4f258dcd971636))) (q (q (w 0x1aac32f4ddf8362 0x380e0b181a48d57 0x1e2a723c0c30f59 0x1eaa72bc1b9037e) (w 0x38ba72cc78f0186 0x54272dc1c10c76 0x391c3c84e5d80da 0x37c66f889dc9c8f)) (q (w 0x10ba72fc2cb1c65 0xa6c3474e6187ba 0x270c7004e63853e 0x16d42e183089c03) (w 0x399e1c087f89ccb 0x752734c0fd1a2d 0x39ae35d82e303d6 0x39b6280850718ed))))) (q (q (q (q (w 0x255a6eccdd90a69 0x4f24abc0dd08fa 0xd42534e6f861a 0xef415589529ce3) (w 0x78c0f0830a877b 0xe9472a83a89ce7 0x62a73ac9ad1cab 0x6a273bc07701de)) (q (w 0x115c04f4e798112 0xf0273dc0890352 0x95271ec3bb1c7a 0x141c6ce4e7d851a) (w 0x26b273fc50b0a02 0x1bc6214e81853e 0xcbc19f868c9887 0xe9474083aa9d07))) (q (q (w 0xccc1a2868c9d03 0x3a0411d8cd49d0b 0x1a4610423b9cea 0x3a0615d82dc9ceb) (w 0xeaa743c0dd152d 0x3a2619c82e304b2 0x115c14b8d51034d 0xa7c3f9445988b2)) (q (w 0x5c1e647f38672 0xfb41f484310026 0x5c1e884a49aa3 0x10c4009800d160a) (w 0x17c1fd88a08863 0x41c6ae43fb820a 0x33144db8982960b 0x260e28e83811a2e)))) (q (q (q (w 0x26601980310131 0x1dca6c7c1c51b1d 0xfcc73a4e8b8546 0x379e0388de69d1b) (w 0x3a3e280847b093d 0x197c4ad88a91c31 0xc1a70cc13d0cc2 0x6a2748c5b70b8a)) (q (w 0x21c73d81a109c6 0x3916722814289c7 0x157254eca9d081d 0x2b2471f4e938932) (w 0xba271fc3630bb2 0x3a560ef81e306c6 0x3d2381c2bf0e05 0x13342ee4e97815a))) (q (q (w 0x17ac2a68e8e9d33 0x17ae27b85368a9b 0x22da18fc31f0341 0x2bcc6d848b78366) (w 0x125c2d3888c95e7 0x223660187cc892f 0xeac1d2829f18c9 0x1a1e34384fe9807)) (q (w 0x8ba6d8c067029d 0xdfc7064e8f8566 0x1a2c74dcc031d06 0x2e765ce8e6a9d3b) (w 0x1ec43b6811919c9 0x7846ac873c9cd7 0x54005801103be 0x426084810a9ab3)))))))))) (q (q (q (q (q (q (w 0x300a085c5710b35 0x8c1f34e839d06 0x300a74fc40f0812 0x3a72750c68b19aa) (w 0x2e43184ea38bd6 0xb041db4ea5818a 0x2f7e0308bde9d4f 0x3a0a23bc477194d)) (q (w 0x329e0d88ddf11ea 0x29fa754c16d1589 0x2a2c3164a7f8566 0x3a543ea48f591ea) (w 0x3a5628e84969517 0x14d4755c21d0e11 0x6e40e0876c9d5b 0x17a41c286129d5f))) (q (q (w 0x3ac61ec893e8c27 0xc12605c3dd1815 0x12d44bc4eb39b92 0x2c860798b20896b) (w 0x15d43088dcf164d 0xde428a8614964f 0x2c9a75ac3051b3e 0x42c39a8723118a)) (q (w 0x201a593c82f0242 0x4bc3684eb79b26 0x13cc4344eb9824e 0xde409683089d77) (w 0x3af62e685750c22 0x2c8c185856902d1 0x5a616285cd152a 0x1fac59189c31d6d)))) (q (q (q (w 0x214a75bc12d0b9a 0x27b443487bf07ba 0xb1407e8eb90fa2 0x2c945698ebc8fa3) (w 0x1f44429c30b040e 0x173475b887b100e 0x1f463d08873058a 0x21ec09685cd10a5)) (q (w 0x28fa429c2c510e6 0x21a405a88c509e2 0x15c40b488d11d7a 0x220c16285cd0fd6) (w 0x1f444438853025a 0x1c9c6e7416990e6 0xc2c1bc86110ec6 0x1f462e685750612))) (q (q (w 0x1314429c5151ad1 0x15d40df87d10b8a 0x3aec60c47d18b9a 0x13142608515098e) (w 0x25bc3df85c50366 0x4b43e8884106ca 0x201c2e685750fd6 0x81c2b347d19106)) (q (w 0x2104391838f060a 0x15c415a84f1147e 0x159e06483f30ae6 0x2672468c9a90919) (w 0x292c38789ed8e76 0x106c20a84190a6e 0x15a4660441590aa 0x15cc2b88e608833))))) (q (q (q (q (w 0x10666b784188837 0x1efc20d887b100e 0x221c20a84e709e6 0x4b422688690ace) (w 0xfcc40e87eb0a2a 0x14d4522810a882b 0x11540154415882a 0x37243688a7708be)) (q (w 0xc1416682cb00b2 0x2104096838f12de 0x6b40de81bf0f06 0x17343f587d1082a) (w 0x32409e44159106 0x1e840b484148837 0x5a64178873164e 0x365c1628d770615))) (q (q (w 0x3ee4a6821301f6 0x6e41518dbb074d 0x149c20244158676 0x1c8c6fe45678982) (w 0x724592883b0efa 0x89c57e886711a6 0xb3469786e50ad2 0x356c184894d040e)) (q (w 0x10522b9c1190b96 0x234c41d857306f2 0x205c3dc81c90efa 0x70c0aa80fb0ac6) (w 0x3ee3ef81191956 0xb3418582271a5d 0x3ec038806b0dca 0x328a07dc5cb0232)))) (q (q (q (w 0x176a113c3870412 0xa3c576422d845a 0x158e6fd859e882b 0xe5a2b9c03f0285) (w 0x7942e3459f852a 0x153c10247d183c6 0xee2417c237045e 0xbfe16582ff125e)) (q (w 0x227442ac3dd1749 0x2734401496f8daa 0x291609684c4947f 0x21da51fca3f1001) (w 0x147c30a4aed939a 0x50c0118492964f 0x23bc38a8669018e 0x7c09e4ca38e16))) (q (q (w 0x2e6c3444cab8282 0xfc5c84cc19966 0x30de61b813d0286 0x241a6adc61f0c19) (w 0xd5c1944907871e 0x171467443298bda 0x8045898a8e9aef 0x36ee275841c951f)) (q (w 0x123401f80230791 0x373e09e81430926 0x37ee1e783d10975 0x13e43728bbb0031) (w 0x16325ddc4e709e2 0xbaa2c6c68f0e62 0xb4c19583431252 0x39865f086c09253)))))) (q (q (q (q (q (w 0x368207dc0fb1001 0x351a75bc5e50bc6 0x3ee09880fb1d2a 0xeea4aec3f912b9) (w 0xc44e04eb99482 0x24bc690856a9383 0x1f3275dc22f046a 0x2d472c80c91b5e)) (q (w 0x3562125c1310496 0x1c1a6acc2990546 0x44005801515a2 0x36be2b486e095a3) (w 0x3966008800b002a 0x1cd425e87231b49 0x2b3c2d085151192 0x1b8c254856d1ab2))) (q (q (w 0x3964008800b002a 0xe0426585c90bb6 0x2c00a86e715a2 0x3a543f14ad18022) (w 0x1e3c3f88ad11ab3 0x369621a840895a3 0x1272cc3f70811 0x1615c80bd019e)) (q (w 0x189a56fc0bd15bd 0x3af605e80cf07fa 0x3afe10583fd0ac9 0x217a760c4730919) (w 0x25bc2084ec38996 0x2e0437183dd0b02 0x77c008800b002a 0x8b40ab496f83c2)))) (q (q (q (w 0x1e3c3f885c90996 0x31744b787f4845b 0x1743f885c90996 0x7840ef822d045e) (w 0x72c370878f15a2 0x4400a870515a2 0x8b63c7800b1192 0x11e42e485670899)) (q (w 0x2c3c7885f0992 0x8b43728011002a 0x2c00a87051192 0x8b674a878f0022) (w 0x10122b3cc4d0dc5 0x30fc562496f88aa 0x2232562c8c51226 0x2aea61fc7cd06c6))) (q (q (w 0x1fc255dc1e503be 0x4400580151b5e 0x31ac5698b26989b 0x2d9c5468c2e9d8b) (w 0x244c14f85a91d46 0x2d5c30889771782 0x1d94387891d074a 0x1f6436386b10cca)) (q (w 0xe6456881bf0fd6 0x15a43f84a8d8702 0x2f0412787e70aae 0x1f640f281df12ee) (w 0x3a844464ec78afe 0x14d4195843b09aa 0x1b2c47f83a50a6e 0x166c76387690ece))))) (q (w 0x1fac3ec8a8d0e76 0x2b440df87c90702 0x16946b444d58732 0x1fae28f87d99d8a) (w 0xe046de829b09aa 0x13561cc8ad1037e 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,51509329334361160360861263421866418182),(4,1026939476591943827),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(19,462799306899207946952516221462738133770261),(21,7674638256168252850309),(27,8560320698774942154901),(32,1324087980348203017),(41,13826056335),(58,386605299501656585157741767432309592686596),(64,76472675473262179528188052),(69,837764099563708551),(76,7674732831760427630725),(78,74356059200793093166407842),(84,12544200348019135275027),(85,124824616366432827151122451),(87,9187302802008508219542),(104,562986241667555381),(125,1121512867729973332),(132,14647106643980540108804),(133,3014763),(163,959372835650085017),(173,1270067325613342747),(178,9224371956933029240979),(180,7181353014),(182,32039855025575894636969988),(183,1396163717401862163),(215,10330307299411780313096),(234,51177427936563469212387987540404125700),(235,7969754636150751002757),(236,7969952812676565639318),(237,562996686692458516),(238,24093081694),(246,1315079681447600132),(247,1315106069726666756),(254,99517413433477),(257,8412530547011919970436),(258,1026919682631049348),(262,32038674285319895036256262),(267,959370086871089305),(268,95668787273862),(269,100067236438150),(270,27716763735),(271,562985691240636454),(273,7121289989798489170068),(275,67076987740207),(276,6308945952),(278,1335320),(285,14906410421716555046944),(288,307041168638452088749129302044),(292,712736),(293,761197952927735829),(295,32946955232168386186657838),(297,47833118335001),(298,102266259734690),(314,549711874340239876355876110484),(315,138554371571901),(316,15906668685),(322,1396146124410445839),(323,8191061518541202309262),(324,15790692176663706648590),(328,999899734335553686),(329,767606847874518221259964350482),(346,562996687028002841),(352,106115691282594),(353,163425616602537183589726994436),(360,837769598330101906),(362,9335047910074916995096),(363,563005484933226578),(364,1866130252360779871084523250941964),(383,633883637721711135470264795287),(386,104465886920854),(390,2892057),(395,7707625167041847724932197085708316),(399,7010614031154278482062),(402,8191286701821307068551),(404,9334921800491271078035),(428,851279847053607069),(430,1139514621251829917),(434,75262753538474769426653334),(437,1031424932129906845),(441,7084410015749225414812),(442,9298023808193998979227),(443,623991905946860888497117528197),(452,869299743725289634),(462,68725315903553),(472,19647258394216945212882952),(478,5192923322692747408753945948192913),(481,80273342496835),(483,1612459094592331823),(484,32039670540121858879045636),(485,67),(486,887298196832829572),(487,896305396087570564),(488,950348591616016516),(489,124804368744580),(499,11953940565911115702276),(503,116561924366468),(504,125358017388676),(509,423386195876323335),(511,47834057670678),(512,9335183032362221281449),(514,13826056326),(522,1153027619224346784),(524,5132066193082557301217158208135318),(525,10330559516384881221654),(526,15053020595190753755202),(528,923326993851793540),(530,14130629346659406372886),(531,932334193106534532),(533,4612109404625479065625),(534,986377388634980484),(535,486444291670458436),(536,68916889267328125742186644),(539,7220787912409933663549492291813412),(546,1153060606586691772),(549,130307430523052),(550,1121518367436087446),(553,1914081523981139982),(556,34730280319139297086324912641604296846),(558,9076770979996205965462),(564,1712272),(565,1031423831812808851),(571,1540282755445891091),(578,2150158270771006118245676664365102),(586,1024087),(587,770135),(598,1585335794619916317),(600,188022327025683),(602,977399330800853158),(604,7933050320630171631750),(606,999917878962077846),(609,1661896990164557884),(615,74961296977421648721526932),(618,10939277367),(625,529895767284616584394173456520),(670,1868003),(672,67073900716079),(676,195719848296484),(678,633901773269419509667948331221),(681,139102516584605),(689,21542830128),(691,564544788650871294949501403168),(695,972894627433259077),(697,10330320810210863775751),(699,35738154827808),(700,1958062),(701,68916889258320926755881092),(702,35738154827801),(710,307042076882518952194490089516),(714,130307430383788),(715,138554371571884),(716,1121500773102297238),(719,1076465876877131958),(721,202314233544749),(726,51681207705638),(728,15385134050510213890067),(736,1022438075987951764),(757,193519214133277),(760,138555311210682),(763,193519751372832),(777,210013029621815),(784,1751936540138848260),(785,1878122546353291284),(786,1769950938648330244),(787,1787965337157812228),(788,454914145603813396),(789,1751958533056086060),(790,1823994134176776196),(791,3318039),(792,1842008532686258180),(793,725161459797631044),(794,15385147558008749203476),(795,4612100396326377136148),(796,563005484933226532),(797,21542699040),(798,3547445),(799,68727664844894),(800,1193490186344906756),(802,3318025),(803,3350793),(804,3318029),(806,1769972931565568044),(807,7969808679346279424133),(808,3318037),(809,3350805),(810,3186967),(811,3252503),(812,15385431333716292763733),(813,1153060608666992819),(814,3350807),(817,3449113),(819,3514649),(820,3547417),(822,3318043),(825,3514653),(826,3547421),(828,3219749),(829,3252517),(831,3350821),(832,7969754636150751019143),(833,3350823),(834,15680011712221449338894),(835,2515281262251981731506388558430236),(836,1783483730447679532),(837,14942340130748496445506),(838,1819512527466643500),(839,1842030525603495980),(840,1932095922490621966),(841,3252549),(845,3350833),(846,3318109),(848,18135842874288826065534996),(849,11400650838089163833364),(852,1711436584052072501),(853,1265541735216627734),(855,3449143),(858,3547447),(859,208915598762076),(861,11363649248705133256724),(863,74356907868128917054619815),(869,3547457),(870,1603336999258464292),(872,80273342496875),(875,15237433991081509568537),(876,3481929),(877,28790276104),(879,14610298737421724516418),(880,92368775725188),(881,1026900988382969956),(882,954843394345042004),(883,864771401797632064),(884,1134987379439861884),(886,1585335794619621401),(887,193520220708881),(889,1153027620231151773),(891,9076798002144061571278),(893,1396151622304178214),(895,3514711),(897,2150098842696874529921138170052612),(898,963850593599782998),(899,819735405523927094),(904,414366903872913440),(905,684627416702812184),(908,15385071001765033975876),(909,3449189),(910,3481957),(913,3383655),(915,3449191),(916,3481959),(919,307042076661112988414421516337),(921,810728206269186100),(925,3481969),(926,657604719426961424),(929,1860053722890649650),(930,8389435484),(931,136354073264332),(932,1139516821281816738),(933,1531279404348096532),(934,9445872513899271258316),(936,25569361968),(937,864796143695265936),(942,3137877),(943,1026919682966593668),(951,9224227824150620070045),(952,99516809379987),(957,972894629648474259),(962,12544240880419607060505),(966,9076770979996205637767),(972,959359089875525766),(977,14647012062339038109705),(980,968374537145360519),(987,1657393389127606289),(992,2150098843603716468584700197396484),(995,8117436686676624883865),(997,15053034108739421585474),(999,633901773896604295776607633568),(1000,137455463973027),(1001,1878069770868924493),(1003,824258248953725061),(1004,51682348613664),(1005,544758907138954726934582444164),(1006,1121515068900688019),(1008,563017027993190429),(1010,46733807820825),(1012,563000535318634528),(1013,5302108192),(1014,534854477731978009061123129361),(1015,423385098377994265),(1017,292764215905984532),(1023,6752265019837868286089),(1028,1540278906014588953),(1034,77380587377132908953485472),(1039,10330424396850718212115),(1043,7047444454062500708488),(1047,586837986777181534616590286980),(1048,68726255239228),(1052,103366241173637),(1057,107605171299158485925003268),(1061,1121518367436087502),(1063,9076770979995400183955),(1065,14966276128),(1066,195720318328917),(1067,17614096554156082120614521895129235460),(1068,382843353668198408),(1069,50582098542600),(1071,136349240836228),(1073,881516073602648977986883854404),(1077,1387177408666705956),(1082,15385039467769401614361),(1086,117110270566547),(1090,14020088513048594620445),(1092,13135667103081949667360),(1094,12617801780),(1095,188022327492687),(1096,1107989974220185750),(1097,846776247090651269),(1098,210015110283326),(1099,391859901187940374),(1100,114860497212369227316109380),(1101,210013029818430),(1102,3416421),(1103,59380406698052),(1104,28412966809682178847457288),(1105,11363577188362316300313),(1106,11363577188362450542617),(1107,25636118587),(1108,3383639),(1109,15089828501747556081668),(1110,3383607),(1111,25691961310803128658108438),(1112,3416445),(1113,3121505),(1114,30225580658762184805892100),(1115,10330568524683446263828),(1116,1396183508611162134),(1117,1711436585125765173),(1118,1540282755446104086),(1119,1396149973036736534),(1120,864796143829500051),(1121,1531292598621872148),(1122,3383679),(1123,3137917),(1124,84122774044758),(1125,68727664902236),(1126,981885336094474395),(1127,1153060609405583580),(1128,102770058275970783923052564),(1129,972883632652992648),(1130,24025800774),(1131,8117540287063797440665),(1132,8389378096),(1133,68725315903543),(1134,2531613),(1135,15053020596840490975298),(1136,188572418711577),(1137,3137889),(1138,25703464992),(1139,3449141),(1140,28790472736),(1141,23019167814),(1142,1603336998386032676),(1143,3416405),(1144,454915245585637458),(1145,128105990357056),(1146,1002816059063645395572853194758),(1147,27918041120),(1148,414377900465455124),(1149,27649605664),(1150,3468402264857373098016),(1151,3514721),(1152,1589806406750928928),(1153,1441187619047702573),(1154,235851553144864),(1155,968380035039117462),(1156,25636610142),(1157,3449173),(1158,1866192158128120523177374324523020),(1159,25692699239112873404039188),(1160,25636356179),(1161,25636610110),(1162,3014701),(1163,1860038327513047062),(1164,193520355254297),(1165,51681744683040),(1166,1441187619047604249),(1167,562985691710357536),(1168,7969682573058013397020),(1169,2629943),(1170,11806479192865823432729),(1171,7010469897823791005838),(1172,54710461067571678857928765),(1173,135802303979668),(1174,1270064576834265111),(1175,869296994543542434),(1176,104465886945415),(1177,66498484090646673965162650),(1178,11363577185613537116185),(1179,756688860037677108),(1180,3137905),(1181,193522435358749),(1182,9445602261084432236694),(1183,262470492037476332793191841836),(1184,9076622340864785694855),(1185,140754200232119),(1186,103366241001619),(1187,117110606307475),(1188,9445872513898734166197),(1189,990910129817165977),(1190,855784545856987271),(1191,1107989974219931795),(1192,9445872513898734067869),(1193,77380587498732848208527522),(1194,7969700589106596290695),(1195,1139529467276009619),(1196,105015844151461),(1197,3416373),(1198,51682885238806),(1199,7748434238013413949587),(1200,7748456756011550802067),(1201,1139511323186667673),(1202,855784546259771542),(1203,3137857),(1204,414377899525931028),(1205,3514709),(1206,1134990675222896664),(1207,14027382918),(1208,9076770979995400429718),(1209,9335097462316812542088),(1210,1153060605445120093),(1211,25636331582),(1212,116010759012502),(1213,24696447015),(1214,15384967400829514850324),(1215,68726255239216),(1216,8560158544446727987336),(1217,391848905400557590),(1218,7969862734086948462728),(1219,85838345148890670566637580),(1220,968374537145335958),(1221,118208439959606),(1222,2398346975799809458208),(1223,3121461),(1224,3121509),(1225,1391681012522254396),(1226,208915598319645),(1227,77682671352606235182931997),(1228,1445688469291941908),(1229,53198639728292136364343429),(1230,111225750647485610037182530),(1231,180326282944580),(1232,869298093920936096),(1233,4612100385331395133472),(1234,7969754636151019479173),(1235,7896102784337878106254),(1236,1387154318989631508),(1237,3449175),(1238,1819512527936544812),(1239,3449161),(1240,51681610170376),(1241,50582232760328),(1242,51681744388104),(1243,3137847),(1244,563005485335756868),(1245,9445872512250003554485),(1246,1031427681043259565),(1247,9298203974172413624516),(1248,76171071437359853291774085),(1249,1139514621721690274),(1250,4612235509265148117024),(1251,563017029805113376),(1252,1387141674270367780),(1253,100617461989524),(1254,712789),(1255,2793801),(1256,139102919516317),(1257,1441187618577842208),(1258,9335097462319832735908),(1259,1612459095062143014),(1260,954848886466486293),(1261,549490837760229408),(1262,67102467358087024095707278),(1263,1153027619291414685),(1264,210030746452030),(1265,25703465052),(1266,8117540287059636330629),(1267,11363649242107861958661),(1268,28412966863738020437475350),(1269,8191345248616529993875),(1270,128452943576994075776745538),(1271,1531270608053510173),(1272,208915598639164),(1273,563009333223718944),(1274,24026341446),(1275,1026926273861558336),(1276,1026920778988101686),(1277,1153060607123431581),(1278,779215654804922503),(1279,19647332235247982129479712),(1280,19647332235247982129446932),(1281,193520221036569),(1282,188572553150496),(1283,1153058409375523029),(1284,37783433354935644885319712),(1285,968379483134885942),(1286,1612389281979482175),(1287,3514697),(1288,1950076232515354632),(1289,869298644079460514),(1290,1531279404817883156),(1291,1531279404817883218),(1292,810733705034899477),(1293,68726255444053),(1294,4706086072895540253909463344054357),(1295,114860497212360430753120276),(1296,549700692219197857197966205078),(1297,1026919676791791668),(1298,4612100396326712680473),(1299,1261090910939324436),(1300,1026920776303419446),(1301,103366375415972),(1302,1121500773102297241),(1303,125355600879725),(1304,8117414171977224265868),(1305,15976758415610691887133),(1306,562996686222671901),(1307,140754200223957),(1308,58035080926042198874169369),(1309,869299193498804257),(1310,37783433282889047305846804),(1311,14363033768),(1312,869298643609600157),(1313,15385147558010427047996),(1314,9076798001593970114743),(1315,23690002500),(1316,50582233055264),(1317,454914145604124704),(1318,180326685646918),(1319,9224371956933029675165),(1320,382843353869557780),(1321,2531609),(1322,66498188942734347585355909),(1323,28790276164),(1324,103366375415941),(1325,99517749108884),(1326,11363577184513824161817),(1327,1139547611433074881),(1328,2398324455052759318560),(1329,2582688299252784988168),(1330,1481701871268823048),(1331,66497856775238581711151237),(1332,1265547233580154912),(1333,9224227824150620029085),(1334,92368640614409),(1335,18858344480),(1336,414348759582015496),(1337,7121298999746992775313),(1338,105563585519641),(1339,869296994543485073),(1340,1531270608053706820),(1341,27808430166941764950343700),(1342,633901773084911518938060529812),(1343,869299194304995473),(1344,24025980966),(1345,27716730918),(1346,19647332181193240051105812),(1347,761194658957279365),(1348,819740900330217526),(1349,139100368953408),(1351,8560320691626036068485),(1352,4612100385331260874784),(1353,10330415389651463372805),(1354,136904768676053),(1355,8117414157133615890579),(1356,62870636653085369849487502),(1357,15790975927630359339028),(1358,315269567779880968),(1359,14362673247),(1360,119687567144360528807575596),(1361,4503234732205480643327162018087054),(1362,1121531562716471449),(1363,62266173671216612128178312),(1364,136904768675993),(1365,7674552683927042113669),(1366,7600851279873414643848),(1367,8117553784115428565140),(1368,972861642219069576),(1369,1711436586065633372),(1370,999917329071923353),(1371,1711436586065240109),(1372,76169411045732989051043988),(1373,127558718431395),(1374,14647012062339038109700),(1375,972895731307806868),(1376,196819158556719),(1377,1121500773102272665),(1378,15237834854883752861766),(1379,1153027619626958993),(1380,77380587629359780008001717),(1381,1153060604975915181),(1382,12544348966810663755796),(1383,6308741168),(1384,12886237208),(1385,3137895),(1386,22884679688),(1387,4612140935870520262664),(1388,13135613059885548470292),(1389,1117010917370028164),(1390,74357129229057799958372487),(1391,14647097636781151133702),(1392,1153027620096721041),(1393,15975024496765919461384),(1394,4612068869480053448724),(1395,4612068869479717904404),(1396,47834259046422),(1397,8191327264457878585478),(1398,16644751445),(1399,22012420164),(1400,3468402263757861158932),(1401,1139514613868953628),(1402,7969808689242353901701),(1403,59380406288420),(1404,24025980998),(1405,136349105725449),(1406,972865490711134341),(1407,14094452012776959737950),(1408,1139510222534189209),(1409,6247229765882061438279230744051718),(1410,14094852751219776479257),(1411,8781474434586324025489),(1412,103366240837765),(1413,7969952809929397239961),(1414,124807187701924),(1415,7010605009111415439502),(1416,22013321224),(1417,124806717800596),(1418,968391031027835033),(1419,1153027618216861757),(1420,27918090278),(1421,549700692145365843807141281937),(1422,14020088513048594579485),(1423,9298023808193663434908),(1424,1031441424804364421),(1425,1107986125795221654),(1426,24025800742),(1427,25636233278),(1428,100615380787239),(1429,1720571882519052382),(1430,1139531664621265005),(1431,6494006103054195196039),(1432,53882378502182),(1433,954848893111279751),(1434,1121500773102297223),(1435,24092852286),(1436,7969952822021810364549),(1437,70126147164342885991891080),(1438,972878135564640404),(1439,1130533264211607716),(1440,1135032458745126981),(1441,140754200363191),(1442,1139540462862303411),(1443,24696889421),(1444,3023129),(1445,968371786755506323),(1446,118209647976595),(1447,1116998822943662096),(1448,3538992),(1449,25994340335139282386731012),(1450,50033483825184),(1451,1396149973036507155),(1452,1108003718786638002),(1453,118210453495989),(1454,1117010918041362486),(1455,186923084324932),(1456,193520153657373),(1457,193520154091552),(1458,262471398990104467993576652804),(1459,307041168527758110209454997532),(1460,1026918033095172228),(1461,88514981232656),(1462,8117540287063797440645),(1463,136354408882380),(1464,74962477587087005037723798),(1465,30528992813381748808515604),(1466,981897982156210240),(1467,14094969936079956181086),(1468,1720545485649223727),(1469,3014893),(1470,53199119357155448965939336),(1471,626473226191728011716364353693),(1472,9187509969790390550692),(1473,3137817),(1474,195721459179588),(1475,195729983045699),(1476,193522435792928),(1477,1711436584052031547),(1478,136353871487108),(1479,210014908588079),(1480,6896281739058667973788143892611076),(1481,874052166588616535034426499080),(1482,139100368904339),(1483,1396146124343336982),(1484,940931148534558564588571697184),(1485,1711436584052072507),(1486,487335526858807100765346316784132543406100),(1487,108210667226615785902694432),(1488,1612482187222442016),(1489,869298644079050780),(1490,195720318328900),(1491,168797668150216573936684183442075429158916),(1492,77380587498732848476881044),(1493,9076667379610442629270),(1494,990910129817288852),(1495,25636585551),(1496,1441220604597854240),(1497,887312492832915590),(1498,1026940575633997924),(1499,76170185763930494244798588),(1500,25636397135),(1501,532373460936253588940776251485),(1502,9076766462650871070886),(1503,972895727079120967),(1504,25636094011),(1505,76170370389032406965518484),(1506,547232368000732618430704918670),(1507,8412683654554367066212),(1508,981902380337037398),(1509,208919893876828),(1510,614092616614777675253462270102),(1511,74961592143371466979074180),(1512,66498853138074699540144136),(1513,1531274456948449348),(1514,19647332235236435579551764),(1515,1139547059999326365),(1516,76473265944715673285705885),(1517,9150557956290641444996),(1518,306262368525139976),(1519,1477236207812550661),(1520,227057339187262),(1521,1715930838434857028),(1522,227056332455986),(1523,1531339877957410884),(1524,4612068857384486019092),(1525,13208868674655000641574),(1526,8412688192243149996164),(1527,563001636642324512),(1528,7859128224801036189853),(1529,1616826354777866278),(1530,1824016129577287746),(1531,1783483732930953282),(1532,53881573171255),(1533,1121517267924459668),(1534,28991799358),(1535,1004420928095387712),(1536,14027423943),(1537,122113314174702019414515744),(1538,9076798001593969721415),(1539,423355958836756488),(1540,1135007167897313334),(1541,229256563826773),(1542,869294244891959444),(1543,99516741582876),(1544,19647332235249081641074710),(1545,1589821251701473300),(1546,27716960318),(1547,23690428510),(1548,67076518281248),(1549,7674638264415596716172),(1550,7121298999747663904913),(1551,6493974569610130817159),(1552,7305658333200229924999),(1553,194072191680574),(1554,13429788191944442880044),(1555,135252682399907),(1556,130307430326404),(1557,2695489),(1558,128106796458149),(1559,421967748591690496340042742049644080152580),(1560,22013337668),(1561,8412683654553561759844),(1562,77378373745324965554774164),(1563,56497869158021764166160151371535556628),(1564,14020088513050138124341),(1565,140754200223897),(1566,193520354926609),(1567,139101174259764),(1568,8389492828),(1569,626464157034187868781952508037),(1570,1153027618351849617),(1571,92369245626500),(1572,7121289985950399873177),(1573,3481837),(1574,15638241443),(1575,13826056329),(1576,3468402264857372786710),(1577,74356907723996135383269511),(1578,968366289130283062),(1579,74357129233564152391721113),(1580,4612109407375466135584),(1581,7969961813278951940243),(1582,1139547611432943809),(1583,7969961814377993674887),(1584,74356907868128918732193926),(1585,9076770979996205498502),(1586,14905446628856175190060),(1587,7969750132551123632273),(1588,118757524643975),(1589,24025776207),(1590,6174408736),(1591,2891884),(1592,1049447026616762533),(1593,972865490711117959),(1594,972895727750684820),(1595,119860593524904),(1596,1139516821281767452),(1597,9335178527112722612397),(1598,9445872482559229968537),(1599,756691059329900678),(1600,5903665252851260727429),(1601,6457112614906776092808),(1602,100616589467780),(1603,9076770979996407218326),(1604,815243902068105350),(1605,959366237707739270),(1606,188022797295638),(1607,9076653868811560534184),(1608,8560320671284534255752),(1609,1139547609352544449),(1610,4612100397426224365623),(1611,3137644),(1612,8188166238),(1613,990910679573217349),(1614,14020088505352482988085),(1615,114859316620739711664037924),(1616,180324470562833),(1617,13023815693936053395461),(1618,1031423832416821381),(1619,435607954788752551008007783661828038639622),(1620,57128128270896396512624776),(1621,1261025489527685125),(1622,3468402267056731586582),(1623,562999987039109142),(1624,68724644610080),(1625,114859759342597481028755488),(1626,1531274456545771597),(1627,1387141674270367764),(1628,990910679573217413),(1629,193520220741657),(1630,135802303979684),(1631,1261043631469543444),(1632,8032775134194596109512938606673952),(1633,1531270607113789465),(1634,1544782505306415126),(1635,562986791423369269),(1636,9335178538107838931125),(1637,1031427680908943508),(1638,11363577191111095369757),(1639,972883632652992660),(1640,999917878961578119),(1641,8560113501852780404871),(1642,14905446628856040955950),(1643,1950091627557437460),(1644,1121514515453911188),(1645,11363577188362718978073),(1646,262470492037476332793527459884),(1647,9445602263832808669337),(1648,136349105791005),(1649,1589817402269605913),(1650,761192459732680849),(1651,1445702214193750041),(1652,972894631594926228),(1653,309504657153557798708773650454),(1654,25703497798),(1655,9076798002144061571207),(1656,8191327264457945718919),(1657,999917878962151559),(1658,1121518367436087431),(1659,136904768684247),(1660,756690507694350397),(1661,16913301571),(1662,1720443782971269175),(1663,1387190602873348146),(1664,1121522215793647785),(1665,74357129229057803783684231),(1666,9335025395928627650713),(1667,1139528917520195737),(1668,1107986125795016852),(1669,1153060607593439420),(1670,1130525566757953671),(1671,11806208975238779346969),(1672,990910679572709523),(1673,119311306506264),(1674,1396151622304153622),(1675,1396151622304178198),(1676,24696594449),(1677,9076798003793396162695),(1678,20871626814),(1679,6308741152),(1680,1031430430090764457),(1681,1441187619047702557),(1682,9445602263832808669341),(1683,68916889244808478203216004),(1684,972895727280881800),(1685,1108005919353659542),(1686,9076798003793396162710),(1687,136904768684215),(1688,88520953921552),(1689,1153058410315030681),(1690,1108001519562055830),(1691,959366238378950809),(1692,972885831676248197),(1693,92369782513692),(1694,8560113505701406646407),(1695,972861642218995745),(1696,1031424932129874068),(1697,70126147164367078200475797),(1698,1261043631469527057),(1699,1121515609998917656),(1700,1116979029519540358),(1701,1747451633954234372),(1702,210469454010749894714980565017),(1703,6494042131851214160008),(1704,1031444175731146949),(1705,68725785665568),(1706,1878069769795043388),(1707,981897982155882520),(1708,1753251),(1709,9335169523761758601404),(1710,14094852751219776479254),(1711,227055460081746),(1712,5839003673),(1713,210014908719159),(1714,864795044384989340),(1715,4612235509263335948317),(1716,8188051488),(1717,869295345141883030),(1718,1031424932129742981),(1719,100617059377302),(1720,116010624778388),(1721,24026341477),(1722,1724914395572043808),(1723,972894631259168916),(1724,9113736533434378395812),(1725,1135044011805573312),(1726,25637412986),(1727,68725315903508),(1728,6235720156976914792583),(1729,8188051548),(1730,23623073879),(1731,7969754634501483577489),(1732,169880855437394),(1733,14610298740171107565634),(1734,32039855016569794759639046),(1735,76472675441733133644497041),(1736,761194658957254801),(1737,1031427681043259561),(1738,972865490711109768),(1739,105015642783906),(1740,864770297587572761),(1741,841870561897736514734740119572),(1742,981897982155915292),(1743,8191327264456335212694),(1744,37782953658532082238308398),(1745,193520355254289),(1746,180326148710470),(1747,5903665252851260653701),(1748,76472712533407155613081789),(1749,7969961814378463568008),(1750,15089819494548301324294),(1751,9187528013324414402692),(1752,5903647236803349586055),(1753,1315079681447600149),(1754,968361891083747464),(1755,968378385771577497),(1756,3481648),(1757,123315045764143296235012162),(1758,35738289045536),(1759,3375152),(1760,1121518367435964569),(1761,4990007617582793573196550827589780),(1762,15089914069593136472110),(1763,6678405983748827086872),(1764,13826056359),(1765,419244493120719170420776521546877722836998),(1766,1315106070867517444),(1767,56497869158019043824780075127055523860),(1768,7121294490099581730973),(1769,136351724003460),(1770,1116978479696093205),(1771,1121531562515169449),(1772,6308626464),(1773,68724174864422),(1774,1135044010865852599),(1775,10330469431197724491796),(1776,8191142590481790320782),(1777,193520221036561),(1778,454910297112059933),(1779,1116985626589282441),(1780,391859901187940377),(1781,27918057564),(1782,423388948212629524),(1783,77380587539282836839481501),(1784,67102467358088673363148942),(1785,9297920205609078169724),(1786,8412404431376664789092),(1787,25569501246),(1788,6678505071188846551193),(1789,609133602681357510002217107588),(1790,27649384465),(1791,202317387636773),(1792,9334867748498441519252),(1793,8191340761509778399382),(1794,196819158491183),(1795,100067437764742),(1796,8560108998253152895110),(1797,292768062317445137),(1798,1441187619047596064),(1799,76170886956420412948971652),(1800,9445854487954815623337),(1801,633901773896608793328585293984),(1802,202317387800623),(1803,1261021641035644935),(1804,232759023736076107084845989908),(1805,3023157),(1806,1112516666678870180),(1807,228705197269062),(1808,195724143591525),(1809,7748182558004378719778423032963116),(1810,292766962805800977),(1811,8117553768722064375948),(1812,9445854497300798931096),(1813,1153058410315161769),(1814,1153058409174204585),(1815,175926223028241),(1816,762659319474267695125717221380),(1817,837766848812695697),(1818,307041168638452088749129244700),(1819,307041168638461097597651427356),(1820,6308765713),(1821,7248527392),(1822,77380587498735597725696160),(1823,9445872513348709916853),(1824,762659319474357768217977626628),(1825,960734561463297070718536327172),(1826,18135842811238431282331656),(1827,756690509506453525),(1828,9445872513899338244253),(1829,262470492037476332793661743148),(1830,2150158270771006118239079124811820),(1831,633901772789696058665725083805),(1832,9187302803108221173913),(1833,1661864000788856880),(1834,122113314174702019548717088),(1835,85772108046369),(1836,22012354628),(1837,50581897461777),(1838,65287897906426778783719557),(1839,6752314572629116993681),(1840,176479804309566),(1841,1842030526073356337),(1842,124807321936022),(1843,100066832949311),(1844,1396198901975277621),(1845,51082871952001190483689488),(1846,1139532216055480488),(1847,1589788262325731348),(1848,8117540287062857785477),(1849,135252212474006),(1850,7305671852795540676743),(1851,66498779238544706290983045),(1852,8191286718314249896081),(1853,62568921720526574835605640),(1854,860289795288826018),(1855,1139532216055480348),(1856,1387141674538803220),(1857,1000352269719158940294329925661),(1858,14905446626656480772125),(1859,8117526762517664342163),(1860,96725429056282854917668884),(1861,92368640942129),(1862,6235747176925075923015),(1863,7121204412059384684680),(1864,116011228913830),(1865,71335183677959147806695588),(1866,87),(1867,6641530511650326749316),(1868,1153058409375506585),(1869,122113314174702019078783005),(1870,53171269989667405922270528087676682269),(1871,12102523333613953056838),(1873,58492522448079958979734470019707568157),(1874,15089733919008555704326),(1875,7121289985950399873184),(1876,1022570512304749682958025244676),(1877,23690231895),(1878,53882378706976),(1879,85771571175457),(1880,2150185509078721655943255445323820),(1881,927850937397469334),(1882,14094285368043391729814),(1883,4612240021110173220910),(1884,77378373754328316653076637),(1885,614076596834827576498000773256),(1886,14647097639530802880533),(1887,24025423879),(1888,1531274456545263635),(1889,8006855286032268574852)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2649128,get4 s2649128 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2649128 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2a362ab8abb0b2d 0x217a55dcbf51359 0x3a8600880150016 0x39ca3d1c7a30285) (w 0x5426a8707025a 0x1c142e480110016 0x5400587f10a3a 0x231430a44d58022)) (q (w 0x135468f4ec58e12 0x13561cc8ad1037e 0x541c08bbd0e0d 0x784008800b03c6) (w 0x135475085c906f2 0x540058e950e0a 0x173461341e38022 0x54383838f1ab2))) (q (q (w 0x78c3ea80110016 0x1cf402e8e8e89ab 0xfe40de840f0f92 0x2c00a8535045a) (w 0x1f540f081df0022 0x1c2437e86d903c6 0x2a320f0cc8d1152 0x77e0f281df048a)) (q (w 0x7962788c0b1bd5 0x13540f081070459 0x4e45888bac83c3 0x1a5c152422d816a) (w 0x36bc0ef42458c9a 0x17fc2c087e70dfb 0x13e4296870b1162 0x303c44687f50656)))) (q (q (q (w 0x2c00a87cd187e 0x1fc40f187d50022 0x2c00a86fc911b 0x38ac3e446fd8022) (w 0x1f5437e8619151b 0x78438285c903c6 0x1fc400880150016 0x1fd427886a29623)) (q (w 0x3241958369114a 0x304e609852c981f 0x304c27381c714f9 0x303c0f287f50c32) (w 0xf7406487e50f56 0x78c3ea87df01f2 0x1b8c16987f109aa 0x4400580151622))) (q (q (w 0x111226ac131111a 0x108c2f8861906d2 0x127c5fd83f101ea 0x2c00a82d304a2) (w 0x11e43e884c70262 0x3d425144458b92 0x1fd4283850b07e2 0x14b438588b11566)) (q (w 0x1f442ef844509ce 0x4c426a84c708f2 0x1fc42e481e30faa 0x223416981e10e0a) (w 0x2c00a8b110dc6 0x13842bd44458022 0x13563e885f10846 0x1fd40f286e508f2))))) (q (q (q (q (w 0x11143c784cb18ba 0x1fc42e48b110dc6 0x2c00a81e10e0a 0x78c3ea82510022) (w 0x11e42e484d483c3 0x2c00a851d0e0a 0x9460f082510022 0x944263851d0fc5)) (q (w 0x2c00a885f03c2 0x31340ef42518022 0x10a42f841df84a2 0x11161c28bc084a3) (w 0x324c3f844d5849e 0x540ef851d0e0a 0x78c3ea80110016 0x6f44b441df83c2))) (q (q (w 0xacc53e873d09ce 0x2a2c12583c101f2 0x1eac0e383690f92 0x186461d87130fca) (w 0x1f7c37183dd0faa 0x4400a800b0e0a 0x138627887448497 0x78c28e824b0fea)) (q (w 0x2c00a86e303c2 0x217c0ef87df0022 0x2e008800b002a 0x4630c85c91519) (w 0x226200ac3871b41 0x1bf20f0c3d70b0e 0x27343f140118022 0x78c3ea8ea10022)))) (q (q (q (w 0x2e00581df0fbe 0x4617c89231239 0x16042f084c30b39 0x78e14d87c083bf) (w 0x92e15181bb0755 0x1302261c12d1635 0x2c1e883cf1d86 0x1bf62e4885e8af7)) (q (w 0x6fc6ab88c90af6 0x2c2108427085a 0x3b0c6ab457b8952 0x300c1a08c648f1f) (w 0x1f0646484c48f57 0x26fa3e8c2b919d5 0x1c2c6058bb51b5e 0xf4c26386e50a6e))) (q (q (w 0x10b421084270af6 0x1ba400583cd1776 0x15a431f86e28fab 0x2ca454147df8bc2) (w 0x1c243f8c8c50c2a 0x4b426285150a6a 0x15ec00583d1079e 0x16a460a47f58b92)) (q (w 0xe041d480110d82 0xbe402f87028023 0x1abc0a08cab16ae 0x199c65f47038cc6) (w 0x20417c80b50d66 0x2d9c27381c5057e 0xe947518a031b3a 0xa6c38186c50e1a)))))) (q (q (q (q (q (w 0x1f542f98011053e 0x382c457873d0e66 0x131c28c851f0dca 0x14542628dfb01fa) (w 0xf3c21683c30da2 0x2c1e88421084e 0x1c1c1c085c90af6 0xe0468f86e10fea)) (q (w 0x217c2bd87f50e0e 0x78627d81e0857f 0x1e3a27dc5151489 0x10b42138421057e) (w 0x46c260457b8016 0xafc6ab83d1079e 0x2c21684270842 0x1f0215fc6fd0af6))) (q (q (w 0x15ee25483d1079e 0x23223c7cc6b127d 0x1bf426047c18952 0x1f0400583d1079e) (w 0x18c15247c19d86 0x2ec063862c8fab 0x223626384a28feb 0x2eec6ce8ba31a49)) (q (w 0x18c1ee885b0fca 0x38ac51b86e30dca 0x2b1c39e81bd0e8e 0x1c4c15f8b75079a) (w 0x108421386fd0f82 0x248e370800b085a 0x26fc37286390dc5 0xf341e985d3098e)))) (q (q (q (w 0xafc5ba86190dd2 0x2c210842d084e 0x14543ef86e08c73 0xf441e784bb0bb6) (w 0x1b8a3efc6fd0016 0x174c522c9bf0e8a 0x18643748bbb0fbe 0xafc5ba83cd07a6)) (q (w 0x2c2168421084e 0x1b823efc85f1246 0xd5c30385951c56 0x177c2e382d1048e) (w 0x242437486190c1e 0x2dd41e883d30a2a 0x1d1c3ef86fd057e 0x2c210842d084e))) (q (q (w 0x18644df42d1918a 0x304a2cace2b0ad2 0x237c23980ab02b6 0x1a3c34486270cda) (w 0x2dcc0f481eb0d1a 0x14ec1ee8c6b0fca 0x32437085950dc6 0x131c17d86e50416)) (q (w 0xb442628dfb01fa 0x1b441e988ad0e46 0xf441e783cd0786 0x1d1c37e82bf16ea) (w 0x2c210842d084e 0x1c1c15c8387070a 0x1f0438987df0e66 0x229414c8a3a8157))))) (q (q (q (q (w 0x131c37285a10836 0xf3c2628dfb01fa 0x109c15f8b7507a2 0x56e0058421085a) (w 0xedc6ce83690dd1 0xa640d681b30b02 0x10b42d085350b36 0x1c240058421084e)) (q (w 0x56c28a82d18e6a 0xf341e985950dc6 0x1c4c1bc82bf16ea 0x1f7c39986fd0f82) (w 0x108421684270e8e 0x1a7c32f87070016 0x2ae37080ab0e6a 0x324c17f8da90e99))) (q (q (w 0x1ba42ef83070c32 0x1fc4484860f040e 0x1b8c16888c51506 0xf341e986e10b2a) (w 0x1bf43e0871306f2 0xafc5ba87470156 0x2c2168421084e 0xf3c37e80ab09f6)) (q (w 0x1b82055c00b07a2 0x1b943f78d9d06ca 0x132c26385150e26 0xf3c09684c1098a) (w 0x2dd42e480ab07a2 0x10842168427057e 0x3174374415b8016 0x36bc5da42d1912a)))) (q (q (q (w 0x1ccc5dd85db1566 0x317437485e1117e 0x1da43b086b51162 0xf3426080fd05a2) (w 0xafc5ba83d1079e 0x56c38385c90156 0x2c2168421084e 0x2b1c30c86e885a3)) (q (w 0x30f4296873d1776 0xafc5ba8ec5079a 0xb4426587130156 0x2c2168421084e) (w 0x66430c83bc85ff 0x139c27881870dd2 0x3b1461e852d0e7a 0x71c31e88a50656))) (q (q (w 0x10b421087ef1b3a 0x3e45fe800b084e 0x1c4c37282ff0e66 0x2dd416884cb098e) (w 0x56c38380ab057e 0x2c2168421084e 0x1ccc68e88be81f3 0x3e426280fd05fe)) (q (w 0x172405583d1079e 0x3e6005815b0e0e 0x4fc239805f1b19 0x23bc333848d0926) (w 0x22bc35686b30a56 0x17c209fc0c9117e 0xeea168c36306a6 0x17c427883270c72))))))) (q (q (q (q (q (q (w 0x109c15f8b750dd2 0x1b940058421085a 0x25641e042ff898e 0xbfc30c85ed0776) (w 0xba407b81e7038e 0xf4c2e382d105d6 0x2dd426385c907a2 0x10842168427057e)) (q (w 0x384c3e742d18016 0x18646648511038e 0x9b40c442ff8016 0x277c1dd82c10326) (w 0xf4c5224193838e 0x1ba40058421079a 0x30c571871484db 0x640de86ef00c6))) (q (q (w 0x174c56381930e7a 0x1ba428784f104da 0x108437280fd05fe 0x159a0c9c00b085a) (w 0x165c27881b30ab6 0xd7c17286e90032 0x64c195836306c2 0x4fc39982d10b7e)) (q (w 0x3f426387130dca 0x147c2628dfb0af6 0x1c1c07c85150a32 0x1b441e985c902b6) (w 0x2dd41e883cf079a 0x10842168427057e 0x3e642f80ab0016 0x2f2209fc4f10a59)))) (q (q (q (w 0x108421380f91d2a 0x323a07cc00b085a 0x387a0adc24d064e 0x12ac75641939816) (w 0x273c577426d8b56 0x329a168c46f0916 0x1c12172c6cb0cd2 0x1c1217fc0d701ce)) (q (w 0x1c1208ec113023a 0xf221afc06b00e2 0x2b045cf436587fa 0x30b425143bd8a76) (w 0xf3617883c399d2 0xb842d485af1479 0x22c464f43d38d46 0x23b4245442d92b6))) (q (q (w 0x1c5a255c8ef113a 0x3a0a27dc53b043a 0x14da2b3c0ff11ea 0xe4738459589ea) (w 0x28422d80968073 0x27fa2f8c1d30b2f 0x1aac0a04639867a 0x3492351c05f0416)) (q (w 0x2232355c9df1ba2 0x23a438f46d188f2 0x2eac16582548dfb 0x1424281800c8e0f) (w 0xd2c2c485fe8e7b 0x1f3e0e189ea8f83 0xdd60c283750315 0xeaa3efc03503ad))))) (q (q (q (q (w 0x35420dac343036a 0x140c25047f18a4a 0x138c1458c20911b 0x54a271c085134e) (w 0x28cc38548e9899a 0x96417148ed8e2a 0x304500492384b6 0x1a324acc2b90362)) (q (w 0x10a428949a797ea 0x14745f749eb883e 0x28ce0df8dd893ff 0x77e0ef8b1712fd) (w 0xcac1bc8df70bf5 0x77c14c83c1077e 0x1cca0efc5e10b02 0x2152399c11f022a))) (q (q (w 0x25c418746fd8dfa 0x15842af820707e6 0xa6c74e8b66861f 0x17dc5e08b27053e) (w 0x23fc3b283a9074a 0x1cb439587290d96 0xe045aa881d1026 0x17c172871492e3)) (q (w 0x2a7429b87af0536 0x203c273850b0022 0xfcc1e7812d1972 0x113425d80fd024a) (w 0x6fc68f851519de 0x208c40e88130f9a 0x206423c84c70b92 0x46c22640119d2a)))) (q (q (q (w 0x32e439942e58a2a 0x14cc1f984e70982 0x1d9c39388ff11aa 0x6e417286150ec6) (w 0x341c2b487af1036 0x11e40088793154a 0x17242638c5d1022 0x464118e951032)) (q (w 0x203c096893118c5 0x204400883790702 0x208c263847918ba 0x4674a88190b92) (w 0x5cc6ef85191259 0xe6c33486751506 0x14dc63687150e12 0xdf43d78a1909e6))) (q (q (w 0x9ea172c793037e 0x1c3c14c873b16f6 0x1bf2399c53718da 0x182c5fa881b0afe) (w 0x1ccc27384ef16fe 0x6fc172835d00fa 0x19b426581f30f26 0xb344d68c630156)) (q (w 0x95c10385bf0b8a 0x2bc6b783050612 0xe04407812d1262 0x207440987cd06f2) (w 0x3a5440c85c91046 0x10203ec011102e 0x1cdc592841112f6 0x1c7c44e8723141e)))))) (q (q (q (q (q (w 0x301453140418e2e 0x31c305810f0b7a 0x15fc001800100c2 0x1043668ba503da) (w 0x288c12b83710a76 0xbcc20c80af1036 0x20642e488230f9a 0x19a43d187028003)) (q (w 0x36b45e087690ec6 0xa7c14d8ebf0d1a 0x237c4078dbd12e2 0x13bc5fa8bf70a3e) (w 0x10640e88131a3e 0x2064020812d0001 0x19fc27385151d2a 0x207446f865d0d06))) (q (q (w 0x1f468f851f1026 0x37ea000c011102e 0x70c54387cf0d02 0x43c984cb0236) (w 0x20642e487cd09ce 0x1f468f85151d2a 0x169c65a893e8003 0x23bc46286111782)) (q (w 0xa7c14d870b0e12 0x147c5aa8c6d0a6e 0x43d740419a3e 0x2074409804109e6) (w 0x603e8011102e 0x1dd4265811b1b0d 0x6fc0e087af0f26 0x29bc6a2407d8372)))) (q (q (q (w 0x206403e80008157 0x2bcc69240019d2a 0x1e4c51187e50f5e 0x204430c8c3b1c56) (w 0x1f3400888170002 0x3a5440c85c91046 0x4600380f48003 0x2fda03ec73f16f5)) (q (w 0x1c9c4eb40f58cf6 0x43fb41ed8d6a 0x15941038ac48003 0x156422389c085cb) (w 0x205a20cc1fb0aae 0x23fc54a852d09e2 0x183c74a87671032 0x360a223c0010bc2))) (q (q (w 0x197600085e109e2 0x42f08c171b09 0x1a0603084108cdb 0x4341c5e1182d) (w 0x1c7e0e683be8dfb 0x1d8a399cc0b11ed 0x7b6308876903da 0x205a3d1c5cb16b1)) (q (w 0x13c4465465d8cba 0x24b624a88189047 0x212c65c8125084d 0x172423c8cf5097e) (w 0x232c40c851509ce 0x138440b84951932 0x17843e6881b0b02 0x24b224ac8210002))))) (q (q (q (q (w 0x12542b485db0b92 0x12563fb88210002 0x2212c4251129 0x174c223492d9226) (w 0x30f43d78775188a 0x147433686fd09f2 0x131c26688190f26 0x208400084950f9a)) (q (w 0x111c4118816888f 0xe1c4098da10bc2 0x111e1c288210002 0x13ac28c86fd0a59) (w 0x2022336c8210002 0x133440c879307ea 0x14b42788817098e 0x1d8c3b389ab11fe))) (q (q (w 0x2084000851f1212 0x202433684469013 0x41c2124447892a 0x133440c87930a3a) (w 0x24b2336c001098e 0x2f8a404c6eb118a 0x160450b8ab30b56 0x9ea411c81b1446)) (q (w 0xacc160807903ea 0x6cc3ba8a7f0f5e 0x14dc377857f0656 0x22c447f85f90bfa) (w 0x208c49687610ece 0x206426587930fee 0x20242f087cd11b6 0x1254336881709e2)))) (q (q (q (w 0x111e41084470002 0x10a422f8aa30351 0x171418284c51b92 0x14543d1838f025a) (w 0x172c24a84c70cba 0x111e4108447101e 0x111c24ace951031 0x19b60b08182888f)) (q (w 0x3f43bace6f0a6d 0x4b42e684c48f5f 0x18402f86268f9b 0x208e2e68c569013) (w 0x1724265811b1a59 0x131c23c84ba925b 0x161c1f349318b92 0x169429d86cf0bf2))) (q (q (w 0x17c030821d0c42 0x1c2c45889b30812 0x22a4258870d135e 0x8760df85370e12) (w 0x143a1f3c88f127d 0x10fc60084291262 0x1c8c46289e0887f 0x190632080648d9f)) (q (w 0x16ac25d83f30abd 0x22e46b1497188da 0x25fe024820c9173 0x130a4e0c3d714f1) (w 0x147c29644c3838a 0x27860748b3893af 0x28da4f2c0e913c9 0x111c30e4a238c3a)))))))) (q (q (q (q (q (q (q (w 0x28ee51b80010be6 0xf3a51ec9eb1095 0x24c467a844d015a 0x59e0b38b4a879f) (w 0x42522c503149d 0x28ec410400f801e 0x6460c880968023 0x14d251dc5031c4d)) (q (w 0x29045184a4f97ee 0x2eb2155c2ab14ee 0xf3c5fd4a6387da 0x29be23c84c71972) (w 0x1b7a53cc12b1a05 0x26a44f74a7f9012 0x1c5431e80cd1353 0x1282545c70b11de))) (q (q (w 0x11241f74a8d9a26 0x2c40c24aa38066 0x2c6240884f0982 0x2b4016804b0dc9) (w 0x61608d88d2815b 0x1b9618d826b1cf9 0x313c260484f845e 0xe2c5874aa588ba)) (q (w 0x1eea562c1c514ee 0x24fa571c79d0182 0x6e46b34aef866e 0xfcc4fa8bbc95e7) (w 0x4b425f84bd0b8a 0x2c3e2d58b7293eb 0xe261c48a131379 0x3e24dec12d1005)))) (q (q (q (w 0x156a588c0db01da 0x27343ce455b9546 0x3345f44aa38f36 0x28d43d64b17946a) (w 0x21b251ac801101a 0x3a42134aed95da 0x3040d74b1b81b2 0x2ca608b8db0835f)) (q (w 0x80417582c901f1 0x5840d34b3985e2 0x2d662e58c5c9697 0x4725bac6191875) (w 0x1494496411d8242 0x59e1678166925b 0x2a3a533c1cf14cd 0x4b44834a8f81e6))) (q (q (w 0xca61c58328920f 0xe22522c47b1489 0x331c0684389871a 0xe362868e4e81a3) (w 0x16322a6c5010a99 0xb2c0ad458d8ae2 0x10fe22b843e82b7 0x12aa58bc349162d)) (q (w 0x74c15544ab87ba 0x15ee28a857a8557 0x370a055c1bd0155 0x116c22c4b7b88ba) (w 0x1a8e08186a288b3 0x33021e2c3c51b95 0x173418746b78d6e 0x161e58004861f))))) (q (q (q (q (w 0x22ac1618be50839 0x30e40828101020e 0x10742b88575047e 0x3407c41059156) (w 0xb0e1218b1e847f 0x1d8c09989ab095d 0x4ce28e860f1832 0x50c0a081031b59)) (q (w 0x2fdc20e8809163f 0x36b440f4b7f8a3e 0x2c7c030805f0c62 0x2e7e2f08ab2903f) (w 0xc5618a831305f1 0x358a5d2c0e705e1 0x2eae0d883811aea 0x166a5ddc0dd1a21))) (q (q (w 0x20243444bbd8b1a 0x119414a85789793 0x15e609584030352 0xfb42e0c5c10ab1) (w 0x70c7014be383f6 0x1ad43b288b897cb 0x22e61c0872d0e52 0x55a5f4c6cf0d81)) (q (w 0xa8c4e94bef8236 0x334457541bb8376 0x23bc44e8ad895d7 0x2ff63918d7295b3) (w 0x2bd2602c1bd0f11 0x1ba257ac9e10b8a 0x37ca374c11f022a 0x203407581590ef6)))) (q (q (q (w 0x46c74a88788ef7 0x27840178d709817 0x2bac0aa49e181d6 0x2f0c26e89eb1816) (w 0x1dec0e180eb08f2 0x1dee74a88791296 0x1dee3bd84cd1115 0x1ba24f5c1c91651)) (q (w 0x18740e5815303ae 0x21e44458c3b0996 0x2d044b441d79d2a 0x21e4554856909e6) (w 0x2d43bd886f1d2a 0x222c0eb80e30f8a 0x11cc6c6477b835a 0x132c4454aeb88e2))) (q (q (w 0x1ba46f9877b02ae 0x21e40eb80e701ae 0x2bac24641d79d2a 0xb144c446e98926) (w 0x75e0eb880c8ef7 0x124c3a5843b0791 0xa8c0da498987ba 0x13c40088816836b)) (q (w 0x2bae28e842a8023 0x12fa605c3eb094d 0x13f45484c0f88da 0x1adc3d58e0c89fb) (w 0x2ec02f88090c5a 0x19a44588cbf0282 0x14dc38a870b0d96 0x4600880008177)))))) (q (q (q (q (q (w 0x111c00085f31af5 0x10a428746b78b92 0x1b2c5d8450f883e 0x125635b84948f57) (w 0x6e41a184f90e21 0x133428e865c8687 0x197624a84cb1032 0x20440df86fd0a69)) (q (w 0x17da35bc51d088e 0x207c20e46fd8e16 0x20440df87328e23 0x440008817088e) (w 0x1cce3c98495098e 0x23fc5ab85f716fd 0x1da43b386b50cd2 0x207440783811ac6))) (q (q (w 0x111c40881bf1026 0x2a4628c80010bc2 0x1a2414d837f1239 0x1fa465180bb157a) (w 0x22c45cd87150d96 0x2ee0df85370e16 0x1bf21fac3f51369 0xfdc52446fd8fa6)) (q (w 0x1b643878a028fa7 0x2f7c27d88429493 0x111c408853b1492 0x10be2c5842e89f7) (w 0x292628b847511f9 0x10bc20e867f09f5 0x14ec409881d0fa6 0x204400081bf1492)))) (q (q (q (w 0x3aac298442f888e 0x26ca27dc53b0a36 0x1b7c47084b11012 0x292421783d909f6) (w 0x20440df8813103a 0x202454e442f888e 0x12c2470c8ab09f7 0x20440df88e111d6)) (q (w 0x13d420e86df088e 0x10bc2758813103a 0xf8456b442f8002 0x429d842f00c2) (w 0x206c32e8732885f 0x10bc28d8eac8e67 0x14ec399881907f2 0x19743c981bf1036))) (q (q (w 0x1e4a217c4471022 0x377235bc65d0d6e 0x2a444ed47338ad2 0x1784399880f0702) (w 0x19743c981bf0be6 0x4421784471022 0x1adc40c84c7102e 0x63fb8001092a)) (q (w 0x1f32008c4f91975 0x38472e442f9a6a 0x125622e8eb2888f 0x5b22b2c27f0ac9) (w 0x14b232ec4b31956 0xdfc31546b789ea 0x1006200860a8e67 0x385a3c9c04d0435))))) (q (q (q (q (w 0xa6401547f78206 0x168412f82448057 0x441042458b36 0x14e22f80528003) (w 0x110c23384570649 0x214033809f012e 0xb2406b82ea864b 0xd8c30c83ba8887)) (q (w 0x1f6e57a87da88bf 0x203e6b6811d1121 0x2408ca130001 0xd8c00048139a42) (w 0x206606f8bb6902f 0x206e5868d4305e1 0x34f240ec4f310dd 0x2a823afccd30ebe))) (q (q (w 0x1944069816f06fe 0x940f7867d0cf6 0x194608b8df482df 0x57c12a84e30dc5) (w 0x7143f3892702c2 0x2ca410c0790ca2 0x954371847b063a 0x2240438085176a)) (q (w 0x95218ec7e70342 0x21c5da8a450642 0x1e43f38089033a 0x4a4371419d80f6) (w 0x81c36b432190fa 0x29041aa8a77052e 0x1f9c4548b05107e 0x11d4132893e8daf)))) (q (q (q (w 0x27a430985fb0d6e 0x81c15c82db0bc2 0x9f414b80011102 0xd841b4835514ee) (w 0x21443f3887b1482 0x1c2434f874f0656 0x33146ae43558dae 0x349a1aac355107e)) (q (w 0x11d64d584af08da 0x2ed4227846106a9 0x11d43b18d2708f6 0x19443cf80fd0302) (w 0x69c28a8321105a 0x1dc0be831d033a 0x1ec0bc81c500f2 0xd560958c32833b))) (q (q (w 0xc740ce847590e2 0x1dc03d8079038a 0x2ed20cec17902fa 0x1e7a18ec5270a4a) (w 0x115c04f806704a6 0x11ec23e83d1176a 0x1f9c18e88711a4e 0x22f460845fb810e)) (q (w 0xcac0df8cc50a3a 0x1e7c23a80fd107e 0x21c2fd81a30ca2 0xc6c41f882d072e) (w 0xde41608d970dca 0x5f40bc8181033a 0x1ec03c81c50fce 0x254232417980ee))))))) (q (q (q (q (q (q (w 0xa3c14a805b012b 0x4ac00981a90806 0x3a1c0c386e302c6 0x21c0bc8077038a) (w 0x68a0bec07b063a 0xc740be817b06aa 0x21c03b807b038a 0x676575882c82fb)) (q (w 0xd5632883210f3e 0x142c0bd88810346 0x1e7c129882c82f7 0x1dc32882538642) (w 0x2560278094872f 0x25402d8455013d 0x6a41478295051a 0x1b8c0b18013072e))) (q (q (w 0x7140bd8e87030e 0x21c0bc807700f6 0x94a0bdc17d10e2 0x71414684e31042) (w 0x94e438808700ee 0xa5a14ac503155d 0x6542718093009a 0x6720cac0870332)) (q (w 0x24c026879f160e 0x94c04f409380ce 0x61c28588810126 0x5f44388087032a) (w 0xa545da845708c2 0x5ec03d81c502f2 0x1e7c2668bec8127 0x142c440887f15d6)))) (q (q (q (w 0x21f4743847d105a 0x5f443880930dc6 0x24e0bc8077038a 0x2bac4388167178d) (w 0x365c328882d0f3e 0x5843f38b4b0346 0x2fb423e86e282cf 0x1e7c266815100ce)) (q (w 0x67c4168aeb10fe 0x6820bdc7e71b2e 0xc74438817b06aa 0x61c285888102ce) (w 0x1f9c049825502c2 0x2ed4044807700f2 0x1ec0e28179052a 0xedc15988048127))) (q (q (w 0xb040b3c179038a 0x1f9c03c8093107e 0x15422c809e8127 0x20fa0bcc6e30096) (w 0x21c4416898302ce 0x68418e80fd0642 0x5dc03d81c5034e 0x1b8c04280f10002)) (q (w 0x59e03b809301ba 0x1ad437f87691609 0x4ac45f88710d66 0x5dc0e281a301fa) (w 0x3c400080e50f3e 0x24c06e86e3010a 0xb0441f837900ee 0x1f9c0b38d97105a))))) (q (q (q (q (w 0x41c4c1417b80f2 0x20b40bd831d10e2 0x59c1608d97107e 0x394078879f0002) (w 0x1ec03c87e70126 0x24c4e688668127 0x59e03d831d10e2 0x57c53b81791769)) (q (w 0x69c5a581a902c6 0x59c03b807b038a 0x5e63f380790582 0x1b8c2f782cf14d5) (w 0x2145da82551482 0xb040bc8089010e 0x1dc03d80790fce 0xb3c0c08a6a82f3))) (q (q (w 0x95437185ef02ca 0x2240438085176a 0x1dc03d80790fce 0x225c438416582ce) (w 0x1b8c094812b105a 0x69c0d4815f01fa 0x219c03b81c502ca 0x5e441f81670126)) (q (w 0x1e7c6f4887082cb 0x115402d86510256 0xa3c1468095013e 0x20b441f82550b3e) (w 0x21c202dc7e71b2e 0x27740958095939a 0x1f9c6cb805b049a 0x5e444b883e80b7)))) (q (q (q (w 0x365c416809310ce 0x21c43f3807902ca 0x58c0d180fd0256 0x1ec0e2805b176a) (w 0x59c049886700ee 0x16e03c816502f2 0x57c0d181250129 0x219c0e2805b0dc6)) (q (w 0x16e0b380770126 0xc8c059817f09c9 0x9543718483064e 0x21c0428197176a) (w 0x59402d819b0112 0x1e403d807702ce 0xa6c49f405b8fce 0x2564eb86e88127))) (q (q (w 0x5960df89011405 0x29dc15882c11695 0x5e603b809a82cf 0x5ee6ef81b114d1) (w 0x3e20becaf90c1d 0xb1469b417f81b2 0x65653b871e8303 0xd244f785a7138d)) (q (w 0x13c429b870b11de 0x66e08880f8832f 0xd8c30c8ac91375 0x13c4246419d98ba) (w 0x3bc06e80f8833f 0x76e06481da81bb 0x86a126cabd17ed 0xf1c342421b851e)))))) (q (q (q (q (q (w 0x94e1c382850412 0xbe418a82831c69 0x31cc07c428d85f6 0xa5e5d98abe852b) (w 0x3e2158c2bd0b61 0x3e2093c12f024e 0x12c18242fb8246 0x22ec49f431d809a)) (q (w 0xc8e0eb87a68643 0xc9e27884f90f71 0xeaa02bc0570351 0x31442b43558ac6) (w 0x11664e78492872f 0x1e6a230c32d19b5 0x263c61c446581f6 0x120e50284b288eb))) (q (q (w 0x1842259cbf50475 0x1aec3a589ad0b4e 0x1b0c462895b11de 0x13bc2598bf50d82) (w 0x138e0df83dd12d2 0x8ec3a584730c59 0x17c03086cb11de 0x14d44d887150e16)) (q (w 0x138e1ee81bf09c6 0xfcc28a846d0975 0x13c40c981e505ae 0x7963348a268327) (w 0x139647487ff02b1 0x1eea2b1c3410d1d 0x1b7a2cfc7b9139a 0x2e409a880907fe)))) (q (q (q (w 0x17be2858bfa8b63 0x3e22fdc12d08b9 0x564639811300da 0x39426681cf11d2) (w 0xde409685988227 0x259c44a46519346 0x147435bc9250d0b 0xb2406f82ee8d77)) (q (w 0x1b8e18c893e8daf 0x544223806707a1 0xdd40448ca882a3 0x13346b884a0888f) (w 0x11e4263849e8dff 0x40788c0c8e3f 0x3439e8c0a8fcf 0x22c43648b98801b))) (q (q (w 0x1ffe1a086610cce 0x4220cdc19b02a5 0x18e46088a01004a 0x42619e82b90796) (w 0x17bc4ab80ef01f1 0xc8655b83208c73 0x208615181c118d9 0x2322002c0450009)) (q (w 0x116039814f1886 0x23bc44b80271185 0x33f464a8761067a 0x9e278846f0796) (w 0x3f430a89b71a2d 0xe0425d84c10a2a 0x1cd44628d6290a3 0x215e44f859b0b4a))))) (q (q (q (q (w 0x1d6c35a80051a2d 0xcf41c0821f13e2 0xbe400282f6843f 0x224635a80058572) (w 0xf742968c130e2a 0x225e4c88b9e912b 0x1c6c2a285ab05ad 0xa5c00042d78eaa)) (q (w 0x15164318000852f 0xd8462d8b090529 0xa560e8898501c6 0x2431c47b1119) (w 0x193c0cd488d85d6 0xafa0cdc1c918d2 0x316c071864f18e6 0x187461d42bf8996))) (q (q (w 0x230e1ee8800917b 0x73c15fc2bf0001 0x23a60dc8a5091c3 0x2032475c50b0f75) (w 0xe46b8490199f2 0x1fea01ccb6d01e6 0x4c11f49019202 0x8fe4598b9e8027)) (q (w 0x2e7a009c0170025 0x2ea00bc58105ae 0x1f6436f40bb89e2 0x273441e42d797ee) (w 0xf7400b47d99076 0x2ee1e580ba802f 0x22ce28b84ed1959 0x1842493c0bb10cd)))) (q (q (q (w 0x1d643b385f9002a 0x25ac22285e10796 0x14da00ac6eb118a 0x260e0d9895789e6) (w 0x4a4acc33b12b1 0x279a4c7c5050a1a 0x26460308a9314a6 0x7ac487cb0f121d)) (q (w 0x264606289909347 0x4a4d5c32d1401 0x2562283c5010a0e 0x256641e87bb0702) (w 0x1eea4dbc2b510c9 0x18c5b549cf89f2 0x276e1cc81ad0286 0xe1c4f4cc970c21))) (q (q (w 0x106620c8e0e940b 0x12fa3b8c0df0ee1 0x1f42509c481024a 0x161c66e47d18702) (w 0xae41c08a00944f 0x49409586e6948b 0x11bc0998d7e8dcf 0x2bda099c5e109e2)) (q (w 0x294614f858503d2 0x1a2435a87690889 0x1cca529cadf000a 0x24c2d0473386f6) (w 0x71408c8c809523 0x2d9c1058ca6953b 0xbf414d829f062a 0x19a41d483a51a2e))))))))) (q (q (q (q (q (q (q (q (w 0x358a17ec6cb0d6a 0x22e417e876915f2 0x6fc09687f91cce 0x3f41f988070ffa) (w 0xbf640686190ff6 0xbf617e811b0f21 0x1c8c47f8ebf0129 0x1cdc39a873f11de)) (q (w 0x245cc8070b36 0x29bc54f4aa186c2 0x76c4e288010a2a 0x1b82557c5e10f92) (w 0x278c4844abf9972 0xff406486e893c7 0x6cc11e8565069a 0x16845c486ef054a))) (q (q (w 0x1c9c39d88ff0bfa 0x1d943b388ef1162 0x16242f087610ec6 0x13c44f1851f1882) (w 0x71c4d08218847b 0x28d43e680590656 0xadc2e2830503b6 0x2d6c483812d0002)) (q (w 0x244c1bc8cdd0ff2 0x2fd434c86bd047a 0x278c28a851f0a32 0x13c462085890b0e) (w 0x131c26588010f22 0x1ff42f98e951006 0x31b210cc399100e 0x1a341a78b8f0366)))) (q (q (q (w 0x8f630883130d7a 0x9043788b8f1b71 0x1a2c1eb87e50926 0x184418980c9047a) (w 0xd1437987ac847b 0x201c3fe832b047a 0x2ebc40686190732 0x18441bc860f0a32)) (q (w 0x18641b486f2847b 0x6cc54585368627 0x203411e83130f5a 0x31b211ec61106f2) (w 0x117c1dc81ad0532 0xde411e800106c6 0x86440686190c22 0x132c3c884c71002))) (q (q (w 0x22e2189ce951006 0x28ac17887f9016a 0x181c2b6857f0a9e 0x172430c83630bae) (w 0x9021a6ce951006 0x14dc130897b0366 0x1c2c16f82dd0ac2 0x23bc31e87230e76)) (q (w 0x123437a86eb0de2 0x17a41a680010192 0x16a42ef85a50b4e 0x20341cc88070626) (w 0x1e4426388010432 0x98674a88030996 0x1e8c334881f0ff1 0x166c46f852b0e82))))) (q (q (q (q (w 0x177c2bf8baf0c1e 0xda4304860d0b7e 0x98427384f30f5a 0x203430c88070ffa) (w 0x1e4426388010432 0x98674a88030996 0x139c2798c790c19 0x1dcc62287ac8627)) (q (w 0xc4c29b86ef0366 0x1cec47f859b0afe 0x1e4413087650ece 0x200c26384cb1002) (w 0x203430c87c91d2a 0x161c74f42198432 0x19f472042618b02 0x13c43a885f8869b))) (q (q (w 0x161c5fa89e2869f 0x193434b82a5069e 0x1ff42f085410d1a 0xd1c2788399100e) (w 0x1dba1a7c1db066a 0x172c1c78c1d02b6 0x76c195834f0ff2 0x29aa0adc7730f92)) (q (w 0x76e1b082c70716 0x15fc51781ff04f5 0x1d8410488b1062e 0x244c0f6825700f2) (w 0x307453b83790582 0x1eb41b084f10732 0xc5e00085e10f92 0x3224042812b1589)))) (q (q (q (w 0xb1c1c582eb076e 0x200c5ad87f9062e 0x56c00083610266 0x6cc0de87ad0ee6) (w 0x1b82099c1ad0f92 0x26140718b0918e6 0x193c63480f882b7 0x56c3d681b70ee6)) (q (w 0x56e0d682190886 0x31a432780d701f1 0x1eb40db87730336 0x6b410c815b06c2) (w 0x200c46d87f882b7 0x86457e811b0232 0x2d46bf42eb835a 0x6b41758c4702a6))) (q (q (w 0xc5e09987910432 0x130428a846d1bd9 0xc5c40185c919a2 0x3e402780b509e2) (w 0x24840d6815301aa 0x8643d682eb188e 0xe640ad8001162e 0x271a099c1330f22)) (q (w 0xa642d0415b8bc2 0x271c1bc832b076e 0x1c2446285e11226 0x4cc29b870f0e76) (w 0xa7457742eb89e2 0x1dcc3d685890b0e 0x71c6208c6d138e 0x306428f8519039a)))))) (q (q (q (q (q (w 0x201c3fe82eb0bc2 0x2f12099c13309e2 0x200a14ec1a702ce 0x200451b82eb9d2a) (w 0x22463b43178266 0xd3e28485031532 0x26543c88b0b0001 0x7621b0c1ad0366)) (q (w 0x278c3c88a9f0236 0x4cc4008219037a 0xd8e6c2880283b3 0x7643b9834f087e) (w 0x1eb4284850318ee 0x1d9c45888ff06c2 0xb041d789130ec2 0x8643e48379075a))) (q (q (w 0x6b409988010be6 0xa7218bc31709ce 0x224175843f0a4e 0x140c0ec8c770ee6) (w 0x20042f987c90a12 0xc5c27381ad0266 0x31a43cc8c6683b3 0x6cc0db87910ee6)) (q (w 0x200410c81d90f5a 0x28ba0ecc1ad0266 0x149c2928c991aa2 0x3a544018a6f0a2a) (w 0x20040ec85e10f92 0x1c7c175429d8266 0x7640998801053a 0x2a7c51e8a6e83b3)))) (q (q (q (w 0x1eb427c8c190a2a 0xa762f085f30f92 0x3e4636802b14d9 0x46c09289b30f22) (w 0x33bc1f98053038e 0x113449885c908f2 0x31dc28a8a9f087e 0x139c28485031832)) (q (w 0x76414e85e10be6 0xae10c81331002 0x29ba124c2491005 0x17843e4824910a6) (w 0x4cc40081d90056 0xf940f58b728057 0x17242b685d48267 0xac40686190432))) (q (q (w 0x141c6a8871e83b3 0x6cc0608774853b 0x29bc31c84e70f5a 0x117429380fd0256) (w 0x1f2423c854d053a 0x1ba214ec5c90baa 0x1d8c47787271d7e 0x181c2ef823d0ec2)) (q (w 0x144445c83690afe 0x2004064880709ce 0x7645ac87f9053a 0x86430c8e3f0002) (w 0xac4068b750f22 0x363218bc44f083e 0xa34274834f81fe 0x229437489ef091e))))) (q (q (q (q (w 0x1abc75f8971126a 0xae4485872711ce 0x177c11e428d8192 0x166c2bf83130c0a) (w 0xc5c14687390ec6 0xe64403844f0a4e 0x1fe414e88010b92 0x2dd43c881d916b2)) (q (w 0x203430c8e3f0002 0x267211ec2190056 0x1ce44eb852d0a32 0x31ac374428d8e1a) (w 0x1c9c2468ebf0b56 0x163c189828d1216 0x14fc40387fd0866 0x1fe414e88010192))) (q (q (w 0x38fc00081d916b2 0x2dd43c882190c32 0x31da015c02b101a 0x1bda015c02b047a) (w 0xac214847f0a4a 0xae17582190b92 0x1e420ecc5a71831 0x86605a8937116e)) (q (w 0x211ec11b199d 0xac405428d9072 0xc4e4ab87ac853b 0xc5e2c28dff0a8d) (w 0x2a6404b804f12dd 0x1b821b0c05300f2 0x10c21c5ce771d0e 0xfae53183eb1476)))) (q (q (q (w 0x2eb2218c0c91b9d 0x71439e807707d6 0x110e0df879087d7 0x1fec3d6890109f9) (w 0x3c4000447f8be6 0x17cc480833d09fb 0x2aec4f145478ff6 0x6fc3f484f10082)) (q (w 0x1ff426587910a9b 0x13c401587fb100e 0x1ff42a6454f9002 0x13c401587fb100e) (w 0x153640684331002 0x12e22b2c02b1179 0x208c6cf84bd00b2 0x15943c844b98242))) (q (q (w 0x241454d454d8a9a 0x145427c81b90d5f 0x1e640728cf50f5a 0x2d424387fb126e) (w 0x131c23c8ce90a8e 0x1af6406854d0056 0xeac491829b03a9 0x18402f86cb0c7a)) (q (w 0x145429a8c070e2a 0x6fc40387fd1096 0x2d420f802b0ff6 0x131c23c8ce90a8e) (w 0x2cd473341d58056 0xac3fd83a506f2 0x322c3d684f90c76 0x6fc0ea800101e2))))))) (q (q (q (q (q (q (w 0x33a42a386bd0f22 0x20342a684c708f2 0x1bb20eac02b0ff6 0x153636488ff153e) (w 0x24fc38a851b0dd9 0x86445986690ffe 0x2cd43fc810706f6 0xe941d583790502)) (q (w 0x1eb472b84f90a9a 0x24dc0788c8b0f22 0x1fec40387fd0a8e 0x424388030056) (w 0xac48c87fa81e3 0x1fe42e58d088433 0x1972083c0fd020e 0x1c2433488a908ee))) (q (q (w 0x32bc40382190e2a 0x421980f1020e 0x200c01587fb037e 0x8660ea880d153e) (w 0x6e41d5819b1d15 0x31c425385090f5a 0x296c49485b70bb6 0x13346bb8ce91a6e)) (q (w 0xac3fd82190f22 0x7540788001090e 0x1fe20cdc80d0866 0x2ae41618c8f19fa) (w 0x176c63884a70a12 0x85c69b8a5b0b6e 0x1e442668d7719d2 0x4401802b0ff6)))) (q (q (q (w 0x203421981d501e2 0x85e0cd86c1118a 0x5041ff84b114fd 0x85c0df8107195e) (w 0x1b0436288a90cc6 0x1ff400080f10336 0xac3fd880d100e 0x3c60ea88030866)) (q (w 0x1ff41ff84fb0dbd 0x12c41fc8433100e 0xa436c840c8337 0x3145498e450cca) (w 0x107436f88ab1012 0xcf421988070ffa 0x85c136888e842f 0xac3fd81bf0336))) (q (q (w 0x29220cdc4b107f2 0x146c29a421989d6 0xfe410c819a84db 0x66e01587fb037e) (w 0xffe09e85b10281 0x9b41ff8101042d 0x1c0445486690e12 0x1ff41fc82190336)) (q (w 0x1fec0df8433100e 0x223c082419b8056 0xb8c27585af0042 0x256c458863505ba) (w 0xcf436086c31152 0xaec14083e6820b 0x13ac49283ab0b5e 0x22a436482dd1d12))))) (q (q (q (q (w 0x197c333895b0c6a 0x85e0df833d0cc2 0x145c28d825d0dc5 0x12b44c381730502) (w 0x1c2c33983a50756 0x13e431a8a9b0d86 0xfe447e425d867a 0x1fec19e89fe87cf)) (q (w 0x26e21ffc4f90056 0xfa41fc88050a76 0x103628484a707aa 0x133405a83ff0f5a) (w 0x103223bc19b0f22 0x11dc12e87ad01ca 0xac3fd88070ffa 0x66c3c884cd0866))) (q (q (w 0x311c0a8425d9006 0x14240068ce91776 0x7043d6877301ca 0x133412e81ad0372) (w 0x1f24078819b0f22 0x107c01587fb101a 0x360ea88030846 0x2034006839d1001)) (q (w 0xac3fd81d51006 0x3c6100803a801b 0x66e015839d0ff5 0x18da0eac0e30001) (w 0x18d447b425d867a 0x11742928c76873b 0x1e64677811f081b 0x1fe2211c80108f2)))) (q (q (q (w 0x13c4328847788fe 0xac3fd87ad0372 0x4071847f9202 0x132c21184f104ba) (w 0x203474a88030b92 0x2d4006802b0ff6 0x4b4644847681c7 0x322423f44238256)) (q (w 0x31dc29384bd0806 0xad400084231a56 0x1e440df800d101a 0x172401587fb01c6) (w 0x1724206844c856b 0x1f44000440d88f2 0x4ac0968c8b0ff2 0x1fec0df840d01fa))) (q (q (w 0x200400687910056 0xad640680e3056a 0x3a22206c5990001 0x153a211c25f08ea) (w 0x203417582b5098e 0x11d41eb896888eb 0xad4263880109e2 0x38c3c881bf05d6)) (q (w 0xac3fd880d016a 0x1f740a88b7a81c7 0x1dcc3c8811b0996 0x6e40e081bf0f5a) (w 0xac3fd87c9035a 0x72472e42b58b92 0x54c0da8d3a88eb 0x1dcc6f187150d96)))))) (q (q (q (q (q (w 0x149c67886e108ea 0x24b408d8c770fba 0x2034278802b0ff6 0x2004265800d01c6) (w 0x17240968d08836b 0x11d405d87f888eb 0x201c0da87911472 0x2034278802b0ff6)) (q (w 0x280a0dac80101c6 0x11d601587fb148e 0xf342ed447787e6 0x11fe2938c76879b) (w 0x11dc49844ad89ba 0x342b28791095a 0x2fec27386d107aa 0x1fe20dac0e3036a))) (q (q (w 0x311c64287910856 0x2215c5151006 0x316447e42c98592 0x21f464a87f888ef) (w 0x24ac1e644ad867a 0x11dc3c8832b099a 0x23f4241846d020e 0x1e421e6c00107f2)) (q (w 0x7040df877313d6 0x120e01587fb079a 0x1dcc3c884cd12a9 0xcf423b81c1037e) (w 0xfe401587fb0906 0x1dcc55587908907 0x11dc37081c1037e 0x118c28a833d095a)))) (q (q (q (w 0x10ac0a944ad88ae 0x1dcc3c884cd1556 0xf340d681c1037e 0x115c1fc8483095a) (w 0x137463b851308c6 0xac3fd880d09ce 0x6d440180e3001a 0x1f6c0ac44838a2a)) (q (w 0x6fc3c884cd18e6 0xac3fd87c9035a 0x154410144ad8002 0x129c2db85c50bb6) (w 0x133437f803911ae 0x41c4ae40398002 0x425680390f22 0x16c445040398a2a))) (q (q (w 0x85c0a142039c32 0xfd420e4217837e 0xfec10b80c50c62 0x11dc27a82030202) (w 0xcf41fc81bf0432 0x20c229870e87eb 0x192c36f828104da 0x18c40489250756)) (q (w 0x4041fa8135020a 0x11dc1fd84f50406 0x1e441fc81bf0432 0x145440387fd099a) (w 0x20e01587fb067a 0x85c08284230755 0x24fc20e88ab018a 0xdf41c184eb09ea))))) (q (q (q (q (w 0x1ff455785e10d76 0x6fc227833d100e 0x80a080c02b0ff6 0x2e406284f502da) (w 0x4046578e1918a2 0x145440387fd037e 0x40601587fb067a 0x7bc2f2853b0561)) (q (w 0xaf416d8259127e 0x1074329867f01a6 0x272462987f8820b 0x41400d80250dc2) (w 0x1fec19e88070ffa 0xb72082c7910056 0x41409ace891c9a 0x18f41d283ab0502))) (q (q (w 0x13d438086f90d96 0x32bc62884af09f2 0x1fec19e88070ffa 0xa0409a41058056) (w 0x1ff46c483a50756 0x200c01587fb100e 0x4d6250846d0a2a 0x12842368d5f0d81)) (q (w 0x178c27589c482db 0x200c0b681348407 0xac3fd833d0406 0x13d435741358a2a) (w 0x1fec19e8515026a 0x13d41f341358056 0x1fe4733810882db 0x34c00d86e118a6)))) (q (q (q (w 0x107436f83ff0ca6 0x80c09a80a502da 0x145440387fd020a 0xac3fd833d090e) (w 0x1e4422785c50b6e 0x1284236847d0202 0x10ac0a8401b9006 0x7043d687730132)) (q (w 0x1e4400d81ad0372 0x31dc23184570202 0x1284236847b08fa 0x120c01c8083094e) (w 0xac3fd880d0f92 0x6d440180e3001a 0xe60cd88008037 0x6d4401880d0036))) (q (q (w 0x20e0da82488037 0x31dc4f28033088d 0x129c43186e10716 0xb4c26687cf12aa) (w 0x6fc25687730f22 0x1eb404181ad0382 0x139c27884f91002 0x6c006802b0ff6)) (q (w 0x3252019c80d01c6 0x200c3fc8033067a 0x1334272880d036a 0x6b40df879101c6) (w 0xac3fd81c10ee6 0x54c3278c468107 0x38c26680830002 0x1e440e08773035a)))))))) (q (q (q (q (q (q (w 0x20e01587fb037e 0x6fc3c889eb0dc1 0xac3fd81c10ee6 0xf5407888048133) (w 0x9ac1ba82d11436 0x1b403b8a67012e 0x200428787cf0132 0x200c00d80890106)) (q (w 0xcc40680e3036a 0x1dcc0dc87ad035a 0x1fec0df87910382 0x1b9404b40838056) (w 0x9c3fc4099834e 0xac3fd87c91ca2 0x290c3858362804f 0x9c138803b07aa))) (q (q (w 0x60c1958099010e 0x1dcc3e4806d00ee 0x9e40187ad02c6 0x137c37088c10165) (w 0x68c13a8085010e 0x20040138c4717ca 0x7043b981ad0f92 0x31dc0b181bf0f22)) (q (w 0xac3fd81b90f5a 0xee2668862804f 0x1e440418c77004e 0x20340dc81bf0f5a) (w 0x38c006802b0ff6 0x6e019801b036a 0x9e401803b0071 0x28e40838a9f18a1)))) (q (q (q (w 0x200c3c8802b08de 0xe443188008073 0xcf45574039804e 0x1fec2818a9f079a) (w 0xe426888030056 0x9e63b80270f22 0x6d400d8a9f1aa5 0xcf423b4039901a)) (q (w 0xac3fd83cd07f2 0x2784623403b9002 0x20e000815902a6 0x3274659858b02dd) (w 0x1ad44588635085a 0x14dc38a870b0d96 0x2cf43fc8131100e 0x20c01587fb067a))) (q (q (w 0x2664008d3b099a 0x1a2c08487e918c9 0xec04c85171b16 0xac3fd88070ffa) (w 0x2cf43fc844f1006 0x200469d84cd0106 0xfe410e403b82d6 0x1e4401587fb0ffa)) (q (w 0x3401380390076 0x203407180330036 0x399a006c1b51006 0xac3fd8379145a) (w 0x9c3428d22804f 0x9e01587fb153e 0x2a7c48488c71329 0x20340da800d0f5a))))) (q (q (q (q (w 0x9e01380008073 0x22c42ff85871d51 0x2dc29b870b0e12 0x41c6578775017e) (w 0xe400080270f22 0x6c00687ad1202 0x38c0da88030066 0x36015880d100e)) (q (w 0x168200dca590001 0x3047444027971e 0x1d6c50f40338362 0x7c400040398dea) (w 0x20e17480008077 0x204cc2ed0001 0xd4c00040b383fa 0x38e075800081a7))) (q (q (w 0x2075c2ef0001 0x224c00040f185e2 0x3b607680008203 0x206dc0db0001) (w 0x37c00040d781ae 0x39e073800081bf 0x2079c0f30001 0xb14000410583ee)) (q (w 0x4261738000820f 0x209ac2c70001 0x7e4000415186b6 0x5be0ff800082db) (w 0x8120c1c2010001 0xdbc000419b85a6 0x7c61b68000834f 0x20fbc9510001)))) (q (q (q (w 0x28ac00041f99302 0x7fe684800083fb 0x2100c3590001 0x2c2400042039396) (w 0x85e58a8000840b 0x210ccacb0001 0x270c000421d94b6 0x96659180008493)) (q (w 0x2136cb0d0001 0x2d7400042759626 0xb165a680008563 0x2163c9bb0001) (w 0x2e8c00040098012 0xb9e5d4800085a3 0x2174cbf10001 0x2cd400042ed958e))) (q (q (w 0xbc61b5800085df 0x21a9cccb0001 0x25240004359986a 0xd8e652800086b7) (w 0x21b5c7c70001 0x252c000436d9a82 0xdd6235800086df 0x21c5c92b0001)) (q (w 0x316c0004147828e 0xf9e4fd8000879b 0x21faccbd0001 0xb4c6b243fb9ada) (w 0x108e4b1800087ff 0x286204ec09d0001 0x371c000442b85a6 0x118e4a28000888f)))))) (q (q (q (q (q (w 0x2235cd930001 0x37e400040818102 0x11ee6bc800088ef 0x223ecb010001) (w 0x3844000448392e6 0x12b62a98000894f 0xdca257cb950001 0x3804000437385a6)) (q (w 0x133654780008963 0x20ba26fcebb0001 0xb4c74b44e585a6 0x143e4a3800089f7) (w 0x21c4c3890001 0xb4c00745139622 0x145e59c8000801f 0x228dcb210001))) (q (q (w 0x75c00045478ef6 0x15365d2800083af 0x22a7c7d70001 0x6040004551901e) (w 0xc8e19180008303 0x217fc2ff0001 0x206c000445f88be 0x159636b80008aa7)) (q (w 0x22c5c8190001 0xb4c3af419d833a 0x166632c800085a7 0x214ac2950001) (w 0x76c00045b18ee2 0x123c2d78a5c8003 0x53a0edc0230042 0x24f475c448f823a)))) (q (q (q (w 0x4a409187048c6b 0x6be03181ae8c6f 0x140e28185090025 0xb7231dca650821) (w 0x192e195836915c6 0x2982327c0ff0c59 0x12ca328c2090536 0x1d041ec86538d96)) (q (w 0x18ea32cc59b113e 0x24fc062806107b6 0x23145ab8445185e 0x146428f82b9115a) (w 0x37143e543db9a3e 0xe94501859b0c77 0xf6c36087090e6a 0x36f468f829f0a3e))) (q (q (w 0xae41c081bf0ca2 0xe9431d853687b7 0x2244cd463b9a3e 0x114672898f1192) (w 0x6e41d087bb19fe 0x1160398299035a 0x11468f851f0c75 0x166c3bf829b1006)) (q (w 0x1c2439a8e2f0b42 0x213443986c10d3e 0x18ee13a8558808b 0x2e122b1c3310ac5) (w 0x19764168835112e 0xc22339c61918f9 0x26233fc2550596 0xd2458e46858b72))))) (q (w 0x1e1c5a78b7c8d5f 0x8546314247848e 0x8562e285cd0602 0xc064ad88ef11a1) (w 0x108607080d50841 0xe9468b831516cd 0x1aee1c086cb0d6a 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1126006022265348148),(2,767548819398283230912360677397),(4,1026939476591665204),(5,163),(6,16913473704),(7,702645114753835061),(8,193522435334169),(9,14631420108),(10,12581242458806910828599),(11,68726255485013),(12,702641815212294172),(13,103366375022644),(19,210031417966639),(21,16711688360),(25,96725429056282854917644313),(27,8560320698774942154901),(28,15938549880221713530900),(29,95119098552372),(32,32039928803539492260003872),(34,8356979219047543057499888699220018),(41,1630351),(43,8191250689517230866567),(45,1026907036435193956),(58,386605299501656585157741767432309592686596),(62,3506413),(64,76472675419214035996016692),(65,103366039732276),(69,837764099563708551),(73,2150158270771006118245676664365100),(74,106398016389489633609809926),(76,97867541938228),(78,74356059200793092361044020),(84,12544200348019135275027),(85,414366901523873809),(86,954846144130785364),(87,9187302802008508219542),(88,4990017521405523742554347659223180),(89,95118292983860),(93,4612163446721495883801),(104,68723839262773),(105,106115557187636),(107,84122639949876),(109,86321663205428),(110,117108525670534),(111,117107988783156),(113,117108257234996),(115,84122639835188),(117,846774597487591476),(118,86321663090740),(120,103365100077108),(121,117107988668468),(122,1319612971311792194),(124,9798992004),(125,1121512867729973332),(128,846769649215381556),(130,92919806599220),(131,12282388532),(132,103915862532148),(133,3014763),(137,9187437916043837907089),(142,824242854582845526),(147,118209782145156),(153,30528992889942942473682949),(154,12550823988),(159,193522435866709),(163,959372834844647476),(168,139100906020916),(173,68725651243040),(178,414366904007229465),(179,549703714644382321117173522574),(180,7181353014),(182,125905424130100),(183,125905692565556),(188,62870636581019528467644549),(189,19647332181191590783664148),(190,210030746648646),(191,959350843269759108),(192,959367336950964276),(193,125905155432500),(194,972895729965277320),(200,53198639719288235845845128),(201,9076770979990500843605),(202,9445602264933461147793),(203,562996686222524445),(205,1026915284114505781),(206,1139547609419489332),(207,1531292598487629844),(211,139100905775156),(215,1261037034668236817),(218,138555176968360),(221,1441187618577653777),(234,86321931657268),(235,138548733771828),(236,51683221200928),(237,841892317138354110433968857093),(238,24093081694),(239,1153027618217369701),(240,1711554783766814797),(241,17613609744133712887069820607944384516),(242,1950141653927010324),(246,67074370494502),(247,1315106069726666756),(248,139100905906228),(251,9445872513898733871156),(252,8560158540048412770356),(254,103366375276596),(255,1107986123714625588),(256,851275997957562420),(257,100616321007668),(258,103363288014900),(262,32038674285319895036256262),(266,7969961814379738816679),(267,968391031027605556),(268,1153060604707446836),(269,105015575634054),(270,97868145918004),(271,2535529007418728673935261635379221),(273,7121289989798489170068),(275,67076987740207),(276,6308945952),(278,99140034744183044616429589),(285,14906410421716555046944),(286,972895729965277332),(287,194072191737948),(288,307041168638452088749129302044),(290,13577281054998996041744),(291,614076596539639133972722679824),(292,1139514621251829812),(293,1441187618913198097),(294,262472003120918832739019579396),(295,32946955232168386186657838),(296,138555311120570),(297,15681344921747711213615),(298,102266259734690),(300,1107986125392363572),(302,4612100396326712680468),(304,12102523347359526191174),(310,124807187562548),(314,124805576818740),(315,138554371571901),(316,15906668685),(322,1396146124410445839),(323,8191061518541202309262),(324,15790692176663706648590),(326,103366039478324),(328,999899734335553686),(329,767606847874518221259964350482),(330,7969961819875820380212),(331,65289927318511755197464628),(334,1581224),(341,66498041319243261519470732),(344,1117010918040322100),(346,1121514515990741025),(351,616559125230588916068828848180),(352,106115691282594),(353,1135012671898640540),(354,118208037281844),(355,9445872512250003554356),(356,12013690932),(360,869298640253255708),(361,574473093752404004852573700149),(362,9335047910074916995096),(363,119687567256957667055747104),(364,1866130252360779871084523250941964),(370,15238622994164391534662),(371,77380587498732847335899188),(372,7859114711802325475380),(373,1753256),(374,1153027618351751220),(375,1121500773101920308),(376,1031424931592904756),(381,100615448477828),(382,77682671357171964398723196),(383,7895895596213285339188),(384,15384998935372755279892),(386,104465886920854),(390,2892057),(391,108206830817327539433947234),(393,1585359438280826912),(394,1396149423549374486),(395,1657520382720884781),(398,104465886683271),(399,7010614031154278482062),(400,517249969381982002508687944186045084901422),(401,138546787024920),(402,6493974575658317258887),(403,116558702551133),(404,1139516821147631763),(417,68723839205405),(422,1000348642720429239515308302340),(423,2150158272886700103052871667474438),(425,1031427680103465012),(426,486424497910841376),(428,77378373745313420347080756),(429,9445872513898734166068),(430,1139514621251829917),(431,7895967656007152246870),(432,7342596869989313257617),(433,1031422181739896884),(434,32039670540121858879578116),(437,8117436673482284015668),(438,1031424931324395572),(439,990910129816936500),(441,7084410015748688412725),(442,1031417233669251124),(443,623991905946860888497117528197),(452,8449478085502699847732),(453,135802303709236),(454,77380587431177754084917405),(459,2150158270771006118239077379776518),(462,4612100382582011854868),(472,19647258394216945212882952),(478,13209309964186497179680),(481,8597155632980245651604),(482,51177306289150289321057413483997577222),(483,1612459094592331823),(484,32039670540121858879045636),(485,67),(486,7969961801733610037300),(487,75263823593770421912248452),(488,950348591616016516),(489,37782326446705681499455508),(493,3911007016939650719769),(499,1153060607123234868),(501,64987622045089563243847813),(503,116561924366468),(504,125358017388676),(506,135802303840308),(509,1031424930250530868),(511,864795044049289269),(512,626468995062080377695061254313),(514,13826056326),(518,1121500773102043188),(522,1153027619224346784),(524,76170886956420412948971689),(525,10330559516384881221654),(526,15053020595190753755202),(528,7563894739682481840262),(529,1139511321576022068),(530,4612109404625277739030),(531,932334193106534532),(533,702645110458195989),(534,15385147558008749203492),(535,74357129229051205573337238),(536,56497869158019043824780075128464867353),(539,7220787912409933663549492291813412),(543,9298280530967294255311),(545,92369177813025),(546,25636069431),(547,5608481308422950846488),(549,130307430523052),(550,1121518367436087446),(553,1914081523981139982),(556,1481734860644581396),(558,9076770979996205965462),(559,9335174003719872446516),(560,11363577191111498047513),(561,103364630306868),(562,1121512867729408024),(564,1712272),(565,1031427681043161140),(570,9187235204026988003353),(571,6420205617060791918644),(573,9113736533434378256436),(574,1139500876215558196),(575,1004422578101125288),(577,9335097462316006965300),(578,2150158270771006118245676664365102),(583,55314259894604987775352918),(586,609131789255712102256817397910),(587,770135),(595,9445854487954815524916),(597,1878056576125411364),(598,139102516387892),(599,139098758209588),(600,9334836220551800979508),(601,792313665182086847473310408736),(602,977399330800853158),(604,8191327264456335229081),(606,999917878962077846),(609,67103315912816914985099409),(614,1044961021926613044),(615,74961296977421648721526932),(618,945819136969262698409117540398),(623,614076596392092206830443364404),(624,8389435477),(625,262473816841689653508990771220),(626,586836777703774454947576315957),(637,5756068781163868618805),(638,117108525670452),(641,121510330744989),(643,139103053717710),(647,117110606028852),(649,86321663098932),(651,1031427678694064180),(653,1031441424602669108),(670,1868003),(672,67073900716079),(674,881516073602288685068421988404),(675,968374536339898420),(676,195719848296484),(678,846766900167876660),(679,824251650474549300),(680,74357387370869998001766452),(681,70126147123832480853164084),(685,8707894651364618567821),(689,15089999660526313381934),(690,959370085729984564),(691,3568500365629460897857599763771208290642616326),(695,972894627433259077),(697,10330320810210863775751),(699,35738154827808),(700,67103316025426146988507271),(701,609131485068645592466734481503),(702,35738154827801),(709,9298118361792853803060),(710,37480722248663321169739820),(714,193522435727392),(715,7637744768020833730696),(716,15385431289735223615540),(719,117661972529180),(721,202314233544749),(726,51681207705638),(728,117108995416116),(736,70126147137343280272146580),(757,193519214133277),(759,9335174015816043831444),(760,62569032400989367489888392),(763,193519751372832),(765,9076770979996205965495),(777,210013029621815),(784,1751936540138848260),(785,1878122546353291284),(786,1769950938648330244),(787,1787965337157812228),(788,454914145603813396),(789,1751958533056086060),(790,1823994134176776196),(791,3318039),(792,1842008532686258180),(793,725161459797631044),(794,633883637795498102418650144918),(795,963870935705747542),(796,76473745542069733964357766),(797,8560320682279046381620),(798,3547445),(799,68727664844894),(800,19948161548430509430849540),(802,3318025),(803,3350793),(804,3318029),(805,6247608620269245536853863315185714),(806,1769972931565568044),(807,122406174453910658544091140),(808,292764215704674336),(809,1072088114060582789600512483360),(810,3186967),(811,3252503),(812,2190762711011701841390668333096992),(813,1153060608666992819),(814,9298185933926387187766),(817,3449113),(819,3514649),(820,3547417),(822,6936818032816577216652),(825,9335174003718463176857),(826,3547421),(828,3219749),(829,3252517),(831,74355948493302104738513046),(832,180324470562821),(833,23690453086),(834,135800693096500),(835,2515281262251981731506388558430236),(836,1783483730447679532),(837,14942340130748496445506),(838,1819512527466643500),(839,1842030525603495980),(840,1932095922490621966),(841,3252549),(845,3350833),(846,3318109),(848,18135842874288826065534996),(849,247725469443760135),(852,1711436584052072501),(853,1153027618821652637),(855,14020088513048594522141),(858,3547447),(859,4612109392530649817113),(861,71946980553112359830469520481849671702),(863,74356907868128917054619815),(869,3547457),(870,1603336999258464292),(871,27716534334),(876,3481929),(877,28790276104),(879,14610298737421724516418),(882,105016045478050),(883,968379483135443008),(884,102762605791365006471888902),(887,193520220708881),(893,1396151622304178214),(894,563005484463398944),(897,69952773377026010453851045877095014422),(898,963850593599782998),(899,74356059173766546995822742),(904,46525130010744942251767831228198420505),(905,684627416702812184),(908,15385071001765033975876),(909,3449189),(910,3481957),(911,1121517267924459716),(913,3383655),(915,3449191),(916,3481959),(919,307042076661112988414421516337),(921,14352044306644888641580),(925,3481969),(929,1860053722890649650),(930,8389435484),(931,136354073264332),(932,1139516821281816738),(933,1531279404348096532),(934,9445872513899271258316),(936,25569361968),(937,864796143695265936),(942,3137877),(954,414348759582031892),(962,12544240880419607060505),(966,9076770979996205637767),(967,7261365111017629849192936530886700),(969,100067236438153),(977,1121514517668749490),(980,968374537145360519),(981,1950127362490720288),(983,680094123415511060),(987,1657393389127606289),(992,1711436584051908637),(998,999917328870719671),(999,999920074092650643),(1000,4611978782643293782038),(1001,50582837035040),(1002,91880723694654925561864201),(1004,117661972824128),(1006,1121515068900688019),(1007,7969754638899999875205),(1008,563017027993190429),(1010,46733807820825),(1011,959372834509135924),(1013,5302108192),(1014,534854477731978009061123129361),(1015,423385098377994265),(1016,8449613206687674122437),(1017,292764215905984532),(1018,14942245541958624911366),(1019,1261038133911388167),(1028,1787965337627672585),(1032,869298643609600052),(1033,1031430430090666036),(1034,77380587377132908953485472),(1035,139101174472756),(1038,1135023662652170269),(1039,123622995615119366364069913),(1040,6174547985),(1043,7047444454062500708488),(1048,68726255239228),(1057,107605171299158485925003268),(1061,1121518367436087502),(1063,57733181517058012800630920),(1064,609131789255712101698671927349),(1066,195720318328917),(1067,486444289657151543),(1068,382843353668198408),(1069,50582098542600),(1071,136349240836228),(1077,1387177408666705956),(1082,15385039467769401614361),(1086,117110270566547),(1090,14020088513048594620445),(1092,13135667103081949667360),(1094,103366039601204),(1096,1072082069062486778537545236501),(1098,2048756130504671438267559354736664),(1100,114860497212369227316109380),(1101,210013029818430),(1102,3416421),(1103,59380406698052),(1105,11363577188362316300313),(1106,11363577188362450542617),(1107,25636118587),(1110,3383607),(1111,25691961310803128658108438),(1112,3416445),(1114,30225580658762184805892100),(1117,1711436585125765173),(1119,1396149973036736534),(1121,116559507660869),(1122,3383679),(1123,3137917),(1124,84122774044758),(1125,68727664902236),(1126,981885336094474395),(1127,1153060609405583580),(1129,972883632652992648),(1130,24025800774),(1132,8389378096),(1134,2531613),(1135,15053020596840490975298),(1136,75263565078111625100664884),(1137,3137889),(1138,25703464992),(1139,3449141),(1140,382843356084150292),(1141,9335047914476721061916),(1142,1589817402068475933),(1143,3416405),(1144,454915245585637458),(1145,128105990357056),(1146,1002816059063645395572853194758),(1148,414377900465455124),(1149,27649605664),(1151,3514721),(1153,1441187619047702573),(1154,235851553144864),(1155,118210453495986),(1156,25636610142),(1157,3449173),(1158,1866192158128120523177374324523020),(1159,30528513198035832360173588),(1160,25636356179),(1161,25636610110),(1162,3014701),(1163,1860038327513047062),(1165,51681744683040),(1166,1441187619047604249),(1167,562985691710357536),(1169,1387137825576951828),(1171,564564735594736435668093165593),(1174,136903896260761),(1175,869296994543542434),(1176,1121518367436087494),(1177,66498484090646673965162650),(1178,11363577185613537116185),(1180,3137905),(1181,193522435358749),(1183,262470492037476332793191841836),(1184,9076622340864785694855),(1185,140754200232119),(1190,855784545856987271),(1191,1107989974219931795),(1193,77380587498732848208527522),(1196,64684615601715789875814425),(1197,3416373),(1199,7748434238013413949587),(1200,7748456756011550802067),(1202,855784546259771542),(1203,3137857),(1204,414377899525931028),(1205,3514709),(1206,1134990675222896664),(1207,14027382918),(1208,13208976764344660058195),(1210,1153060605445120093),(1211,25636331582),(1212,116010759012502),(1213,24696447015),(1214,15384967400829514850324),(1215,32039153918684608174850087),(1217,193519750979609),(1220,6896289168210393001981406527668228),(1221,118208439959606),(1222,2398346975799809458208),(1224,3726481021159518445573),(1225,1391681012522254396),(1226,208915598319645),(1227,77682671352606235182931997),(1228,1445688469291941908),(1229,53198639728292136364343429),(1230,111225750647485610037182530),(1231,180326282944580),(1233,30528513198035832360042501),(1234,7969754636151019479173),(1235,32040039443471537401085996),(1236,102770058244431842166153236),(1237,19647332230744382502076436),(1238,1819512527936544812),(1239,3449161),(1240,51681610170376),(1241,50582232760328),(1242,51681744388104),(1243,64685353331867150480482329),(1246,100616589467734),(1247,9298203974172413624516),(1248,186922681647181),(1251,563017029805113376),(1252,1387141674270367780),(1254,712789),(1255,963856090553622614),(1256,139102919516317),(1257,1441187618577842208),(1258,9335097462319832735908),(1259,23623073871),(1260,954848886466486293),(1261,10331045964517996699668),(1262,67102467358087024095707278),(1263,1153027619291414685),(1265,8389378140),(1267,11363649242107861958661),(1268,8188166206),(1270,128452943576994075776745538),(1271,1531270608053510173),(1272,208915598639164),(1273,563009333223718944),(1274,108207937653511455197610167),(1275,1026926273861558336),(1276,1026920778988101686),(1278,779215654804922503),(1280,19647332235247982129446932),(1281,193520221036569),(1282,67077457502255),(1283,1153058409375523029),(1284,37783433354935644885319712),(1285,968379483134885942),(1286,1612389281979482175),(1287,3514697),(1288,1950076232515354632),(1289,1108007568621101203),(1290,1531279404817883156),(1291,1531279404817883218),(1294,4706086072895540253909463344054357),(1295,114860497212360430753120276),(1296,549700692219197857197966205078),(1297,1135044009725173952),(1298,4612100396326712680473),(1299,2535571103424878000931334315761708),(1300,1026920776303419446),(1304,8117414171977224265868),(1305,51681408974873),(1307,140754200223957),(1310,76171514114190973104464028),(1311,14363033768),(1312,869298643609600157),(1314,2398346975800010735636),(1317,454914145604124704),(1318,180326685646918),(1319,14611406631726016380960),(1320,55529699713069),(1321,1182056566780730077102586186135167047726964742),(1322,66498188942734347585355909),(1323,28790276164),(1327,1139547611433074881),(1332,1265547233580154912),(1335,9187478468785342161058),(1336,414348759582015496),(1337,7121298999746992775313),(1338,105563585519641),(1340,9076798001593970188423),(1341,27808430166941764950343700),(1342,633901773084911518938060529812),(1344,24025980966),(1345,27716730918),(1346,19647332181193240051105812),(1347,761194658957279365),(1348,819740900330217526),(1349,1589817401732931613),(1350,8117526774611486359576),(1352,7464189204635852192345382134956076),(1354,136904768676053),(1355,8117414157133615890579),(1356,62870636653085369849487502),(1358,824245053740425349),(1360,106115556941876),(1361,117661972496408),(1362,9076770979996205498505),(1363,62266173671216612128178312),(1364,136904768675993),(1365,7674552683927042113669),(1366,7600851279873414643848),(1368,972861642219069576),(1369,1711436586065633372),(1370,999917329071923353),(1371,1711436586065240109),(1373,32040039443471537870987308),(1374,14647012062339038109700),(1375,66498890031626627761455238),(1376,196819158556719),(1377,1121500773102272665),(1378,58337201673477412225163406),(1382,12544348966810663755796),(1383,6308741168),(1384,12886237208),(1385,3137895),(1386,22884679688),(1388,1878056575655247892),(1389,1117010917370028164),(1390,74357129229057799958372487),(1391,14647097636781151133702),(1392,1153027620096721041),(1393,7895909108658213396501),(1394,4612068869480053448724),(1395,4612068869479717904404),(1396,47834259046422),(1398,16644751572),(1400,3468402263757861158932),(1401,563017029939372061),(1403,59380406288420),(1405,136349105725449),(1406,972865490711134341),(1407,14094452012776959737950),(1409,6247229765882061438279230744051718),(1420,27918090278),(1421,7859245309593845407878),(1423,1012719580079057849254460727304),(1426,24025800742),(1427,25636233278),(1428,720660062952104071),(1429,1720571882519052382),(1430,1139531664621265005),(1431,6494006103054195196039),(1432,53882378502182),(1433,954848893111279751),(1435,24092852286),(1437,70126147164342885991891080),(1438,972878135564640404),(1439,1130533264211607716),(1440,1135032458745126981),(1441,140754200363191),(1442,1139540462862303411),(1443,24696889421),(1444,3023129),(1448,3538992),(1449,25994340335139282386731012),(1450,50033483825184),(1451,1396149973036507155),(1455,186923084324932),(1456,193520153657373),(1457,193520154091552),(1458,262471398990104467993576652804),(1459,307041168527758110209454997532),(1460,1026918033095172228),(1463,136354408882380),(1464,74962477587087005037723798),(1466,1139547609352380569),(1467,14094969936079956181086),(1468,1720545485649223727),(1472,9187509969790390550692),(1473,3137817),(1474,195721459179588),(1475,195729983045699),(1477,1711436584052031547),(1478,136353871487108),(1479,210014908588079),(1480,6896281739058667973788143892611076),(1481,874052166588616535034426499080),(1483,1396146124343336982),(1485,1711436584052072507),(1486,487335526858807100765346316784132543406100),(1488,1612482187222442016),(1491,168797668150216573936684183442075429158916),(1493,4501298320949949734937),(1494,990910129817288852),(1495,25636585551),(1500,25636397135),(1501,990910679572783251),(1502,111225750647477912113365036),(1503,972895727079120967),(1504,25636094011),(1505,76170370389032406965518484),(1508,262463237744553761984097697801),(1509,208919893876828),(1510,614092616614777675253462270102),(1511,74961592143371466979074180),(1512,66498853138074699540144136),(1513,1531274456948449348),(1514,19647332235236435579551764),(1515,1139547059999326365),(1516,76473265944715673285705885),(1517,9150557956290641444996),(1518,306262368525139976),(1520,227057339187262),(1521,70126147137343278460076165),(1523,1531339877957410884),(1524,21542518846),(1525,13208868674655000641574),(1526,8412688192243149996164),(1527,972895727750684808),(1529,1616826354777866278),(1530,1824016129577287746),(1531,1783483732930953282),(1532,53881573171255),(1533,1121517267924459668),(1534,27717328997),(1535,1004420928095387712),(1536,14027423943),(1537,122113314174702019414515744),(1538,1134986279256334361),(1539,423355958836756488),(1540,1135007167897313334),(1543,9076798002144061079635),(1544,19647332235249081641074710),(1545,423388948212514836),(1546,27716960318),(1547,23690428510),(1549,7674638264415596716172),(1551,6493974569610130817159),(1552,7305658333200229924999),(1553,194072191680574),(1554,13429788191944442880044),(1556,130307430326404),(1557,2695489),(1560,22013337668),(1563,56497869158021764166160151371535556628),(1565,140754200223897),(1566,193520354926609),(1568,8389492828),(1569,626464157034187868781952508037),(1570,1153027618351849617),(1572,7121289985950399873177),(1573,3481837),(1578,968366289130283062),(1582,1139547611432943809),(1583,7969961814377993674887),(1584,74356907868128918732193926),(1585,9076770979996205498502),(1586,14905446628856175190060),(1588,118757524643975),(1589,24025776207),(1590,6174408736),(1591,2891884),(1594,972895727750684820),(1595,119860593524904),(1597,9335178527112722612397),(1599,756691059329900678),(1600,5903665252851260727429),(1601,6457112614906776092808),(1603,9076770979996407218326),(1608,8560320671284534255752),(1609,1139547609352544449),(1612,8188166238),(1613,990910679573217349),(1616,180324470562833),(1617,13023815693936053395461),(1619,435607954788752551008007783661828038639622),(1624,68724644610080),(1627,1387141674270367764),(1628,990910679573217413),(1631,1261043631469543444),(1633,1531270607113789465),(1638,11363577191111095369757),(1642,14905446628856040955950),(1643,1950091627557437460),(1644,1121514515453911188),(1646,262470492037476332793527459884),(1647,9445602263832808669337),(1648,136349105791005),(1649,1589817402269605913),(1651,1445702214193750041),(1652,972894631594926228),(1654,25703497798),(1655,9076798002144061571207),(1656,8191327264457945718919),(1657,999917878962151559),(1658,1121518367436087431),(1659,136904768684247),(1661,16913301571),(1664,1121522215793647785),(1666,9335025395928627650713),(1667,1139528917520195737),(1669,1153060607593439420),(1670,1130525566757953671),(1671,11806208975238779346969),(1673,119311306506264),(1674,1396151622304153622),(1675,1396151622304178198),(1676,24696594449),(1677,9076798003793396162695),(1679,6308741152),(1681,1441187619047702557),(1684,972895727280881800),(1687,136904768684215),(1688,88520953921552),(1689,1153058410315030681),(1692,972885831676248197),(1693,92369782513692),(1694,8560113505701406646407),(1695,972861642218995745),(1699,1121515609998917656),(1700,1116979029519540358),(1701,1747451633954234372),(1702,210469454010749894714980565017),(1703,6494042131851214160008),(1704,1031444175731146949),(1706,1878069769795043388),(1709,9335169523761758601404),(1712,5839003673),(1713,210014908719159),(1716,8188051488),(1717,869295345141883030),(1719,100617059377302),(1726,25637412986),(1728,6235720156976914792583),(1731,7969754634501483577489),(1734,32039855016569794759639046),(1735,76472675441733133644497041),(1736,761194658957254801),(1738,972865490711109768),(1739,105015642783906),(1740,864770297587572761),(1741,841870561897736514734740119572),(1744,37782953658532082238308398),(1745,193520355254289),(1746,180326148710470),(1747,5903665252851260653701),(1749,7969961814378463568008),(1750,15089819494548301324294),(1753,1315079681447600149),(1754,968361891083747464),(1755,968378385771577497),(1757,123315045764143296235012162),(1758,35738289045536),(1759,3375152),(1760,1121518367435964569),(1762,15089914069593136472110),(1764,13826056359),(1766,1315106070867517444),(1769,136351724003460),(1770,1116978479696093205),(1771,1121531562515169449),(1772,6308626464),(1773,68724174864422),(1775,10330469431197724491796),(1776,8191142590481790320782),(1778,454910297112059933),(1779,1116985626589282441),(1780,391859901187940377),(1782,423388948212629524),(1783,77380587539282836839481501),(1784,67102467358088673363148942),(1787,25569501246),(1790,27649384465),(1794,196819158491183),(1795,100067437764742),(1796,8560108998253152895110),(1802,202317387800623),(1805,3023157),(1806,1112516666678870180),(1808,195724143591525),(1809,7748182558004378719778423032963116),(1810,292766962805800977),(1812,9445854497300798931096),(1813,1153058410315161769),(1814,1153058409174204585),(1815,175926223028241),(1816,762659319474267695125717221380),(1817,837766848812695697),(1819,307041168638461097597651427356),(1820,6308765713),(1821,7248527392),(1822,77380587498735597725696160),(1824,762659319474357768217977626628),(1825,960734561463297070718536327172),(1827,756690509506453525),(1828,9445872513899338244253),(1829,262470492037476332793661743148),(1833,1661864000788856880),(1834,122113314174702019548717088),(1835,85772108046369),(1836,22012354628),(1837,50581897461777),(1839,6752314572629116993681),(1840,176479804309566),(1841,1842030526073356337),(1842,124807321936022),(1843,100066832949311),(1844,1396198901975277621),(1845,51082871952001190483689488),(1846,1139532216055480488),(1849,135252212474006),(1850,7305671852795540676743),(1852,8191286718314249896081),(1853,62568921720526574835605640),(1855,1139532216055480348),(1856,1387141674538803220),(1858,14905446626656480772125),(1859,8117526762517664342163),(1860,96725429056282854917668884),(1861,92368640942129),(1862,6235747176925075923015),(1864,116011228913830),(1865,71335183677959147806695588),(1866,87),(1868,1153058409375506585),(1869,122113314174702019078783005),(1874,15089733919008555704326),(1875,7121289985950399873184),(1879,85771571175457),(1880,2150185509078721655943255445323820),(1882,14094285368043391729814),(1883,4612240021110173220910),(1886,14647097639530802880533),(1887,24025423879),(1888,1531274456545263635)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2649128 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe0460885a91755 0x2d43348dde8d7b 0x147c2f5893e8da3 0x197c4568917172e) (w 0x2f5465f833f065e 0x1c5405a884d10e6 0x6fc368876912ee 0x1eec0bd83810f76)) (q (w 0x2d9a0bdc381016a 0x2e5c18a85af033e 0x197c47788ad05f2 0x32fc542825b0cc2) (w 0x2d427e886517aa 0x67e0b581bf10e6 0xcf419d88eb10f1 0x1b465fa8534862b))) (q (q (w 0x227a36bc6850bb1 0x2a02370c53b07ba 0x1bec35881ed0e52 0x87c12e46e38702) (w 0x17cc30e421f89e2 0x1b5c2db83c284bb 0x344c0718d331d32 0x5c43843c38262)) (q (w 0xf0c43284a709e2 0x20f443b825d01a2 0xf0e2708d4684bb 0x1b5e71585d910e2) (w 0x22444e487331a95 0x102376c0cf0c7a 0x21cc0dc86f38702 0x6b459446f7909a)))) (q (q (q (w 0x1c1441086f30efe 0x12bc0d381d50202 0x213443986f70f76 0x7540e180808203) (w 0x40427384f30f76 0x143f9893e8203 0x22b44628b271782 0xe0437180450412)) (q (w 0xae4098884d10e6 0x1be608084e909de 0x3f473a8a870e09 0x1b3c6c88d1707e6) (w 0x114103877f115a 0xae41c086e31cb6 0x1be408086f70f76 0x11612e8879107a))) (q (q (w 0x36540ac80e90e09 0x3a603981c918d2 0x40615181c11b79 0x404074c0e90efd) (w 0x351c432883d0702 0x11643b8131008a 0x1d5c39d87b701d1 0x21942c0833d0bfe)) (q (w 0x3404438883d09c2 0x56643b80451056 0x44c07287ed0efd 0x21940ac84f90f76) (w 0x21c441e833d09c2 0x21dc022882b1a02 0x34144cb87ba8227 0x4645608979074e))))) (q (q (q (q (w 0x229c1fe8207041a 0x1c8c46288d5164a 0x34643a087350d96 0x14ec43982a30382) (w 0x34044388a511286 0x20ac43b811310f2 0x3a6074883d008a 0x361c0e789a50239)) (q (w 0x70c1af81568227 0x38e428a87cf0232 0x13cc3dd81130efe 0x334474415989ce) (w 0x20843bf81130f76 0x3a443283dd02b2 0x20f443b8d0110e2 0x2672074c0451056))) (q (q (w 0x136c2d5811398d6 0x1c8c39d817313de 0xf741eb867511de 0x1c5438587090e1e) (w 0x213429b819712d2 0x33419d81b909e6 0xc2c72f822e82b3 0x123c06a87050426)) (q (w 0x73c03987e3023a 0x27f40cd425d953a 0xb2c7198d3d0ad2 0x35438282130616) (w 0x97454e811d091e 0x5643dd81cf0fc6 0x3a40988d4700e6 0x20f4022882b0b96)))) (q (q (q (w 0x1b9427241cf90ee 0x1d3430286090b26 0x253410982d30ba6 0x2cec3a98d3c84bb) (w 0x16fc2e1825d0ad2 0x1c14109894d0616 0x172c3f1814b01aa 0x70c247425d823a)) (q (w 0x351c278887904ba 0x3a40e784e70262 0xb4e43b80451056 0xc2c107835d152d) (w 0xb4c1af814d059a 0x139c278887904ba 0x3a46a385cb0fc6 0x4740e7813110ee))) (q (q (w 0x20f20a6c0451056 0x5340e7877f1042 0x53408c8a86829b 0x1eea0a6c0451056) (w 0x3a46a3814d02b2 0x3a643b883d0262 0x39c17f811d1281 0x4740ff414d820e)) (q (w 0x172c074814d0a9e 0x11643b80451056 0xb341af40e98446 0xed41d6814f0612) (w 0x35ac3a488790dae 0x21dc02281310fc6 0x1522074c11901d2 0x52440a411d8e3a)))))) (q (q (q (q (q (w 0x32420a4cc5d0c32 0x35ac3838871055a 0x52c0a285d309c2 0x52443c86d71a8e) (w 0x21dc09887e301d2 0x3944e74145808a 0x13842c088651882 0x514680814d90e2)) (q (w 0x1f8c074814910f2 0x532074c04510ee 0x3afa0a2c8771bae 0x1ba40a4c91315a6) (w 0x146428f801519ba 0x31044f185890b0e 0x2d40a28d4709e2 0x21dc098884d10e6))) (q (q (w 0xd4a0a2c0e91056 0x3afc19586e9000a 0x1ad445887270bfa 0x244c3b487610ec6) (w 0x146428f801519ba 0x31044f185890b0e 0x375c6a384f10bc2 0x20ac098884d10e6)) (q (w 0x3a60a2887701d2 0x21dc43881310785 0x31042b7889e829b 0x5342c084e110ca) (w 0x51407488710a76 0x3a4339887881d3 0x3a602288770fc6 0x21dc02287e30ce5)))) (q (q (q (w 0xcac6aa8760828b 0x337466f83d51226 0x162428c851f0aaa 0x10cc46589e30afe) (w 0x3a646a3841909e2 0x77c43885691c5a 0x4c442687e310e6 0x172c41585b5008a)) (q (w 0x3a40a288790bc2 0x6dc0cb414d90ee 0x3643bf87bb10ca 0xd7c03982ff01aa) (w 0x114469815300d6 0x5342e8814510f2 0x38220a2c0e910ee 0x232408b835f0fbe))) (q (q (w 0x17442e581450222 0x3a443b814d0b9e 0x11640180450396 0x1e12074c24903f9) (w 0x30143d341118792 0x516006880a822f 0x11fa0a6c0430c61 0x39b455f41598a4a)) (q (w 0x1304293812b024a 0x172426384791262 0xa6404d41979016 0x1cd468c85a10ee6) (w 0xac3fd88d50e46 0x11246a8843d100a 0x39b4202849f009e 0x11e4292852702b2))))) (q (q (q (q (w 0x65c02983f3098e 0xbf451b409b9016 0x11e40cb809b097e 0x17cc40585c9098e) (w 0x26e175880b036a 0x28ca0a2c5f30289 0x132c1068791053e 0x2a0c0be830f0092)) (q (w 0x229c40588070e46 0xe0c1bc860f0b4a 0x1854733812d0702 0x9942ce41979006) (w 0x6d619c829f05b6 0xe6c2488c250b39 0x38c416e82df0052 0x34ec0a94029836a))) (q (q (w 0x2d406487910996 0x1a24398867b0052 0x1cd466681b50d1e 0x10340cb869f0dd6) (w 0xde41c18e67025a 0x185445385a90b4e 0x200c40588070c1e 0xa604d88011d2a)) (q (w 0x157c024897b0419 0x201c2d285e91502 0x85435f41cf85e6 0x172418283090b8a) (w 0x35a20efce951006 0x202c2658791037e 0x73c0ef82159006 0x1cec3b187271016)))) (q (q (q (w 0xa743fd80290eca 0x73e29f81451d2a 0x157a0efce951379 0x347a111cb3112fe) (w 0x27045de425d837e 0x200440382230b56 0x1c9c3b088ef0136 0xa43b2873b0ec6)) (q (w 0x1eb2111c2f30a7e 0x31a40ac8b3d0842 0x1dcc6b481ad0372 0x5663e484b90202) (w 0x92412a816f03f9 0x5643c8846104b2 0x1f2418885e9042a 0x202c2e4809b1002))) (q (q (w 0x5643c8416f9006 0x182c2ef8215123a 0xa6c2bf83a30656 0xde40b782231c2a) (w 0x1b2c40181df039e 0x1d9439d87690c7a 0x203414e87fb0052 0x56629f81451d2a)) (q (w 0x32415b8ac30f21 0x4b420682e3036a 0x99413383a306f2 0x202c0ac829f0b3a) (w 0x1da431e86cb1006 0x1fec01487650e76 0x26c4008e95053a 0xe8a0acc53f028a))))))) (q (q (q (q (q (q (w 0x5be14f859d04ce 0x1cc43d68dc511c1 0xe842998c2509e6 0x201c71787730b42) (w 0x200474a88030a7e 0x73e2cd816f0136 0x1eb415f86ed196d 0xe9474581ad1a46)) (q (w 0x201c3c881cf0746 0x200474a88030a7e 0x1b2c0b7863d0136 0x399c2d6820904ba) (w 0x1cec47f81590ff2 0xa43b487650ece 0xa743fd880b0a7e 0x228c0d34159828a))) (q (q (w 0x183c57f85a90656 0x1dc076818a839f 0x19c08f814e83bf 0x160648004842b) (w 0x24b463f8cf118ed 0x6e43c887ad0996 0x10cc37982b5037e 0x201c347858d11be)) (q (w 0x1fec04d88010ffa 0x88e00685f30056 0xa7c1338e530b41 0x88e01587fb0446) (w 0xa7c265891d0f21 0x270407e893f097a 0xfcc2d485a705f2 0x23bc46286cf1ac6)))) (q (q (q (w 0x1cdc39a86cb0d6a 0x399c111859b0e82 0x1fe4405802b0ff6 0x26c40087fd100e) (w 0x132c22183548447 0x365c20689f50672 0x17343e48257053e 0x1c8c01587fb025a)) (q (w 0xad214ec59b0e6a 0xf5c2fb8493016a 0x1a3c49f88df057f 0x1cfc47788ff053a) (w 0x1ff4403859b0e6e 0x12e214ec09b1002 0xc0420642d38996 0xff41bc839b0fea))) (q (q (w 0x11d40208c6d0e16 0x163446f83d71406 0x1ff4403868d0d1e 0x342f9809b1002) (w 0xb6e01587fb037e 0xb6c14f82670aed 0xa741698791037e 0x88c096802b0ff6)) (q (w 0x146428f880b0447 0x99e0ac853f0a2a 0x23fc4ce84ef057d 0x1d943b388ef0e76) (w 0x1fec2f988a70ec2 0x147c405802b001a 0x26c40087fd0a32 0x1e441f98dc0853b))))) (q (q (q (q (w 0x36f439a81bf0d9e 0x1fec1c1829b0b42 0x25ec54042bf8056 0x145415f880a85a7) (w 0x56429f829d04ce 0x99e1eb840882b3 0x9fe5c7827f1501 0x172425f82fd0975)) (q (w 0x26c0ac8a3e853b 0xb6e19d8a4482b3 0x88a175cac10f1d 0x145428c88a7057e) (w 0x202c01587fb0052 0x3a544018709118a 0xcb418087608053 0x2d415f8223114e))) (q (q (w 0x200c01582b50ff6 0x146428a85371d2a 0x31dc22780290a5a 0x51440685050a1a) (w 0x20040ac84e70a7e 0x1ba2111c80b0136 0x23b418942bf95be 0x1eb401587fb0372)) (q (w 0x88c405809b1002 0xbf61c08d228447 0x108c15a86f30ff1 0x139c3fe880703aa) (w 0xac3fd809b1002 0x1fe41bc8550856b 0x1eb40dc86f30082 0x139c3fe8807056a)))) (q (q (q (w 0x1724111880d02b2 0x20040a28e951006 0x202c01587fb0136 0x231428f81968447) (w 0x14fc29b87090052 0x51474a815909ce 0x1fec1118791037e 0xbf2014c80b0056)) (q (w 0x35f44b8414599ce 0x214462a41598b4e 0x1c9c46a83f30982 0xa7428a860f0ec6) (w 0x182c30685bd0bbe 0x1fec2e48029100a 0x24fa111c5f30056 0x146428f8b47062e))) (q (q (w 0x65c39d83bd114e 0x1c3c3658723118a 0x1ff440387150e12 0x65e01488050a76) (w 0x215ac51f1521 0x368c03240018bda 0x189436f8643133e 0x102402180bd15be)) (q (w 0x10e5af841109de 0x65e385889d032d 0x227404181e70a91 0x16fc2ef86110ec2) (w 0x139c5fa860b135a 0x16140cb8a030a6a 0x69c44f857f0b06 0x1ff4403800d037e)))))) (q (q (q (q (q (w 0xac3fd88c30952 0x2aa43c888050a76 0x26c40580290ada 0x1d842958614832f) (w 0xcac529897d148a 0x1ff440384e70446 0x1fec528800d0952 0x201404d88010056)) (q (w 0x2fe2006c7910052 0x146414e893f08da 0x3444a85150a3e 0x399c37182090416) (w 0x1ff44038d2f0ff2 0x1fec52884e10952 0x227c2c1857f0056 0x201429d809b1002))) (q (q (w 0x362e485d50052 0x32111c0c909c5 0x201c11187910996 0x201404d88010ffa) (w 0x65c01587fb0052 0x26c461880b0ada 0x25a2006c029100a 0x3451f4197816a)) (q (w 0x2aa4723400d8136 0x200c006809b1002 0x230c2b688e91d2a 0x26c4008029100a) (w 0xac3fd800d0f5a 0xa6153800d9016 0x1e6a015c8c50889 0x3c204dc9d90856)))) (q (q (q (w 0x564246429d820a 0xa9e0e4832482b3 0x14a442f84571555 0x6840d4816302be) (w 0x6860ee88d482c7 0x28541ee811d0de1 0x181c2258608823b 0x9e613c818883bb)) (q (w 0x217a17fc3871829 0xc3e006806f00d2 0xc1a189c0ef07d5 0xdb40064353909e) (w 0x2314540861086ab 0x7d4006435f8e46 0x321d1c27b06db 0x7c0a643a788d6))) (q (q (w 0x18820a6c4110812 0x2f321d6c0ff0206 0x302441443b58b8a 0xc9c40e87c4877b) (w 0xf0e5448828864f 0x22621f5c1b70a6d 0x3220cc8ef1162 0x27343bf407380e6)) (q (w 0x16bc53d44218efa 0x377c32f88ad1a2a 0x6c627980c30362 0x2e047198e5b0841) (w 0x81c17a800d02da 0x6c427981510fc6 0x69c2cf88170fb2 0x54643280451546))))) (q (q (q (q (w 0x17ac0308abd149d 0x199c47f8143027a 0x5ee0cf817a8363 0x67e20f84290a21) (w 0x2f541f183e50499 0x107e40b888c85eb 0x2e020ecc1d915e1 0x93c103887102da)) (q (w 0x2f0413f859b1502 0x1c8c462873b0c22 0x1464384870f0532 0x6cc68f853718da) (w 0x12b428387bb089e 0x34022879d109a 0x6fc020442189ce 0x21cc268819d107a))) (q (q (w 0x2194022879d109a 0x1061bc842109ce 0x219425386e110e1 0x1b2c687419d801a) (w 0xcac3dd859b0e82 0x18240fb883d0afe 0x1e74020835b0c0a 0x20f2020c379008a)) (q (w 0x183419588171a1e 0x1b2c39d859b0afe 0x1eec30887690eca 0x1143ce84ad0842) (w 0x134402085df06f2 0x11402085b30bb2 0x83c11080e88083 0x2d0c2e58107060e)))) (q (q (q (w 0x8860228e2881d3 0xb1e163816d07e9 0x15fc3618623119d 0x67406185a71a1e) (w 0x20f43dd8bab0702 0xb1c1958817034e 0x1143ce88650442 0x3402080e91056)) (q (w 0x13dc242419d8fc6 0x17a40b28dbd0a3e 0x2eac1c0825d0bce 0x205c124883d04fa) (w 0x20ac42688730656 0x6cc3f1804101d2 0x340ce84ad0f76 0x27a2110c0450f3a))) (q (q (w 0x182430685df0afe 0x676110819d0842 0xab449785ed03b9 0x6741c0883d0772) (w 0x20ac11082c71c56 0x343f1804101d2 0x103400d86368083 0x3a61bc83811056)) (q (w 0x365c17782fb0819 0x7f400d803b033b 0x269a110c7e31056 0x2d1c0b786151782) (w 0x1ad439d86c10ed2 0x21c417c86b1115a 0x223413e816d056e 0x21cc0bd84b101e2)))))))) (q (q (q (q (q (q (q (w 0x88407487e3109a 0x20f4022879d001a 0x24fa0b7c0410c32 0xa7c39b817b968e) (w 0x93c21b8af7113a 0x14ec4bb8bc1164e 0x2354746877e858f 0xbbe36587270376)) (q (w 0x39d428981b10f75 0x23543bf820707e6 0x1b2c39381bb164a 0x21cc3b487630ece) (w 0x6ee05a81bf109a 0x8146eb849d07dd 0x9b44ea80f10ab2 0x15a40b6848307ea))) (q (q (w 0x215c14f8eb0840b 0x194417dc24f1b7a 0x25dc5e08b270b52 0x213443981bb0c22) (w 0x1143ce80e9037e 0x1d8c10882ee8377 0xb2416380f90ed2 0x223413e81e7020a)) (q (w 0x21c40dd84b101e2 0x8840b780fd040a 0x1f8c426887301d2 0x20f400680450f3a) (w 0xb1a074c0410c32 0x5be1c08d0f12ce 0x20ac2e5863704b1 0x79c0b6887102de)))) (q (q (q (w 0x1e7441e884d10e6 0x1eec13e832b008a 0x6ee2b4855682df 0x2c9c0dd82fb10e1) (w 0x179c2f486c1118a 0x20ac1c08bab1a1e 0x2134439820304ea 0x80e022879d037e)) (q (w 0xbea0b7c10502dd 0x17a436088c5164e 0xe045d58d0f0bce 0x12746eb4205837e) (w 0x5440dd855d0b6a 0x16a4438898d0ad2 0x21344398bab040a 0x80c022879d037e))) (q (q (w 0x9f40d387bb02de 0xcac30087e30492 0x10430c883d01d2 0xb41a94151801a) (w 0x20ac2e5820f033a 0x5bc101810902a2 0x9240d3827d0f76 0x3a4195860103e2)) (q (w 0x1f8c0208619107a 0x17ac2594041801a 0x2a0c074c6c90e2a 0x4f432f86670cd2) (w 0xb2c18380fd040e 0x6fc12a8373015e 0xe640b583ff0182 0x222436841098b96))))) (q (q (q (q (w 0x1b2c44e88ff0476 0x2c9439687250e56 0x81c2b488710a76 0x2134439822f0472) (w 0x546022879d037e 0x50c333866901d1 0xabc0a8805d180e 0x21cc712877f0212)) (q (w 0xcac0df87e3109a 0x9c4022879d0182 0x1f8c42688730212 0x20aa074c0450f3a) (w 0x1e740b580e912b2 0xf6a074c399008a 0x1e74020884d10e6 0x3243504109808a))) (q (q (w 0x1dfc0318bdc82a3 0x3bc2528c4307aa 0xadc0a888650a16 0xc1c74880fd0c6e) (w 0x172c10783951ade 0x1eec1ae81091056 0x1e743f181bf01d2 0xcac020800d008a)) (q (w 0x24fc15d864a81d3 0x2d842f5825f0a3e 0x1c542d0859b0a6a 0x1994334895b0e76) (w 0x10442688730cc2 0x6cc3f1874904fa 0x3a441e83690f76 0x652084c0450f3a)))) (q (q (q (w 0x4240d7877f0582 0x1f8c1ab83670c32 0x20f41b487bb0082 0x3a6022879d01d2) (w 0x1c542cd89750a6d 0x6bc33286690e76 0x2b843dd877f0366 0x1143ce87e30d56)) (q (w 0x18640748041001a 0x134468088708213 0xf6c41584870446 0x21cc42680450f3a) (w 0x6562c8840082df 0x7ec3328c4b0ab9 0x3f431b813d07da 0x1143ce87e3015e))) (q (q (w 0x142c5f1419d8ad2 0x67431b80b515c6 0x20ac0df87e3015e 0x2194439884d07b6) (w 0x42441e804102de 0x342b480450f3a 0x7d47498194815f 0x15a468080af0b22)) (q (w 0x1e741ed882b01d2 0x2194439884d008a 0x104084883d02de 0x2e7409e40af801a) (w 0xa6c334863d0e46 0x280c63687150e12 0x2cb46b44195837e 0x26b460a419d9c76)))))) (q (q (q (q (q (w 0x12cc5fa85df0d82 0x19642bf85830c16 0x6ee528853b033a 0xc542858ae30329) (w 0x2bc43881bb09ce 0x21cc0df816f10ca 0x20f4074800d109a 0x1143ce80410212)) (q (w 0x2be0e48e788083 0x32074c1050019 0xec00641058472 0x5be035800c8213) (w 0x320cac11f02ae 0x72c0ca41bb8ad2 0x7260b6800c832b 0x2620fac5c51119))) (q (q (w 0x36d2101c0d70592 0xb2420f42058396 0x60c2a6422181ae 0x7441ac836a8307) (w 0x186c19381d51542 0x754040422389ce 0x3e408f8d808103 0x8e61108817053a)) (q (w 0x2c624856b03f1 0xacc19241f980d6 0x9b42ad827a84e3 0x31240fc803b0b22) (w 0x15ea01dc8170016 0x6141e68afd00d6 0x2c4f181cb0236 0x21fa0fcc5c90996)))) (q (q (q (w 0x51c0fc886d002e 0x1ac07c41f9808a 0x17246eb406b95fa 0x1054408429d8996) (w 0x379c26f81cb19be 0xdd40b6829d0c36 0x11400585f303f2 0x24bc01d80f882db)) (q (w 0x205c00588130306 0x338201dc1470442 0x75407c87c304e2 0x14dc0d6823901ce) (w 0xec43f85990e16 0x205c5ba822110da 0x1140a3816d03ae 0x1f0c0e880808077))) (q (q (w 0x51c5ba886d09e6 0x132c14a408189ce 0xec0408223064e 0x151201dc147008a) (w 0x32040c90b0e36 0x8bc006403b8076 0x5b63918c6a828f 0x27cc2d287091d6e)) (q (w 0x13020c1c9c70a6e 0x47c0aa804f03ea 0x7e00f806483eb 0x32032c5bf1119) (w 0x24bc00641f99bae 0x27604e800c8443 0xb92111c46510d9 0x3a5401d422f8e46))))) (q (q (q (q (w 0x8e62f086ae8077 0x46c0c287dd00d5 0x1f72035c4cb0396 0x3208ac4cb022a) (w 0x1ae74a804500d6 0x320c2ce950089 0x85442f4235846a 0x46c64081d5058a)) (q (w 0x13e40d989c6842b 0x2adc175891284e3 0x22c439188c51176 0x13d427587370e6a) (w 0x160429d8c410b36 0x13d462042958bc2 0x6e400c429d8b0e 0xc7410e8d968033))) (q (q (w 0x11dc75742c7820e 0x1b4017868504b2 0x2b440d680e7029e 0x39e08c83990262) (w 0x32172c5cb03fd 0x3a543dd42eb8f52 0x6463487c30996 0x39c0ea80d71d5e)) (q (w 0x39ac00640198372 0x640e081b905e6 0xe54043816281af 0x13241748787058e) (w 0xe640988ad1020e 0x6b40a9814f0382 0x35c08c801905ca 0x1e1c10a84ce81cf)))) (q (q (q (w 0x6417280d701ce 0x6608c81ad0382 0x3206bc10705d5 0x6fc3b540e792ca) (w 0x2cbc5b481fc8233 0x804178807913fa 0x9646cb80ed088e 0x172c20682e50616)) (q (w 0x41c0df8ad10f4a 0x4640b581ad0732 0xc1a0b1c0190382 0x365c100802f1906) (w 0x874446809900ee 0x1e9422387130b96 0x6fc0b5810715a2 0x4640b181290246))) (q (q (w 0x640d683990382 0x58e109800c8253 0x395a109c10903f9 0x182a00cc0190252) (w 0x8cc0064129967e 0x8764c48854842b 0x33ca119c2cf0651 0x4b431b42c78a4e)) (q (w 0x4660e08118859f 0x1c1a091c12312c1 0x71c0b342e59ce6 0x4ce067813282cf) (w 0x15e2174c5711311 0x6fc54242eb811a 0x24e12f809285df 0x32063c0c703b5))))))) (q (q (q (q (q (q (w 0xabc00641db855a 0x7ce0f9800c84bf 0x32156c2b30019 0x89400642a98552) (w 0x1c6038800c844b 0x32037c06f0019 0x83c006406980d2 0x846108800c841f)) (q (w 0x320fdc1fb0019 0x8c4006422b8456 0x3611b800c8463 0x290211bc1c90ab1) (w 0x262c18283b7041e 0xabe179812d071e 0x3b0431642b3855a 0x29a458f42f18fea))) (q (q (w 0x2fdc29742fb86fe 0x1a9c4b58cc30872 0xfc5a98627114a 0x2a2c18086610286) (w 0x229218ac0a70192 0xc545a9817511ba 0xc043308143007e 0x243218ac0a70192)) (q (w 0x8c00e82d90b5e 0x239c4d4401d8042 0xc540b986711216 0xc043308143003a) (w 0x147c30b401d8192 0x242c4738e41186e 0x3243378671118a 0x10e416b42d9870e)))) (q (q (q (w 0x18b474283870fca 0x1a241c38b550c4e 0x1baa180c333068a 0x104c26c843117c2) (w 0xc040b8815d082e 0xe1c33580c905b2 0x57619983450d12 0x3240ae85a711f1)) (q (w 0x169c5fb861682bb 0x330c4f788b507c6 0x256c47788c505be 0xe1c0ae86610cbe) (w 0x2af41d686890cee 0x32407f81030572 0x6cc00e83450666 0x14d428f88de803b))) (q (q (w 0x9c49f415d8a6e 0x5c62f084f50a3e 0xb663b3872b02f9 0x1cd439188c502f9) (w 0x1a44205808f0b42 0xc061fb82d9141e 0x43433b800303dd 0xcb419c862f0c56)) (q (w 0x82c16e82df19aa 0xae417b800505f2 0x300a086c63d0d6a 0x2bec20742f79332) (w 0xbc01685c0862b 0xc54615824a805f 0xaa460d424b8f0e 0x58c6e98304862b))))) (q (q (q (q (w 0xae426b8742864b 0x12410684511b42 0x183c2b0855f0506 0xd1c46287231226) (w 0x1262fa8571066a 0x21ac16e802503dd 0x19e432683350576 0x35606a80f8804b)) (q (w 0x4be0b1812f0609 0x173423c8495190d 0xa0e19c8902841b 0x55c0a98c5f01a9) (w 0xb7a06acafd0242 0x2aa2194c0b9057a 0x3bc1e743538376 0xd660dd8a9486af))) (q (q (w 0x321a106c1210419 0x6ec2ea436798c2 0x14541038bea86d7 0x1c8c4628b2b1d6a) (w 0x18545df86ce86e7 0xfb410b4375918a 0xf3e0e48098879b 0x23521f7c1bb1a5d)) (q (w 0x11341f98515166e 0x1b021ffc5c9190e 0x11e41b3440186ea 0x2416483ce86cf) (w 0x41470382348013 0xf3e10782548593 0x57c0b0808b01f1 0x1b3a045c1a50352)))) (q (q (q (w 0x6020d2c723141a 0xcd474041818392 0x8ac10180f88817 0x307a115c16f00e2) (w 0x1b94118441380d2 0x4240824415860e 0x136108804d04aa 0x95220bc20b0dd1)) (q (w 0x134118442183b6 0x182c1ae87b2809b 0x9ea211c4e709e6 0x10a61b6807904be) (w 0x10ae2c8836d0aad 0x10c60b7807101f1 0x9be13782730209 0x9ce0b18069028d))) (q (q (w 0x84a21bc62d1ca9 0x398c20e41f183e2 0x10e24480428427 0x53605e84890299) (w 0x15aa12dc25b0b45 0x10e60a3800d0392 0x10de1e58b57086d 0x3e415b80e901d5)) (q (w 0x3f409582f90a26 0x343407c42b7858a 0x6fc00c879485f3 0x110e04480128033) (w 0x48407c84311b4d 0x112603780f8888f 0x287a225c5910851 0x114627888ef1162)))))) (q (q (q (q (q (w 0xc0e18186e5028d 0x16611a80590591 0x119a22bc2ad14e5 0x2842cb827b0882) (w 0x10c40ab40a180f2 0x11860c9879e8883 0x1062232c1350105 0x155c11b857f07aa)) (q (w 0x3e42698cee846f 0x119e13680368833 0x11ae55085130a2d 0x2e2a23ac03b0f3d) (w 0x11d441f4477866a 0x180c0fa829688eb 0xa5e264836f01c6 0x832224c0690891))) (q (q (w 0x1ec209420d8992 0xc4e189801301f2 0x10146e4804f0871 0x10e60e98aac809f) (w 0x15e02980570809 0x11fe14c805d028d 0x1f32241c567194d 0xd8626181c506c2)) (q (w 0x1216093894f01f1 0x11e426480e319d1 0x58c25a84c48913 0xca2201c5cd0806) (w 0x44433d88091b9a 0x17c063851f17ee 0x123e1c7812e8653 0x38c2248c121029d)))) (q (q (q (w 0x9ea052c627014a 0x312403f827b8b26 0x111a24ac00b06d2 0x17340978309059a) (w 0x15d46b18168825f 0x61c0af8430859b 0xf5c2084187840a 0x16841228cdd0122)) (q (w 0x2461c28387122a 0x76c014812d05c9 0x111e107874885cb 0x2c1c78db7076e) (w 0x13146c68be6894b 0xb7a253c3f307fa 0x26aa258c2dd1c6e 0xb2c1e744b58576))) (q (q (w 0xf3e184830504ae 0x36f225cc51f04b9 0x12d425c84cf8426 0x38ea25cc3cb037e) (w 0x95c2bf89ad17ea 0x83c1ae82550c16 0xc2418285bf0596 0x14d226bc00b06f2)) (q (w 0x19a436487150966 0x135c07e841b0cce 0x6fc06483cb0972 0x12a417981690b9a) (w 0x133e25a84ce89b3 0x8ec36289af029a 0x13a43f588df0d16 0x150c2c6414d89de))))) (q (q (q (q (w 0xa6c2cd897d05c6 0x18f439d83a1053e 0x1da43b08765159e 0x84c56742e3964e) (w 0x14ac27784e905c6 0x10a26dce8105c7 0x26bc47f84db019e 0x1d9c1d0863d11de)) (q (w 0x2b3c3b487610ec6 0xbcc0b4852b0c2a 0x5a40a683cb0952 0x5361e584a905e6) (w 0xe7c1038a831b7d 0xde426b83050a56 0x13bc2f984e7029a 0x12a417981690b9a))) (q (q (w 0x33c20a6c12d0796 0x2dbc3a38d490806 0xd746f7838d14fa 0x70c09783950726) (w 0x13640a6439f93a2 0x53627784e909ce 0xfdc0ae88ff05b1 0xa7c109868f0a3e)) (q (w 0x2d443298dd882bb 0x5761c1837d02ba 0xe7e0058121073d 0x46c26581150881) (w 0x23fc02143a18386 0x1b2447789af0087 0x110606786c30d8a 0xb3608589390599)))) (q (q (q (w 0x3240df815d0971 0x70c5f744b98796 0x136608a843109af 0x133a26dc3a10f29) (w 0x1fac345823b0882 0x1da2220c4ef09d2 0xb8c309832d19ae 0x10a171c52b0572)) (q (w 0x1ac435988ef0db2 0xb8c00280cf0d5a 0x136c41940438882 0x12e41e5804305c7) (w 0x10e25484e909de 0x12e4021838105c5 0x13a42f984a9059a 0x2ef2021c14d09de))) (q (q (w 0x23bc063414d922a 0xbec3618abd12b6 0x84c49f8e5505de 0x13a446f868b0dbe) (w 0xce406484b509de 0xb3615c81bf1a9a 0x50c20d80c71579 0x1cdc334863d11de)) (q (w 0xe6c34485a10e82 0xdfc0df80c90672 0x243c2c640c786f6 0x166c0a180230042) (w 0x1cec333862d122a 0x1a9435380ff0206 0x31c452815105ee 0xdfc0df80c90572))))))))) (q (q (q (q (q (q (q (q (w 0x23140e7402386f6 0x1c54384857f0c7a 0x31e28f85351c76 0xe040df87eb0599) (w 0xb3603984d6839f 0xb8e365863d1d11 0x4ba177c3e51345 0xbee09083790386)) (q (w 0x1cb43b48bb91741 0x198c2b9437b8e2a 0x2f5415e86c5021e 0x2af2087ca01074a) (w 0x19a431e841b13ce 0x50a1bfc0c90572 0x256c47786630652 0x12cc08786c30d8a))) (q (q (w 0x13a416b8d1f0cae 0x43e064816909de 0x1e1a194cafb17a1 0x40428a829906c2) (w 0x2c0df825d1b7a 0x1a74365823a84bb 0xd8634384ff06f6 0x1ce41f989af1b49)) (q (w 0x10ec5b7859b0f9a 0xf6c41983610866 0x11e442e888302d6 0x1e942f981bf10da) (w 0xdee021886d1a0e 0xe6e28c85e71ad1 0x341c3d281bf06f6 0xd821bdc04310da)))) (q (q (q (w 0xc05243618736 0x215c1ed82930cee 0x25fc35d862b0d12 0xd7c141829b0b52) (w 0x18f435a8dbd0c22 0xff439a88c5114e 0x1d04365823b0c5e 0x4b421740038b36)) (q (w 0x17241bc83811052 0x36941f98003014b 0x166c28a8739135e 0xd8421a843b1c76) (w 0xe42488690952 0x1df43cd8d470599 0xa0e25481c1037e 0xa0c0b585f30005))) (q (q (w 0x1e52001c04306f6 0xffc1bc8381060a 0x1e341f4879f0256 0x10e23c85c9098e) (w 0x10e021835907e1 0xfcc38a81e5190d 0x131c2e4891b0a6a 0x341c02183d50a2a)) (q (w 0x2d46838043037e 0x131c5fd8cb90c72 0xc23c8a6f0e3e 0xe00584e706f6) (w 0x6e417e81b10d91 0x8340c78daa83cb 0xec2166ca451066 0xaf415d88090426))))) (q (q (q (q (w 0x29c03a42bb8dbe 0x8ec09e88f50c92 0x1b2c334867505c6 0x301c38a805f00c2) (w 0x30471281b90a6a 0xaec4cc40758676 0x30403a851f0966 0x217444184a91a26)) (q (w 0xaee43681b90676 0xfcc17e838117d1 0xcec55a84bd1066 0xcec06c8431059a) (w 0xaf605a8b8d0372 0x79428a8bcf1065 0xcec42e888300ea 0x128405a82bd0f4a))) (q (q (w 0x11e43e182bb1972 0x13cc27b84ed10da 0xaee00184e70f86 0xaf608d8d3102ad) (w 0x1b4c61842cd9c72 0x26b408d8375097a 0x10c4166851517ea 0x1ef408a8a5107ba)) (q (w 0x1ed427784cb06a6 0x43a166c4f30f7e 0x1e2c0e7810f82ba 0x1ed43df82cd1cae) (w 0x12a427484f309de 0xe0420082fc82bb 0x88c6a3811b0786 0x1ee419d84a90f36)))) (q (q (q (w 0x73e00182bb02ba 0x1cec45389150569 0x12cc36086c7118a 0x6e427684f700ea) (w 0x1ee44348849039e 0x1d615d800302ba 0xde41c0820d0f61 0x1ef407c811f07fe)) (q (w 0x576263835301b2 0x3e27d800f06cd 0xffc1808a511c95 0xb6c0b4882d0eee) (w 0x63c106815d09da 0x10cc0ab8c69035a 0x10c407c83f1023e 0x3c1a980d90796))) (q (q (w 0x32e428a83d5016a 0x29bc38f84c717f6 0xaec2e4807508f2 0x2c27384a90006) (w 0x344c07284a08007 0x1d623c84a90f4a 0x1f4435b80c50499 0x6fc19e8381148a)) (q (w 0xc60188bac82bb 0x35a41be851f0425 0x574419825d0afa 0x220c03a81bf0bc2) (w 0x21b423c833d10ba 0x13e427a84eb0f86 0xc273888b09e2 0x5761cc8a2280eb)))))) (q (q (q (q (q (w 0x219c0e7c1bb0bad 0x17241cc82950c3a 0x574278884910d2 0xbda111c00300ea) (w 0x32415c81510c9e 0x36f40f188ae849b 0x7a4126832d0046 0x22045a08991121e)) (q (w 0x1a8c064888710c2 0x8c6a641e38572 0x2024508424d8572 0x3fc5de86890e82) (w 0x8c6de88af0536 0x14fc1268339065a 0x221c43080c903c6 0x78e1d087a68047))) (q (q (w 0x78c0df8023021d 0x221c43083270952 0x88c43784ef09d2 0xe001807502ba) (w 0x2c1bc83cf1359 0x2c6cb867e8047 0x43e29387f080eb 0x131c5fd8cb9001d)) (q (w 0xdd2007c5c908f2 0x5761c088ad1cd2 0x112a0f1c1bb19ed 0x308407c422386e2) (w 0x2ab404f807708aa 0x6a40af8449104e 0x21c15481c50346 0x3e40fd8214849b)))) (q (q (q (w 0x934092812b0892 0x282092c1bb0552 0x57c22480f9006a 0x7146c781890826) (w 0x1e412f83710486 0x39841d240358016 0x10ac1078074842b 0x3e212ece65060a)) (q (w 0x48406a42b580ee 0x20ec278884681ab 0xb3652b82d88577 0x1b9c16dcc8707e6) (w 0x172417bc3d50a2a 0x11e465c871f14de 0x317400584c709ce 0xcb62e48003098e))) (q (q (w 0x38ec6ec80c70e5d 0x2d2440f43398be6 0x31c46f8361933a 0x13bc27485f309ce) (w 0xdee36d82d886cf 0x9360d4828f0499 0xa3e25e805313ba 0x18438588ef0221)) (q (w 0x26c429a83f707fa 0x39c03a439b9236 0x17241798a0b1b2e 0x2c422440e78016) (w 0xc54209809712de 0x1ec5ec82a9010e 0x6f43bc8bff006a 0x172428a839b035a))))) (q (q (q (q (w 0x108a058c00b1082 0x4b412184bf0b7a 0xbce00585c901ce 0xbbc35186f50221) (w 0xbcc41282b906fe 0x21041cd851f17ee 0x15fc06484ef106e 0x266a1d0c53b113e)) (q (w 0x2f6437382a9010e 0x284c01a828f0892 0x6b40de82f30ef2 0x227c2bf80b10742) (w 0x78c4fb883f0a76 0x13bc3cb85c909ce 0x2c41d84f30f66 0x63c1b889328163))) (q (q (w 0x2ffc12e80e70332 0x26720ccc1bb0b92 0x79c1fb89351c36 0x10f402e855d06f6) (w 0xaa40438315012e 0x1de4111807b17b2 0x209419c81ad037a 0x12dc5ff81990b1e)) (q (w 0x14fc41b85f30a2a 0x108a0ccc00b0376 0xe542c8842b0b76 0x1724096825d01ce) (w 0x492147c00b0376 0x110a092c0871bc2 0x4945ec89dd0b1e 0x496005822313a2)))) (q (q (q (w 0xb22179c2a91a9d 0x1b9c09581fb00de 0x6b40de8779024a 0x664147882506ce) (w 0x2104273853f0376 0x1ecc27784e9106e 0xff45b2412589e6 0x11241bd80a307ee)) (q (w 0xae404b82ef00ba 0x2f6441282a9010e 0x1de401a807b01ce 0x2ffc1cd81ad037a) (w 0x20dc42084e70a2a 0x13cc3d980c909de 0x2c29d889f0afe 0xde460a86d28333))) (q (q (w 0x177c18480630822 0xd42118b450ef2 0x39c096824306e2 0x13cc3d985c909ce) (w 0xdfc37a42438016 0x1a8c0638bf705d2 0xbbc29d889f0736 0x932063c0c90572)) (q (w 0x25a126c087038a 0x934373807700de 0x7145ec82a9010e 0x31c6cc800b006a) (w 0x139c0cc8243104a 0x1ecc27788371082 0x14ec44f857f09e6 0x2c409289f7107e))))))) (q (q (q (q (q (q (w 0x73a04bc83b0f2e 0xcb404b86190b92 0x71c71e40b18006 0x1822063c00b06d2) (w 0x4b42df8305088e 0x2c30c87a3071e 0x1114702878e824b 0x1cfc3b3872b122a)) (q (w 0x6cc09288290362 0x1ee44ec84f709da 0x2124433853b018e 0x49630c84e710d2) (w 0xa433089db077d 0xcac3a488750722 0xf7444f857f0c1a 0x32406387bd0a76))) (q (q (w 0x139c058812509e6 0xc19680970c32 0x18640e740b18016 0x31c370879e818f) (w 0x1e2c1b4860d0afe 0x139c058879b09e6 0xcb404b86190b92 0x2e1447940978006)) (q (w 0xf543078761113a 0x29bc38f8a070a2a 0x211c15d861d0bc2 0x2c6005800309ce) (w 0x1e9c092c2950f3d 0x37409582da8333 0x2fec007851507aa 0x139c537871f098e)))) (q (q (q (w 0x18d2121c00b0b92 0x2c1c7812d038e 0xa3e4b6879a849b 0xa6415681171bb1) (w 0x45a15dc1c7055e 0xb6216dc1ad0566 0xc9a177ca8312fe 0x74c15742bb8576)) (q (w 0x30f42d0877d0532 0x1d943b3873b11fe 0xc9c15d84f11212 0x76c51041d3851e) (w 0x4b40e382af0522 0x2c19381d30a2a 0xe1c31e84b083a7 0xae429a8d1f0e2a))) (q (q (w 0x414034821a8577 0xcac0f384570462 0x1a615688a5126a 0x1cec12984450299) (w 0x1a944568723118a 0x1a408b414d8d3e 0x14fc0dd82bb029a 0x32444382b902d6)) (q (w 0xba43ae8614862b 0xfdc1fe81e919ba 0xf74166890f113e 0xae409980c90796) (w 0x13bc18a88810a76 0xc9c437888709d2 0x1682166c28f077a 0x9434b8c3d054a))))) (q (q (q (q (w 0x1da431e88690a7e 0x1d9c47f87650e76 0x24243b088b1156e 0xa5443340258bc2) (w 0x13c42a08869004a 0xef41e582cd0bc2 0x14fc1b04025851e 0x38142228240859b)) (q (w 0x1d043b48151062e 0xdfc55e87210e5a 0xb34440853b0266 0x221c27788df17ee) (w 0xae4193816b10de 0x4ce28f852b0a32 0x32dc2058347127d 0x111448a817082a3))) (q (q (w 0x1a7c35288c50e76 0xae43518ea502a2 0x10742f085410a56 0x54628f851909ea) (w 0x9409984f110d2 0xa3c0e983cb077a 0xa94047840e804b 0x24fc34a83f708a6)) (q (w 0x26bc3b288d90c56 0x1d42047c9090ec6 0x4ce2c48ab71246 0x18f4099840b011d) (w 0x23e2f089090ed2 0x920b8c5e10a82 0xc04b80b10486 0xfdc1fe8396804b)))) (q (q (q (w 0xb0473d8312812f 0x27441568449006a 0x2c0e383691d0e 0x10cc17587468163) (w 0x145428c851f0d0e 0x74e243885d1106 0x11a40e981bd0651 0x139c09580b10f0e)) (q (w 0x27440e3816b0be6 0x3e452a8bac83a7 0x3a1c0e980dd81ba 0x21142738369038e) (w 0x147c4ce41d38006 0xb5c1c382448483 0x18c334813d157a 0x301c309871500c2))) (q (q (w 0x1cfc3b382410a6a 0x17cc42e88830362 0x90629f80c10366 0x83c12a874918f5) (w 0x241c18285bf0596 0x90e005838f025a 0x13dc12182411065 0x21140e987c309da)) (q (w 0xa22120c4e70006 0x33745bc828512f6 0x1d9c39f86b3127e 0xa1428f8b76850b) (w 0xb740f4832b0666 0x1cfc3b386a705be 0x6cc42e88830362 0xa1615c887f0182)))))) (q (q (q (q (q (w 0x2d14137802d0061 0x83c2b5874900ea 0x241c2478305090a 0xc62e6838f025a) (w 0x139c00582851066 0x13b427b8003108a 0x1e9412081d30f86 0x2c01841d3804a)) (q (w 0x217444183668063 0x90629f84f30f86 0x1e1c11182ad1d4d 0x71c1b48241037a) (w 0x1f0c3d28003108a 0x940e9886d09e6 0x2e0c22242418016 0x9041218832850b))) (q (q (w 0x94001884509ce 0x29341fe81108483 0x44643f88831322 0x17b40b082790c15) (w 0x1b7437a811082c3 0x14ac28f8bf706fe 0x21fc277885d1106 0x32415d41118572)) (q (w 0x1a6c1528ace84f3 0x13bc27488df19ba 0x10e402e837a8513 0xab4144844f07ee) (w 0x7a412a827d010e 0xd41ee890f02c2 0xda442e888309ce 0x1f0c0e382b910fe)))) (q (q (q (w 0x2c422878709e6 0x220c0888279037a 0xc27980c90be6 0x58414884208223) (w 0x14540e3812d055e 0x1d2a13cc00b06d2 0x1c2447788c51222 0x21b406485350e16)) (q (w 0xacc3c3428990fe 0x9e414481ad037a 0x1f0c27381111066 0xc422886d09e6) (w 0xabc0b082208223 0x5860058369038e 0x17a42c2828105dd 0x376468f870911fe))) (q (q (w 0x88629a8d691c76 0x74c3d282410221 0x21740a84111804a 0x93441941d39106) (w 0xc42281d30483 0x8b20e9c4f90f86 0x24240b88763135e 0x21b400184e70a6a)) (q (w 0x13d4275868309e2 0x74c120888310ba 0x13e43e18003108a 0x4443d2861b1116) (w 0x23945d74025804a 0x202455e81408223 0x74e0e382ae82e3 0x1a02116cafb1369))))) (q (q (q (q (w 0x6540bf424187be 0x11e46898a8d1972 0x5fe09884a910da 0x12540ed83af0115) (w 0x46c0e882eb0026 0x2f62126c00b13a2 0x163c24a81db0052 0x5dc20942798016)) (q (w 0x116c234828702ce 0x9e45b78747049a 0x46c0e883691c7a 0x2c6a480e113a2) (w 0x2f642c78b6e82cf 0x312416080290116 0x61c070816706da 0x1f0c0e883690236))) (q (q (w 0x2114273817f09e6 0x222c00580250006 0x34134819a849b 0x131453c8dc900b2) (w 0x872006c5bd0b66 0x23bc44e8ad903d6 0x68457f83f70ec2 0x182c2ef800d0a2a)) (q (w 0x52c44f857f007a 0x61c05a80e11a92 0xda4441811b02c2 0xf7427987c303a2) (w 0x139c001884502fe 0x21fc29d80250ad6 0x3522006c24d1116 0x16626b823d02de)))) (q (q (q (w 0x5fc27987c3001a 0xc422802509ce 0x74463a8024801b 0x21b43e18d1301ca) (w 0x12a400684f109f2 0xc42280250262 0x83466e8824801b 0x1de42c2818f0602)) (q (w 0x31a444f815707fe 0x36421880f90236 0x2fec65c851507aa 0x20ec23c8a6f0e3e) (w 0x139c27984f709da 0x14ec42084cb0796 0x340358353107e 0x3860058003004a))) (q (q (w 0x132c07084d90f65 0x94006806b0006 0x19a400e813c8007 0x3040d987151946) (w 0x6bc122400d8a6e 0x1cac1e38669088a 0x1c54359873f0ece 0x7629b81b118da)) (q (w 0x6cc42e88830006 0x32012c3990182 0x217444180030952 0x90c018400d8366) (w 0x1e943e180251066 0x4b41da89068063 0x6cc00181d90a2a 0x21b43d285cd0182)))))))) (q (q (q (q (q (w 0x94419803101c3 0x24fa018c7c30f4a 0x1c8c39d8c6b05a6 0x16942f185e50b12) (w 0x271c4f987090e1e 0x217444185371962 0xd240d9800301cb 0x1e943e180311116)) (q (w 0x3040d9801c8063 0x111448a817a803b 0x1c8c462873b1c0a 0x58629d869f0d4a) (w 0x131446680530355 0x4b41c789070a4e 0x141c01288330b9a 0x963e184790a02))) (q (q (w 0x21b400680e11065 0xc43e187a5004a 0x3040d9839c801b 0x1f0c006888b0692) (w 0x216a006c7a50006 0x2bec0de86ef1726 0x37409580b10f0e 0xda400181c71d0e)) (q (w 0x147c1a740258a16 0x1a8c4b487750a32 0xc615c80c90576 0x2e3403b806f0be1) (w 0xab40e380890352 0x2e3401681908163 0x1ec25e818b0312 0x71c058874700ae)))) (q (q (q (w 0x169c60b4057855a 0x15c28a8ded0a5a 0x6f43c380350582 0x220c00189d10062) (w 0xda42f9816b0732 0x2c012886d0192 0x1e94006802509a6 0x23bc5c88e428063)) (q (w 0x147c08183ad0c7a 0x1dd438a870b1946 0x15e06485370576 0x1bc60084d317b5) (w 0x2c416082471532 0x6f43c382ad0112 0xc0e3852700ae 0x5ac1cc885d1106))) (q (q (w 0x1e94012886d0be6 0x34018850d17ae 0x12c444d40258016 0x1c2417f863d118a) (w 0x37b429685a70e2a 0xa403a40318572 0xb940e9406f83b6 0x2c641980758b9a)) (q (w 0x11da012c00d004a 0x37649f8913118e 0x162428c851f19ba 0xc14e8c4113c6) (w 0x17842a0885d1106 0x3405880251116 0xf7c0308858801b 0xc1422383b8804b))))) (q (q (q (w 0x2c6005812d071e 0x29c2070c993196d 0xd1c344417b95f6 0x319472a4189866a) (w 0x1fdc07f80610c5a 0x6fc3ba82e30286 0x280c38a86690d96 0x345c08184368317)) (q (w 0x1b2c35a80c50702 0x62c0df8a030e2a 0xc441885d108a 0x2f220c5c00d0f4a) (w 0x50c1408319014e 0xcc0b983ab0eea 0x6fc19d80c11a46 0xaa41ae8952814f))) (q (q (w 0xd426185270626 0x2c0e2850b13a2 0xd4354888a806b 0x8ec30f862d0146) (w 0x1b2c0df885d1106 0x280c38588b10e2a 0xfc0308003108a 0x6fc0bd87750286)) (w 0x18f433a80a70f86 0x280c38a86cb0cd2 0xc441885d108a 0x6b))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1139516821147459636),(1,14429167669),(2,93694924242954495960981525),(4,972894627433701428),(5,163),(6,1117010918041124917),(7,75263749806794126671413301),(8,193522435334169),(9,14631420108),(10,12581242458806910828599),(11,68726255485013),(12,684582881112522785),(13,103366375022644),(14,262471096057610233095571873817),(15,9739988968855646052358),(17,122110584403403014039674943),(18,46731190542341),(19,210031417966639),(20,12953460911),(21,27716444215),(23,70126147137343280271925381),(24,20605184102844718922811329141937504276),(25,96725429056282854917644313),(26,614083247107530669805701111828),(27,8560320698774942154901),(28,15938549880221713530900),(29,12953264180),(32,139104932773974),(33,5050852369908727245346486564167704),(34,14362550358),(36,124826203052175129559146549),(38,70124560519167617329586228),(39,1117005970641649716),(41,1630351),(43,168797668129921781305419428989520633364505),(44,9150557956289902911641),(45,1026907036435193956),(50,138001326964788),(52,51179983834647175376214887145306234905),(53,16711688345),(55,1107991623487594646),(56,10268778629),(57,10268844169),(58,118210453495965),(62,3506413),(64,127246378945125581033340980),(65,103366039732276),(69,549702807765550169408197017732),(71,20771337602317228611982116530170478612),(72,500950144605606872655576567776057439477793),(73,2211045117290069552543044051877937),(74,106398016389489633609809926),(75,262470491963666838499881066517),(76,97867541938228),(77,954848893110493205),(78,9076667382909312974900),(80,465518653890678154859618902152),(82,616561242880162812492358623295),(83,435612610697536558393229225409995757297689),(84,12544200348019135275027),(85,414366901523873809),(86,954846144130785364),(87,8191286718313780134033),(88,9445872494655468658864),(89,95118292983860),(93,4612163446721495883801),(99,1139547611433050305),(104,68723839262773),(105,106115557187636),(106,7969961814378463600793),(107,118209782014004),(109,86321663205428),(110,170158797597617918186886011468198363643948),(111,117107988783156),(112,37783433282875301598502932),(113,117108257234996),(114,1116961433239126048),(115,9187446928192639959104),(116,11074052148),(117,846774597487591476),(118,86321663090740),(120,103365100077108),(121,117107988668468),(122,1319612971311792194),(124,9798992004),(125,1121512867729973332),(128,4362584081),(130,127555161325704),(131,12282388532),(132,11611185204),(133,3014763),(134,589386673806463480597876946111248262873112),(135,1031446924644491461),(136,67076518174752),(137,911232072350138335761707663426),(138,136903627317395),(139,1134990678645768225),(140,83572547919905),(142,454914145603846164),(145,945856537599049875),(146,68914380091240502629146648),(147,118209782145156),(148,76473265985273360310304932),(151,64986773391281031046439062),(153,11363757366432271540244),(154,12550823988),(159,193522435866709),(162,25692182716771859280666649),(163,96768164659336),(164,68723637936135),(166,11400646338886978953266),(168,309517049860865101455646171161),(172,7748766936430837872448145900347412),(173,68725651243040),(174,15237983500605464174645),(176,93393430729886775793696823),(177,12282290311),(178,414366904007229465),(179,42041865971322706940600244301773086869),(180,7181353014),(182,27716763727),(183,10268778631),(184,983009018435182895615164170244),(188,62870636581019528467644549),(190,210030746648646),(191,9150575970688412360788),(192,1031441424938377268),(193,4612100385881016614944),(194,1753241),(195,544758604169661584427055259796),(196,14610384314609596538926),(197,1117010915288866869),(201,9076770979990500843605),(202,972895729965277319),(203,671086927717892128),(204,76170739035624671468232728),(206,1139531664621027360),(207,121510263644316),(210,227061433286726),(211,139100905775156),(216,1062184592676293996839876894740),(218,13578190782673145184301),(221,16712016101),(228,15369281588),(231,140754200477925),(234,86321931657268),(235,138548733771828),(236,423388948212219924),(237,12953460909),(238,9445872513899270996140),(239,66497856775238581174181940),(240,1711554783766814797),(241,136904567357655),(242,262463238002871235458397052948),(246,67074370494502),(247,1315106069726666756),(248,139100503253044),(249,11611185285),(250,609131789255612997773428842548),(251,9445872513898733871156),(252,136905708314840),(253,15369281669),(254,103366375276596),(255,1107986123714625588),(256,851275997957562420),(257,90170222338100),(258,968380033025605768),(263,12282355879),(264,11745419399),(265,262470492037476332793661702193),(266,4501428928088392564768),(267,968391031027605556),(268,1153060604707446836),(269,105015575634054),(271,37782105085779545898262552),(272,477437092147150880),(273,1139536611417235601),(274,15637815463),(275,67076987740207),(276,6308945952),(277,128103373414452),(278,9150233630588023341081),(279,1860087259807277126),(280,127555161342116),(281,139101174456467),(282,127554490237064),(283,8458339278120316823151458489376820),(284,1711436583582212125),(285,14906410421716555046944),(286,972895729965277332),(287,194072191737948),(288,180325611413509),(290,13577281054998996041744),(292,1139514621251829812),(293,9150233617393548492825),(295,32946955232168386186657838),(296,138555311120570),(297,15681344921747711213615),(298,102266259734690),(300,1107986125392363572),(301,24696561709),(302,76473634933670580783079574),(303,11879686289),(304,12102523347359526191174),(307,180325611839558),(310,124807187562548),(311,130307698565256),(312,563017027657375769),(313,824255499839086727),(314,124805576818740),(315,138554371571901),(317,76472122102469014796402828),(319,210030746279983),(321,75263565325811799535656993),(322,18858074167),(323,8191061518541202309262),(326,103366039478324),(329,767606847874518221259964350482),(330,563008234316120117),(331,77682819070744941636558900),(334,1024077),(339,792719306593017991),(340,11879702673),(341,66498041319243261519470732),(342,12953460881),(344,1117010918040322100),(346,707145415577936006),(347,767587811056422976629175148596),(350,7969961797884177514512),(351,8052958443916356020440079561826310),(352,106115691282594),(353,1135012671898640540),(354,118208037281844),(355,118761685901447),(356,1044935180115050630),(359,100615448461398),(360,869298640253255708),(362,9335047910074916995096),(364,28723363910),(365,623986766683903402372859133985),(371,77380587498732847335899188),(373,8191322757010027708551),(374,1153027618351751220),(376,1002834193910409017964586123268),(377,788217905451991176),(378,9683574664271181506629580802233262219291460313108),(379,4990024949045759522410334778327104),(380,9261265442881156563076),(381,968374535735943231),(382,1441187618913443869),(383,227057338867759),(385,57733181580107307937882248),(386,104465886920854),(390,2892057),(391,136349240926345),(393,4422097672195857611697585176854673),(398,104465886683271),(399,7010614031154278482062),(400,517249969381982002508687944186045084901422),(401,138546787024920),(402,1116997173474549892),(403,138552693456989),(417,68723839205405),(422,1000348642720429239515308302340),(425,136904567349401),(426,125906363514932),(427,75263823593770421912314005),(428,136904567349461),(429,9445872513898734166068),(430,1139514621251829917),(431,27716468774),(433,1031422181739896884),(434,32039670540121858879578116),(437,1153058410315161816),(438,15369347237),(439,990910129816936500),(441,1860105407789719702),(442,1860105407789449278),(443,623991905946860888497117528197),(452,8449478085502699847732),(453,135802303709236),(454,77380587431177754084917405),(463,633901773822781296731393073305),(465,8707894630471481794700),(467,125906699345972),(478,1135023666544484406),(481,954863187030417462),(482,51177306289150289321057413483997577222),(484,32039670540121858879045636),(485,67),(486,8449577176787116400692),(488,950348591616016516),(489,37782326446705681499455508),(493,3911007016939650719769),(499,1153060607123234868),(501,193520220741649),(503,136904567357623),(506,135802303840308),(509,1031424930250530868),(511,75263602232841536591929406),(513,67103389843927640761876615),(514,13826056326),(517,1387177408666705940),(518,1121500773102043188),(522,609136623999638260204197675170),(523,841831266642862133020062965780),(524,5030646715308258715676362916642948),(525,10330559516384881221654),(526,15053020595190753755202),(527,1139516820543406132),(530,4612109404625277739030),(531,932334193106534532),(532,8707894630471280337041),(534,15385147558008749203492),(536,10268852361),(543,9298280530967294255311),(546,25636069431),(548,9799082121),(550,1121518367436087446),(552,1878069769794977812),(555,869299194304897169),(556,1481734860644581396),(558,9076770979996205965462),(559,9335174003719872446516),(560,609135416070086926447011340312),(561,103364630306868),(562,103366643712052),(563,70126147101300737210228788),(564,1712272),(565,1031430428077113396),(570,1026875694917255192),(571,1711436584052023349),(573,9113736533434378256436),(574,1139500876215558196),(575,91270471360521),(577,435607954788752551008007783663477574541318),(580,968391031631585332),(584,7932924198398115086472),(587,770135),(594,76472491059872335616278681),(595,3791461558489694110019372363625879304109875218),(597,1878056576125411364),(598,139102516387892),(599,139098758209588),(614,1044961021926613044),(618,945819136969262698409117540398),(624,8389435477),(638,117108525670452),(641,121510330744989),(643,139103053717710),(647,117110606028852),(649,86321663098932),(653,1031441424602669108),(670,1868003),(672,67073900716079),(675,968374536339898420),(681,70126147123832480853164084),(689,15089999660526313381934),(690,959370085729984564),(709,9298118361792853803060),(710,37480722248663321169739820),(714,193522435727392),(715,7637744768020833730696),(716,15385431289735223615540),(728,117108995416116),(757,193519214133277),(759,9335174015816043831444),(763,193519751372832),(765,9076770979996205965495),(777,210013029621815),(786,1769950938648330244),(788,454914145603813396),(789,1751958533056086060),(790,1823994134176776196),(793,725161459797631044),(796,76473745542069733964357766),(797,8560320682279046381620),(798,3547445),(799,68727664844894),(800,19948161548430509430849540),(802,3318025),(803,3350793),(810,3186967),(813,1153060608666992819),(814,9298185933926387187766),(817,3449113),(819,3514649),(820,3547417),(822,6936818032816577216652),(826,3547421),(829,3252517),(834,135800693096500),(835,2515281262251981731506388558430236),(837,14942340130748496445506),(838,1819512527466643500),(839,1842030525603495980),(841,3252549),(858,3547447),(862,19647258425742142872952854),(869,3547457),(870,1603336999258464292),(871,27716534334),(872,14943448025052788310048),(876,3481929),(880,7248584789),(881,35737819324454),(882,105016045478050),(884,102762605791365006471888902),(887,193520220708881),(893,1396151622304178214),(894,563005484463398944),(897,69952773377026010453851045877095014422),(898,963850593599782998),(904,46525130010744942251767831228198420505),(908,15385071001765033975876),(910,3481957),(911,1121517267924459716),(913,3383655),(925,3481969),(930,8389435484),(931,136354073264332),(932,1139516821281816738),(954,414348759582031892),(969,100067236438153),(981,1950127362490720288),(983,680094123415511060),(992,1711436584051908637),(998,999917328870719671),(1001,50582837035040),(1002,91880723694654925561864201),(1008,563017027993190429),(1010,46733807820825),(1011,959372834509135924),(1013,5302108192),(1015,423385098377994265),(1019,1261038133911388167),(1032,869298643609600052),(1035,139101174472756),(1039,123622995615119366364069913),(1043,7047444454062500708488),(1048,68726255239228),(1057,107605171299158485925003268),(1061,1121518367436087502),(1066,195720318328917),(1069,50582098542600),(1071,136349240836228),(1086,117110270566547),(1090,14020088513048594620445),(1102,3416421),(1103,59380406698052),(1107,25636118587),(1110,3383607),(1112,3416445),(1119,1396149973036736534),(1122,3383679),(1129,972883632652992648),(1130,24025800774),(1137,3137889),(1140,382843356084150292),(1143,3416405),(1144,454915245585637458),(1149,27649605664),(1151,3514721),(1154,235851553144864),(1156,25636610142),(1157,3449173),(1160,25636356179),(1161,25636610110),(1162,3014701),(1165,51681744683040),(1167,562985691710357536),(1171,564564735594736435668093165593),(1181,193522435358749),(1183,262470492037476332793191841836),(1197,3416373),(1199,7748434238013413949587),(1204,414377899525931028),(1205,3514709),(1211,25636331582),(1213,24696447015),(1215,32039153918684608174850087),(1217,193519750979609),(1226,208915598319645),(1230,111225750647485610037182530),(1238,1819512527936544812),(1239,3449161),(1240,51681610170376),(1241,50582232760328),(1243,64685353331867150480482329),(1247,9298203974172413624516),(1251,563017029805113376),(1256,139102919516317),(1257,1441187618577842208),(1259,23623073871),(1262,67102467358087024095707278),(1263,1153027619291414685),(1265,8389378140),(1268,8188166206),(1270,128452943576994075776745538),(1272,208915598639164),(1275,1026926273861558336),(1276,1026920778988101686),(1281,193520221036569),(1282,67077457502255),(1284,37783433354935644885319712),(1287,3514697),(1289,1108007568621101203),(1290,1531279404817883156),(1291,1531279404817883218),(1294,4706086072895540253909463344054357),(1298,4612100396326712680473),(1299,2535571103424878000931334315761708),(1300,1026920776303419446),(1304,8117414171977224265868),(1307,140754200223957),(1310,76171514114190973104464028),(1312,869298643609600157),(1317,454914145604124704),(1318,180326685646918),(1319,14611406631726016380960),(1320,55529699713069),(1327,1139547611433074881),(1335,9187478468785342161058),(1336,414348759582015496),(1338,105563585519641),(1340,9076798001593970188423),(1344,24025980966),(1349,1589817401732931613),(1360,106115556941876),(1362,9076770979996205498505),(1363,62266173671216612128178312),(1364,136904768675993),(1366,7600851279873414643848),(1368,972861642219069576),(1369,1711436586065633372),(1373,32040039443471537870987308),(1374,14647012062339038109700),(1378,58337201673477412225163406),(1382,12544348966810663755796),(1386,22884679688),(1388,1878056575655247892),(1389,1117010917370028164),(1390,74357129229057799958372487),(1391,14647097636781151133702),(1394,4612068869480053448724),(1395,4612068869479717904404),(1396,47834259046422),(1398,16644751572),(1401,563017029939372061),(1407,14094452012776959737950),(1409,6247229765882061438279230744051718),(1420,27918090278),(1421,7859245309593845407878),(1426,24025800742),(1429,1720571882519052382),(1433,954848893111279751),(1440,1135032458745126981),(1441,140754200363191),(1442,1139540462862303411),(1450,50033483825184),(1451,1396149973036507155),(1457,193520154091552),(1459,307041168527758110209454997532),(1463,136354408882380),(1464,74962477587087005037723798),(1468,1720545485649223727),(1475,195729983045699),(1485,1711436584052072507),(1491,168797668150216573936684183442075429158916),(1494,990910129817288852),(1495,25636585551),(1501,990910679572783251),(1504,25636094011),(1505,76170370389032406965518484),(1509,208919893876828),(1513,1531274456948449348),(1515,1139547059999326365),(1516,76473265944715673285705885),(1526,8412688192243149996164),(1529,1616826354777866278),(1530,1824016129577287746),(1531,1783483732930953282),(1532,53881573171255),(1533,1121517267924459668),(1534,27717328997),(1537,122113314174702019414515744),(1543,9076798002144061079635),(1545,423388948212514836),(1551,6493974569610130817159),(1552,7305658333200229924999),(1553,194072191680574),(1556,130307430326404),(1565,140754200223897),(1568,8389492828),(1570,1153027618351849617),(1572,7121289985950399873177),(1582,1139547611432943809),(1585,9076770979996205498502),(1586,14905446628856175190060),(1589,24025776207),(1590,6174408736),(1591,2891884),(1597,9335178527112722612397),(1603,9076770979996407218326),(1609,1139547609352544449),(1612,8188166238),(1613,990910679573217349),(1616,180324470562833),(1617,13023815693936053395461),(1633,1531270607113789465),(1642,14905446628856040955950),(1644,1121514515453911188),(1646,262470492037476332793527459884),(1649,1589817402269605913),(1654,25703497798),(1655,9076798002144061571207),(1658,1121518367436087431),(1661,16913301571),(1669,1153060607593439420),(1673,119311306506264),(1677,9076798003793396162695),(1679,6308741152),(1681,1441187619047702557),(1684,972895727280881800),(1692,972885831676248197),(1695,972861642218995745),(1699,1121515609998917656),(1700,1116979029519540358),(1709,9335169523761758601404),(1712,5839003673),(1716,8188051488),(1739,105015642783906),(1741,841870561897736514734740119572),(1744,37782953658532082238308398),(1749,7969961814378463568008),(1750,15089819494548301324294),(1753,1315079681447600149),(1757,123315045764143296235012162),(1758,35738289045536),(1764,13826056359),(1770,1116978479696093205),(1772,6308626464),(1773,68724174864422),(1778,454910297112059933),(1780,391859901187940377),(1784,67102467358088673363148942),(1787,25569501246),(1790,27649384465),(1794,196819158491183),(1806,1112516666678870180),(1808,195724143591525),(1809,7748182558004378719778423032963116),(1815,175926223028241),(1821,7248527392),(1824,762659319474357768217977626628),(1828,9445872513899338244253),(1835,85772108046369),(1836,22012354628),(1837,50581897461777),(1842,124807321936022),(1853,62568921720526574835605640),(1855,1139532216055480348),(1866,87),(1869,122113314174702019078783005),(1886,14647097639530802880533)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2649128 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17c0a080471365 0x11c316823a808f 0x6fc01a80c50172 0x1c5436586691066) (w 0x220c42e88451406 0x16bc1e240358006 0x28540a1803f0152 0x3244b4841b091a)) (q (w 0x18f4477803510da 0x280c38a870b0cd2 0x62c42281bf0006 0x2aea006c7a5001a) (w 0xcc69185310bd6 0x19a44ad86c90e2a 0xcec0df86610cce 0x31ac1fe86e88067))) (q (q (w 0x1d54391890b0abe 0x2b9c11c85ab0e9e 0xd61a488830006 0xfe1ef84590481) (w 0x1a3424983df05e1 0x1a7c35382ff12d6 0x16ac02440478192 0x23bc458848d0bf2)) (q (w 0xe42f086610cbe 0x1e41d140398cd2 0x18600582548093 0x277a03cc00b0581) (w 0x2c1ae40a38016 0x50600582008153 0x29020a1c00b1021 0x2c3a441738016)))) (q (q (q (w 0x62e005824882f7 0x109a0c8c00b07a1 0x2c622419b8016 0x6a60058bd88343) (w 0x365a0d5c00b1891 0x2c1c641af8016 0x7ae005838883a7 0x2b12100c00b0555)) (q (w 0x2c58d420d8016 0x8e600586e4843b 0xbb211dc00b14dd 0x2c04542418016) (w 0x90e00583568117 0x132123c00b0605 0x2c04e404d8016 0x2e0058414813b))) (q (q (w 0x654283821d0479 0x12a4436817f1a26 0x5fe00688450262 0x98c48880f503dd) (w 0x3d615c82e102ea 0xd14488851f1c45 0x12342d3847101ea 0x18f433a88ef118a)) (q (w 0xf5c38a870b0e12 0x3344b4853707be 0xdb410d814681eb 0x2ab20bac3b70356) (w 0x5ec1c880871cf6 0xab408d82a702ea 0x6b40db878700e6 0x220c001883301ea))))) (q (q (q (q (w 0x14fc3e1800d10ba 0x72c03784a481eb 0x1be00685cd0242 0x3d6422817f01ea) (w 0x1740f3856b0209 0xccc013824e82eb 0x1b34170854b0b4a 0x14643c382ad02ea)) (q (w 0x217429683eb13ae 0x231437a863d0572 0x1c2c39d871d0dd6 0x1bc436c841111de) (w 0xf740668003142a 0x1bc41980f510fe 0x9e42287c302fe 0x234c11e80d90861))) (q (q (w 0x4c42548d130236 0x33401a406f801a 0x2114037886d1116 0x21b2013c0270f86) (w 0x12a468985371516 0x6e400681310006 0x1b0417e40358676 0x23ea037c33b02ba)) (q (w 0xd4037883306e6 0x6e400680030236 0xa1a013c0270f86 0x12040af84c500a6) (w 0x5dc2cb40358236 0x23423481a3041a 0x814046cd4905d6 0x74429380350862)))) (q (q (q (w 0x336006811b004e 0xdb40d480290355 0x1d1c0c381670b1e 0xda400681d117ae) (w 0x10c206cc02713a2 0x16dc08d820512be 0x52c04640f58b72 0x74429380cd01ea)) (q (w 0x236006811b004e 0x79c3758bfd0469 0x2d40a5811d142a 0x3640c3887f0ad6) (w 0x744001808d17ae 0xda400684c910da 0x1e41dd408d804e 0xa40ed8173019b))) (q (q (w 0x744046861b0146 0x9c02c800d004e 0x217a02cc845001a 0x27c03b84551842) (w 0x27746f8815f104e 0x149c04480af0346 0x74a044c11b0386 0x1ec17980a91462)) (q (w 0x1cc0448bd70e8e 0x222c103878713a2 0xe0410f86e31cb6 0x4c400184a91066) (w 0x21b401381c30732 0x1242046c00d0992 0x100c01a8d490862 0xe7c0e98bd716de)))))) (q (q (q (q (q (w 0x4bc1ca83930b9a 0x3401381c30236 0xcf46fb89f0806b 0x23417d80351116) (w 0xd6013800d0006 0x2246a48085154d 0x168403981530532 0x40410387350f0e)) (q (w 0x20cc1c086e302ba 0x70c08d803501aa 0xe6430f8027001a 0x238c4eb400d80b2) (w 0x1420b4027975e 0xd61c086fb0fd6 0xbcc054866d00c1 0x97c0f980a080b3))) (q (q (w 0x1dc17980590152 0x1ce611813e80b3 0x22c423b81e1127d 0xcd46d0408591de) (w 0x21a400e87b88113 0x743de408d8f36 0x761e5879f10f6 0x1c7442a825309a9)) (q (w 0x146435a8723118a 0x1bd437586f10a3e 0x2341ee8a151826 0x741e582b90136) (w 0x79c103847e803b 0x47459284110b42 0x1bc439186d90e76 0x2361ee8a150dd6)))) (q (q (q (w 0xe3c05882250609 0x234416409f825a 0x26c00e809f1052 0x18642eb81cf098e) (w 0x14644f6401d8b92 0xf741eb870f0a3e 0x1f9429b809f83b2 0x1e5c41d87b314ea)) (q (w 0x131c04d801d106e 0x76c066401d8be6 0x1864054c0a3038e 0x5341a640af86d2) (w 0x912058c2b917ea 0x1cec12980cd888a 0x1bc435a8723118a 0xf5c24986f50dd6))) (q (q (w 0x15c01881bd0162 0x15e064803f0572 0x18c0de83d510b5 0x16441b687790aba) (w 0x39c41240b18446 0x14fc0dd80570162 0x210441b816b0be6 0x1a644bd82a48163)) (q (w 0x1cec5fa8b250b42 0x7a40de85830e46 0x304c44f86eb0de2 0x14ec50a811d12d2) (w 0x2c406ac83f13ee 0x21043cb883b0192 0x7426380af106e 0x18f433a80a6803b))))) (q (q (q (q (w 0x280c38a80330d96 0x1e6c42488690f72 0x16ac23881128067 0x23bc391873b091a) (w 0xf5c38587090e1e 0x18a41e589690a6e 0x395c04d8033014f 0x25fc052835e8067)) (q (w 0x2cac0d2851507e6 0x1c8c46288a7025a 0x1c24414829b053e 0xa0c50183db18da) (w 0xc3cd884910d2 0x29a052c00d098e 0x972053c0c9037e 0x1e54057c1af025a))) (q (q (w 0x23bc3b580350446 0x1c5438582a30d6a 0x1724254853718da 0x25201ac1bb0f42) (w 0x82408686f50e2a 0x2561c086e30416 0x2be0dd85c9015d 0x1cec66a81b51605)) (q (w 0x1ab4358862d12b6 0x82c10480cf017a 0xe043718095000a 0x88c05787950572) (w 0x12a43cf80350232 0x2f432040358f42 0x216c15183fd019e 0xf746368a4b12d2)))) (q (q (q (w 0x229c4bd868e812b 0x231439d841d164a 0x1bc428f85190e46 0xf7450a8c130dd6) (w 0x1da45fb8614815f 0x1410586b515be 0x3e2002c3810dc6 0xf24224803d00b2)) (q (w 0x169c23680270246 0x2fdc75e81a480b3 0x16450b88f10dd6 0x33c0028795025a) (w 0x6b408c80af016a 0x294444f8583012a 0x1e8401a83dd0a76 0x17cc25483cb014e))) (q (q (w 0xcc0068003014a 0x131c00185f3003a 0xd24138401d801a 0x33742a080dc8067) (w 0xcc3dc80751052 0x278c01385890a32 0x21bc2f0829d1882 0x1e6c41d884910d2)) (q (w 0x2454042899c8067 0x231439d827f0216 0x14641ee83d70e46 0x1c2c384870f0a3e) (w 0x14dc0ec896918da 0xe3c2a087b0806b 0xcac19a83b71b42 0x162433e81ef07a6))))))) (q (q (q (q (q (q (w 0xab4013851917ea 0x17844f1829d1882 0x1efc3e2876d011a 0x6b453a81b3037a) (w 0x366a02cc03f006a 0x1d540dd81e71216 0x26543cf83d30afe 0x1e9c04683491882)) (q (w 0xc1e580590f16 0x131c019809b001a 0x1a202cc003001a 0x174c28f851902c2) (w 0x20d40d0803100ae 0x211c44382db0f12 0xc60de80c902d6 0x32472087f7008d))) (q (q (w 0x115c0248078808f 0x20944fc8777055a 0x10a43bc40498afe 0x12403a80e7107e) (w 0xcac19a80470afe 0x2fd433e81ef07a6 0x310401c85710b12 0x5c2f089e3053a)) (q (w 0xd401f81bd0062 0x52415f40178192 0x1d43ca801519ba 0x9c28c8bf70b12) (w 0x17844f1829d1882 0x5c3d087970f4e 0x16426380330796 0x56a00bc00d0006)))) (q (q (q (w 0x1e6c43781bf067a 0x12651280a68063 0x1e9c14a81cf0f3d 0xc41e580490f42) (w 0xc00b83990c3a 0x7400684c70b92 0x150433d8188802f 0x7619a85e1008e)) (q (w 0x11e29b809f12d1 0x5f202bcad50925 0x321c22683f30a2a 0x1c2407e8723118a) (w 0x1662e485370eea 0x14c5f6844902f1 0x90c4258a13087e 0x7e462e823b0976))) (q (q (w 0x14e15684790b92 0x1a63df82950f79 0x2163c087830529 0x214029851513c5) (w 0x2162e481f900d2 0x14942818bbb0625 0x1f1415680530a4e 0x6b42e48c5d022e)) (q (w 0x14c67d808480a7 0x6f42e481f918ba 0x16602c80538366 0x31b448a827f0549) (w 0x1cec5c386250d2e 0x18c44e8723118a 0x1c2c384870f00be 0x2e4029853710b6))))) (q (q (q (q (w 0x2d425183d5018a 0xcc23c81f900b2 0xce1cc85c918ba 0x22fa01ac0c90069) (w 0x1ad436c873b0122 0x4dc28f8519106a 0x304c03a86f50de2 0x2d043e2849300ae)) (q (w 0x33ec0648399110e 0x7407040538366 0xe42f0882d0b12 0x1a443d80751882) (w 0x32401f80530326 0x33ec01a81b319f6 0x7e462e80030066 0x7600685c9002e))) (q (q (w 0x741e587a10331 0x342e48c5d03f2 0x326c204401d802e 0x321c22e83f30a0e) (w 0x1dd438680fd135e 0x1ec2019c4790a6e 0xd61e587b307b6 0x17bc41d83db1051)) (q (w 0x27a201ac3cb006a 0x5a442080398702 0x127a01fc5710aea 0x142c12180ef05ee) (w 0xcc0df8a750bde 0xdca019c4790b92 0x1c243ba882901fa 0x20ec50181bf07b6)))) (q (q (q (w 0x3400180331092 0x39fa019c4a9007e 0x172423c8bfb0bf6 0x4b41b9870880a7) (w 0xd4029883b1406 0xfc01980b50182 0x74001800d002e 0x12406a40338952)) (q (w 0x7e401ac0c90796 0x1724254803f0066 0xc0068017003a 0x211c14a883e8067) (w 0x12451b80308093 0xd4254803f0796 0xdac30e84a9007e 0x172400180330c3a))) (q (q (w 0xc600e8017001a 0xce006801703c5 0x235401ac8a712fd 0x1c8c462815d164a) (w 0x14dc63687090536 0x10c24f404994a2 0x17bc31c850b01de 0x10e23c800d002e)) (q (w 0x1bc28385fb0f29 0x11e4021878b001e 0x3e00680170b92 0x39645e98515094d) (w 0x1bac384852d149a 0x1e5409683730da6 0x160c05780bd000a 0x3c3cd83dd113e)))))) (q (q (q (q (q (w 0xcc3cf853b14a2 0xf2c00b85c90952 0xc400e87970f42 0x492002c003001a) (w 0x1430e87a706d6 0x7401883cb0f42 0x1600b800d0b92 0xb62007c2c70335)) (q (w 0x55c1f981ad120a 0x17242268515190e 0x10c4001811b0996 0x5e0068005022a) (w 0x46c0ab863302a9 0xaf200ec83b13ee 0xc61c0806f0202 0x124019c11b1a7d))) (q (q (w 0xfc00e8031105a 0xd4c03584cb0952 0x56200ec1150862 0x1c244778723118a) (w 0x6b405a85370e16 0x48407d8dab02aa 0x10c426585c9003a 0x340028003022a)) (q (w 0x11443854003802e 0x3607d8828800b 0x5e0cd811f08b9 0xfcc28a8ced1211) (w 0x41200ec4c1097e 0x21da018c2310f26 0x12600180439d2a 0x227a029c3f9045d)))) (q (q (q (w 0x15e343843b086a 0x18f42058133127d 0x39202cc3210eb6 0x8b2034c4f90366) (w 0x5ca037c787037a 0x1d605180a90052 0x642042c1db00c1 0x1b52033c06700da)) (q (w 0x1e4045406d885a 0x2360b183048117 0x2461a484f9138d 0x1240018e950081) (w 0x178404887ba812b 0x1eec3ce81b310f2 0x61400180951d2a 0x1ac42040918006))) (q (q (w 0x1ac41d40958f42 0x1143ce406b8f36 0x26e0208878808b 0xc024809f9d2a) (w 0x16404480e08147 0xa7428c851f02a2 0x23a02cc5e10a82 0xa7402c89e309d6)) (q (w 0x1b202cc5e10a82 0x36840f78261066a 0x310433e86930b12 0x5445fa8bf7012e) (w 0xa7414a85190a3e 0x1b606285e10a82 0x4e44d78097081d 0x278c6b4876309d6))))) (q (q (q (q (w 0xa7402c806d1212 0x28c439884d0bc2 0x7ec167406d8006 0x26fc2bf8e650aba) (w 0x139c28484991882 0xbc1bb40898be6 0xbe07781fb07da 0xbc167808d0e09)) (q (w 0x6ec1c7887d0112 0x24414a887107de 0x21cc42680a30be6 0x1b441580030092) (w 0x3a54001883d090e 0x21c42e581ce805f 0x34414a861d1056 0x21341cc80a30be6))) (q (q (w 0xbc001804910e6 0x1b4114851d00db 0x112017c02f037e 0xbc001806d9d2a) (w 0xfbc02c882a805f 0x219406484e110e2 0x28c024884d10e6 0xbc001813109a2)) (q (w 0x126001806d1d2a 0xbc0248d61136d 0xc03680030146 0x36006879a8007) (w 0x6c2017c51f0221 0x29e2024c3cb0366 0xfcc64340598a4e 0x21601480848113)))) (q (q (q (w 0x2360dc85eb0da1 0x36ea047c24f0b35 0x1a1400b409189ea 0x132407181c90012) (w 0x2600183cd08f2 0xc0eb836f0a0e 0x30ec2e48296802f 0x5c0c240978006)) (q (w 0x146c06f80f8802f 0xc08380d706aa 0x12740878cee8147 0x37c07980f908f2) (w 0x126c16340a58006 0x37c07980f90a0e 0x12c56e40a78006 0x84471d81470a2a))) (q (q (w 0x2d14030857f0052 0x4d42df83f518f6 0xc0e488170106 0x2c61ac888a8097) (w 0x5c3d28d1303c5 0x29c30440178952 0xc2dc85b301d6 0x13dc0818ba68173)) (q (w 0x7940b286bd017e 0x146405c80bd8656 0x6fc3f588831a3e 0xc1f387c30702) (w 0x15fc63785368173 0x3ac173865b09ce 0x1f409440c18006 0x2d405280a70362)))))))) (q (q (q (q (q (q (q (w 0x347c28c80bd0182 0xe040df87eb1106 0x187c05c83e70f86 0x5c1ac8833108a) (w 0x2c40e480a30796 0x29c025407d8006 0x3c4079885f08f2 0x72440b856506b2)) (q (w 0x12b43e181b30006 0xd6400b80b100fa 0x12e02180178006 0x5e0258017013d) (w 0xc40b83f514bd 0x3e426e8d1a8097 0xf3434282030026 0x38c00484c906de))) (q (q (w 0xc24480030392 0x1e1a004c0450f4a 0x6b40e0814f061e 0xe04212821501fa) (w 0xcac422851d0bc2 0x5c07180f10406 0x243d280030392 0x1f613685568013)) (q (w 0xc004803b0f49 0x2962b180908013 0x84a058c0030fcd 0x161c28c87690f56) (w 0x27a448f8d691226 0xe043f585e11106 0x240df80170796 0x166c28c8a268173)))) (q (q (q (w 0x17846b48baf1226 0x1cec3e080bd8796 0x1c2438788b1118a 0x6cc27c80110e16) (w 0x2e442280b10f86 0x220c0e48009002e 0xc2d840098006 0x231439d80bc8173)) (q (w 0x1c2438787870542 0x13e449d824118da 0x220c2f9861b0366 0xc7205ec0030f86) (w 0x58c11882350472 0xc7401481468183 0xe9c0e481eb0286 0x1e92062c00302c6))) (q (q (w 0xc00488330302 0xc9411c82728193 0xfe406288450496 0x146c43b832b10be) (w 0x72405183a70172 0x3240048833020e 0x28e1ac80098006 0x3162ab83e904ed)) (q (w 0x7e41fa85b51c3a 0x5c2f981c90376 0x312064c0030012 0x5c2f9863b04ea) (w 0xa6401840c58006 0x13f43dd82c30686 0x7240dd8553018a 0x3241cc80170be6))))) (q (q (q (q (w 0x5e00180a30012 0xfd41d980d30099 0xc600185db0bba 0x34c0a180290099) (w 0x133407c80310aa6 0xd640dd80b9107a 0x5c00180090392 0x30407c40179d2a)) (q (w 0x146c0e483a70172 0x240dd8003020e 0x1c41644009802e 0x1194030401781f2) (w 0x8d410c82110316 0x5c001816f020a 0xd7a014c0030406 0x1c240a38031840e))) (q (q (w 0x6e463685370532 0x20cc3e1838109e6 0x11f4014822b10da 0x187c0e480090646) (w 0x1682014c0030732 0x22c439d8b9b0126 0x1cc3b087650a32 0x31042c380270c22)) (q (w 0x20cc27883810bc2 0x24014886d1106 0x2112014c7a50796 0xc01487a50076) (w 0x9ac137807c8053 0x13600181c9020a 0x3b400985270831 0x342c17385b30b1e)))) (q (q (q (w 0x27440d381f71ab6 0x1c60018009058a 0x1c42000c0030001 0x9b450e407396c6) (w 0x119c078407d81e2 0x1f6001807c8127 0x222a051cdad0dd1 0x4c427384f100e2)) (q (w 0x21146f488770c3e 0x8da038c00910da 0x1dc00740b98006 0x18404382f3155a) (w 0xd441d483110532 0x1ae4601825b18ca 0x2af43168223038a 0x1fdc3c3805d01fe))) (q (q (w 0x220c0558a71027a 0x5ac445813109a6 0x328c74a8877058a 0x1b2c00481bf10da) (w 0x1c3c39d87150cd2 0x2dc2007c0031406 0x187c1c08e49056e 0x69c4228e9510ee)) (q (w 0x16fc2e280031116 0x3c05a80eb0b72 0x1c450187150d6a 0x134c41983cb034e) (w 0x2444580290262 0x3e00188450392 0x1c5431686cb1d35 0x1dd4501805f01fe)))))) (q (q (q (q (q (w 0x3754279802514e2 0x21140df800f0f86 0x21b401481310796 0x3e41988830012) (w 0x13c037807b0401 0x14545b78bd707e6 0x4ac67782c70982 0x21dc09884d308d6)) (q (w 0x171400483f51d2a 0x72444588170106 0x1ebc63140258006 0x1f0c59984f30366) (w 0xfd405a85c5004a 0x3c40b80f10106 0x222c014813109a6 0x244368e9510ee))) (q (q (w 0x2a2007c0030392 0xc2f98aa10c36 0x220c05d8845017a 0x20cc007800910da) (w 0x17dc039400f8052 0x1b14364866311fe 0x6ec03e4025837e 0x2192014c0030392)) (q (w 0x1e6c0048e9506a6 0x24a02ec00f0012 0x65a02fc0030012 0x1e2c13a83d509e6) (w 0x18040d385570aba 0x6ec1a981cf00be 0x1142e483230392 0x3c02e80031d2a)))) (q (q (q (w 0x114405a8274808b 0x1be29b870b0172 0x7240dd805f0656 0x11400184f1001e) (w 0xd4c007404580ba 0x7240dd805e80e3 0xc7c030405f8006 0x8e4145805100aa)) (q (w 0x5bc082804d046a 0x6ec02f8203002e 0xc00781ad0392 0x11240824017808a) (w 0x50426882a9058a 0x6ec02f847b0bb6 0x13600180090392 0x11400b8e570232))) (q (q (w 0x19c5524045801e 0x6dc08d877902ae 0xc0d6803b0f66 0x1440ea8cd880a3) (w 0x6b42e484cb022a 0x31c19140518006 0x15600185c90f2e 0x22c4030cbcb00bd)) (q (w 0x15427885370e16 0xf0410c807880ab 0xc8c30c881708be 0x244a033c0030f2e) (w 0x2ebc28c858919ba 0x278c14e8c41118a 0x13c4030874f0bc2 0x25402a81ad00ce))))) (q (q (q (q (w 0x174022801700da 0x1e5200bc00f0796 0x5e036801700e2 0xa6436080310461) (w 0x6fc1c08dbd074a 0xcac0dd81c9002e 0xc6001800f00be 0x338a022c1a70c39)) (q (w 0x1562ae853707aa 0x69c30087b10786 0xc44148017037e 0x72423d85d700be) (w 0xc00781bb0012 0x20d41de806e80bb 0x6ec02f832b00ba 0x20a40df800f0392))) (q (q (w 0xc01880170012 0x2a8413887b88063 0x21bc2f0805f0656 0x240e481bb0096) (w 0x176004883b0006 0x1160018aa10089 0x1874279860100a9 0x1560228a750f66)) (q (w 0xb4406181b3008d 0x368462040618006 0x24242228baf0a32 0x17842fe874f118a) (w 0x50c193827d00c2 0x17402280550096 0x11ec0e7805f0656 0xc00481bb0392)))) (q (q (q (w 0x6f40268778808b 0x2a840a0827d0306 0xc02f832b0262 0x14dc0618004809b) (w 0x162788a750f66 0xf2c00780310089 0x9c43d84045802e 0x1784014804d0656)) (q (w 0x6ec0258835077a 0x2441483cb0392 0xc40228825002e 0x20a007c003001e) (w 0xc04c40178006 0xc600180b28053 0x13f2022c00301e1 0xc06f404b8006))) (q (q (w 0x15600180f2809b 0x4d202ec003020d 0xc40b405f8006 0x19e00181a680c3) (w 0x7f2036c00303ed 0xc206406f8006 0x1ce00181fe80e3 0x85a00dc0030035)) (q (w 0xc0c540778006 0x1f6001825880f7 0xb12041c0030561 0xc5b340878006) (w 0x256001828c8127 0xd8a04cc00306b5 0xc1c540a98006 0x2ce00183e68157))))))) (q (q (q (q (q (q (w 0x118a05cc00307f5 0xc23e40bb8006 0x31600184ae817b 0x143a063c0030959) (w 0xc42140c98006 0x3460018546819f 0x162a069c0030645 0xc06d40d58006)) (q (w 0x36e001859881b3 0x75206ec0030481 0xc07140df8006 0x38e0018aa081c3) (w 0x77a072c0030a25 0xc0e440e78006 0xee001803a81d7 0x107a040c0030101))) (q (q (w 0xc03240ed8006 0x3be00181f480cb 0x422074c00301d1 0xc10140f18006) (w 0x3d6001822a81e7 0xd5207dc003074d 0xc0f840ff8006 0x41e0018db2820b)) (q (w 0x27206bc00301ad 0xc00c409d8006 0x42600184748033 0x2a02001c003009d) (w 0x13e0f685a917e6 0xd7a04fc09f15d9 0xd646286cf006a 0x3ac05c80f301f1)))) (q (q (q (w 0x35c3d280b9801e 0x36407c40f3801e 0x3c07f805d0152 0x83c03d861c8153) (w 0x3660dd8b430016 0x2b6c016c02d048d 0x1ec107807d060e 0x3ec075805d1116)) (q (w 0x42e00785cd01fe 0x42c07980690f85 0x35c05480fb0656 0x169c4424069801e) (w 0x3ce47788b1159a 0x3ac02e80d900d1 0x3c2e6839901f6 0xc1c056824680d3))) (q (q (w 0x174004820f00fa 0x3c07f80fb01d6 0x366004886c815b 0x1ec05685cb10d9) (w 0x2b6004800f01f6 0xe0c1be8da10b35 0x376c39a85230a42 0xfe40298497040e)) (q (w 0x3642e581bb0016 0x212443280ad10de 0x3ec075805d0012 0x27a029c069001e) (w 0x10a04fc0690012 0x3cc58c40ad80d2 0xde403840d98f76 0xfe45748ddb01fa))))) (q (q (q (q (w 0xdc29c80d908de 0x30400580a9040e 0x27c05685cb0376 0x174004806900a6) (w 0x3fc05a80fb01d6 0xb4093400b801e 0x174107807d060e 0x14423402d8b9a)) (q (w 0x1e5c41d802d00f6 0x35c04e80b90152 0x3fc07580090b9a 0x2c00780fb0656) (w 0x20f2004c043000b 0x242e5809d1d2a 0x3c07d800b000a 0x46c69c8bec800b))) (q (q (w 0x11e407080770992 0x1a32004c7a5000a 0x293a005c5950da2 0x1242f580bf02e2) (w 0x12405b800f91fe 0x3e5ab800e805b 0xde026805501f1 0x4b42e680d700e6)) (q (w 0x15407480288087 0x120c186808c8053 0x3a024c1bf1d36 0x1b1436488ad0cc6) (w 0x40c381400f8d82 0xa6c04680490e1a 0x3c4e98e9b053e 0x2a007c1bf0702)))) (q (q (q (w 0xcc41a08091047e 0x16045048a050ac6 0x1f0c059888b0bc2 0x240df87eb001e) (w 0x20cc441887f0702 0x21b400283cb0c3e 0x21b4021884510ee 0x195433b400990ee)) (q (w 0x11cc13281070526 0x124c38c84ab0b5e 0x1ad41ee88ef0916 0x772005c7150e16) (w 0x37c05e806501e2 0x14da024c00500ce 0x1f0c27981b90016 0x138430f80d30092))) (q (q (w 0x20cc1c0887f0012 0x184a005c0050f4a 0xbe2024c53511c6 0x136033806d01ce) (w 0x2f5c16382b50b2d 0x7140248515009a 0xa6c3c38093061e 0xe947178299053e)) (q (w 0x1fac01280870752 0x134c270861f1116 0x220c1e5848702d6 0x20cc098838110fe) (w 0x512026c005037e 0xe043f781bf05ea 0x1b2447f898280a7 0x24fc1f188e880d3)))))) (q (q (q (q (q (w 0xcfc03483a916f2 0x22b44628053065e 0x13cc3f7851f11f6 0x2d5402687c31baa) (w 0xe040058131037e 0x24419888310fe 0x2e42280050796 0xc2407c8031035d)) (q (w 0xc602e812d010e 0x6bc08284e11115 0x173443f812d0612 0x14004800b00ba) (w 0x1e41db400990ee 0x112005c0e3038e 0x14e07c804d81d2 0x132016c6690059))) (q (q (w 0x14a026c0f900aa 0x324026405381ca 0x3b404a80f6809b 0x18401d805f0466) (w 0xd2c19b868e80ab 0x1d6447f86ee80bf 0x13e406e8ab30f0e 0x21fc30d80750f86)) (q (w 0x222c2f0803b0f4a 0x227a034c009000a 0x16942ef860b0afe 0x3c413d406d87ba) (w 0x214009800b00fe 0x134c00089d1058e 0x31402980c70076 0x1a4004887700c2)))) (q (q (q (w 0x141c05580588003 0x672009c479014e 0x1de02680130366 0x2af446a84070275) (w 0x2d45fb86690e46 0xf641f087410e6a 0x30a444f859b175a 0x14ec2ef860b0afe)) (q (w 0xc262407d800a 0xc442d9808500b2 0x1842bf824f0c16 0xb439f40038256) (w 0x89c001859b0e82 0x145428c851f00fa 0x134003801300ee 0x21fc441885d08f2))) (q (q (w 0xec3d281b300c2 0x1f92001c0050106 0x21fc001886d07ba 0x1a401d87a510ee) (w 0x1400087c30012 0x172406b80308003 0x260d780708007 0x1bc00d80f1059e)) (q (w 0x2fd401187e08027 0x1e5437e8af3025a 0xf2c6a3879f0f16 0x642f081690b92) (w 0x9446e44019800a 0x171c03880d10636 0x11b409680130f9a 0x1745798ae50a2a))))) (q (q (q (q (w 0x219c41687bd0186 0x142f085c90a7a 0xc2c0b180368027 0x17401482cf00e6) (w 0x84c142881e8037 0x1fac2c18dbd083a 0x6fc1c086e116aa 0x211c43788871102)) (q (w 0x1e7a011c00501a6 0xa60028d4709c2 0xb6002887b124d 0x20c4113802f0149) (w 0xe042f088690e8a 0xb60df802d09c2 0xb441f84e11075 0x8e00280230052))) (q (q (w 0x20a4016ca290cb9 0x17641e58023077a 0x17240018a371876 0x178401c402f800a) (w 0x14438809b0b02 0x20ac2e5801a8063 0x21c427088650062 0x14017883d0136)) (q (w 0x8e1e580228037 0x2d043e280c311d1 0xbe00280d310de 0xbc00c87450025) (w 0x211a009c023064e 0xc9c009883f0e8a 0x172451b8c3b0bb2 0x1d12009c0050036)))) (q (q (q (w 0x26c43887bb09f2 0x430e801b0026 0x3c3de4013800a 0xf2c3cf887b105a) (w 0xb1c0264019800a 0xffa00dc6030a0e 0x131c5fd80370256 0x6c51b40238702)) (q (w 0x13200dc023098e 0x28dc67a823b0c06 0x1400c883e8047 0x6c0b482208033) (w 0x145404b80c71cae 0x6e00080410046 0x1c241c3816d049d 0x347c71d80490bce))) (q (q (w 0x14ec53a8d690a6a 0x6400d8797104a 0x25c1e580230a2a 0x4c0208043018e) (w 0x37c07740198002 0x307a00dc5c90996 0xa6402d8449038a 0x6fc0808dbd0f02)) (q (w 0x14c1c0801b0f3e 0x3140018067105a 0xff400f4023800a 0x191466184110926) (w 0x163434683d704ce 0x26bc39d88a70b36 0x1c3438788ef118a 0xa6c14f870b0e12))))))))) (q (q (q (q (q (q (w 0x13cc63685370546 0x219c01187bd0372 0x142f9887b107e 0x79c56c87608047) (w 0x1844018c0b5005f 0x2d142ef8065002e 0x25dc10940398c16 0x1ce43b185a1114e)) (q (w 0x139c16a8081089e 0x227c2bf85830072 0x1e843ca83dd0702 0x14ec1e580670f36) (w 0x12629d80568087 0x124370857f0071 0x1c22024c5f309ce 0x59429b80930056))) (q (q (w 0x347c14f85190092 0x8243f58dbd007e 0x5ac2f98381009e 0x6c02181bf0796) (w 0xc03380c500a6 0x4c02080190046 0x124057402b8002 0x10743458dad135a)) (q (w 0x146428f85830b0a 0x20a41ee8221113e 0x10c0df802b02d2 0xf2c0b580230a76) (w 0x14c00d803d0006 0x4c0208067018a 0x5a015c0190002 0x1b45a28611005e)))) (q (q (q (w 0x10746d6804709ce 0xbe2f987eb16aa 0x2fd46ec87d51361 0xe1c315868d0d2a) (w 0x160c2bf802f070a 0x10e29d889f0b0a 0x2bfc0328031002d 0x139c295860b168a)) (q (w 0x1d8470280cc8063 0xc406d87250e6e 0x227c2bf8043037a 0x1e5c4fb88250a76) (w 0x6c01588411076 0x19c1e58053007a 0x6401180c50006 0x1400080130082))) (q (q (w 0xae08d8ab08037 0xac1ba8dfd0ef9 0x2fe2015c3810236 0x24fc28a811b181e) (w 0xc629d87eb1a3e 0x1ea019c4cb0065 0x139c01c803104fa 0x1b842c285830afe)) (q (w 0x7a018c38116aa 0x216c02383fd0546 0x191c0188a4b18da 0x160c3f58b55083a) (w 0xe0401583dd0dc2 0x33a00fc3cb0be6 0x1c5c20886cd0042 0x36f414d80350da6))))) (q (q (q (q (w 0x16145fa867d135a 0xf7444f82210b06 0x3d4019801f001a 0x14ec1e584cb1552) (w 0x160c1b2400d8b92 0x227c52587d30196 0xf746f284f311d2 0x3472b879b0f16)) (q (w 0x64011853b007e 0x6c00080130082 0x4140968008801b 0x1ee400788290013) (w 0xcac017400f8796 0x94345820b1806 0xe043f58b55009e 0x227c2c1857f037e))) (q (q (w 0x1ec200fc53b07ba 0xf743f2801f0012 0x8c1e5803f001e 0x4c00c800d0082) (w 0x34a2004c01b0002 0x14407a8047016a 0x1f943cb84cb1552 0x20ec4fb87b309e6)) (q (w 0x6400d8009106e 0x400980410be6 0x28f411d4009800a 0x112407880a0801b) (w 0xab407180870016 0x12c5f6400b839a 0x3e0028479098e 0x4ac49f82570115)))) (q (q (q (w 0x13ac28a851f038e 0x310464c829d070a 0x21a4003822713d2 0x1443385810bc2) (w 0x4e1e5886f1052 0x1724069802908c1 0x540514019800a 0x278c0138519083a)) (q (w 0x22042f084f1053a 0x23a00ac00510f6 0x1cfc66e8e051782 0x146428f8723118a) (w 0x32844d886d3141e 0x161408b878900c6 0x221c44f800b0b06 0x5429d84e107ba))) (q (q (w 0xef4016400b8076 0x6400283cb0016 0x1c01e800f0026 0x38c00180bb00a6) (w 0xe00080090076 0x42406985e10c7d 0x13e44f14007800a 0x2e00288810f7a)) (q (w 0xfcc3e281b31235 0xf540958c87003a 0x17245fd871f006e 0x2c29d84c708f2) (w 0xb62005c00d0a2a 0x35447f812b0112 0x13744f1852d1786 0x1724003800b09ce)))))) (q (q (q (w 0x3428a84c708f2 0xc00080090732 0xa4230806a800f 0x172401d839901a6) (w 0x1f943e2400b800a 0x36002886f1682 0x17c39188c504fd 0x6cc138870918da)) (q (w 0x15c420e87bd0022 0x9c3a2829d0a32 0x142f089e31882 0xc9c1e5800b001a) (w 0x40048003000e 0x13140cf84048007 0x16fc2e28b330132 0x63c0788017008a))) (q (q (w 0xee41e08079031a 0xec03a8055010a 0x324c30c80610b92 0xe00480010006) (w 0x1eec44e8e210161 0x1d142cd84f90e6e 0x21c42c084e110ca 0x400480030136)) (w 0xe95000a 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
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
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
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
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h20 h28 h36 h44 h48 h51 h56 h58 h59 h63 h64 h79 h92 h100 h112 h120 h122 h127 h188
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u56 (R u48 (R u36 Z2028 36) 48) 56)
  have u115 := (R u51 Z2594 51)
  have u52 := (R u56 (R u51 (R u36 Z2653 36) 51) 56)
  have u55 := (R u63 (R u56 (R u51 Z2811 51) 56) 63)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2649128 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4023 u20 20),(R u1 Z3 1),(R u1 Z3 1)⟩,Z929,(R u51 Z1785 51),Z3199⟩,⟨⟨(R Z296 u69 69),Z4146,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u21 Z1131 21),(R u121 Z2106 121),Z3501⟩,⟨Z516,Z1381,Z2361,Z3724⟩,⟨Z717,(R u63 Z1560 63),(R u56 Z2764 56),Z3910⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4047 u60 60),(R u1 Z38 1),(R u1 Z38 1)⟩,Z1019,(R u101 Z1890 101),Z3317⟩,⟨Z405,(R u56 Z1198 56),(R Z2166 u122 122),Z3564⟩,⟨Z548,(R u85 Z1482 85),(R u63 Z2394 63),Z3783⟩,⟨(R u79 Z771 79),Z1620,(R (R u56 (R (R (R Z2884 u40 40) u52 52) u55 55) 56) u64 64),Z3934⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4073,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1934 101),Z3351⟩,⟨Z471,(R u57 Z1251 57),Z2220,Z3614⟩,⟨(R (R Z590 u28 28) u44 44),Z1515,Z2547,Z3832⟩,⟨(R u48 Z797 48),(R Z1658 u92 92),(R u121 Z2942 121),Z3956⟩⟩,⟨⟨⟨(R u36 Z156 36),Z4099,(R u36 Z156 36),(R u36 Z156 36)⟩,(R u21 Z1081 21),(R u101 Z1998 101),Z3433⟩,⟨Z496,(R Z1313 u58 58),(R u101 Z2310 101),Z3666⟩,⟨(R u79 Z647 79),Z1538,(R (R (R (R u51 Z2616 51) u52 52) u55 55) u59 59),Z3882⟩,⟨(R u85 (R u65 Z868 65) 85),(R u36 Z1728 36),(R u63 (R u57 Z3106 57) 63),Z3997⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4029 u20 20),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u51 Z954 51),(R (R (R (R u36 Z1839 36) u40 40) u44 44) u52 52),(R Z3207 u122 122)⟩,⟨⟨(R u79 Z335 79),Z4159,(R u79 Z335 79),(R u79 Z335 79)⟩,(R Z1154 u55 55),Z2135,Z3521⟩,⟨Z528,(R Z1390 u92 92),Z2373,Z3758⟩,⟨Z721,Z1580,(R u56 Z2768 56),Z3916⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4054,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1027,(R u101 Z1895 101),Z3322⟩,⟨(R u1 Z421 1),Z1214,Z2170,Z3570⟩,⟨(R u79 Z555 79),Z1496,(R (R Z2429 u112 112) u127 127),Z3789⟩,⟨(R u79 Z775 79),(R (R Z1631 u28 28) u64 64),(R u57 Z2925 57),Z3941⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4081,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1064 85),(R u101 Z1938 101),Z3378⟩,⟨Z475,(R u121 Z1271 121),Z2253,Z3618⟩,⟨Z604,Z1519,(R (R Z2565 u52 52) u58 58),Z3861⟩,⟨(R u79 Z808 79),(R u37 (R u1 Z1677 1) 37),(R u121 Z3028 121),(R Z3982 u20 20)⟩⟩,⟨⟨⟨Z173,Z4118,Z173,Z173⟩,(R u85 Z1103 85),(R (R (R Z2062 u100 100) u112 112) u120 120),Z3439⟩,⟨Z500,(R (R Z1336 u92 92) u122 122),(R u48 Z2330 48),Z3686⟩,⟨(R Z669 u69 69),Z1542,Z2688,Z3886⟩,⟨Z901,Z1755,(R u63 (R u57 Z3118 57) 63),Z4006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4035,(R u65 Z26 65),(R u65 Z26 65)⟩,Z968,(R (R (R (R u36 Z1844 36) u40 40) u44 44) u52 52),(R (R u63 (R (R Z3233 u55 55) u59 59) 63) u64 64)⟩,⟨Z370,(R u85 Z1167 85),(R Z2142 u58 58),Z3540⟩,⟨(R u79 Z539 79),Z1447,(R Z2377 u112 112),Z3762⟩,⟨(R u79 Z761 79),(R u79 Z1587 79),Z2797,(R Z3922 u20 20)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4060,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1037 u92 92),(R u101 (R Z1904 u69 69) 101),Z3327⟩,⟨(R u65 Z443 65),Z1222,(R (R Z2194 u44 44) u59 59),Z3577⟩,⟨Z565,Z1504,(R (R u48 (R Z2458 u44 44) 48) u64 64),Z3817⟩,⟨Z789,Z1646,(R (R (R u57 Z2929 57) u58 58) u59 59),Z3945⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4087,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1069 85),(R u37 Z1969 37),Z3418⟩,⟨Z480,Z1282,(R (R Z2271 u100 100) u112 112),Z3635⟩,⟨Z613,Z1525,Z2583,Z3874⟩,⟨Z815,(R u101 (R u65 Z1703 65) 101),Z3084,Z3986⟩⟩,⟨⟨⟨Z181,Z4125,Z181,Z181⟩,(R u85 Z1107 85),(R u57 Z2070 57),Z3454⟩,⟨Z504,(R (R Z1340 u92 92) u122 122),(R u48 Z2341 48),Z3712⟩,⟨Z693,Z1546,(R u37 (R u21 Z2710 21) 37),Z3899⟩,⟨Z920,(R Z1761 u100 100),(R Z3155 u127 127),(R Z4012 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4040,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z985 u115 115),(R u37 Z1880 37),Z3303⟩,⟨Z401,Z1182,Z2154,Z3550⟩,⟨(R u79 Z544 79),(R u21 Z1461 21),(R u63 (R u48 Z2385 48) 63),Z3776⟩,⟨(R u79 Z766 79),Z1606,(R (R (R Z2854 u115 115) u120 120) u127 127),Z3927⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4066,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1041 u92 92),(R u37 Z1912 37),Z3335⟩,⟨Z462,(R u57 Z1239 57),Z2211,Z3601⟩,⟨Z576,Z1511,Z2488,Z3828⟩,⟨(R u48 Z793 48),(R Z1654 u92 92),(R u121 Z2938 121),Z3950⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4093,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1077 21),(R u101 Z1987 101),Z3427⟩,⟨Z489,(R Z1309 u28 28),(R u37 Z2291 37),Z3656⟩,⟨(R Z617 u92 92),Z1532,(R Z2591 u122 122),Z3878⟩,⟨(R u21 (R u1 Z842 1) 21),(R u36 Z1724 36),(R (R Z3101 u92 92) u122 122),Z3991⟩⟩,⟨⟨⟨Z287,Z4131,Z287,Z287⟩,(R u85 Z1112 85),(R u121 Z2093 121),Z3489⟩,⟨Z509,(R (R Z1364 u28 28) u59 59),(R u48 Z2345 48),Z3718⟩,⟨Z705,Z1553,(R u101 (R u85 Z2742 85) 101),Z3903⟩,⟨Z924,(R u51 (R u36 Z1773 36) 51),(R (R Z3179 u58 58) u64 64),(R Z4018 u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4024 u20 20),(R u1 Z5 1),(R u1 Z5 1)⟩,Z932,Z1809,Z3200⟩,⟨⟨(R (R Z321 u5 5) u15 15),(R Z4156 u60 60),(R (R Z321 u5 5) u15 15),(R (R Z321 u5 5) u15 15)⟩,(R u21 Z1140 21),(R u121 Z2109 121),Z3506⟩,⟨Z520,Z1384,Z2362,Z3746⟩,⟨Z718,(R u63 Z1562 63),(R u56 Z2765 56),Z3912⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4048,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1021,(R u101 Z1891 101),Z3318⟩,⟨Z406,(R u56 Z1202 56),(R Z2167 u122 122),Z3566⟩,⟨(R u79 Z550 79),(R u85 Z1484 85),(R u63 Z2399 63),Z3784⟩,⟨(R u79 Z772 79),(R (R Z1628 u28 28) u64 64),(R (R u56 (R (R Z2885 u40 40) u52 52) 56) u64 64),Z3935⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4074,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1060 85),(R u101 Z1935 101),Z3352⟩,⟨Z472,Z1256,Z2221,Z3615⟩,⟨(R (R Z591 u28 28) u44 44),Z1516,Z2560,Z3833⟩,⟨(R u79 Z804 79),Z1659,(R u121 Z2943 121),(R Z3958 u60 60)⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4100,(R u36 Z159 36),(R u36 Z159 36)⟩,(R u21 Z1082 21),(R u101 Z1999 101),Z3434⟩,⟨Z497,(R (R Z1314 u28 28) u58 58),(R u101 Z2317 101),Z3668⟩,⟨(R u79 Z648 79),Z1539,(R (R (R u51 Z2618 51) u52 52) u59 59),Z3883⟩,⟨(R u85 (R u65 Z873 65) 85),Z1729,(R u57 Z3111 57),Z3998⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4031 u20 20) u60 60),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u51 Z956 51),(R (R (R u36 Z1841 36) u40 40) u52 52),(R Z3209 u122 122)⟩,⟨⟨(R u79 Z343 79),(R Z4165 u60 60),(R u79 Z343 79),(R u79 Z343 79)⟩,(R u85 Z1156 85),(R (R Z2138 u44 44) u58 58),Z3522⟩,⟨Z532,(R Z1391 u92 92),Z2374,Z3759⟩,⟨Z723,(R u79 Z1582 79),Z2770,Z3918⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4055,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1031,(R u101 Z1896 101),Z3323⟩,⟨Z429,Z1216,Z2183,Z3572⟩,⟨(R u79 Z556 79),Z1500,(R u48 Z2439 48),Z3791⟩,⟨(R u79 Z776 79),(R (R Z1632 u28 28) u64 64),(R u57 Z2926 57),Z3942⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4082,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1065 85),(R u101 Z1939 101),Z3385⟩,⟨Z477,(R u121 Z1274 121),Z2259,Z3619⟩,⟨Z606,Z1520,(R (R Z2567 u52 52) u58 58),Z3866⟩,⟨(R u79 Z809 79),(R u37 (R u1 Z1678 1) 37),(R u121 Z3029 121),Z3983⟩⟩,⟨⟨⟨Z175,Z4119,Z175,Z175⟩,(R u85 Z1104 85),(R (R (R Z2063 u100 100) u112 112) u120 120),Z3445⟩,⟨Z501,(R (R Z1337 u92 92) u122 122),(R u48 Z2332 48),Z3707⟩,⟨Z671,Z1543,(R (R (R Z2694 u100 100) u115 115) u120 120),Z3895⟩,⟨Z903,Z1756,(R u121 Z3137 121),Z4007⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4036,(R u65 Z27 65),(R u65 Z27 65)⟩,Z970,(R u37 Z1875 37),(R (R u63 (R Z3234 u59 59) 63) u64 64)⟩,⟨Z391,(R u85 Z1169 85),(R (R Z2143 u44 44) u58 58),Z3542⟩,⟨Z541,(R u21 Z1449 21),(R Z2379 u112 112),Z3763⟩,⟨(R u79 Z762 79),(R u79 Z1591 79),Z2799,Z3923⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4062 u60 60),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1038,Z1905,Z3328⟩,⟨Z455,Z1225,(R (R Z2195 u44 44) u59 59),Z3578⟩,⟨Z566,Z1506,(R (R u48 (R Z2459 u40 40) 48) u64 64),Z3823⟩,⟨(R u48 Z790 48),Z1647,(R u121 Z2935 121),Z3946⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4088,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1073 85),(R (R Z1983 u40 40) u55 55),Z3420⟩,⟨Z481,Z1288,(R (R Z2275 u100 100) u112 112),Z3652⟩,⟨(R Z614 u92 92),Z1527,Z2586,Z3875⟩,⟨Z817,(R u101 (R u65 Z1704 65) 101),Z3095,Z3987⟩⟩,⟨⟨⟨Z184,Z4127,Z184,Z184⟩,(R u85 Z1109 85),(R u57 Z2074 57),Z3456⟩,⟨Z505,Z1341,(R u48 Z2342 48),Z3713⟩,⟨Z694,Z1547,(R u37 (R u21 Z2719 21) 37),(R Z3900 u20 20)⟩,⟨Z921,Z1765,Z3158,Z4013⟩⟩⟩,⟨⟨⟨⟨Z35,Z4042,Z35,Z35⟩,(R Z988 u115 115),(R u37 Z1885 37),(R (R (R Z3311 u112 112) u120 120) u127 127)⟩,⟨Z402,(R u56 Z1191 56),Z2156,Z3551⟩,⟨(R u79 Z545 79),(R u85 Z1475 85),(R u48 Z2387 48),Z3778⟩,⟨(R u79 Z767 79),Z1608,(R (R u56 (R (R (R Z2880 u40 40) u52 52) u55 55) 56) u64 64),Z3929⟩⟩,⟨⟨⟨Z87,Z4068,Z87,Z87⟩,(R u21 Z1044 21),(R u37 Z1913 37),Z3337⟩,⟨Z463,(R u57 Z1242 57),Z2217,Z3602⟩,⟨(R Z587 u44 44),Z1512,(R u57 (R u51 Z2490 51) 57),Z3829⟩,⟨Z794,(R Z1655 u92 92),(R u121 Z2939 121),Z3951⟩⟩,⟨⟨⟨Z139,Z4094,Z139,Z139⟩,(R u21 Z1078 21),(R u101 Z1988 101),Z3428⟩,⟨Z491,(R (R Z1310 u28 28) u58 58),(R u37 Z2294 37),Z3658⟩,⟨(R (R Z642 u5 5) u15 15),Z1533,(R Z2592 u122 122),Z3879⟩,⟨(R u21 (R u1 Z847 1) 21),(R u36 Z1725 36),(R (R Z3102 u92 92) u122 122),Z3992⟩⟩,⟨⟨⟨Z288,Z4142,Z288,Z288⟩,Z1128,(R u121 Z2096 121),Z3491⟩,⟨Z510,(R (R Z1365 u28 28) u59 59),Z2346,Z3719⟩,⟨Z706,Z1554,(R u101 (R u85 Z2745 85) 101),Z3905⟩,⟨Z925,(R u36 Z1774 36),(R (R Z3180 u58 58) u64 64),(R Z4019 u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4026 u20 20),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z934,(R (R Z1814 u100 100) u115 115),(R Z3205 u122 122)⟩,⟨⟨(R u79 Z331 79),(R Z4157 u60 60),(R u79 Z331 79),(R u79 Z331 79)⟩,(R u21 Z1141 21),Z2112,Z3517⟩,⟨Z521,(R Z1388 u92 92),Z2365,Z3747⟩,⟨Z719,(R u63 Z1566 63),(R u56 Z2766 56),Z3913⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4050,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1022,(R u101 Z1892 101),Z3319⟩,⟨(R u1 Z408 1),(R Z1203 u20 20),(R Z2168 u122 122),Z3568⟩,⟨(R u79 Z551 79),(R u85 Z1487 85),(R u79 Z2421 79),Z3786⟩,⟨(R u79 Z773 79),(R (R Z1629 u28 28) u64 64),(R u57 Z2923 57),(R Z3937 u60 60)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4076 u60 60),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1061 85),(R u101 Z1936 101),Z3357⟩,⟨Z473,(R u121 Z1265 121),Z2222,Z3616⟩,⟨Z595,Z1517,(R (R Z2562 u52 52) u58 58),Z3835⟩,⟨(R u79 Z805 79),(R u37 (R u1 Z1666 1) 37),(R u121 Z2944 121),Z3959⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4114,(R Z162 u20 20),(R Z162 u20 20)⟩,(R u21 Z1083 21),Z2009,Z3436⟩,⟨Z498,Z1319,Z2325,Z3670⟩,⟨Z651,Z1540,(R (R (R (R u51 Z2619 51) u52 52) u55 55) u59 59),Z3884⟩,⟨(R u85 (R u65 Z875 65) 85),Z1732,(R u57 Z3112 57),Z4001⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4032 u20 20),(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z957 u20 20),(R (R (R u36 Z1842 36) u44 44) u52 52),(R Z3210 u122 122)⟩,⟨(R u79 Z344 79),(R u85 Z1157 85),(R (R Z2140 u44 44) u58 58),Z3524⟩,⟨(R Z534 u15 15),(R Z1392 u92 92),Z2375,Z3760⟩,⟨(R u79 Z756 79),Z1584,Z2778,Z3920⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4057,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1034,(R u101 Z1898 101),Z3325⟩,⟨(R u65 Z434 65),Z1219,(R (R Z2191 u44 44) u59 59),Z3574⟩,⟨(R u79 Z557 79),Z1501,(R (R u48 (R (R Z2456 u40 40) u44 44) 48) u64 64),Z3792⟩,⟨Z777,Z1636,(R u57 Z2927 57),(R Z3943 u20 20)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4083,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1066 85),(R u101 Z1941 101),Z3401⟩,⟨Z478,(R u121 Z1277 121),Z2265,Z3620⟩,⟨Z609,Z1521,Z2579,Z3868⟩,⟨(R u79 Z811 79),(R u101 (R u65 Z1692 65) 101),(R u121 Z3041 121),Z3984⟩⟩,⟨⟨⟨Z178,(R Z4121 u60 60),Z178,Z178⟩,(R u85 Z1105 85),Z2064,Z3447⟩,⟨Z502,(R (R Z1338 u92 92) u122 122),(R u48 Z2333 48),Z3708⟩,⟨Z683,Z1544,(R (R (R Z2696 u100 100) u115 115) u120 120),Z3896⟩,⟨(R Z904 u20 20),Z1758,(R u121 Z3138 121),Z4008⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4037,(R u65 Z31 65),(R u65 Z31 65)⟩,Z979,(R u37 Z1876 37),(R (R u63 (R (R Z3236 u55 55) u59 59) 63) u64 64)⟩,⟨Z392,(R u85 Z1170 85),Z2144,Z3545⟩,⟨Z542,(R u21 Z1452 21),Z2382,Z3764⟩,⟨(R u79 Z763 79),(R u79 Z1596 79),(R Z2802 u120 120),Z3924⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4063,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1039 u92 92),(R u37 Z1910 37),Z3331⟩,⟨Z459,(R Z1232 u120 120),Z2200,Z3579⟩,⟨Z567,Z1507,(R (R u48 (R (R Z2460 u40 40) u44 44) 48) u64 64),Z3826⟩,⟨Z791,Z1648,(R u121 Z2936 121),Z3947⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4091,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1985 101),Z3422⟩,⟨Z486,Z1294,(R u37 Z2278 37),Z3653⟩,⟨(R Z615 u92 92),Z1529,(R Z2588 u122 122),Z3876⟩,⟨Z830,Z1712,(R Z3099 u122 122),Z3988⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4128,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u85 Z1110 85),(R u57 Z2076 57),Z3458⟩,⟨Z506,Z1358,(R u48 Z2343 48),Z3715⟩,⟨Z697,Z1548,(R u37 (R u21 Z2720 21) 37),Z3901⟩,⟨Z922,(R u36 Z1770 36),Z3167,Z4014⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4044,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1016,(R u37 (R Z1888 u5 5) 37),(R (R (R Z3314 u112 112) u120 120) u127 127)⟩,⟨Z403,(R u56 Z1192 56),Z2158,Z3560⟩,⟨Z546,(R u85 Z1478 85),(R u63 (R u48 Z2388 48) 63),Z3780⟩,⟨(R u79 Z768 79),Z1609,(R (R u56 (R (R Z2881 u52 52) u55 55) 56) u64 64),Z3930⟩⟩,⟨⟨⟨Z88,Z4069,Z88,Z88⟩,(R u21 Z1050 21),(R u101 Z1932 101),Z3339⟩,⟨Z469,(R u57 Z1245 57),Z2218,Z3603⟩,⟨(R (R Z588 u28 28) u44 44),Z1513,(R Z2537 u115 115),Z3830⟩,⟨(R u48 Z795 48),Z1656,(R u121 Z2940 121),Z3953⟩⟩,⟨⟨⟨Z141,(R Z4097 u60 60),Z141,Z141⟩,(R u21 Z1079 21),(R u101 Z1995 101),Z3430⟩,⟨Z492,(R (R Z1311 u28 28) u58 58),(R u101 Z2304 101),Z3660⟩,⟨(R (R Z644 u5 5) u15 15),Z1536,(R Z2593 u122 122),Z3880⟩,⟨(R u21 (R u1 Z849 1) 21),(R u36 Z1726 36),(R (R Z3104 u92 92) u122 122),Z3995⟩⟩,⟨⟨⟨Z290,Z4143,Z290,Z290⟩,Z1129,(R u121 Z2100 121),Z3495⟩,⟨Z512,(R (R Z1366 u28 28) u59 59),Z2348,Z3721⟩,⟨Z714,(R u63 Z1557 63),(R u101 (R u85 Z2746 85) 101),Z3907⟩,⟨Z926,(R u51 (R u36 Z1775 36) 51),(R (R Z3181 u58 58) u64 64),(R Z4020 u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4028 u20 20),(R u65 Z19 65),(R u65 Z19 65)⟩,Z936,(R u36 Z1822 36),(R Z3206 u122 122)⟩,⟨⟨(R u79 Z334 79),Z4158,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u21 Z1143 21),Z2117,Z3519⟩,⟨Z522,(R Z1389 u92 92),Z2372,Z3756⟩,⟨Z720,(R u63 Z1571 63),(R u56 Z2767 56),(R Z3915 u60 60)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4052,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1025,(R u101 Z1894 101),Z3321⟩,⟨(R u1 Z417 1),Z1213,(R Z2169 u122 122),Z3569⟩,⟨Z554,(R u85 Z1488 85),(R u79 Z2426 79),Z3787⟩,⟨(R u79 Z774 79),(R Z1630 u64 64),(R u57 Z2924 57),Z3938⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4077,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1062 85),(R u101 Z1937 101),Z3359⟩,⟨Z474,(R u121 Z1268 121),Z2252,Z3617⟩,⟨Z600,Z1518,(R (R Z2563 u52 52) u58 58),Z3854⟩,⟨(R u79 Z806 79),(R u37 (R u1 Z1672 1) 37),(R (R u121 Z2945 121) u122 122),(R Z3981 u20 20)⟩⟩,⟨⟨⟨Z172,Z4116,Z172,Z172⟩,(R u21 Z1085 21),(R (R (R Z2058 u100 100) u112 112) u120 120),Z3437⟩,⟨Z499,Z1320,Z2329,Z3684⟩,⟨(R u79 Z656 79),Z1541,(R (R (R u51 Z2620 51) u55 55) u59 59),Z3885⟩,⟨Z883,Z1737,(R u63 (R u57 Z3117 57) 63),Z4002⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4034,(R u65 Z25 65),(R u65 Z25 65)⟩,Z967,(R (R (R (R u36 Z1843 36) u40 40) u44 44) u52 52),(R (R u63 (R (R Z3232 u55 55) u59 59) 63) u64 64)⟩,⟨Z359,(R u85 Z1166 85),(R (R Z2141 u44 44) u58 58),Z3525⟩,⟨(R Z538 u15 15),Z1393,(R Z2376 u112 112),Z3761⟩,⟨(R u79 Z760 79),(R u79 Z1585 79),Z2796,Z3921⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4059,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1036 u92 92),(R u101 Z1901 101),Z3326⟩,⟨(R u65 Z441 65),Z1220,(R (R Z2193 u44 44) u59 59),Z3575⟩,⟨Z558,Z1503,(R u48 (R (R Z2457 u40 40) u44 44) 48),Z3816⟩,⟨Z788,Z1641,(R u57 Z2928 57),Z3944⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4084,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1068 85),Z1958,Z3412⟩,⟨Z479,(R u121 Z1280 121),(R (R Z2270 u100 100) u112 112),Z3632⟩,⟨(R Z612 u92 92),Z1524,Z2580,Z3873⟩,⟨Z814,(R u101 (R u65 Z1698 65) 101),Z3083,Z3985⟩⟩,⟨⟨⟨Z179,Z4122,Z179,Z179⟩,(R u85 Z1106 85),(R u57 Z2067 57),Z3451⟩,⟨Z503,(R Z1339 u122 122),(R u48 Z2340 48),Z3710⟩,⟨Z692,Z1545,Z2700,Z3898⟩,⟨(R Z906 u20 20),(R Z1760 u100 100),(R u121 Z3150 121),(R Z4011 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4039,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z984 u115 115),(R u37 Z1879 37),(R u63 (R (R Z3237 u55 55) u59 59) 63)⟩,⟨Z400,Z1180,Z2147,Z3546⟩,⟨(R u79 Z543 79),(R u21 Z1456 21),(R u48 Z2383 48),Z3775⟩,⟨(R u79 Z764 79),(R Z1601 u127 127),(R Z2803 u120 120),Z3925⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4065,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z1040 u92 92),(R u37 Z1911 37),Z3333⟩,⟨Z460,Z1235,Z2203,Z3598⟩,⟨Z570,Z1510,(R (R u48 (R (R Z2461 u40 40) u44 44) 48) u64 64),Z3827⟩,⟨(R u48 Z792 48),(R Z1653 u92 92),(R u121 Z2937 121),Z3948⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4092,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1076,(R u101 Z1986 101),Z3425⟩,⟨Z488,Z1305,(R u37 Z2287 37),Z3654⟩,⟨(R Z616 u92 92),Z1530,(R Z2589 u122 122),Z3877⟩,⟨(R u21 (R u1 Z836 1) 21),(R u36 Z1723 36),(R (R Z3100 u92 92) u122 122),Z3990⟩⟩,⟨⟨⟨Z284,(R Z4130 u60 60),Z284,Z284⟩,(R u85 Z1111 85),(R u57 Z2080 57),Z3488⟩,⟨Z507,(R (R Z1363 u28 28) u59 59),(R u48 Z2344 48),Z3716⟩,⟨Z702,Z1550,(R u101 (R u85 Z2736 85) 101),Z3902⟩,⟨Z923,(R u51 (R u36 Z1771 36) 51),Z3178,(R Z4017 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4045,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1018,(R u101 Z1889 101),(R (R (R Z3315 u112 112) u120 120) u127 127)⟩,⟨Z404,(R u56 Z1197 56),(R Z2164 u122 122),Z3563⟩,⟨Z547,(R u85 Z1481 85),(R u63 (R u48 Z2390 48) 63),Z3782⟩,⟨(R u79 Z769 79),Z1614,(R (R u56 (R (R Z2883 u40 40) u55 55) 56) u64 64),Z3932⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4071,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1057 21),(R u101 Z1933 101),Z3341⟩,⟨Z470,(R u57 Z1248 57),Z2219,Z3613⟩,⟨(R (R Z589 u28 28) u44 44),Z1514,Z2541,Z3831⟩,⟨(R u48 Z796 48),(R Z1657 u92 92),(R u121 Z2941 121),Z3955⟩⟩,⟨⟨⟨(R u36 Z150 36),(R Z4098 u60 60),(R u36 Z150 36),(R u36 Z150 36)⟩,(R u21 Z1080 21),(R u101 Z1997 101),Z3432⟩,⟨Z495,(R (R Z1312 u28 28) u58 58),(R u101 Z2307 101),Z3665⟩,⟨(R u79 Z645 79),Z1537,(R (R (R (R u51 Z2615 51) u52 52) u55 55) u59 59),Z3881⟩,⟨(R u85 (R u65 Z862 65) 85),(R u36 Z1727 36),Z3105,Z3996⟩⟩,⟨⟨⟨Z293,(R Z4145 u60 60),Z293,Z293⟩,(R u21 Z1130 21),(R u121 Z2102 121),Z3496⟩,⟨Z515,Z1379,Z2354,Z3722⟩,⟨Z715,Z1558,Z2753,Z3908⟩,⟨Z927,(R u51 Z1782 51),(R (R Z3184 u58 58) u64 64),(R Z4021 u20 20)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
