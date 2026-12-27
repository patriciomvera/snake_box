import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s2695113 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15435915366) (lf 57349) (lf 57349)) (lf 7583703085) (lf 53332555817045) (lf 3522845)) (node (lf 96217938927759) (lf 516155) (lf 9445746397715736690848) (lf 3473751)) (node (lf 3959676955) (lf 1695949) (lf 110016824881924623630434348) (lf 10939924496)) (node (lf 15503515783) (lf 1080978823360118928) (lf 8389615707) (lf 1925288))) (node (node (lf 2483101701) (lf 12550840499) (lf 105181121531399715726983244) (lf 3326251)) (node (lf 14161191059) (lf 581699) (lf 1062977070778040516) (lf 3457381)) (node (lf 10551960982613777399830) (lf 7315628109) (lf 7584210991) (lf 10603749406)) (node (lf 876589) (lf 1531274456545771588) (lf 1153060609606910172) (lf 14227767363))) (node (node (lf 1543577607) (lf 828761849185206420) (lf 6376087583) (lf 3408193)) (node (lf 5704687637) (lf 125908377247941) (lf 1071984270166999206) (lf 3375473)) (node (lf 319523) (lf 5302181903) (lf 1657386792662171696) (lf 548899)) (node (lf 7315234853) (lf 1540282755446358038) (lf 17248944352) (lf 983107))) (node (node (lf 1122313) (lf 4228341787) (lf 193520556818524) (lf 3293515)) (node (lf 118208171532435) (lf 118211393151111) (lf 1007723) (lf 3187075)) (node (lf 125906229469349) (lf 62128917192783) (lf 679987) (lf 1925283)) (node (lf 91277957943850287122137102) (lf 15034163414) (lf 3293453) (lf 14362173526)))) (node (node (node (node (lf 1106053) (lf 138553901154406) (lf 1106053) (lf 1106053)) (lf 132503030849705) (lf 6241869909) (lf 3227941)) (node (lf 7674566190327676371080) (lf 4228243487) (lf 106993846205060452603936802) (lf 3211615)) (node (lf 120407194820755) (lf 1695939) (lf 132507057823917) (lf 13087408144)) (node (lf 101716168335497) (lf 5704933395) (lf 16980599003) (lf 12080144436))) (node (node (lf 4630683653) (lf 12550824083) (lf 139103322218709) (lf 3309873)) (node (lf 14161240211) (lf 1630403) (lf 1062977070777794724) (lf 3408231)) (node (lf 88521357615247) (lf 14832738501) (lf 132507192058063) (lf 123155906297886)) (node (lf 1433773) (lf 1531274456545656852) (lf 1153060608667254972) (lf 15033172035))) (node (node (lf 2617434119) (lf 12819308695) (lf 105784551419033653416149022) (lf 3547567)) (node (lf 117110136283283) (lf 954875284410613892) (lf 132506789404901) (lf 3482023)) (node (lf 1368227) (lf 14027448519) (lf 132507192107185) (lf 14227767331)) (node (lf 12684992677) (lf 122610110881991) (lf 3227907) (lf 117661971955796))) (node (node (lf 139273) (lf 16845873339) (lf 141302345490641) (lf 3178833)) (node (lf 14429708439) (lf 1035941177349128326) (lf 2056427) (lf 3416479)) (node (lf 6641602578041397330052) (lf 7584096337) (lf 2056371) (lf 1335416)) (node (lf 16040468655) (lf 6241869907) (lf 3375385) (lf 138552827412566)))) (node (node (node (node (lf 1204359) (lf 1925240) (lf 1204359) (lf 1204359)) (lf 132503030833297) (lf 6510321749) (lf 3211559)) (node (lf 7674638256168252833928) (lf 21475344432) (lf 59930162520133) (lf 3440993)) (node (lf 119859250970779) (lf 1679437) (lf 139104127590573) (lf 126453501706256)) (node (lf 8560118009301034123428) (lf 14430150867) (lf 2072701) (lf 123157382692916))) (node (node (lf 13221568645) (lf 1387137825643986964) (lf 1826911) (lf 3375413)) (node (lf 3556941843) (lf 5704884293) (lf 1612349146651181094) (lf 3178861)) (node (lf 8191210140627843104918) (lf 15906480269) (lf 1080995317913600174) (lf 15771877406)) (node (lf 1925295) (lf 990910679573217428) (lf 7449862207) (lf 15435874371))) (node (node (lf 10134560903) (lf 104465954128022) (lf 123710025162911) (lf 3408201)) (node (lf 1237015) (lf 6912860231) (lf 131957033582820) (lf 3252619)) (node (lf 55528894341157) (lf 16040714439) (lf 9445818464107209818288) (lf 15033172003)) (node (lf 1433647) (lf 118211661586583) (lf 3326211) (lf 14227955796))) (node (node (lf 1155085) (lf 16845856923) (lf 123709890961569) (lf 3391829)) (node (lf 153933104447496) (lf 180325276237892) (lf 62129722662957) (lf 3539325)) (node (lf 11745435815) (lf 132506252353743) (lf 137454121795762) (lf 1376323)) (node (lf 12819226767) (lf 14832853203) (lf 3490073) (lf 15772418144)))) (node (node (node (node (lf 1597587) (lf 138554572243056) (lf 1597587) (lf 1597587)) (lf 3959857203) (lf 68725718556749) (lf 3162411)) (node (lf 5570224147) (lf 21475344432) (lf 13134568224772871192612) (lf 3539297)) (node (lf 156136825372692) (lf 5436448781) (lf 9298240007368015970476) (lf 10603487262)) (node (lf 8560118009301034107016) (lf 14430134419) (lf 1711436586065690716) (lf 15772057652))) (node (node (lf 13221666949) (lf 101716973625493) (lf 6510338135) (lf 3506485)) (node (lf 434197) (lf 6778560517) (lf 131407277777063) (lf 3211631)) (node (lf 15033704606) (lf 6376005711) (lf 62129856946225) (lf 1376291)) (node (lf 1417261) (lf 1761367) (lf 210014103650366) (lf 1597547))) (node (node (lf 13355835527) (lf 12416622761) (lf 1008928926708908190) (lf 3162443)) (node (lf 5838725143) (lf 56630687948871) (lf 1925227) (lf 3449251)) (node (lf 99517413531813) (lf 8781650092566125265038) (lf 1007699) (lf 15435874339)) (node (lf 4228243495) (lf 999917878962077846) (lf 3514795) (lf 138552693194836))) (node (node (lf 95117487743109) (lf 103916332548268) (lf 9445746397716005191888) (lf 3539285)) (node (lf 18790662152) (lf 647245) (lf 68726792429645) (lf 3441023)) (node (lf 15503532199) (lf 123709085556881) (lf 3080313) (lf 15033761888)) (node (lf 1450033) (lf 14698569883) (lf 3293467) (lf 15301697636))))) (node (node (node (node (node (lf 548871) (lf 15772467302) (lf 548871) (lf 548871)) (lf 7583703057) (lf 68725987057755) (lf 3359007)) (node (lf 113810124972175) (lf 516143) (lf 9445746396616225063072) (lf 3490135)) (node (lf 6107160603) (lf 1679555) (lf 110016824868412175078228012) (lf 11275468816)) (node (lf 8486285992611741450374) (lf 1728595) (lf 8389615675) (lf 16107503728))) (node (node (lf 4630585349) (lf 12148170899) (lf 139103322218715) (lf 3522863)) (node (lf 10403111059) (lf 680003) (lf 1062977070778040484) (lf 3506533)) (node (lf 10551960982613777399822) (lf 7315496973) (lf 7449927759) (lf 13087522846)) (node (lf 876591) (lf 1531274456545771540) (lf 1153060609606910140) (lf 14228676692))) (node (node (lf 2617319431) (lf 846776247694688404) (lf 6376054863) (lf 3440961)) (node (lf 3556941829) (lf 117111747289221) (lf 1044962122311188646) (lf 3408241)) (node (lf 417827) (lf 7449862223) (lf 1657386792661942320) (lf 1597475)) (node (lf 7315234829) (lf 1540278906820018198) (lf 3162371) (lf 1597560))) (node (node (lf 73735) (lf 8254906427) (lf 193520556818512) (lf 3342667)) (node (lf 14429642899) (lf 127007486173319) (lf 1941739) (lf 3219847)) (node (lf 125905424130181) (lf 6510223437) (lf 1666398938913718322) (lf 16107044899)) (node (lf 11879702695) (lf 15034163412) (lf 3227927) (lf 15772336214)))) (node (node (node (node (lf 1204357) (lf 16107044971) (lf 1204357) (lf 1204357)) (lf 132503030849681) (lf 8389369947) (lf 3260709)) (node (lf 7674638247921714299016) (lf 12819325087) (lf 15504023779) (lf 3318163)) (node (lf 120409073901723) (lf 1794255) (lf 139104396091597) (lf 116557896908816)) (node (lf 128105521160359) (lf 6107619411) (lf 16980598971) (lf 13087703092))) (node (node (lf 4630814725) (lf 1482805) (lf 139103322218701) (lf 3227955)) (node (lf 7748434236364146507923) (lf 1728707) (lf 1892455) (lf 3424615)) (node (lf 122606352326799) (lf 15906480325) (lf 132507192058031) (lf 125354929586206)) (node (lf 1417379) (lf 121510599237829) (lf 8255299679) (lf 15033983072))) (node (node (lf 4764917767) (lf 12416508055) (lf 123710025195735) (lf 3178821)) (node (lf 117110136283269) (lf 1026932878448541828) (lf 128108608659625) (lf 3539313)) (node (lf 1466531) (lf 14966989007) (lf 141303419363537) (lf 14228414548)) (node (lf 12684992653) (lf 122610110881943) (lf 3252619) (lf 123159530176596))) (node (node (lf 92918464454791) (lf 12819325083) (lf 141302345490593) (lf 3293521)) (node (lf 14429642887) (lf 4765294601) (lf 1941613) (lf 3441021)) (node (lf 1368103) (lf 6510223377) (lf 1859795) (lf 16912449571)) (node (lf 12819226791) (lf 8255152219) (lf 3408153) (lf 125359358771296)))) (node (node (node (node (lf 1335431) (lf 16912449643) (lf 1335431) (lf 1335431)) (lf 132503030800529) (lf 68725987057741) (lf 3227943)) (node (lf 1204243) (lf 21475344432) (lf 1603340847750594628) (lf 3473761)) (node (lf 119859250946194) (lf 5436448837) (lf 130307497500845) (lf 9664552976)) (node (lf 8560081976655523119240) (lf 14698586323) (lf 1711436586065690716) (lf 125356405981236))) (node (node (lf 10000375941) (lf 169328347742228) (lf 53332690034775) (lf 3391797)) (node (lf 5704425491) (lf 6778626117) (lf 1612345298024710182) (lf 3195245)) (node (lf 8191210140627843072142) (lf 8707854109071898083468) (lf 1076488969238724782) (lf 131951999451166)) (node (lf 1532067) (lf 972894631594852500) (lf 210014909087838) (lf 15436636262))) (node (node (lf 11208302727) (lf 101167016493206) (lf 123710025097375) (lf 3424585)) (node (lf 2080563219) (lf 6912925767) (lf 128108541542568) (lf 3375481)) (node (lf 55528894275589) (lf 13893165199) (lf 9445818464106941382832) (lf 15033720928)) (node (lf 3288719399) (lf 999917878962176198) (lf 3350935) (lf 15772319828))) (node (node (lf 3020038157) (lf 9224227824150620029082) (lf 141302345441489) (lf 3424597)) (node (lf 153933104447496) (lf 180324605132808) (lf 68727060930637) (lf 3359103)) (node (lf 96218610196615) (lf 123709085573265) (lf 3080313) (lf 1597608)) (node (lf 16040583343) (lf 16846135515) (lf 3522841) (lf 15033368672)))) (node (node (node (node (lf 873787397950718084) (lf 16912449656) (lf 873787397950718084) (lf 873787397950718084)) (lf 3557187603) (lf 6241820749) (lf 3195179)) (node (lf 10134659219) (lf 2621488) (lf 1603340847750348836) (lf 3342691)) (node (lf 156136825323532) (lf 6241755205) (lf 1957999) (lf 10940039198)) (node (lf 385069) (lf 8043744303020015894674) (lf 208915598770268) (lf 131953475846196))) (node (node (lf 13221798021) (lf 103915996881045) (lf 6510338127) (lf 3522869)) (node (lf 696341) (lf 55531042086981) (lf 128108608413863) (lf 3244399)) (node (lf 15033704592) (lf 7449747535) (lf 62129856716849) (lf 1376419)) (node (lf 3288703013) (lf 52232641470535) (lf 141304224686305) (lf 1925315))) (node (node (lf 13355901063) (lf 12416614568) (lf 1843297) (lf 3195211)) (node (lf 5838659591) (lf 56630687883271) (lf 893035) (lf 3473785)) (node (lf 95119098552453) (lf 1712209) (lf 1007667) (lf 15436374118)) (node (lf 3154436111) (lf 999917328870719638) (lf 3547567) (lf 123159664394326))) (node (node (lf 112709673787525) (lf 138551150198956) (lf 8302034753247350751392) (lf 3359063)) (node (lf 18790645768) (lf 630851) (lf 68726792429613) (lf 3473791)) (node (lf 127004935774343) (lf 132505178579089) (lf 3080313) (lf 15302197348)) (node (lf 3288719377) (lf 16846119067) (lf 3391773) (lf 15772450916))))) (node (node (node (node (node (lf 548883) (lf 131956831289446) (lf 548883) (lf 548883)) (lf 11216124826914795126800) (lf 6510321755) (lf 3522847)) (node (lf 927837191354310790) (lf 516127) (lf 1859683) (lf 3539287)) (node (lf 10404369013426501148690) (lf 1794253) (lf 139104396091621) (lf 98965710602256)) (node (lf 101716168335525) (lf 5839167571) (lf 1007707) (lf 1376376))) (node (node (lf 2483134469) (lf 1532083) (lf 139103053766869) (lf 3178801)) (node (lf 12013723795) (lf 811075) (lf 1044961022799544484) (lf 3539301)) (node (lf 10551960982613777367054) (lf 14027432133) (lf 7449927727) (lf 116558836432926)) (node (lf 876603) (lf 1531270608053633044) (lf 1153060609606779068) (lf 14362001475))) (node (node (lf 4764803079) (lf 846777897163456660) (lf 6376054815) (lf 3506497)) (node (lf 5704425477) (lf 125907840311429) (lf 1071984270166769830) (lf 3441009)) (node (lf 811043) (lf 7449731087) (lf 141303419363565) (lf 1335363)) (node (lf 12685025453) (lf 1540282755446259734) (lf 3187075) (lf 16912449603))) (node (node (lf 1140924421) (lf 12819341499) (lf 193520556802128) (lf 3359055)) (node (lf 10671546503) (lf 127008023044231) (lf 1958123) (lf 3375485)) (node (lf 125906229502117) (lf 7583965261) (lf 2056419) (lf 16107462768)) (node (lf 12819243183) (lf 1794139) (lf 3277079) (lf 131955757547606)))) (node (node (node (node (lf 1335429) (lf 16108052592) (lf 1335429) (lf 1335429)) (lf 97318390276241) (lf 53332555767885) (lf 3309861)) (node (lf 7674638256168252850316) (lf 12819226783) (lf 8634112179769926238370) (lf 3375457)) (node (lf 102265185853586) (lf 1794243) (lf 139104396091565) (lf 117657408552976)) (node (lf 128104984289445) (lf 5839151123) (lf 16846119099) (lf 116560312827956))) (node (node (lf 9463472261) (lf 169328347856932) (lf 139103053717709) (lf 3277107)) (node (lf 1220629) (lf 1859779) (lf 61029808136231) (lf 3457383)) (node (lf 7010483411371519295630) (lf 13758931085) (lf 132507191861423) (lf 126454441230366)) (node (lf 1532077) (lf 119311307415701) (lf 8255299647) (lf 15301640259))) (node (node (lf 4765048839) (lf 12819161239) (lf 123710025195679) (lf 3227973)) (node (lf 98966046916740) (lf 1630279) (lf 132506789404841) (lf 3359091)) (node (lf 1859747) (lf 16040730831) (lf 9445818464107210014896) (lf 14362001443)) (node (lf 15906349229) (lf 119311441649815) (lf 3260675) (lf 125358553464916))) (node (node (lf 92918464454789) (lf 16845889723) (lf 123709890961617) (lf 3227987)) (node (lf 963857191810515078) (lf 5436399625) (lf 68727060930661) (lf 3473789)) (node (lf 1324083581831888902) (lf 7583965201) (lf 1859763) (lf 16912769148)) (node (lf 11745419407) (lf 6376087635) (lf 3424537) (lf 126458870415456)))) (node (node (node (node (lf 1597575) (lf 16913358972) (lf 1597575) (lf 1597575)) (lf 1080961229026328744) (lf 6510321741) (lf 3260711)) (node (lf 1543675923) (lf 2621502) (lf 1603340847750594596) (lf 3490145)) (node (lf 6241345557) (lf 6241787981) (lf 139104127393965) (lf 15771762704)) (node (lf 8560118005452542083208) (lf 14295916691) (lf 208915598884972) (lf 126455917625396))) (node (node (lf 13221601413) (lf 103916265447589) (lf 6510338139) (lf 3424565)) (node (lf 3556941843) (lf 6778691653) (lf 1612349146650951718) (lf 3309933)) (node (lf 8191210140077751713934) (lf 1695823) (lf 1974385) (lf 10604183582)) (node (lf 1925307) (lf 990909030104334484) (lf 210014909087806) (lf 876611))) (node (node (lf 13355786375) (lf 104465954029718) (lf 122610245099679) (lf 3457353)) (node (lf 5838659603) (lf 5839052807) (lf 131957033582760) (lf 3408249)) (node (lf 10773132750418740527108) (lf 16040845519) (lf 9445818463007429755056) (lf 15301640227)) (node (lf 4228259887) (lf 999917878962176150) (lf 3416479) (lf 131955623329876))) (node (node (lf 5167521805) (lf 139100906021045) (lf 141302345441441) (lf 3473749)) (node (lf 18790662164) (lf 180325276237832) (lf 68727060930605) (lf 3383707)) (node (lf 127005338443943) (lf 132505178595473) (lf 3080313) (lf 14228455508)) (node (lf 16040452239) (lf 14967070931) (lf 3244315) (lf 138553498501216)))) (node (node (node (lf 1089541) (lf 11289668610479358230546) (lf 8389369941) (lf 3244331)) (node (lf 10403094675) (lf 1597507) (lf 130307766132901) (lf 3375461)) (node (lf 1302559) (lf 7315497029) (lf 7584211047) (lf 11275583518)) (node (lf 368675) (lf 1744981) (lf 139105067180253) (lf 12080578612))) (node (node (lf 1105927) (lf 846777897163571364) (lf 6510338079) (lf 3350935)) (node (lf 3556941829) (lf 55531042021381) (lf 131407143297191) (lf 3285391)) (node (lf 1335331) (lf 6375989319) (lf 62129722499121) (lf 12080021539)) (node (lf 7315267629) (lf 52232641372183) (lf 17249042672) (lf 16107044931))) (node (node (lf 13356032135) (lf 1531963) (lf 53332690051153) (lf 3244363)) (node (lf 10256777031044682629126) (lf 98531217821735768159698950) (lf 909419) (lf 3506553)) (node (lf 125905692598437) (lf 6510223439) (lf 811091) (lf 1925155)) (node (lf 7449468967) (lf 123709622509781) (lf 3383707) (lf 125358687682646))) (node (node (lf 112161729912964) (lf 1564735) (lf 9445746397716005191840) (lf 3408215)) (node (lf 1269787) (lf 647235) (lf 110016824881924623630630988) (lf 3506559)) (node (lf 11745419399) (lf 132506252353681) (lf 2056315) (lf 15436415078)) (node (lf 7583703087) (lf 9224371956933029675162) (lf 3440925) (lf 15301804132))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 15436021862) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 97318524493969) (lf 68725718605909) (lf 3178789)) (node (lf 44533509398541) (lf 4228341791) (lf 6913040483) (lf 3277149)) (node (lf 102815008776339) (lf 1925325) (lf 132507057823949) (lf 9664225296)) (node (lf 101716705222823) (lf 6107603027) (lf 1007675) (lf 16912810108))) (node (node (lf 2483200005) (lf 1466515) (lf 123709890928845) (lf 3211569)) (node (lf 14161207443) (lf 1614019) (lf 1062975421309026468) (lf 3359079)) (node (lf 88521357615255) (lf 15906513101) (lf 110620845065368920025317422) (lf 117658348077086)) (node (lf 10994736881380318609442) (lf 12544200348022960848916) (lf 1139548160517701820) (lf 14362894422))) (node (node (lf 1543626759) (lf 12819308711) (lf 6375989279) (lf 3522881)) (node (lf 5704687637) (lf 125908377182341) (lf 1071983720075411622) (lf 3457393)) (node (lf 1351843) (lf 100949364644900102929432590) (lf 132507192107217) (lf 1597603)) (node (lf 11879686285) (lf 119311441748167) (lf 3195139) (lf 16913031292))) (node (node (lf 73733) (lf 12685107355) (lf 141302345490649) (lf 3457359)) (node (lf 118208171532423) (lf 963883583311200390) (lf 1925347) (lf 3391869)) (node (lf 125906229436549) (lf 62128917192781) (lf 2056403) (lf 983075)) (node (lf 11879702671) (lf 6376104027) (lf 3326231) (lf 14362280022)))) (node (node (node (node (lf 1597573) (lf 983147) (lf 1597573) (lf 1597573)) (lf 132503030833321) (lf 68725987057749) (lf 3326245)) (node (lf 7674638256168252850312) (lf 105015844126878) (lf 1876069) (lf 3408225)) (node (lf 119857371898002) (lf 1053962173398220994) (lf 139104127590605) (lf 125353990062096)) (node (lf 6789194545579406164104) (lf 102157552558725185994768402) (lf 1135045110511911098) (lf 117659824472116))) (node (node (lf 10000343173) (lf 169328347856916) (lf 1008927827197329612) (lf 3309875)) (node (lf 172051) (lf 1613893) (lf 1612349146651181126) (lf 3506535)) (node (lf 8191075032088930599054) (lf 15906611405) (lf 131407143362735) (lf 10604077086)) (node (lf 1532079) (lf 990910679573217476) (lf 8255168575) (lf 15302418532))) (node (node (lf 9597689991) (lf 104465954128038) (lf 123710025162959) (lf 3211591)) (node (lf 116558232961156) (lf 5839118407) (lf 132506789388457) (lf 3391859)) (node (lf 1351717) (lf 14966972615) (lf 8892402629997261095088) (lf 14362632278)) (node (lf 15906218125) (lf 122609976631495) (lf 3293443) (lf 126458065109076))) (node (node (lf 92368171745412) (lf 12550824091) (lf 141302345474265) (lf 3375445)) (node (lf 1543675913) (lf 5436383241) (lf 62129722662989) (lf 3506557)) (node (lf 1324114368157466630) (lf 101553901350691461298487312) (lf 1728691) (lf 12080971828)) (node (lf 16040452263) (lf 14967087323) (lf 3473689) (lf 15033262176)))) (node (node (node (node (lf 1335443) (lf 16107110512) (lf 1335443) (lf 1335443)) (lf 1466419) (lf 8389402717) (lf 3309863)) (node (lf 1812127763) (lf 21475344432) (lf 1603336999258325028) (lf 3514795)) (node (lf 156132396138508) (lf 7315529805) (lf 8855504637150434525356) (lf 9664659472)) (node (lf 8560118009301034123400) (lf 14698602707) (lf 208915598884956) (lf 12080472116))) (node (node (lf 11074183301) (lf 103916265447573) (lf 53332690001999) (lf 3473717)) (node (lf 172037) (lf 5704818693) (lf 131407277777095) (lf 3342701)) (node (lf 123705863954577) (lf 5436465223) (lf 62129856946257) (lf 138549069316126)) (node (lf 1053944579064430754) (lf 990910679573102740) (lf 210014908956734) (lf 1925187))) (node (node (lf 10134610055) (lf 104465551376534) (lf 122609976598687) (lf 3490121)) (node (lf 2080563207) (lf 6912794631) (lf 131957033566376) (lf 3424633)) (node (lf 10773348923200854310916) (lf 16040714383) (lf 1007715) (lf 15302156388)) (node (lf 7449485359) (lf 972895731106496662) (lf 3449251) (lf 14228062292))) (node (node (lf 9887797121270329483268) (lf 139100905971885) (lf 141302345375905) (lf 3490133)) (node (lf 153933104447496) (lf 180325276221448) (lf 62129722466349) (lf 3408255)) (node (lf 11342766215) (lf 132506252353741) (lf 3080313) (lf 14362673238)) (node (lf 8781505959783715618958) (lf 16846151899) (lf 3277083) (lf 126459138850916)))) (node (node (node (lf 872488965) (lf 1482931) (lf 8389369933) (lf 3309867)) (node (lf 12013707411) (lf 565315) (lf 128108474179749) (lf 3391845)) (node (lf 34636696870935) (lf 5167947789) (lf 7584211023) (lf 98966650126366)) (node (lf 483373) (lf 51132995510293) (lf 139105067180221) (lf 138550545711156))) (node (node (lf 1006706695) (lf 846777897163571348) (lf 6376087639) (lf 3375425)) (node (lf 5704425477) (lf 97926681115943859833552900) (lf 1071984270166999238) (lf 3342703)) (node (lf 303139) (lf 7449731143) (lf 1657386792662171728) (lf 12080930868)) (node (lf 3020201997) (lf 1540282755446358086) (lf 17249042656) (lf 16107724912))) (node (node (lf 7305658333200028598407) (lf 4228341811) (lf 1585320401457348688) (lf 3260747)) (node (lf 10671546515) (lf 127008023109831) (lf 876643) (lf 3539321)) (node (lf 99517145063557) (lf 7583965263) (lf 811059) (lf 1335403)) (node (lf 7449600047) (lf 14564376788) (lf 3244301) (lf 126458199326806))) (node (node (lf 87420906365063) (lf 4228341791) (lf 9445746397716005126304) (lf 3424599)) (node (lf 2080595987) (lf 12175328519692063703106) (lf 110016382146554406048989228) (lf 3539327)) (node (lf 15503581351) (lf 1080987069898670284) (lf 1024123) (lf 1376363)) (node (lf 3288702993) (lf 1810525) (lf 3490077) (lf 138553766936676))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xefa40ec2d3077d 0x1a4240fc2d9086e 0x942410c5ed0db2 0x15fc2db4823843e) (w 0x209e1c283c0904b 0x20a62c985590741 0x1a7a415c5590b6d 0x19ec1e2482d8dd2)) (q (w 0x20be07c85e90bba 0x19ea418c0c1045d 0x1ba437348338dea 0x130241bc68f106b) (w 0x14742da48398ada 0x141401c82ca9077 0x16242d083af0762 0x274086483d8726))) (q (q (w 0x210641985e8907f 0x15841e048438782 0x211e1c283a2908b 0x1b94424c6f50de5) (w 0x11142cb85b71097 0x2ec078484d8afe 0x164c41a86c2909f 0x2e411746c38a7e)) (q (w 0x44a429c56110a3 0x185242ac227044a 0x1bcc2dc46158d7a 0x14143c948578bba) (w 0x12ba42cc79b0f3e 0x1ba42fd485b890e 0x1bcc37a86d28bf7 0x215c31f485d8aee)))) (q (q (q (w 0x1b5c2bc48578522 0x2186348885f8bae 0x218e33d86f50cdd 0x219631a86d90bf9) (w 0x196a433c6e90c81 0x1bd434648698dc6 0x118c436c6f310d7 0x1774366856290df)) (q (w 0x177437985b68d9b 0x1b6431a48718c7e 0x1ab4364868090e7 0x21de2ae849690eb) (w 0x1a3c43cc6e90ce1 0x21f628284a090f7 0x1a52435c86b0cf5 0x219c31946958d2e))) (q (q (w 0x22062bf85b290ff 0x17f4441c6d90ce5 0x16ca2fec11b074e 0x221e1df88858ab2) (w 0x15e2444c86f0b6d 0x22362ea888b8daa 0x223e1c283a50ce2 0x6da448c57f0b69)) (q (w 0x51c0ac81610ff6 0x225637a863e9127 0x190a44bc58b04e5 0x226614c885f90be) (w 0x18ca44dc159036d 0x16a2446c231111a 0x17642ff489d8a0a 0x227e43084628bff))))) (q (q (q (q (w 0xbfc30f868b0cc1 0x5dc12948a1834e 0x324111823e9147 0xd041a28886914b) (w 0x69c2e98620914f 0x18cc37486d48c43 0x22ae2af84969153 0x16e22f1c6d10bc5)) (q (w 0x174c2f348ad8a3a 0x22be37486328bcf 0x1f0e3b487c30035 0x22c633b86970c71) (w 0x952459c1790989 0x225437948b582e2 0x22de34b8676912b 0x190c45cc6d90dad))) (q (q (w 0x22f643c86d49177 0x16da353c6f50d4d 0x15bc12948bf8b0a 0x230e2ad85b69183) (w 0x11e2462c58907f9 0x15841d248c78856 0x187e30f81a69193 0x1552465c3510a65)) (q (w 0xf02466c50d041e 0x177433d86f31056 0x1c6c391801a8de7 0x5240a582528e47) (w 0x21ce43986ea919f 0x165a468c6d90dd5 0x165a439c23310e6 0x21fc11748d3882e)))) (q (q (q (w 0x235e375859691ab 0x165246cc57f0b2d 0x237627588db8afe 0x1b9a46fc63f0529) (w 0x238614a886790ce 0xefa471c58d0ae1 0x177433d88e58872 0x23a62b0822e91cf)) (q (w 0x23ae17f88690d71 0x19fa476c2830a4e 0x23be37c867f8db2 0x1b6432948f1877e) (w 0xbd447ac69111e7 0x1b442e448f788c6 0x23ee003861d11f3 0x23f613a8277036d))) (q (q (w 0xbfc00388f90cb9 0x20de41b859691f3 0x226c12048ff88ca 0x24062ab84949137) (w 0x128a481c21f0481 0x162c2b849058a1e 0x21b42db49078452 0xa1421e88889213)) (q (w 0x17462e985d09113 0x124a2e9c2230155 0x1a7c1d0890b8aba 0x6da34fc5d50ce2) (w 0x90411f828b0392 0x15c2486c21f1046 0x24462c6890f844a 0x1a5c3414913872e)))))) (q (q (q (q (q (w 0x245611281b68d07 0x15c248bc57f0b25 0x31c1d149198b12 0x118a48ec4111237) (w 0x21ec230491f86d2 0x8bc43f82949243 0x24961b484649247 0x165241bc83708c1)) (q (w 0x24a614d892790ce 0x1182495c4f50b29 0x1a5c32b492d882e 0x17ce2ed85f2925f) (w 0xe82498c2b50751 0x2ec4984933856a 0x24d644186ea9263 0x24de2cb85590745))) (q (q (w 0x175c2ec86eb0cee 0x1a2ecc6350c72 0xe8a2e4c5cb0b92 0x1bac2b085d70ce6) (w 0x172e2ec8597045e 0xe8a31ac5eb01f5 0xbca33bc2310ac2 0xe5c4714939856a)) (q (w 0x19cc2eb88d691c7 0x19ce15a87928baf 0x1afa46bc0c10b95 0x13ac2a746bf8c42) (w 0x24f606880f49277 0x94249fc31d0b25 0x24560a4817f122a 0x15c24a0c21f0479)))) (q (q (q (w 0x5d40db494384da 0x176e2ed863a928b 0x3ea31dc8fb034d 0x176411748fb8176) (w 0x176646b80c10ab6 0x69a46bc36905e1 0x24d41d1461d8c3a 0x15642c949478b26)) (q (w 0x197632e82fe9293 0x226a433c8670b35 0x226e274856904d2 0xe844a5c5590b2d) (w 0x19c62ea86710dce 0x1a4c363c6c90d8d 0x253615a82f08d27 0x18407d494f86d2))) (q (q (w 0x254e416865092a3 0xbc24aac8c90461 0x72411f4957925e 0x1956364865492b3) (w 0x128a4adc0690e05 0xabc1d2495d8a22 0x2586208846092bf 0x1a4b1c8790bd5)) (q (w 0xea22e1c5c50b86 0x10441d145c58822 0x259e1c288e492cb 0x3d24b4c0d10789) (w 0x23624b5c3a312c6 0x17b24b6c5d50dce 0x25be32185ed8db2 0xbbc232497181ea))))) (q (q (q (q (w 0x25924b9c0fb0752 0xaa417349758176 0x25de0e6827885cf 0x77c29382810d7d) (w 0x3ea35fc5b30b6e 0x1a3448f49798172 0x25f603380fa92f7 0x19ec3198853077d)) (q (w 0xf522eec5dd0baa 0xb1c252467b8722 0x734134827a92ff 0x260e05e80fa9303) (w 0x2616117855b0b2d 0x17562ea86330dce 0xf14319c86b08c5 0x21ae20b88368dcf))) (q (q (w 0x15c24c3c4390eed 0x20da4c4c395044e 0x105c4c5c4390afe 0x1bbc31c8984931b) (w 0x21ae2bf886a8ddf 0x9be138826f0ae1 0x9c617f88690d11 0xa5a434c0d10785)) (q (w 0x72413d49858406 0x129419584a2931f 0x25c64b8829a9323 0x264e22282850b6d) (w 0x211a2e5c41d0b95 0x211e063841d0bae 0x265616984450789 0x265e1e1855d095d)))) (q (q (q (w 0xe8a4ccc36d05e9 0x15fc20e85d78bae 0x2676040808e9337 0xe8a4cfc51d0b65) (w 0x1b6437c49a1883a 0x6a40d6828e9347 0x269e132827a934b 0x26a6071839907ad)) (q (w 0x21de15a88770749 0xe8a4d5c0e30f85 0x94a431c82710c6 0x14c24d6c05b00ba) (w 0x149445049af86a2 0x107446c49b18a46 0x26d62ae84b29367 0x1b124dbc48b0981))) (q (q (w 0x147425746c58db2 0x26ee28e85409373 0x16624dec557095d 0x1aaa2ccc3a7126a) (w 0x1b2435649359346 0xdc422784808d5b 0x26fe27685949347 0x146c4e0c2cd098d)) (q (w 0x1a8636486a09387 0x90411f8265131d 0x194e3628652931f 0x93a0fbc08103ed) (w 0x234436b49c582fe 0x271e2b9859711a3 0x20cc36949c98afe 0xb4c2b983c51397))))))) (q (q (q (q (q (q (w 0x273e20e89c8939b 0xe142b989cb0781 0x274e42e882493a3 0x125a4eac3dd0cf5) (w 0x22f41d149d7855e 0x12c245ec3850ae6 0x1b742b949d98a3a 0xbd432bc6570d2e)) (q (w 0x27764e5857293b7 0xbda4efc0310949 0x174400349e186da 0x122c26484c28ba3) (w 0x2346468857293c7 0xa3a4f2c2d30969 0xa14426428f84ca 0x279e0b38240909b))) (q (q (w 0x94a0f7c1ef049d 0x7ae10f882303d6 0x6da4f4c51d10ad 0xbd24f5c58b03d6) (w 0xdb428e85430ca6 0x27be24384b093db 0xa3a4f8c6d30ae5 0x902147c82303d6)) (q (w 0x1b1436b495992b2 0x111414289e88d8b 0x5ac13e82548daf 0x27ce134857093d3) (w 0x191a426c41d1099 0x27d614b86478c92 0xa3412a81ed0265 0x27de24384b283db)))) (q (q (q (w 0x23bc1e049f985a6 0x15fc477c4451326 0x7ac486828e93f7 0x266a147c21f047e) (w 0x27f605d890d870a 0x1aaa4ffc9350b71 0x10a41d846ab8db2 0x280624584be8db3)) (q (w 0x211a431c38510c5 0x192430248478afe 0x280e2bf89928c0b 0x129a502c2851131) (w 0x1ffa503c5a10aca 0x11144124a09856a 0x163e274858e9417 0xba2299c4e50a65))) (q (q (w 0xab424642e98552 0xe6e155839a891b 0xb2a164c2a70591 0x5240c142cb854e) (w 0x14c627285308307 0x146228bc4e30a2d 0x51c0b4451989c6 0x232e27288ca82d3)) (q (w 0x26ba4c0c59f1301 0x136c27e49af89ca 0x140e26d850289fb 0x13fa280c4db0a01) (w 0x5040b744ff89b6 0x5b60a0816c82df 0xe3a10ec1430439 0xa7c15f438f8546))))) (q (q (q (q (w 0xb7615082dc857f 0x149a0aac13f02a9 0x137c244452789ba 0x55e09f81568913) (w 0x172a4cac0d91329 0xc3441e45cb818e 0x229e22188a6907b 0x1a4d8c4dd1361)) (q (w 0x171c00345cf8b9e 0x1e2e680068b8f 0x69a2e6c619034d 0x188c0f041a78c36) (w 0x1866315821c83c3 0x87230dc62d0439 0x196417f421d8c5e 0x18ae32d82fe8c47))) (q (q (w 0xbfa316c65f05fd 0x198c17f462f8cc2 0x1966332834685ff 0xe3a1a3c667068d) (w 0x1a6c244438f8cda 0x158e36785628913 0x1962301c6f50c05 0x1ba42b146598dea)) (q (w 0xd1e36483468ac7 0x18022f8c6970be1 0x19240f046018c92 0x173637085cc83c3) (w 0x1aca311c6e10c45 0x1b8c2e346498dc6 0x69e37181a68b8f 0x1822315c6e30c55)))) (q (q (q (w 0x1b4430946098da2 0x1936368864c8c27 0xe3a30cc6d10c31 0x1af4305438f8da2) (w 0x1e35e80068c17 0x1782316c6bd0c59 0x1a2c2fc45e18d16 0x196e345866a8bf3)) (q (w 0x18ba2e7c68b0b9d 0x18f4307462f8d16 0x18f63dd801a8c1f 0x6a184c3090035) (w 0xa9c00d42ab8556 0x197e3a1801a854f 0x6a330c7b90035 0xaa400d429d853a))) (q (q (w 0xab6156801a8553 0x6a181c3030035 0x1dcc00d430d861a 0x19963d7801a8cc7) (w 0x6a333c7a30035 0x1efc00d466b8f8e 0x1a2e3d3801a8cdb 0x6a34bc7b30035)) (q (w 0x1e2c00d469b8f56 0x6e384801a8d67 0xc3a00cc019061d 0x3c18746bd8e8e) (w 0x5600a830e801f 0x18f2187c7610d79 0x534246463d8ec2 0x197e09e865e891b)))))) (q (q (q (q (q (w 0xa72330c75f0cc1 0x534156429d8e8a 0x12260a28488855b 0x1992331c73b0cc5) (w 0x1d2c33346658eae 0x19ae3b6866a8ccf 0x1a2a336c7650cd9 0x1d6c34b468b8e9e)) (q (w 0x1a6e3a9869a8d2f 0x6a359c73f0d65 0x245412a401b8e02 0x1b26182883c8d7b) (w 0x18ea367c85f0535 0x1f0a31dc21b0432 0x204400780150032 0x1b860bc84c28da3))) (q (q (w 0x15542c5820f04f1 0x133c28285a90b42 0x145c0e685a48dc7 0x15d4454822e8dd3) (w 0x15dc45d82948deb 0x2282384c2850e03 0x125c26d81bd063a 0xb4c3ca4743892a)) (q (w 0xe3416a85c88e8f 0x1e523b0c3c1078a 0x9023b9c79b0a3a 0x1e8e10f878b82be) (w 0x11e2374c6e90b41 0x5e426047a786e2 0x18dc35084948f57 0x1ebe15783b48c6f)))) (q (q (q (w 0x23e23d9c0370479 0xea23dcc389070e 0x1efe07d87bb92c6 0x22bc43c88c9045d) (w 0x20f621a88be8f8f 0xd861b0836705fd 0x3ea454c56707ad 0x38405548bb816e)) (q (w 0x2ec1d248bf8732 0x37400385e49193 0x18bc35a8502800f 0x245605980f48bcb) (w 0x1182248c4910ac5 0x28362008963886a 0x21e4424882b0745 0x283e230868f0d1a))) (q (q (w 0x258a508c58b0b49 0xcb403e4963880a 0x324065829c9427 0x115c22a86d0942b) (w 0x286605785ce942f 0x16da50dc4871371 0x1ec0484a1d850e 0x51424a8754943f)) (q (w 0x16544094a21827e 0x26fa511c4db09c2 0x10f42314a258afe 0x28a62708592944f) (w 0x1f0a2c1c5830b2d 0x26aa515c0e101ce 0x75c2da49ab81d6 0xa7c1d04a2d83aa))))) (q (q (q (q (w 0x2b407d4a2f8546 0x28ce10f82429463 0x28d631186b10a01 0x28de26d81bd062e) (w 0x19a251ac4db1469 0x6f428046698c46 0x7de14681f69473 0x12522f3c5e705fd)) (q (w 0x186430e4a3b89be 0x136c514425f84be 0x13e415d869e9453 0x28f602584b28d3f) (w 0x28fe0eb81d313dd 0xe8c1d482bb0f71 0xd0c2574a2f945e 0x12451e4a41867a))) (q (q (w 0x290e2f986de947b 0x124a522c57901f2 0xd7432e4a47890e 0x197405785c89493) (w 0x28e431086b69497 0x13742d94a3989b6 0x161c2db4a4d89c2 0xc842494a4f8502)) (q (w 0x294e521857a94a3 0xed252ac4871479 0x9fc14a4a578722 0x118c19d85b284ff) (w 0x136c51d4a598876 0x296e27d85949477 0xa9a52ec2810529 0xdac17b4a5f8076)))) (q (q (q (w 0x13ec4808a5a94c3 0x298e06486649203 0x299605980990745 0x1a54533c43d08c1) (w 0x166a534c57b0dba 0xabc52b4a6b837a 0x191c141829894db 0x19aa537c57b0dbe)) (q (w 0x294c07a4a718196 0x16da539c0ad14a7 0x51c52f4a7584fa 0x29de074825694bf) (w 0xd6253cc5870b69 0x20c1ba852905be 0xc5c414435988ae 0x1ad427f48298626))) (q (q (w 0x5fc26046b58c5e 0x543454a7b8a56 0x29f63f18019001e 0x23d623188f505ed) (w 0xa5253fc9ab07a9 0x21c414a4a818c8e 0x17cc5188a5690e3 0x118c47a8699055e)) (q (w 0x28c652788a091eb 0xa52541c3870741 0x23ea542c5ed0c86 0x25bc07d48fb8be6) (w 0x2a1e2c585a692df 0x283a544c0e90e69 0xae41794a0f8176 0x2a3615982fe9517)))))))) (q (q (q (q (q (q (q (w 0x16ca547c5890da1 0x105c40d4a918a36 0xecc19482ca9527 0x2c0648a958762) (w 0x238647088d8952f 0xbca54cca8501f5 0x5452f4a9b855e 0x2a7e00782ca953b)) (q (w 0x18ba493c9270529 0x1972550c43b086a 0x283a551c43b086a 0x1b343374a0f8822) (w 0xdfe1a4837e954b 0x1182553c5ed01e1 0x51c11e4aa9881e 0xb341ed4aab8296))) (q (q (w 0x118a557c0d1155b 0x130a410c0fb1042 0xaa2558c3db0ad6 0x219c14d4ab38192) (w 0x139c246486789ea 0x21ee43d83a2891b 0x1ecc11f4ab588c2 0x25d61c189748f67)) (q (w 0xaaa55bc3f30b1d 0x21b42d94ab98732 0xa344e2486d88c2 0x2aee1a68530938b) (w 0x118a530c06914c1 0x1dea55ec2f1067a 0xd7455e4abf84b2 0x2b0603180f8957b)))) (q (q (q (w 0x124a14cca3f0531 0xb2a51fc2b309f2 0x53c0c94ac38656 0xbc403182dc958b) (w 0x290423142dd85ee 0x2b260308192958f 0x2b2e19d8337095d 0xb341784ac7958e)) (q (w 0xa8414f82f0959b 0x7fe0ff829a959f 0x16fa568c1c102a9 0x2fc1d44ad388b6) (w 0x15644e34ad5857a 0x2b66136858e95af 0x118a56dc6950db9 0xb403e4add86d6))) (q (q (w 0x952016c08d011e 0x15fc3614adf81a2 0x16ec2d046c38a3a 0x2b8e28285a095c3) (w 0x222e15a86711115 0x16662ab855d0b31 0x22dc3768949074d 0xe9e24986a30d42)) (q (w 0xf024a4c2d313d9 0x2b9634689ed9066 0x1182573c5590781 0xc7c08d4ae595ca) (w 0x227e1b4889e863f 0x2ba61ea834f05d1 0x128a4dac9b51039 0x128a575c50902ca))))) (q (q (q (q (w 0x7cc0f74aed8916 0x37c072866283df 0x2bc61c883d695df 0x2224346855913d9) (w 0xb4c1e2488988c6 0x2426484846093db 0x28d2579c51f0b65 0x36c2e84af58382)) (q (w 0x197417f876101aa 0xb3c453865895ef 0x196642488330a3e 0x197243ac875095d) (w 0x462453c1550c12 0x1a44a44af981fa 0x278603489e09293 0x265e41986a7132d))) (q (q (w 0x2bc257dc1e30305 0x242c1d24afd81d6 0x2bfe24384949217 0x16d2535ca6b0535) (w 0x2c0e2bf8b0190ba 0xfb61f383ed0745 0x15dc36a88791191 0x2c162bf85629193)) (q (w 0x2c1e1d780390761 0x3d23ddc7bb01e9 0xa841794b098172 0x2ec2e24b0b853e) (w 0x2c3621c89608b8b 0x4ca587c8b1045d 0x239c3694b1183ea 0x2c1436a48e78aee)))) (q (q (q (w 0x2c1615282a30aee 0x235a589c0c7111d 0x1b74497829f0542 0x124c3d648d78af6) (w 0xa9414f84eb0a0a 0x2c5e1ad8ace962b 0x2c662dd837d08fd 0x239e15182a111cd)) (q (w 0x2c6e15182a10785 0x2c7600c800f0539 0xe9258fc9dd0785 0x2c8614f82a3018e) (w 0x1bd232bc6571615 0x23243d04b0b8172 0xf541a783d69193 0x8bc43281189647))) (q (q (w 0xec419483b290cb 0xf4c02d83d4964b 0x2ca61aa8530964f 0x128a595c0e707b5) (w 0xb242524b2d8a0a 0xa9415089b8965f 0x2cc621884789373 0x2cce00480110199)) (q (w 0x239259ac06901f1 0x154a59bc2a30542 0x146c38387bd0426 0x12bc1ad836b06d2) (w 0xa9414f82a105e2 0x2cee25987b09673 0x2c6a59ec2e107b5 0x2c0a4e5c5771396)))))) (q (q (q (q (q (w 0x5458e4b1b8a3a 0x73c28c4b1d8f6e 0x2d0624584a4967f 0xe925a1c44b1189) (w 0xa842574b45961e 0xdb42a14b47854a 0x73428c436d8406 0x172e2bf85ca9693)) (q (w 0x16e2479c8f30c85 0x133c3b84b4b90de 0x2d3e296854c969b 0x2d46152829f0925) (w 0x22725a9c39707a9 0x85c12b4b558b76 0x2d6621483ae96af 0x11625adc17904a5))) (q (q (w 0x20cc4344459860a 0x2cde59b87a490d3 0xa840b581791675 0x85c4284b3b854a) (w 0x185a5aecb3b04ae 0x5b41b78b5f8cb6 0xbcc4dc852500d2 0xa845a384b3159e)) (q (w 0xa9414f800305fa 0x24bc36986a705f6 0x14244d742fd8dba 0x132c26084c30946) (w 0x57417e87b10916 0x2d74146828b036e 0x1d1459b87711676 0x1a9c36f85db0f6e)))) (q (q (q (w 0xf0c06c872101a2 0xa8c2bb86d31066 0x1ef217ec7a50542 0x7e429e8193099a) (w 0x1840a786cf02f2 0x2b3c17984970926 0x24bc152829f0542 0x1b5441687710dba)) (q (w 0x98c14a4b378aee 0x18440d382190ac6 0x125c0ee815102da 0x2cdc3d889f7095e) (w 0x20b435382fd0f5a 0x1b7c36a86d30c8e 0x1d0415182a10aee 0xa9414f80030f6a))) (q (q (w 0x1d0412f829484c7 0x5b212fc0050f6a 0x97c0cf861b0c2a 0x158c0ee80050006) (w 0xa8425784b30b56 0x1a9c1df82a50546 0x1b5436986471066 0xa8c15085770dbe)) (q (w 0x1dc212fc2630f4a 0x1e2410f825304b2 0x1dc2131c0d104c6 0x97c3d8826302f2) (w 0x1e9415182a1163e 0x98e12c823e84bf 0x6dc58e858d1311 0x12840ae82c114be))))) (q (q (q (q (w 0xbf63db87450946 0x141c0db89111639 0xb9429582fd0a12 0x122c4f184c105be) (w 0x13341c887b70e8a 0x84c56242fd82f2 0x1a44168707092e 0x15dc32b86d500c2)) (q (w 0x13340bc82fd0f5a 0xbf63b882a5053e 0x154428085910b7d 0x2d4424b84eb0382) (w 0x1ef417d82a5053e 0x153c58a85be85f7 0xbec3d68b4d1672 0xd6c0b686110c92))) (q (q (w 0x2b3c109851b03ba 0x24bc38384af0966 0x1b74034882d0d4e 0x15ec32b86d50da6) (w 0x1ef43b882fd0f62 0xa841ee87a911ae 0x97e12f82a50006 0xbee12c81611205)) (q (w 0x232217ec9b90f79 0x97e14f82a304be 0x5400780190ccd 0xb9455c45ab8fa6) (w 0x14c22dfc3d907aa 0xe1458f464983d2 0x1044490891c8e0f 0xc841f382fe8e8b)))) (q (q (q (w 0x235e01d81689193 0x5b2488c4a10392 0x247625784b303ba 0x21b2490c48b0dc1) (w 0x174a436c40f0afe 0x2d0a4dcc3950192 0x63a4f1c423072e 0x8ba55cc037005e)) (q (w 0x15fc469463b8c76 0x56c106819291a7 0x144c253415b80da 0x24862658920958b) (w 0x27741e0885d1055 0x3d24eec445050a 0xb4c2594a85950a 0x1d62567c1450282))) (q (q (w 0x132c267876313b2 0x1a9c0a281410e72 0xad424b49d98da6 0x20b44ec8755162b) (w 0x51409f85730daa 0x32c32f4b1d8ece 0x2c7e54b83b315fa 0x8fa3c5c0cb0f15)) (q (w 0x38c06481eb1136 0x228a44dc259043e 0x226c32f88a381d6 0x2b3c3a685710f16) (w 0x9642668759091a 0xe0c27687390ec6 0x158c35387551442 0x1b5436989d9105a))))))) (q (q (q (q (q (q (w 0x15fc58e87490ae6 0x87c0a2813d0286 0x4fc58a489b8ece 0x2ec5294acf828a) (w 0xb444b18a34963b 0x288424b84b3063a 0x1b7441686a70d2a 0x1d642b986d50da6)) (q (w 0x14d426784cd0eaa 0x6740a2813f0282 0x6763b3889b0e82 0x1c643a680e904a5) (w 0x134421e843902f2 0x27643b38763113e 0x87c0ce87670ae6 0x1d9a0cec73904b2))) (q (q (w 0xf7458f47418af6 0x1d243a682cd0722 0x2b3c4fc84b3055e 0x13343aa8759092e) (w 0x51409f8141099e 0x1b54416819d0ea2 0xa520a0c6d30d4e 0x5e4127819d84fa)) (q (w 0x191c12c821f09a2 0x1d044ec81410dbe 0x12344a141418e72 0x4f40ac8161036e) (w 0x99411e44d18eba 0x3ea3a0c259043e 0x1843a8c5771486 0x6dc11e81c50332)))) (q (q (q (w 0x4f405084d10e82 0x7ac05681410eba 0x87c12981791046 0x1eca268c76704b2) (w 0x6643a081b7038a 0x134432f815f005e 0x94c0f5882302ee 0x50410f875d027a)) (q (w 0x34452944d184b2 0x2b43b384d10e83 0x1d6606c89dc89a3 0x1d243b1c9d70769) (w 0x158c1ff841d0706 0x23f43b5857f11b2 0x4fc3ae813d0286 0x51641a882d028a))) (q (q (w 0x95406f80e50cbd 0x57c0a28171051a 0x15dc36a823f0482 0xbec3aa8259043e) (w 0x1c620a2c76709a2 0x5163b381450eb2 0x79432f815f0321 0x5c40f5824f01c6)) (q (w 0x87c12c88a30282 0x1e2c58e87488283 0x228c06880e30cbe 0x5143a6821f04b2) (w 0x13443d147198ece 0x25640db474984b2 0x197c1cc80ab04d6 0x50438c88230e92))))) (q (q (q (q (w 0x4f40a2874d1146 0x134412c821f0eba 0x5060bf89b6827b 0x1ce20a2c8850781) (w 0x5944ae413d827a 0x134618e82f084d7 0xb2232fc9ff0961 0x10e42d947198656)) (q (w 0xdac47b47398afe 0x1d361a882e68e93 0x1d7637087558982 0x73e19881cf0a2d) (w 0x1cf409f81431119 0x81c4ce413f827a 0x1dae1a584828287 0x158a442c2850529))) (q (q (w 0x2e409f488d8b0a 0xcdc2ac88e4827f 0x270c0a2489b94b2 0x22c41d148f7878a) (w 0x12fc0ba8b28936f 0x275e01d82c89387 0x276628583770aa9 0x27761c883dd0db1)) (q (w 0x1d9a4ffc935133d 0x4f609e873d027e 0x2cfa09fc2a50911 0x9643d143318662) (w 0x1cf626d88c88913 0x28da364c4250d91 0x106434f453d8a7a 0x179626d85e48d3f)))) (q (q (q (w 0x219a3b3c1bb1201 0x110c32c47a38402 0x219e21c88888cb3 0x20a2444c395152d) (w 0xd7c32c48298832 0x4f405b8a188cb3 0x240600c8a9c9193 0x28662bc87c70da9)) (q (w 0x15c2118c1530461 0xcac2d44a21891a 0xe3406a83c2946f 0xf7c23e4a4385a6) (w 0x3d44208826952f 0x18ec29085b29083 0x8cc11781510ab6 0x15842eb4a9d827a))) (q (q (w 0x127c16545d78ab6 0xb4c2574acf8076 0x16a2594c487163f 0xf0259bc50d04ee) (w 0x2b6c2324b3981aa 0xb6447c4b3b8ae6 0x4f441383bf01aa 0x2cfe16983c291f3)) (q (w 0x157415984ef0925 0x2ace0658ab29687 0x150a3b5c76b08f9 0x2bca5a3c1d303ba) (w 0xf745ac4af38ab2 0x150c0de85e4969b 0x21bc4cf4b518a7e 0x2d76304815690df)))))) (q (q (q (q (q (w 0x16ca131c21f04c5 0x4ba5b0c585087e 0x110c450412f826e 0x1b725b1c13d087e) (w 0x20c24abc57712ae 0x14442d04b658432 0x15ac1da4b678dd2 0x118c18a846096d3)) (q (w 0x1afe09e86be96d7 0x1d0a4d8c13d1361 0x4f42e14743827a 0x171e09e85c68b87) (w 0x17423dcc13d0f71 0x4f42e445d1827a 0x173e09e85ce8b93 0x188230fc13d0c3d))) (q (q (w 0x4f430e4621827a 0x173609e85cc8c3b 0x1d820d3c13d034d 0x4f45174761827a) (w 0x1e09e8006945f 0x2282518c13d1461 0x4f452548a1827a 0x28e609e8a389497)) (q (w 0x18ea57bc13d15ed 0xd74450413d827a 0x10f446189228c77 0x18b43434b6d850a) (w 0x48c02385d08d0f 0x30c08a80b50242 0x118c5b5833b05fe 0x18fc30184dd08c2)))) (q (q (q (w 0x15dc3e086450d2a 0x16e414a86431172 0x2db4142843d107a 0x173c30b816c816b) (w 0x1aea08ac095147a 0xcfc16a85270b92 0x248a091c81d11ca 0x132c26046038182)) (q (w 0x153a35dc48b02f2 0x2a0437f4b6d8a66 0x2d614280b51503 0x197e243851d0cbd) (w 0x2dbe0ab85cf0c19 0x2dc630e861302d9 0x2ad25b9c3690a85 0x1a6a200c4330802))) (q (q (w 0x1fc400c800f002a 0x2dde2e882fe96eb 0x2de61cc80e307a9 0x168251bc329146d) (w 0x5244a24b7b8ad2 0x16fc17483d8928b 0x8bc0138b6e96fb 0xb3c1df4b7f845a)) (q (w 0x3644204b818886 0x6a40d782789707 0x840dd813c970b 0x3d407d823301b6) (w 0x2e2612c8940970f 0x5ee0bd82e50985 0x2dda5c5c1d70a4d 0x9643c54b8d8562))))) (q (q (q (q (w 0x2e3e0bc84c68f17 0x1b542ed88790ced 0x275c25146778dbe 0x139c27183070942) (w 0x139c27287aa860f 0x2cae1728b2a8f57 0xe1436a88791235 0x13b41d3491b8af2)) (q (w 0x1a407d43a7883a 0x20ea5c9c0c11723 0x2e5e4248b958afe 0x16d441284411361) (w 0x21b621c886c9733 0xbc227ac4f51141 0xe442b84b9b85a6 0x87c5cec4e709d2))) (q (q (w 0x2e862e8873c973f 0x25a612b82cd12d1 0x235c2504ba3898e 0x7e436748d78946) (w 0x102420d865c974b 0x10e43f14ba78b92 0x1fec44984a29753 0x139c27181b50362)) (q (w 0x6d61c88b4c8363 0x224e2148391160d 0x2d3627384e5171d 0x2eae41d8557163d) (w 0x18f25d6c21f049d 0x20ac40e4baf81ca 0x2a925d8c8331092 0x175e4d0841d0bae)))) (q (q (q (w 0x1c024d0c3ff1391 0x87c12d4aa584fa 0x34412b4bb384aa 0x26d25dbc27d176b) (w 0x182430e49b585a6 0x27d43654bb982aa 0x2e9440849f596e6 0x2b7e13e8ade9777)) (q (w 0x26d641986a71369 0x1f1a5dec05d05d1 0x1a5448f4bbf8182 0x155c3538b1e9783) (w 0xda4231886f0d1a 0x185a5e1c4390a3a 0x2f1e48e8bc58b9e 0x1b0a5e4c14f0465))) (q (q (w 0x2e52361c4ed06d2 0xb4c50d4bcb84fa 0x2f3e41a89be979b 0xbc2354c57f0d52) (w 0x22824a9c49312a6 0xa6a277c4f109de 0x23c44cf4bd192de 0x15743558b1e91e3)) (q (w 0x14744cf88f10df2 0x16417446ab85a6 0x2c2e585881091e3 0x1f8a5e9c2b50749) (w 0xb344ed4bd587b2 0x222e207888a93b7 0x86c07b80990ac5 0xbdc15c85c90162))))))))) (q (q (q (q (q (q (q (q (w 0x1b5441a88d28133 0x2e7c3f148d38ae6 0x125c568849297af 0x10ec29185b295a3) (w 0x2b4e2c88ad297b3 0xbd416682d317a9 0x2f543d5880297ab 0x1c5403480f901a2)) (q (w 0xd6c234847306fa 0x2eec27184e50a9e 0x3e452a809888d3 0x69c313820500d2) (w 0x297414d8a2d0c3a 0x17cc32387b709b2 0x1b4c42486a70dbe 0x13ec24386dd125e))) (q (q (w 0x15dc36a88350b2a 0x1f1a04cc57f1022 0x173a5eac0c1056a 0x1a407c898314aa) (w 0x196c366836f0436 0x28b4450861f07d2 0x1edc26c8a5d0536 0x1a9c36f85f30c8e)) (q (w 0x13ec24386d31092 0x15dc36a88350b2a 0x264565857f1022 0x28fc36986a71392) (w 0x15dc36a882d090e 0x2e7c3e9465b9022 0x229a5edc2f7056a 0x124c24b82d109f6)))) (q (q (q (w 0xad4338840705e2 0x2f6c0338b9f0fa6 0x1b7449787b709b2 0x1b544168487147e) (w 0x19c63cc88110aee 0xbd40338063178d 0x19c43f182d31486 0x1b4c35388330f6e)) (q (w 0x20442bb86dd125e 0x18340aa4671890e 0x124c24b85cf09f6 0x2e7c3e982b5017e) (w 0x3e407d809514aa 0x20b436f85f30f6e 0x15dc36986a70daa 0x1e643fd84871022))) (q (q (w 0xdbc5af891c914f 0x28fc034806305da 0x121c56586d5105a 0x20442bb86d30d4e) (w 0x149415c811496bf 0xb4c4fc8b2905e6 0x3e407d88a70fc6 0x1b7c2f987b716be)) (q (w 0x1b7449786d30d4e 0x1fec24388110aee 0xad42038a82822b 0xe2c21f83be914f) (w 0x4543384b5f85a6 0x133c40187fb0cb6 0x1b7c2f98469099a 0x1fc42bb86dd125e))))) (q (q (q (q (w 0x1ac208ac811101a 0x86c00344698b9a 0xdbe334836e8cb7 0x45656981150f01) (w 0x19c2334c4430cb9 0x1334401835b0132 0x15443c084cf0ff6 0x138c2728bbb0a9a)) (q (w 0x1b7a04cc115101a 0x119208ac57b11f6 0x19c61b182f70636 0x125a47dc6cf1021) (w 0x2542e482b9004e 0x1edc07c80fb14aa 0x2cc1d24ad3890e 0x1edc26c87b9056a))) (q (q (w 0x344556891c973f 0x2bc5294aad8c26 0x2e7c3e98391155a 0x2b4c03380630b92) (w 0x20443db84d91546 0x10e43f18431090e 0xacc5288464955b 0x2e743f14a5186c6)) (q (w 0x1f4c40e8b9f842e 0xfac50683e90d9a 0x24721f4c4611066 0x185c569806305da) (w 0x118c1f4862f0cba 0x121c5638a51155a 0x1b7c2f987b709b2 0x1a9c36a882d10f2)))) (q (q (q (w 0x15ec36e86950da6 0x2e7c11643e99022 0x1e640a784630872 0x6c418384a306b6) (w 0x13943fd84cf0a9e 0x6c65dd84e709c6 0x19c03185c70c4d 0x13343d54307840a)) (q (w 0x1a540d883e91006 0x15ec36f86dd0bb6 0x203440a85bb0fe2 0x6d43f141b19022) (w 0xabc15a82d30fa6 0x1c5403482f705ea 0x1fc238ac35b06fa 0x1b74497871507d2))) (q (q (w 0x133c40187fb0af2 0x6c42a68551099a 0x203404c88150f02 0x20445dd84e309ca) (w 0x6c60608a188133 0xfb21f4c28114f1 0x10742c944e38176 0x16041f385928e2b)) (q (w 0x35406d85d08f57 0x200c1668b4c901b 0xe2c4cf8a19877e 0x20cc3c080990b0a) (w 0x2ebc4114aad9092 0x2b4e27384e91312 0x155c06d8b710961 0x2e7e28e899f028a)))))) (q (q (q (q (q (w 0xefc32c8b431141 0x2d3435d82cd0ff6 0xa045568b9f1006 0x2643db84d909ca) (w 0x1a9c41986d5105a 0x1e042bb86d31092 0x2e7c50c4aad9022 0x26426c8a4f1056)) (q (w 0x1b4c42486a71066 0x2ab440887810aee 0x286604c820103fa 0x2d72556c2591045) (w 0x8cc0118041153a 0x3040d880f501f6 0x17cc04c87b709b2 0x1b4c42486df0bb6))) (q (q (w 0x27543e988110aea 0x3a42288aad0f32 0xa1414087310c3a 0x8043c084d904fa) (w 0x254a0d8c09903fa 0x1aec16687fb0566 0x14ec40188a1169a 0x161428e851f0a72)) (q (w 0x16dc2dc8a4f0aae 0x1e043db84d909ca 0x212404c81fd0402 0x6c4408857b0da6) (w 0x1fc447d8a190fc6 0x286602d82e68363 0x1fea54ec57f133d 0x2d7640186bb137e)))) (q (q (q (w 0x1b725cfc2010525 0x227c0d84baf9782 0x1b3a0d8c0991022 0x1fea5ddc8110402) (w 0x2d3435d82cd129e 0x1fee04c878109ca 0x35406d80230ba1 0x10fc17f80f501f6)) (q (w 0x6c43db84d90886 0x223c45e80bb0636 0x15ec36f85f30176 0xc8429f488f9022) (w 0x172406d8ac0929f 0x13645c380bd0162 0x1e2c5694b4d8f6e 0x2d343cc8259043e))) (q (q (w 0xa0414d82010c3a 0x26426c827d0506 0x176c2f986470f02 0x1cc4408857b0dbe) (w 0x1f4c14a81b1088a 0x15ec36f8647111e 0x4f2569c811111f 0x1e643e382330056)) (q (w 0x23ec1418aad0402 0x2643db84d904fa 0x191c14a80bb0f02 0x10406886d50bb6) (w 0x17cc05d80f501f6 0x23ee40885730dbe 0x18f2556c2e907b5 0xe444498b79164e))))) (q (q (q (q (w 0x1f8c47d87d307ba 0x20540d8843115a6 0x25d42b8463d8fe2 0x139e27384e9043e) (w 0x2a840fe8b650c3d 0x11742068bbb0a86 0x176c0d887b709b2 0x15ec36d86c70dbe)) (q (w 0x1ee2274c0991022 0xea433b83670056 0x147427484650746 0x1a543db84d90876) (w 0x24bc0d887fb1006 0x3d407d80410dba 0x21e427387990182 0x15ec36f85f30daa))) (q (q (w 0x1192273c0991022 0x10e40d8440d881a 0x139e273863c89d3 0x1f4c5eb84e90c79) (w 0x2ea40d844e989ce 0x2e7410b8b0a8cef 0x1f4c27487990cee 0x19a2273c63d09ce)) (q (w 0x35406d80230b92 0x164c18a853e89d3 0x1b1c36a883509e6 0x223c3f1463d8db6) (w 0xcf417846699022 0x18f445046778672 0x13642d88289050e 0x139c2bf80990f6e)))) (q (q (q (w 0x13660d88441088e 0x1cc426c8b9516b9 0x1e0427289d501d2 0x15fc04c81b10862) (w 0x212436a883509ce 0x24ac3e987f10da6 0x15d436a883511f6 0x204404c84e70afe)) (q (w 0x105c49241b18cd2 0x15ec36e869509b3 0x204404c84e70362 0xa0c140861e8133) (w 0x13964de883a8363 0x12d2273c28116c5 0x155c258466982d6 0x1e0628e899f0e63))) (q (q (w 0x1e660ec81df0961 0x6c23dbc0d914a5 0xf9c54147d38b9e 0x69430d86cc8fc7) (w 0xcfc440461b89c2 0x1b3622183bf067f 0x259219fc33d067d 0x15e436a8879070a)) (q (w 0x1fee1c28bd28fe3 0x3ea30dc4df0c35 0x20461df880385d6 0x1b4c41986df0be6) (w 0x1b5443c8385074a 0xbac07b48158af2 0x8c07d488f8786 0x223c27480fa91f7))))))) (q (q (q (q (q (q (w 0x1dfc3b8881507da 0x1b4c41986df0be6 0xe141d183a50636 0x13a62bc86d510f2) (w 0x20561c2888f0749 0x1652274c0bb09d1 0x872447c4db09c2 0x54411949758b9e)) (q (w 0x2b4e4068a529507 0x2c2e15b82cf16ed 0x2c9e3c089e91159 0x130a4f5c09913d5) (w 0x29d41284b4d8302 0x3145d34b5d8afa 0x136c48b8812818b 0x28762c38a1c970f))) (q (q (w 0x197202fc07f00bd 0x281a203c419080e 0x2c2a20cc5051792 0x1742585c2b105aa) (w 0x16ec3cd4b9d8436 0x1dc08b4ba78f22 0x2eee2b284a09753 0x6da5e4c51102d1)) (q (w 0x26435e41b78132 0x23f604c88fc8d7b 0x3a147c099051d 0x26400a400f8132) (w 0x6604c8018802b 0x240254fc099153d 0x2644a249018132 0x251618984648133)))) (q (q (q (w 0x9525ebc00f0d65 0x20d45c34bdb81ca 0x2f7620e85790daa 0x3c00c80150d2d) (w 0x6400a8bd697bf 0x57428484a297af 0x12a25f1c4cf17c3 0x2f96267815d0a12)) (q (w 0x198a5f3c04105e9 0x14fa5f4c00f0032 0x28f448e4beb863a 0x2fb602283c2947b) (w 0x2d02274c25909d1 0x37c3324b418996 0x2fc628284a897df 0x9025f9c2d50785))) (q (q (w 0x125a5fac14b028e 0x5845a04497890e 0xb34490874697ef 0x82410781b68e8f) (w 0x2fee100815697f3 0x2e225fec0d91611 0xa2c0db4bff82c2 0x121c48e428b851a)) (q (w 0x300e47e85a49803 0x2fa2602c1510459 0xaf45bb4be9802a 0x2d6e10f8b5a980f) (w 0x2dac406833705fd 0x10e405f8463141a 0x5dc5ed43378542 0x302e13981b69813))))) (q (q (q (q (w 0x303647e828b1169 0x23f44a04c0f84ee 0x2e3615b8b8c9823 0x304e06f80e50d35) (w 0x305605980bf0ba1 0x2b4a60bc1bb0d9d 0xa7c18d82ff11f6 0xe1405d88bd074a)) (q (w 0x1b5443c86df0be6 0x22f6221843f0ae6 0xa2a47dc5210b69 0x22d2569cb8902b2) (w 0x7940c74c19851a 0x23f45694c1b91fa 0xe8404a80c495a7 0x1b5443c804b074a))) (q (q (w 0x2e041df82a113a2 0x15cc3698833070a 0x25d409f888c818b 0xadc15a8b0b101a) (w 0x1b5416980c501aa 0x12c1508849149e 0x1b4c4198385077e 0x31645e89d10ae6)) (q (w 0x4fe49089af0d75 0x223628d86bb0ee5 0x8b24e8cb130189 0x2e2c1494b138382) (w 0xdc423f4b818b6a 0x28b41494b8b8b76 0x307629085408527 0x13044d7828d1621)))) (q (q (q (w 0x14145dd4b118dc2 0x200a5ddcae3099e 0xefc36f85f3073e 0xe142b986d31066) (w 0x31448d89d1117a 0x200e18a82f0818b 0x12c406f8b5b1001 0x185400e816d0cc2)) (q (w 0x68c0d2861b12ea 0x1dfc3da84df09ba 0x24520d1c6a70f2e 0x248440041a581aa) (w 0x28ec16682db0ff2 0x406d81550786 0x68430d81a30c16 0x30240d288330efe))) (q (q (w 0x16d4222827d0e5e 0x20b42b188490b66 0x1b7c36a86d30be6 0x137427083850ae6) (w 0x1e5c274877f09be 0x12c440041a1818a 0x137c26e816b02f2 0x9f45da8a528347)) (q (w 0x85c42484dd0b6a 0x30436986a70346 0x1dfc26f83850ac6 0x13840d085730daa) (w 0x37c3e140c5818a 0x1d5426141a181ca 0x13a64d784c0834b 0xefa305c6930a85)))))) (q (q (q (q (q (w 0x1a0c34a8827066e 0x3644fd4337870a 0x2c34208887a8c2b 0x15fc2eb461b870a) (w 0x8fc4ac8c0c8baf 0x201c24385d71036 0x1da410f81a116b6 0x175e24482fb0ffa)) (q (w 0x16e41a285570e85 0xa5c0928993143a 0x191c302882d0dfa 0x19f4341814f03a2) (w 0x90447e84090d0a 0x206c4318827047e 0x1114142884d01b2 0xbec3fe85d70e6a))) (q (q (w 0x1da43e0821f070a 0x8ec60d45d7818a 0xaec03a85fc8e87 0x252438b40758836) (w 0x7e45fc8207102e 0x5c44e28ab9100e 0x6843d988fd04ea 0x266c40d8769043e)) (q (w 0x302a2fec0c5070a 0x27414589eb116a 0x1ecc5c480cf02b2 0x87c1ce85fd181e) (w 0xe144cd881b0ed2 0xfc5bb45fd818a 0x16e401180ff068a 0x3cc0908125074a)))) (q (q (q (w 0x17cc30288790dfa 0x1024342867d0d06 0x36443188270836 0x17f439a8445050a) (w 0x1f0405d83850bae 0xfe062879d018a 0x1e72079c15d12b9 0xfe062803f04b2)) (q (w 0x3fe20e80bb128d 0x1b421a2c52b0981 0x1b422ebc37306f2 0x114c5c545fd88a6) (w 0x1d5605d896a8d0b 0x26f2413c5bb15c5 0x133c251484d8a3a 0xca416448638a0a))) (q (q (w 0x129438c84a28653 0x1b2e32386ca90f7 0x129425180390e31 0x8840ac81b68e33) (w 0x13d2110c23f048a 0x1a417a44f589e6 0x108c2158bd6917b 0x211e423803e922b)) (q (w 0x4f4149c2830525 0x176c1198a8302a6 0x1f1c32086f70cf2 0x211c40d491b874a) (w 0x7f460e4847818a 0x36c03180f6928f 0x25ae40682fe92bb 0x20524bac2d516ed))))) (q (q (q (q (w 0x18e441985f1116e 0x17ac07b48158c62 0x2ddc01580210f8e 0x266e45788308057) (w 0x186a4dec9ad0551 0x95230dc03f018e 0x11a427f49d19796 0x20742ab887488d3)) (q (w 0x2f4243ac6ab05a6 0x1c5c4fdc0690406 0xddc1bc8817143b 0x11f43b5844d0da2) (w 0x95a3b5c3df0906 0x5e409f8a3b851a 0xe9e2cc83a69573 0x301a2ccc6530a7d))) (q (q (w 0x81c0db46538576 0x17ac07a4207841a 0x246a4cdc0c11336 0x86c329891b8ab6) (w 0x194e3298b44961b 0xe14586899b01aa 0x3da4cdc03f0182 0x36c2f5867d17da)) (q (w 0x18bc0d88a8481ef 0x21e454183a50576 0x266c06d80f7115e 0xfc06087c1070a) (w 0xaee062843f0886 0x2cfc1668921100d 0x106c015467d8786 0x20c43aa82330436)))) (q (q (q (w 0xe1440a80c10f82 0x10fc221803f0182 0x19c4b5402b818a 0x195417882f306ca) (w 0xe145c683a50cea 0xac1de896b81aa 0x205c01f80c10f82 0x1fcc21f84430b76)) (q (w 0x25c2015c0c5108e 0xbfc307823317f6 0x21e41d283a30636 0x406d80f7102a) (w 0x110c21f82bb0056 0xe143f985bb102e 0x31442380c10f82 0x2102000c439007e))) (q (q (w 0x3de01f802b8182 0xa6a15dcb0d0ca5 0x22bc0d886410402 0xaf42e788311246) (w 0x3540608385074a 0x30407b8b0f01b6 0x7f40f04653807e 0x187c0d8834102de)) (q (w 0x184454183bf11f2 0x171c2e785db0cfe 0x16cc15e86ff0df2 0x194c2ad82191236) (w 0xe1415d82f90a3e 0x36c06a803f0182 0x3043fd416f81ee 0x8c43e985b683c3)))))))) (q (q (q (q (q (q (q (w 0x19bc2ed88491506 0x35406081e10cf2 0x215a0f0c58501b6 0x187c0d881fd0a42) (w 0x54427886368577 0xaf42e782bb1506 0x7842af82191236 0x3dc06a80db02de)) (q (w 0x3de01f80c1070a 0xe920b7c831007d 0x20cc45b83bf1616 0x1f041c286310c72) (w 0x1aac40341e18182 0x5bc10b855b1572 0xac06880d503c2 0xfc0608b830e6a))) (q (q (w 0x16ec40b80f70ffa 0x1f0400088470fe6 0x1aec403416f818a 0x16145b0899f0a36) (w 0x19fc40883a483c3 0x1bdc37c85f310f2 0x1ff40b781e10dfe 0x1fcc2dd881701ee)) (q (w 0x3143e08847070a 0x5be000803f0182 0x3ec4b382ed08c5 0x21e42f988330d1e) (w 0x247a0f0c6790cde 0x18ca15dc8790d1e 0xbac40683bf06c2 0x2c2c1df42bd8046)))) (q (q (q (w 0xaf407d85e91066 0xaf606a87c1070a 0xe14000874502dd 0x111439a4001807e) (w 0x108c21586d082df 0x209c2b288628683 0x18ce14288ac86c3 0xffc06389b71061)) (q (w 0x1cd42228b828c6f 0x18840fd82908ca7 0x19145418b650362 0x3042f585f1115e) (w 0x3ec032880c83f7 0xbfc31781fb01ea 0x110c060838500ea 0x2be40974075887e))) (q (q (w 0x34433c80830c02 0x10ac3aa83a30da2 0x4dc54b83ff0846 0xe7421880750e2e) (w 0x3043e083850772 0xddc1ef848280eb 0x2a5c342844d0da2 0xdc41ef8480825f)) (q (w 0x108c21586d108a6 0x4be1dc839d025e 0xad45df80690c69 0x4bc09b87170182) (w 0x211c03a80f7102e 0xfc3f980010f82 0x3040628653018a 0xd140db4075807e))))) (q (q (q (q (w 0xa2c12b856d044a 0x1d630d807481ef 0x3d42f488330cf9 0x4be3fe80c1070a) (w 0x16241b883771201 0x209c1b086e31776 0x7ec4b5881683f7 0x30400087c10456)) (q (w 0x4bc1de80db0ffa 0x1fcc4238443087e 0xa46062803f00ea 0x7c08285c90be9) (w 0x180407d811b0232 0xe8c10c86790be6 0x36c14883ff0c6e 0xe1421f812f01aa))) (q (q (w 0xfc03a80c10f82 0x1c5a097c0c5023a 0xa463b589fb026e 0x205a1b0c0210465) (w 0xee41ce81fb0522 0x3043f987fd0456 0x840df8b6e8523 0x180407d82330236)) (q (w 0xe8c33c85f30bb6 0x35406d829107fe 0x211c1c2812f1082 0x1d406080010f82) (w 0x30432980c5007e 0x257a097c0c5007e 0x6fe1c28bbb03c2 0x205c15d82bd0749)))) (q (q (q (w 0x3041c28401037e 0x2ad2015c7fd0056 0xe1421c802b07fe 0x31403a812f0182) (w 0x601f8001108e 0x21d2015c36b05e9 0x41408c403f8a3a 0x4be06c80f480eb)) (q (w 0x6fe29f869308c5 0x7860a388630ec9 0x21241e080d1164d 0x2e32148c8330d4e) (w 0x176c119429f853e 0x12845e484a48577 0x1a9c4248780857b 0x12060f481408803))) (q (q (w 0x2152241c4e90985 0x4b6099812d089a 0x6da19bc3370db9 0x162c53d85a90a1a) (w 0x2672274c5a50aca 0x2254461420b8416 0x16cc14089b08beb 0xb344a9461b8b6e)) (q (w 0x6da31ac35b09d6 0x18de2b2858b14f6 0x2bb2329c28b0265 0x79c10a466f8992) (w 0x1af20f3c0910112 0x5fc51d467d8516 0xaf616482bc8d1f 0xe6a2fac5f51245)))))) (q (q (q (q (q (w 0x243c13980a907f2 0xd450940a9844a 0x1a4e10f878a87f3 0x2d6a35ec3dd1125) (w 0x16ec4ec46e384b2 0x7860a681e08e8b 0x28e23aac2a30f71 0x2aac110476b837a)) (q (w 0x13d626d84f48443 0xa3a277c4db09dd 0x15a45ae428f97ea 0x1e2e05c87b68f03) (w 0x1afa11bc2370e85 0x58443146bf949a 0x1ee622286328e87 0x95a3fdc1791621))) (q (q (w 0x11342fe48118ad2 0x1e144078000889b 0x17d62fa82948003 0x23ba2fec37308fd) (w 0x7f4310481581b2 0x23f411048418402 0x606280008443 0x19ba423c56d04a1)) (q (w 0xff242bc48b1222 0x9f42dc48758216 0x13142b6851b04ae 0xf0416680d10986) (w 0x10e4419884911ca 0x23f450881b69127 0x23e62b285a491df 0x240609780d91085)))) (q (q (q (w 0x20ac2d98a5911d9 0x1bfc5b58a4d11db 0x243e15185590d32 0x344421c84301e9) (w 0xe3406a88429223 0x8cc0a9813c9087 0x6c414a491b9506 0x254e03385cf123f)) (q (w 0x257e212842d17d1 0x2392305c60b08c5 0xd741768af70716 0x226c23142ed80ce) (w 0x259e0bf81b691cb 0x1c7433e81b912a5 0x17cc07d87710efe 0x3642bb86df0c8e))) (q (q (w 0x34446780db01aa 0x17cc07a878504b6 0x19f63c285770dbe 0x254e22980830265) (w 0x25ae28782c1094d 0x262458380cd0761 0x2b9a4cdc5890726 0x2d5a4cec993088a)) (q (w 0x191c117829504fa 0x2f0440b49b782f2 0xa2c2db850d0dfa 0x204413e87690e6a) (w 0x15f40bc80d101b2 0x20cc42488f693b3 0x10e44ec80f50bd2 0x5e447c85a90b4a))))) (q (q (q (q (w 0x23de10b822e8b53 0x17d2487c38b121d 0x244412b89d984fa 0x244611782170ac2) (w 0x2442508c1e5036d 0x284e33e81790872 0x95c112897716f5 0xffc2d4829504fa)) (q (w 0x10e407a846101a2 0x243c44945a982f2 0x12ac2e08535099a 0x19042d4843902f2) (w 0x22bc2ed85f10d2a 0x19f450986310c72 0x2a3a2d4c79d0fe6 0x23342d0874506e2))) (q (q (w 0x13a407b81cd041e 0x26ba487c76902f2 0x15a426086e10d1e 0x284e0bc85a511f2) (w 0x1f4a51cc1791221 0xa6c14a80670402 0x17c432080fb0fa7 0x1ba251dc639115e)) (q (w 0x11fc2b2848b06f2 0x28e252cc1370ff6 0x3543e0880f1476 0x10c451cc81701b6) (w 0x205c4fd871714b2 0x1e743eb8429121e 0x406c873501a2 0xa6c44a88fa921f)))) (q (q (q (w 0x8bc0fe82830ab6 0x203c547ca3b1236 0x132c3fe88170f82 0x35406d890f099a) (w 0x214c5f9490f8f3a 0x1ff445788331236 0x7ec2f585e90506 0x1f0440780f5150a)) (q (w 0x243c3ce87d70852 0x22bc4884a978002 0x10c4488c0f50bd6 0x5e44fd871714b2) (w 0x440b87d70852 0x1d760bc875c94b3 0x2a14488894709cd 0x17bc45786c71506))) (q (q (w 0x1f0440780f50bd6 0x1ba43fe84eb0622 0x1d742b2848b0b42 0x2a5c40b8a5901ca) (w 0x10a43ce81790772 0x139e48780010fae 0x4bc2f886451109 0x13bc1b2853e825f)) (q (w 0x110c2d88b630d8e 0xa0c1408201087e 0x2a144b889110bde 0x25c63e0880f01ea) (w 0x132c40b8a598ffa 0x4bc39a84e7099a 0x139e3ce8179121e 0x251a487c2850be9))))))) (q (q (q (q (q (q (w 0x9f448d82950d96 0x169c12b87fd09d6 0x1fec2b2856d0916 0x4dc51d8a390862) (w 0x35406d89fb0e2e 0x1f04407817901a2 0x16ec40b87d70852 0x1fea365c0010f3a)) (q (w 0x9f421882570ada 0x4dc0bc8a851222 0x16ec40b89fb0e2e 0x14c417384c48ff7) (w 0x145c23983010286 0x15ac24585a7160e 0x1d740ad806d0aca 0x4dc3fd80e50342))) (q (q (w 0xee436589fb0e2e 0x1e743eb842902f2 0x145e00085bb102e 0x1b2e14a806112dd) (w 0xa0c2ad86ff11f5 0x1ff448d822f136e 0x36c5c2813f1476 0x1f0440787fb01aa)) (q (w 0x145c3ce85bb102e 0x1d742458a588a2f 0xee428b80d101ca 0x16ec40b879d02f2) (w 0x35406d8a8e8a2f 0x1f04407817912e2 0x132c3fe85bb102e 0x1cd228bc79d0a2e)))) (q (q (q (w 0x16a42738517025e 0x2edc14a412f8cfa 0x8bc10b84e781ea 0x191c2f985db0a2f) (w 0x2b222d4c5770dbe 0x1fee14d80fb03f2 0x3da2d4c1790b51 0x118c1ad88cd0e82)) (q (w 0x1cfc3c8843910c2 0x1c7a488c1790b52 0x24442d4896f8f6e 0x25c610081b09223) (w 0x26de3cd8439113d 0x244648885a90f22 0x224c2ac838b11d9 0x2dac2bb86d31092))) (q (q (w 0x1e243c8843910c2 0x12ac29a85a90f2e 0x58c4bf486182f2 0x21842e048ed8916) (w 0x218633e812f1222 0x146c262883912d1 0x156441585b304fa 0x212441984391126)) (q (w 0x2e441be87049127 0x1cfc0bc80f7119a 0x6da466c93d0b76 0x139c3fd82250392) (w 0x1cfc0bc8a13170a 0x266c08941c98852 0x4b42358475026a 0x1b844d7828d03ea))))) (q (q (q (q (w 0x15b411282271072 0x724273842902f2 0x191c2f988cd127a 0x1e340bc85770dbe) (w 0x16a44b780010b52 0x4b6430867d025e 0x72609785a90cf9 0x11ae14a89710535)) (q (w 0x3ec06a80db0fa5 0x1e5c3c4879b01ea 0x17cc32384cd0392 0x4bc33e85730dbe) (w 0xae4455412d825a 0x1972097c1530462 0xf043b0838b1686 0x72619282ca82a7))) (q (q (w 0x93a118c219045d 0x146c13e84c70ada 0xf140a2882b059a 0x51641988490782) (w 0x20ac28d89c1077d 0x6ec14d43c18b72 0x2fe43a244e78466 0x14a41738a9f0026)) (q (w 0x162426084c3076a 0x10a42b285670b16 0x2a445d145a9899a 0x19f62b285690afa) (w 0x14c45b482251745 0x2e14180832b04f2 0x16942d086e9039a 0x29d433e432b8cfa)))) (q (q (q (w 0x19f62be88331092 0x1aec166851b110d 0x4dc58c47619242 0x5400c82a68fa7) (w 0xc3e16382c1061e 0x2eba3fdc1791125 0x13343fd482b8872 0xb345b486e08ff7)) (q (w 0x1b8617b82f5055e 0x1d7417982af16d1 0xbfc2e8803d05aa 0x1b861dc86e106ca) (w 0xbdc17a82b312e9 0x195c07789ca8567 0xa8415183be85ef 0x18c16a882e8caf))) (q (q (w 0x20cc424899c85ab 0x20f41418122905f 0xd7457b838b16c2 0x2e409641238872) (w 0x2186464846a907b 0x1e243cb888780c6 0x2a3417948ab8f36 0x132c1de880d0f26)) (q (w 0x10fc45586e101f2 0x2bc3c48797015a 0xef6497879b016e 0x168419585150515) (w 0xef433e87610dd2 0x17cc41988490cb2 0x1b7c36986dd0c8e 0x1cfc05681790ae6)))))) (q (q (q (q (q (w 0x1e3421487590e3e 0x27a2195c79b0002 0xcac3b7451581a2 0xcae41e879d025a) (w 0x1845b4803b0325 0x37c07c875d0d66 0x3dc0fc80d101ca 0x1b7c0e686cf0be6)) (q (w 0x16a4274857715c2 0x1cfc0bc81fb099a 0xee4195876f0852 0x1d6438f812d015a) (w 0x441e878d0f3a 0x1dbc3fd89f083f7 0x1e443ce89b70657 0x21820fdc83d03f6))) (q (q (w 0x1d843c9815301b6 0x20cc4248659077a 0x1b7432385f3105a 0x15cc36f86d50da6) (w 0x10a43cd87890f2e 0x1dbc05b80010f1a 0x20f43ce812d0b82 0x36c16a412d83f6)) (q (w 0x2e9c195879c82a7 0x20f40fd812d0a6a 0x19c40918462825b 0x10e4526892f0d2a) (w 0x7ee3d782f28247 0xb562b98adb1249 0xcae212842d17ad 0x2dac23189631491)))) (q (q (q (w 0x16841128976877b 0x109640882570b4a 0x55a274c2cb16b1 0x22bc42945a9804a) (w 0x2e45fe89010bd6 0x20cc422822e8cfb 0x2c242f585e9115e 0x141426488568dc3)) (q (w 0xe0c2ae87628dd3 0x1d8e03487168ec3 0xed23d7cac30769 0x162418747fb819a) (w 0x4f241ecae31776 0x2b420c484592ba 0x2d3c0db4419876a 0x15942c580f317f2))) (q (q (w 0x2112079c4cf0a0a 0x4be1198151025e 0x13a20a8c8331329 0x20f2274c429160e) (w 0x26c06640f381e6 0x211659b88ee907b 0x2dc242bc22b0259 0x29542b08861980a)) (q (w 0x233605b80f49157 0x24061b1841508c9 0x2446503823b0769 0x249623589630c5d) (w 0x1564148493d96d6 0x156401f4291933e 0x13ac250403f8d56 0xbb445d8af68d57))))) (q (q (q (q (w 0x2dac231889b1177 0x1dc41dc898712c6 0x20cc36f85f30efe 0x1b7434a86d31092) (w 0x3ec00f81169137 0x7e30085f3016e 0x239244dc89b0aed 0x1b4c472c8491066)) (q (w 0x10e42bb86dd0d2a 0x16cc0ef852692d3 0x157451e83c48a4f 0x11824b7c81d05a6) (w 0xaaa4b8c433080a 0x2f6432e4975802a 0x25bc2ac838b0c26 0x29343538833103a))) (q (q (w 0x8c15f49779092 0x17424c3c2f505e2 0x12ba4cac0bd0162 0x25da1ddc55d0776) (w 0x15e436988330cae 0x15e436e869516d6 0x1a545b589769337 0x25de2b986d30dba)) (q (w 0x27c4148c8490521 0x20cc429881c936f 0x260c05881229397 0x1b7c2f982ed01f6) (w 0x1b4c41986571092 0x1b7434a8b6b08c6 0x20043ca882b0af6 0x10e4096857b1336)))) (q (q (q (w 0xbb61458c088247 0x20ae473843912ed 0x17cc4b489711175 0x118c36988330dbe) (w 0x15ec36e869516d6 0x15ec3698849149a 0x21a436948bb8872 0xa8c3d8857b0dc6)) (q (w 0x48c41588bb0542 0x2e428b41239136 0x145e6048bee8547 0x2cdc422828b116a) (w 0x298c110486984b2 0x1a4c12c817102ee 0x211c0c282569177 0x27406648478ada))) (q (q (w 0x170c3da85cc813b 0x86c06d81570c0e 0x139c11981d50432 0x1b3c14a822f01ea) (w 0x176c2f986470172 0x3ea0abc5770dbe 0x17cc05c815706c2 0x55e2bb86df0bb6)) (q (w 0x4ba1b0c1230ef1 0x1b7c2ed85f30172 0x1dfc3b886d5105a 0x2ca44fc81dd0ede) (w 0x15ec36986a70ef6 0x4dc381412f8efa 0xc3c179868500d2 0x1c741698419055e)))))))))) (q (q (q (w 0x159c2dd877d0ede 0x264c21488270b12 0x24bc09788270afa 0x1b4c36e85db1092) (w 0xd84214857b0dbe 0xd6c45e8702825f 0x5ac5d2855303ee 0x2ca44fc871d0a36)) (q (w 0x1dec422815105a6 0x16ec214873b0efa 0x1b7449786d30d4e 0x134c1b0812f0af6) (w 0x14b40f1855082a3 0x2bbc422828b1022 0xdc459b873b0e3a 0x24444c982c7061e))) (w 0x209c2b3857d0b12 0x21240a8850516aa 0x10a4097857b0da6 0x97c3610b76)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,712789),(3,25994340227052891329839108),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,657604719426961424),(15,29058351109),(21,1477234008789229576),(22,62871669684270893737582734),(31,62129319952471),(47,59847953106111429574983815),(58,703235174978985092916390821906),(76,1040433780048076967),(78,98966449594500),(84,75566202618122521378521275),(90,6509994015),(98,8120885333),(121,5192923332063693573856379245240482),(123,596757225156261413453569450134),(127,563017030879060050),(138,8120868872),(145,139096341880919),(150,139103724535895),(151,76473450457213846862897239),(158,6247244621162274576897000062631940),(159,1080990919531282601),(160,1071984270167023791),(161,62870599741582824055120008),(162,124830114099726113311481878),(169,6308945927),(170,1315079681447600132),(171,66527165079605),(173,8560068465856640852101),(180,810742502202318980),(182,161631296610310),(183,86869472436311),(189,8560329705974398263431),(193,1035923583082487942),(206,2621631),(208,87421308928120),(209,196823924138091),(210,8560329705974331129990),(211,1769972931565568044),(216,222108462866476),(218,1139534415213011140),(219,102266259734690),(223,4169459615997507649616),(228,125358352932996),(231,131957302001805),(240,1139536611148849264),(243,594274089346039146732810502280),(245,101167217893526),(246,8191183127276483240086),(247,131403989008559),(251,8781442908838572581009),(253,99140034735174203812134920),(255,21475205137),(259,837766848812695697),(261,72845455265533977341075592),(270,1819486138784964626),(272,76471347307691621823561876),(280,169328750534676),(283,5131922579947303091869184766943368),(303,14563614787),(305,103366241099924),(309,9335097462319832539309),(311,124258908332187),(312,12950091770787864870978),(319,21475319839),(325,105014904504479),(327,101167217688724),(328,15237839329344845758551),(329,210028196741167),(332,13209309965288424849455),(334,80273342496835),(335,32039855016569794759639046),(337,1441321224341078069),(339,887298196832829572),(340,896305396087570564),(341,950348591616016516),(342,124804368744580),(345,446468079719961639672241948649216935002116),(349,238047824478228),(350,5132024103121443089840328007811204),(351,11953940565911115702276),(356,116561924366468),(357,125358017388676),(362,66528037576796),(366,99143944944950097314693188),(371,117661570228358),(372,126457663250566),(374,6789176531180628205703),(379,66526292500501),(381,125906229469332),(382,196828688343107),(383,15053020595190753755202),(385,923326993851793540),(387,277318517883936931955645480969),(388,932334193106534532),(390,986377388634980484),(391,1031444175731146949),(399,1279072876876046356),(404,121510263562372),(405,9335047913926496256052),(408,138554573168781),(411,113945169645323272881610773),(415,210015110160455),(416,1139534415615606904),(418,8892375605650314879142),(419,128452427041132916653998094),(428,8892371093253319286929),(432,1139533862302326871),(438,202317723713553),(439,2271892347914856037619194541916176),(447,1080987069898653895),(455,14647120165776485146642),(461,981902380739747986),(467,309519165960700816065833762836),(477,13208364209366274596947),(478,14611406631727425896514),(480,945889561695021247652740915262),(500,25636487227),(502,1531276106215890964),(508,13221855373),(512,1860048775423967270),(515,119688268305299409180672066),(518,1585320400853270605),(530,77380587498733947921416342),(550,1013432525396369528),(556,1008928925903593630),(564,277331515939669825596911108140),(565,222122824573034),(576,1044962122512343215),(577,8855482117502895767718),(580,99517144924293),(582,15436906723),(584,126035018191326966817792050),(587,1603338098971279396),(616,1477240606530576454),(620,193522436022369),(625,186923352809557),(626,115465624150921100168577086),(627,1441321209106374676),(628,76472970819351584565772492),(631,279807395833728110513388732462),(634,309519165997544756919495245870),(638,13429788193594314358860),(639,13429734148748914294828),(640,13429788193594314162220),(641,13429788191944442740780),(650,101159297933335),(651,564558088679728115123248726116),(652,1135039063399170220),(659,945896811228035281817214500927),(664,131957436039342),(665,131407076245678),(670,37480722203630075017445425),(689,1878068121400131634),(705,208915598639163),(711,138555311210682),(716,1481746407194722384),(724,1315106069726666765),(725,981901280825409620),(735,69823657410009289765077124),(737,1751936540138848260),(738,186923486978116),(739,1769950938648330244),(740,1787965337157812228),(741,8389304373),(742,1751958533056086060),(743,1823994134176776196),(744,1842008532686258180),(745,7748447747163028619411),(746,1878069770264682516),(747,1013429776952729720),(748,68725651447861),(749,3547445),(750,15386444595802755612725),(752,3318029),(753,3252503),(754,307042076661112988414421516332),(755,10293760624173689438274),(758,3449113),(760,3514649),(761,3547417),(762,51681207689236),(764,3318043),(765,3416349),(766,77379554490089513927573649),(767,3514653),(768,3547421),(769,46733405364274),(770,3547423),(772,3252517),(773,4169459609949992255536),(775,3350821),(777,3252519),(778,68725315878943),(780,1787960941393371154),(781,945823066051981443245023969324),(782,1783483730447679532),(783,1819512527466643500),(784,1842030525603495980),(785,14352044320389790793794),(789,14499618272979467206722),(790,14794766178158820032578),(791,14942340130748496445506),(793,1720437186975481887),(794,8744698052668633661508),(795,76473819441645366543745186),(797,2150175605558518084890695901233196),(798,13909408048608216727629),(803,3547457),(804,131957436039345),(806,3252549),(809,67101729398244386517729422),(810,3481929),(811,188022797295683),(812,227056735150159),(813,212945635988693620552458354692),(814,14610298737421724516418),(815,4169428086951623770150),(816,80273342496875),(817,92368775725188),(818,1026900988382969956),(819,954843394345042004),(820,1612380483202375750),(821,1134987379439861884),(822,1080944183911415920),(823,1085497268072390820),(824,1585447395251560456),(825,1026919676791791668),(827,180326282944580),(829,999917878962200726),(830,51682885410847),(831,3449175),(833,3514711),(835,12876304794493026664514),(837,963850593599782998),(839,1040429382202810518),(841,117110136447109),(842,3514721),(843,1035908187637710950),(845,1008886589873487968),(847,1878069770868924493),(848,3481957),(851,3383655),(852,197370726719589),(853,1044961022799544429),(854,3481959),(857,810728206269186100),(858,2271899778577775274351287710793772),(861,130857387729065),(862,1139534415213011077),(863,115456917283210310982418476),(865,4612194981816908390492),(866,3088753),(867,3481969),(868,9445872508950864920789),(869,9194422292),(870,14094852772111974023247),(871,991280),(872,119860593524856),(875,508963388580560927),(876,9335065929974743187604),(880,423386197285584916),(881,127005741097110),(883,3579091736498750930966),(884,76473450461726243993059496),(887,1927609366165757972),(889,1860038328989499414),(890,66524010659860),(896,991294),(899,544983389372465174),(900,991263),(906,1711436586065690709),(908,8560320698774942154901),(913,711649014467035166),(920,1612356293946564646),(924,1720443784515035223),(926,15053034108739421585474),(928,10134429716),(929,9335137994716478873769),(930,9335137996365679403184),(931,8449419526606472929332),(932,436900845599203336),(934,131406002446470),(936,8120336392),(938,32039670540121858879045636),(940,8120885279),(942,8560329705974331154566),(944,107602515472442520020607012),(945,9664659465),(947,14021128846212858257453),(949,37480832969660160073408558),(953,1080990366486618164),(960,1720513058714075230),(965,66526292385823),(972,1612345298024652847),(977,68727060791341),(979,77380144799411771899838671),(981,1711436585126060123),(983,71637267518373420260819076),(985,846777897163571333),(987,66526292205588),(988,1720437186975424543),(989,414377899525849108),(991,414377899525832712),(993,80273342496888),(995,1878047778421514260),(1001,76473450434700800018342033),(1009,1531276106215891012),(1016,544988887064944660),(1021,66498779337643690845945988),(1025,1477231810236170308),(1030,1842020080779714564),(1032,138001461330070),(1034,67076048437279),(1038,1540287703718486098),(1039,12618036870511105556559),(1040,436900846270316552),(1041,104465954152598),(1042,210015110283326),(1043,9335178533710396661980),(1044,14021056788617746849869),(1045,66527366488151),(1046,3416421),(1047,227054989860886),(1048,169330495365170),(1049,3383639),(1050,3416445),(1051,563017030140936284),(1052,1071984270166614182),(1053,1720442135448969278),(1054,98966181159044),(1055,102265185853589),(1056,1842034377115516977),(1057,51682885140499),(1058,77380587593326032837787810),(1059,1022421580360491158),(1060,3383679),(1061,3137917),(1062,1612356294147891270),(1063,153937332322312),(1064,20669964338),(1065,20670210101),(1066,14631198875),(1067,139103723774005),(1068,8744567407048492089396),(1069,1612349146651205702),(1070,3137657),(1071,2629753),(1072,6247244631740559997494240108404742),(1073,9335137994716478775460),(1074,414360306131877908),(1075,436896997979709462),(1076,348491185451032966186541447841749180383332),(1077,8389402718),(1078,563010433071112277),(1079,4501514517374382620752),(1080,8188051518),(1081,4612235508163019046932),(1082,75566055071195379099197599),(1083,13135613059885548470292),(1084,3416405),(1085,8560320698774942154884),(1086,9335137996365948010692),(1087,2629941),(1088,210015110414430),(1089,3449173),(1090,2621471),(1091,11806425172210551529481),(1092,1026939476591943827),(1093,563016480653582421),(1094,8855468578662641426484),(1095,25502392427),(1096,210015110414398),(1097,15238055567002373464151),(1098,3137857),(1099,9334908288592877338778),(1100,8120680496),(1101,92367097700439),(1102,9445872508951536042172),(1103,66528037576798),(1104,262470492037476332793191841836),(1105,968375086901174407),(1106,959370087072440467),(1107,1531292599561445461),(1108,1130522268155822230),(1109,487335526858812063104268453712691707830295),(1110,1720437186975481918),(1111,3416373),(1112,2793781),(1113,1071984270166769833),(1114,855785096015585430),(1115,3514709),(1116,3449209),(1117,626466576509248672814679212132),(1119,7932901679850289528979),(1120,116010826121366),(1121,210013029646387),(1122,9335052421375286984858),(1123,77380587521269540660576461),(1124,222655533981702),(1125,131407076188334),(1126,18790662149),(1127,12349366422),(1128,3121273),(1129,8389599329),(1130,176475173437460),(1131,71335183677961894102401192),(1132,25502392412),(1133,25502392428),(1134,25503309949),(1135,3375166),(1136,8389361726),(1137,1017933926738911410),(1138,15238595925285546942543),(1140,169330361147412),(1141,13540387581146570522690),(1142,8560329707623531487365),(1143,77380587498728999716487330),(1144,126457663250575),(1145,2695489),(1146,66498853138076352968785928),(1147,169336803598356),(1148,1153060608063275196),(1149,1720442135448633391),(1150,1139514621721690274),(1151,563017030140919888),(1152,23623114829),(1153,101167217803412),(1154,9335097462319832735908),(1155,1139534964633067667),(1156,549492487162134590),(1157,107606942218116409841975316),(1158,68725315903508),(1159,51680603529236),(1161,124259512541371),(1162,9335065932723052249140),(1163,208915598770268),(1164,1139534965237235890),(1165,762603104460553606615871422470),(1166,13209192871697911955462),(1167,222122824515628),(1168,127008962560169),(1169,34088417640468),(1170,871606505891918479413368946754),(1171,68727664902206),(1172,68727664902192),(1173,1711436586065731629),(1174,193522435891294),(1175,3514697),(1176,186923755470933),(1177,1531279404817883218),(1178,3137895),(1179,14021056788618216644628),(1180,1477236208819552264),(1181,8892402627796626964589),(1182,871606505891918479414442704962),(1183,14020088513049064480837),(1184,103366442524836),(1185,1017928977325973682),(1186,1585320401323008069),(1187,202317723697199),(1188,508963388580560913),(1189,208915598639187),(1190,1477236208819634246),(1191,13577312605487504162893),(1192,18791604244),(1193,68009715161141307633746065),(1194,102770058244436240212721684),(1195,66525822763076),(1196,828761849185280148),(1197,11275468809),(1198,153937466523655),(1199,1139532216055480488),(1200,193520556818517),(1201,23623114843),(1202,1531277205324840980),(1203,1040433780048060578),(1205,9335083949870810767524),(1206,27985420380),(1207,13209409149483721932887),(1209,106398017173118718021640212),(1210,65894242622850079749456004),(1212,18790916104),(1213,226506979418206),(1214,18790645765),(1215,8560320698775009263749),(1216,16846266557),(1218,175929444253713),(1219,99143871148965503710101574),(1220,137454121820307),(1221,68725987049559),(1222,8389402711),(1223,9298019301845659697300),(1224,1044961022799618212),(1226,1842008535035191302),(1227,15237506057473788264470),(1228,1477242804882251784),(1230,1720563079982604310),(1231,1720442135448969310),(1232,14832083065),(1233,77380144799408473029337248),(1234,12819210398),(1235,138551284441260),(1236,118761685827731),(1237,118207634505848),(1238,109413756452999),(1239,131957435981998),(1240,33551491928950896100589612),(1241,25502392405),(1242,1860043277261791270),(1243,6788946816809346777175),(1244,959366236768223379),(1245,1657386792527913008),(1246,7342632901535245418628),(1247,1711436586065731685),(1248,1071983720075149383),(1249,594281345077933878622146601127),(1250,1040432680939151519),(1251,68727665008732),(1252,8389599324),(1253,15238397770200477524021),(1254,544992186069606422),(1255,8389599317),(1256,115459204922696221204553831),(1257,68727597678654),(1258,1013431976379195542),(1259,116561924366501),(1260,105009669120020),(1261,109409527791624),(1262,1139534415213011092),(1263,8560320698771720708229),(1264,180327490813969),(1265,1139534415481462938),(1266,1612349146651090982),(1267,8449437547608159715461),(1269,76473819184912146277613718),(1270,1540287703718486038),(1271,1612349146651205670),(1272,3375225),(1273,1017928977191755954),(1274,508967237542461488),(1275,1612345298226036774),(1277,7583465489),(1278,8389320789),(1279,1616859344019447902),(1280,1071984270167023814),(1281,210015110225951),(1282,8120565791),(1284,1135032458745126981),(1285,1720443782971244575),(1286,193520556793941),(1287,53332622876734),(1288,860289795288826018),(1290,959366236432547907),(1291,1004420928095117432),(1292,117661570228375),(1293,1612350795918647366),(1294,79172891189268),(1295,62871706577752443080212613),(1296,1126026365982359730),(1297,25503432811),(1298,208915598811237),(1299,193520556703775),(1300,208915598762076),(1301,968361341193584760),(1302,210014908588079),(1303,6896281739058667973788143892611076),(1304,7748142940296344128765738736795692),(1305,103366241058964),(1306,307042983687519092713074475052),(1307,1153060606586691772),(1310,13209192871697911955479),(1311,1603350193599430733),(1312,1612345298024915023),(1313,188023401275411),(1314,8120352776),(1315,1603340847884836932),(1317,262470492037476332790708486148),(1318,25636462686),(1319,25636356155),(1320,13135667103081949831245),(1321,8120352788),(1322,1612345298225651719),(1323,990910129817288852),(1325,1711436586065633325),(1326,2621499),(1327,108312969494662),(1328,180326417072145),(1330,1531274456545288211),(1331,193520556802079),(1332,66526963793951),(1333,1711543788650594349),(1334,990910129816895557),(1335,8120565807),(1336,76170185763930494244798588),(1337,10000211990),(1339,968378385436033183),(1340,210014103388219),(1341,1085495069049110703),(1342,981902380337037398),(1343,8191327264458146873464),(1344,3137598),(1345,1387164214124453908),(1346,4160929812),(1347,1139540462862303419),(1348,118207634407454),(1349,1477236207812411397),(1353,138546518958173),(1354,8412688192243149996164),(1356,4160913416),(1357,180333127974920),(1358,1720443784716410974),(1360,14942340134597927993410),(1361,14610298741271156064322),(1362,1564793),(1363,231448674205704),(1364,1585335794821480533),(1366,69521425950599287017750662),(1367,999917328869679127),(1368,70126220933327874010955926),(1369,7859209291242790887558),(1371,138555311235258),(1372,72544072604061986840633494),(1373,131957436063918),(1374,1585447395251576900),(1375,125356742189156),(1376,18790662151),(1377,130307430326404),(1378,8449626711987856973988),(1379,13209454080476299665487),(1381,1612345298024800335),(1382,180333262274628),(1383,128106796458149),(1384,107605171299158485925003268),(1385,76471605562108653757284511),(1386,1531279404817883141),(1387,68727597662291),(1388,138555311210687),(1390,193520556818449),(1391,101166210342935),(1392,9335178533710866424028),(1393,9445872513900143747292),(1394,3579091739247999860758),(1396,69521204589670402033369222),(1397,8892375604550803300525),(1400,972895731307823254),(1401,1720437186371412047),(1402,307042983687519092713074475045),(1405,1035925232349929606),(1406,972895731307823239),(1407,1603340847884836900),(1408,67078330368062),(1409,68727597809726),(1410,68727597457458),(1411,990910679573217413),(1412,18790916118),(1417,1387168612171005997),(1418,1603336999258464292),(1419,22013419587),(1421,563016481458937918),(1422,8120868886),(1423,1612349146651181143),(1424,186922681524277),(1425,972895731106570390),(1426,972894631594926228),(1428,1612349146651205719),(1429,8523395679382683246727),(1430,9335137996365948010660),(1431,70126147164364328817426564),(1432,9445746396616225063007),(1433,12080816263),(1434,18790662161),(1436,1540282755446358035),(1437,66526963794000),(1438,8191322758109539254407),(1439,1540287703248683030),(1440,1040457421158686884),(1443,1657386790648406055),(1444,1135039063399170237),(1445,495449291633590334),(1446,1044962122311188615),(1448,61147003104704680988997221355635703874),(1449,999919528296767638),(1450,9335137994716412084412),(1452,9335065929974743187652),(1455,188023401308247),(1456,210014103625815),(1457,262472003526792244406432153644),(1458,169330495414325),(1459,77380587633869427217891501),(1461,193520556818509),(1462,596758434119235748101247860910),(1464,3910970977696532979718),(1465,1657386792662081584),(1466,1008926177124515936),(1468,122060287959187),(1469,1153060608667254963),(1470,549710667369995814319500083332),(1471,762601289780493551067883257862),(1472,945896818532990976500565655614),(1474,12685050031),(1475,208924121587804),(1476,103366241099940),(1477,76473450434700800018735264),(1479,1071983720075411625),(1480,18790645777),(1481,153937332576273),(1482,1720443784716410942),(1483,1860055373164896318),(1484,63473172402018691619650015179443634207),(1485,1477237308465479748),(1486,15089733919010300411908),(1487,175929444253741),(1488,269899643983874462136911577092),(1489,6937173413731375992848760355668055),(1490,1450105),(1492,703230943148113448179857489924),(1493,115465624150921100168716350),(1494,104465954152614),(1496,1860043277261791294),(1497,855782346766729366),(1499,97867675459607),(1500,32038674276312695781498884),(1502,126457663250599),(1503,229253879201845),(1505,62129319977047),(1506,1328598175166021636),(1507,886396201584064480235101405188),(1510,1612350795918647383),(1511,1878069772278440037),(1512,3221389320),(1513,1531279404348096532),(1514,229254953082933),(1515,981897982156111924),(1516,1720442134777831503),(1517,855785095411523719),(1518,1134975833695150165),(1519,1035947774888738918),(1520,8892375604550803234985),(1521,1085493419445690537),(1522,1085493417432424617),(1523,1477224662940442631),(1524,119860593524904),(1525,13577312605486631723077),(1528,9335137996365947764900),(1531,1040457421158785193),(1535,125906699329705),(1536,13209192871698113282054),(1537,77380587633858429484122274),(1540,855785095612850311),(1544,9334881263145949888674),(1545,1008893737839919200),(1546,1842018981268070406),(1547,8120541221),(1548,828758550046302358)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2695113,get4 s2695113 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2695113 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26ec2a183170c55 0x2dc40b682010c22 0x12441d82810506 0x265c25a8b610aae) (w 0x1e0c32c851d163e 0x1a9c16987710efe 0x15ac5ac41519092 0x1b6c363815083c7)) (q (w 0x1df4097857b0da6 0x5460728256825f 0x106659485b11399 0x15cc36f85f31611) (w 0x184410d85c689a7 0x1e642d7816d0ac6 0xb4c51e84188a5b 0x156c43045af890e))) (q (q (w 0x27bc42d85b305b6 0xefa342c2830502 0x176c25683c51156 0x1b4c35388330dbe) (w 0x2dc405e8a82895b 0x216c1dd82db0a5a 0xa0424385b113de 0x324110452d8506)) (q (w 0x3024609869b116a 0x21863a982590d26 0x12cc16d80b91235 0x1e442968685095a) (w 0x9f4140828310c2 0x1a9c36f85db0daa 0x1fbc3d486d31092 0x15ec3ac8729090e)))) (q (q (q (w 0xa3456944ad8246 0x1a163a988610a5b 0x48c3f584ad0e01 0x97c5988656895b) (w 0x29545e24657962e 0x106652184190b5e 0x10642d7c0671515 0x195c353841985a6)) (q (w 0x1b7449784290b76 0x1c042bd86d31066 0x8ba3a9c12f095a 0x158430885c7017a) (w 0x273440e896f01b6 0x290c35386df0bb6 0x2f62bd86d31066 0x1c3c06d81ff16e1))) (q (q (w 0x16c43e98997096a 0x191c16980bd0862 0x16ec32b86a70dbe 0x1b4c41986dd125e) (w 0x1d6439587f90af6 0x21a205ec2830502 0x1c020ffc7570d26 0x1cac0ff8793017a)) (q (w 0x10a42dd87590ea6 0x2ce205ec12f095a 0x290c5e341ff871a 0x20cc20c44ad85a6) (w 0x1a9c17e86dd125e 0x1066380857b0da6 0xb6e06d82db132d 0x195e05e841902ad))))) (q (q (q (q (w 0x22ec296851704a9 0x195c3c98abf0d26 0x1d6420c87570e56 0x209a05ec12f017a) (w 0x14d40f0842901e6 0x786100854081e7 0x26ea079c5bb01e5 0x1844100862b09ee)) (q (w 0x12d4024816d16e2 0x1a9c1698659132e 0xa04424851d16c2 0x137c2b986c50506) (w 0x106628e86a7163e 0x147435388491755 0x123c0ab44198832 0x1d64342872882af))) (q (q (w 0x48c0ab879109ef 0x80458989ba8a2f 0x195e0ab80bc8a5b 0x185c2e388c912f9) (w 0x302433645c78c22 0x1a4c12c82fb0192 0x1c04399879b04fa 0x195c3ac82fd0832)) (q (w 0x3cc2bd86d30d4e 0x2f609780bd0a2e 0x134c14180db1235 0x1b7c2ed87010172) (w 0x1fdc40087b10ae6 0x4dc0a142fd817a 0x3e4388806106fa 0x1d6c2dd8845166a)))) (q (q (q (w 0x221c07c41438852 0x50c402841981ea 0x1a5a0a1c8010f62 0x2e24064815905da) (w 0x96460c88fd0442 0x8863ad80d10d26 0x1cb417e87950286 0x1b7c32385f30eb2)) (q (w 0x2f43f6812f0ae6 0x55e0ab81438246 0x88407a80ad05f5 0x1d6439681570f2a) (w 0x50c2bd86df0be6 0x4b405ec0bd025e 0x48c27b8360825f 0x2cd43814123825e))) (q (q (w 0x1a3c0fb80d10287 0x17cc5d2817f0e3a 0x14ac3ac857b0dbe 0x16ec10f80bd108a) (w 0x1cec09781230852 0x23244be85ce8247 0x36c06a846b02af 0x191c3bf87830832)) (q (w 0x48c2bd86df0be6 0x6040a841238ee2 0x2a9412c8bac82a3 0x98c13b82750132) (w 0x7de091812f017a 0x17cc07a80d10dc5 0x7dc056857b0dbe 0x2f6091812f017a)))))) (q (q (q (q (q (w 0x48e0b382c7094d 0x4be41986a70959 0x7de10285cd0c49 0x279a110c2590321) (w 0xf741e942638196 0xa1400342ed8722 0x3d42da806314ca 0x17cc43c884901f6)) (q (w 0x15dc36f86d50da6 0xffc3da84dd09c2 0xbee21487d10176 0xbec15b80670f7d) (w 0xade3e880bb101e 0x2e4217dc3ff0852 0x4dc38982fd8176 0x21242da82850e5e))) (q (q (w 0x15dc36f86d30be6 0x11e41ee880f0fa2 0x1f8426e84e105f6 0xada17dc3710b76) (w 0x268c5c583dd07fe 0xade3f085bb05f6 0x1c4c39780e912a5 0x16d41b6827d050a)) (q (w 0x1b4c36d88490d8e 0x1374270880f0ae6 0x1c4c09b872e85f7 0x1b1c2da836d050a) (w 0x15cc36986db1092 0xbec40784dd09c2 0xade3f082b71016 0x200217dc5291401)))) (q (q (q (w 0xbb416682df095e 0x1a9c5c3841d0fa2 0x15cc36a86d3106a 0x203c40984df09ba) (w 0x203a15bc7e1056e 0x2c0a176c81317ba 0x3a4397828509ba 0x203c17687d113aa)) (q (w 0x2ab2176c7e11026 0x228c07183990dc6 0x93a1b0c259043e 0x23f40178171046e) (w 0xd8433087b30912 0x87c3af82591146 0x85c41842378efe 0x1f442bb86df0bb6))) (q (q (w 0x1e5c05c874113aa 0x1f8415b82ed046e 0xd840d1825686c3 0x21242da827d0efe) (w 0x1d042bb86d30d4e 0x138411b87970172 0xadc17687e109ba 0x191c4424237901e)) (q (w 0x16e4176c6ff056f 0x114439784dd050a 0x8de3f082370862 0x1cbc1b0c0e904a1) (w 0x29342da843d04fa 0x1dfa20cc4dd09c2 0x1b4c424841904b2 0x1fbc10f880f0aee))))) (q (q (q (q (w 0x137425744198fc2 0x214c2b144ad89be 0x137c0d18257042e 0x1a9c36a86df0bb6) (w 0x137427085b504fa 0x293421e872f01d2 0x1fbc2bb86d31092 0x8dc20c87970efe)) (q (w 0x23a41d141a38fc2 0x68e0d1880e846f 0x13fa03bc32300ed 0x99c086431d863a) (w 0xe02051c1270146 0x436182830b0d92 0x49c5a943238fae 0xc8c00087e713c6))) (q (q (w 0x108c23e813708f2 0xbd416782b28647 0x1b7405780b7125e 0x1a43e685770ea2) (w 0x1c2c3d08381104e 0xc2c00080bd0fa2 0x108c2c4830507ca 0x276c1ec42b386b6)) (q (w 0x1f2403489e3024e 0xacc1ad810d0e16 0x11e423e81370646 0x1a43a8410d8846) (w 0xf9638683818176 0xc8c159812716a6 0x11e423e8137021a 0x278c1f241278846)))) (q (q (q (w 0x43419182b3024e 0x108c23c847d026e 0x49e15b86de821b 0xace00087090e4d) (w 0x28e5a980a30b49 0x11f42c482b313c6 0x28a159c10d0846 0x278c211847d0b12)) (q (w 0xacc00087e70147 0xff413a883e8567 0x2f41c986d90f1e 0x1f2215bc4230b12) (w 0x169415b87250eb2 0x28c211810d0b12 0x1e2c3e442b78566 0x2741fe43238e4a))) (q (q (w 0xc8c1c986d9160e 0x108c2c482b70456 0x27605182b3021a 0x1b641fe8267107d) (w 0x1f5c21185890726 0x108c2c4809d0b4a 0xbd204ec2b3021a 0x17cc49780f9155e)) (q (w 0x196a051c6df0dba 0x1d4437a804100ce 0xace05c810d94a6 0x2f4a15bc04101f5) (w 0x242c3c943239162 0x34458e43e58ce6 0x11f64ad87508833 0x134e3c680010f1d))))))) (q (q (q (q (q (q (w 0x137e05e80010ccd 0x5c00680130e9e 0x1af406686d889c3 0x291a27bc39107ba) (w 0x5244b34517856a 0x16aa2b1c48b098e 0x2722d5ca7d0002 0x160c30e409d8896)) (q (w 0x104517461194d6 0x189656a80f501f6 0x58c25280310325 0x41e083827a8caf) (w 0x1d5232dc41f1141 0xea41d180410046 0x12ca011c0f501f6 0x295407c8043008a))) (q (q (w 0x89c07180aa8087 0xaac1e940458732 0x1adc28146858552 0x16c414a45038c42) (w 0x1a3e3548bcc8b63 0x1742349c853167d 0x1a4a354c2ff1582 0x17ac2f488af1066)) (q (w 0x130a349c0b901ea 0x134a362c149029a 0x19ba364c78f017a 0x4c0d2466f8a0a) (w 0x200a0d2c14d0292 0x9c4224470b8636 0x5340a384a284e3 0x1b5441a88da8e1b)))) (q (q (q (w 0xb44178470f8ae6 0x143c25347119596 0x51c28284a68e27 0xcf4450472f829a) (w 0x1d4e1c483a2867b 0x265a1a4c34905d1 0x212428e8b9515be 0x1d6e56b83a28eaf)) (q (w 0x5360a681471321 0x18fa3afcaa10361 0x29dc38d478b972e 0x9f40a4814b050a) (w 0x1fbe21e889e8f6b 0x1b8c12c89d10d2d 0x524009800d002e 0x1a2c3da87008fef))) (q (q (w 0x5c00687c309be 0x6cc13d88038026 0x1fdc39d41ab8356 0x90c05680f501a2) (w 0x1b7c2f981470296 0x6ac2ba86d31092 0x343e188030eda 0x28920d5c013002e)) (q (w 0x80c14d41b3906a 0x191c0a482a28fef 0x15d436f85db0be6 0x343e181ab0d66) (w 0xf6a0d5c013002e 0x10c444f480381d2 0x6ac15582a907b6 0x1a5c28d8b8e904f))))) (q (q (q (q (w 0xaa415688ad0b72 0x20fe331885d0356 0x2dd41ee8b1d0ccd 0x3440748723087a) (w 0xc3421883db0d0a 0xaac18183090552 0x2dd2342c7c30356 0x3a41ed8451104e)) (q (w 0x1a1441f82850e46 0xc0c18482a9061a 0x1a163e181ab0556 0x2ce05980bf0b9d) (w 0xe9a361c40f0d85 0xe9e27682b5083a 0x271a413c22b0199 0x2c7a37ac6f50ab6))) (q (q (w 0x26843fd483f8a3a 0x199c15582a70456 0x29f426f866b018a 0xc3418183090d0a) (w 0x9523fdc7c30356 0x3440b5827d04b2 0xeec59f84b5172a 0x20cc169851d133e)) (q (w 0x15cc36988490d4e 0x1f0c26f866b0afe 0xc0c184868514fa 0x19921ddc1ab061a) (w 0xeec34b8bf7137e 0x1b5441a82a70afe 0x29f426f866b0ae6 0xc3418183090d0a)))) (q (q (q (w 0x1fec35987c30356 0x5e426b43bb8cc6 0xf0a26bc4c7097e 0xfec00c44df8ab2) (w 0x1fee24582df0ae2 0x28cc25284c91691 0x122c16381670246 0x8d44c084a6908b)) (q (w 0x26e41ca826e90bb 0x21a6265878490c3 0x1b52443c4f50b29 0x1e6414c41b38366) (w 0x2b3c1d94299890e 0xa6445048ab964a 0x19c031812e915b 0xbee16f82fa825f))) (q (q (w 0x1b9a45ac5070941 0x95a21bc43706ba 0x26240bc81b704da 0x1b9e0718a7b044e) (w 0xf5c1f7834f061d 0xf4a1a7c3910b7e 0xf621e9c4bf06aa 0x17221f7c35106aa)) (q (w 0x16fe03180670126 0x3e2055c5690155 0x242024c0630092 0x1b3a095c08b0256) (w 0x188439e48bb837a 0xc4e18982be8e7b 0x2df245ec44b16a5 0x20a459d48e788a2)))))) (q (q (q (q (q (w 0x15dc3ce4829881e 0x242e34888b911d3 0x212488c7510f39 0xa14470496783ea) (w 0x25be074871e92d3 0x2f5a4b8c83d1529 0x25224bbc37106ee 0x5ac3ab42038406)) (q (w 0xa1c4434757896a 0xa1e2bf82710512 0x23c2443c0e913a9 0xb5c17948f186a6) (w 0x26ec0dd8afe85af 0xb9457e494989e2 0x26061b4853e92fb 0x27c1ea83f70ae1))) (q (q (w 0x2942b8409f8136 0xec41d983f3069e 0x27e2458391013e 0x115408480ab07f9) (w 0xe441d683ab061e 0x27e005809e814b 0xecc01b8b410edd 0x27c4be86b3058e)) (q (w 0x1dba04fc3910e7e 0xcbc25080ab8996 0x27c5eb830f075e 0xf4a04fc48b0722) (w 0xe4404f82df0156 0x270c261409f8916 0x2ae265848b0792 0x2f5a1a7c7ef0f35)))) (q (q (q (w 0x261c114831111c6 0x170c260864b0132 0x14fc03380630a36 0x1b6c49786c705ea) (w 0x123c1ce87890dba 0xb34049879b06d2 0x12842758b4102ba 0xe441ed82df014a)) (q (w 0x2ac1a7871f01c2 0x23b435983dd0f22 0x132c245809f02f6 0x1aca04cc57b0ede) (w 0x2f840bd88ed0dce 0x1cfc24580990992 0xa144e940998ede 0x21640fc854e813f))) (q (q (w 0x1c7c14289d31132 0x10c422b83550696 0x1240b640a58a6a 0xa0c32e84b10c26) (w 0x11845b5855707d6 0x1c7a055c5b30b72 0xd44055843d1006 0x84c1ba854f0a36)) (q (w 0x24bc34a8a610e0a 0x1b742f986a71092 0x1e442bd86df0da6 0xe443cb878901e6) (w 0xcd415780990f2a 0x29624784cf014a 0x1722055c35712cd 0x28c079c06700c6))))) (q (q (q (q (w 0x1a9c42484e48147 0x10ec31242298a3a 0x16921a5c41112c2 0x2f5a1a7c5a70a8a) (w 0x1aca1bac45508ae 0xe0c40140e181c2 0xeb621e89608757 0x10c421e896f07b1)) (q (w 0xfae180845887a7 0xbea1fec41907b5 0x149c2db42fb8992 0x10ec1ae845e8833) (w 0x22ec60b849a88b3 0x117e2b986d5105a 0x5ee24584cb02f5 0x2963cd88590149))) (q (q (w 0x94a272c5c90779 0x1692293c22701c6 0x133c2a746258852 0x38607380e08dcf) (w 0xcac59d83690149 0x272424783ff0f3e 0x1e441ff879d0ede 0x291c22f8a34814b)) (q (w 0x10f438f83590f2a 0xd8c1b484610f36 0x1e7c1958b3b12c6 0x298422c87051392) (w 0x1e241ff80a50f26 0x1a5449786d5105a 0x1e743c8857b0dba 0xecc1c883b1055e)))) (q (q (q (w 0x27243cf40a58722 0xffc1c8879d0db2 0x2961c883b1014a 0x1b7434a8a6712dd) (w 0x118421883d50ae6 0x1e442b986dd0d2a 0x1e741c883ff084e 0x84c4a8812a8657)) (q (w 0x10c41f5889f0f36 0x3340088b7d0ede 0x17cc4978a610e0a 0xcb42b986df0dba) (w 0xebc58382af064a 0x1e741c8873f0f22 0xcac18080a5015a 0x239c384871e8257))) (q (q (w 0x1cfc01c80cd0022 0x2943ce83af0602 0x4ae1c8812b0656 0x3440568a530f39) (w 0x19ea095c0a50256 0x1e740568a5301a2 0x19c2724325814a 0xdd438f832b81a6)) (q (w 0x3ec02083250862 0x1b742f9869514a6 0x1e5c3c4857b0dbe 0x4ac05280ad0f3a) (w 0x112c2278bd6864b 0x294c06889d486b3 0xd6405280ad0f3a 0x29609583250f22)))))))) (q (q (q (q (q (q (q (w 0xe4417882cd1005 0x1a54513871f125e 0x1e443ce857b0dba 0x1e6a095c0a507ba) (w 0x64a192c79708d6 0xd241d9c4cd02f2 0xc9619282130122 0x81c04583b306fd)) (q (w 0x2f5c462810b0252 0xc94600879505be 0x2ccc0668033006e 0xafc049880314ae) (w 0x19342e487050f3e 0xbac1ff84170c26 0x2a84030806900ce 0x118c3b780411546))) (q (q (w 0x294c48080fb1676 0xe7439f87970f12 0x1b7c2f986470722 0x289c38f86d30d4e) (w 0x1e742bd86dd0d2a 0xabc05283dd0f22 0x56c07b40378256 0xba4066c179099a)) (q (w 0x1cfc03f80830d66 0x22c03881168217 0x24c04b88030216 0x18403382130b92) (w 0x19743b780d10082 0x1e244b18a5301f6 0x18042f983910f2e 0x15ec36e86950dbe)))) (q (q (q (w 0xd741b1835b0f3a 0xdac38283690f36 0x2941ee8791006e 0x3ec020832a806f) (w 0xdc38f843d14a6 0x1b7c36e85f30d2a 0x1e443cb87890af6 0xde052879d07ba)) (q (w 0xd7405789630d51 0x743cb878906c6 0x118c0518aa28217 0x1b7434a80af1202) (w 0xe443cb87890216 0x1b7434a86df0be6 0x1c7c07080d10af6 0xf743c880370e12))) (q (q (w 0xef2051c0a50f3a 0x24042e480e19546 0x233407c8063015e 0x1b7c2f987970f12) (w 0xdc2bd86dd0d2a 0x2943ce83dd0f22 0x89c08488be8217 0x1acc066876e8213)) (q (w 0x1e5416f8bd70212 0xda4189879b13ee 0x12c17a82f31006 0x19342e4803d0092) (w 0x1e2421e8aa30e3e 0xe441ce873f0f2e 0x1a9c36f85f3015a 0x19c404a80a30da6))))) (q (q (q (q (w 0x24bc34a810b01de 0x1e4401b857b0dba 0x126052879d07ba 0x17240258a9b14ad) (w 0x1e2423083bd07fe 0x2941ee87910f2e 0x1c14025802a8147 0x28c55180490b92)) (q (w 0x2b43cb8789016e 0x42c0778671012a 0x15ec36e892f0d2a 0x1e741ee8791006e) (w 0x874248402b814a 0x20d42bf8583122e 0x1e7c2168a56806f 0x117415782bf006e))) (q (q (w 0x12c55082f505e6 0x172403180f90146 0x258c070864d071e 0x24bc34a80af016e) (w 0x1b7c36a86dd0be6 0x1e5c3c480ad0af6 0xf743c8839d0772 0xac18880a50f3a)) (q (w 0x2a8c0798910806f 0xf743c887970f12 0x1260158311014a 0x34c34a80f301c1) (w 0x1c7c2bd8a530dba 0xc443ce87970f12 0xf743c889110056 0xef2051c037014a)))) (q (q (q (w 0x1e2402480f31216 0xf743c889110f2e 0x382024c037014a 0xc443cb87891216) (w 0x2941ee87910056 0xba45998a5681c3 0xc043ce80990582 0x26843cf4099885a)) (q (w 0x1e4c160809914ae 0x1e541748c011666 0x26616683010f3a 0x227c084caa108d5) (w 0xb9435980cd0f36 0x191c35388030132 0x294c36f86d301a2 0x24c07086130af6))) (q (q (w 0x244403180a30092 0x1cfc3cb87890ede 0x1e741ee87910722 0xdc0158311014a) (w 0x24bc5368a608057 0x15ec59d86dd07fe 0x1a41b58911015a 0xf743c8802b0e0a)) (q (w 0x1d42015c0a50f3a 0xabc1778a57015a 0x126384879c806f 0xc3c25488470941) (w 0xdc22f4099899e 0x1e7c28580990f26 0xa6c0de876f11b6 0x20d436f86471462)))))) (q (q (q (q (q (w 0x1e6c22b84550daa 0x1b4c424836907fe 0x1c04141827d0af6 0x1c7c1ba831106ba) (w 0xac21883cb0092 0x2943ce83dd0f22 0x242c4b187890f2e 0x118405283dd0f22)) (q (w 0x10c405283dd0f22 0x242c231802b1216 0xf743c8802b0862 0xb1c52b402b814a) (w 0x2663b388ac806f 0xb22051c1f30a61 0x286a01ac035065a 0x18ba052c633126a))) (q (q (w 0x165c22181b10642 0x2d8444085b50b2a 0x18c42ed88490de2 0x14433340cd8afe) (w 0x2392070c09b005e 0x714508410b8872 0x56e0c7812b84ca 0x15bc166866914ed)) (q (w 0x81e07483d507b2 0x1ee161807b0665 0x34e06980d70b91 0x35e3e280bd0f41) (w 0x87c11f824b0ba5 0x122c0b2887a843b 0x7ce0f982568587 0x130a163c17f0282)))) (q (q (q (w 0xe64008848b0e9a 0x994123823e864b 0x8d443d432b843e 0x2c24580a91046) (w 0x29c1cc83950ace 0xcac19284c0814f 0x28624580a1014e 0xd44053c0e305cd)) (q (w 0x4426184c104ae 0x87c050857104da 0x8e438c40a98916 0x874064809b1046) (w 0x9bc134826d0152 0x87c24580a10ae2 0x90c06482c28143 0x6dc0b284a3039a))) (q (q (w 0x2c10f848b02fe 0x28a054c0a1002e 0x6dc11c84a30a12 0x26c163825704a6) (w 0xd440508017043e 0x122c05484c10986 0x128c0e682428137 0x29c163421d82ca)) (q (w 0xd4404d821d036e 0x28405484c30982 0x87c2458011002e 0x6dc1cd89f28137) (w 0x1c64284830b0486 0x240b384a305ce 0xd3c19484a08143 0x14c447e85050c6e))))) (q (q (q (q (w 0x130402d82e3058e 0x9ac10f81810986 0x434540a78916 0x26c05380a98cce) (w 0x6ac3378764814f 0x3143e5426b828e 0x1b4c42487390587 0x21b43f942e38aee)) (q (w 0x271a171c2e30fae 0x1f9c3e487db081e 0x1db2171c57f05c6 0xb9c261426b84d6) (w 0x23f40bf81410a5e 0x240b387190486 0x29e10f848b014e 0x204c2bb83370fe1))) (q (q (w 0x1f643f487f50872 0xb8c13580a71036 0x146413a81b685c7 0x1c64162821d0486) (w 0x59c05084a50946 0x5040a481810552 0x87c24584c1097e 0x1c6410e40a18136)) (q (w 0x87610f848b02ca 0x12842a2854708f1 0xfd41f883050592 0xb8c13685710736) (w 0x16c4d7825707be 0x87c24581810986 0x2a4050851b0136 0x2a610e81b70136)))) (q (q (q (w 0x3c1fa83f108f1 0x14a42a285470ae2 0xb8c1ef851904d2 0x128c38c82c50486) (w 0x6dc0548167094a 0x28428d821f0916 0x130a053c21d014e 0x5fc29782c71432)) (q (w 0x28410f848b014e 0x2c0c5db8706814f 0x1b1413582cd0ed2 0x29c0a4874f0e96) (w 0x28610f80a10a36 0xe4c18788b50029 0x16c12b826d0ae2 0x6dc10f84bd05ce))) (q (q (w 0x6942458a7b15d6 0x198a053c5290142 0x9ae0c080a982ce 0xb8e252897f054d) (w 0x604171892104d5 0x122c04d80a70986 0xb8a053c0a1034a 0x12fc0c082a902ce)) (q (w 0x69404d848b0982 0xeec336426b8142 0xb8c194c167064b 0x16c16389ae8657) (w 0x122c19581810986 0x2840d2809b043e 0x28613580a704d6 0x26c17181610151))))))) (q (q (q (q (q (q (w 0x88433140a78916 0x1d9438684c10a92 0x340a381490356 0x29e245809b014e) (w 0x1462110c2e51699 0x128c00782750a52 0xe452f82c50486 0x1292135c48b054e)) (q (w 0x6dc471826b0152 0x12fc362817f043a 0x26c10f84c31242 0x122c0508221014e) (w 0xd142cf85188153 0xe5c0db857102fe 0xb14121800f11c6 0x59c25284a30e32))) (q (q (w 0x26c10f821d0552 0xb7c2458221014e 0x2cba04dc0a10152 0x26c0068147029a) (w 0x122c0508221014e 0x2860d587648137 0xc14136850f0b1d 0xa2c08885d2814f)) (q (w 0x2a625381650472 0x1e0a022c2390089 0x53604d84c90996 0x1c4a0d5c3971231) (w 0x8760b3800f058a 0x3cc2db87e30cb9 0xbcc178835f0ee2 0x1b4c42486d510f2)))) (q (q (q (w 0x1e142bd86dd125e 0x9b40548093055e 0xc44287827d0afa 0xe6400c82570ae2) (w 0x874342852701c6 0x132c10f848b0356 0x12ec16684c90142 0x68c16f82e50136)) (q (w 0x1e12054c14d0772 0xb1442e824314e6 0xf44154857102ce 0x93c12b80d101c6) (w 0x284265821f0916 0xb9404d84bb0992 0xbc0f3847c84d7 0x269c12142e3815a))) (q (q (w 0xf3c23c813905c6 0x16f41cc83c70556 0x29c3c2828b0ae2 0xcc4289832f064e) (w 0x132c10f848b093a 0xb9404d84c90142 0x129a171c26b0152 0x15c2162c167058a)) (q (w 0xb14342839915b2 0xb9410f848b05c6 0x9ac0a680a9060a 0xe45a484a684d7) (w 0x26f40b389e70f66 0x28410f848b0a4e 0xb1604d84bb0992 0x1c0438b80bb13f5))))) (q (q (q (q (w 0x255c3c242e3826e 0x2694171847f06b6 0xf8c13d827d0b7a 0x50a171c24907aa) (w 0x1b7c1ad85f30116 0x2143c2857b12ae 0x34413d81a9038a 0xfdc171825714ee)) (q (w 0xe42b8824307e6 0xe5c15780350062 0x59c00784a711c6 0x132c264821f0916) (w 0xb9404d84bb059a 0x9ac162814d05be 0x11425340318152 0x1a1416483990ff6))) (q (q (w 0xb9410f848b0062 0x2a413582c5029a 0x20d438a87868063 0x1e142be857b0daa) (w 0x87c1cc80358ae2 0x3c1cb8034808b 0xc427580450552 0x132c10f848b04d6)) (q (w 0xb9404d84c90142 0x132c3ba80a905be 0x132c3ba40318136 0x3143bb40358136) (w 0x132c042c785008b 0xc601a80310136 0x95c02d80df0551 0x87c0b381650516)))) (q (q (q (w 0xe3419a8ba0806b 0xb9c4e3859500c6 0x137c52283c3119a 0x95c5d180d100b6) (w 0x20d4419870104fa 0x1b7c36a86d30be6 0x1e1405e87870af6 0x132c10f848b0ee2)) (q (w 0x26c25d84b7059a 0x1f40f340a98062 0x132c0548776829b 0xcbc00740a98136) (w 0x79e01b812307e6 0x29c25380350221 0x95c3fd83fb0582 0xaa407189b910c2))) (q (q (w 0xe44559857103ce 0xc405482e505be 0x28410f848b0976 0x163a018c09b0992) (w 0xe4416083b5085a 0x115c088403587f6 0xf6c1fd80350032 0xc407189b910c2)) (q (w 0x122c10f83910ae2 0x29e342866c806b 0x90c2ce832f1691 0x2a601b81670246) (w 0x131c12b83550145 0x446075818107b6 0xd2054c0cb0151 0x44405480a70192)))))) (q (q (q (q (q (w 0x87c24583910ae2 0xd6018809b0992 0x29e0b282770485 0x6dc2b1817f03e5) (w 0x26c26480a1043e 0x29c2c740a98062 0x26e443083fb0152 0x122c4c480c9043e)) (q (w 0x50e2f981428223 0x1b7c0f3c57b0f09 0x7bc2b141f38286 0x2564135c269036e) (w 0x1324050821f114a 0x262406480310136 0x25ac00c42c58916 0x6dc297827b0b12))) (q (q (w 0xc412584c70142 0x9a404d84c90222 0xb1411a848b1312 0x72c55d808a85c7) (w 0x1bc17181a9038a 0x92c26380ab0016 0x44018848b058a 0x44406880df03e6)) (q (w 0x2ae04d84c90996 0x11c4213846d0299 0x59445583b507c2 0x7cc0558243093e) (w 0xe5401a84c9043e 0x132c088806f01a2 0x324005809b0022 0x163c18585308017)))) (q (q (q (w 0x48c1538181098e 0x59412181cd10ba 0x87c24581a9035a 0xc404d84c90142) (w 0x9ec121406f8016 0x15c455b83b5093e 0x2ae04d848b043e 0x15ec01681430dbd)) (q (w 0x3441da83e108e2 0xc041ab849f1156 0x14c455d824304ae 0x6bc134826d042a) (w 0x132426584c70156 0x15c401a80310136 0x90a016c48b043e 0x6042b182690652))) (q (q (w 0x1324037802d0972 0x15c400580310136 0xed2016c48b043e 0x14bc1878a7d085a) (w 0x29c05e8563036e 0x28401685890b16 0xd4018809b0992 0xb6245821f0ae2)) (q (w 0xb4037c8690135 0x2564135823e805b 0x87c2458571005a 0xc404d84c90142) (w 0x8744b58974805b 0xe4c050823504f6 0x2ae21685a6814f 0xa1458187590fd1))))) (q (q (q (q (w 0x5443480ab0e3a 0x59c24e82ab01ca 0x7bc29780a70486 0x158c05481b70a36) (w 0x284265821f0916 0xd4018809b0992 0xb41c985670016 0x132c3ac8776814f)) (q (w 0x132c38e80350136 0x26c26587850136 0x13ac46d87868157 0x20d4160848b094e) (w 0x1ddc05e857b0daa 0xaac01a84cb02ce 0xb4005821f02a2 0xb604d84c90142))) (q (q (w 0x2b12088c1af0a61 0xa2c016414382ca 0x132405080ab00de 0x122c16081430136) (w 0x1cd430a881a805b 0x15c41c18a530fce 0x7bc11c896b0b1e 0x2a40db80d101ca)) (q (w 0xc0c0c084c70222 0x87c01680ad0196 0xc404d84c90142 0xc14180800b006a) (w 0xb624582c10286 0x1dda055cb030f0d 0x1e14055c0ab017a 0x131c28d84cb04fa)))) (q (q (q (w 0xd4018848b0302 0xa1438e41118136 0x132c28d87850156 0xd4018848b098e) (w 0x60408881510136 0x9d40534035843e 0x48c42282430a22 0xd419280cb02ce)) (q (w 0x132410f848b005a 0x95a005c00b0136 0x1d6a016c4c70146 0x132c3c380bb083a) (w 0x15cc36a88790136 0x26c265800b0eea 0x304201ac09b10d2 0x6da053c17f0496))) (q (q (w 0x43c2538511112e 0x90c11e80390492 0x29c263852f11fa 0x3a41928167043a) (w 0x87c24581ab01d6 0xc404d84c90142 0x2143ba4039806a 0x26c2658039014f)) (q (w 0x38c05340398016 0x2c04d84cb0072 0x9dc51b81428073 0x119c22780a90032) (w 0x15c41ed83e30b16 0x29c0d583991352 0x132c018800b0072 0x122c10f80350136))))))))) (q (q (q (q (q (q (q (q (w 0xc940c0802c8157 0xe405381ab043a 0x132426580310016 0x122c10f80350136) (w 0x11bc2d3402d8156 0xcc04541118b46 0x2b4067802f08fa 0x12742888243042a)) (q (w 0xd5c1a688fd0222 0x2ac050821f0a5e 0x113c1ec83db0ace 0xd401c80a7005a) (w 0x132c01884c90016 0x22a067c06f0136 0x1c0a041c08306e6 0x9cc08780831722))) (q (q (w 0x8540568033005e 0x144412182470152 0xc9408881670f66 0x131c0bf818111fa) (w 0x15ec36f85f3019e 0x113c1ed83d90ace 0xe405381ab0142 0x132c018800b00de)) (q (w 0x87c01a809b0992 0xce01680ab0916 0x131c0bf842f1805 0x17041f188a907de) (w 0x28401683010066 0x2c01c80a70356 0x26c26484cb0062 0x2e245821f006a)))) (q (q (q (w 0x1f9a016c30f0941 0x95a018c7d70002 0xc5c45040339766 0xa6c14a859b03aa) (w 0x23aa01aca6b0b06 0x27242ca8b810642 0x15fc2cb83e70afe 0x1b5441a86df0c8e)) (q (w 0xd0c2ba86d31092 0x18ea01ccb0313a6 0x2dac23084630806 0x2cc1c48bd280df) (w 0x19c303860d0b86 0x1c2c17f408380c6 0x19dc1f38c15059a 0x16cc1d083a509ae))) (q (q (w 0x2b442ab855d090a 0x1aec33987930106 0x1e5c03380630ede 0x5b425a409b8f12) (w 0x16145cf88a08153 0x16e42db85210a3e 0x293c38f8311050a 0x1e5c218845106b2)) (q (w 0x7f45dc40ab8f12 0x2f4c2788027140a 0x15642c38493162a 0x20b443c87970aae) (w 0x1e3415a85790daa 0x12144e040278056 0x1dbc249894d02f2 0x146c15a85390a76))))) (q (q (q (q (w 0x9c2da8773140a 0x24bc36a882d0a6a 0x15e436988490dba 0x1e7c364802b0f1a) (w 0x99c0db4027850a 0x24540dc80810b4e 0x254c2f281330262 0xd7c228813701d2)) (q (w 0x1c143c884eb06ca 0x2dcc2a085430e3e 0x9f42d6828506da 0x15f43c4873f1132) (w 0x15e436d86c70b0a 0x14fa067c57f0f3e 0x43e17c835f0a06 0xac41b2894f0741))) (q (q (w 0x1dbc446810f1142 0x1614067820103fa 0x1e5c2ac85870afe 0x1b5443c85350f12) (w 0x1e342bc86db0d8e 0xbc2067c7930056 0x196419d84ff0572 0x1342087c4dd0c5e)) (q (w 0x20d43858917062e 0x15cc36e892f0daa 0xcec5f385c88223 0xe2c1c688a1021e) (w 0x1adc44083c5077e 0x187c310861d16c6 0x282087c8491066 0x70c03b40a18e5e)))) (q (q (q (w 0x48e228888680ef 0x10da098c13712a5 0x28a43084143859e 0xd65148034829b) (w 0x59e2c083e70b2d 0x10320bfc2ed1405 0x6ec24a418186c6 0x440718aac8353)) (q (w 0x405e87ce8023 0x6b6079861c8357 0x70e19d83391101 0x15b41128be3036d) (w 0x1e1c05e8774838b 0x7640ef84b4839b 0xbd418982f283bf 0x1d5407982d683e7))) (q (q (w 0xe1c1c487110cba 0x21e44168876842b 0x8d61ae8462843b 0xf1211cc57b1035) (w 0x20cc5d889b50a2a 0xa7a11ec2d30872 0xea41d183870712 0x91e10f82528487)) (q (w 0x222124c0bb07c9 0x22ec46d424b865a 0x5e441c825684cf 0xf14068876f099a) (w 0x220419f827d0a36 0x1b4c4198849104a 0x15dc221812d0f3e 0x13e446d426b8f3a)))))) (q (q (q (q (q (w 0x1e4c0d8862f04db 0x7145b085b50372 0x20e41a2851b036e 0x1e5c39f856d044a) (w 0x1334135857f0f12 0x212436a883502f2 0x4b43cf88e90da6 0x9f40a8875c84e7)) (q (w 0xee4260851b0b6a 0x126213dc179099a 0x742c981550636 0x37c359860909f2) (w 0x95c0a8861d16c6 0x1e5c13e82810506 0xa542bf8a5b0f12 0x191c0bc827b090a))) (q (q (w 0x1c7c139882d0dbe 0x1e4c52d86bf0eb2 0x212413586d5106a 0x1e743cd88e90da6) (w 0x4b43cf857f0956 0x544245827a82a3 0x21242bf87590e3e 0x4b43cf88e90da6)) (q (w 0x1dbc3cd82730f3a 0x15cc5e786d482a3 0x2282135c57f0f3a 0x7440888b6107d2) (w 0x1aec09f87470a36 0x1e5c495826b0f26 0x20d429a857f0f12 0x1b4c32c88490daa)))) (q (q (q (w 0x544096879f0ae6 0x15e2088c76f0f3a 0x9ac013412d8366 0x33c2da40278f3a) (w 0x15e43698849050a 0x1e4c35d851b0f3a 0x4443c7879b004e 0x89c32b86b2804f)) (q (w 0x132c0bd8ab903d2 0x5e424586bb027e 0x4dc047413f81d2 0xd6c1b480610f22) (w 0x253449c864903ea 0x1e3416682df135e 0x227a0a8c79b0056 0xac3c883e307a6))) (q (q (w 0x2ec5e941e98f3a 0x5440f484510756 0x278438286d510f2 0x1e342bc86dd125e) (w 0x1e6c088878f0056 0x15ac40141518f3a 0x14dc12441f5898e 0xb344a689390136)) (q (w 0x21e40bc845103ea 0x1b4c42486d5105a 0x15e436e892f0f26 0x1e743cd802b0f1a) (w 0x7a41b48acc8137 0x19cc0a8809b0f22 0x9c38f813f0f26 0x1e6c2bc86dd125e))))) (q (q (q (q (w 0x4443c7802b0f1a 0x24ec24940278f3a 0x255c04dc82d06b6 0x3dc10785790daa) (w 0x1304242873f01d2 0x19cc3ce82cd02f2 0x1e3424784cd1166 0x26c36a413f8056)) (q (w 0x28142bc895703f2 0xb34339813f0e3e 0x1e3426088b3090a 0x13340bc879d0056) (w 0xf8c1eb409b891e 0x130c558856b08a2 0x4fe3c68939059a 0x16d45e980b30361))) (q (q (w 0x2b420a8c5570aba 0x18c04181510ce6 0x3dc0dc813f00ce 0x24bc024871f01d2) (w 0x1b7443c882d1092 0x146c2bb86d50da6 0x1e5c39f848f0136 0x5e4015878d0f12)) (q (w 0x95a04dc79d099a 0xe6407182271286 0x58c0ae86b3036e 0x71453b413f8e7e) (w 0x2c0c13e82850e3e 0x146c09f866f0f3e 0x122c35d817b068a 0x9c266809b0f26)))) (q (q (q (w 0x4443c7873f02f2 0x2b42013c76f0f3a 0x2f4c03380830aba 0x10c5b8409b81f6) (w 0x1ad448b411193de 0x28345ec882914d6 0x21e436f8647081e 0x1b4c42486d5106a)) (q (w 0x15fc2bb86dd0d2a 0x5461c0879c827f 0x4c409b8a1f17ad 0x62435981510e0a) (w 0x25dc12d8177030e 0xe641cb825704a2 0xe7426980e90ade 0x1c120a8c0490e3e))) (q (q (w 0x61e098817b85fa 0x164099813702f5 0x5441ed818705d2 0x9c2bb86df0be6) (w 0x134c22880e90f3a 0x166024871f073a 0xabc3398be50edd 0x1b74497806905e6)) (q (w 0x1b9a0a8c79d0aee 0x20c568417b8a12 0x19cc24385af1272 0x1dbc3c4817b0f26) (w 0x544382837d0422 0x21e41ed82cd1196 0x1b7449786d5105a 0x134c3ce87950aee))))))) (q (q (q (q (q (q (w 0x1e7a041c791073a 0x5545708609080e 0x1c4427580bf07fe 0x145c5e98933092e) (w 0x2f8c3c98673090e 0x1dbc0dc87890f2e 0x20c2b383830ad6 0x114402c828d0516)) (q (w 0x20b443c873f0f22 0x24bc36986a70daa 0x9c3ca85770dba 0xe7426980e90f3a) (w 0x26202cc0490e3e 0x4fc34f8a5d17b2 0x20b436f86470afe 0x212435386d5106a))) (q (q (w 0x1b7434a8a0d0da6 0x2a943ce40838aee 0x2fe380879c8133 0x94412d818510c5) (w 0x4fe2b7856b04ae 0x4fc1ea843112c1 0x1dac1f185170f26 0x1e243cb80830f3e)) (q (w 0x1b7434a86d5105a 0x1e7401387950aee 0xe7426980e90a6a 0x16422d80490e3e) (w 0x2fc14182810132 0x1640c0879d0d9e 0x1e742bb86dd0d2a 0x1e6c20882d480b3)))) (q (q (q (w 0x19a2041c79d00b2 0x4541d2825705d6 0x33c41d80bb04fa 0x1dcc35386d510f2) (w 0x1c7c074856f0706 0x1b4c424839d09a6 0x15dc02480590f36 0x2663ce80270f2a)) (q (w 0x4cc098807f05d1 0x4dc166822904fa 0x121c14c8110817f 0x17cc3cb80991292) (w 0xfa435386d5105a 0xdb438280bf1006 0x3a436d86c70ee6 0x1b4c42487910156))) (q (q (w 0x1b7c32380830f36 0x12438f87950aee 0x1e74013805909a6 0x2d8c30d4049873a) (w 0xa6c1408283037a 0x15fc3c48797052a 0x236446d840b083e 0x1b4c32388351092)) (q (w 0x1e5447486df0daa 0x1b243cf878f004e 0x1e74024878d0056 0xae01a8464804f) (w 0x75c25a4035882e 0x1a9c0ef889903a6 0x138a024c57b0da6 0xc6c49f405990f2))))) (q (q (q (q (w 0x2660648a708107 0x2ae05e80c50f99 0x1f0205fc5bb118d 0x21344cf40cf84be) (w 0x45620783a28223 0x10e457285591211 0x2f400087d4827f 0x14412a41519032)) (q (w 0x704119415580a6 0x3b4147417b91b6 0x146c5804185872a 0x6ac3ef41878aa2) (w 0x2ae05587dc8313 0x2dfa02dc05b0265 0xa8a058c22f0162 0x6ae32385f30bb6))) (q (q (w 0x141c11288e3001d 0x5a646b81b702d2 0x1dd20e2c55b0b29 0x2c01381df8b96) (w 0x7d64ae891a83d3 0x43a0e2c1c5045d 0x2092108c6bf059e 0xe9a124c295112a)) (q (w 0x59c01a426b8182 0x9ee15a877484e7 0x23c04481c700f9 0xa7e2088774838f) (w 0x2a8a04dc0bb0135 0x212c51242a381e6 0xa143c588848573 0xe5c22a8874858b)))) (q (q (q (w 0xb8e18783ae85af 0x8a173c7b3004d 0x2ec2e28411128a 0x16fc08940238efe) (w 0x7c4fb81af03e6 0x4d40b5818301fa 0x192c14a827d0066 0x24044b186230cba)) (q (w 0xcd4185877f0ee2 0x1b4c35386df0c8e 0x15ec36e8695125e 0xb841a9801f8efa) (w 0x3a440182cd05be 0x3f61c8839d08ae 0x2c22022c0450ee9 0x6c2069c65d01a6))) (q (q (w 0x434013411384ce 0x2b420c1c0ad1566 0x155c01b877b021a 0x1ae404984190cc6) (w 0x18ac525860f0ba2 0x18c1b4845d05fe 0xbcc1788abd00ce 0x1dc40c18a57055e)) (q (w 0x20b4255873b0efe 0x1a5436988490daa 0x24bc166870b07fe 0xee43c2857b0dba) (w 0x15ec093840505ca 0x73201bc29f0f0a 0xdc3bb80c5082e 0x126c3bd40378f0a)))))) (q (q (q (q (q (w 0x2c157853d0376 0x295c21a8aa10362 0x1c04139878712be 0x191c3bf87710d9e) (w 0x1b5441a882d0dbe 0x1e142bd86dd0d2a 0xb9415980270306 0x1cec3b883b905be)) (q (w 0x8c3ba836308c2 0x1a5401b846506ba 0x17cc36a88790dba 0x60e3c2857b0dbe) (w 0x1ddc0e684330069 0x191c3b880230306 0x20d443c86df0be6 0x11941ae84610daa))) (q (q (w 0x15ec36e8695006e 0x1a5401b8a670f0a 0x8e3c2857b0dba 0x25ca01bc0c50399) (w 0xca0c1c4110176 0xf34559805d033a 0x11941ff83af14ae 0x9c323873b05de)) (q (w 0xe443b887090566 0x1b7434a81830eea 0x1b7c2f986d510f2 0xabc01b87770af6) (w 0x257c170801e835f 0x3e405680d114ae 0xb3415781af01f6 0x1ddc38e802311e2)))) (q (q (q (w 0x1e1c38480370862 0x1b7434a81830eea 0x1b7c2f986d510f2 0x124054401f8af6) (w 0x18c55085b10c2e 0x1dc4480801f05e6 0x191c011877d0efe 0x1a5436986a70dbe)) (q (w 0xb342bd86dd125e 0xcc07e8bbc803f 0xa54529827d01a2 0x258420287751496) (w 0x191c011877f0ee2 0x1ddc384871d0dbe 0xd742308b6b006e 0x1b7434a801f08c6))) (q (q (w 0xce03180670af6 0x2b41cf8a570ee9 0xcc17980fb055e 0x1ddc00f846107fe) (w 0x1b7c2f982cd006e 0x15ec36e8695125e 0x192c52a82be803f 0x100c17f86230ba2)) (q (w 0xc72019c4611552 0x17243d586b714aa 0x29ac0a688a10c42 0x254019845d0b06) (w 0x19c41b4835d0052 0xbcc17a80fb01f2 0x20d436f85f30c8e 0x24bc36986a70daa))))) (q (q (q (q (w 0x1242bd86dd0d2a 0xce20b801e8053 0x1eac35b8c0109fd 0xd8c45086210c26) (w 0x160c535814d06ba 0x191c01982d508ca 0x1a9c36a88350dbe 0x15ec36e86950da6)) (q (w 0x7c01480630092 0x1dfc16680230efa 0x1a5400f892d0ee2 0x2fa00fc57b0dba) (w 0x115c5f4402386ee 0xce11180268053 0x1262c08403106d 0x2562908a2d0a85))) (q (q (w 0x2a640980bd0fa1 0x24da05fc0b909cd 0x46a0a6c6790de2 0x60e20e814d0c02) (w 0x9a0acc159004d 0x208c01341af8482 0x73611f80268377 0x9a0f9c245004d)) (q (w 0x32c01340c98192 0x57e0af80268197 0x9a111c259004d 0x8ac13c421f843e) (w 0x90613a8026847f 0x9a0b0c161004d 0x8ac12d416582ca 0x8ee11d8026848b)))) (q (q (q (w 0x9a12cc277004d 0x2564013425b9282 0x9ce4c7802684cf 0x9a13ac8fd004d) (w 0x7ac0134277851e 0x9e6244802683d7 0x9a147c889004d 0x2854013429f957e)) (q (w 0xafe4dc80268567 0x2e12166c903004d 0x27ac01342d58456 0xb96371802685c3) (w 0x9a176cbff004d 0x8ac37442f18e86 0xbe6115842485e7 0x20f217ec8ef004d))) (q (q (w 0x8ac27b43058456 0xc5e45280268627 0x2cca18dc22b12e1 0x98c013431d8456) (w 0x2e005802684c7 0x5a2123c247004d 0x26401341698456 0x8ae11582bc8133)) (q (w 0x9c2013c185004d 0x15fc2da88250686 0x39406f868a830b 0xaf6034897881bf) (w 0xa1e2208447050d 0xc9e05e80010e49 0xca63eb80010fbd 0xb8e1ee839105c5)))))))) (q (q (q (q (q (w 0x1cd2195c0af1085 0x20cc06881a1133a 0x20d40e2432f9092 0x243c39a41c5915e) (w 0xcce2bf8b988663 0x1fa20d4c1bd0351 0x1f643fa87370246 0x2c8c45e830e866f)) (q (w 0xcee1c883dd036a 0x8de4578879046d 0x71a1a2c3951529 0x3c20e3c30106e6) (w 0x59425440f1823e 0x94119411f8a12 0x962fd88af022e 0x271c46d88bb0e79))) (q (q (w 0x20d42bf87710efe 0xa0414185770daa 0x1b7c3238443052a 0x44a08bc0370aee) (w 0x191c14a86d5106a 0x54c0ab85770dbe 0x1b7c2f987710efe 0x15dc369883303fe)) (q (w 0x7540d64037806e 0x1c0414d8a6b01f2 0x2bc1d883ff0b06 0x17cc32387710efe) (w 0x15ec36a88350dbe 0xe4405686d90f0e 0x17cc06880f507ba 0x44e4ea857b0dbe)))) (q (q (q (w 0x44c22888850e39 0x44e2bd86df0c8e 0x44c3bb8117006d 0x15fc4248210806f) (w 0xdc44d87788227 0xa622a8028822f 0x1a5401a83391259 0x2cec36f86dd0c8e)) (q (w 0x105c2cb85810aee 0x234401b87790ee2 0x2e405a810c806b 0xdc3bc81170ee2) (w 0x7c218880282cb 0x6b63f7889f0e3a 0x200c07984310779 0x17cc34a871d01f2))) (q (q (w 0x7c36f86dd024e 0x7fe3b8877f0af6 0x3bc003804b03f5 0x2b405b80af03fe) (w 0x3f44af86dd125e 0x1c7408b87770722 0xdc3bc857b024e 0x12e01a87870ee2)) (q (w 0x6c42c581b9036d 0x5f413a82950b4e 0x1ec317866300be 0xdec285809306ba) (w 0x10c4014800708c6 0x184033895b00c6 0x240440180e914a6 0x258c4af804b01f6))))) (q (q (q (w 0x17cc34a871d01fa 0x1b7c36e81270c8e 0x6b43c1857b003e 0x1dc439d877f02ca) (w 0x1e1c08b87770722 0x7e01b8779006a 0x176c06686f11255 0x7c3c240298afe)) (q (w 0x2dc4296821e803f 0x156c13e804d14ee 0x4440b581d90e3a 0x293c319899f0b72) (w 0x1a9c42484010d8e 0x1b7c36986db0bb6 0xd628e877f0aea 0x80411681c10a81))) (q (q (w 0x1ddc01a8784806f 0xd600f87750002 0x79a025c04d16e1 0x7c053404d9172) (w 0x1dd44d987868127 0x29e02686eb003e 0x1dd4026869112c1 0x2bec2a840b7803e)) (q (w 0x95c1ed805d0692 0x9f428d845101d2 0x22142db85b30e3a 0x2b845bd85670afa) (w 0x141405b87790b76 0x190c37c8093014e 0xd43c184ab009a 0x6b)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,712789),(3,25994340227052891329839108),(5,15504023604),(7,119860593524869),(8,8486502191235264528531),(10,119860593524871),(12,119860593524883),(13,657604719426961424),(15,1745064),(17,9335137992517187469517),(18,1878030183416627205),(19,529902719899391984968597028916),(20,93394131760215769280602178),(21,7708187255893969360901993266790466),(22,71335183677961896652873934),(24,14363033720),(25,12013690932),(26,1031445272222031966),(27,111232539107862523746336813),(28,37783396479484438648471614),(31,62129319952471),(33,13209129821303330324487),(34,117661972627577),(36,68725987065947),(37,3911029531088892821543),(44,229254550478933),(45,67102725648525156399825031),(47,59847953106111429574983815),(55,7139717697535322645810782765695020),(58,703235174978985092916390821906),(59,1207024624592855044),(61,71334740884036637108084869),(65,1711436586065436741),(66,14362673237),(74,14094969864054763028527),(76,9298118361792853803060),(77,881516076996489590781547921460),(78,9445872500154771898583),(79,68727597678623),(80,139103590449315),(81,131957436039359),(82,4169428086951623835679),(83,2064552),(84,558512881428783188),(85,1139536064412590180),(88,93090977756407904183091206),(89,1824004582758588422),(90,6509994015),(94,139102516093015),(95,175942530408493),(98,8120885333),(100,117107988783156),(101,117107988668468),(103,1777731),(105,5679337159514505195038023216259076),(107,558512880086581315),(111,963857741566214230),(112,954846144130785364),(120,10330460425098115579912),(121,218257487446025),(123,596757225156261413453569450134),(127,563017030879060050),(131,9298010288047858606227),(132,96718235010765885526343746),(133,1860180166660776015),(134,4464499411693106085908),(135,4605550354733372429246883586282656626857328684),(136,14094924823110016024646),(137,309073252400957730502927712859185836304527999608668204),(138,12544348973407935283220),(143,8892375604548789968948),(145,123709488275615),(149,105016045478050),(150,68727597834341),(151,15237474529527617568777),(152,8301967182756440096913),(158,6247244621162274576897000062631940),(159,436899747228794902),(160,1071984270167023791),(161,53332153065494),(162,124830114099726113311481878),(166,1945623764675502100),(168,1080932088410931287),(169,6308945927),(170,104465953792135),(171,1824111785142272006),(172,95119098552372),(173,472950223541155074972583215240),(175,92919806599220),(176,125905424130100),(179,208915598663771),(180,2687555616513178455739273195542434187689869365),(182,161631296610310),(183,86869472436311),(189,14020912673427523215380),(191,8389320735),(192,193520556744781),(193,68725181153292),(194,63473172362402495258932434535149191198),(195,633898146602546530434740592702),(196,1139537163924217958),(206,2621631),(208,87421308928120),(209,876630),(210,127558852722851),(211,1769972931565568044),(212,1603336999258169389),(213,29059498037),(215,828760198978109492),(216,222108462866476),(217,207266331369573),(218,1139534415213011140),(219,102266259734690),(221,104465953898548),(223,4169459615997507649616),(225,210015110176847),(226,1878069771338424340),(227,68009715026025071334457476),(228,125358352932996),(230,846777896961998900),(231,131957302001805),(239,116559507857461),(240,1657386792662171693),(241,9335074942122001604804),(243,3080360),(244,1040457422232420477),(245,101166815035444),(246,8191183127276483240086),(247,131403989008559),(249,846777896022474804),(250,6247675436386975157469714386894868),(251,33853833920188962826453008),(257,62129319895057),(259,886432171481282706973655941223),(261,72845455265533977341075592),(264,20741886032354194630731101682668320486989285861205255009976364),(266,487338849928801524487330248098301910466564),(270,1878056575655247892),(271,1466420),(272,1044962122311327879),(273,12416524340),(276,1860048775423770686),(277,5132024103121443089840327202209845),(280,169328750534676),(282,193520556818511),(283,1878051627853062164),(284,25234997372),(285,103914923008052),(286,1860087808086777943),(287,103916332482613),(288,139100906020916),(289,102762605791365006471888902),(290,12416516149),(291,101166211055668),(292,8389378110),(293,62871706672328035255042184),(300,139100905906228),(301,103366442385460),(303,14563614787),(305,8449568153646620778548),(307,828760199582089268),(309,563012082606972981),(310,208915598712909),(311,124258908332187),(312,2150173131189928875084353894891550),(313,9298019301845458124852),(314,1139514621251829812),(315,101165137297460),(316,92918665748532),(317,116559507660869),(319,21475319839),(323,517249969199435361293535723282381404626975),(325,105014904504479),(327,1026939476591665204),(328,15237839329344845758551),(329,210028196741167),(332,1612464595372122159),(334,80273342496835),(335,125356741525556),(337,32040113316021723254112265),(339,887298196832829572),(340,896305396087570564),(341,950348591616016516),(342,124804368744580),(345,959348643239321652),(347,153933171556359),(348,210564866252901),(349,238047824478228),(350,18790916113),(351,959351393092788276),(353,1008922872884494423),(354,68727060881439),(355,8560329707621182726294),(356,116561924366468),(357,125358017388676),(358,101166076821556),(362,12685008949),(363,9224362949183750496415),(365,1860047126156468231),(366,99143944944950097314693188),(368,76473819184907197804101684),(369,69219305198682468769243342),(370,127004935634996),(371,846777896961876020),(372,126457663250566),(374,125906699231284),(376,9335137994716478775348),(377,76473450461726243992961077),(379,66526292500501),(380,77380587498733946981761077),(381,1085494519158989007),(382,77380587498725151291490356),(383,15053020595190753755202),(385,923326993851793540),(386,83023128199221),(387,277318517883936931955645480969),(388,932334193106534532),(390,986377388634980484),(391,1031444175731146949),(393,9335065929424986849333),(395,959370087072161844),(397,68916741670855884969902133),(398,10000326709),(399,1279072876876046356),(401,1391667815899611156),(402,131951194325124),(403,1139497575264215070),(404,1035945576267448422),(405,6308945939),(407,1860069668091265111),(408,711634718130872340),(409,7748189984737403504464144032432159),(411,9297717512285738139678),(413,9335083949321189236886),(414,2150170653798176453410861072367660),(415,210015110160455),(416,1139534415615606904),(418,8412688192238989238404),(419,128452427041132916653998094),(420,126457864577158),(421,871612556682229075378531115028),(423,9335178533711067709628),(432,968378385838784671),(439,2271892347914856037619194541916176),(470,193520556744735),(477,80273342496881),(478,14611406631727425896514),(480,945889561695021247652740915262),(500,25636487227),(502,1531276106215890964),(508,13221855373),(510,8191322758108935037013),(512,1860048775423967270),(550,1013432525396369528),(556,193520556802127),(564,277331515939669825596911108140),(565,222122824573034),(574,92368641400852),(576,1044962122512343215),(577,8855482117502895767718),(582,15436906723),(587,1603338098971279396),(598,196819762864198),(619,8855509139100794634438),(620,193522436022369),(624,139102583545977),(627,1441321209106374676),(628,76472970819351584565772492),(631,279807395833728110513388732462),(634,309519165997544756919495245870),(638,13429788193594314358860),(640,13429788193594314162220),(651,1603340847884836949),(659,118209849376915),(665,131407076245678),(716,1481746407194722384),(724,1315106069726666765),(725,981902380739707084),(727,180326685523973),(728,21475745887),(739,1328715826131517446),(742,1751958533056086060),(743,1823994134176776196),(746,1878069770264682516),(747,1013429776952729720),(748,68725651447861),(749,3547445),(750,15386444595802755612725),(752,3318029),(753,3252503),(754,307042076661112988414421516332),(755,10293760624173689438274),(758,3449113),(760,3514649),(761,3547417),(762,51681207689236),(764,3318043),(766,77379554490089513927573649),(767,3514653),(768,3547421),(769,46733405364274),(770,3547423),(772,3252517),(773,4169459609949992255536),(775,3350821),(780,1787960941393371154),(781,945823066051981443245023969324),(782,1783483730447679532),(783,1819512527466643500),(785,14352044320389790793794),(786,9445872513899069874364),(789,14499618272979467206722),(790,14794766178158820032578),(791,14942340130748496445506),(794,8744698052668633661508),(798,13909408048608216727629),(803,3547457),(809,67101729398244386517729422),(810,3481929),(813,2535563671855633374902139767603244),(814,14610298737421724516418),(815,4169428086951623770150),(816,80273342496875),(818,1026900988382969956),(819,954843394345042004),(821,1134987379439861884),(823,1139543212379906212),(827,180326282944580),(830,51682885410847),(831,3449175),(833,3514711),(835,12876304794493026664514),(837,963850593599782998),(839,563012082741321815),(841,56630687735830),(842,3514721),(843,1035908187637710950),(845,1008886589873487968),(847,1878069770868924493),(848,3481957),(851,3383655),(853,1044961022799544429),(854,3481959),(862,1139534415213011077),(863,115456917283210310982418476),(865,4612194981816908390485),(867,3481969),(869,9194422292),(870,14094852772111974023247),(871,991280),(872,119860593524856),(875,508963388580560927),(880,423386197285584916),(887,1927609366165757972),(889,1860038328989499414),(890,563016480049242132),(896,991294),(900,991263),(901,180326148710470),(902,129757943210147),(903,8389599340),(904,13209345994085242626116),(913,711649014467035166),(920,1612356293946564646),(928,10134429716),(930,9335137996365679403184),(932,436900845599203336),(936,8120336392),(937,1531274456545263635),(939,8377521586991468114625649923776582),(940,8120885279),(943,32040113316021723254480940),(944,107602515472442520020607012),(945,9664659465),(960,1720513058714075230),(972,1612345298024652847),(977,68727060791341),(979,77380144799411771899838671),(983,71637267518373420260819076),(986,14429741119),(987,66526292205588),(988,1720437186975424543),(989,414377899525849108),(991,414377899525832712),(993,80273342496888),(995,1878047778421514260),(1001,76473450434700800018342033),(1019,21475762193),(1025,999917328870719647),(1030,1842020080779714564),(1032,138001461330070),(1034,67076048437279),(1038,1540287703718486098),(1039,12618036870511105556559),(1040,436900846270316552),(1043,81923415244853),(1045,66527366488151),(1046,3416421),(1047,227054989860886),(1048,169330495365170),(1049,3383639),(1050,3416445),(1052,1071984270166614182),(1053,1720442135448969278),(1055,1612350795918622807),(1056,1842034377115516977),(1060,3383679),(1063,153937332322312),(1064,20669964338),(1065,20670210101),(1066,14631198875),(1067,139103723774005),(1069,1612349146651205702),(1071,2629753),(1074,414360306131877908),(1075,436896997979709462),(1077,8389402718),(1079,4501514517374382620752),(1080,8188051518),(1081,4612235508163019046932),(1084,3416405),(1086,9335137996365948010692),(1087,2629941),(1088,210015110414430),(1089,3449173),(1090,2621471),(1093,563016480653582421),(1095,25502392427),(1096,210015110414398),(1097,15238055567002373464151),(1100,8120680496),(1102,9445872508951536042172),(1104,262470492037476332793191841836),(1105,968375086901174407),(1107,1531292599561445461),(1111,3416373),(1112,2793781),(1115,3514709),(1117,8121065517),(1118,1013430327178879126),(1120,116010826121366),(1121,210013029646387),(1122,9335052421375286984858),(1124,222655533981702),(1127,12349366422),(1129,8389599329),(1130,176475173437460),(1132,25502392412),(1133,25502392428),(1134,25503309949),(1135,3375166),(1136,8389361726),(1144,15436669071),(1145,2695489),(1146,66498853138076352968785928),(1147,169336803598356),(1148,1153060608063275196),(1149,1720442135448633391),(1151,563017030140919888),(1152,23623114829),(1154,9335097462319832735908),(1155,1139534964633067667),(1158,68725315903508),(1159,51680603529236),(1161,124259512541371),(1163,208915598770268),(1165,762603104460553606615871422470),(1166,13209192871697911955462),(1167,222122824515628),(1169,34088417640468),(1170,871606505891918479413368946754),(1171,68727664902206),(1172,68727664902192),(1173,1711436586065731629),(1174,193522435891294),(1175,3514697),(1176,186923755470933),(1182,871606505891918479414442704962),(1187,202317723697199),(1188,13578406981846893895725),(1189,208915598639187),(1194,102770058244436240212721684),(1195,66525822763076),(1201,23623114843),(1202,1531277205324840980),(1204,8389361695),(1206,27985420380),(1213,226506979418206),(1214,1040450275608535175),(1216,1657386792662171745),(1218,175929444253713),(1220,137454121820307),(1221,68725987049559),(1222,8389402711),(1226,1842008535035191302),(1228,1477242804882251784),(1232,14832083065),(1237,118207634505848),(1238,109413756452999),(1240,33551491928950896100589612),(1243,6788946816809346777175),(1247,1711436586065731685),(1250,1040432680939151519),(1252,8389599324),(1253,15238397770200477524021),(1255,8389599317),(1257,68727597678654),(1259,116561924366501),(1260,105009669120020),(1262,1139534415213011092),(1263,8560320698771720708229),(1266,1612349146651090982),(1270,1540287703718486038),(1272,3375225),(1274,508967237542461488),(1275,1612345298226036774),(1277,7583465489),(1278,8389320789),(1279,1616859344019447902),(1282,8120565791),(1284,1135032458745126981),(1285,1720443782971244575),(1287,53332622876734),(1291,1004420928095117432),(1293,1612350795918647366),(1294,79172891189268),(1296,1126026365982359730),(1297,25503432811),(1301,968361341193584760),(1302,210014908588079),(1306,307042983687519092713074475052),(1311,1603350193599430733),(1312,1612345298024915023),(1314,8120352776),(1315,1603340847884836932),(1319,25636356155),(1320,13135667103081949831245),(1321,8120352788),(1323,990910129817288852),(1325,1711436586065633325),(1326,2621499),(1327,108312969494662),(1331,193520556802079),(1332,66526963793951),(1335,8120565807),(1339,968378385436033183),(1340,210014103388219),(1341,1085495069049110703),(1343,8191327264458146873464),(1344,3137598),(1345,1387164214124453908),(1346,4160929812),(1347,1139540462862303419),(1348,118207634407454),(1353,138546518958173),(1356,4160913416),(1358,1720443784716410974),(1360,14942340134597927993410),(1361,14610298741271156064322),(1362,1564793),(1363,231448674205704),(1364,1585335794821480533),(1377,130307430326404),(1379,13209454080476299665487),(1381,1612345298024800335),(1384,107605171299158485925003268),(1390,193520556818449),(1391,101166210342935),(1393,9445872513900143747292),(1396,69521204589670402033369222),(1400,972895731307823254),(1401,1720437186371412047),(1402,307042983687519092713074475045),(1409,68727597809726),(1410,68727597457458),(1411,990910679573217413),(1421,563016481458937918),(1423,1612349146651181143),(1424,186922681524277),(1429,8523395679382683246727),(1430,9335137996365948010660),(1434,18790662161),(1437,66526963794000),(1438,8191322758109539254407),(1443,1657386790648406055),(1445,495449291633590334),(1448,61147003104704680988997221355635703874),(1450,9335137994716412084412),(1452,9335065929974743187652),(1455,188023401308247),(1457,262472003526792244406432153644),(1458,169330495414325),(1459,77380587633869427217891501),(1462,596758434119235748101247860910),(1464,3910970977696532979718),(1465,1657386792662081584),(1468,122060287959187),(1480,18790645777),(1481,153937332576273),(1482,1720443784716410942),(1485,1477237308465479748),(1486,15089733919010300411908),(1492,703230943148113448179857489924),(1496,1860043277261791294),(1503,229253879201845),(1505,62129319977047),(1512,3221389320),(1513,1531279404348096532),(1514,229254953082933),(1517,855785095411523719),(1519,1035947774888738918),(1524,119860593524904),(1525,13577312605486631723077),(1528,9335137996365947764900),(1545,1008893737839919200)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2695113 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x230c38e827d06c1 0x914117890f042e 0x176c022800b0182 0x15cc36988490dbe) (w 0x1df43c2801f0eea 0x7c0f44035806a 0x2dcc27e40458f0e 0x188c2f286b1037a)) (q (w 0x128c01d82c90622 0x13624784eb0942 0x24bc25583b905b9 0x18ac32782af0dba) (w 0x19bc01d82c90622 0x26043c185050942 0x1dc42c88435009a 0x15dc36d86c70efe))) (q (q (w 0x1142458785003e 0x5a202ec0350876 0x16d40d8800b0372 0x17422e83a10ab2) (w 0xabc16483111542 0x141433784a10076 0x26043c182fb0a56 0x21e442486c7009a)) (q (w 0x10ec36a86d30db6 0x1cec3bf8577086a 0x1dd43c280350ee2 0x11428d8591003e) (w 0x31c005403b8916 0x128415784110752 0x15dc36a88790916 0x13600f87750f0a)))) (q (q (q (w 0x162416b8141036d 0x134288850f17d2 0x12fc16f843d0e3a 0xd439d80450076) (w 0x244c5f4403b8916 0x1cec288850f036e 0x1c3c3c340458916 0xb7c3c28141008a)) (q (w 0x116275848b097e 0x1b542ed887912a9 0x2c2b980c10dbe 0x128425182af029e) (w 0x7c3ba8785008a 0x7c0ef40458916 0x1761798b54809b 0x128c157814f12a9))) (q (q (w 0x9c2049c0c10942 0xce41b2801d01a6 0x13ac287853f0456 0x1dfc06083ed0126) (w 0x176c2f987870ee2 0x1b1c36a88790dbe 0x7c3ba85770db6 0x1343c3805d0f06)) (q (w 0x1e1424583b9006a 0x11428d803b0ef2 0x23dc129401d8016 0x2c36f85db0976) (w 0x15bc55282508077 0x10c4060803b07b6 0x742bd80350016 0x1d0400f87750f0a))))) (q (q (q (q (w 0x7c3ba82450182 0x2d4200ec00b0f0a 0x1b1c4c084f50302 0x15dc36e86db0d2a) (w 0xda421a843b0f0a 0x147400f87750ee2 0x6f40d3403b8efa 0xd9434485430a7e)) (q (w 0x1dfc38482710892 0x1b1c28e83b90ee2 0x1b52022c5730db6 0x1e142b9803500b2) (w 0x114026c01f0eea 0x1e1424780350076 0x14fa01dc01d0efa 0xd7c15784850d56))) (q (q (w 0x1b1c01d86771482 0x1b7436d86a7125e 0x1e1426a85730da6 0x1df428e8535006a) (w 0x2a0453c403b803a 0x116140877d0a3a 0x147414181fd13e9 0x2545a3873080b3)) (q (w 0x16602c877c80bb 0x2124353851d00b9 0x17636d86c70da6 0xce41b2804d04e1) (w 0x1dfc3c2857300ba 0x1643be83b90ee2 0xd400e80450076 0x17943638946809b)))) (q (q (q (w 0x1e142b98b030db6 0x1df428e877106ca 0xa2422384410336 0x74022803b009a) (w 0x79a026c48f006a 0x11401d804d00ba 0x81a01dc01d0efa 0x191c14a827d07c6)) (q (w 0x15cc36986a70dbe 0x116c00f877d0f0a 0x191c21885b10e3a 0x10f43c285730dbe) (w 0x11f200ec01d006a 0x2ec442871d0fa6 0xd4218801d0ef2 0x1e142b986df0c8e))) (q (q (w 0x7c3ba803b0f06 0x74c398401d814e 0x740424035945a 0x268400ec01f0eea) (w 0x104121403b8f0a 0x21e405d80f501f6 0x15dc36f86d50be6 0xcd400f87750efe)) (q (w 0x1e1c215842317d2 0x741ff87850076 0x247c0cf80748077 0xac4316862f0bee) (w 0x25941d48389070e 0x180432387710efe 0x116436a88790dbe 0x1a5400e83ff14ce)))))) (q (q (q (q (q (w 0xec3bc85770dba 0x2ec00f87750f0a 0x246a00ec01f0eea 0xee38086cf03aa) (w 0x11619f81c312ad 0x21e44168bbf0135 0x15ec36f86d50be6 0x743bd877104f6)) (q (w 0x763c2801f0eea 0x1f9a00fc4530bf9 0x106c10a404d93da 0x3ec4988bd300ce) (w 0x17cc353892f116e 0x121c352869d0d46 0x154202cc0bb056a 0x27fc50d405d8a16))) (q (q (w 0x2160ad824e80eb 0xaa049c2ed0039 0x1b5441a86df0c8e 0x72015c6dd0d2a) (w 0x58400e40958332 0x2de0ca801c814f 0xa5405f81d50279 0x1b7c02086470bb6)) (q (w 0x15dc3a88a530d9e 0x5c404240c78172 0x9e4173802f04ea 0x2160af8223043e) (w 0x72066c0e90375 0x241c0db40d38446 0x96c1768159091a 0xe640f582e504ea)))) (q (q (q (w 0x228c042872301c6 0xc9c393801d0446 0x87c39b871b0e6a 0x3be267887c810b) (w 0x20d415388dd0e19 0x19ac3e185790daa 0x297c1568325165a 0x45e267801c81fb)) (q (w 0x1f0a07ec32501fa 0x49e15387b50e02 0x44a0a0c0bd0ed1 0x2124527810f05a6) (w 0x43c52e8b62821f 0x15fc52d870f0526 0x1b5441a86df0c8e 0x1b7449786d31092))) (q (q (w 0x19841dd87690ae6 0x19ac3328311053a 0x49c34582c10282 0x3f607e82cb054e) (w 0x3f433380c50ed1 0x31615381270d16 0x1ac421a8a4f0b99 0x7207ec501146a)) (q (w 0x13ac0c3410f899a 0x6c249837d0426 0x2f4c5c885590aba 0x1ed433380bb056a) (w 0x17cc19281b50b76 0x1b5441688790dbe 0x31405086650aee 0x212445d80fc8227))))) (q (q (q (q (w 0x12ba07ec5770da6 0xbbc17584630b62 0x2b1c52880fd0926 0x133434b84870532) (w 0x6c03082130326 0xeec1928b910ea2 0x17cc3238149028e 0x1a9c36a882d0dbe)) (q (w 0x15dc36e86950da6 0x7433081130d36 0x3140508665053a 0x88c0d7401b8cd6) (w 0x52c00d80ad0172 0x6e3b4801d028e 0x19ac00d84e10ed1 0xc2405e86d08037))) (q (q (w 0x19ac00d8303061a 0xaac15483da8143 0x121c1728bde81fb 0xbbc17f860f15a2) (w 0x1184231840506ba 0x1a5448080fd0862 0x1b740688067105a 0x15ec52987510daa)) (q (w 0x198400e82f10cca 0xc34184829d055a 0xc9400d87c30606 0x19ac06281b50d36) (w 0x3e2089c0a10d16 0x10c407e80d10546 0xd8c2f9869508c2 0x15ec59d86df0dba)))) (q (q (q (w 0x1a6c3e1829d0cc2 0x28434580af036a 0x44c05683b507fe 0x31400d82ab0cd6) (w 0xc94077801c8143 0xea077c0c5055a 0x176c3a88a530082 0x3bc332857b0dbe)) (q (w 0x2e43e1829d0cc2 0x43201dc66b0142 0xa7406080a18e12 0xec33380ef8002) (w 0xc24181830d0da2 0x406b40fd8036 0x2a600080a881af 0xb5a00dc0170035))) (q (q (w 0x3a406f410d8b1a 0x44e0c4832881bf 0x4200fc137003d 0x136c23440118732) (w 0xd60eb8034824f 0xa4a012c0c30049 0xe4401340c38afe 0x10e2438042804f)) (q (w 0x720a0c20d0039 0x56400e4147841e 0x566265801c8297 0x720adc2130039) (w 0x63400e41618412 0x1b6036801c82cb 0x72035c06b0039 0x62c00e415f82be))))))) (q (q (q (q (q (q (w 0x5c60b8801c82d3 0x720b9c1730039 0x5e400e417582ea 0x5760ae801c82f3) (w 0x720b1c1630039 0x64400e417782ee 0x6060c7801c82fb 0x720c3c1970039)) (q (w 0x2ec1a5401d8326 0xaa41fe86668317 0xec184830d0b56 0x1f0c00d82ab0606) (w 0x37c0698780831b 0x10c42db82850e46 0x15dc3698849031a 0x15c42be86670002))) (q (q (w 0xaac156821f0076 0xee3e180fd0036 0x29c25240fd91a6 0x63e0bc84c2831b) (w 0x1f0a0c6c1170319 0x3f43e140ef81de 0x2e41ff85d481fb 0xf740628827076e)) (q (w 0x3f434d85790daa 0x1f0c01d80ef0cce 0x30c0fa812681df 0x8cc0e083210432) (w 0x176c0e28849045e 0x1b5436986470be6 0xa7437a85770dbe 0x1a2c01d83bb0cc2)))) (q (q (q (w 0x3be05c87c301de 0x10c4228809f0e45 0x95a04fc03b0f86 0xf6c1558149154a) (w 0x3bc10f87c3013e 0x5262bd87c2813f 0x27c15480d3119d 0x1b7c2f980f901a2)) (q (w 0x7da04fc0ef0292 0x9f406640f9945a 0x3e450288990e46 0x19842bf8a5d14b6) (w 0x634332803b0776 0x1f0c19280c5055a 0x27c03480ef01a6 0x1b5441a86df0c8e))) (q (q (w 0x27e0a486d31092 0x1b5441a81670055 0x1b7434a84650672 0x27c07e869a8057) (w 0x63c0d282a8813f 0xc94087809f055a 0xbfc4068b34819b 0x2b2c11e8b5f06de)) (q (w 0x16bc09780d305ea 0x198414e82d3147e 0x1b7c2f980ef0776 0x1a9c41986d5105a) (w 0x1a5c24386dd125e 0xec2bc86d3019a 0x19943e1809f0d16 0x31415680ef031a))))) (q (q (q (q (w 0x43c00e403b864a 0x57400e409f82f2 0x1b404840c5828e 0xaea03cc0790282) (w 0x31c3a886df0042 0x204c010c0b90aee 0x1d4c2e740c78f8a 0x45c2a740b38166)) (q (w 0x51c0b081b6819b 0x1bf4357811081df 0x1c5c3b1899881f3 0x3f447987f681fb) (w 0x1b5c39a40fd8e2e 0x9540c081a103f2 0x232088c17702aa 0x245a027c091009e))) (q (q (w 0x2f4089412f883e 0xf02089c3b910ae 0x954129827d0ada 0x20cc0bc814501a2) (w 0x5164f881419092 0x2a7431e81a3050d 0x1b5441a851d1636 0x15fc2ba86d31092)) (q (w 0x5760ad80948293 0x59e1c88ae915e1 0x61a0c6c0a70599 0x5f20c3c179021e) (w 0x5720c7c24f0256 0x1494448415d80da 0x1e6419e41918506 0x26c42da885b1102)))) (q (q (q (w 0x6a0c9c57f090e 0x2bd200dc00d0026 0x121c28b84970e22 0x6dc0a58094832b) (w 0x29ea029c17300a6 0x1d144eb4095821e 0x159407784a1165a 0x6c44e8ae304d2)) (q (w 0x6e08b85050b22 0x154a077c44f0f4d 0x1314242854d0c6a 0x5d4295809502c2) (w 0x14c0be4095821e 0x54007803a80a7 0x52c12d400f8032 0x5dc0358180802b))) (q (q (w 0x5dc07582468033 0x96400a40eb81a6 0x210417f401581a6 0x20d44a5811482e7) (w 0x60208ac40f10f2 0x2cf20bac24d0256 0x1a418340e781ce 0x24b420b802a832f)) (q (w 0xea015c6dd0d2a 0x3600b800d0026 0x4e478805b05d1 0x5e03c81290115) (w 0x28202dc30f14ad 0x176c27340a18172 0x45c5f841298c8e 0x8cc3fe82af029e)))))) (q (q (q (q (q (w 0x22bc0608bd50f8e 0xd742918b4a8183 0x15a42d341998876 0x3742f682b68337) (w 0xa54542821b0c86 0x6642f380dd9246 0x23d20ccc0b50346 0x67e38b876306d6)) (q (w 0x9440b8816916d9 0x26242fa827d1022 0xd3a0d2c227091a 0x3342b2853305aa) (w 0x17a016c117005a 0x69202fc06b02ee 0x276453b402d805a 0xec113802d02f2))) (q (q (w 0xdec0ad807b00be 0xf241e5819f0a16 0x10c450b845508ae 0xb605c80b50e6a) (w 0x9bc0db817104ad 0x6c409a81b910aa 0xee4246819904fa 0x2d439a80e90172)) (q (w 0xcd4317830b100e 0x17e006880f0f82 0x56c0a3813b0ca5 0x1414066406b801a) (w 0xba41a4835100be 0x2d439a880311e2 0x9f409d801280bf 0xb2c19681990116)))) (q (q (q (w 0x1cd43e0845b0392 0x23c440380b9016a 0x43411f85a68027 0x141402d80c50b12) (w 0x15452b8013022e 0x2418e80e702ee 0xee4478806b00be 0xe4440180e908b6)) (q (w 0x29da004c0b50e6a 0x1ec13e803b044e 0x4e0cf85f506f6 0x2a8c0d885e301b9) (w 0x1b400b40559542 0x66c3e1854b0396 0x29dc46282271072 0x4c13e86d105f2))) (q (q (w 0x143402a819f0bea 0xb7c07b81b9028e 0x2408781791656 0x2e401680e91006) (w 0xe443e0880f0772 0x2600680b50e6a 0x285c0bc850b0025 0x209c5bc81670862)) (q (w 0xec451580ad063a 0x1cd41c88009160e 0x5cc5e84009816a 0x197410d821901e6) (w 0x178404b8ba88027 0x4a423580f502ae 0x19c32385f30c02 0x118c410869900c6))))) (q (q (q (q (w 0x5e1b480b913f6 0x10ec084801311a9 0x1f0440780b9002e 0x10143eb8009102e) (w 0x2a4c1ff8411082a 0x6dc11282508013 0x8a200bc00d0516 0xa54138863f05a2)) (q (w 0x4c491402d8bea 0x156142890f088e 0x12040b189df0039 0x122c11084830f86) (w 0xcc200ec17902b2 0x16e05c843108a2 0x1fcc20e81230fad 0x3bc007405f8012))) (q (q (w 0x3e2dd8023013a 0xf5432180d1154d 0x2e402f8735110a 0xe4400487f300b6) (w 0xbfa011c41d0fae 0xa142238923173a 0x19c03187350662 0x102c20f802300be)) (q (w 0x203c00780239036 0x1fcc02d80b90f82 0x221202fc3ff0012 0x1cd440d80c10c82) (w 0x17ac5c987170fa6 0x1f5c20e881b0182 0x1fcc02d805f07ba 0x287202fc3ff0012)))) (q (q (q (w 0x2e4a035c47b0bae 0x1c5c3fb86430bda 0x3a445e806b026e 0x16c05c81230fae) (w 0x2a0c00e87fc80d7 0x23ec41d88a1100e 0x106c3018b650ab6 0x22bc5bc83130fae)) (q (w 0x19041f384471092 0xa14442890f0c7e 0x1f04407806b0e6a 0x243f9805b0172) (w 0x8c02f881707fe 0x8e05c87c1101e 0x4342d28b67047d 0x11fc1bc85d70b12))) (q (q (w 0x5a4482406b826e 0xe5c00b8a770da2 0x1e40b1856f0ad6 0x23c400887c31006) (w 0x4cc098808100fe 0xee4403802d04fa 0x4dc08e87c1101e 0x120a008c0e90fe6)) (q (w 0x5642458227058e 0x11cc0088179003a 0x1fcc07487fd00d6 0x2bcc1914011902e) (w 0x1040338677027a 0x3ec317820103fa 0x1bdc235829b01ea 0x2f5432085eb0ca2)))))))) (q (q (q (q (q (q (q (w 0x1cd200ec0b9056a 0x1c5c00e801100aa 0x106c20e89fb1036 0x8c1ee87d70812) (w 0x16c05c87c1101e 0x205c1ff80090fe6 0x12c07c400980be 0x161c27881d50802)) (q (w 0x182c5a5868d0d2a 0x1474231886f037e 0x1c5c3b187488023 0x112c22782e2803b) (w 0x1184480875e8047 0x191434c80bf052a 0x17ac2f885f3115e 0x86c04b8864805b))) (q (q (w 0x3ec0208067000e 0x2e405a802d01ea 0x1f0440780090772 0x340db40078fe6) (w 0x1560068274805b 0xa2a02fc00d05c1 0x3407b406b801a 0x1e600682fc80db)) (q (w 0x5d203dc00d0255 0x34029407f801a 0x36006818e80a7 0x277435e83050675) (w 0x4f445880b28103 0x11ac14d820103fa 0x18c03382370c82 0x8dc2f580fb012f)))) (q (q (q (w 0x203c00480810fae 0x2e440b80070f82 0x16a42bf88728103 0x7f4130861d0c12) (w 0x46408d829b052a 0x17543d185ff0c82 0x123c040881b0dde 0x2e440b880f0012)) (q (w 0xc6c02d83d48103 0x1f5c1c883dd0d7a 0x25c3df405b800e 0x203c004805b056a) (w 0x25e3fe80b90f82 0x246c39a806301e1 0x7f408c85db0246 0x17c42ff89270de2))) (q (q (w 0x1f5c2bf859b1252 0x206c13584ed0dde 0x2e404087fd012e 0x1c3e0880f0012) (w 0x17643eb4081902e 0x10a4011800e812f 0x56c38b400f87ba 0x17ac1b88b930aaa)) (q (w 0x1f5c00d80c10682 0x1c2dd8505001e 0x1cd2007c081022e 0x1c00489690246) (w 0x3c40d8097000f 0x1dc523400f8012 0x3cc04f85df100e 0x46c0ad821b029e))))) (q (q (q (q (w 0x19c03488310466 0x180435080610ec6 0x19e433a87bf0bb6 0x2e43e08931056a) (w 0x16c003881a8037 0x3c3fe801b0fae 0x1d5a003c0810012 0x26169851d0d4e)) (q (w 0xc8418a85990e15 0x1564341881e801f 0x10e416c807501f2 0x110c34384208037) (w 0xb4c01f800f07ce 0x440787c11786 0x215c403851d0fce 0x3e00387e71036))) (q (q (w 0x4e05c801310a1 0x18bc009887f08d5 0x1f0420f840b0027 0x8e40b800f101e) (w 0xefc02385610161 0xb3c1af8347078a 0x26fc00387e70f82 0x1bec41a867f1256)) (q (w 0xa444086f70df2 0x15fc011851f0886 0x205c40787c1001e 0x4a007c0070fce) (w 0x201c40b803f0886 0x1c3f3881b10ae 0x2e6a009c7c1101e 0x1a9c49786c117d6)))) (q (q (q (w 0x171a011c3650d5e 0x35431c816d0be2 0x2e4349822f01b6 0xa600387e70f82) (w 0xa405c82831245 0x1c3f38857100e 0x8c25a84af0abe 0x201c169851d0026)) (q (w 0x1f9c40b881b10ae 0x10fc01f4013800e 0x206c42b88070026 0x4e00387e7102e) (w 0x1bc4011c1790355 0xdc5b8402991b2 0xfa416d89e50abe 0xa4403851d107e))) (q (q (w 0x1a9c2ed8817101e 0x212406186ed0d8e 0x236437886470dca 0x1c3f38013001e) (w 0xbfc4ca86e0801f 0x272a009c1530286 0xa62f585e9115e 0x1a3409481b11761)) (q (w 0x55c07983bd0d32 0x2e421c802901f6 0x1f0434980d501b6 0x1fcc00387e7101e) (w 0x6e40374029900e 0x224c068868d00da 0x12420981790026 0x262c12482830502)))))) (q (q (q (q (q (w 0x43c40787c10872 0x1f9c42b881b001e 0x5fc39a4013800e 0x215c40d8013006f) (w 0x1fcc00387e70052 0x173c08280248027 0x6c421f82810bf2 0x17c44578645017e)) (q (w 0x2a6406d80d50bd6 0x1f0405c8693057a 0x1f9c42b8807101e 0x1f4c38b8763023a) (w 0x1c01884290862 0x206c0b7800f0026 0x17a2012c0070fce 0x1132014c5eb0bba))) (q (q (w 0x1f4c105853300ba 0x4dc1be801f02b6 0xaf407d871700c2 0xc421480b90052) (w 0xb4c00780130b76 0x1f9c40d8857100e 0x1cd200fc025000e 0x1c3f3801f0cfa)) (q (w 0xa407d401f804a 0x9600387e70172 0x236406180bf0cb5 0x212441a843f0886) (w 0x8c42f886450bd2 0x1f042f588af0172 0x7c00387e7101e 0x1bbc2ff811a8053)))) (q (q (q (w 0x10fc221865d083e 0x56c079809100e2 0x354030813706fa 0xaf407a80fb0e2e) (w 0x3c40787c10052 0x1c3f380b90026 0x1c3f38037003e 0x6e435f4029803e)) (q (w 0x43c0bc82cf00da 0x20742ad8807004a 0x20cc424885310a2 0x3442f585e9115e) (w 0x19f437080fb0e6a 0x3c29a87e70172 0x332012c029000e 0x220427587fd0a36))) (q (q (w 0x1bc437f859514b6 0x21c42e781b10252 0x203c3e080b90656 0xdf403380630052) (w 0x3c3b1815b0026 0x15fc00387e7004a 0x1942e74007803e 0x2b8c2b28b2c801f)) (q (w 0x7e1a2803a8027 0x1a012c1891011 0x19c09e40218042 0x176c2f980fb00c6) (w 0x12bc02584b08053 0x11e08980c6806f 0x1b7a024c2f7000d 0x5e4003857b0356))))) (q (q (q (q (w 0x1c3d880a080b7 0x11e003804700b6 0x1b5441a888f0041 0x1ec202dc0070aee) (w 0x15dc36f805b0046 0x29ba011c047000e 0xa201ac007006a 0xd436f81290346)) (q (w 0x15cc36986a71092 0x10c45274029800e 0x12cc1c883d516e2 0x33c59087a50f42) (w 0xd401482a1054a 0x1d4409480d100c6 0x21e436f85f301ea 0x21240d186a70daa))) (q (q (w 0x8c00385730da6 0x12b401040298172 0x15cc36986a705a6 0x5ec5b84021800e) (w 0x2c7c259823103ba 0xc15280d70092 0xa416984ad0042 0x1b5441a86df0bb6)) (q (w 0x8c2b986d30d4e 0x8d43174003800e 0x1e48089631542 0x15fc4248b630421) (w 0x272406182810642 0x86424803911b6 0x17cc07a80410ea1 0x29da011c57b0dbe)))) (q (q (q (w 0x354007402980d6 0x3e07a80fb0046 0x8e04184f9148d 0xd62218af30d99) (w 0x15da020c41f063d 0x5dc56f40478056 0x2b404c829514a6 0x1b7c32380d3031a)) (q (w 0xea024c0030af6 0x3ac0c682630192 0x16e001821f01a6 0x5c43808adf14a5) (w 0x24c0c68055015a 0x126001804901a6 0x1f0a02ec00b100d 0x904064816100a6))) (q (q (w 0x63408b826300aa 0x205c10f80d30126 0x17400180a71786 0x45c00940538006) (w 0x4e00180a70b76 0x98c02a81a103d9 0x87c0698093026e 0x1c5c21884450e6a)) (q (w 0x205c4038203007e 0x2c00184290026 0x16c3f380530fe6 0x4e00180491036) (w 0xc01980c9035d 0xfe279812e8067 0x12620f88bb024d 0x5f405b807b02a9))))))) (q (q (q (q (q (q (w 0x14e001817701a6 0x2e54393827d17b5 0x1f9426c87a50292 0x1a5436988490fbe) (w 0x45c00585770dba 0xec0bb809300a6 0x87c13180a70066 0xc00980d300b6)) (q (w 0x394552825480bb 0x1963db873300c7 0x1edc00480630e59 0x634056805d00ca) (w 0x2c0bb85770da6 0xec02981170026 0x87c06982630066 0x2600180a70126))) (q (q (w 0x3f4088807b0031 0xb4c0298117102e 0xcc13187e70f86 0x29c069805b0126) (w 0x240058807043e 0x2a1c01640098006 0x6631482048027 0x6ea019c003035d)) (q (w 0xc0e640538006 0x17600181f280b7 0x32a031c0030191 0xc10f40658006) (w 0x1a6001823a80cf 0x99a036c00304b5 0xc139406f8006 0x156001805480e3)))) (q (q (q (w 0x186203ac00303d5 0xc14740778006 0x20e001829e8103 0xaca048c00305cd) (w 0xc15f40978006 0x17e001805e8133 0x1e204ec00304ed 0xc18b40798006)) (q (w 0x2e001800a813f 0x9a050c003048d 0xc08f40278006 0x29e00180a68163) (w 0x57a042c0030109 0xc06940b38006 0x2de001814a816b 0x24a04dc0030135))) (q (q (w 0xc0c640938006 0x5600180148173 0x32001c00301d5 0x206c08b805502e2) (w 0x2d40538067102e 0x67412840bf8126 0x1b7c06886470183 0x19c062c57714a6)) (q (w 0x31e05a80b9015a 0x31c3eb40bf817e 0x2fc4e780c98012 0xccc03987168197) (w 0x26ac39a815d050a 0x974132825101d2 0xabc02080b1005a 0x1bdc30088830752))))) (q (q (q (q (w 0x25b40c1814d0dd6 0x1f0405c80ad11b2 0x5c420e800b100e 0x2d40538117001a) (w 0x2fc40b809300ce 0x1f9a006c0cb0192 0x2d405c80ad121a 0x324065800d017e)) (q (w 0x26ac017807e801b 0x1540b88075049e 0x29c03380c71036 0xb605a80b90126) (w 0xbe12882851511 0x1d412780e100fd 0x29c033800902e2 0x10605a80b90126))) (q (q (w 0xb1413e83610e49 0x10402a87d91636 0x19c00487cf0fae 0x3404980b50016) (w 0xbe13e802e8013 0x23643728849172a 0x31c403841d00ce 0x2d40058009005a)) (q (w 0x40644009801a 0x2606380090fce 0x2e15082a50965 0x1600280771609) (w 0x3604f80910075 0xb638480470109 0xc1ff80970761 0xb4390825f14d2)))) (q (q (q (w 0x1c24392402d8722 0x19401d402d805a 0xc04e804180c6 0x1f62023c0e9016a) (w 0x1d400b80150056 0x11c3d08577016a 0xca00bc02d01d2 0x272016c0650166)) (q (w 0xb44d5803b00c6 0x5c3eb80b50006 0x154006401780ce 0x1ac12a817102ee) (w 0x3605a8067002a 0x37c006802b0fd1 0xb438485770e4e 0x1f243d287e7016a))) (q (q (w 0x27200bc067002e 0xb401d806301c6 0xae03380b50006 0x5e00b87cb0fb6) (w 0x21e4453869f0309 0x18e34a818a808f 0x1a5455483ad0109 0x1caa039c5770dba)) (q (w 0x1cc21e80851116 0x3a406040738012 0x2d436f864700e6 0x1ce00b80670aee) (w 0x1fb44fb82eb0135 0x344050816b02f2 0x2d405d8a5301f6 0x1b7c2f987a90fd6)))))) (q (q (q (q (q (w 0x1a9c36a882d10f2 0x1cc00485770da6 0x19c0174073802e 0x2a840438018805f) (w 0x1bdc18c82970322 0x4540c188ff0c82 0x201c40d86c30afe 0x1ac0bc81b9002a)) (q (w 0x1cd407482510142 0x10440178a0f087a 0x1ff43f980b50176 0x19c0d180730f82) (w 0x18a00cc009002e 0x1b5436e85f310f2 0x1f843ed85770dbe 0x5c00c87e70fba))) (q (q (w 0x2cc02e40178012 0x6604f803b00ca 0x17635386550329 0x18e12981770081) (w 0x2d40b8828d04a9 0x2d40bb8bda80cb 0x20ac0a2802480e7 0x1de21c83b9016a)) (q (w 0xfe400e815b009d 0x2041d782d30076 0xc401688c107c2 0x2d400a80670772) (w 0x15400c401d8012 0x13e05a817102ee 0x4fc1ad83ff0039 0x4e413e80d910ce)))) (q (q (q (w 0x10e400682550e6a 0xee4018804f016a 0xf448e401d802e 0x1a0407686170d5a) (w 0x13404082d3000e 0xcbc0d0868d07c2 0x10e4243801d01a2 0xb43fe880f0f82)) (q (w 0xee401880b500ce 0x23a003c009002e 0x1c5c02b805102b6 0xf840408add01da) (w 0x1a3409c846306b6 0x93c0a0825300d6 0x2d40278007100e 0x206c018801500ce))) (q (q (w 0x10e41dc8077102e 0x10e44358009002e 0x263400b4007802e 0xf60a88816803b) (w 0x243fe80ab0ffd 0x1b4c0a08024809b 0xee440d8239136e 0x1a344924077816a)) (q (w 0xa4400d83670c7e 0x4605a84390022 0x44403814112f5 0x1dc05e87c1101e) (w 0x1340038439016a 0x24f2008c0170772 0x1b7432386950216 0x1e842bd86df0da6))))) (q (q (q (q (w 0x400887d70fa2 0x7400380170872 0x4602a8012800f 0x304c14a827d00a5) (w 0x1d6439480b5005a 0x15dc36f864700ce 0x272009c017000e 0x1fca00dc06700c6)) (q (w 0x5c16180070026 0x1e00387f3000e 0x19c04180bb0189 0x243ee802b0f9a) (w 0x132009c0090ffa 0x1f32009c0130772 0x12446d4017939e 0x297436a88351392))) (q (q (w 0x4c2bb86df0c8e 0x212436f86470186 0x1ff400985770da6 0x8c45040138012) (w 0x28b41a184410072 0xa145028b0313a6 0x29743698849105a 0x20d452d86df0c8e)) (q (w 0x4c2bf85750daa 0xe6504809a803b 0x149c02f81791441 0x24401d839901c6) (w 0x19c05a8003002a 0xe419b40038012 0x15201cc0090f8a 0x214001802902e2)))) (q (q (q (w 0xe4014c067002a 0x17cc003845b0e12 0x1b5441688790dbe 0x187201cc0130aea) (w 0x9fc00e8a2d000a 0x212436f8647140a 0x1b5441a8a5b0da6 0x16009857f0aea)) (q (w 0x1c940748aa500a5 0x7600280b50056 0x11614180451141 0x68c01c89cf0039) (w 0x1f2402f8624803b 0x2b4529821d01a2 0x19c036805b029e 0x65a01cc0b5002a))) (q (q (w 0x3d452281a9015e 0x1943ef80d1090e 0xa6c0e88727138a 0x2d401c8055110a) (w 0x1fa42dd80670f4a 0x1b7c2f98647000e 0x742ba86d5105a 0x7e40c340398026)) (q (w 0x344522889900c2 0x5e4127827d04a6 0x2722024c067016a 0x1f7c01181930816) (w 0x20b43f087a50092 0x297436988490d4e 0x20d452d86df0c8e 0xe42bf85750daa))))))))) (q (q (q (q (q (q (w 0xa200ec01d0026 0x7440c87e50e12 0xad434f80448047 0x29743ea8047114e) (w 0x296c00287330246 0x1c22d80230afe 0x191c40587bd0fca 0x1b5441a88790dbe)) (q (w 0x742ba86d31092 0x16402e40058026 0x17a42f784090836 0x25407a87bb100e) (w 0x1d405d82b501a2 0x2d401580550fae 0x16ec00987c10006 0x140d180071036))) (q (q (w 0x201a00ec0050fce 0x29fc4be84310c36 0xf741d88b070082 0x18fc3eb88490722) (w 0x107c205841d09f6 0x25a4493829507fe 0x1f042bf8007050a 0x7400280130e6a)) (q (w 0x238405a802e8047 0x1c09187d7083a 0x7600e80050046 0x7600e80050fcd) (w 0x1600e8005102d 0x189c464800f0409 0xa040d481a70c3e 0x1b7c2f987010d9e)))) (q (q (q (w 0x142bb86d5105a 0x10c243800f8026 0x1b7c32382990be6 0x4c2bb86d30d4e) (w 0x35c0248025003b 0x8e00283b90152 0x288c0078b710015 0x17cc24381910086)) (q (w 0x164436988490d4e 0x1b5441a857f14b6 0x15dc36f864714ba 0x1ec4010400b8026) (w 0x1b4c024800b1002 0x1b7449786df0c8e 0x1b5441a857f14b6 0x8c00980050aee))) (q (q (w 0x360d0800c8017 0x36414286f311bd 0xb40068735088a 0xee440d803100ce) (w 0x1bc0838098801f 0xb400c80410076 0x2b436581808043 0x1ac03880b7028e)) (q (w 0x840bb807304fa 0xb40bf87350342 0x2d4007859100ce 0x1f5a010c0050016) (w 0x2d4007802113fa 0x502005c0050016 0x9b440280c316c6 0x212452e8a5b003a))))) (q (q (q (q (w 0x1b4c05a8647106a 0x1ef42bb86df0daa 0xf42bf80131016 0x160058005102e) (w 0x1b542f988790135 0xa2005c2b50dbe 0xfa401b400f910a 0x147424382991292)) (q (w 0x212435386d5105a 0x15d436d86c70da6 0x20b40054013800a 0x1f143ec85750daa) (w 0x24015800f0ffe 0x3c40d400b90be 0x18403f400f8016 0x3444d5884f0166))) (q (q (w 0x1540b88075049e 0x2d401580030fae 0x3c32185ed00ce 0x5a001c00b1036) (w 0x15d40d980090056 0x249a005c003000a 0x13b42bf80b5005e 0x2c00480050ffa)) (q (w 0x2a9412740038006 0x4c3ef800b82f2 0x1f9c2ba86df0c8e 0x19c00187e10fba) (w 0x4a001c009016a 0x2a42ba86df0c8e 0x3e00183b9009a 0x9403380b50015)))) (q (q (q (w 0x2e00183b9001e 0xfc46c840b02e5 0x212452e80350536 0x1b4c32388351066) (w 0x1fe42bb86df0daa 0x2c00180050f5a 0x2c002812d0012 0x13bc0f0804a8017)) (q (w 0x494081810103b6 0xb6430286c70242 0x29432f86ff0df6 0x14403851d0f72) (w 0x11143fe87c1101e 0x3439a80d9050a 0x1f5c05a8067005a 0xc005881b0002))) (q (q (w 0x1a43d7400f8012 0x15942b588f90b42 0x26b402884d70302 0x6c01680050a6a) (w 0x5403c81e503de 0x19c12780070852 0x4e00480b5009e 0x16843b0857d1029)) (q (w 0xed40198ac3029e 0x10a40098041004e 0x2d4033802d000e 0xc06c882f0d3a) (w 0x261438b40138012 0x20bc31f8285000a 0xb4006873501b2 0x43eb80b500ce)))))) (q (q (q (q (w 0x5e001800b1036 0x2d6427481c90495 0x71c05184d70ad6 0x240028535000e) (w 0x7bc2b584d6803b 0x1f4196801116b2 0x19c0028535039e 0x8600480070852)) (q (w 0x59456181e30905 0x1ec0f2806d0022 0x7423b80210116 0x1c21480050a6a) (w 0x13c1278015005a 0x15c0288067135a 0x7600480b50036 0x2240f281cf0021))) (q (q (w 0x742398475011e 0x1429a805100ae 0x93c00a80070852 0x2d400d804f00ce) (w 0x11d404640118012 0x7c40e482cb065a 0x15403d83b5003e 0x4400c8041004e)) (q (w 0x3c1278013002e 0xb4027800d0e6a 0x10a43fe8067016a 0x43eb80071036) (w 0x600480030016 0x1ff4000868f0005 0x1e004800b000a 0x9f439a82b91415)))) (q (q (w 0x5e400d824f0342 0xc0168007100e 0x400587fd00ce 0x1e00480b5000a) (w 0x4276857f01fd 0x1f5c1c287fd000a 0x24001800b000e 0x0)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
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
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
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
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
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
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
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
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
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
  intro h12 h14 h16 h20 h27 h28 h30 h32 h36 h44 h52 h58 h59 h63 h64 h91 h96 h122 h123 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u78 := (R u14 Z671 14)
  have u21 := Z1042
  have u85 := Z1043
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2695113 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4148,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u32 Z1197 32),Z2330,Z3458⟩,⟨Z334,(R u63 (R u32 Z1557 32) 63),Z2486,Z3721⟩,⟨(R u14 Z621 14),(R u101 Z1889 101),Z2777,Z3899⟩,⟨(R u91 Z982 91),(R Z2060 u100 100),(R u57 Z3111 57),(R Z4029 u20 20)⟩⟩,⟨⟨(R u1 Z38 1),(R u121 Z1268 121),Z2350,Z3525⟩,⟨(R u65 Z441 65),(R u37 (R u1 Z1672 1) 37),(R Z2588 u122 122),Z3780⟩,⟨(R Z747 u16 16),(R u37 Z1913 37),(R u63 Z2815 63),Z3967⟩,⟨(R u21 Z1048 21),(R (R Z2138 u44 44) u58 58),(R Z3205 u122 122),Z4081⟩⟩,⟨⟨(R u1 Z90 1),(R Z1338 u122 122),(R u63 Z2398 63),Z3615⟩,⟨(R u12 Z475 12),Z1755,(R Z2642 u123 123),Z3826⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1971 37),(R (R Z2881 u52 52) u64 64),Z3989⟩,⟨(R u21 Z1083 21),(R (R Z2193 u44 44) u59 59),(R (R (R Z3315 u96 96) u124 124) u127 127),(R Z4097 u124 124)⟩⟩,⟨⟨Z141,(R u21 Z1461 21),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3668⟩,⟨Z551,Z1809,(R u37 (R u21 Z2720 21) 37),Z3866⟩,⟨Z924,Z2019,(R u57 Z2928 57),Z4008⟩,⟨Z1154,(R (R (R Z2274 u76 76) u100 100) u124 124),Z3378,Z4127⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4152,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1215,(R u14 Z2336 14),Z3491⟩,⟨Z401,(R u63 Z1573 63),Z2511,Z3752⟩,⟨Z657,(R u101 Z1894 101),Z2792,Z3905⟩,⟨Z1023,(R u57 Z2074 57),(R u121 Z3137 121),Z4036⟩⟩,⟨⟨(R u1 Z44 1),(R u121 Z1280 121),Z2367,Z3550⟩,⟨(R u65 Z450 65),(R u101 (R u65 Z1698 65) 101),(R Z2593 u122 122),Z3786⟩,⟨Z752,(R u101 Z1936 101),Z2838,Z3972⟩,⟨(R u85 Z1060 85),(R (R Z2143 u44 44) u58 58),(R Z3210 u122 122),Z4085⟩⟩,⟨⟨(R u1 Z102 1),(R u91 Z1373 91),Z2404,Z3620⟩,⟨Z495,(R Z1760 u100 100),Z2674,Z3830⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1985 101),Z2889,Z3995⟩,⟨(R u85 Z1107 85),Z2201,Z3321,Z4114⟩⟩,⟨⟨(R u36 (R u12 Z159 12) 36),(R u85 Z1482 85),Z2469,Z3689⟩,⟨(R u91 Z557 91),(R Z1814 u100 100),(R u101 (R u85 Z2746 85) 101),Z3875⟩,⟨Z930,(R u36 Z2028 36),(R u121 Z2941 121),(R Z4012 u124 124)⟩,⟨(R u85 Z1159 85),(R u37 Z2281 37),Z3432,Z4131⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4157 u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1224,(R u14 Z2342 14),Z3500⟩,⟨Z405,(R u32 (R (R (R Z1627 u16 16) u28 28) u30 30) 32),Z2547,Z3760⟩,⟨(R (R Z668 u69 69) u78 78),Z1905,Z2797,Z3911⟩,⟨Z1037,(R u121 Z2093 121),Z3158,Z4041⟩⟩,⟨⟨(R u65 Z65 65),(R (R Z1312 u28 28) u58 58),Z2382,Z3563⟩,⟨(R u12 Z462 12),(R u36 Z1723 36),(R (R Z2616 u52 52) u59 59),Z3810⟩,⟨Z773,(R u101 Z1941 101),(R Z2856 u127 127),Z3976⟩,⟨(R u85 Z1068 85),(R Z2166 u122 122),(R u63 Z3231 63),Z4089⟩⟩,⟨⟨(R u65 Z116 65),(R (R u91 Z1390 91) u123 123),Z2415,Z3653⟩,⟨Z512,(R u36 Z1771 36),(R (R Z2694 u100 100) u124 124),Z3854⟩,⟨Z901,(R u101 Z1996 101),Z2909,Z3999⟩,⟨Z1129,Z2211,Z3327,Z4118⟩⟩,⟨⟨Z247,(R u85 Z1493 85),Z2474,Z3708⟩,⟨(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R u36 Z1839 36) u44 44) u52 52),Z2766,Z3879⟩,⟨(R u91 Z967 91),Z2045,(R (R (R u121 Z2945 121) u122 122) u123 123),(R Z4020 u20 20)⟩,⟨(R u85 Z1169 85),(R u101 Z2307 101),Z3437,Z4136⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4163,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u57 Z1242 57),Z2346,Z3517⟩,⟨(R u1 Z421 1),(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),(R Z2566 u58 58),Z3764⟩,⟨(R (R (R u14 Z694 14) u16 16) u30 30),(R u37 Z1909 37),Z2803,Z3961⟩,⟨Z1041,(R u121 Z2106 121),(R (R Z3183 u30 30) u58 58),Z4045⟩⟩,⟨⟨(R u65 Z70 65),Z1328,(R u63 Z2388 63),Z3569⟩,⟨(R u14 (R u12 Z471 12) 14),(R u36 Z1728 36),Z2627,Z3820⟩,⟨(R (R (R Z826 u76 76) u78 78) u96 96),(R u37 Z1960 37),Z2863,(R Z3981 u20 20)⟩,⟨Z1076,Z2170,(R (R u63 (R Z3236 u59 59) 63) u64 64),Z4093⟩⟩,⟨⟨(R u65 Z127 65),(R u91 Z1422 91),(R Z2432 u127 127),Z3661⟩,⟨(R u12 Z519 12),Z1782,Z2700,Z3861⟩,⟨Z920,Z2009,(R u57 Z2924 57),Z4003⟩,⟨(R u21 Z1140 21),(R Z2221 u123 123),Z3337,Z4122⟩⟩,⟨⟨Z285,(R (R Z1547 u78 78) u96 96),Z2482,Z3715⟩,⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),(R u37 Z1873 37),Z2770,Z3883⟩,⟨(R u91 Z971 91),Z2052,(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),(R Z4025 u20 20)⟩,⟨Z1182,(R u101 Z2320 101),Z3447,Z4142⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4149,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u32 Z1202 32),Z2332,Z3460⟩,⟨Z335,(R u63 (R u32 Z1562 32) 63),Z2487,Z3722⟩,⟨(R u14 Z622 14),(R u101 Z1890 101),Z2778,(R Z3900 u20 20)⟩,⟨Z985,Z2064,(R u57 Z3112 57),(R Z4030 u20 20)⟩⟩,⟨⟨(R u1 Z39 1),(R u121 Z1271 121),Z2358,Z3543⟩,⟨(R u65 Z443 65),(R u37 (R u1 Z1677 1) 37),(R Z2589 u122 122),Z3782⟩,⟨(R Z748 u16 16),(R u37 Z1915 37),(R u63 Z2823 63),Z3968⟩,⟨(R u21 Z1052 21),(R (R Z2140 u44 44) u58 58),(R Z3206 u122 122),Z4082⟩⟩,⟨⟨(R u1 Z91 1),(R Z1339 u122 122),(R u63 Z2399 63),Z3616⟩,⟨(R u14 Z476 14),Z1756,(R Z2644 u123 123),Z3827⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 Z1972 37),(R (R Z2884 u52 52) u64 64),Z3990⟩,⟨(R u21 Z1086 21),(R (R Z2194 u44 44) u59 59),Z3317,(R Z4098 u124 124)⟩⟩,⟨⟨(R u36 (R u12 Z150 12) 36),(R u21 Z1462 21),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3670⟩,⟨(R u91 Z554 91),Z1810,(R u101 (R u85 Z2736 85) 101),Z3868⟩,⟨Z925,(R u36 Z2022 36),(R (R (R u57 Z2929 57) u58 58) u59 59),Z4009⟩,⟨(R u85 Z1156 85),(R (R (R Z2275 u76 76) u100 100) u124 124),Z3425,Z4128⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4154,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1218,(R u14 Z2339 14),Z3493⟩,⟨Z402,(R u91 Z1591 91),(R u121 Z2516 121),Z3756⟩,⟨Z660,(R u101 Z1895 101),Z2793,Z3907⟩,⟨Z1024,(R u57 Z2076 57),(R u121 Z3138 121),Z4037⟩⟩,⟨⟨(R u1 Z45 1),Z1288,Z2369,Z3557⟩,⟨Z455,(R u101 (R u65 Z1703 65) 101),Z2594,Z3787⟩,⟨Z759,(R u101 Z1937 101),Z2839,Z3973⟩,⟨(R u85 Z1061 85),Z2154,(R u63 Z3225 63),Z4086⟩⟩,⟨⟨(R u1 Z103 1),(R u91 Z1375 91),Z2409,Z3632⟩,⟨Z505,(R Z1761 u100 100),Z2677,Z3832⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1986 101),Z2893,Z3996⟩,⟨(R u85 Z1110 85),Z2203,Z3322,Z4115⟩⟩,⟨⟨Z173,(R u85 Z1487 85),Z2471,Z3694⟩,⟨(R u91 Z558 91),(R u36 Z1822 36),Z2753,Z3876⟩,⟨Z936,(R u36 Z2029 36),(R u121 Z2942 121),Z4013⟩,⟨(R u85 Z1166 85),(R u37 Z2284 37),Z3433,Z4133⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4158,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1227,Z2343,Z3501⟩,⟨Z406,(R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64),(R (R Z2562 u52 52) u58 58),Z3761⟩,⟨(R (R Z669 u69 69) u78 78),(R u37 Z1906 37),Z2798,Z3912⟩,⟨Z1038,(R u121 Z2096 121),(R (R Z3179 u58 58) u64 64),Z4042⟩⟩,⟨⟨(R u65 Z66 65),(R (R (R Z1314 u28 28) u30 30) u58 58),Z2383,Z3564⟩,⟨(R u12 Z463 12),(R u36 Z1724 36),(R (R Z2618 u52 52) u59 59),Z3811⟩,⟨Z775,Z1957,(R Z2858 u127 127),Z3977⟩,⟨(R u85 Z1069 85),(R Z2167 u122 122),(R (R u63 (R Z3232 u59 59) 63) u64 64),Z4090⟩⟩,⟨⟨(R u65 Z117 65),(R (R u91 Z1391 91) u123 123),Z2417,Z3654⟩,⟨(R u12 Z513 12),(R u36 Z1773 36),(R (R Z2697 u100 100) u124 124),Z3858⟩,⟨Z903,(R u101 Z1997 101),Z2910,Z4000⟩,⟨(R u21 Z1130 21),(R Z2217 u123 123),Z3328,Z4119⟩⟩,⟨⟨(R u14 Z261 14),Z1496,Z2478,Z3710⟩,⟨(R (R (R u12 Z587 12) u16 16) u44 44),(R (R (R u36 Z1842 36) u44 44) u52 52),Z2767,Z3880⟩,⟨Z968,Z2046,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),(R Z4021 u20 20)⟩,⟨(R u85 Z1170 85),(R u101 Z2310 101),Z3439,(R Z4138 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4165 u124 124),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u57 Z1245 57),(R u14 Z2347 14),Z3519⟩,⟨(R u65 Z434 65),(R (R u32 (R (R (R Z1632 u16 16) u28 28) u30 30) 32) u64 64),(R (R Z2567 u52 52) u58 58),Z3774⟩,⟨(R (R (R u14 Z697 14) u16 16) u30 30),(R u37 Z1910 37),Z2806,Z3962⟩,⟨(R u21 Z1044 21),Z2112,(R (R (R Z3184 u30 30) u58 58) u64 64),Z4046⟩⟩,⟨⟨(R u65 Z71 65),Z1331,(R u63 Z2390 63),Z3570⟩,⟨(R u14 (R u12 Z472 12) 14),Z1729,Z2630,Z3821⟩,⟨(R (R (R Z829 u76 76) u78 78) u96 96),(R u37 Z1961 37),Z2869,(R Z3982 u20 20)⟩,⟨(R u21 Z1077 21),Z2181,Z3304,Z4094⟩⟩,⟨⟨(R u65 Z129 65),(R (R (R Z1446 u76 76) u96 96) u124 124),Z2435,Z3663⟩,⟨(R u12 Z521 12),Z1785,(R u37 (R u21 Z2710 21) 37),Z3862⟩,⟨Z921,Z2011,(R u57 Z2925 57),Z4004⟩,⟨(R u21 Z1141 21),(R Z2222 u123 123),Z3339,Z4124⟩⟩,⟨⟨Z286,(R (R Z1550 u78 78) u96 96),Z2483,Z3716⟩,⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),(R u37 Z1874 37),Z2771,Z3884⟩,⟨Z972,Z2053,(R (R (R (R (R Z3077 u28 28) u44 44) u52 52) u59 59) u64 64),(R Z4026 u20 20)⟩,⟨(R u32 Z1190 32),(R u101 Z2322 101),Z3452,Z4143⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4150,(R u1 Z16 1),(R u1 Z16 1)⟩,(R Z1205 u20 20),(R u14 Z2333 14),Z3467⟩,⟨(R Z352 u69 69),(R u63 (R u32 Z1563 32) 63),Z2488,Z3724⟩,⟨(R Z644 u5 5),(R u101 Z1891 101),Z2790,Z3901⟩,⟨Z1017,(R u57 Z2067 57),(R u63 (R u57 Z3117 57) 63),(R (R Z4031 u20 20) u124 124)⟩⟩,⟨⟨(R u1 Z41 1),(R u121 (R u91 Z1274 91) 121),Z2361,Z3545⟩,⟨(R u65 Z446 65),(R u37 (R u1 Z1678 1) 37),(R Z2591 u122 122),Z3783⟩,⟨(R Z749 u16 16),(R u101 Z1932 101),(R u63 Z2824 63),Z3970⟩,⟨(R u21 Z1057 21),(R (R Z2141 u44 44) u58 58),(R Z3207 u122 122),Z4083⟩⟩,⟨⟨(R u1 Z92 1),(R Z1340 u122 122),(R u63 Z2401 63),Z3618⟩,⟨(R u14 Z477 14),Z1757,(R Z2645 u123 123),Z3828⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 Z1974 37),Z2887,Z3991⟩,⟨(R u85 Z1104 85),(R (R Z2195 u44 44) u59 59),Z3318,Z4099⟩⟩,⟨⟨(R u12 Z152 12),(R u85 Z1475 85),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3680⟩,⟨(R u91 Z555 91),Z1811,(R u101 (R u85 Z2742 85) 101),Z3873⟩,⟨Z927,(R u36 Z2023 36),(R u121 Z2939 121),Z4010⟩,⟨(R u85 Z1157 85),Z2276,Z3427,Z4129⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4155,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1220,Z2340,Z3495⟩,⟨Z403,(R u91 Z1596 91),Z2537,Z3758⟩,⟨(R (R Z665 u69 69) u78 78),(R u101 Z1898 101),Z2794,Z3908⟩,⟨Z1028,(R u57 Z2080 57),(R u121 Z3150 121),Z4039⟩⟩,⟨⟨(R u65 Z62 65),(R (R (R Z1310 u28 28) u30 30) u58 58),Z2372,Z3559⟩,⟨Z459,(R u101 (R u65 Z1704 65) 101),Z2613,Z3789⟩,⟨Z771,(R u101 Z1938 101),Z2842,Z3974⟩,⟨(R u85 Z1062 85),Z2158,(R u63 Z3226 63),Z4087⟩⟩,⟨⟨(R u1 Z104 1),(R u91 Z1384 91),Z2412,Z3635⟩,⟨(R (R Z506 u76 76) u78 78),Z1765,Z2680,Z3833⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1987 101),Z2907,Z3997⟩,⟨(R u85 Z1111 85),Z2205,Z3323,Z4116⟩⟩,⟨⟨Z179,(R u85 Z1488 85),Z2472,Z3701⟩,⟨(R Z560 u76 76),(R u36 Z1825 36),Z2764,Z3877⟩,⟨(R (R Z957 u20 20) u27 27),(R u36 Z2030 36),(R u121 Z2943 121),Z4014⟩,⟨(R u85 Z1167 85),(R u37 Z2287 37),Z3434,Z4134⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4159,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z1230 u96 96),(R u14 Z2344 14),Z3503⟩,⟨(R u1 Z408 1),(R (R u32 (R (R (R Z1629 u16 16) u28 28) u30 30) 32) u64 64),(R (R Z2563 u52 52) u58 58),Z3762⟩,⟨(R u14 Z678 14),(R u37 Z1907 37),Z2799,Z3913⟩,⟨Z1039,(R u121 Z2100 121),(R (R (R Z3180 u30 30) u58 58) u64 64),Z4043⟩⟩,⟨⟨(R u65 Z68 65),Z1325,(R u63 Z2385 63),Z3566⟩,⟨(R u14 Z465 14),(R u36 Z1726 36),(R (R Z2619 u52 52) u59 59),Z3816⟩,⟨Z776,Z1958,Z2859,(R Z3978 u124 124)⟩,⟨(R u85 Z1073 85),(R Z2168 u122 122),(R (R u63 (R Z3233 u59 59) 63) u64 64),Z4091⟩⟩,⟨⟨(R u65 Z118 65),(R (R u91 Z1392 91) u123 123),Z2421,Z3656⟩,⟨(R u12 Z516 12),(R u36 Z1774 36),(R (R Z2698 u100 100) u124 124),Z3859⟩,⟨(R Z904 u20 20),(R u101 Z1998 101),Z2911,Z4001⟩,⟨(R u21 Z1131 21),(R Z2219 u123 123),Z3331,Z4120⟩⟩,⟨⟨(R u14 Z262 14),Z1533,Z2480,Z3712⟩,⟨(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),(R (R (R u36 Z1843 36) u44 44) u52 52),Z2768,Z3881⟩,⟨Z969,Z2047,(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),(R Z4023 u20 20)⟩,⟨(R u85 Z1171 85),(R u101 Z2313 101),Z3445,Z4139⟩⟩⟩,⟨⟨⟨Z35,(R Z1256 u27 27),(R u14 Z2348 14),Z3521⟩,⟨(R u65 Z437 65),Z1659,Z2580,Z3775⟩,⟨Z724,(R u37 Z1911 37),(R u63 Z2811 63),(R Z3963 u20 20)⟩,⟨(R u21 Z1045 21),Z2117,Z3192,(R Z4047 u124 124)⟩⟩,⟨⟨Z88,(R Z1336 u122 122),(R u63 Z2392 63),Z3613⟩,⟨(R u12 Z473 12),Z1732,Z2639,Z3823⟩,⟨Z830,(R u37 Z1969 37),Z2875,Z3983⟩,⟨(R u21 Z1080 21),Z2188,(R (R (R Z3312 u96 96) u124 124) u127 127),Z4095⟩⟩,⟨⟨(R u65 Z130 65),Z1447,Z2437,Z3665⟩,⟨(R Z538 u27 27),Z1791,(R u37 (R u21 Z2716 21) 37),Z3863⟩,⟨Z922,(R u36 Z2016 36),(R u57 Z2926 57),Z4006⟩,⟨(R u21 Z1142 21),Z2250,Z3341,Z4125⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z1553,Z2484,Z3718⟩,⟨Z618,(R u37 Z1878 37),Z2774,Z3885⟩,⟨(R u91 Z979 91),Z2057,Z3105,(R Z4027 u20 20)⟩,⟨(R u32 Z1191 32),Z2325,Z3454,(R Z4145 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4151 u124 124),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1214,Z2335,Z3488⟩,⟨Z369,(R u63 Z1569 63),(R u57 Z2490 57),Z3746⟩,⟨Z656,(R u101 Z1892 101),Z2791,Z3904⟩,⟨Z1020,(R u57 Z2070 57),(R u63 (R u57 Z3118 57) 63),(R Z4032 u20 20)⟩⟩,⟨⟨(R u1 Z43 1),(R u121 (R u91 Z1277 91) 121),Z2366,Z3546⟩,⟨(R u65 Z447 65),(R u101 (R u65 Z1692 65) 101),(R Z2592 u122 122),Z3784⟩,⟨Z751,(R u101 Z1934 101),Z2829,Z3971⟩,⟨(R u21 (R Z1059 u5 5) 21),(R Z2142 u58 58),(R Z3209 u122 122),Z4084⟩⟩,⟨⟨(R u1 Z99 1),(R u91 Z1372 91),(R u63 Z2402 63),Z3619⟩,⟨(R u14 Z478 14),Z1758,(R Z2646 u123 123),Z3829⟩,⟨(R u85 (R u65 Z862 65) 85),Z1983,Z2888,Z3992⟩,⟨(R u85 Z1105 85),Z2198,Z3319,Z4100⟩⟩,⟨⟨(R u36 (R u12 Z156 12) 36),(R u85 Z1481 85),Z2467,Z3684⟩,⟨Z556,(R Z1813 u100 100),(R u101 (R u85 Z2745 85) 101),Z3874⟩,⟨Z929,Z2025,(R u121 Z2940 121),(R Z4011 u124 124)⟩,⟨(R u85 Z1158 85),(R u37 Z2278 37),Z3430,(R Z4130 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4156 u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1221,Z2341,Z3496⟩,⟨Z404,(R (R Z1603 u96 96) u127 127),Z2541,Z3759⟩,⟨(R (R Z666 u69 69) u78 78),(R u101 (R Z1904 u69 69) 101),Z2796,Z3910⟩,⟨Z1036,Z2086,(R Z3155 u127 127),Z4040⟩⟩,⟨⟨(R u65 Z63 65),(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z2377 u78 78),Z3560⟩,⟨(R u14 (R u12 Z460 12) 14),Z1712,(R (R Z2615 u52 52) u59 59),Z3791⟩,⟨Z772,(R u101 Z1939 101),Z2851,Z3975⟩,⟨(R u85 Z1066 85),(R Z2164 u122 122),(R u63 Z3227 63),Z4088⟩⟩,⟨⟨(R u65 Z115 65),(R (R u91 Z1389 91) u123 123),Z2413,Z3644⟩,⟨(R (R Z507 u76 76) u78 78),(R u36 Z1770 36),Z2686,Z3835⟩,⟨Z883,(R u101 Z1995 101),Z2908,Z3998⟩,⟨(R u85 Z1112 85),Z2207,Z3325,Z4117⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),(R u85 Z1490 85),Z2473,Z3707⟩,⟨(R u12 Z567 12),(R u36 Z1831 36),Z2765,Z3878⟩,⟨(R (R Z960 u20 20) u27 27),Z2035,(R u121 Z2944 121),(R Z4017 u20 20)⟩,⟨(R u85 Z1168 85),(R u101 Z2304 101),Z3436,Z4135⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4162 u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1235,(R u14 Z2345 14),Z3505⟩,⟨(R u1 Z417 1),(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64),(R (R Z2565 u52 52) u58 58),Z3763⟩,⟨(R (R (R u14 Z692 14) u16 16) u30 30),(R u37 Z1908 37),Z2802,(R Z3915 u124 124)⟩,⟨Z1040,(R u121 Z2102 121),(R (R (R Z3181 u30 30) u58 58) u64 64),Z4044⟩⟩,⟨⟨(R u65 Z69 65),Z1326,Z2387,Z3568⟩,⟨(R u14 (R u12 Z470 12) 14),(R u36 Z1727 36),Z2626,Z3817⟩,⟨Z812,(R u37 Z1959 37),Z2862,Z3979⟩,⟨(R u85 (R Z1075 u69 69) 85),(R Z2169 u122 122),(R (R u63 (R Z3234 u59 59) 63) u64 64),Z4092⟩⟩,⟨⟨(R u65 Z125 65),(R (R u91 Z1393 91) u123 123),Z2426,Z3658⟩,⟨(R u12 Z517 12),(R u36 Z1775 36),(R (R Z2699 u100 100) u124 124),Z3860⟩,⟨(R Z906 u20 20),(R u101 Z2000 101),(R u57 Z2923 57),Z4002⟩,⟨(R u21 Z1133 21),(R Z2220 u123 123),Z3333,(R Z4121 u124 124)⟩⟩,⟨⟨(R Z270 u5 5),Z1544,Z2481,Z3713⟩,⟨(R (R (R u12 Z589 12) u28 28) u44 44),(R (R (R u36 Z1844 36) u44 44) u52 52),Z2769,Z3882⟩,⟨(R u91 Z970 91),Z2051,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),(R Z4024 u20 20)⟩,⟨Z1180,(R u101 Z2316 101),Z3446,Z4141⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u121 (R u91 Z1265 91) 121),(R u14 Z2349 14),Z3524⟩,⟨(R u65 Z440 65),(R u37 (R u1 Z1666 1) 37),Z2583,Z3776⟩,⟨Z736,(R u37 Z1912 37),(R u63 Z2814 63),Z3964⟩,⟨(R u21 Z1046 21),Z2135,Z3193,Z4048⟩⟩,⟨⟨(R u1 Z89 1),(R Z1337 u122 122),(R u63 Z2394 63),Z3614⟩,⟨(R u12 Z474 12),Z1737,(R Z2641 u123 123),Z3825⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1970 37),(R (R Z2880 u52 52) u64 64),Z3984⟩,⟨(R u21 Z1082 21),(R (R Z2191 u44 44) u59 59),(R (R (R Z3313 u96 96) u124 124) u127 127),Z4096⟩⟩,⟨⟨Z139,(R u21 Z1458 21),(R (R Z2456 u44 44) u64 64),Z3666⟩,⟨(R u91 Z550 91),Z1808,(R u37 (R u21 Z2719 21) 37),Z3864⟩,⟨Z923,(R u36 Z2017 36),(R u57 Z2927 57),Z4007⟩,⟨(R u21 Z1144 21),(R (R (R Z2273 u76 76) u100 100) u124 124),Z3375,Z4126⟩⟩,⟨⟨Z331,(R u32 Z1556 32),Z2485,Z3719⟩,⟨(R u14 Z619 14),(R u37 (R Z1888 u5 5) 37),Z2776,Z3886⟩,⟨(R u91 Z980 91),(R Z2058 u100 100),(R u63 (R u57 Z3106 57) 63),(R Z4028 u20 20)⟩,⟨(R u32 Z1196 32),Z2329,Z3456,Z4146⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
