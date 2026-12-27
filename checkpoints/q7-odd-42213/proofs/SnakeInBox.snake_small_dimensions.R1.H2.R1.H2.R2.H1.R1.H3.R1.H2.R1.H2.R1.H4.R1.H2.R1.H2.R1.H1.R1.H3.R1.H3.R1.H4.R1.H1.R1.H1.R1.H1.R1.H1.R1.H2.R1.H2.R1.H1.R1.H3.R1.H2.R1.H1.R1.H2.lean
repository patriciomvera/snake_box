import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s2617403 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15033720928) (lf 57349) (lf 57349)) (lf 7315267629) (lf 7449731143) (lf 9298240007368016167116)) (node (node (lf 110511187370117) (lf 125357748158536) (lf 110511187370117) (lf 110511187370117)) (lf 32988906012692) (lf 14765670596) (lf 2056371)) (node (lf 18143619751945) (lf 139100905971885) (lf 123710025162959) (lf 1153061708313116862)) (node (lf 10773132750418740527108) (lf 127007083520135) (lf 131407143526567) (lf 3260747))) (node (node (node (lf 1409359877) (lf 13423149128) (lf 1409359877) (lf 1409359877)) (lf 1433647) (lf 62127843434569) (lf 132507192058063)) (node (node (lf 96216999387271) (lf 139652339056726) (lf 96216999387271) (lf 96216999387271)) (lf 104465954128038) (lf 122060220809414) (lf 8523833403)) (node (lf 14698111123) (lf 4228358193) (lf 53332622934096) (lf 1157563659344281824)) (node (lf 1324083581831888902) (lf 43985364615176) (lf 136904835915945) (lf 3285391))) (node (node (node (lf 1105927) (lf 125356405981236) (lf 1105927) (lf 1105927)) (lf 1450033) (lf 132505178595529) (lf 62129722499121)) (node (node (lf 5570207763) (lf 15435915366) (lf 5570207763) (lf 5570207763)) (lf 1531963) (lf 16846119067) (lf 141304224768221)) (node (lf 122056529363086) (lf 1728707) (lf 1153045214430625952) (lf 3211543)) (node (lf 101716705222823) (lf 1679555) (lf 9150666052578913616040) (lf 126453501706256))) (node (node (node (lf 40133315338247) (lf 15435874371) (lf 40133315338247) (lf 40133315338247)) (lf 1080961229026295952) (lf 8265082710607389065360) (lf 132506789224625)) (node (node (lf 99516071190675) (lf 139654083887216) (lf 99516071190675) (lf 99516071190675)) (lf 4094124085) (lf 139103322218701) (lf 69826438225983)) (node (lf 15100813465) (lf 1630279) (lf 1062977070778040516) (lf 3326251)) (node (lf 385069) (lf 14027432133) (lf 62129722466349) (lf 10201423896)))) (node (node (node (node (lf 1106053) (lf 1925155) (lf 1106053) (lf 1106053)) (lf 7315365933) (lf 4058707078566841466894) (lf 1957999)) (node (node (lf 110512261177481) (lf 131954818023496) (lf 110512261177481) (lf 110512261177481)) (lf 103916265447589) (lf 14765555860) (lf 137454121795762)) (node (lf 17593863946248) (lf 138551150149804) (lf 15101321423) (lf 141304359002337)) (node (lf 125905692598437) (lf 127008023044231) (lf 1071984270166999206) (lf 3211601))) (node (node (node (lf 4630683653) (lf 15436415078) (lf 4630683653) (lf 4630683653)) (lf 4228243495) (lf 62127843418185) (lf 132507191861423)) (node (node (lf 13892706439) (lf 15772418144) (lf 13892706439) (lf 13892706439)) (lf 12752142502) (lf 122060220809414) (lf 17114816731)) (node (lf 4093911061) (lf 4161241136) (lf 53332488618016) (lf 3227907)) (node (lf 127005338443943) (lf 1044949476249747652) (lf 132506789388457) (lf 3187075))) (node (node (node (lf 2617434119) (lf 131953475846196) (lf 2617434119) (lf 2617434119)) (lf 7583703085) (lf 132505178595473) (lf 62129655382064)) (node (node (lf 12013707411) (lf 138553901154406) (lf 12013707411) (lf 12013707411)) (lf 8254906427) (lf 6510321755) (lf 141304224653533)) (node (lf 1318945) (lf 55530236715013) (lf 8634112179769926238370) (lf 3195173)) (node (lf 128104447402121) (lf 1794255) (lf 876643) (lf 138548129792016))) (node (node (node (lf 40133852274697) (lf 1597547) (lf 40133852274697) (lf 40133852274697)) (lf 3557187603) (lf 6107619411) (lf 9445818464107209818288)) (node (lf 10268876933) (lf 8389107771) (lf 53332690034775) (lf 69826371108926)) (node (lf 303139) (lf 47833655336967) (lf 1062977070777794724) (lf 3326257)) (node (lf 1417379) (lf 14832738501) (lf 110016824881924623630434348) (lf 138548666662936)))) (node (node (node (node (lf 1204359) (lf 16644333688) (lf 1204359) (lf 1204359)) (lf 15906250925) (lf 14027448463) (lf 69826572574799)) (node (node (lf 9887797121270329483268) (lf 123159664394326) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 846777897163571364) (lf 47834326425623) (lf 17181909176)) (node (lf 87971199090824) (lf 1432213954964701230) (lf 17114587355) (lf 141304224751857)) (node (lf 125906229502117) (lf 1646665) (lf 132506789404901) (lf 3211615))) (node (node (node (lf 13221568645) (lf 16644374648) (lf 13221568645) (lf 13221568645)) (lf 11879702695) (lf 62128917192777) (lf 140203773255855)) (node (node (lf 114910844690577) (lf 139653010145376) (lf 114910844690577) (lf 114910844690577)) (lf 12416524441) (lf 8255152219) (lf 68727732019293)) (node (lf 270233571573268492) (lf 4026925088) (lf 141302345490593) (lf 3326211)) (node (lf 11745419399) (lf 1044949476249747592) (lf 136905372803273) (lf 11275468816))) (node (node (node (lf 11208302727) (lf 13422362691) (lf 11208302727) (lf 11208302727)) (lf 132503030849705) (lf 132506252353741) (lf 141303419363561)) (node (node (lf 1220629) (lf 16643981419) (lf 1220629) (lf 1220629)) (lf 12685107355) (lf 8389402717) (lf 1153060609606910140)) (node (lf 270353) (lf 125907840344261) (lf 59380406698052) (lf 3227943)) (node (lf 128105521225897) (lf 1679437) (lf 1925347) (lf 98966247473176))) (node (node (node (lf 110510650499207) (lf 16643981379) (lf 110510650499207) (lf 110510650499207)) (lf 1532083) (lf 1794259) (lf 1007699)) (node (lf 47830433718291) (lf 499757) (lf 69825498701903) (lf 141304358887615)) (node (lf 1351843) (lf 56630687883271) (lf 60480052543558) (lf 3178821)) (node (lf 1532079) (lf 14832738445) (lf 132507057823917) (lf 12080021539)))) (node (node (node (node (lf 1597587) (lf 17046986878) (lf 1597587) (lf 1597587)) (lf 12684992653) (lf 16040845519) (lf 110620845065368920025317422)) (node (node (lf 112159850864772) (lf 15772336214) (lf 112159850864772) (lf 112159850864772)) (lf 846777897163456660) (lf 47834259308566) (lf 8523849851)) (node (lf 828750302635262088) (lf 1564847) (lf 17114587343) (lf 1157564759124410608)) (node (lf 8412490009117514285188) (lf 43985364631620) (lf 136905372803303) (lf 3309933))) (node (node (node (lf 11074183301) (lf 13087703092) (lf 11074183301) (lf 11074183301)) (lf 16040452263) (lf 101553310987325458780586000) (lf 1974385)) (node (node (lf 7674638256168252850312) (lf 131956697071716) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 136901614280873) (lf 16846135515) (lf 68727664902204)) (node (lf 12819112091) (lf 680003) (lf 1013431976714698912) (lf 3293449)) (node (lf 8486285992611741450374) (lf 647235) (lf 9150666052579048063144) (lf 109960827043856))) (node (node (node (lf 13356032135) (lf 15033172035) (lf 13356032135) (lf 13356032135)) (lf 132503030800529) (lf 123709085524113) (lf 141303419347121)) (node (node (lf 1677893637) (lf 17046683755) (lf 1677893637) (lf 1677893637)) (lf 16845889723) (lf 139103322218715) (lf 2089087)) (node (lf 53328528744465) (lf 15369609413) (lf 130307766132933) (lf 3195179)) (node (lf 8560081976655523119240) (lf 6241755205) (lf 62129722662989) (lf 117657945423896))) (node (node (node (lf 84122371432581) (lf 17046683715) (lf 84122371432581) (lf 84122371432581)) (lf 29140480991253) (lf 14832787653) (lf 679987)) (node (lf 1253401) (lf 68723570810925) (lf 12913288357382577635406) (lf 140203773386943)) (node (lf 1351717) (lf 127007486189767) (lf 128108608643271) (lf 3293511)) (node (lf 1053944579064430754) (lf 5436465223) (lf 139104127590605) (lf 1335363))))) (node (node (node (node (node (lf 548869) (lf 15301640227) (lf 548869) (lf 548869)) (lf 4094009381) (lf 5302181903) (lf 8855504637150434525356)) (node (node (lf 110512261111941) (lf 126457259802696) (lf 110512261111941) (lf 110512261111941)) (lf 29140413874196) (lf 14765670548) (lf 1859795)) (node (lf 144128933447761928) (lf 103916332548268) (lf 140202833862871) (lf 1148555359906676926)) (node (lf 10773348923200854310916) (lf 127008023109831) (lf 127008828350631) (lf 3293515))) (node (node (node (lf 2483101701) (lf 14362673238) (lf 2483101701) (lf 2483101701)) (lf 3288719399) (lf 62128917192783) (lf 132507192058031)) (node (node (lf 11745239183) (lf 125359358771296) (lf 11745239183) (lf 11745239183)) (lf 12752191666) (lf 14899929298) (lf 17114833147)) (node (lf 119859250946194) (lf 4228358177) (lf 436900847076114464) (lf 3162371)) (node (lf 1324114368157466630) (lf 114912455614661) (lf 128108608430249) (lf 3309935))) (node (node (node (lf 1543577607) (lf 126455917625396) (lf 1543577607) (lf 1543577607)) (lf 3288719377) (lf 114912858284177) (lf 62129789829200)) (node (node (lf 1812127763) (lf 15772467302) (lf 1812127763) (lf 1812127763)) (lf 4228358203) (lf 9224371956933029675162) (lf 141304224768189)) (node (lf 122058542678170) (lf 1859779) (lf 1859683) (lf 3277079)) (node (lf 97318121824393) (lf 1794253) (lf 1925227) (lf 15771762704))) (node (node (node (lf 40133852209159) (lf 15436636262) (lf 40133852209159) (lf 40133852209159)) (lf 1080961228892078224) (lf 8855378520966094717072) (lf 9445818464107210014928)) (node (node (lf 10268876947) (lf 138555109113976) (lf 10268876947) (lf 10268876947)) (lf 499771) (lf 16980353229) (lf 69827176546398)) (node (lf 15100813457) (lf 47834058006599) (lf 1062977070778040484) (lf 3178801)) (node (lf 876603) (lf 14832771277) (lf 68726792429645) (lf 15771828248)))) (node (node (node (node (lf 1204357) (lf 1335403) (lf 1204357) (lf 1204357)) (lf 11879686309) (lf 14027448519) (lf 69826572574823)) (node (node (lf 110512261243017) (lf 136352864600136) (lf 110512261243017) (lf 110512261243017)) (lf 103916265447573) (lf 1761367) (lf 2039929)) (node (lf 17593863929864) (lf 1564735) (lf 17114603743) (lf 141304358969585)) (node (lf 99517145063557) (lf 7896134315035445444742) (lf 1044962122311188646) (lf 3293521))) (node (node (node (lf 4630814725) (lf 1376363) (lf 4630814725) (lf 4630814725)) (lf 7449468967) (lf 44535388905489) (lf 140203773452495)) (node (node (lf 1187857) (lf 131956428636256) (lf 1187857) (lf 1187857)) (lf 12416622761) (lf 1794139) (lf 17114816699)) (node (lf 6241394709) (lf 4161241120) (lf 141302345490653) (lf 3252619)) (node (lf 11342766215) (lf 936859236700815496) (lf 136904835899593) (lf 3219847))) (node (node (node (lf 4764917767) (lf 136351522422836) (lf 4764917767) (lf 4764917767)) (lf 7583703057) (lf 123709085556937) (lf 132507192107241)) (node (node (lf 14161191059) (lf 139653412798566) (lf 14161191059) (lf 14161191059)) (lf 4501284810151336230938) (lf 8389369947) (lf 141304224522429)) (node (lf 2214797329) (lf 11953832472922519257092) (lf 1876069) (lf 3227941)) (node (lf 101716705222821) (lf 1925327) (lf 1007723) (lf 139647641436176))) (node (node (node (lf 9739988966106397196292) (lf 1925315) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 1482931) (lf 5839151123) (lf 9445818464106941382832)) (node (lf 12147957909) (lf 4094074925) (lf 69825498701915) (lf 141304358985967)) (node (lf 319523) (lf 56629748359175) (lf 1892455) (lf 3277119)) (node (lf 1532077) (lf 15906480325) (lf 110016824868412175078228012) (lf 139648178307096)))) (node (node (node (node (lf 1335431) (lf 16912449571) (lf 1335431) (lf 1335431)) (lf 12684992677) (lf 14966972615) (lf 69826572574767)) (node (node (lf 95117487743109) (lf 125358687682646) (lf 95117487743109) (lf 95117487743109)) (lf 846777897163571348) (lf 52232641372183) (lf 16712007864)) (node (lf 101165808427156) (lf 1564859) (lf 140202699579599) (lf 141304224751841)) (node (lf 125905692565637) (lf 44535120453701) (lf 136904835916005) (lf 3318163))) (node (node (node (lf 10000375941) (lf 16912810108) (lf 10000375941) (lf 10000375941)) (lf 12819243183) (lf 53331750363153) (lf 8855513644349823500462)) (node (node (lf 6493974569610265067656) (lf 126459138850916) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 16711622825) (lf 6376087635) (lf 68727732019261)) (node (lf 414364153214615572) (lf 1597507) (lf 141302345474257) (lf 3350935)) (node (lf 15503581351) (lf 1044949476249731208) (lf 136905372803241) (lf 98965710602256))) (node (node (node (lf 13355786375) (lf 13423370312) (lf 13355786375) (lf 13355786375)) (lf 132503030849681) (lf 123709085556881) (lf 132507192074449)) (node (node (lf 1677893651) (lf 16644923512) (lf 1677893651) (lf 1677893651)) (lf 16845873339) (lf 8389369933) (lf 1153060609606779068)) (node (lf 6509830161) (lf 15369576645) (lf 59380406698020) (lf 3309863)) (node (lf 128105521160329) (lf 5436448837) (lf 2056427) (lf 10201096216))) (node (node (node (lf 92919001325703) (lf 16644595832) (lf 92919001325703) (lf 92919001325703)) (lf 1466515) (lf 1728659) (lf 1007667)) (node (lf 47830433718279) (lf 8389107757) (lf 69825364451415) (lf 141304358756543)) (node (lf 1368227) (lf 98531217785703672605851654) (lf 60480052543526) (lf 3227973)) (node (lf 1925295) (lf 15906480269) (lf 139104396091597) (lf 12080930868)))) (node (node (node (node (lf 873787397950718084) (lf 12080971828) (lf 873787397950718084) (lf 873787397950718084)) (lf 15906349229) (lf 16040714383) (lf 110621361578709332567638062)) (node (node (lf 112161729912964) (lf 131955757547606) (lf 112161729912964) (lf 112161729912964)) (lf 12819308723) (lf 51682885550102) (lf 8389615707)) (node (lf 1269787) (lf 17114325167) (lf 1843297) (lf 1157564759124410592)) (node (lf 8412526037914533249156) (lf 360328107062231048) (lf 132506789404873) (lf 3342701))) (node (node (node (lf 13221666949) (lf 109963242962996) (lf 13221666949) (lf 13221666949)) (lf 16040583343) (lf 101553901283135817486237712) (lf 62129856946257)) (node (node (lf 7674638256168252833928) (lf 136354743648356) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 136901614280857) (lf 14832853147) (lf 68727664771132)) (node (lf 14966595727) (lf 811075) (lf 1153045214564941984) (lf 3178765)) (node (lf 97318121824421) (lf 745539) (lf 8855486620552901755048) (lf 117657408552976))) (node (node (node (lf 891803995215036551) (lf 15033983072) (lf 891803995215036551) (lf 891803995215036551)) (lf 797232803100295312) (lf 132505178546321) (lf 132507057660081)) (node (node (lf 3556974613) (lf 17047576702) (lf 3556974613) (lf 3556974613)) (lf 12550824091) (lf 16980353243) (lf 69827243663455)) (node (lf 6509830169) (lf 13758931077) (lf 130307766132901) (lf 3244331)) (node (lf 8560118005452542083208) (lf 7315497029) (lf 62129722662957) (lf 123155503644696))) (node (node (node (lf 92918464454789) (lf 17047249022) (lf 92918464454789) (lf 92918464454789)) (lf 33538661720085) (lf 14832787605) (lf 67076786634802)) (node (lf 18143619768341) (lf 8389107765) (lf 123710025195735) (lf 1153061709118554334)) (node (lf 29140078338053) (lf 113812943986823) (lf 131407277777095) (lf 3162443)) (node (lf 1417261) (lf 6376005711) (lf 139104127590573) (lf 1597603))))) (node (node (node (node (node (lf 548871) (lf 15302156388) (lf 548871) (lf 548871)) (lf 7315234853) (lf 7449862223) (lf 9298240007368015970476)) (node (node (lf 92919001391241) (lf 13422649416) (lf 92919001391241) (lf 92919001391241)) (lf 32988905898004) (lf 14094467220) (lf 1859763)) (node (lf 17593863946260) (lf 138551150198964) (lf 15101321431) (lf 141304359002361)) (node (lf 99517413531813) (lf 118211393151111) (lf 131407143297191) (lf 3342667))) (node (node (node (lf 4630585349) (lf 15033761888) (lf 4630585349) (lf 4630585349)) (lf 4228259887) (lf 53331750412305) (lf 140203907735759)) (node (node (lf 13892722831) (lf 126458870415456) (lf 13892722831) (lf 13892722831)) (lf 12349489318) (lf 14430126278) (lf 16980599003)) (node (lf 2214813717) (lf 4228259873) (lf 53332622934048) (lf 3187075)) (node (lf 11745435815) (lf 110514274869385) (lf 136905372803301) (lf 3342703))) (node (node (node (lf 2617319431) (lf 12080472116) (lf 2617319431) (lf 2617319431)) (lf 7583703087) (lf 132506252353743) (lf 62129789829168)) (node (node (lf 5570224147) (lf 131956831289446) (lf 5570224147) (lf 5570224147)) (lf 4228341811) (lf 1810525) (lf 139105067180253)) (node (lf 122058542678158) (lf 1613893) (lf 6913040483) (lf 3293467)) (node (lf 128104984289447) (lf 1925325) (lf 893035) (lf 131951059927056))) (node (node (node (lf 13745036271621) (lf 876611) (lf 13745036271621) (lf 13745036271621)) (lf 1466419) (lf 8855446076609906966672) (lf 9445818464107210014896)) (node (node (lf 12147925139) (lf 139654620758136) (lf 12147925139) (lf 12147925139)) (lf 8389107771) (lf 1135030266232520908) (lf 69827176546366)) (node (lf 123705863905425) (lf 56630151028807) (lf 1044961022799544484) (lf 3211569)) (node (lf 10994736881380318609442) (lf 15906513101) (lf 68726792429613) (lf 131951596797976)))) (node (node (node (node (lf 1335429) (lf 1925283) (lf 1335429) (lf 1335429)) (lf 12685025453) (lf 14966989007) (lf 62129856897103)) (node (node (lf 7379454317793297612932) (lf 138551887888456) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 101716973625493) (lf 52232641470535) (lf 17181909224)) (node (lf 101715631349909) (lf 8523341883) (lf 140202699612375) (lf 141304358969569)) (node (lf 125906229469349) (lf 8486430125394151096454) (lf 1071984270166769830) (lf 3277139))) (node (node (node (lf 10000343173) (lf 1925288) (lf 10000343173) (lf 10000343173)) (lf 7449600047) (lf 62128917192781) (lf 140203773452463)) (node (node (lf 44533509398537) (lf 136354475212896) (lf 44533509398537) (lf 44533509398537)) (lf 12416622745) (lf 6376104027) (lf 9372081034554964132026)) (node (lf 4093812749) (lf 34088887386144) (lf 141302345490641) (lf 3260675)) (node (lf 15503532199) (lf 8560226109437932765320) (lf 136904835899561) (lf 83572547584016))) (node (node (node (lf 4765048839) (lf 138550545711156) (lf 4765048839) (lf 4765048839)) (lf 11216124826914795126800) (lf 132505178579145) (lf 141303419363565)) (node (node (lf 14161240211) (lf 16107044971) (lf 14161240211) (lf 14161240211)) (lf 12819341499) (lf 68725987057741) (lf 139104127525053)) (node (lf 270361) (lf 11953940561512599404548) (lf 59930162520101) (lf 3326245)) (node (lf 97318121808009) (lf 1794243) (lf 1941739) (lf 10939990040))) (node (node (node (lf 9740205138888510980100) (lf 16107044931) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 12550840499) (lf 12470404365078690807826) (lf 9445818463007429755056)) (node (lf 12147925125) (lf 499765) (lf 53332690001999) (lf 141304358985919)) (node (lf 417827) (lf 56630687948871) (lf 56631493189671) (lf 3326271)) (node (lf 1925293) (lf 13758931085) (lf 139104396091621) (lf 1376291)))) (node (node (node (node (lf 1597575) (lf 16912769148) (lf 1597575) (lf 1597575)) (lf 11611185293) (lf 16040714439) (lf 69826438291535)) (node (node (lf 112709673787525) (lf 126458199326806) (lf 112709673787525) (lf 112709673787525)) (lf 828761849185206420) (lf 51682885648454) (lf 140754200363192)) (node (lf 101165338624136) (lf 17114325179) (lf 14967038159) (lf 141304224686305)) (node (lf 125906229436549) (lf 44535120453641) (lf 128108608659657) (lf 3342687))) (node (node (node (lf 11074117765) (lf 17047027838) (lf 11074117765) (lf 11074117765)) (lf 16040468655) (lf 62127843385361) (lf 9372026984762365821102)) (node (node (lf 7674566190327676371080) (lf 15301697636) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 16711622809) (lf 4501428942933745877018) (lf 68727731888189)) (node (lf 414364153214615564) (lf 565315) (lf 141302345474209) (lf 3178761)) (node (lf 127005338427527) (lf 647245) (lf 132506789159081) (lf 9664225296))) (node (node (node (lf 11208351879) (lf 14362001475) (lf 11208351879) (lf 11208351879)) (lf 97318390276241) (lf 132505178579089) (lf 141303419347177)) (node (node (lf 29138736029715) (lf 16912449643) (lf 29138736029715) (lf 29138736029715)) (lf 12819325107) (lf 12839492374438441861196) (lf 1139548160517701820)) (node (lf 794657) (lf 13490495621) (lf 55531914428452) (lf 3326247)) (node (lf 6789194545579406164104) (lf 6241787981) (lf 1941613) (lf 13087473688))) (node (node (node (lf 110511187370119) (lf 16912449603) (lf 110511187370119) (lf 110511187370119)) (lf 1482805) (lf 14698602707) (lf 811091)) (node (lf 1252013892092182534) (lf 1024061) (lf 69825364418639) (lf 140204578824415)) (node (lf 1466531) (lf 98531217821735768159698950) (lf 56631426072614) (lf 3293509)) (node (lf 1532067) (lf 8707854109071898083468) (lf 139104396091565) (lf 548899)))) (node (node (node (node (lf 1089541) (lf 1376323) (lf 1089541) (lf 1089541)) (lf 15906218125) (lf 1712209) (lf 110621361574202983892762670)) (node (node (lf 1216014781417381894) (lf 136353804124246) (lf 1216014781417381894) (lf 1216014781417381894)) (lf 12416606375) (lf 423386199232135190) (lf 8389615675)) (node (lf 1270064576834265106) (lf 2089151) (lf 53332690051153) (lf 1157564759124345056)) (node (lf 8412526040113556504708) (lf 40136872591368) (lf 132506789404841) (lf 3211631))) (node (node (node (lf 13221798021) (lf 117659824472116) (lf 13221798021) (lf 13221798021)) (lf 16040452239) (lf 101553901350691461298487312) (lf 62129856946225)) (node (node (lf 1204243) (lf 138553766936676) (lf 1204243) (lf 1204243)) (lf 136901614182553) (lf 16846151899) (lf 68726725247036)) (node (lf 14966841505) (lf 1614019) (lf 9445746397716005126304) (lf 3326221)) (node (lf 101716168335525) (lf 12175328519692063703106) (lf 9150634525732254580904) (lf 123154966773776))) (node (node (node (lf 1122313) (lf 15301640259) (lf 1122313) (lf 1122313)) (lf 1080961229026328744) (lf 132506252353681) (lf 141303419314385)) (node (node (lf 29138736029701) (lf 136355548954736) (lf 29138736029701) (lf 29138736029701)) (lf 16845856923) (lf 15101305037) (lf 69827243663423)) (node (lf 6509830161) (lf 15369543813) (lf 128108474179749) (lf 3260715)) (node (lf 8560118009301034123400) (lf 7315628109) (lf 68727060930637) (lf 125354526933016))) (node (node (node (lf 110510650499205) (lf 117661166649416) (lf 110510650499205) (lf 110510650499205)) (lf 270245118056103956) (lf 14161584277) (lf 2056419)) (node (lf 13745439023113) (lf 8389107757) (lf 140202833862875) (lf 1153061709118554302)) (node (lf 55528894341157) (lf 127008023060679) (lf 131407277777063) (lf 3195211)) (node (lf 3288703013) (lf 7449747535) (lf 130307497500845) (lf 13423108168))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 15436374118) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 4094009357) (lf 7449731087) (lf 9298226494919463764140)) (node (node (lf 110511187435657) (lf 15772221512) (lf 110511187435657) (lf 110511187435657)) (lf 99517816152213) (lf 120960373522580) (lf 1728691)) (node (lf 13745371906056) (lf 138551150198956) (lf 140202833862863) (lf 141304359002353)) (node (lf 95119098552453) (lf 127007486173319) (lf 1071984270166999238) (lf 3178833))) (node (node (node (lf 2483200005) (lf 15302197348) (lf 2483200005) (lf 2483200005)) (lf 7449485359) (lf 53331750395977) (lf 140203907735727)) (node (node (lf 11745222791) (lf 15033262176) (lf 11745222791) (lf 11745222791)) (lf 12752191654) (lf 14899929286) (lf 16980598971)) (node (lf 2214764557) (lf 4094042145) (lf 53332622835744) (lf 3195139)) (node (lf 96218610196615) (lf 114912455614601) (lf 132506789388489) (lf 3252619))) (node (node (node (lf 4764803079) (lf 15772057652) (lf 4764803079) (lf 4764803079)) (lf 3288702993) (lf 123709085573265) (lf 62129789599792)) (node (node (lf 10403094675) (lf 136354877866086) (lf 10403094675) (lf 10403094675)) (lf 4228341787) (lf 68725987057755) (lf 139105067180221)) (node (lf 122058542629006) (lf 55530505183301) (lf 15504023779) (lf 3178789)) (node (lf 128105521160359) (lf 1695939) (lf 909419) (lf 136349106503696))) (node (node (node (lf 40133852209157) (lf 1925187) (lf 40133852209157) (lf 40133852209157)) (lf 3959857203) (lf 1728595) (lf 8892402629997261095088)) (node (node (lf 99516071190661) (lf 139654889193596) (lf 99516071190661) (lf 99516071190661)) (lf 68723570860085) (lf 1826911) (lf 69827176415294)) (node (lf 1335331) (lf 56630687899719) (lf 1062975421309026468) (lf 3244337)) (node (lf 1433773) (lf 14027432077) (lf 110016382146554406048989228) (lf 136349643374616)))) (node (node (node (node (lf 1597573) (lf 16107462768) (lf 1597573) (lf 1597573)) (lf 11879686285) (lf 16040730831) (lf 62129856897071)) (node (node (lf 5167521805) (lf 139651399532616) (lf 5167521805) (lf 5167521805)) (lf 103915996881045) (lf 52232641470487) (lf 140754200363192)) (node (lf 828750302635262088) (lf 8523341871) (lf 14967070935) (lf 141304358904033)) (node (lf 125905424130181) (lf 8486466157489704943750) (lf 1071983720075411622) (lf 3277149))) (node (node (node (lf 11074084997) (lf 16107503728) (lf 11074084997) (lf 11074084997)) (lf 4058562945784431820814) (lf 53331750395921) (lf 131407143362735)) (node (node (lf 2951695242168969035784) (lf 138553498501216) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 16711622837) (lf 6241869907) (lf 2072701)) (node (lf 6241624085) (lf 4161142816) (lf 123710025113761) (lf 3293443)) (node (lf 127004935774343) (lf 1044945627757707400) (lf 128108474212521) (lf 10939924496))) (node (node (node (lf 9597689991) (lf 139650057355316) (lf 9597689991) (lf 9597689991)) (lf 97318524493969) (lf 114912724066449) (lf 132507192107217)) (node (node (lf 945853788618653843) (lf 16108052592) (lf 945853788618653843) (lf 945853788618653843)) (lf 12685107379) (lf 6510321741) (lf 1153060609606910172)) (node (lf 6509830169) (lf 13758963909) (lf 59930162274341) (lf 3211559)) (node (lf 101716168319113) (lf 1053962173398220994) (lf 1958123) (lf 11275534360))) (node (node (node (lf 84122371432583) (lf 16107724912) (lf 84122371432583) (lf 84122371432583)) (lf 12148170899) (lf 1761491) (lf 1007715)) (node (lf 810731505810817156) (lf 8389107765) (lf 69825498701911) (lf 141304358887647)) (node (lf 811043) (lf 47834057990151) (lf 61029808136231) (lf 3350935)) (node (lf 1433763) (lf 15906611405) (lf 132507057823949) (lf 1376419)))) (node (node (node (node (lf 1335443) (lf 17046683683) (lf 1335443) (lf 1335443)) (lf 15906218149) (lf 13893165199) (lf 69826438291503)) (node (node (lf 112711552835717) (lf 14362173526) (lf 112711552835717) (lf 112711552835717)) (lf 846776247694688404) (lf 51682885648406) (lf 2056315)) (node (lf 101165808427144) (lf 17114325179) (lf 17114587351) (lf 141303956250849)) (node (lf 6641602578041397330052) (lf 44535120437257) (lf 128108608659625) (lf 3178861))) (node (node (node (lf 13221601413) (lf 12080144436) (lf 13221601413) (lf 13221601413)) (lf 12819226791) (lf 62128917192721) (lf 9372022478413690945710)) (node (node (lf 7674638247921714299016) (lf 15772450916) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 101716973658265) (lf 14967087323) (lf 68727664902236)) (node (lf 414364153214566412) (lf 581699) (lf 1153045214564942032) (lf 3211529)) (node (lf 15503515783) (lf 745549) (lf 136904835670185) (lf 13087408144))) (node (node (node (lf 13355835527) (lf 14362894422) (lf 13355835527) (lf 13355835527)) (lf 132503030833321) (lf 132506252353737) (lf 132507057856721)) (node (node (lf 3556941843) (lf 16913358972) (lf 3556941843) (lf 3556941843)) (lf 12819325083) (lf 15101305051) (lf 1153060608667254972)) (node (lf 2214797329) (lf 125907571875973) (lf 59380406452260) (lf 3162411)) (node (lf 8560118009301034123428) (lf 7315529805) (lf 68727060930661) (lf 109961363914776))) (node (node (node (lf 110512261111943) (lf 16913031292) (lf 110512261111943) (lf 110512261111943)) (lf 33538661834789) (lf 14430134419) (lf 811059)) (node (lf 1252047976952643590) (lf 4094074925) (lf 12913288357932669026382) (lf 140204578824383)) (node (lf 1859747) (lf 118211393167559) (lf 60480052314150) (lf 3342661)) (node (lf 1925307) (lf 1695823) (lf 132507057627309) (lf 1597475)))) (node (node (node (node (lf 872488965) (lf 1597608) (lf 872488965) (lf 872488965)) (lf 8707709976289488437388) (lf 53331750412361) (lf 140203907735783)) (node (node (lf 9731956871) (lf 138552827412566) (lf 9731956871) (lf 9731956871)) (lf 12819308711) (lf 122609976631495) (lf 8523833435)) (node (lf 12550627475) (lf 17114325167) (lf 53332690051105) (lf 1157564758855909600)) (node (lf 1368103) (lf 43985364631560) (lf 136904835915977) (lf 3244399))) (node (node (node (lf 7231862348606289805445) (lf 123157382692916) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 8781505959783715618958) (lf 123709085573321) (lf 62129856716849)) (node (node (lf 1543675923) (lf 139653278580836) (lf 1543675923) (lf 1543675923)) (lf 1116994424494424216) (lf 14698569883) (lf 141304224768237)) (node (lf 104464343318670) (lf 1630403) (lf 1153045214564843680) (lf 3211535)) (node (lf 128104447402149) (lf 1695949) (lf 9150666052579047833768) (lf 125353990062096))) (node (node (node (lf 13745036271623) (lf 15302418532) (lf 13745036271623) (lf 13745036271623)) (lf 1080961229026328720) (lf 8855446076609906966728) (lf 141303419314353)) (node (node (lf 3556941829) (lf 138554572243056) (lf 3556941829) (lf 3556941829)) (lf 1548349) (lf 16980386013) (lf 69827243532351)) (node (lf 10805780625) (lf 8412634141899923931268) (lf 130307497435301) (lf 3309867)) (node (lf 8560118009301034107016) (lf 3984911095072614285324) (lf 68727060930605) (lf 126454038577176))) (node (node (node (lf 92919001325701) (lf 123158724870216) (lf 92919001325701) (lf 92919001325701)) (lf 32988906012708) (lf 14832672917) (lf 2056403)) (node (lf 18143619768329) (lf 139100906021045) (lf 15101321435) (lf 1153061709118423230)) (node (lf 55528894275589) (lf 118210990497927) (lf 128108608413863) (lf 3244363)) (node (lf 4094042157) (lf 6375989319) (lf 139104127393965) (lf 14362632278))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1252474c3670929 0xa8a475c36d09da 0x1a6437348ed84d6 0x23c633886e691df) (w 0x126a479c5130941 0x1a142c448f586ce 0x23e630586e491ef 0xd7a47dc67f0df5)) (q (w 0x120424185ed0076 0x23f623886a50d9e 0xf3a47fc0690211 0x125a480c50909fe) (w 0x19fc24149038cf2 0x1a8c36749058d9e 0x14041bb84a6920f 0x3b41aa84849213))) (q (q (w 0x243606d82809217 0x48a487c67905da 0x241a488c27304e2 0x212c426884f0e0a) (w 0x24560b081169227 0x120a48bc5450ae1 0x17b4483491981d6 0x20bc41a8833104e)) (q (w 0x24763d5877c9237 0x20c248fc6a30da5 0x442490c2b70576 0xc7c0fc492382c2) (w 0x249e382868c924b 0x11bc494c5170945 0x20f4496c84f1257 0x24c618e82a6925f)))) (q (q (q (w 0xa8a499c5b70d29 0x16bc2b04935863a 0x24e60d6858a926f 0x128a49dc37d0949) (w 0x19c4371493d8a0a 0x12024a0c495127f 0xaf44254943869e 0x1b42490c9211036)) (q (w 0x22dc0fc49458d46 0x251e0b88185031a 0x247a499c2b91265 0x1d0407a49498e12) (w 0x25361a784889297 0x1b524a7c4570a81 0xc424a8c4c50baa 0x254e33982670dc6))) (q (q (w 0x20ea4aac0eb1035 0x16dc349495781d6 0x256e2f686d692b3 0x21224aec0eb109d) (w 0x1e4c3c1495f81d6 0x25860f283bd0ebe 0x6a4b1c1ab0549 0x101c4a0496581ca)) (q (w 0xdfc00d44038806 0x7943998760880f 0x259e23784828ec3 0x15524b4c1ab054d) (w 0xc2c197496b8cee 0xab4158881a92db 0x25c610581f892df 0x21ce40888730035))))) (q (q (q (q (w 0x12924b9c2b11055 0x9cc00d497586fe 0x25e60d282a692ef 0x121a18ac31503f1) (w 0x101a4bdc2970d0e 0x5cc0ed4407867e 0x1a7c373497d82e2 0x260634382a492ff)) (q (w 0x25223afc75f03c9 0x142c29f498389be 0x182c374498582c2 0x262620a8636930f) (w 0x6b41c089770549 0x17d412b866c92ef 0x263647884969317 0x263e0b981750549))) (q (q (w 0x128a4c8c2ed0501 0xbec35d499388de 0x223a4cbc4d1132b 0x26664cb86990a2e) (w 0x20ec4b2c0ed12c9 0xfa444684851332 0x11bc25b83cf09c6 0x7e24cdc173110e)) (q (w 0x6a40e081bd043e 0x223435386c31042 0xf3c1f583ed1332 0x32441d8689097a) (w 0x120401d801b01ca 0x1a344c9899b0906 0x221c1c5846f0d26 0x15fc02c8173067e)))) (q (q (q (w 0x175c35e46c38b06 0x266e26886ba9333 0xeca4cec0870221 0x1aea4cfc41d00ba) (w 0xabc3e849a18d32 0x1b0424149a3856a 0x57419849a58d12 0xd4c2b249a78496)) (q (w 0x26ae06882849353 0x1a4a4d6c6730d75 0xacc3e749af855e 0x12524d8c57f0d26) (w 0x10c429349b389de 0x5544dbc4ef136b 0xef448e879c9373 0xc3c4dec6191377))) (q (q (w 0x27061a28398937f 0xcc24e1c4c50901 0x57429349c585da 0x272635186fa938f) (w 0x1c3ad87a70e51 0x159410b86049397 0x85c0ef49cd8ac2 0x7e24e7c6050422)) (q (w 0x175432449d18602 0x2756262848693a7 0xe624e8c2ff13a1 0x175435c49d786c2) (w 0x276e340870293b3 0x1ae24eec4d10a51 0x48c0a349df85de 0x278e1ae89cc93c3)))))) (q (q (q (q (q (w 0x1dfa4f2c5d70c91 0x19bc2a949e78f4e 0x27ae135829493d3 0xcb24f6c5f90ac1) (w 0x1cc24f7c6d505be 0x9bc06747318e66 0xc4c10981f88e67 0x9ac47682950526)) (q (w 0x27ce138868893e3 0x7e24fac6970dcd 0x1a9434449f784e2 0x27ee0bc828293f3) (w 0xf3a4fec4310a51 0x19ac332840b0bee 0x84433149ff867e 0xbbc1954a018cd6))) (q (q (w 0x28162bf868c9407 0x181e3318a010c0d 0x7e2500c15b1405 0xbbc1984a038d56) (w 0x1ae2504c15b140f 0x9041984a0b8bbe 0x283e06d810a941b 0x1a508c4370a4d)) (q (w 0x1e92394c72b0e52 0xf6c35b472b8ec2 0x2856120832e9427 0x5cc0d989f70545) (w 0x28661358290942f 0x7e250dc26b108d 0xc2c37241a98352 0x272e4e581e4943b)))) (q (q (q (w 0xe6250fc2af13d5 0x1d6c0f24a218862 0x288e33785508eb7 0xef2512c1490215) (w 0x10c4417477f8efe 0x28a62738702944f 0x28ae382870b11bd 0x28ac473871111c1)) (q (w 0x28b602e810a9457 0x51a517c2130525 0x1a9c34482db05aa 0x28c60ad852685ab) (w 0x1ec2519c2af1431 0xabc4764a3580d2 0x28e62fd8562946f 0x1a51dc6730dcd))) (q (q (w 0x1492391c7250e46 0x174c5014725829e 0x28a634b8a289407 0x1caa51ec6a30df9) (w 0x1b9c1168619061a 0x374085472b8dc6 0x2906033810a947f 0x290e0d689931045)) (q (w 0x48a522c4e709de 0x51c16a89a5018e 0xf241b089b308ce 0x122c1c58413082e) (w 0x26d441742d5867e 0x290c20986c302b6 0x1c442c1805905aa 0x6b44d88a05148a))))) (q (q (q (q (w 0x15fc349829d053e 0x1b044a183ce85ab 0x1a242e986890d4a 0xde441189b308ce) (w 0x1a4c14e82d506fa 0x15fc1b0833f035a 0x20d216aca050b06 0x1c1416a86c3835a)) (q (w 0x15fc4d742d5940a 0x13bc2628724934b 0x290e1ae8564935f 0x291610d82d3060d) (w 0xcaa523c31d0e05 0x92c1984a498616 0x29364d682809497 0x1a24527c2650501))) (q (q (w 0xa02528c4710d52 0x26b4529c0db05de 0xbbc52ac4d1135b 0x2966277852094af) (w 0x41252dc4c50a51 0x1a644cb4a5d81b6 0x2986277852494bf 0x149a531c2650545)) (q (w 0x10cc4e34a658866 0x6b416a8832938f 0x29a6268852494cf 0x11bc2518a6b89ce) (w 0x299c4d88a6d82b6 0x146c523871c94df 0x9044ec866694e3 0x1a640ad82ef0662)))) (q (q (q (w 0x146c16a871d106a 0x15fc2c289b10816 0x1a5c4cd49d994ce 0x16144ec870b14e2) (w 0x299c177841305aa 0x208c277883485ab 0x11cc13986889337 0x29c623489b293b3)) (q (w 0xb564d282d51035 0xb52539c3170e05 0xe2a16aca05035a 0x16416a833f14de) (w 0xacc4d2881a94df 0xa024d2c57f0d26 0x29444cd4a758ce6 0x10741d9834f079e))) (q (q (w 0x42c294852500ba 0x160c19f80db09a2 0x26c40ad82b306fa 0x29bc34982d505de) (w 0xacc41689a50afe 0xb56533857f0d26 0x15fc2c1c2b50d25 0x21405c42d585aa)) (q (w 0x26c615e8692934b 0x45a528c15f0171 0x175c35b4a6782be 0xb7416d868894df) (w 0x177c17c86b885b7 0xef448e879085bb 0x1aac539491d89f2 0x29ce125832c8d57))))))) (q (q (q (q (q (q (w 0x269215dc2bb0d25 0x7ac18449a584b2 0x184c3714305860a 0x29de157868e8613) (w 0x122253cc5050a71 0x17543224a7b868a 0x29fe237848494fb 0xbd4540c14d0661)) (q (w 0x1c340d688249507 0x1b0e16a8a050d86 0xa8a502c1490655 0x19dc2a94a85856a) (w 0x2a2633a8570950f 0x10d41cf4a8b8932 0x2a3e05180b8951b 0x162a548c60b0dc5))) (q (q (w 0x2a562c98a938a8e 0x129254bc62d03f1 0x11bc2524a9988ee 0x2a7623881229537) (w 0x1bfa54fc3590901 0x10d43d94aa18a16 0x2a962a285729547 0x18d2553c0590549)) (q (w 0x185c4b04aa9882a 0x19d42ba4aab8c2a 0x259619f8964955b 0x1a4a557c5470b11) (w 0x8dc0dc4ab18b3e 0x2ace34389810546 0x2a9255ac051022d 0x18242bb4ab78c16)))) (q (q (q (w 0x2aee33785709573 0x233a55ec0eb0529 0x1b8a55fc8870b62 0x211c4804ac18d32) (w 0xa3c2b349019072 0x2b16282853e9587 0x2b1e22285010a7d 0xa92564c5d70d71)) (q (w 0x44a565c4a50afe 0x1a4a566c117005a 0x3ac1494acf8b26 0x28c11f4ad185be) (w 0x2b560d982a095a7 0x155256bc4df0dad 0x1b4446b4ad9868a 0x8ce119897095b7))) (q (q (w 0x12124b8c0530b15 0x182c5604add81d6 0x2b86342829095bf 0x1a571c46f15b9) (w 0x1a6435b47318e62 0x2b9e0db82a495cb 0x512574c3670aed 0xc6c18a40a38146)) (q (w 0x2bae30486fc862b 0x1bf4576c2390541 0xa92577c6a30636 0x8de13588ed046e) (w 0x191a578c6a703f2 0xa52579c4350c16 0xc2c1534a2f945e 0x191257bc19f15eb))))) (q (q (q (q (w 0x18243814af98c16 0x2bf618a88ec95f7 0xd9c57fc5450ae9 0x175434b86d49603) (w 0x27c611b89f09607 0x2bbe1358aef13a1 0x2c1622b859b0761 0x120a583c215016d)) (q (w 0x151c2c34b0989be 0x2c3634c86e49617 0x280a582c3811609 0x2c3e38086ff0c4e) (w 0x279e1de89e70ee5 0x2c3a588c26b1269 0x249630f86ab124a 0x2c4e367867d0acd))) (q (q (w 0x280c0fc83170dfd 0x1ab62e986ac862f 0xe3a31bc5cf0c6d 0x173c319438f867e) (w 0xe3619f838c8c67 0xe2a2a4c3430a91 0xcf41af438b867e 0x6e60b981b886bf)) (q (w 0x180231ac5cf0c69 0x173430146018b9a 0x18162e686048c07 0x65a0ccc1710331) (w 0x5c40cd419782e2 0x6760b8819c8337 0x29124c4c5cf1311 0xab45884a458d8e)))) (q (q (q (w 0x8ce0b882329623 0x17aa554c5cf1551 0x17142f445eb8b8a 0x179e2e285e68bd3) (w 0x6820d1c16b0345 0xce4236416b82d6 0xd3619a834c8343 0xdca1bac33706e9)) (q (w 0x5a40c04373866e 0x11b62e3861a8303 0x18721a5c3350695 0x171c30c461b8b8e) (w 0x60e0b481828c33 0x27fa30ec2b312b1 0x17344e749ff83da 0x23f61e688fc939f))) (q (q (w 0x100a4bbc33f12ed 0x171c555440389ea 0x1cbe39780069557 0x1a393c727000d) (w 0x1d5c0f240078e5a 0x1d5e3ac81e48e5b 0xef20f2c75d03c9 0x1df41de47598ef6)) (q (w 0x1dee3c083bc8ebb 0xef23bec7830779 0x1e340d043bd8f0a 0x1cb63d4872c8343) (w 0x1d223acc7a90eb1 0x1eac39347498f56 0x1d5e3d587568e4f 0x1d2a3aec7ab0eb9)))))) (q (q (q (q (q (w 0x1e9c3a8474b8f4e 0x1dce3d387728ea3 0x792003c7a1000d 0x1e843bd41e58f42) (w 0x1ce63c987388ef7 0x1dd23a2c7930e89 0x1e4c3bc47758f26 0x1e063c9878a8ef3)) (q (w 0x1df2397c7930e5d 0x1dbc3b6477d8f26 0x1d363b7874c8edb 0x1cf23aac76f0ea9) (w 0x1dbc3b4473d8ede 0x1dbe435801a8ed3 0x6a1e3c3c70035 0xcf400d43418682))) (q (q (w 0x1e0e3fb801a867b 0x6a3c2c8690035 0xcfc00d43338666 0xd0e1a1801a867f) (w 0x6a1e0c3c10035 0x207c00d43cd879a 0x1e3642f801a8f17 0x6a3c9c8530035)) (q (w 0x21ec00d47a190ee 0x1ea6437801a8f4f 0x6a3d5c8570035 0x1f5400d47f790c6) (w 0x207e42d801a8fab 0x6a41cc8390035 0x641e7401b8f6e 0x1ede3fd83ce8033)))) (q (q (q (w 0xf3a007c00f079d 0x20343db4015802a 0x1dbe406876e879f 0x1e0a2a4c1770a91) (w 0x202c3c2478382ce 0xcce3fc83328f0b 0x1e2a1a1c1770685 0x20143c6478b8fde)) (q (w 0x1e4e3fe87928f1b 0x1e9a3d0c8150f41 0x203c3d447a79032 0x1eae3ff87aa8f53) (w 0x1f523dbc8070fed 0x200440f47d58f9a 0x1fee3f988388fef 0xa9a00dc7af0035))) (q (q (w 0xf0c47e47af942e 0x205633b82829017 0x207e00a800f0681 0x20e623988fb0c4a) (w 0x17cc41c8507103d 0x241423984710b9a 0x2c1240fc4df0906 0xd541a0483980ea)) (q (w 0x137c241848908e6 0x9a413389ca90a7 0x169c1a983b290af 0xbc0cc485b88ae) (w 0x21ca42fc295145e 0x234c00780150032 0x115c1ab83b290c7 0x114433148698b4e))))) (q (q (q (q (w 0x141c00a486b8bde 0x86c369486f89fa 0x19fc43dc60310ef 0x2414241848907d6) (w 0xc5415148fd89be 0x38c074878a9397 0x115c2da83b0942f 0x8041ed8960962b)) (q (w 0x2c5e2a985550b8a 0x2c6641d83671085 0x126c23583690e51 0x182c4214b1b892e) (w 0x92c1974b1d9092 0x2c860c58294963f 0x6ac1a04b2384d6 0x21ec3674b259302))) (q (q (w 0x141c222853690f7 0x2464239833c964f 0xfac43d4b298912 0x6b42c44b2b8902) (w 0x151c597c61f165b 0xd142434b318b52 0x163c30486e49667 0x27f259ac67d0d2e)) (q (w 0xb7c1984b3782b6 0x154c33786b69673 0x2cf621883a09677 0x1bfa301c2170c05) (w 0x13ac4bf4b3f8d46 0x108c21683bc92ff 0x12d634f84b49683 0x190a5a1c6dd0cf5)))) (q (q (q (w 0x19fc2524b458bb2 0x2d2606c810a968f 0x254629489510c91 0x3de07b80070e85) (w 0x2d2e3be87990bd5 0x1b4a5a6c4eb0a49 0x13245a64b4f8d4e 0x2d4601e835e969b)) (q (w 0xeaa5a9c47f0765 0xfbc3694b5586f6 0x2d66271894296af 0x218a5adc0ed0905) (w 0x128c5aec5150a1e 0x1cba5afc46f16b2 0x182c2b84b6181a6 0x2c0c3714b638a8a))) (q (q (w 0x543d34b038c86 0x190a5b2c8db001e 0x171c3214b678baa 0x3640484b698b8a) (w 0x190a048c133026a 0x175c2a841358c16 0x172c35c88d496d7 0x1a645644b6d8b8a)) (q (w 0x2dc6068848296df 0x14a25b9c5cb0d6d 0x1a7435d4b758c82 0xbd435d4b7785d2) (w 0x2dee25b84e496f3 0x2df611282270dc9 0x2dfe11282270dd1 0x17a25c0c26b052d)))))))) (q (q (q (q (q (q (q (w 0xf5c5c1c7590f2e 0x2e0a5c2c5c50402 0x2e1e1008b838b8a 0x1e1a3b1c72d0ec5) (w 0x10ee21d8b898eb2 0x1dda2f4c2010bd1 0xcd4014834b0e62 0x2b4e18c8ad29717)) (q (w 0x2cfa5c6c7071391 0x139c4c94b8f863a 0x2e4e2e485529723 0x5cc2e7823913a1) (w 0x2dce2e28b72972b 0x19ea5cbc1ff0d79 0x12c2ba4b998a9a 0x89c1118aa49737))) (q (q (w 0x2e7e2a28552973b 0xffc5d0c4050ae1 0x2e6e0248b9a9747 0xd2a3b3c7290ecd) (w 0x15142a84ba587a6 0x2ea620f877e974f 0x2eae3bf80d30e51 0x17142f487610f35)) (q (w 0x172c2e386e28bd3 0x2ebe3ba834a975b 0x2ec618686a10dcd 0x2e6a5d9c3dd0aa1) (w 0x11bc2434bb58a8a 0x2ee65d28556976f 0x1b8a5ddc5d50d9d 0x13c42938bbd87fa)))) (q (q (q (w 0x2e4e2e28b92977f 0x7fe2f281ff0d71 0x2e625e0c30d0655 0x288c35c46b18d62) (w 0x2e6620f839e9447 0xe825e1c03d0679 0x27a40ff4bc58866 0x3943c641ff8bca)) (q (w 0x6400a878c978f 0x8045cb4bc9801e 0x2f2e1a28480972f 0xaa25e6c92b11c1) (w 0xc2c3734bcf836e 0x2f0e0b88bc297a3 0x14945e9c4e7094d 0x2f5e1b08bd297ab))) (q (q (w 0x1b925ecc79f0c31 0xfa42724bdb8d42 0x18944e44bdd890a 0xc042fa894497bf) (w 0x28763048a1c97c3 0xcfa48fc707123d 0x1e642f34be38032 0x187c2c447998efa)) (q (w 0x2f061728bc097cb 0x2f9e31181b30b11 0x1eaa5f4c315167d 0x226400c800f002a) (w 0x2fb63b5831097d7 0x25825f7c46f0951 0x2d742534bf19762 0x2fd61a4839c97e7))))) (q (q (q (q (w 0x218a5fbc5450aa9 0xd1c1de4bf989c6 0x2ff61b084a697f7 0x2ffe220844d10c5) (w 0x120c24283e906bd 0x300e00580e51803 0x2fa2602c3c909c9 0x13142924be197c2)) (q (w 0x301e00a8bc297d3 0xfa4604c00f06bd 0x161a605c483090a 0x2de2606c6fb0cfa) (w 0x13ac3be4b7989a2 0x13ac3bf4c0f89e2 0x107c2934c1189e2 0x236c00c8b649827))) (q (q (w 0x305634c8b7896cb 0x251260bc51710f1 0x139c2934c198e0a 0x307620a87029837) (w 0x307e0ba81710521 0x2b92610c3610951 0xdfc5f14c23898a 0x543d44be386ee)) (q (w 0xcaa612c8cf0032 0xf4c2a84c2785ea 0x30ae34d86b69853 0x1282616c2f30661) (w 0x306c2504c2f8a2a 0x15262e885489863 0x18ca619c0e50909 0x2d5c60c4c358476)))) (q (q (q (w 0x306623b834096af 0x181a61bc4331461 0x138c4834c398c4a 0xc7c37e4c3b8be6) (w 0xc6456a4c3d8c4e 0x30fe388869095ab 0x18d2620c70b0d19 0x1a45e24c43881e)) (q (w 0xe641ff8526988b 0x31261558826988f 0x311a625c74d0301 0x18c0844c47883e) (w 0x313e5ce832e989b 0x15425d0c3651741 0xd7a628c3470bc6 0xffc1cc4c5387d6))) (q (q (w 0x315e1b2839898ab 0x9325d1cba30a4d 0x1740ec47638ec6 0xff41fc857098b3) (w 0x15425d1cba318b7 0x19ea62ec3350676 0x1e742364c5f84ca 0xcd41cc885098c3)) (q (w 0x91c1984c63866e 0x319e0d282a098cb 0x1622597c59d165d 0x1b0e36c85870d86) (w 0x1bb637682d90d59 0x29a2634c3530331 0x1d0c07a4c6b829e 0x31b60cf82a68e87)))))) (q (q (q (q (q (w 0x1a42637c6330df9 0x1c343484c718e26 0xcc1f8809a98e7 0xce05a80b9041e) (w 0x19121f8c413071d 0x14d42444c758bae 0x31e638a86ce98ef 0x1b3a63dc4df0911)) (q (w 0x14c1c64c7d8bda 0x25c6028897098ff 0x320615280510229 0xd02641c2ef1331) (w 0x104c1c64c8580ea 0x11dc643c4a50946 0x322e0378a669913 0xd9630683650ae1))) (q (q (w 0x323601e855d0331 0x662634c35518d1 0x323e14a8199945e 0x23a2648c5fb0da9) (w 0xa9c0cf8c93955a 0xd9c4778c958616 0x17c40c88562992f 0x326e2eb8ae49933)) (q (w 0x32762c382d50b11 0x1a3a64fc5470ac5 0x151c2b04ca18b4a 0x8ec5764ca38b26) (w 0x31a6634848895db 0x329607680e50f15 0x328254ac1b71529 0x2bbc3694ca18e22)))) (q (q (q (w 0x19a2653c6a30e0a 0x18443714ca9883a 0x3c407987309957 0x32b63bf83bd1636) (w 0xd8c201c4030811 0x15145b544098c22 0x32c62378480995f 0xa52659c3530901)) (q (w 0x115c3364cb598d2 0x32e62748524996f 0x13344fe4cbb898e 0xbcc5cb8330997b) (w 0x32fe2a38688972f 0x3306240803b0905 0x2972661c14f0a51 0x56c0824cc5829e))) (q (q (w 0x33260b0853a998f 0x1c02665c1550a49 0x8f40a24ccd8c4e 0x33462b88860999f) (w 0x288619a83371441 0x14f2669c1630a71 0x335e38a8cd588ba 0x161a66cc5d718b9)) (q (w 0x1e40884cdb86f2 0x337630f86fa80f3 0x337e19c83371365 0x338619c83370931) (w 0xcdc671c05d0739 0xe744284ce5866a 0x1894283870099cf 0x64007833299d3))))) (q (q (q (q (w 0x33b6387898499d7 0xe72677c4110289 0x65a678c335066e 0x22c08a4cf3842e) (w 0x33de1a9848499eb 0x1c0267ccaff10c1 0x14643804cfb8a16 0xd4c2b44cfd8c4a)) (q (w 0x3406176832a99ff 0x129261ec6a31879 0x2672681c4a30826 0x16c46204d0582be) (w 0x57c042810e9a0f 0x342e3828b3e9a13 0x1212686c59f0d19 0x120a687c48307d2))) (q (q (w 0xbbc13f4bdd97ba 0x5e412081d89a23 0x345630485709a27 0x1a3268bc46f1279) (w 0x164c3464d198b32 0x3476386868c9a37 0x1a3268fc385094d 0x336442e4d218e2e)) (q (w 0xce419b849499b3 0x349627385369a47 0x1a32693c5090a6d 0x15664828c7b0ab2) (w 0x30d637d8c350dfd 0x2942694c3530ac1 0x1ed44368259013e 0x1cc20e84330862)))) (q (q (q (w 0x34ae068828094a3 0xeca696c46f16b1 0x12ec2414d2f8882 0x52429244bf897e) (w 0x5441974d31898a 0xe041d74d338496 0x151c0d7858a9a6b 0x5341954d378702)) (q (w 0x318a69dc2f51a73 0x122269ec457083a 0x35060758d3f86a6 0x33aa6a1c46f1275) (w 0x5441984ceb802a 0x33ae4338cea9a8b 0x33da6a3c08110d1 0x151c2b24d4988e6))) (q (q (w 0x353628485389a97 0x21526a7c05d0221 0x1aa42614d51892a 0x103c3804d5389fa) (w 0x19fc3674d55881a 0xf841f284811aaf 0x356e0b085409ab3 0x15c2505c2f31415)) (q (w 0x191a6aec33b066e 0x18126afc24b086a 0x11d42514d618436 0x359607183329ac7) (w 0x35726b3c5a10d25 0xf8c6ac4d5d8c16 0x35a652d84809ab3 0x217a6b2c0e91ac9))))))) (q (q (q (q (q (q (w 0x1c1c61e485f8116 0x21943fa8762987b 0x1fd63838be08ec7 0x267e085899f0a51) (w 0x11042d383530751 0x18a43324be186ee 0x35b61bc83b09ad7 0xc2c6b7c1550655)) (q (w 0x1d420683aa9ae3 0x1d40884d73894e 0x1cc03f83329aeb 0x35e607589669aef) (w 0xaa26bdc3531961 0x3a408a4d7d8616 0x264c2098a9a9aff 0x128c25b84809b03))) (q (q (w 0x36066c08ceb08ea 0x21d417d89a1182d 0x20dc24084c509c6 0x305e2378ae30946) (w 0x36026c1c6830ac1 0xbc1994c17982e 0x1a1413980510aca 0xa926c0c2a3054e)) (q (w 0x33cc2b04d8584e6 0xeca679c6830aca 0xac440e4d8788ae 0x159406889fa9b13) (w 0x36041328685022a 0x26cc43c831d126a 0x21546c48339066e 0x2c4443c49fb982e)))) (q (q (q (w 0x27ec41b849509de 0x305c42a8339066e 0x362448a49fb90b2 0x20726c0c9fb182f) (w 0x58408980e31aee 0x27ee6c08d8913f6 0x20726c0c0e31a91 0x2c926c5c9fb0b5e)) (q (w 0x121408a847300fe 0x10d43da4d8d8ff2 0x288442c816518c6 0x36340718d77022e) (w 0x20726bbc81d10a2 0x27ec6bb886d0b52 0x274c36a49fb9b16 0x35de18e82a893a7))) (q (q (w 0x27ea6c5c30b0651 0x1c544ad49fb9b12 0x1ac39c87529b1b 0x1400180ad02d6) (w 0x17b438386ce8007 0x8ac236406b8d46 0x363e38286908e73 0x33e60cf81ad19f1)) (q (w 0x26cc43c8931103a 0x27ec42e8339066e 0x29fc42a49fb9b12 0x34c42404d9193f6) (w 0x36446b28053022e 0x11bc25184a509ce 0x27ee4fd88551b12 0x174673808b1039))))) (q (q (q (q (w 0x1202673c335066e 0x1c244834d3189be 0x339c60b4d9189be 0x27ee4fd8859182f) (w 0x44a673c1ad0549 0x362c1534d9382c2 0x1ed417a8a4a9b2b 0x17408b814902ca)) (q (w 0x21445108cf110b2 0x1ed66c489fb06a6 0x3362672cce5022d 0x16cc34947b58f6a) (w 0x8ac0018d9499b3 0x15c42ba8c63033e 0x1674428886119e2 0x3e419d83370b6a))) (q (q (w 0x318e19b8cf88007 0x75c18582410651 0x15540bc8c63054e 0x2074001833b066a) (w 0xbd46c487b510da 0x1ed652782a28007 0x344075830b106e 0x33c402e81150656)) (q (w 0x5244fd835310a2 0x27ec1a9885119ca 0x3624001885d05ea 0x33ac2868d508007) (w 0x1b3c273841907d6 0xce419b8b3f0dfa 0xa9a672c6a313f6 0x217440e82b118c6)))) (q (q (q (w 0x21b4510885106a6 0x21d44fd8ce50e0e 0x305c42c831d0006 0x18243158cd090bb) (w 0xcac273830b0e06 0x33ac0aa82ed0a4a 0x217426284e309b6 0x216419d83370d46)) (q (w 0xe0018875182e 0x21446b28a511039 0x5541a78d0f0a4e 0x143c273851519d6) (w 0x26cc42a846f0946 0xce419b800310f2 0xe60b885913f6 0x20dc15680eb13e1))) (q (q (w 0xe43387f90006 0xa5219cc5ab0b05 0x45a3fcc18d01c2 0x217c08a485d8116) (w 0x27ee3048a3c90bf 0x2f7a528c5030df5 0x8540cb4bdf8a0e 0x318e3c08752982f)) (q (w 0x27aa668c2ab0525 0x35da672c2ab031a 0x15c40cf860913b6 0x1f41d549db8aea) (w 0xefc2228c3880fb 0xe2460c4c398e1e 0x18d260cc4a70946 0x9b41484ceb846a)))))) (q (q (q (q (q (w 0x12b41de4291831a 0x187c2c64cf987ba 0x359601e81969aa3 0x5aa6c4c5610426) (w 0x36562b885750456 0xe626cbc5471271 0x177421486b707b2 0xe7c07f85269b33)) (q (w 0x5400c87d481ff 0x1cca6cdc7e3001e 0x7e2399c47301ca 0xc6418989d11922) (w 0xb5e16b81229923 0x367633f87091541 0x367e21f844b0029 0x1a0c33f8ac30da9))) (q (q (w 0x368618a8a3c9587 0x1b3c10d82cd03f1 0x3c6124da38da6 0x215c1404c25919e) (w 0xb5e16b814090af 0x1ec0c3825503b1 0x369e2fe85669b4b 0x250a6cbc5971b2d)) (q (w 0x36a6341894389ba 0x106e11e841b0c65 0x34e21b9c3f906e5 0x13144d04dab85be) (w 0x2c860768b209b5b 0x2e926d7c15514d1 0x39c59149e793ce 0x2c843c14b238556)))) (q (q (q (w 0x9ac15281ab01ca 0xc6415347838556 0x2b642434ba5834a 0x19ec262846715b3) (w 0x274440986991342 0x5a4404816702da 0xa4c5d282df02de 0x339440182ab04d6)) (q (w 0x24d440b41678f06 0x59e155826b02ce 0x5be155826b1641 0x1e0e38184e7092d) (w 0x125a401c1b3155d 0x59c3f64809927e 0x1fb622c83b282cf 0x33da409c6870529))) (q (q (w 0x187c51e481788de 0x2abe5ba8330927f 0x2dd62ea82df0da9 0x14a43248331098a) (w 0x36c6125843702ba 0x2a426d9c3db0731 0x13bc5484db589ce 0x13bc3714db78d32)) (q (w 0xadc6844db98d32 0x52e0a5810a9b77 0x24e42c484150715 0x36fe15986929b7b) (w 0x29ea6e0c2b518e1 0xbb413f4a7b81a2 0x5b40b387f102d2 0x11cc08f80ce82cf))))) (q (q (q (q (w 0x5b61278a8e82d3 0x1c923f8c40d0a81 0x19c44d94dc389de 0x18da6e2cbbf07f2) (w 0x371e332866d081e 0x37262f984510cd9 0x35fa6e5c46f1611 0xc3e94dcd80fe)) (q (w 0x1f4e383893e8007 0x336249fc70f164d 0x171467c4b278562 0x1fe615b87f899b3) (w 0x2e12405c4db1015 0x446444b858c82 0x2d5e3518b569913 0x207a61cc3cb1871))) (q (q (w 0x3ac594481f8e1e 0x2d2e2e28b4a9653 0x7fa653c2af194d 0xefc60241ff83fa) (w 0x30b61248c2c980b 0x32d2204c4f50811 0x79c1314cb5945e 0x9bc3fc426184c2)) (q (w 0x1fe62398c0284c7 0x10225abc70516ad 0x2243e344098842 0x1dc4394c039062) (w 0x3645b04cf99062 0x646034b6182ce 0x1dfc3b9834a980f 0x37460bf82829b9f)))) (q (q (q (w 0x33526e9c7091391 0xacc3474cd58e1e 0x375e2a486889bab 0x12626ecc2af0d21) (w 0x376e1b3846b01e2 0x1d9a6eec5b31ba9 0x1d8e0b3824d0ec6 0x1d9e01e855d06bd)) (q (w 0x15146efc3670ae1 0x378e2338b329bc3 0x2f226f2c4950732 0x1a8c3444bc9916e) (w 0x17d418086d69bcf 0x37ae22b85369bd3 0x125a6f6c04502d5 0x13a42348def81e2))) (q (q (w 0xd2c3b887590e46 0x6ac0ed4df182ce 0x1e4427b4df380e6 0x21e446c8df58eba) (w 0x37e61b384989bef 0x19d41a385d90aa1 0x3ac0cc8abc9bf7 0x37f60a985288333)) (q (w 0x2e7a6ffc4d10d79 0x27a45644e018bae 0x175c09a49e98bae 0x163c2e78a96826b) (w 0x10dc2198888952f 0x3c00c801a9c07 0x14ea702c7c3002a 0x1c144e447f18fe2))))))))) (q (q (q (q (q (q (q (q (w 0x88c11586469c0f 0x32ae3388caa9c13 0x190c32382011695 0x68625981a09c17) (w 0x1aea668c26b19a1 0x55c6324e0d85e6 0x383e02984a698cb 0x154c1ed85db12c1)) (q (w 0x1f2708c1670aaa 0x13cc371407d86aa 0x13d44b04e138d3e 0x2e3a70ac16709e6) (w 0x1a0c2434e178e12 0x149c1ea85249c33 0x3876388868c9c37 0x2aaa395c1670e55))) (q (q (w 0x59c58b4aab82ce 0x1c8e0b38722962f 0x1c9a003c167000d 0x59c398472782ce) (w 0x1ca60b387288e63 0x1d7a397c1670e5d 0x59c3b0475f82ce 0x1d6e0b3875a8ec3)) (q (w 0x1d5a396c1670e59 0x59c0f2475782ce 0x2c6e0b38b1a83cb 0x2fc207bc16701ed) (w 0x59c4b04bf182ce 0x2e2e0b38b8a92c3 0x17a25d5c1671755 0x59c65645e982ce)))) (q (q (q (w 0x59e0b38856995b 0x77242bc5ad1b7d 0x377270fc0730356 0x1dec3c74e218e22) (w 0x388e397875e8f1f 0x3896397875302d5 0x1e7a713c0bf1736 0x10041b486190e52)) (q (w 0x2582714c8e91366 0x36fa715c43b048e 0x23dc1524e2d8b42 0x38c615a8ab09c5f) (w 0x151c0d685970b11 0x38d604487ac9c67 0x38de10b820b0ccd 0x1cd603687230e69))) (q (q (w 0x38e63ad875102d5 0x1fda71dc4310c8d 0x22a400c800f002a 0x38fe39883bc9c7b) (w 0x2582720c4770945 0x1af434e869b0bc6 0x1a043674e438d76 0x1a142d185889c8b)) (q (w 0x6a60b981a89c8f 0x129a066c0cd1539 0x190a54ecc19071a 0x392630886e307f6) (w 0x392e27a83630929 0xc0a4a5c7271295 0x59a726c1e703e2 0xa14079802303fa))))) (q (q (q (q (w 0x2fb2727c1050216 0x5f413f4bed83ca 0x394e1558a189ca3 0x395627684e90efd) (w 0x27da72bc2270c31 0xa9c15189f7834a 0x27dc4e54e598566 0xc5438149f7854e)) (q (w 0xd5407484889cb7 0x122401683aa9cbb 0xaac5904e5f86aa 0x398e34c88f89cc3) (w 0x1b42732c1ad0b1d 0x34a2733c5cd0ba6 0x14c1c54e698b2a 0x39b62c885889cd7))) (q (q (w 0x173c0db8aa70b1d 0x45c3f14e6f8ba2 0x399e73388d69ce3 0x34a62e885cd1a51) (w 0x10e263ac60b18e9 0x13bc27a83d71712 0x2be440486471c26 0x39ce43385c30c16)) (q (w 0x241a5fecbfd0aed 0x177c4b04e7589be 0x39e633b8dde9cef 0x2d8a5c5c0d51715) (w 0x16bc6944e7b86c2 0x174c23786889a53 0x39fe1358e7d8ba2 0x2cb62e785d11659)))) (q (q (q (w 0x35962b18d650ac1 0x159a0ddc1bb0ac5 0x168c12e4e8186ba 0x3a0e0f981ed0b36) (w 0x97a742c0e30229 0x1a22743c3b108b2 0x3a262e885d308ce 0x2dc62338b710501)) (q (w 0x291a745c2f50651 0x3a362e785d309ce 0x3a3e01d80c7067d 0xcc416f82f51ccd) (w 0xab455e4e918482 0xab40cc4e9384d6 0xbbc733419984d6 0x251c2b14e6785be))) (q (q (w 0x17340fb81f3116e 0x55419741f78ba2 0xbb419449478616 0x211a74bc2411d2b) (w 0x11bc6984e9985da 0x3a761cc83451d37 0x3a7e26f846f1981 0x6b4750c9810945)) (q (w 0x3a8e4168b2d03a2 0x9ac1858e95108d 0xe2c7378ea5854e 0x163c74181d11d46) (w 0xf2c2e781ad165a 0x39be41682410ba2 0x236c19486f31ccd 0x9ac18588470dce)))))) (q (q (q (q (q (w 0x20b41208ce7054e 0x12543388e6f09ce 0xd84273882d03a2 0xe2444c80591cde) (w 0x2b2a379c82d165a 0x6b459681d11d4a 0xf2c379838b093e 0x127e737882d0482)) (q (w 0x1bce2e885cf1cc9 0x3a0c5964e65905a 0x127e4168e65093e 0x3a1a732c08b1229) (w 0xbac7284e6f962a 0x211a741ce391ca3 0x39ca743c8d705de 0x19bc6ef85710926))) (q (q (w 0x233c30588f90dd2 0x230c12087c304b2 0xac41534ea3893e 0x2a2c1b38e729d4b) (w 0x127c461860b0482 0x3a9e0a687e29ce7 0x72c13f82650541 0xca4185856302f2)) (q (w 0x9042e885cd05da 0x3aa675287e28397 0x3ab61858eab82b6 0x173c2e985030e05) (w 0xaa434384a28a07 0xc2c75688a90a0a 0x90417683290662 0x2a942ed8e389d5b)))) (q (q (q (w 0x39cc3058af901e6 0x55c3e18259119e 0x3a943f182ed0662 0x9042e1830d061e) (w 0x39ce185849f1186 0x236c757c50b0e05 0x173c2e9830b1ce6 0xcc2739c2411d2a)) (q (w 0x3a5c18582ed1d56 0x3ab444c8e731152 0x72e12081cb116e 0x39ce155826b0541) (w 0xaac74ac26b0549 0x154a0e5c1cb108e 0x2942101c2030412 0xca2528c5cf0ba6))) (q (q (w 0x8b44b04e9785de 0x3ab618e8ea49d57 0x28c2758c8f111d1 0x282446b4a3189de) (w 0x90438b87111152 0x211c0f981ed04ba 0x3ace0ad832e9413 0xc2c4e28a1b0551)) (q (w 0x3ad61208149065e 0x20b275bc26b1d31 0xd9c64941cb8396 0x3ae618e86fc9927) (w 0x174c37e8241128d 0x175c46b49478b9e 0x3aee2d68705116e 0xa8413589c5108d))))) (q (q (q (q (w 0x55450a830b0482 0x7b40f9825d03a2 0x251e0e589470cbe 0x28560b280eb0225) (w 0x90450a8a830fc5 0x3aba50ac70911ae 0x3af618585cf0ba6 0x285442382ef0652)) (q (w 0x97c12e88d703a2 0x7cc0f6865f0e12 0x251c45481cb0482 0x2a8618e8aa0942b) (w 0x33ee2e7830b19f5 0x235a75fc14d065d 0x9042e68e751d16 0x251c4548a1519f6))) (q (q (w 0x31c471d88a8928f 0x7441208c7511ae 0x16dc44385ad116e 0x20b42d988cf0c16) (w 0x230c4a388db0396 0x56c7384a15893e 0x1b447434e718292 0x17342e98ea1055a)) (q (w 0x23bc56d4e7585be 0x56c3f18e7509ce 0x17342e98ac51152 0x7b412e86610cbe) (w 0xcbc0a481cb03e6 0x236c120832905be 0x31fc0884ac5928e 0xa04068899d094a)))) (q (q (q (w 0x9ac42382bf1cce 0x3ad415482650d0e 0x197c562830b15ea 0x7cc0f6825b04ba) (w 0x285424f81cb0796 0xca475b82a484b7 0x90412d81d115ea 0x2b44194425b8396)) (q (w 0x3a8c416499d8482 0x26743f1832f02ae 0x236c12082a70616 0x267612d8899128e) (w 0x3a4250acebf0fc5 0x9743f1865f029a 0x7b44ce81d1055a 0x22a24cec1cb03e6))) (q (q (w 0x268446b4ac582aa 0x2b142a084c509be 0x236c12083310292 0x197c3308e67128e) (w 0x19860e5899d108e 0x2ac0e88af51d45 0x7b4330825f04ba 0x251c46d81cb03e6)) (q (w 0x2262330c25b1132 0x2ac12e825b1d46 0x236c0f681f304be 0xc2c75440ab928e) (w 0x904198832902ae 0x96e41682590f86 0x197c12d8e671435 0x2aa12dc1cb0cc2))))))) (q (q (q (q (q (q (w 0x20b40e8825b15ea 0x70c0dc40ab8396 0x16454d41c380a2 0x16425241cb8372) (w 0xe3428b84a884b7 0x127c05583cb04b6 0x7140dd425b88de 0x67c7468c928377)) (q (w 0x198624f88c30156 0x2ac2e885cd0375 0x96c33088988377 0x6ec416425b910e) (w 0x2ac0cf8b01116e 0x198624f88c3110e 0x19844a3cd171131 0x131437089ee933b))) (q (q (w 0x198c29485270e36 0x1f0c230843302ba 0x2a9430588cf04b2 0x174c0e281bb116e) (w 0x17341e583c50b9e 0x1a2c055819f0482 0x230c443899d1152 0x72c12d88db093e)) (q (w 0x127c0f986611132 0xd84737425b8156 0x70c0cf81ed15fe 0x2ac0e2825b03e6) (w 0x6ec45b849f1186 0x1d843d24661905a 0x8b44f7c46d133b 0xcc419782c30406)))) (q (q (q (w 0x1f0c12f815d0c72 0x9042e181f303da 0x2bfc55284010a8a 0x6ec45b86611152) (w 0x67c24f88c3105a 0x123433d42038156 0xb2416284f904bf 0x1d744b0832d0f22)) (q (w 0x149c4a884ad05be 0x219c2e185d30a52 0x2a9430784010482 0x17642ed83b1083a) (w 0xd145b588d70aa2 0x7cc0e1825b075e 0x19844548aff06c2 0x233c055819f038a))) (q (q (w 0x22dc2a2820304b2 0x127c461882d0376 0x70c33088a91ce2 0x20b40e081f3093e) (w 0xb9419641c18156 0xf743708aab1706 0x14a42938205095a 0xd1420e85550aa2)) (q (w 0x219c0ae83af0762 0x96c0f981c30482 0x2bfc1b086150a8a 0x182c46782590f86) (w 0x2ac0cf81c5154a 0x230c0e081bb116e 0x22a2101c82d093e 0xd844678203162a))))) (q (q (q (q (w 0x7045528aff0c16 0x96c41681bb116e 0x7cc05581c3033e 0xe320ddc49f1186) (w 0x5e413f41c180b2 0x80e30789608387 0x7140dd8dbf11a5 0x197c34941c58156)) (q (w 0x234c0f981ed04ba 0x282212dc1c50376 0x160c3f1825b055e 0x9740dd88d30cbe) (w 0x96e0f981c503da 0x96c0dd868d11a5 0x13e615a869084b7 0x22dc0e58b011131))) (q (q (w 0x230c12d85a5157e 0x7b412e8639033e 0x127c05581f3038a 0x1ae2055c1bb11a6) (w 0xac6f841bb8d32 0x1a4c159882c838b 0x7ce397875283db 0x5e4142425b9b2a)) (q (w 0x127e1b38b6284bb 0x377a32fc30b1cc5 0x2962330c8e90cea 0x134459b47918862) (w 0x1f0a504c88711a7 0x5240ae8119010a 0xbbc42380eb0a52 0x1f8c26884310d7a)))) (q (q (q (w 0x221c467882d1412 0x10c460d89929413 0x22a450488d69437 0x16dc3868d8f1d76) (w 0x20b434885b3119e 0x286c44c4a0983da 0x1c4c4548155136e 0x233c3488a0911b6)) (q (w 0x20b42db88870b66 0x2bd473149b783da 0x235c552819f14b3 0x282446d860b136e) (w 0x16cc46188b7119e 0x7b441685a10b5a 0x26de2188a3083db 0x28262ed85d912c1))) (q (q (w 0x7b2518c4c50d6d 0x22620f6c82d0566 0x1a4528839f06ce 0xf2c1e287c308c2) (w 0x22621e2c887083a 0xe40cb43cb894e 0x29462778c9688c3 0x9a408380c50cf5)) (q (w 0xe841a4872901aa 0x2b1606e8dd0957f 0x1b8a568c26704fd 0x1c0a56dc4f10c2a) (w 0x174c177832b0616 0x56c4ee4b158b9e 0x199c20e87e31837 0x233c05585cd0b9e)))))) (q (q (q (q (q (w 0x1d9461b824c98ff 0x131c58a875d09ce 0x7fc6288ba31c86 0x170c2d488b70a8a) (w 0xcac11288cf10ce 0x1f8c0ad82ef0662 0x39fc42341ff905a 0x3a3474488e8962b)) (q (w 0x211c58a889904d6 0x146c38d8c7f03fe 0x2cb20ffc1ed0d5e 0x230c4168c378b3a) (w 0xf2a0ffc8cf03fe 0xf2e1cf836106ce 0x1a41e58b2d1185 0x1074296845d0f86))) (q (q (w 0x2ac2e685cf0cce 0x4245da8abe8797 0x1d5c3b2824d00d2 0x2f041988b7d0eb6) (w 0x17942a288670b86 0x2afe34c82ef0d72 0x19c031810102cd 0xd9c6f0839f0c2e)) (q (w 0x2afc0a48a791132 0x268426288670b86 0xbbc34c86b90bca 0x28fc5da872e8203) (w 0x10f413480690212 0x1d7c25787810cf6 0x2f041988b7d12c2 0x17942a288670b86)))) (q (q (q (w 0x53434c82ef0d72 0xbbc4d0810118b6 0x4062a28c511152 0xe7c033806304b5) (w 0x2c5444c83671bb6 0x36523c0c54510ce 0x18c1ca843d18c6 0x151462d8c5100d2)) (q (w 0x185c1a48e2698c7 0xd9c5808de1073a 0x4240858b151132 0x22dc2a2886718c6) (w 0x11a42798494962b 0x53458a4c6386ce 0x230c45b81010f02 0xf2c32e859d0b52))) (q (q (w 0x233c454870f11b6 0xf2e39687968203 0x10f232ec26901ed 0x404416443d9712) (w 0x22a2080c7e303fe 0x199c20e84571836 0x2ac2e685cf0b6a 0x233c080882d110e)) (q (w 0x11743e141018fc6 0x7fe0ad81571152 0xf1446d8abf0f01 0x221c0ff841d08ba) (w 0x22dc2ce88c30b6a 0x1994334882d0b52 0x233c2e685cf0156 0xf144ee88a8878b))))) (q (q (q (q (w 0x404334841d03fe 0x233c05585cd0b9e 0xf6429441018fc6 0x22621e2c4270742) (w 0x149c27787819722 0x221c2da8667083a 0x2afe05585cd0b9e 0x1ca41a480270aa9)) (q (w 0x4240858bb5017e 0x365258ac54510ce 0x18c23787511842 0x219c2e18c11162a) (w 0x13bc44c84e70a8a 0xd1c5d985289713 0x39f444c4bb3884e 0x19ec4748c2184ca))) (q (q (w 0x12c629284b1095e 0x2c5403183951b29 0x12c43be877f0ea6 0x2e8c5d98b890a4e) (w 0x56c43385c30a8a 0x13bc610827e8963 0x211c0bc852705da 0x199c0fb8563083a)) (q (w 0x17342e788b70b52 0x230a0fbc0ab0ba2 0x2afc0fb84b1186e 0x22a40ad870711b6) (w 0x7de46788d70e2a 0xd141b38e9b1131 0x1f0c03483a1073e 0x1b3a258c41d08ba)))) (q (q (q (w 0x12c44548529098a 0x10740ff88871186 0x199433485b50b3a 0x40446b882d03ee) (w 0x17342e785d3119e 0x2f6a080c7e30156 0x32ac24a41f7861a 0x116429c41ff87f2)) (q (w 0x2afe3b08b408963 0x2c5646d85cd1b21 0x1ada5c4c31d1d5d 0x2d02610c69b095a) (w 0x30de2928527098e 0x31fe07880f30e61 0x325e34e82e70d71 0x32ae46183610de5))) (q (q (w 0x11a45488df1892a 0x1a7e41681010d3e 0x230c721c5a31659 0xf5c2148af9110e) (w 0x176471988b69ccf 0x182c30889611186 0x173c32486470412 0x20b408088670b86)) (q (w 0xbc473389609cdf 0x3a9c1988e6f03fe 0x40443385c30d3e 0x7fe186830f105a) (w 0x236c67dc70919f5 0x37c20ffc8a903fe 0x40437488f10c16 0x364446d4e67905a)))))))) (q (q (q (q (q (q (q (w 0x22a42e681ff1cce 0x3a7444341ff91ae 0x2cb437985a306c2 0x404323860b1186) (w 0x3a62733c8d7105a 0x17aa737caf50556 0x182c57c8aa507ae 0x39bc0cf81ad1186)) (q (w 0xbc43b0879b1cce 0x4042e18ea70662 0x236c186830f105a 0x226450a830b0a06) (w 0x15ca0ffc8a903fe 0x202433780f31c72 0x258250ac60b1522 0x221c24a84091bf6))) (q (q (w 0x38cc2d18361116e 0x28544618b2d0de6 0x170c2e7830d0d3e 0x1f8c416810110ce) (w 0x1bce67d88db0d3f 0x2ec44788a151be1 0x1f8c41681010b86 0x92412286f3162a)) (q (w 0x23b2379c8d70202 0x1bcc4a34a158556 0x1a7a0ffc8a903fe 0x40434c830f1416) (w 0x1a7c75e88da8d3f 0x2e2234fc8a903fe 0x23bc46d85cf0ba6 0x7fc454869f0de7)))) (q (q (q (w 0x251e0d682a68d3f 0x2bd417782ab108d 0x6b471988b71592 0x20b42e78a911186) (w 0x140c46d86990202 0x1a7c44c88a90616 0x1bcc454450383fe 0x190a0ffc50303fe)) (q (w 0x712281c6470402 0x2a942a88571009a 0x219c2e18b9f0a8a 0x18fc3208d29116e) (w 0x226436a82df0662 0x131470d85cd0ba6 0x221c41684230a4a 0x1f8c0ad85270862))) (q (q (w 0x1dba0e2c1ff0202 0x11bc4ec89751982 0x221c72188c3038a 0x149429384c50862) (w 0x20b42e885d302b6 0x235c3f181ff0202 0x173c2e98eb8838b 0x31ac0ff469f91b6)) (q (w 0x1bea0e2c1c50fc6 0x7fe2e785d30e12 0x38541ea83dd0c85 0xc3475383310492) (w 0x219c2e186e1061e 0x221a379c1c50202 0x3cc429810900c6 0x37406a87290082))))) (q (q (q (q (w 0x170c4068e4f01a2 0x173436a82df10ce 0x211a433c5d309be 0x9243ad8867142a) (w 0xc3c1868ea70662 0x20b408085c30616 0x139c0ff88db0fc6 0x173436a82df038a)) (q (w 0xb2a0ffc5d309be 0x34e22e1c6a104ce 0x137c36a82df03fe 0x22a446b85cd0ba6) (w 0x9143af41ff8fc6 0x7fc4c988988fc7 0x236a0ffc1c509ce 0x2264433c4ef1d1a))) (q (q (w 0x2e440e248d7838a 0x7fe0ff88d7142b 0xb7c45b817913d1 0x9ac6688ce5052a) (w 0x4040ff882d0556 0x6ac52482a68203 0x3984072876f05ea 0x20b4155826b0202)) (q (w 0x4064238ea703fe 0x177435b83d50c85 0x7fc37989a0916f 0x1bcc38188da8de7) (w 0x174c177832b0616 0x22640e284e70b9e 0x406753810103fe 0x4020e2c3fb18a9)))) (q (q (q (w 0xc343af4101942a 0x2aec47c41ff861e 0x2bd447c46f38c16 0x38c08048d7833e) (w 0x404158882c942b 0x1cc50a876e9577 0x20b408b8acd0226 0x22a408081611576)) (q (w 0x28563aa816a9153 0xa9c55dc19f0aed 0x2cb60fe827e962b 0x116c293815d0f85) (w 0x2e2633388a9083a 0x15ca62ac1551151 0x182c5488cfb8cde 0x251c0cf88c31a53))) (q (q (w 0xac445484ef1d4a 0x32ac4d94df18202 0x37c418588f1130e 0x2e226f8c8a909de) (w 0x2ac2e685cf0b6a 0x67c64988c28157 0x4041588ea5128e 0x26cc4748caa8b9b)) (q (w 0x221c2e6830b11e2 0x13bc6f888cf0156 0x173646d882d1152 0x34242e7c0d11321) (w 0x2c923e1cdb10f86 0x174c591868908e6 0x40415885d1101a 0x1f0a406c82d04d6)))))) (q (q (q (q (q (w 0xac42e9893504ca 0x20344238101105a 0x1b6434f8707119e 0x3ab22e9c5cd1152) (w 0x230c4438c93033e 0x174c3908b2f0156 0x7b408085d1105a 0x173436c869f10ce)) (q (w 0x14a2055c8a90a36 0x8b42b941ed82aa 0x315419545cd8452 0x34403f81148ba3) (w 0x9cc0d582810ede 0xac415182a704ca 0x20344238101105a 0x332a2e8c5d10616))) (q (q (w 0x4046bc85d3898a 0x211c45480ab1132 0xeaa080c5d105da 0x2ac3c045d1883a) (w 0x15c0a040ab8202 0x1a7e0ab8b1e8203 0x385a3b7c2f103fd 0x4a419447818a16)) (q (w 0xdc424c47c3865e 0x2b02406cc7f0e62 0x13d424a882d8802 0x219e2858cd4908f) (w 0x1f4a443c70f1069 0x179435c4899863a 0x1b5434b86e29153 0x233e34e86b89187)))) (q (q (q (w 0x192246dc6431199 0x1e0442749478496 0xa12591c84d107e 0x5f41424b8985da) (w 0xbcc4544c5585d6 0x32ae22b83a89153 0xa9266ac4fd1b35 0xb944674df1855a)) (q (w 0xc2c34282a89c2f 0x34a457b89869c87 0x2bc60558af095ef 0xa8a727c1b70b15) (w 0x37c2730c69717a2 0x172433d4df184d6 0x166c6a84e678b96 0x39c604f805a9cdf))) (q (q (w 0x1a8635082c30dcd 0x39d64518781117d 0x39f62f685a70ad1 0x22aa568c2e715a1) (w 0x2e3a73fc7090e0e 0x1540dc4e878e0e 0xb7c12e8b1280ab 0x3a2e16f825c9d13)) (q (w 0x3a262f68e8912b5 0xd62b38035182d 0x305e0ba81730541 0x39b62a3861f1cd9) (w 0x3a3641f87151091 0x1582748cb110fb5 0x18b46e94e998cfa 0x3a762c885609ba7))))) (q (q (q (q (w 0x213c4218e6d1091 0x17ec0cb4e6d9082 0x4bc095832a9d47 0x3a762a38e9c9d4f) (w 0x278a0fcc0ab03f1 0x2ac3d749e38156 0x27c605589f08f5f 0x181a4e6c0ab1399)) (q (w 0x2ac49246078156 0x8ce0558232924b 0x274218ac0ab0629 0x2ac18b49d18156) (w 0x2bbe0558aee862f 0x272a57ec0ab15f9 0x2ac00749cb8156 0x560558014801f))) (q (q (w 0x21ba00cc0ab0031 0x2ac3fa486f8156 0x302e0558c0a8feb 0x329a604c0ab1811) (w 0x2ac5f14ca78156 0x32460558c9097c7 0x36826d1c0ab1b45 0x2ac6cf4da18156)) (q (w 0x301e0558c069b3f 0x396a72cc0ab1cb1 0x2ac0d44e5b8156 0x2ae05589f68353) (w 0x190c32482270c35 0xc05f894a93ef 0x20fc74888b09d53 0x3ab600787fa9d23)))) (q (q (q (w 0x1faa757c61f0b0d 0x16d46c34eb58f02 0x547564eb78116 0x17c42b14eb98032) (w 0x15a275dc5a90312 0x3af62d481890be2 0x2aa75fc043073d 0x1a0437f40ab863a)) (q (w 0x13da760c31d126a 0x1e2a1dac3b5076e 0x33321dbc00f0032 0x33364e884f7863e) (w 0x512761caef19a1 0x365216bc0a905ae 0xbbc35e4ec59736 0x3b26339827e9d8f))) (q (q (w 0x1d7a6a5c5971a95 0x1aea765c2e105d6 0x5c414a4ecd9d92 0x2c4441a4ecf82ea) (w 0x1c1c666891e9da3 0x3b4e0c68d4a999b 0x422633c31518cd 0x2a8c1d0405f80be)) (q (w 0xd846cb8b189547 0x94412b81f89dab 0x3b662da81d91daf 0x106c31983c913c1) (w 0x3b7675a87e89db7 0x7e276fc18d1ca5 0x3652770c3190626 0x365c4654ee38a8a))))))) (q (q (q (q (q (q (w 0x149c02e85d09dcb 0x182448b45d18216 0x69c053805a9dcf 0x31be28c8c6e9dd3) (w 0x24c47608681035a 0x1b5a775c31d126a 0x146471e4eed8426 0x16d43354eef8a22)) (q (w 0x9cc6734ef188ae 0x187c12b86649de7 0x541db4ef58b3a 0x3bde1358ce6876f) (w 0x24e277cc245065d 0x168c77dcce70d0a 0x3bfe12589c49dfb 0x25e2780c05d03a9))) (q (q (w 0x28bc4e88f039dc2 0x9ac3e687e919a2 0x3c1e30986e49e0b 0xda424c80430739) (w 0x3c2e7708ea49e13 0x274472981851dc1 0x1e4c73287f69e1b 0x3c464bc89d09e1f)) (q (w 0x3c4e6cb8aa91c65 0xca278ac20504fd 0xb740ff86e50c7a 0x3c5e34c82ef0d72) (w 0x3c663728e570651 0x3c6e38a84450a79 0xca278ec30b1629 0x184c3224f1f96fa)))) (q (q (q (w 0x2aa418c8cce9e43 0x3bea667c9390b12 0x17b474c4efb8b3a 0x3bf274ccc7d0b52) (w 0x1cc3c9497792ee 0x3c963a8877e9e47 0xf541cc4f2782d6 0x6b42b988c087ab)) (q (w 0x3ca62e485c7033e 0x1cba795cb19122d 0x8ec5544f2d81e6 0x3bf46738e47054e) (w 0x1c5c6ee4e47835a 0x3cbe73581dc9dfb 0x1622798c1891471 0x9440ef46238c46))) (q (q (w 0x69c0ee4f338b6a 0x142443141a784a2 0x3cde2848f1a9e6b 0x31f279cc51110c5) (w 0x16a42b14f3b8e2a 0x28e40fc4f3d8bda 0x12761b0849c9e7f 0x27441488ae11e7d)) (q (w 0xa460ed81df0462 0x1a562d987170d29 0x1e9a570c4e711d1 0xf946ad4f3f80e6) (w 0x16226adc87b0d9e 0xa427a0c6e50c12 0x3c82148c18d12fa 0x534082497d96fa))))) (q (q (q (q (w 0x9b40c281f89e87 0x39da14cc2930532 0x74405c4e778bba 0x55c47f41d383a6) (w 0x1fc03983429e8b 0x98c2d482911e7a 0xd442b44f47831a 0x146479c4f498bde)) (q (w 0x3d2e034839e9e73 0x138626c84e11d71 0x23dc20a8ed71e5d 0x6b46738efb04e2) (w 0x3c7e1878f1e9df7 0x1252790c2451e41 0x59c70a896106de 0xdbe14082671e42))) (q (q (w 0x41e0798063020d 0xe3a797c3610929 0x3d361d783b30816 0xe2a7a7c0730f19) (w 0x106c3814f518c56 0xd5c2b44f53828a 0x38fa7aac5af031e 0x3b8472c4f5786d2)) (q (w 0x3d66553833e9cb3 0x179a7adc5ad0d25 0x13bc47443cb8796 0x2ac0f38eea9ebb) (w 0x55c5254eeb8562 0x3d7e18c82a89497 0x19b27b0c4510a81 0xc745424f63889a)))) (q (q (q (w 0x3d960be8960950b 0x38fa7b3c7511ca9 0x163a7b4c37106da 0x2aa449c4f6b8d0a) (w 0x62412a81d49edb 0x34da7b7c0851e16 0x17e44314d378b5e 0xbac0c14f718daa)) (q (w 0x7e27b9c2810506 0x7fa127c255049e 0x5340854f758e5e 0x18b418f8a3c9eef) (w 0x3cec33e8f3c9ef3 0x9c431181f89ef7 0x3df677082a90d0a 0x28427bfc0230509))) (q (q (w 0x92c579415d82ba 0x3e0615986909423 0x3e0e07983711515 0x203a7c2c2491c71) (w 0x20927c3c1711e7a 0x106459f4f8998e2 0xa9a7c5c6a30dfa 0x18842c64f8d8472)) (q (w 0x3e4610981969f1f 0x3a8e2b08ea30ac9 0xd5e1ab81950ac9 0x24427c9c62d0b11) (w 0x4fe0a2813f09fe 0x1e4a488c66f1521 0x3e5600c800f002a 0x3bd27c7c3791f1d)))))) (q (q (q (q (q (w 0x6a47c94ef58bea 0xd444f64f9383f2 0x1b5c2fa81f893db 0x1b4c33e86a717ce) (w 0x17d410686649f2f 0x2a3e1298a8e9f33 0x341266dc62119b5 0x3ce45c74f9b81a2)) (q (w 0x3e7e3258da09f3b 0x3e866b2820b0ac5 0x2aaa7cfc5f51f3d 0x3e8e37386e3061a) (w 0x28f264fc591193d 0x139c5c74fa58c66 0x3ea627f83b69f4f 0x1eba7d5c43f1a4d))) (q (q (w 0xad408b47af9dc2 0x3bbe7778b8e9f5b 0x3ebe28885191f29 0x7fa7d8c511076d) (w 0x19cc5df4fb38efa 0x3ede1eb8b4a9f6b 0x25827dcc04b1d51 0xf9443d4fbb84ce)) (q (w 0x3e967c58fa49f7b 0x3352166c2cd0605 0x3ef43674cd59f16 0x3d7e0d98f5e9f7b) (w 0x28e62fd8eed1471 0x200a776c2451d95 0x18341014fbf8c5a 0x3f0618e8f528407)))) (q (q (q (w 0x3bda7e1c2b112d1 0x169c7a44ef78556 0x3e3e2cd8f8e9e93 0x2f7a6f9c2b11be5) (w 0x1c546e44bdf8e12 0x387e1588e1e9b93 0x12c2433c16310cd 0xac473244b182ca)) (q (w 0x3e1e0bb8f869ccb 0x1fd266dc59b19b5 0x8042f447f58a2e 0x252e001894a8bd3) (w 0x3d1a7e2c2b10155 0x307c14c4f47856e 0x3e7e32a8f9e8533 0x27c2777c7811ddd))) (q (q (w 0x4416b4fc79d9e 0x3c161558f0485af 0x3dba761c2ab1d85 0x171473b4f6f8562) (w 0x28262e28a089cef 0x80a7b4c3371ed1 0x1a0473042038b8e 0x3bee2ce8efa9cc3)) (q (w 0x3842395cbad0e55 0xf2416b4e119726 0x3f263898d0c85af 0x374e59f8dd31b45) (w 0x3f2e27f84d90a6d 0x191a7e6c17313a1 0x3b841504fb79f6e 0x1104314866a9f9f))))) (q (q (q (q (w 0x3f4e034810a9fa3 0x6b46674fd582ae 0x3f5e34082a8999f 0x18d279ac4ff1e69) (w 0x3ba41d8858d0822 0x6be1c081af00b6 0x2862208c50b1999 0xc5a774c9d1030a)) (q (w 0x27243128627079e 0x18ac3614fd98e0a 0x14f27edc5470b26 0x1244a54fdd888e) (w 0x34627efca8b0aee 0x647564fe18e22 0x3ab628384fd10de 0x3f8e12482450ec1))) (q (q (w 0x1b4214cc9d10531 0x187c18a85f51f32 0x3f9635187070fa6 0x14ea7f3cfcb1791) (w 0x35327f4c4d909fe 0x1a141514d4d887e 0x151c6c48c9e9fd7 0x3fb61c0833e9b13)) (q (w 0x1c1c3e98ef50629 0x3bd40bb8b2e9deb 0xaa418586e8965f 0x162c2c686850c12) (w 0x3bd627789b306c2 0x3faa7f7c2b11df5 0x2d3c0fc4ff18562 0x3c1a14b4f93a2)))) (q (q (q (w 0x1b4a7f9c0150032 0x9c47c94ff58cfa 0x8ec7894ff78d0a 0x3fee77082a89ff3) (w 0x3ff63f2808b1111 0x166c7ffc68d1061 0x400e3888830a003 0x2efc4df5001a002)) (q (w 0x7fa4dfc8f10dc6 0x1cbc176832b18aa 0x19c40e882b104e 0x41408580f101e6) (w 0x20d4410881b02b6 0x1c544564fe59fca 0x3f967f28fff0e22 0x20c2802c15b0215))) (q (q (w 0x3f968008fe50b32 0x1f3c7f28fe11021 0x400607881049fcb 0x59a803c0f30209) (w 0x402662a828502fe 0x402e176832b061e 0x20ac40e815b200e 0x12bc24a500d906a)) (q (w 0xdce3bc877d06e6 0xdcc25780f3092d 0x7fc19544af8efa 0x1c148068826a01f) (w 0x108c257500d9062 0x3ffc806881aa023 0x122c4cd85269fff 0x404e218900d82b6)))))))))) (q (q (q (q (q (q (w 0x1c1480acfa70a4d 0x22b2809c4312026 0x1c4c34650178f02 0x406e41888252033) (w 0x404c4104fff9ffe 0x56c418882f0b3e 0x42c0319008a027 0x20744e2824505da)) (q (w 0x407641088271056 0x1fc46ac8fe9076d 0x407426f81490a82 0x2094417859f0e26) (w 0x3ffc40d90131062 0x1a9443d4fe59fca 0x3f967f287ce9fd3 0x85c364803918d1))) (q (q (w 0x26a434685611d46 0x11c44f94fff86a6 0x40762238538a027 0x407e26d84e3076d) (w 0x17e40fc9013076d 0x1c1480f86cf1472 0x40343518fbf1fb6 0x20847f0882f0862)) (q (w 0x1fbc2c9901b1ffe 0x1f3c7f285471062 0x3ffe0388e709fcb 0x1222806c1530f59) (w 0xd7452190138072 0x336c2f983cea037 0x1b5c7fa859b1f2e 0x3982810c6d30d4a)))) (q (q (q (w 0x3e9c41a4e6189de 0x1a8c43b8906a047 0xe545388cac90ef 0x213a538c067083e) (w 0x4096185831d1a02 0xcac140830b14c5 0xafc40d82ed204f 0x149a7f2cfe50d16)) (q (w 0xe047ff50299b8a 0x9941544fff836e 0x23c42008eaaa057 0x125c24d880908d2) (w 0x3aae2778bb11c36 0x230a816c1b303f1 0x22c2817c5d50c76 0xcba818c7150e0e))) (q (q (w 0x3bb60ff832b1dda 0x1eba783c30f1e0d 0x5347f25033931e 0x40d605281449fcb) (w 0x16544d450378a12 0xd642b350398a8e 0x3bc241503b8bf2 0x1a9423889d91982)) (q (w 0x40fe1a28f08a07b 0x40aa7f2cfe50f9d 0x16846ea502b8616 0xa04815832a9bab) (w 0x56c0d682ed2057 0x410e1228beca083 0x2fe2820d0411fc9 0x29241544bf989b6))))) (q (q (q (q (w 0x33ae67581d8a08b 0x22b2815c1ad2055 0x41067f290411c5a 0x3f948208e2d1095) (w 0x411e0bf8284a083 0x3752689cd130509 0x115c4c54dd58e26 0x218a824c1ad1efa)) (q (w 0x412e33f86a516b2 0x162449c8f5f1551 0x6b43698ff50d02 0x40ae0a6902a9feb) (w 0x190a6dec1ad1b79 0x33047f6504d8852 0x1a1434382731272 0x3754176884aa09f))) (q (q (w 0x37566ea884b2056 0x4102621cc430b11 0x3e5a6eacfe51baa 0x1fcc41f884f135e) (w 0x41060a69044935f 0x4146176828104ca 0x26be59781ad135e 0xcc4085824118b1)) (q (w 0x10744c58f7c98b3 0x213c0ad84ef0a4e 0x6b481587f3107e 0x26be4d782df165e) (w 0x3fd2815c1ad20a1 0x414e4278dc3098a 0x146482ac5111d71 0x25145c786d307de)))) (q (q (q (w 0x7fa829d0530d46 0xcac25790578492 0x386c21884230662 0x15ac2778dc30a4e) (w 0x9c46bb44af82b6 0x138c43b905983f2 0x3de428c85111d72 0xb7c257884f171e)) (q (w 0x1fcc41f884920a6 0x6b48158845106e 0x11a44df49af935e 0x13bc70d8ef50ce2) (w 0x20dc41f884f02b6 0x18e4383902b108a 0x1b524dfc1ad0ad6 0xe0410b8c0b09b6))) (q (q (w 0x9543fd80ef03b2 0x36c402e87b31b4a 0x3e4c3158f310216 0x9c413988f71272) (w 0x1a8c0d686850d0e 0x20fc0ad88490fe6 0x151c0c78a429ef3 0x7641098f78a0a7)) (q (w 0x36c402e87b304aa 0x1a141388f930216 0x20fc424815b1aee 0x1c7c351902b0fe6) (w 0x26bc0d6868b137e 0xaa24d7cfe51baa 0xc2c30489bf91ee 0x19c447886e31bab)))))) (q (q (q (q (q (w 0x33aa77ac4ef1dea 0xa0c49c8179082a 0x6b4132868511ee 0x2ec33e8c4299d7) (w 0x76410b82150daa 0x162210ac255035a 0x20c19f4c439eda 0x33ac49c89711b7a)) (q (w 0x33ae0ba868504e6 0x3db61a1833f1271 0x6b40bb81ef1885 0x310e7fc8e3283df) (w 0x262c7ea845d0f65 0x6b48248f7d1076 0x7e27bcc7150fe6 0x410462c82710426))) (q (q (w 0x3fd416f8e4d029a 0x1e0426f87f3035a 0x1ecc0b1821498b3 0x3d7c1858ee10d3e) (w 0x1e043f981ad0552 0x40f409142159092 0x8f409f8531028e 0x23dc49c8aa90632)) (q (w 0x6b4342827104e6 0x85209fc78109be 0x17409f904105be 0x3de462c814d0216) (w 0x4fe81584df035a 0x3df41548a1d1f31 0x26bc09f8fe4842b 0xe641a38e54827f)))) (q (q (q (w 0x3cc24980670e52 0x26d4082810b01e2 0x20ec420815b0862 0x211441b883f1092) (w 0x40224d7c1ad20a2 0x184c1174a1d9d96 0xc8c804422f848a 0x3f927bcc30f18b3)) (q (w 0x3c47964f93a056 0xa046e88323020a 0xbc43f1832e9e5b 0xaa4820830b05c6) (w 0xbc43af47e3829a 0x415c1984f9985c6 0x7fc1174ff58656 0x68c7fa82f11f32))) (q (q (w 0x1cbc39f874f013a 0x3c407980670e4e 0x10240a68f430216 0x212441d8b231faa) (w 0x1abc7c98845106e 0x3f942d1859d0ad6 0x168c2ce89af0a36 0x27609f8fe50b2e)) (q (w 0x17641a3842907bd 0x13cc23484b4827f 0xef42ec904c8347 0xd244b5422f9c26) (w 0x8ba1efc17f1ba2 0x5f439881670c26 0x12d6140828504d2 0x2c6c2348dfb0efd))))) (q (q (q (w 0x13bc204873f892e 0x26be1f0835e92d7 0x31e27c9c0250aa9 0x3fe62f98b590cfe) (w 0x1a8c384850b1ba5 0x3fd40f08eca9ba7 0x33ac7af4eed9dda 0x2642675c5971e26)) (q (w 0xda424c902b8cf2 0x412617684b4a07b 0x40f41ef84090006 0x122c36c8ceb0fba) (w 0x6ba81ec7e50fc2 0x12720d7c5a300ee 0x22429c83b109ce 0x40ac0a887ad08b2))) (q (w 0x1f5c2d1814909be 0x1eb224eceb5207a 0x139c75accd702a2 0x3e5c16f82811206) (w 0x52424e87150b3a 0x412224ec4df0f9a 0x815c3df0812 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,548888),(3,1805979735667294212),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,657604719426961424),(25,66800826099900788803485832),(26,71335072983970160288530573),(42,1035923583082487951),(47,144128933447737351),(53,1148557009375502556),(60,720660062952104069),(62,936859236700397701),(72,5435913577717680563731221784502288),(78,76473081297118850762088468),(81,999903582626250897),(85,1148519071593341090),(102,14161494171),(123,3173137230899041058820),(127,29319919473868721944207383),(128,999908529421893767),(131,391853301433532423),(154,4686036006804967432272),(159,4169419074803425943564),(165,13745237663752),(174,62128917299217),(179,2150098844208105591415719610859524),(180,102816283787411),(181,161631296610310),(182,7674633757517434462344),(183,12148088965),(192,1315079681447600132),(193,1315106069726666756),(203,810742502202318980),(204,1026920232118329476),(205,1026919682362613892),(206,1026919682631049348),(208,1801492083522560018),(209,572007736318550042),(211,72846340749790159054110855),(212,1040433780048076967),(215,9372026980362104414343),(220,1035923583082487942),(221,69827377856572),(224,1035941177416278183),(225,90713736257586),(226,52232104517700),(229,1035946123473518759),(233,70427603671345663134802062),(242,1806001728584532012),(246,6510313552),(247,9372026980913873494179),(249,1328598175166021636),(251,8523726907),(252,102266259734690),(255,1819524075560099884),(257,279808000370424893023302664236),(266,348491185451042873031696923263953827520634),(279,67793203930858071529938000827497652290),(281,105015844151461),(283,12349513903),(295,837766848812695697),(301,31133455732203407328460804),(302,90713736257556),(303,4501446958981254275122),(304,131953274978448),(305,1031423831812808851),(328,76473118411300978417803400),(332,76471347307691621823561876),(349,136904768397465),(358,105016045502636),(362,1121523314164293729),(363,122059683528839),(365,124258908332187),(366,563017031214342189),(386,16912982196),(388,572024230469419055),(394,140200551743650),(395,9445881505701738938530),(409,80273342496835),(412,136904567234713),(414,887298196832829572),(415,896305396087570564),(416,950348591616016516),(417,124804368744580),(421,1459208065542299652),(422,1459221259950268420),(427,8560320698774204096645),(431,1026932878649892996),(434,508963389319012425),(439,95043005525502816254944068899071637485714992848338948),(441,4516045199375589387113056489969447148821430278),(442,12027736550504854511622),(453,963883583378350214),(454,1035941177416278150),(455,1035945575865442438),(474,1576329145255452749),(475,119860593524904),(478,15053020595190753755202),(480,923326993851793540),(482,436891499951816712),(483,932334193106534532),(485,277331515939669825596911108140),(486,986377388634980484),(487,119860593524899),(490,418877101442646084),(495,454903698095767557),(504,1035950524204638342),(513,38387453479846891496267846),(515,7933005284632488460420),(516,572019280922140745),(520,77078356138425126940483746),(525,131957436235919),(541,2271892346101135253292025345753104),(542,2271892347914856037619194541916176),(560,810742502202318997),(566,13503584177088541343790),(590,344404141346328644968060621604520372387860),(591,4685981958111746515017),(599,4685551089369579905275537075437593),(600,8302034753246343667857),(602,11601929382714265736136714428289439852273080516612),(607,14698111124),(624,9335065932723052249140),(635,1153061708514443439),(636,17181909145),(641,62129789599789),(676,15436906723),(684,77380587629359780612243604),(705,16712007833),(737,4685752250888431771674),(742,56631426015279),(743,9999654962),(744,497711744852354372390789259284),(745,14831853662),(755,13429734148748914294828),(756,37480832969660160073408558),(757,13429788191944442740780),(768,1135039063399366860),(769,1080994217999302821),(770,1135039063399170220),(771,633901471333153050184327495884),(780,13503521126143398363182),(781,13503584176538181550126),(782,16711753897),(785,8892375605650314879142),(793,1080995317645164718),(794,1144046262788145326),(795,1144045712428351662),(814,25994340330651076257693700),(815,860257356205662311),(816,495452590168531017),(842,1121528813467402409),(847,62126567923729),(848,69825297096763),(853,140203706269883),(854,1144052860663316666),(856,37782953708079925550268453),(865,9408961004756541432034),(886,1157563659545428159),(889,572019281995808830),(913,1751936540138848260),(914,53332622934041),(915,1769950938648330244),(916,1787965337157812228),(917,38387896282777701094899756),(918,1751958533056086060),(919,1823994134176776196),(920,1842008532686258180),(921,12147966099),(922,21763099804354644795244548),(924,13503584177088541343783),(926,3350797),(927,18777495625972224684323762183325532164),(929,1801453046631383046),(930,3318043),(932,3219749),(933,3252517),(934,3350821),(936,3252519),(938,3350823),(939,1769972931565568044),(940,14352044320389790793794),(941,1783483730447679532),(942,14499618272979467206722),(943,1819512527466643500),(944,1842030525603495980),(945,2271773491464582780496249394085892),(947,1049450876786745509),(948,3350833),(950,3350847),(951,1819524075560099901),(953,3252549),(954,3318085),(956,3318087),(957,14794766178158820032578),(958,14942340130748496445506),(959,14610298737421724516418),(960,17114833121),(961,77078245444430635421286422),(962,80273342496875),(965,92368775725188),(966,1026900988382969956),(967,12876304794493026664514),(968,4685981954812607651913),(969,900800198816596040),(972,2271899778577775274351287710793772),(976,1134987379439861884),(979,1143994578694602878),(980,1080944183911415920),(981,963850593599782998),(983,127005942448290),(986,855785088297115668),(987,1035908187637710950),(993,4161142805),(1001,1148557009375518910),(1002,684627416702812184),(1009,14905770943558038929433),(1014,8560302670631463428232),(1016,1153045214430617760),(1018,9408979020803177095330),(1019,1008886589873487968),(1020,125357748822163),(1021,810728206269186100),(1025,1071984270167023791),(1028,572017632124526614),(1029,1153060609002791112),(1030,1012666085185398941849200246788),(1033,950360688592978068),(1034,54429382639636),(1035,125908511432852),(1039,9408979020803848028308),(1046,572025878461669447),(1052,8892371098750474723463),(1059,572025877991931983),(1065,9335065921724982919302),(1067,16711983273),(1069,1085493419378811016),(1070,905324691513933977),(1071,68916188137913343383117972),(1073,1117012568181407864),(1075,1148550411231920273),(1076,8892362091551219843205),(1077,77380144857964065217847501),(1079,1148541615004549255),(1081,1116972980930379896),(1083,1153061709319733421),(1085,77380587633869427754893516),(1091,1157557610486235262),(1100,140204713058535),(1108,68727664844845),(1115,563017031214809165),(1121,76473265944723366846775390),(1127,68726724984891),(1129,563012082338439193),(1131,6788973843355584487463),(1133,1080924390957080656),(1140,463922444504809545),(1141,463924093772251215),(1142,12752191669),(1143,69827377741886),(1144,69825297276990),(1145,1148536116574019782),(1146,463922444504735766),(1147,1071984270166614182),(1148,572024230469492798),(1149,1153061708313116883),(1150,9445872508401713160340),(1151,328780366661992465),(1152,1013432525396541492),(1153,51682885394454),(1154,1153060608667254932),(1155,1153061709319864540),(1156,123709488226505),(1157,115462211281029),(1158,32988906012697),(1159,5570469913),(1160,572019281996046430),(1161,71334740735372763992096820),(1162,123707407409288),(1163,60480052568134),(1164,120960373399705),(1165,77379369779402714337116260),(1166,311992929939422362203222278210),(1167,1148557009375428796),(1168,101715094208564),(1169,123705326993544),(1170,77380661380308377741394082),(1171,140204713124072),(1172,17114521810),(1173,2089175),(1174,118209580613684),(1175,98964502921268),(1176,17114267814),(1177,1153058407294869673),(1178,17114267826),(1179,8707894651363880632489),(1180,1044962122311188649),(1181,127008023134409),(1182,15101255890),(1183,1148550411231920335),(1184,572017632124526662),(1185,123709152665801),(1186,1153061709319864508),(1187,62129655382033),(1188,1148557008301686972),(1189,108099036648620036),(1190,120960038019220),(1191,9445818456959310438560),(1192,626473224678613065226743316512),(1193,96113661366432238636785710),(1194,92369245610036),(1195,900804048113434676),(1196,136902688047273),(1197,9445872508951536042172),(1198,1143998427991883828),(1199,1080948033208582196),(1200,262470492037476332793191841836),(1201,101167016517767),(1202,896315842521899142),(1203,14765711508),(1204,104465954054279),(1205,21103786607844569405611934390459482116),(1206,12818186272),(1207,12416393268),(1208,1044962122310688903),(1209,12416393323),(1210,118211594494087),(1211,8523301086745326796932),(1212,104465954103465),(1213,8117450201325408387220),(1214,572024230469533743),(1215,69825498669118),(1216,14161477798),(1217,140204712927420),(1218,1153061707440586905),(1219,572019281996005438),(1220,1144045712428294318),(1221,77380587593332631719485609),(1222,572008835561537558),(1223,1507491),(1224,3557179412),(1225,1818839),(1226,68727664771125),(1227,68727664812085),(1228,563012082607030332),(1229,1144031964371361887),(1230,1652879341253935148),(1231,574464933982412659306904363028),(1232,69827377725500),(1233,136901613223960),(1234,72845455238512379174199438),(1235,62128917020689),(1236,1044961022799585444),(1237,81917643235364),(1238,563000534983155737),(1239,1026935627428962436),(1240,136904768299161),(1241,572010484829143110),(1242,508960090515644448),(1243,4685981954812271992857),(1244,572019281593294921),(1245,13540387581146570522690),(1246,2271904730338006202848682145497134),(1247,1071984270166704294),(1248,108307264643142),(1249,14094467165),(1250,3557163040),(1251,53332622778385),(1252,1153061709319880926),(1253,1148519071996018850),(1254,76171182117838041390874820),(1255,623994324093810174514053849224),(1256,1139514621721690274),(1257,76473782453557429774450736),(1258,115461875466333),(1259,109406776270916),(1260,16779067539),(1261,9408839381169665228870),(1262,68725986951200),(1263,68727664902197),(1264,8191336257911895769230),(1265,76171182117838041390874757),(1266,563012082606932016),(1267,2150158271677774314972788686340100),(1268,563012082606768164),(1269,101167217803412),(1270,9335097462319832735945),(1271,311994743918519647700338982956),(1272,101167217787028),(1273,137454121795771),(1274,137997232881726),(1275,110621361583211282659147854),(1276,1139534965237235890),(1277,1153061709319487599),(1278,508960090381426720),(1279,633898146676441616215547707565),(1280,563003283896442905),(1281,1148555905367113890),(1282,10805035068),(1283,68723033899040),(1284,279807395833728110513388732462),(1285,68727664943149),(1286,11878760480),(1287,29139205824520),(1288,572019281995833361),(1289,563017029805252677),(1290,224853215207430),(1291,92369245610118),(1292,103366442524836),(1293,968336048801783840),(1294,1000287592003346619396503273478),(1295,136901345706132),(1296,62128917127235),(1297,563009333827764284),(1298,88512363921416),(1299,1080956276055875657),(1300,1148548759614873695),(1301,1157562001888608368),(1302,75318694191124),(1303,828761849185280148),(1304,121504424476780),(1305,136901815607460),(1306,756683907134595081),(1307,16711663797),(1308,77380587552798587014054061),(1309,69825297104947),(1310,1153061709319880894),(1311,238708374114467845),(1312,328780366661976069),(1313,1044961022799282309),(1314,16846266557),(1315,140204511707358),(1316,12818284576),(1317,62126433706001),(1318,563000534983155732),(1319,98410317651988),(1320,55615273738274249043009609),(1321,68723033915417),(1322,563003283762225177),(1323,68725986730009),(1324,6789149486490636394599),(1325,121502545084448),(1326,29139205824534),(1327,69827377766453),(1328,572010485164728352),(1329,12752191539),(1330,436900845800652817),(1331,101165338599560),(1332,68725987065888),(1333,122603935899680),(1334,118205889388569),(1335,563017031214735452),(1336,172881056634407380153433250105285157265417),(1337,508940846780121105),(1338,67623992074260),(1339,140754200363189),(1340,1013430876867526816),(1341,14764515349),(1342,130299712094256),(1343,14430011540),(1344,4026925081),(1345,8389001241),(1346,140204444106905),(1347,59380406312996),(1348,60480052420678),(1349,495452589698629654),(1350,508946894765039624),(1351,8892267488468502978696),(1352,572024230469492830),(1353,1044962122512515238),(1354,1121523316177813639),(1355,631419243840446821342454792354),(1356,14430027923),(1357,1761478),(1358,67103316016415099577221252),(1359,125908847050957),(1360,140754603163873),(1361,54406975053898435843751944),(1362,60480052568102),(1363,109413756452999),(1364,1144046262788087982),(1365,314470321470415540720478142508),(1366,56630419439654),(1367,4169455106350230503456),(1368,136904701452472),(1369,8486452634594114289798),(1370,828754151395762311),(1371,572019281996062758),(1372,131398552305702),(1373,91816603738182),(1374,828761849185206425),(1375,2292174757820739162940200808988716),(1376,69827377872990),(1377,626468994951359375908892221589),(1378,454892702778204165),(1379,9445818456958974943392),(1380,563017031214735420),(1381,8597223188074167992498),(1382,101165808427141),(1383,136904701681848),(1384,68723436593188),(1385,1071953480082833553),(1386,127005942497455),(1387,1153060608667295932),(1388,8117513229724589768740),(1389,572024229798355023),(1390,115461875736729),(1391,572025879736934494),(1392,1004359347591594057),(1393,118210654806169),(1394,69827377856604),(1395,127005942497415),(1396,495452589698654246),(1397,1153061709118161007),(1398,131403989008559),(1399,77380661434328480975593634),(1400,9335183005970720981154),(1401,4685981958109867147281),(1402,12349390911),(1403,828732158008680542),(1404,572019282331623472),(1405,1148555358832672879),(1406,1148519072197345442),(1407,56631627399206),(1408,463926292795432998),(1409,626464157735029014700822872144),(1410,8892371098750474584199),(1411,62870636653088117823225992),(1412,139103322128532),(1413,1071984270167023814),(1414,69827377872958),(1415,77380661380303427791585442),(1416,17114243225),(1417,77380587570812985120686244),(1418,855785091652968518),(1419,2048766033420227578026672261546020),(1420,8486403092793753395252),(1421,119989355976491107170304004),(1422,8855473082259450224692),(1423,62126567981073),(1424,828761849185247365),(1425,810717210481524788),(1426,7785354754356472332420),(1427,136905372278937),(1428,8117382633035467374724),(1429,633901773896658357116427010258),(1430,270245118056210477),(1431,1148557009375518889),(1432,1148550411634647209),(1433,120960373129285),(1434,9261305965378909757502),(1435,508960090381426713),(1436,12683968544),(1437,563009333827960868),(1438,508960089106317320),(1439,1153061709319749822),(1440,123314603042287727034376258),(1441,4685972948162437439538),(1442,508967237811044429),(1443,16846086342),(1444,17593863831557),(1445,307042076661112988414421516332),(1446,69825498669088),(1447,77380587498728999716487330),(1448,1026932878649893029),(1449,8560284660081580220552),(1450,7674777890300112208007),(1451,1148557009912176828),(1452,139102315454665),(1453,120960373399685),(1454,1117015317564457080),(1455,1139547059596632184),(1456,1823994134646661126),(1457,572019281996062790),(1458,1144034165945630846),(1459,130299712094288),(1460,7584178256),(1461,563012082607079492),(1462,16912310332),(1463,572025879736918076),(1464,990837551781027890),(1465,8389484636),(1466,1139548159443050557),(1467,8389361723),(1468,8389607521),(1469,1135030266366763212),(1470,69827176046639),(1471,69825296998447),(1472,103366241058964),(1473,307042983687519092713074475052),(1474,37480722203630075017445425),(1475,307042983687519092713074475057),(1476,3557064724),(1477,22972247214602081519443974),(1478,1148557009375576286),(1479,140754603188446),(1480,1761375),(1481,7181475876),(1482,1139542110049312935),(1483,68725651120160),(1484,436892599463755784),(1485,56631425687559),(1486,56631627227183),(1487,59380540940324),(1488,463924644064911433),(1489,463924644199129120),(1490,12349464745),(1491,59380540940356),(1492,980480551227314684194674253890),(1493,2150158270771006118223683948429316),(1494,8523702366),(1495,1823999635359309828),(1496,8523595835),(1497,3726683708984293662752),(1498,56631627014151),(1499,120960709066900),(1500,97926976340412981831827460),(1501,1153060609606778989),(1502,572024229194244175),(1503,572024229395554336),(1504,69827377455136),(1505,108312969494662),(1506,436889300592893960),(1507,8412530531066719535204),(1508,1026940575633997924),(1509,14765670469),(1510,131955824771184),(1511,127006345150599),(1512,105011884277854),(1513,14430027871),(1514,968382778046119968),(1515,14429184071),(1516,14610325770565971460142),(1517,69826370846779),(1518,1135030266031128724),(1519,1148557009375469775),(1520,1085493418707771593),(1521,65894390187793823386845316),(1522,9408924972660920434854),(1523,1085495069049110703),(1524,121502545199136),(1525,981902380337037398),(1526,4649056922773817245740),(1527,14899929286),(1528,2576128491365168170659189658861612),(1529,1117010918779699320),(1530,454903699236519941),(1531,56631627382820),(1532,1139547059999326328),(1533,1010191112317737761732460847170),(1534,999917322159054886),(1535,9150670547930928717944),(1536,1026936177184374916),(1537,1117003217701371920),(1538,138553499295951),(1539,981897982156251301),(1540,8412697195593711812805),(1541,8412697197792869286036),(1542,77380661366798129219485894),(1543,122408425186410819356295234),(1544,119688342092277903713206338),(1545,436900846203641888),(1546,8523849825),(1547,12752191651),(1548,1040453574143000708),(1549,68725986951193),(1550,9408965499558397796542),(1551,103366442524835),(1552,68726725271643),(1553,121504558719084),(1554,1080983771162443888),(1555,8389115936),(1556,486444291670548557),(1557,68726725247067),(1558,68727060406304),(1559,118211594543302),(1560,7933045816475016364064),(1561,115461875736723),(1562,77380661420845722727334094),(1563,1010196855158174857030877593632),(1564,77078319244940828349309135),(1565,1153061709319905485),(1566,140204713058479),(1567,139104932995256),(1568,140204444623080),(1569,9372026980363983642793),(1570,436889300592959505),(1571,436892599463739424),(1572,125356742189156),(1573,1842000837849948164),(1574,328780366661992455),(1575,463926291117498400),(1576,563005485335814217),(1577,1067478469435760772),(1578,55528894341140),(1579,463914747386470468),(1580,2150185501824613263864678278397958),(1581,56631426162767),(1582,7248584771),(1583,98414478770258),(1584,14462814868921438027822),(1585,572013783632502857),(1586,32988368936977),(1587,77075810203988687486001314),(1588,8117472710526579810452),(1589,68725987065881),(1590,12752191527),(1591,633902378359568160582387876014),(1592,139104932864184),(1593,140204444491960),(1594,4686036006804967432240),(1595,1157548812446998676),(1596,9335178533710866424028),(1597,139103322013844),(1598,9445872513900143747292),(1599,15089828501747556081668),(1600,828760198239912071),(1601,563012082607030325),(1602,63778253305456582278062212),(1603,1035946125889699974),(1604,126458267238547),(1605,101165338599559),(1606,1049447026616762533),(1607,68915560935102388437680260),(1608,76473782494107423842148514),(1609,463922444504735782),(1610,55614388154938324832272447),(1611,68726724976693),(1612,8892375604550803300525),(1613,572025879736918108),(1614,9187550532977523703905),(1615,1085497268072390820),(1616,1139547611097505976),(1617,1121526065091354820),(1618,99517077823622),(1619,9408979025201559150754),(1620,9445818464107209556049),(1621,8892375602350102462660),(1622,17614177713508382658974751463701684228),(1623,563012082741321796),(1624,14765711556),(1625,125908847050953),(1626,66498336498684085033828500),(1627,77380144848956865694474416),(1628,436899747497435168),(1629,563003285842878496),(1630,4612194978516762697760),(1631,1126026915805282482),(1632,14765670533),(1633,53332488618009),(1634,53329870921750),(1635,53327991848980),(1636,1153045214564941977),(1637,6510329948),(1638,77078356138423477673042082),(1639,628946084066479763374105501856),(1640,103366241099924),(1641,1013431976714698897),(1642,5192928284427723302344039322550296),(1643,76473450434700800018350225),(1644,15053034108739421585474),(1645,1085494518957596873),(1646,9445881521099398504670),(1647,69825498636355),(1648,5839020054),(1649,75321446023236),(1650,125906229469332),(1651,127005942497449),(1652,9445881516150522241214),(1653,628946084029577261426804170772),(1654,1148550411231821977),(1655,999914030134444192),(1656,4899495944),(1657,70126147096801536703266948),(1658,905324691513876628),(1659,125908175888532),(1660,9150490364358582894712),(1661,67627347927078),(1662,1153061708514320574),(1663,1062977070777835684),(1664,4161183776),(1665,14430126287),(1666,110511187460241),(1667,140204444623049),(1668,828755250437587089),(1669,1148557009912316094),(1670,140754200355017),(1671,14094540948),(1672,68723033915428),(1673,574455261469226720645624504340),(1674,131398552535110),(1675,1843415),(1676,140754200436967),(1677,140754200355045),(1678,140204444549345),(1679,122060220784775),(1680,136905372795105),(1681,6308945987),(1682,1153045214430625887),(1683,1153045214430625999),(1684,572019281996005414),(1685,81917643235378),(1686,139102650998985),(1687,8892375592454497796232),(1688,139103322128580),(1689,7583809553),(1690,8560329692229227577479),(1691,1040457421494231175),(1692,4161241113),(1693,8389115929),(1694,132506252353603),(1695,125908846977172),(1696,1031445274437263513),(1697,15503909065),(1698,4026925073),(1699,8892362091551219982469),(1700,125907571474579),(1701,1040457421158686884),(1702,1013430876330598560),(1703,87971199090697),(1704,9408924972660920205478),(1705,9408852908469007302810),(1706,1153061706366836926),(1707,1153060608667254995),(1708,140754468610253),(1709,633901773896658352168423358617),(1710,69826572509251),(1711,62129789542417),(1712,1135039063399170237),(1713,14899962071),(1714,71335183677961894102401192),(1715,136904701313193),(1716,945863680397541408),(1717,77380144848956864486310063),(1718,8560329696078257004680),(1719,6510067772),(1720,12818587708),(1721,64987400661665223802036359),(1722,905311496300560519),(1723,17114218662),(1724,120960708944025),(1725,125908847091913),(1726,11946737727),(1727,101165338525829),(1728,125907571515539),(1729,1062977070777917636),(1730,12349390995),(1731,8892375602350102446216),(1732,596758434119240263244606505128),(1733,12818284592),(1734,9335137994716412084412),(1735,140204713124024),(1736,140204713017569),(1737,123707407409300),(1738,1324114921872998406),(1739,127008962560169),(1740,4612235519709502054470),(1741,981897982155882520),(1742,1148557008301613246),(1743,1013429776953188487),(1744,9445881522748464136354),(1745,77380587633858430155210914),(1746,8560068465856640852101),(1747,8449626711987856973988),(1748,124809670926537),(1749,12684083225),(1750,121504558719036),(1751,8389402718),(1752,1139548152262303761),(1753,490936345016475718),(1754,1004372544080191591),(1755,4686036006804967399511),(1756,572025879535558743),(1757,815244451555475601),(1758,70126220951341722898866310),(1759,16712007849),(1760,139104932864153),(1761,572010485164728345),(1762,4685909891720273322016),(1763,633902075796053850299794063534),(1764,9335137996365679403184),(1765,139103322169492),(1766,101166412406917),(1767,262470492037476336092465086468),(1768,454892702778163205),(1769,9408979015306290364578),(1770,1044962118283943999),(1771,1126026365982359730),(1772,17181909173),(1773,463918595274121235),(1774,140754200436905),(1775,495452590436966473),(1776,495452590638293065),(1777,120956211847237),(1778,66496380738436621734060102),(1779,1148557008368713906),(1780,9445872508950931742893),(1781,9445818456959444811977),(1782,161631296610313),(1783,423386199231766547),(1784,12148064409),(1785,1044928033289609351),(1786,311992929976338370547801489474),(1787,76771438557433324471173196),(1788,463918595878494230),(1789,508962288800735305),(1790,53332488618001),(1791,68726725287996),(1792,563012082741321764),(1793,1080973868241920017),(1794,981897982155816976),(1795,1148557009912447198),(1796,62127776063527),(1797,2515298598550835422096582739853378),(1798,68727664771117),(1799,122060220211335),(1800,2292162378722577750530310229311524),(1801,69826371084375),(1802,2576128491667288936085707345477676),(1803,8389492795),(1804,124809335308436),(1805,53332622811168),(1806,139104932995304),(1807,1044931881915850887),(1808,139104932995241),(1809,262463237744553761983627837444),(1810,2435177404754204606468),(1811,255045269210546299798540165124),(1812,1416249785052081217925436198531683246273609732),(1813,152464114477142015958780081212700852887598),(1814,16711999657),(1815,1071984270166655142),(1816,136904701452441),(1817,130857387729065),(1818,7416352309540343185424),(1819,8892402627796626940069),(1820,3910970977696532979718),(1821,508967237542551600),(1822,1008926177124515936),(1823,262470492037476332790507159556),(1824,14899929235),(1825,15235072063),(1826,1153060608667254963),(1827,9372026980362104537257),(1828,572024230469533775),(1829,572004986935435337),(1830,12685050031),(1831,1044962122311188615),(1832,55528894382125),(1833,103366241099940),(1834,119687567288493311217205314),(1835,13503521126143398363185),(1836,136900741767330),(1837,9408965508355497230498),(1838,120959769190533),(1839,990906280721301637),(1840,1130504670063370327),(1841,572025879736934462),(1842,123708548391065),(1843,7181320242),(1844,1062976521022226633),(1845,963883583378350217),(1846,54407786769205916978675764),(1847,9408924972109151125670),(1848,891803995416363143),(1849,104465752727718),(1850,1139536058506838112),(1851,309519165997544756919495245870),(1852,495452589698654259),(1853,896286152419237989),(1854,9335137994714801275044),(1855,1157565308946219104),(1856,1062975421308764293),(1857,262473815845506918486712311814),(1858,101165338615944),(1859,140204713058526),(1860,633901773564567414845756317716),(1861,103914922221588),(1862,9482765963555997745204),(1863,7342691439533838475398),(1864,1008875592206417944),(1865,12148048025),(1866,12349513894),(1867,68723637919792),(1868,77380587593330983257538729),(1869,139103322169540),(1870,1085497268072390852),(1871,139103322169477),(1872,122060220596390),(1873,626467786025566774630070681732),(1874,104464947396761),(1875,6241632277),(1876,108099036849946628),(1877,314468810091766577251578282006),(1878,9408852910117267865652),(1879,9408924972660920434886),(1880,4685936917166730846270),(1881,53330475089945),(1882,5132046384833076869122663223926808),(1883,8892344063958235553945),(1884,981897982156111924),(1885,1085493419445690537),(1886,1085493417432424617),(1887,360328107061862407),(1888,140754602934456),(1889,77380661434324081922293908),(1890,1324114921872998423),(1891,68726725247029),(1892,67623992074276),(1893,1819512527668027438),(1894,563000534983155748),(1895,101167217795220),(1896,99517077856382),(1897,1040457421158785193),(1898,69218382681307851570864180),(1899,1085469776657326242),(1900,596747854320938922644857962632),(1901,594283460661206683534526627986),(1902,1013393487498805272),(1903,125906699329705),(1904,12819202210),(1905,1324114922074324998),(1906,9371977422622113644646),(1907,131398552559686),(1908,76471347307691622092054690),(1909,9445881515597007962265),(1910,14905541230839514701856),(1911,1153061709319602272),(1912,77380144857960215047700649),(1913,127005942423699),(1914,8560329672983143260247),(1915,15503630505),(1916,62126568103968),(1917,72846303991423745358373026),(1918,136905372737705),(1919,62125964001297),(1920,6789194545579406163977),(1921,828758550247710882),(1922,6678482546592700137496),(1923,69827176570927),(1924,391858252457476103),(1925,774712055781671065),(1926,9334912788343341523106),(1927,455613017218259945022366154824),(1928,76471568704654801720647842),(1929,9372026980363983503529),(1930,490925348289396781),(1931,14905541237437054664757),(1932,906210496653181138926179958844),(1933,76473450434700800018735264),(1934,828722811488485439),(1935,69827176136751),(1936,69826572550191),(1937,60452526669359389095264328),(1938,10884056434532395089986),(1939,262470492037476332792386478086),(1940,11342766187),(1941,569512871003578977038409326644),(1942,8214625979663433999105997542727700),(1943,109407715909714),(1944,9335097462319832473769),(1945,72845197051657589062140040),(1946,1117016417612955768),(1947,9335137992517053178016),(1948,1148554259388268664),(1949,9335178533710396661980),(1950,9335137994716478775460),(1951,76773025234156882953797758),(1952,70126220951315329720467518),(1953,1677901844),(1954,40133852315665),(1955,9335137994713458876569),(1956,1085493418036633764),(1957,360328107061878801),(1958,70126184003803232857030790),(1959,68915007406661793318207588),(1960,77077839584549018143350918),(1961,77078245453459833969164448),(1962,1062975419631083653),(1963,17614096576439607659686152916426702852),(1964,7342632901535245418628),(1965,136904567095465),(1966,4685936918815998361673),(1967,15503605935),(1968,9445818456959310471328),(1969,77380144848956864352297136),(1970,17614319690372888063741565640496234533),(1971,89162190343223924555874370),(1972,262474421489161483201370275844),(1973,1071983718196207782),(1974,70126220694607953212260484),(1975,8449369985366338248849),(1976,5132068674705365723200650558799992),(1977,10773348928149528936452),(1978,314468808947960346194156240900),(1979,1677885448),(1980,2576128493479902843702611647037446),(1981,76473450452716847795347620),(1982,8892375605646690926754),(1983,270245116042616837),(1984,17181909161),(1985,495452589698260999),(1986,34156065375092620120088582),(1987,1139536611148849264),(1988,1139547607271800928),(1989,1153061709319626942),(1990,131404391710895),(1991,1085494517682479270),(1992,851279296895164548),(1993,454917440850173957),(1994,981897982156275784),(1995,633901773564580931693564100770),(1996,222108462850094),(1997,110511187435541),(1998,9445881522749135487096),(1999,9408979020804653916322),(2000,71335183677961894102442152),(2001,314473646016437503046470615084),(2002,77380661434356521609183406),(2003,140754603188319),(2004,1013432525530955944),(2005,1153045214430617801),(2006,136899936329864),(2007,1148540514217820232),(2008,1148540514352070824),(2009,314468809833471633322033012780),(2010,572010484292018208),(2011,20605326119331164229889256190315462700),(2012,319768769226514436),(2013,2150158270771006118239079124811820),(2014,77380587633869427754893521),(2015,1148545463832322223),(2016,9408965509455546138784),(2017,104464947290247),(2018,1148512474322190489),(2019,12349513876),(2020,1139547610426384585),(2021,1153060607929049296),(2022,1139514621721690279),(2023,828760199515127970),(2024,77380144830928721678827695),(2025,328780366661976081),(2026,40133852299281),(2027,16845881510),(2028,631425893781198603771828601004),(2029,1148554809681158351),(2030,77379554490089513927573649),(2031,33249260460533138571018244),(2032,139104932995303),(2033,1842034377115516977),(2034,76473081297127651217694740),(2035,633901773084934047934401052772),(2036,77380587588826833874542796),(2037,15235268792),(2038,8523301094991194112132),(2039,72846303991423744351682713),(2040,124807321821337),(2041,124809201172684),(2042,14905541230839514759200),(2043,77077581330112742876848290),(2044,9335137992517053161673),(2045,97868078956706),(2046,8855198339041673674776),(2047,127007083077767),(2048,391830761445163027),(2049,1157564208629743736),(2050,53327991832584),(2051,391830761445163015),(2052,262473816140686350512724017158),(2053,314468810239245947101448929286),(2054,684626314707345432),(2055,14905541226988136923168),(2056,36995520331338870296288927674396762615428451680281),(2057,120959433744517),(2058,9445881522739001032736),(2059,1148557009844371552),(2060,139104932921569),(2061,1044961022799741061),(2062,8302034753246746378385),(2063,139103053660328),(2064,77380587593332082769207484),(2065,1153060604103082079),(2066,105015441080352),(2067,828695320342036500),(2068,4685909895568966672416),(2069,21103786607844569036613998672322134022),(2070,1040433780048060578),(2071,626464157735029014700755763281),(2072,1157564208629399648),(2073,15503655084),(2074,999912929481719953),(2075,1013423728363831441),(2076,127008962584740),(2077,1139536614974398628),(2079,887256960851320839),(2080,97867675435033),(2081,38085332759437676372172844),(2082,97867675435040),(2083,454896551270187013),(2085,9335183041156771029112),(2087,70126220924312976899776674),(2088,91263022080020),(2089,1044962122512277637),(2090,9408843893572164288564),(2092,1148513574035177634)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2617403,get4 s2617403 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2617403 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12642798dfb0ef9 0x1f7481583690936 0x122c2048eed19d6 0x1f9436c87e10006) (w 0x5e471a81d89bf7 0xcc414282410496 0x168c3f281ad05da 0x1f4424e8dfb0fae)) (q (w 0x1f726fdcfe5013a 0x12647bd83692012 0xa14187867902f2 0x1f84001832b0502) (w 0x413c8224e3589be 0x3e5c16f8e350fae 0x1f346fd87150b3a 0x1f4424e84df035a))) (q (q (w 0x1abc76e8fe5013a 0x13cc1b7449d813a 0x3c2424a83470a9e 0xa1425a86790096) (w 0x31541ef84090502 0x33ac3ee82ed06df 0x1b643f080030916 0x13fc26144b58fca)) (q (w 0x36a46988d9b1d1e 0x16342c4867d0d06 0x35340d7863510a6 0x1f5c2d1904f1ebe) (w 0x6b43e68149096a 0x34022c6c6d909be 0x413c675c2a90616 0x163425a87d70b46)))) (q (q (q (w 0x1f447f281ad0f9a 0x85225ac09d09be 0x1f3414082650ce6 0x1c542ce8f9705be) (w 0x3f940d687cd096a 0x85604e84df0fa2 0xc5425ac2710551 0x1c244a488770606)) (q (w 0x137c24e82150fd6 0x2747f281ad0f9a 0x1f746e8896a842b 0x165c48187e50fae) (w 0x3bd4277859d0b46 0x12760d687e10006 0xc9e16f832713a5 0xb7c2c6c2670501))) (q (q (w 0x17541ee86d512c2 0x38ec3218249048a 0x13a42628a470c12 0x149c29484e709da) (w 0x1f84001843102aa 0xcc24b5c6a30fb6 0x1eb404482ed1a26 0x1f9435181ad1b62)) (q (w 0x1f524e9c5a3165e 0x151c8298d3713b2 0x5544e94d138b46 0x2cbc3f2896b0fae) (w 0x12763ed849d0fd6 0x131419189f5064d 0x1e4421889b506de 0x165c3f287d70fba))))) (q (q (q (q (w 0x3bd4277859d0b46 0xc8e0d687e10006 0x6b46bb82651321 0x1f6c24e83230fd6) (w 0x2743e88fe5042a 0x85626f8dd2813b 0x904190825d03ad 0xa140fe833083af)) (q (w 0x1a5c7a0432385d6 0x19fc56c43278cfa 0x165c2a38cce86df 0x86c25a8302893b) (w 0x12d67eb86d30d9e 0x25ae34b8bd11fad 0x38cc1b086091281 0x19fc58449419b2e))) (q (q (w 0x27d60b18cd693a7 0xcf2597c0db0139 0xd641e780150032 0xd042434bd186ba) (w 0x540078c090032 0x40447764c09879e 0x34de0d68ef4999f 0x2eb46674da98b3a)) (q (w 0x26d4277815b1c36 0x56c2778dc30a4e 0x374e0ad832a999f 0xd141b08e191271) (w 0x38626fdc3a1073e 0xda46de839d068a 0x10a41de87310082 0x214a71ac48b1bf6)))) (q (q (q (w 0xd1c7ab41af835e 0xe7271dc3a1073e 0x3f46704de39bc6 0x7bc0d74cf199e2) (w 0x10045ec41af8b46 0x7be24d88091636 0x38a2200c35d0679 0x11a4709897f061e)) (q (w 0x2f66277841f195a 0x4bc096813f1081 0x58c7fa877f093a 0x18c3d98b610e52) (w 0x20dc42286d900d2 0x212406c80d3029a 0x2fec1ce4e299076 0x165c2498c7f1082))) (q (q (w 0x13cc7148e350212 0x20dc42280d109ce 0x212406c80d3029a 0x17fc7704bfb9076) (w 0x250443d86cf096a 0x20ec2048bfb12d6 0x1b6406881ad035e 0x206c42484df0fe6)) (q (w 0x3df225acb2f013a 0x274c7cb8c790436 0x137c3f981ad0b3a 0x25ae1e9839c8bff) (w 0x34425a85ff1035 0x370a25acb2f013a 0x211442484af025e 0x36a440d44af906e)))))) (q (q (q (q (q (w 0x20fc04e84af0bff 0x3e62257cb2f096a 0x2d841178ff50c26 0x210439f80f318fe) (w 0x20ec2048bfb1282 0x211436c80d1035e 0x53426f8849106e 0x27438f881b01b2)) (q (w 0x6be2578b2f0db2 0x3a3225ac0f31899 0x12bc0d786390bfe 0x168c69b41af965e) (w 0x125c11688f0895f 0x23f20f7c1ef1012 0x149a2ffc7131a36 0x13bc5d683c517b2))) (q (q (w 0xcfa404c0dd01aa 0xd3c2398471079e 0x120c1bc838106aa 0xde62cf83b10766) (w 0x162c4b881730681 0xc41d2868308e6 0x167c1bc84830912 0xe967f085fe86f3)) (q (w 0x3441d289b7107d 0xe8c72783408bff 0xde41aa868308e6 0x2fa42cf84890906) (w 0x1fcc0a785ff1076 0x3441d2883f09de 0xde47f0884886f3 0x6be597809d035e)))) (q (q (q (w 0xe721bcc7811031 0x34fc47e43a39666 0x29f22ffc70909be 0x413c6bb49d3845a) (w 0x27da53ec1ad0b46 0x1c9c398879d19b2 0x120c1a284671e12 0x2cdc4da84ed0912)) (q (w 0x146452349f78862 0x18ac5e84b338c56 0x29f63f98a7c97b3 0x206a5f4c609148d) (w 0x15ac4fb883b14fa 0x364069883701a2 0x53c44c8849013a 0x213c3f98215107e))) (q (q (w 0x3ae24fbcb2f035e 0x27dc26d84e31666 0x6bc597884f0d46 0x136c2718eb8835f) (w 0x29f6168830293ef 0x10c1b48de30929 0xef43bf87311636 0x142427f8d9b07a2)) (q (w 0x2cce3f0800309ce 0xd7c01b80310169 0x36f40e98ce6806f 0xdc2438e190d0e) (w 0x4fc1de87310082 0xc245849d0fba 0x1f3c1c887e50fc2 0xefc01bc447014a))))) (q (q (q (q (w 0x4940d18b33024e 0x102406f80d70256 0x1fac26f87e50fa2 0x5443d6809d01a2) (w 0x74e0d787db0292 0x2fee6cd84711611 0xc943708a090c89 0x1d7a626c30f061a)) (q (w 0x1f0c12482450b86 0x3c222e1c1250252 0x8141a6827f0cf2 0x1b840ff8c4d0c8a) (w 0x1cc43b985c3064a 0xf441de877d0efe 0x1f8400181d317f6 0x4ac09281a30252))) (q (q (w 0x1f4420480df01ae 0x27406887eb0fca 0x2fea0e9c1af0fb6 0xde26f8b33006e) (w 0xe7433c8e510699 0x2c6c1b48043092a 0x1cc42e181ff0ee6 0xf441de877d0efe)) (q (w 0x5443d681d3006e 0x49c0a487e10006 0x35c09581250346 0x1f943e8840901be) (w 0x3440d787eb0fb6 0x18fc6f24037813a 0x12743ee41278dc2 0x49c709822f1666)))) (q (q (q (w 0x1f3c3d6876102c6 0x9241228369061a 0x2714397832b0496 0x34406f80d705da) (w 0x1f9477684090006 0x137c01b87eb0fc2 0x6bc3ed809d0fa2 0x58c77f87ac806f)) (q (w 0xd3c00a8d4d0292 0x214c2418c7b08e2 0x3443f280370fae 0x137c3e687d1013a) (w 0x3ad201bc1af0fb6 0x1846fd41278292 0x1d7c2ce872f00c3 0x1eb420e82470f9e))) (q (q (w 0x1f840018cd70a7a 0x1820d1c71509be 0x25842ce872f0856 0x1eb412387cf0ebe) (w 0xc3c18681a302c6 0x2ccc093832b0662 0x18626f87e10006 0x11a40f78fb90929)) (q (w 0x2ef2093c00309e6 0xd8c7258de50ce2 0x49c26f806109ea 0x15ac06f80d705da) (w 0x6bc3e8809d01a2 0x1a0c4b840618c72 0x214c2cd8483160a 0x34401b80610fae))))))) (q (q (q (q (q (q (w 0x137c3f587cd013a 0x1e4201bc1af0fb6 0x18627789b50256 0x1843eb84af0f9d) (w 0x2743f580370fca 0x2d345d44061835e 0x1f3a093ce1b0a4e 0xdc03081af1b52)) (q (w 0x85201bc1af0fd6 0x18601b81af0f9a 0x12243988467207d 0x131426783bd0906) (w 0x26d429484ed09d2 0x34406f80d702aa 0x27421887e10006 0x6bc3e880610fb6))) (q (q (w 0x1d7c1ed8bae8347 0x19dc13385550aa6 0x9240ec817904fe 0xcc41958241044a) (w 0x22406f82ed02aa 0x6b43ee8db10f5a 0x1a8c3f085a31a26 0x68c3e787d70fca)) (q (w 0x1f6c3e8809d0fca 0x22640d7803700c2 0x5542934061806e 0xa041328ce6813b) (w 0xd1469841a38562 0x541b084710732 0x114c22381b700b6 0x1ec43c5806f013e)))) (q (q (q (w 0x14e420e80e901c6 0x5440a484df09ce 0x20d41848756835f 0x3d40bd87411056) (w 0x240c24a83691296 0x19cc14280f9035e 0xa0413482670cf2 0x1e2a07ac2ed01a2)) (q (w 0x3d4195830b179e 0x38c068828104ca 0xbb40d182ed01d2 0xbb40d1882f01a2) (w 0x19cc78340f581a2 0xbb40d1882482f7 0x74e1588e46835f 0x92c4108fff0f61))) (q (q (w 0x22247ff87c483df 0xca419581ef02a2 0x1e2c0db82a90616 0x8be176828104ca) (w 0x6bc07a82ed0346 0x18406880e301d2 0x68e1588d9281eb 0x10745e884190a71)) (q (w 0x14c1d085c10b1e 0x6dc088805d12e2 0x6be24483450722 0x20bc184c24b0f61) (w 0xc960a48165138a 0x6bc3c580310221 0x68c2388489064a 0x137c241868308e6))))) (q (q (q (q (w 0xda61588ef2835f 0x3a943de830b1a65 0x20940d682b11a12 0x3d403081af1156) (w 0xc2c0f787c2835f 0x1e2c11781b70552 0x442117c4730d0e 0x35d2215c031064a)) (q (w 0x1e2c117888902c2 0x31ec03081a30856 0x6bc07a8b0908e6 0x21fc0e9882481eb) (w 0x3d603081af01ea 0x2cd42e0838717a1 0x1fda0d1c6a5064e 0x1820d7c0e301d2))) (q (q (w 0x1bc55141d392de 0x34c41a2891500ba 0x6dc42481d31302 0x18407180e90ff6) (w 0x2c7c721858e83a7 0x29c3d9863502a2 0x16c0b08fff1a9a 0x74c41d838100ea)) (q (w 0x38c07487fb036e 0x29e03084df1092 0x11cc3fd80311245 0x74e0308c7b1612) (w 0x1a1c0e9896f1901 0x20fc03080a71612 0x27c05a40a781ea 0x74e176900881eb)))) (q (q (q (w 0xf3c1a0833d1a61 0x114400a800f0032 0x253c2a087f11016 0x584117c71509be) (w 0x10ae03080a7064f 0x3bec4bb8081022d 0x3d7c0fc449d8562 0x122c24e88248b83)) (q (w 0x3a9224ec0611002 0xc2c41285c3835a 0x12740a482ed0656 0x17b464f449d80c2) (w 0x29c215849c8e83 0x20fc1938060893b 0x34c2053c0a7093a 0x356433f849d86be))) (q (q (w 0x4342c985411ab6 0x137c3898fc901d2 0x3f841d28c712032 0xad42d08f888f23) (w 0x29e03080a70b06 0x17023e1c2730551 0x1b4c2fd86810d4e 0x360c67b45c18dae)) (q (w 0x1b5e2f683530b4e 0x1fc626d84710901 0x218a491c0e30f51 0x16446c44aa38986) (w 0x2dc424b4b1f8bda 0x19d424a4b339206 0x119c33a8ad8966b 0x1f1c034888a95b3)))))) (q (q (q (q (q (w 0x2ea6238868896e3 0x5d60ba8177079e 0x1a225d7c2711bcd 0x8343344bbd859e) (w 0x2ef25fdc40d0bea 0x3c00a81f90682 0x14442a483cf0032 0x1a8c68587d319fa)) (q (w 0x14647ec47d3987a 0x1f4c6d181750792 0x1a8c03588770da6 0xeda3e9cc3d1876) (w 0x1f4c26d8c3b19fa 0x121a3e9c31d1bba 0x541a08bbd81de 0x2f441e78019001e))) (q (q (w 0x10c42914c3d8bf2 0x1a8c18f8da28a47 0x320615e8690989b 0x1b3c6608c530901) (w 0x344e2d8868c993f 0x31f474c86a517a1 0x34de6f48ee09a67 0x241c43d83eb0911)) (q (w 0x640774d5b8d46 0x41e08381669aeb 0x30246bac00f1ae9 0x121c0688e889b07) (w 0x159c23084869b13 0x370e61d8eee88c3 0x18946d08bfb1391 0x337627e8cdc97f7)))) (q (q (q (w 0x2af2224c4490f79 0x1a1c1568199007a 0x137c075891918f6 0x378e26f84109bbb) (w 0x17cc65a8b510529 0x2c244828c7b0d0e 0x1abc48d429589be 0x22c248dc54b0c72)) (q (w 0x138c71e4b519b86 0x35ac0fc4cb589b6 0x19f43538f311dae 0x41a6b5c5a90bda) (w 0x41e142817d07be 0x202c48285f31811 0xb4427b81f887bf 0x13de23884fd1aa6))) (q (q (w 0xc546cd84fd167d 0x137c3f58c3b10ee 0x13dc4a44c09864e 0x30ec6c184df10ee) (w 0x130a27bc0f909be 0x1b4c2fa84ff14fa 0x137c352847118f2 0x18246f088ca9b07)) (q (w 0x370e6e486690b3a 0x114463c86a71dae 0x223c6c18b650be6 0x302426f84f7117e) (w 0x207c27e8d7489ef 0x3ac1ef481f9876 0x3c0408543df89be 0xd7c24380d1051e))))) (q (q (q (q (w 0x1b4c0b782ab034a 0x137c1e186a508e2 0x11446e14d7584a2 0x5346ba8b650be6) (w 0x22fc44783df0fd6 0x37a45a782511bc6 0x3f2c5b243df89be 0x3bc46e486271aeb)) (q (w 0x9441ef84570b6a 0xf7e26f8de9169e 0x18942838c4d0e01 0x1c026c1c7eb0f9a) (w 0x189443b8507059a 0x3f526e1c4df1292 0x58c3e58dc981b6 0x223c42785091e36))) (q (q (w 0xc9c6c184df1b86 0x2c841af4d8389be 0x3ac15b8c7b0d0e 0x2c6a590c4df1232) (w 0x1d7463f880d0966 0x11b43ce87a50f3e 0x376c48b8349068e 0x232c2a283670aa2)) (q (w 0x236443c888f0fd6 0x17542ce8411117e 0x94431486690cd6 0xfdc31c8b4f0442) (w 0x2062208cde9088a 0x360c590841117be 0x137c7d583bf09be 0x137c660849c8823)))) (q (q (q (w 0xb442fa8302893b 0x11c42618c790da6 0x34ca168c4df0d4a 0x3ac6ad44b39ad6) (w 0xd046984b1b89be 0x354c48c8a7c9643 0x29f626f894908e2 0x355447d89190599)) (q (w 0x2f7e2838537081e 0x18bc0da83870b1d 0x1a8c7de8984836b 0x18cc380438789be) (w 0x29724c2ce4d059a 0x5345074d33829a 0x356e33f849c9aa7 0x1b4c629867f1a61))) (q (q (w 0x314e14580ed15ae 0xeda6b5cf9f1b21 0x137c2f986571a4e 0x18dc33446579016) (w 0xc0c1df8d59041a 0x19fc3538e4d093a 0x35ac32b8ad718f2 0x3f8434684df0fde)) (q (w 0x195e2228d26893b 0x356a629c4df18a5 0x31e626f8fbd1ab2 0x1562693c5a52031) (w 0x355c698455989be 0x30f626f8bd1187a 0x3e926abc3cf0681 0x21dc1668d5b9c9a)))))))) (q (q (q (q (q (q (q (w 0x2d3a6b5c4df1292 0x313451e4d839bd2 0x37826f1c6cd1b87 0x27ee410831d13f6) (w 0x2e3c28c85111791 0x20a24fdcc3b13f6 0x3a0a44cc9fb1132 0x37ee5da89fb8cf2)) (q (w 0x378447a88e90c2e 0x2ec45d688211602 0x254a714c83509de 0x1dac3ce8e510c32) (w 0x107c3bd875d12c2 0x386c5a6832b16fe 0x55417689c50a4e 0x18e44108bb1175a))) (q (q (w 0x38a441a8cdf09de 0x38a641388251132 0x109c71ac4cf0a51 0xe4c33a89b29c87) (w 0x17a40fe85570aa6 0x8844b08f990662 0x13143be8de9169e 0x390c2938525083e)) (q (w 0x266c5d88155169a 0x20743f7882b106a 0x206c31c848b0d5e 0x209441088991c52) (w 0x22667cc83308727 0x32121c9c393104d 0x38a6241811108e6 0xef421d80650e61)))) (q (q (q (w 0x36c0859001200e 0x13bc2938e1b169a 0x38a672e8e289c8f 0x662744c0a50065) (w 0x33f47d84e999cba 0x20d461d831d171e 0x241c3138de29d6b 0x2e3a6f1c91f1b06)) (q (w 0x3b763f98bfb20aa 0x15145cf8ba31ec9 0x16044ec878a9ddf 0x19ac72e81b70d8e) (w 0xdc8108ef50cda 0x20a201bc6d90b36 0x9042f480371dde 0x2d341958331061e))) (q (q (w 0x2eb466f86af05da 0x386c31c82751762 0xde2778527083a 0x40242f48279173d) (w 0x55401b42798662 0x319201bc4ef0ba6 0x371421d896105e2 0x3a6411087cf0b03)) (q (w 0x149470d84c51b06 0x206c0aa8b4d0a4e 0x337c1c886390fde 0xdc2778bb1175a) (w 0xde41383931d6a 0x149c70d8b4d0b01 0x217a1c9c4ef1762 0x1606075826b055a))))) (q (q (q (q (w 0x29404380330221 0xde01b88248ba7 0x19a274cc19f1fad 0x149c198841d0482) (w 0x2c4c14784869d6b 0x18240aa8eb4851f 0x31f434b85ed0dc6 0x246c277895b05be)) (q (w 0x5545248cfc9237 0x246c16f8835203e 0x256c4a2883492b7 0x13bc66549458bda) (w 0xdc48d84c5128a 0x3cbc1d54037904a 0x246e5ac808708ce 0x15148048b8b0aa1))) (q (q (w 0x184414891706e2 0x21ec1f5891b0f9e 0x18fc35189071042 0x206c4da86410612) (w 0x209c415882f106a 0xcac1988225103a 0x2516293841d1c36 0x251435184e70dfd)) (q (w 0x2516195830b106a 0x9ac6d08b951aed 0x251418087ef106a 0x25160aa803705be) (w 0x13140aa90230a49 0x384c3be4945928a 0xcc47fa863f12b7 0x386c6e2882f1627)))) (q (q (q (w 0x13bc5d68cdf0a4e 0xdc16f894502aa 0x2e2e28c8b8e928b 0x2e5635186d3203e) (w 0xdcc234804b1365 0x7ec75581ff12c2 0x20a415481b303f2 0x1a9c3738a910616)) (q (w 0x1b4c79086810d2e 0x26d4262902f1b8a 0x207429285271c36 0xdce5d8882b0fde) (w 0x2e5441a899b02aa 0x19124d9c48b105e 0x25144d94c7d845a 0x1a5c5dd4945806e))) (q (q (w 0x2a4433888e89367 0x337e0da80149777 0x21226d0cc1f0fe5 0xdc4174eab9622) (w 0xeac1bd83b69d6b 0x21c48d87f10f16 0x10741a98d811cba 0x14942938821098a)) (q (w 0xc24811891b936a 0x3ad416f89450662 0xcac1858d5a9de7 0xeda6adc2df00c2) (w 0x14442628e192076 0x3e2c59f828b0512 0xcac1858aef0a4a 0x26d441083531ab6)))))) (q (q (q (q (q (w 0x3bcc7d387ef05be 0x3ad44a28037106a 0xcc448d8308806f 0x38e248dc2df09de) (w 0x9141248d29061a 0xcc4305832b1f06 0x20ac40e881b199e 0x2afa577c7cf09de)) (q (w 0x2ec42938b4d0492 0x2bbc4e882210662 0x20ac01b84ef1236 0xb7c4a2881d0fde) (w 0x20d201bc1551d6a 0xdca48dc037172a 0x3ad448d815509de 0x3ac2434037806e))) (q (q (w 0x2a444d98af886e7 0x2516574887e9237 0x26ce07582ad13e1 0xa0201bc0371049) (w 0x20844b082671f36 0x149c4da84c90846 0x20ac40e8e1b0a4a 0x117a55fc2ed02aa)) (q (w 0x2cf402e80bb07c2 0x38a42438821068a 0x86441787ef0a36 0xb0436a8303019a) (w 0x390c32189610baa 0x285c71488210862 0x5140a1862b013e 0x1c0c304815f1f82)))) (q (q (q (w 0x2afc27384ed09d2 0x90412282490616 0x206c17689c50656 0x55441587ef103a) (w 0x1c1c4178db10f62 0x3b44351851b006e 0x2a1c72840cd906a 0x8942f481ff02fa)) (q (w 0x50e17689c50656 0x50c3f789b31035 0x149c31c8dc50efa 0x2d3438f8bb11c36) (w 0x1abc06686d909de 0x207428d80370d16 0x3360aa88271056 0x1ec4410815f0ba5))) (q (q (w 0x1c1c4178db10862 0x1494294899b083a 0x33426286c1203e 0x55428d80370916) (w 0xcc43b78eb2819b 0x2d2465645d382aa 0x2dfc75945e994e2 0x37142f48393061e)) (q (w 0x17a65a68e1b0a4e 0x18e438388351336 0x554415881d0916 0x3e644e986d48d83) (w 0x5541988eb305be 0x42c00f81308edf 0x6045dc401f81b2 0xb14163890d003e))))) (q (q (q (q (w 0x19047cc875f0656 0x1dcc3b782450492 0x2d043be877f0e9a 0x149c4da84c90846) (w 0x20ac40e8e1b0a4a 0x2542098c82f02aa 0x1dbc16f877d085a 0x298a3a6c1550662)) (q (w 0x1a2c13a890d057e 0x554195830b0f9e 0x11c56c849892a3 0x3d0c08480d11756) (w 0xb1c00f8c7f0302 0x39541de89610e96 0x13a42768155099e 0x24616380908303))) (q (q (w 0x10b45a089610e7a 0xcac4a881810a52 0x1f3c0aa882b103a 0x254627484ed105e) (w 0x4c24e9c42d1c69 0x4c60aa8525098a 0x9141248f9912a1 0x13b43be8db10e9a)) (q (w 0x55441789d3103a 0x1c7c351813109d2 0x146c01b86c10d16 0x20a24a8c82b0f9e) (w 0x8a45528a470c56 0xcc47598f99045a 0xcaa531c1551056 0x9244b08f990122)))) (q (q (q (w 0x131480f8a63048a 0x1df41de873d12a2 0x4c427384ed09d2 0x20bc3518db113a6) (w 0x3343e786c10e3e 0x146c01b868b02aa 0x336413882b103a 0x4c6306836d122d)) (q (w 0x40a239ecbad11b1 0x13243a6495189de 0x1824333474d898a 0x151c58f8fa11186) (w 0x1862461c5ed0b22 0x19ea30cc6e3045a 0x1c8c3b84a63858a 0x113c22183b6957f))) (q (q (w 0x334035882e889f 0x3b1424d4ad9936a 0x23a41b3867515df 0x20a44d988c2963f) (w 0x1d4c3f78835163e 0x2b6438f873d0efa 0x149c264841d083e 0x146c01b868b0a4a)) (q (w 0x390c07c8003019a 0x2b665f48e0a9187 0x152c357882f0862 0x1ac35180f90006) (w 0x13b42738e43019a 0x230c4cd88c309d2 0x40940a248c38916 0x1f14052815f1622))))))) (q (q (q (q (q (q (w 0x13bc4cd8707184a 0x1494218843309ce 0x131426d84e30a52 0x146c01b848b1186) (w 0x13a426485249187 0x2d265a58c7c967b 0x20825a5cb111075 0x10dc3d448c39186)) (q (w 0xeac04380750036 0x33cc24a85a706c2 0x39746598d4108ce 0x149429384c5083a) (w 0x20ba5cacd8106a6 0x2ee628d80370e0e 0x5e40688b8912b9 0xd4c38f8e7d0dae))) (q (q (w 0xecc2ca8fc0984b 0x1ec4043815f089e 0xbc45a48f98810f 0x2ee46d88086889f) (w 0x13bc61286a30e0e 0xd4c3f88b9509ce 0x146c01b868b1186 0x6dc02d4087819a)) (q (w 0x20bc36087ce9187 0x1b06043851b006e 0x42424d80471755 0xb1c00f8c7f1e86) (w 0x9247cc89611ba6 0x2d043be876f048a 0x274c59e882b0f9e 0x108c29284c51a46)))) (q (q (q (w 0x1abc56c476f8a4e 0x2b664e9881d0d46 0x3e644b080911ba5 0x1cec3be82450492) (w 0x3aca048c9d30eb2 0x14740488331089e 0x20ac3e7877d15b2 0x36c44e986af103a)) (q (w 0x1dbc27684e70d46 0x1b0431c871f0d46 0x146c01b868b167a 0x55404380cd0a96) (w 0x21e00a8340806f 0x149c29284c91681 0x113e3058e12819b 0x3332360cda91165))) (q (q (w 0x1cee41d87fd1f5e 0x19d448c85511081 0xd141b0849508ce 0x22c2da83b30762) (w 0x30ec48385d50e76 0xc0c0fa8fc48e77 0x1dbe35188770da6 0x1d4477d8b1f1195)) (q (w 0x1cf440c877f0562 0xdc2458b3d0ede 0x9d41c880f90006 0x1314293841f1c36) (w 0x38c3d3476f8a4a 0x2694684809f01d2 0x1c1c3e582b102be 0x149c20e84330ede))))) (q (q (q (q (w 0x378a3b7c155006e 0x1b4c76e80eb1d9e 0x241e4b786a31876 0x1f2c427895d1b75) (w 0x1314219890715b3 0x241c3838ad8920f 0x55429385250866 0x1b023b7c0370ede)) (q (w 0x1df43a88143163e 0x2eb431c8b4d024e 0x50e70d90291762 0x11a43a88adb0efd) (w 0x2eb44748b1f0ce2 0xc0aa81428d83 0x3ac6dd414381f2 0x1b046d488430f82))) (q (q (w 0xc2938e1b0866 0x1dbc0a1815501f2 0x77a0a1c0370d5e 0x22140bc808b0b6a) (w 0x3e40018eef173e 0x5fc4f3476f8562 0x1dbc5cf855103c6 0xc2a28ba3170e)) (q (w 0x78e120863901f2 0x22fc7e2870710ed 0x21dc055476f900a 0x5cc0d688cb0e0e) (w 0x1dbc0f182b11d4a 0x271419582250616 0xdc3578b3d05da 0x131470d85270286)))) (q (q (q (w 0x3b0a0f1c1550a4a 0x9ac42f476f8e0e 0x3ac767876f111e 0x213c383873a8edf) (w 0x149420e84c50ede 0x78c0aa896f0a4e 0x38aa0f1c143006e 0xbb44e2832b044a)) (q (w 0xc5d8873b969a 0x40a45d6863901f2 0x2bba3b7ce1b0a4e 0xec442183610a8a) (w 0x20ec04585b5095e 0x38ac44c44af9082 0x3ac76782990442 0x1dfc3be8751095e))) (q (q (w 0x18e407c8003169a 0x107470d9029175a 0x1dbc5d8896f0a4e 0x5540f180370286) (w 0x1c7c10e8e448287 0x95418e8ce70176 0x6b47858ea502be 0x1dfc3a88b1f118a)) (q (w 0x1f141588085167a 0x107c219880f119a 0xdc28d868b136a 0x386c0a180f90006) (w 0x14942628527083a 0x3ff44af811483c7 0x4022257c96f01f2 0x89406888c5176a)))))) (q (q (q (q (q (w 0x4544bb832b1666 0xac472e82ed138a 0x23347fe8889095e 0x3e400188b9101e) (w 0x1ee41588d08895f 0x22c15881148edf 0x25cc49a485f8ede 0x99c371896111b2)) (q (w 0x34414082650ce6 0x894124863f10be 0xc17689c50656 0x33d43b7485f81f2) (w 0x1ecc0458a669133 0x25bc44c80eb12ae 0x12bc211843710be 0x386c26281e3167a))) (q (q (w 0x50c01b85270a4a 0x29431b414382aa 0x57c04289a502da 0x3bec421416d8cce) (w 0x254c59641e392de 0xcac1128e57049a 0x2c7c0f182ed138a 0x1db43aa87690f3a)) (q (w 0x1ac39e83bd0eba 0x107c21984c50992 0x122c29385251c36 0x3d1c1c880f90006) (w 0xdc0aa86391f0e 0x2ac47041e38286 0x151c2cb89411e62 0xef43aa8b1f118a)))) (q (q (q (w 0x13247c388cd0562 0x149470d89b5083e 0x55407c80030a4e 0x2ae0a1803703c6) (w 0xeca0f1cfef1195 0x12be1a9808b0b5e 0xbb442fca491f85 0x3a407189570f26)) (q (w 0x1df40ff888e9133 0x380c212824700d6 0x2714176832b0ede 0x132444c8ce51076) (w 0x221470d80f90006 0x1494262841d095e 0xdc0a180ab0a4e 0x9640b640ab82aa))) (q (q (w 0x5b60a4885c8287 0x21762e38de11181 0x236e2e285c711b5 0x2c043ae822b18c1) (w 0xd32483c85d1bc2 0x25061cf8399004a 0x37b24abc3671381 0x183c1cf8bb31ece)) (q (w 0xd9c6f08b010a8a 0x3784462460f8862 0x291c7528609035a 0x3f024afc8b9063a) (w 0x217430787c102be 0x217627380f90006 0x153c2a6825f0731 0x190c164826704fe))))) (q (q (q (q (w 0x924195861b12c2 0x1e744e282ed048a 0x2fa4321425f8eba 0x10c435185d90a9b) (w 0x3e4001860f04be 0x13a427684ef09ce 0x97e2188b690156 0x57c75281ad1f81)) (q (w 0x36c412f87bf063a 0x139c01b8e8712be 0x217212fc6a30156 0x3a9430481ad1abe) (w 0x139c420831d148e 0x3a1c3518b111d56 0xdc05584e704be 0x241c2a28bb284bf))) (q (q (w 0x122c31c8efb03c6 0x20641c880f90006 0x1a046d1461b8562 0x1ebc6738ea503ce) (w 0x14a446584c5035a 0x238438f84310c1e 0x22fc40c82b10c36 0x146c345825f11b2)) (q (w 0x13bc07c8003006e 0x97e05584e909da 0xf644a087731ca9 0x2764200461b8732) (w 0x17ec7e18ff10ace 0x3e1c7e2831d0312 0x390c70544018d46 0xc3578a470c12)))) (q (q (q (w 0x152c27484ed01f2 0x139c20084310d46 0x100601b825f0156 0x1f2a30dc61b0a51) (w 0x186c20e84330286 0x17b477d81e306ce 0xe4407c80030b52 0xac440c88d90a96)) (q (w 0x3b920a1c48b09de 0x23820f1c36106ce 0xc0a1861b0862 0x78c46c854b01f2) (w 0xdc12f840109de 0xc742e141438156 0x50e0aa814283c7 0x27b212fc4431ad9))) (q (q (w 0x36c43b744018d06 0x2e3c38388891132 0x2ac27381430d46 0x34481345c3806e) (w 0x22c17682b1022a 0x3f0a2e1c0370b86 0x38c3fd876f863a 0x22c08a80eb01d2)) (q (w 0x5542e1896f1696 0x1e9a2e1c143006e 0x38c4ae82ed10be 0xac40b6811501d2) (w 0x50c2e1888f0116 0x2ae01b80ab09de 0x50e06e80d50e61 0x395429383950935))))))))) (q (q (q (q (q (q (q (q (w 0x13245d5416d9c86 0x149470d849b07f2 0x10bc71a45c38a4e 0x5b403685c31caa) (w 0x34c39487270e6e 0x144459f406d8042 0x21dc5fd82cd1b36 0x1f343838c3b123e)) (q (w 0x37c7b48fde82db 0x1d7c133828101ae 0x1df431f8249048a 0xc59e89c505da) (w 0x317c154442f8846 0xeb22b6c19f0ada 0x1f922e1c5af06a6 0x1f7c3f0816d085e))) (q (q (w 0x386c055827500c2 0x5b629284c50a4e 0x386c29380030e75 0x256a217cbb12052) (w 0x1b042178eed0c16 0x386c0b687eb2052 0xc13a80610fbe 0xa420b6c0ab0fc2)) (q (w 0x2c946f342918b5e 0x1f3401b854913b2 0x2742217c0ab0d46 0x9ac155830118ce) (w 0x6b418a82a08e6f 0x3b7c729842f030a 0x5bc15587cd0e6e 0x10be055826b006e)))) (q (q (q (w 0x1f5239dce1b0d81 0x6ac14c87af81ca 0xaac3e682a712f2 0xbc4196485d82de) (w 0x149c70d8e2b1556 0x23c437488eb0c2e 0x1cec42e830b12fe 0xdc3f080031762)) (q (w 0x5b43e8842f0fd6 0x36a43ef485f8156 0x1fac01b87e510be 0x2ac0b687d1085e) (w 0x22661558af690bf 0x217c44c8ef70fbd 0x5b43e8842f0fd6 0x186a0b6c0ab006e))) (q (q (w 0x10be21883670c1e 0x183e33a848d0ae1 0x190c7048a1519b1 0x8a4197461b8a52) (w 0x2d043aa816b048a 0x2d9c2b0461b8c36 0x170c2d78353083a 0x2a942b987dd0a86)) (q (w 0xc1b083710c36 0x217e27484ed0fc2 0x12642bb80490c35 0x1f5c044860f10be) (w 0x1f7c6d887ad085e 0x1f84001803700c2 0x291c30484e909da 0x2e3c38387e50d46))))) (q (q (q (q (w 0x5b427787eb09ce 0x25a43d7442f8156 0x10bc155816f1e0a 0x5b427787eb063a) (w 0x55405580370d5e 0x10be06e873482db 0x125c082810908d6 0x186e24d83711a46)) (q (w 0xbdc2b682030ae5 0xa14339867704ce 0x42c39a80230506 0x2eaa141c0db0992) (w 0x125c082846901ba 0x21a17bce1b1a46 0xb3c2888689001e 0x3e2c313817503f2))) (q (q (w 0x27641858b3f0dfa 0x21dc16f85491ba6 0x1c1c61d891f00d6 0x1a8c0b680ab00c2) (w 0xb3e48788e8810f 0x126c212804705ed 0xbde293861b0212 0x42c21d80651ed1)) (q (w 0x10961b680db167a 0x125221dc0f1119a 0xbdc21d856d921e 0x386c6918087119a) (w 0x149c29282cf098a 0xc74141443b82da 0x3cc3518db10922 0x348c2b6816d01e2)))) (q (q (q (w 0xb3c6d8861b1c36 0x10ec351816d0a4a 0x126c023806c8507 0x1b66918109020a) (w 0x9143aa816b1549 0x14943a680cd0c7e 0x348c42085270846 0x1b407988490d46)) (q (w 0x3c94762443b908a 0xd8424a867508d2 0x224036843b0b86 0x26d421187b31076) (w 0x211404388491b62 0x348c01b86a30506 0x1314293841d1c36 0x3e4a036c16d0a4a))) (q (q (w 0x1092141ca3f02fe 0xb3c39e82f701e2 0x5b469185271c36 0xa043b68952859f) (w 0x33431f82451ba6 0x149c4e282ed01b6 0x243c24a82cf05ef 0xb3e0b6873d1a46)) (q (w 0xe4c3be8b7f0ba5 0x254470d8d23167a 0xe4e6918e1b0d82 0x261c38f83211235) (w 0x25441c986391626 0x1b439e82cf109e 0x149c691851b0d16 0x5b429284c51c36)))))) (q (q (q (q (q (w 0x21c17b88c480db 0x5b429284c51a46 0x18403688431182 0x202408540878156) (w 0x386c2938d2314e2 0x232c4a88ccf1c8e 0x1b44608843010e 0x2ac030816d1a46)) (q (w 0x8c40a8ec480db 0x414085849318fe 0xef43a880db010f 0xb3e27484ed1caa) (w 0x1d5404342f793a6 0x37406a880c810f 0x133c1674087810e 0x1d8a167c16d00da))) (q (q (w 0x9a407980ad0046 0x42c1918225058a 0x374c1428281020a 0xc864e282ed01b6) (w 0xe4e30787390ae9 0x1e740438675091a 0x14a2043c75d077a 0xb3e0b682cf0642)) (q (w 0x21b2212ce871199 0x139c21282cf1d0e 0xc8471a42cf80da 0xb3c46c8879010e) (w 0x1b427484ed09de 0x1b417b808782da 0x10bc08242cf82da 0x124c1b882690212)))) (q (q (q (w 0x183c2b88ddf1cce 0x36c416785c70b92 0x21c0b6806d0d46 0xb3c46c82f6859f) (w 0x21c0b6806d09de 0x15c43518afa810f 0xcdc19d8879063a 0x3e640c08dd2859f)) (q (w 0x924122877d1c16 0x14a432384c513a6 0x17320c0c4e909da 0x3e6417885eb0a8a) (w 0x24475983310c8a 0x10b43ac87970efa 0x21246d881810a3a 0x1a8c38187070c12))) (q (q (w 0x213c422831d171e 0x5b435782cf010e 0x13a427684ef09ce 0x3eec140408780da) (w 0x274c12482450303 0xb3e32382ed01b6 0xb3c28e80911389 0x1c1c30488c51b62)) (q (w 0xc745c786a30e06 0x230442188611196 0x13bc27684e9010e 0x2ac030806d09ce) (w 0x3ba457e406d82da 0x1b41558237131e 0x3f341534087806e 0xb7c6e9830b12f2))))) (q (q (q (q (w 0x3b7c3c640918556 0x19645cf81dd0356 0x17438f85d50caa 0x2bc408586d30daa) (w 0x3440728179030a 0x2446688a19183e 0x146c34582ab02de 0x21c29284c50157)) (q (w 0x8de036816d006e 0x15440bc834512f5 0x151436a85d5173e 0xbc62d789a8859f) (w 0x1cdc6e9830b182d 0x272a17bc2ab05be 0xbdc50c8c1f030a 0x25a2190c2ab04d6))) (q (q (w 0x6141e384259dc2 0x334450c8b6501ca 0x2ac04884db09c6 0x21c40c82ab02de) (w 0x5b401b823709de 0x3bdc462408780da 0x8de17b891e8157 0x1cf477b85e91195)) (q (w 0x149426280ab046e 0x232c73086d28157 0xc8438f8ef70122 0x149426280ab0c72) (w 0x21c0b6851b0d16 0x24601b806d0556 0x13bc1908ef71195 0x1b40b680370122)))) (q (q (q (w 0x3bdc4304091810e 0xdc03680870122 0x1b63058b02806f 0xde0b6815b006d) (w 0xeba043c0610fbd 0x22c6c083531fda 0x24681c817120a6 0xe3c00a840116b1)) (q (w 0x12bc3f883af0816 0x672055c3530116 0x5b670f8df304ae 0x414211bc00f0681) (w 0x3c0c6c142f781b6 0xa62190c2ab1bd2 0xaac0d281ab178e 0x2194396440182de))) (q (q (w 0x3cc0c187470e46 0xa14112826704d2 0xcac14081050646 0x10be17680db0662) (w 0x10bc21dcf7f0215 0x182217c2ed01b6 0x15b681c8091031a 0x2e04167817906dd)) (q (w 0xdc41242cf8a8a 0xa542af890486df 0xab40758abd18f6 0xa56135871509be) (w 0x207416f80db020d 0x2c04115881b1056 0x170e41088271bc2 0x1b4c2fa86811f9d))))))) (q (q (q (q (q (q (w 0x2c040cf85c315ae 0x20a441087cf104e 0xafc38a84df0fde 0x170e1b783270d16) (w 0x3cdc03481630f61 0x36241a28bd1073a 0x20843e7881b06ce 0x1a9433f87151052)) (q (w 0xc9c2e184df1e76 0x3d2c3d845c386de 0x174e3358ad3083a 0xb7c7ea80d1059d) (w 0x90412983310f62 0x534304819f0ba6 0x360c1b38de11602 0x20a441087cf104e))) (q (q (w 0xa5438a84df0fde 0x1a2c2de836f0b86 0x18a41188668852b 0x1fbc6c18ee11fae) (w 0xa3c5e884451bd2 0x363479d867f0d4a 0x137c2e182950bda 0x3fe2118c36f0e2a)) (q (w 0x3f2c1db428f89be 0x366a14ac7150cae 0xa3c14a42cf9f96 0xdbc26f823108ae) (w 0x2eec2738cc88463 0x20d43048dc2852b 0x20bc413849f1bc2 0x8c426f87ef1042)))) (q (q (q (w 0x29f41db45c386de 0x252443b85f917be 0x20d22e9c4df1b22 0x20bc3e785d3052a) (w 0x235a14ac82109be 0x182c6ef85770cde 0xd9c4178781106a 0xa5434580f9057e)) (q (w 0x2084118836f0b86 0xc2c0518b4e852b 0x150c0b188f91472 0x377c27387b10cde) (w 0x20d43058bbb1abe 0x137c3f7882f0f02 0x16fc2e182951042 0x28e1b7868b0462))) (q (q (w 0x20bc4138b631069 0x191c1eb875c852b 0x5ac124874f15f2 0x23e4186830f1c72) (w 0x15dc709866f0092 0x10243058ddf1516 0x2074415882f106a 0x3a467945bf86ce)) (q (w 0x208438485be8b87 0x20a41b782310146 0x1c2458d8d6a8147 0x40240bd82808b7f) (w 0x38a4068895505da 0x20d414a837102c2 0x1fbc40e88270b7e 0x209426f882f1056))))) (q (q (q (q (w 0x5ee11880a3006e 0xaa441a830b130d 0x150402c84e70e12 0x1d419283ab0a72) (w 0x206c34383411b3e 0x35046598d810fe2 0x1fbc72e817b06a6 0x209426f8231105e)) (q (w 0x10e20bdc0a3006e 0x1d740ff87890d3e 0x191c2ed85d90efa 0xd3c7d443258c8a) (w 0x58c1d485391a9a 0x384c192830908b2 0x20d414a860b06c2 0x16e441381310f02))) (q (q (w 0x20ac40e83910d16 0xdc41284df105e 0x8c4051817b0f9e 0x1c246268d9c82f7) (w 0x1b54745881a852b 0x1a0c33f8ac30ace 0x58c6a645d381a2 0x17e457c83b70612)) (q (w 0xa5441a85d30baa 0xd4c6598d3f0fe2 0x1fbc41784df02f6 0x8c40518037104a) (w 0x5ee33b85cc8147 0x8c61d980530751 0x20a214ac95d0fd5 0x1b8447a40a38146)))) (q (q (q (w 0x9a439345d39bc2 0x1b7c0b5867b0e9e 0x176479345e98b9a 0xa922f5c6431c12) (w 0x67c78585f51c8a 0x186e15888011602 0x6ac19881d70655 0x3440d7814905da)) (q (w 0x16d40458115022e 0xdc158861b10fe 0x19a40a8844883af 0xc2c2fa82570656) (w 0x18240cf82a71e16 0xac44008de11602 0x11045a981148893 0x112443f85b50116))) (q (q (w 0xac40eb8cb505da 0x62c59441d7806e 0x3f440d38f33196a 0x94443f85b50116) (w 0x200415b80eb0532 0x2c040cf8f0a834f 0xadc14c81e7034e 0x20040eb883f01d6)) (q (w 0x5b40d741a7806e 0x22c2da8e5d022a 0x69c451416d8562 0xf5c5c141a7806e) (w 0xb2a0ebcba70732 0x99c140832b024a 0xd1c3be8aab1d96 0x3ac427986db03ae)))))) (q (q (q (q (q (w 0x3a94785830b03f6 0x2c041158615033e 0x200445383671bc2 0x32d423f8d2e824b) (w 0x16d4045816d022a 0x1abc13a812510fe 0x69c81882b10c72 0xa62092c0371146)) (q (w 0x49441f80eb174a 0x49601b88010562 0x5b601b88011dd5 0x20fc176830b1409) (w 0x22c2c08ea5022e 0x127c552887f033e 0xac40b688b10c16 0xc3ed81251156))) (q (q (w 0x5b601b88a30146 0x69e580819f1261 0x75e01b88a310fe 0xdc15bc1af0229) (w 0x75c3b7808b0562 0x1a2c0b6871f0562 0xc01b87db024a 0x104460441258146)) (q (w 0x3eac167416d8e2a 0xf7a0ebc28f08ae 0x2612165c7150822 0x21dc285887b077e) (w 0x137c35187091292 0xd1e07687d4859f 0x20643518c3b02e9 0x1c54208816d02eb)))) (q (q (q (w 0xd9c76285d282db 0x27ec3e843df8a8a 0x1b8442e8bb511d2 0x1f84185830d0ba6) (w 0xb42224c6171602 0x11446cd42d18e2a 0x11fe38a8f370a7a 0xb4423f81491a01)) (q (w 0x217223fc4df04ea 0x37822c0c7cd1a6e 0x137c0eb44498892 0x139c23f41d78e2a) (w 0x75c3eb84491d62 0x1c5426f85810fa2 0x28c0b683270fba 0x38c79f416d824a))) (q (q (w 0x364c566811703af 0x16fc224c2b102c2 0x11fe0b681250146 0xc547d287371c99) (w 0x1fac384894910ee 0x137c051847f0f9a 0x1ea223fc16d024a 0x38c0398793093e)) (q (w 0x5846c98acd022e 0x3d3a2c0ce650562 0x364c566811701c6 0x16062c082b102c2) (w 0x38e4708817d0fa1 0xc2c186830f10ba 0x2be22dfc7e10006 0x1eb4125832d16ea))))) (q (q (q (q (w 0x139c29c814902c6 0x16fc47c89870d2e 0x384c1b885eb083a 0xc5b18131154a) (w 0x182c2a287e109be 0x28241248af8865b 0x2a9470983711c72 0xc343058b630262)) (q (w 0xcb43f245bf861e 0x5b423f85810fba 0x2d42092c1250146 0x3a0a0b6c0372062) (w 0x245c37183710ce6 0xcb6187830d154a 0x15bc24d8dfb0929 0x38e406e8c5488ff))) (q (q (w 0x245c30783710bd2 0xc342a286e1154a 0x39414c456f861e 0x25a43fb858192f2) (w 0x17ae40082ab02de 0x15d41b880db03a5 0x20fc2b7832d08fe 0xc2c186830f0bd6)) (q (w 0xdc2a288a710b2 0x2ed40788e2283a7 0x28ec4c686171ca2 0x34022fac6e91762) (w 0x2b142fa460f829a 0x74c30745f59476 0xc6618c8f0c83a7 0x20fa2f5c8010bd6)))) (q (q (q (w 0x228c0b685eb03a6 0x207c6ba416d806e 0x13dc14784571bd6 0x104426f80f904ea) (w 0x5d41658b230e2a 0x1c5420880370d5e 0x5d6051812502da 0x240c2358e511ee9)) (q (w 0xf6c13c41d3892e 0x5f407d8555173e 0x19ec0ff8ecb143a 0x74c07884910e5e) (w 0x1b7423f857506e2 0xc342a28bad065a 0x378444241d3861e 0x3de213cc6e10ade))) (q (q (w 0x74c000828301ba 0x151413c8bad0003 0x34f46928d2284f3 0x9e631c82790597) (w 0x524691828303a5 0x9e46f5894f09ce 0x17d20e9c5450c72 0x389c0844279975a)) (q (w 0xcb60ab80691faa 0x9ec33d848f0209 0x1b4c58b869704ee 0xcac5ce82df05c2) (w 0x381213bc545065e 0x3c6c29e845105a2 0x9dc0a4815719ae 0x9e427384f509e6)))))))) (q (q (q (q (q (w 0x74c13a871509be 0x137c38a82cb0d5e 0xf7c5da81f283a7 0x2d3a0f9cddb0ba6) (w 0x1ff4155827792f2 0x9ee0338bf484f3 0x9da0f9c36703e6 0x3eac27f82ab079e)) (q (w 0x115c6f5898b1202 0x1c5426f85b5051e 0x20ec6f4827884ef 0xb2c18581f304ee) (w 0xe7213bc4df0e2a 0x1a47ea832d0052 0x185c27389f50f66 0x2c646f08eb11602))) (q (q (w 0x9e2168c5451076 0x2c5a13cc7fd1dc2 0xb7c1718e5302f2 0x13cc0a6832f0656) (w 0x378475886170c2a 0xb2c1688de904f2 0x9dc2a284df0e2a 0x4940b6817503a6)) (q (w 0x90477842798146 0x524374832f0c12 0x9e46f5894f09ce 0x1c5426f81d304ee) (w 0x4940ba80a302da 0xbac06e828083a7 0x19e43a787570e4e 0x23d44748b1f01e6)))) (q (q (q (w 0xbac63242779bb6 0x15dc3df80f31c72 0x139c37089f51516 0x1c54165836704ee) (w 0x9de187830d116a 0xa3c22b8fab1fcd 0xc8213cc71509be 0x9dc30742cb900a)) (q (w 0x9e444082cb1082 0x137c38a817503a6 0x5b609280a302da 0x5d623580f10f05) (w 0x2a9448b83711c49 0x11a41648a6283a7 0x1ca43b5877f0622 0xdc424d4007800e))) (q (q (w 0xf44003427781e6 0x146428881751c7a 0xc2c45388590dde 0x11ac6f741759162) (w 0x5d45f481d284f3 0x15142e688b110b2 0xa0c06e8c5882eb 0x9dc13c81750507)) (q (w 0x229c2a285cd0262 0x354796417590b2 0xa0c0e942c984d2 0xdc40b587530592) (w 0x15142e68aa5122e 0x1c0c273817483a7 0x21640e98609147a 0xc2c45886a3114e))))) (q (q (w 0xa840d587f682eb 0xaac135816f13b2 0x1a8c1858175107e 0x96a0bac0371162) (w 0x20fa12dc3671bb6 0x5d430782cb8bd6 0x2baa0bac0371156 0x233447081d31cfe)) (w 0x5b416741d38616 0x29ec5d342cf84ea 0x1c39785d9143a 0x78a8a)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,11602052044980465552739388027334861015737583443993),(1,548888),(3,1348690370678647079922546962484431421792000803580302901252),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,657604719426961424),(15,270233571573309445),(25,66800826099900788803485832),(26,71335072983970160288530573),(27,139096341880919),(42,1035923583082487951),(47,144128933447737351),(48,1139537711398584407),(53,1148557009375502556),(54,626464157735029014700353110096),(60,720660062952104069),(62,936859236700397701),(67,9334863232799689334808),(72,8560329707622726181017),(78,6510329936),(81,1139537160837210199),(83,9372085527155850346583),(85,626467786062473783473385840793),(102,123314603042287727302688800),(122,7674566190327542120583),(123,3173137230899041058820),(127,29319919473868721944207383),(128,999908529421893767),(131,17614319682943736301792859883428847636),(146,76473044619786444100788248),(147,980486898419940586668629180448),(152,508963389520404559),(154,4686036006804967432272),(159,4169419074803425943564),(161,15089733919008555704326),(165,13745237663752),(174,62128917299217),(179,2150098844208105591415719610859524),(180,102816283787411),(181,161631296610310),(182,76473450457222090045841495),(183,12148088965),(186,344405636748242491145764586324835416334361),(189,56629077106735),(192,17614096554156082120646062487361650708),(193,1315106069726666756),(203,810742502202318980),(204,1026920232118329476),(205,1026919682362613892),(206,1026919682631049348),(208,1801492083522560018),(209,2821385952321448669247605760115924944408272958),(211,9408668196554935033929),(212,1040433780048076967),(215,1008890439170834528),(218,1040455772629491847),(220,1035923583082487942),(221,69827377856572),(224,1035941177416278183),(225,90713736257586),(226,52232104517700),(229,1035946123473518759),(233,23112782560136728578907917517947152188910531420185),(235,76773025234158532221239422),(241,140203236073625),(242,1806001728584532012),(246,6510313552),(247,8523152441015829856305),(249,314467903544975822719141011481),(251,8523726907),(252,102266259734690),(255,1819524075560099884),(257,279808000370424893023302664236),(266,1148557008704381090),(279,139104395993248),(280,1044949476249731207),(281,105015844151461),(283,65894242622850079749456006),(295,837766848812695697),(301,255045269985431162927821406212),(302,90713736257556),(303,8560329695528098078856),(304,131953274978448),(305,1031423831812808851),(315,463922444504342535),(316,51682885181459),(317,454903699236659205),(321,17614319710176301435174906840804802565),(327,1139543211977056457),(328,76473007604735746594119816),(330,1143996227424518168),(332,76471347307691621823561876),(347,8264970091475082723424),(349,136904768397465),(356,1002761960408134033093993635859),(357,1139533862369230900),(358,105016045502636),(359,5172640916112701717040880660701237),(362,1121523314164293729),(363,122059683528839),(365,124258908332187),(366,563017031214342189),(376,1031448572972048548),(379,11140505625),(386,16912982196),(388,92368641335345),(394,140200551743650),(395,9445881505701738938530),(396,1139515721233277090),(401,29140078297108),(402,1416251146015577961226489361210835857670799385),(403,139104395993241),(409,80273342496835),(412,136904567234713),(414,887298196832829572),(415,896305396087570564),(416,950348591616016516),(417,124804368744580),(419,6678405983749633261592),(421,1459208065542299652),(422,1459221259950268420),(427,8560320698774204096645),(431,1026932878649892996),(434,508963389319012425),(436,127004935659667),(439,1139533862302326871),(441,990907379897245849),(442,12027736550504854511622),(444,139103321743486),(451,77380661434356521475252377),(453,963883583378350214),(454,1035941177416278150),(455,1035945575865442438),(457,60814736668099663551592576886139109446),(465,8117513229722710491144),(466,1139547610426384532),(474,1576329145255452749),(475,119860593524904),(478,15053020595190753755202),(480,923326993851793540),(482,436891499951816712),(483,932334193106534532),(485,277331515939669825596911108140),(486,986377388634980484),(487,119860593524899),(490,418877101442646084),(504,1035950524204638342),(512,76472970621167359350816868),(513,38387453479846891496267846),(515,7933005284632488460420),(516,572019280922140745),(525,131957436235919),(530,828756900778885255),(533,628950013665689320725053964375),(535,450407795049889817),(541,2213847997219260760069),(542,2271892347914856037619194541916176),(548,1144038011752882302),(551,572019281995980887),(560,4787215711312213245700121644335272),(566,13503584177088541343790),(590,5192923331459230659548212937261224),(591,4685981958111746515017),(599,1031438677367398553),(600,8302034753246343667857),(601,633901773933556344464889684130),(602,391853301903335431),(607,14698111124),(624,9335065932723052249140),(636,17181909145),(641,62129789599789),(657,4169401061505434722336),(676,15436906723),(678,9408965499552088817744),(684,9445872513349582594196),(694,76473118420332918026346583),(695,21103644623549703534419704966975758361),(704,76471568682135153510989971),(705,16712007833),(710,32989308690452),(735,314470926044064373017783320639),(736,77380587548294986983768226),(737,574473397016998188673163010197),(742,56631426015279),(743,9999654962),(744,497711744852354372390789259284),(755,13429734148748914294828),(756,172880558194193844782000416963844762550276),(757,1139533863175135328),(767,9408979020254092533908),(768,1135039063399366860),(769,1080994217999302821),(770,1135039063399170220),(771,633901471333153050184327495884),(775,4161183769),(780,906210496653181138927253831743),(782,16711753897),(785,8892375605650314879142),(793,1080995317645164718),(794,1144046262788145326),(795,1144045712428351662),(814,25994340330651076257693700),(815,860257356205662311),(816,495452590168531017),(842,1121528813467402409),(848,69825297096763),(853,140203706269883),(854,1144052860663316666),(856,37782953708079925550268453),(865,9408961004756541432034),(875,1139543212245459092),(886,1157563659545428159),(889,572019281995808830),(914,53332622934041),(915,1769950938648330244),(916,1787965337157812228),(917,38387896282777701094899756),(919,1823994134176776196),(920,1842008532686258180),(921,12147966099),(923,9408978992213592973474),(924,13503584177088541343783),(925,314467903397433403023907373088),(926,17046528094),(927,18777495625972224684323762183325532164),(928,1139543212379906212),(929,1801453046631383046),(930,3318043),(932,3219749),(933,3252517),(936,3252519),(938,3350823),(939,1769972931565568044),(940,14352044320389790793794),(941,1783483730447679532),(942,14499618272979467206722),(943,1819512527466643500),(944,1842030525603495980),(947,1049450876786745509),(948,3350833),(953,3252549),(954,3318085),(956,3318087),(957,14794766178158820032578),(958,14942340130748496445506),(959,14610298737421724516418),(960,17114833121),(962,80273342496875),(965,92368775725188),(966,1026900988382969956),(967,12876304794493026664514),(968,1139547610426384537),(969,900800198816596040),(972,2271899778577775274351287710793772),(976,1134987379439861884),(979,1143994578694602878),(980,1080944183911415920),(981,963850593599782998),(986,855785088297115668),(987,1035908187637710950),(993,12752044179),(1001,1153061709319971057),(1002,684627416702812184),(1009,14905770943558038929433),(1014,8560302670631463428232),(1016,16980336836),(1018,9408979020803177095330),(1019,1008886589873487968),(1020,125357748822163),(1021,810728206269186100),(1025,1071984270167023791),(1029,1153060609002791112),(1030,1012666085185398941849200246788),(1033,950360688592978068),(1035,125908511432852),(1046,572025878461669447),(1052,8892371098750474723463),(1059,572025877991931983),(1065,9335065921724982919302),(1067,16711983273),(1069,1085493419378811016),(1073,1117012568181407864),(1075,1148550411231920273),(1076,8892362091551219843205),(1077,77380144857964065217847501),(1079,1148541615004549255),(1081,1116972980930379896),(1083,1153061709319733421),(1091,1157557610486235262),(1108,68727664844845),(1115,563017031214809165),(1121,1040440375104307335),(1127,68726724984891),(1129,563012082338439193),(1133,16107003984),(1140,463922444504809545),(1141,463924093772251215),(1142,12752191669),(1143,69827377741886),(1145,1148536116574019782),(1146,463922444504735766),(1147,1071984270166614182),(1148,572024230469492798),(1149,1153061708313116883),(1150,9445872508401713160340),(1151,328780366661992465),(1152,1013432525396541492),(1153,51682885394454),(1155,313080715180081920597080500675855549800514),(1156,123709488226505),(1157,115462211281029),(1158,32988906012697),(1159,5570469913),(1160,572019281996046430),(1161,71334740735372763992096820),(1162,123707407409288),(1163,60480052568134),(1164,120960373399705),(1166,311992929939422362203222278210),(1168,101715094208564),(1169,8855126288046182400112),(1170,77380661380308377741394082),(1171,140204713124072),(1172,17114521810),(1173,2089175),(1174,118209580613684),(1175,98964502921268),(1176,17114267814),(1177,1153058407294869673),(1178,17114267826),(1179,8707894651363880632489),(1180,1044962122311188649),(1181,127008023134409),(1182,15101255890),(1183,1148550411231920335),(1184,11953940563712092479558),(1185,123709152665801),(1186,67707225091501307906940966),(1187,62129655382033),(1188,1148557008301686972),(1189,108099036648620036),(1190,120960038019220),(1194,92369245610036),(1195,887265757279944777),(1196,136902688047273),(1200,262470492037476332793191841836),(1201,101167016517767),(1202,896315842521899142),(1203,14765711508),(1204,104465954054279),(1205,364833905914200072),(1206,12818186272),(1207,12416393268),(1208,1044962122310688903),(1210,118211594494087),(1212,104465954103465),(1214,572024230469533743),(1216,14161477798),(1217,140204712927420),(1219,572019281996005438),(1220,1144045712428294318),(1223,1507491),(1224,3557179412),(1225,1818839),(1226,68727664771125),(1227,68727664812085),(1228,563012082607030332),(1229,1144031964371361887),(1230,1652879341253935148),(1231,574464933982412659306904363028),(1232,69827377725500),(1233,136901613223960),(1235,62128917020689),(1236,1044961022799585444),(1237,81917643235364),(1238,563000534983155737),(1239,1026935627428962436),(1240,136904768299161),(1241,12148031641),(1242,508960090515644448),(1243,4685981954812271992857),(1244,572019281593294921),(1245,13540387581146570522690),(1246,2271904730338006202848682145497134),(1247,1071984270166704294),(1248,108307264643142),(1249,14094467165),(1250,3557163040),(1251,53332622778385),(1252,1153061709319880926),(1253,1148519071996018850),(1254,76171182117838041390874820),(1255,623994324093810174514053849224),(1256,1139514621721690274),(1257,62128917159968),(1258,115461875466333),(1259,109406776270916),(1260,16779067539),(1261,9408839381169665228870),(1262,68725986951200),(1263,68727664902197),(1264,8191336257911895769230),(1265,76171182117838041390874757),(1266,563012082606932016),(1268,563012082606768164),(1269,101167217803412),(1270,9335097462319832735945),(1271,311994743918519647700338982956),(1272,101167217787028),(1273,137454121795771),(1274,9335137992517187502225),(1275,1139532215585505332),(1276,1139534965237235890),(1278,508960090381426720),(1279,633898146676441616215547707565),(1280,563003283896442905),(1281,1148555905367113890),(1283,68723033899040),(1285,68727664943149),(1286,11878760480),(1287,29139205824520),(1288,572019281995833361),(1289,563017029805252677),(1291,92369245610118),(1293,968336048801783840),(1294,1000287592003346619396503273478),(1295,136901345706132),(1296,62128917127235),(1297,563009333827764284),(1298,88512363921416),(1299,1080956276055875657),(1300,1148548759614873695),(1301,1157562001888608368),(1302,75318694191124),(1303,828761849185280148),(1304,121504424476780),(1305,136901815607460),(1306,756683907134595081),(1307,16711663797),(1310,1153061709319880894),(1312,328780366661976069),(1313,1044961022799282309),(1314,16846266557),(1315,140204511707358),(1317,62126433706001),(1318,563000534983155732),(1319,98410317651988),(1320,55615273738274249043009609),(1321,68723033915417),(1322,563003283762225177),(1323,68725986730009),(1324,6789149486490636394599),(1325,121502545084448),(1326,29139205824534),(1327,69827377766453),(1328,572010485164728352),(1330,436900845800652817),(1331,101165338599560),(1332,68725987065888),(1333,122603935899680),(1334,118205889388569),(1335,563017031214735452),(1337,508940846780121105),(1338,67623992074260),(1339,140754200363189),(1340,1013430876867526816),(1342,9408979012007352434841),(1343,14430011540),(1344,4026925081),(1345,8389001241),(1346,140204444106905),(1347,59380406312996),(1348,60480052420678),(1349,495452589698629654),(1350,508946894765039624),(1351,8892267488468502978696),(1352,572024230469492830),(1353,1044962122512515238),(1354,1121523316177813639),(1355,631419243840446821342454792354),(1356,14430027923),(1357,1761478),(1358,67103316016415099577221252),(1359,125908847050957),(1360,140754603163873),(1361,5071216486275903656476699322957944),(1362,60480052568102),(1363,109413756452999),(1364,1144046262788087982),(1365,314470321470415540720478142508),(1366,56630419439654),(1367,4169455106350230503456),(1368,136904701452472),(1369,8486452634594114289798),(1370,828754151395762311),(1371,572019281996062758),(1372,131398552305702),(1373,91816603738182),(1374,828761849185206425),(1375,1463706163987136516),(1376,69827377872990),(1379,9445818456958974943392),(1380,563017031214735420),(1381,8597223188074167992498),(1382,101165808427141),(1383,136904701681848),(1384,68723436593188),(1386,127005942497455),(1389,572024229798355023),(1390,115461875736729),(1391,572025879736934494),(1392,1004359347591594057),(1393,118210654806169),(1394,69827377856604),(1395,127005942497415),(1396,495452589698654246),(1398,131403989008559),(1401,4685981958109867147281),(1402,12349390911),(1403,828732158008680542),(1404,572019282331623472),(1407,56631627399206),(1408,463926292795432998),(1410,8892371098750474584199),(1411,62870636653088117823225992),(1412,139103322128532),(1413,1071984270167023814),(1414,69827377872958),(1415,77380661380303427791585442),(1418,855785091652968518),(1420,8486403092793753395252),(1422,8855473082259450224692),(1423,1324114921604702281),(1424,76472860008253061803851908),(1425,810717210481524788),(1426,7785354754356472332420),(1427,136905372278937),(1429,633901773896658357116427010258),(1431,76473081297118850762317849),(1432,1148550411634647209),(1434,54432134520902),(1435,508960090381426713),(1436,12683968544),(1437,563009333827960868),(1439,1153061709319749822),(1440,123314603042287727034376258),(1441,4685972948162437439538),(1442,508967237811044429),(1443,16846086342),(1446,69825498669088),(1450,7674777890300112208007),(1451,1148557009912176828),(1452,139102315454665),(1453,120960373399685),(1454,1117015317564457080),(1455,1139547059596632184),(1456,1823994134646661126),(1457,572019281996062790),(1458,1144034165945630846),(1461,563012082607079492),(1462,16912310332),(1463,572025879736918076),(1464,9150485859658302169097),(1465,8389484636),(1467,8389361723),(1468,8389607521),(1469,1135030266366763212),(1470,69827176046639),(1472,103366241058964),(1473,307042983687519092713074475052),(1474,37480722203630075017445425),(1476,3557064724),(1477,140754603188431),(1478,1148557009375576286),(1480,1761375),(1481,7181475876),(1483,68725651120160),(1484,436892599463755784),(1485,56631425687559),(1486,56631627227183),(1487,59380540940324),(1488,463924644064911433),(1490,12349464745),(1491,59380540940356),(1492,137454121869490),(1494,8523702366),(1495,1148557008368713915),(1496,8523595835),(1498,56631627014151),(1499,120960709066900),(1501,4685981958111276752969),(1502,66498668594120055833378948),(1503,572024229395554336),(1504,69827377455136),(1505,108312969494662),(1506,436889300592893960),(1508,1026940575633997924),(1509,14765670469),(1510,131955824771184),(1511,127006345150599),(1512,125908712800453),(1513,14430027871),(1514,968382778046119968),(1515,14429184071),(1516,9408915964911775596741),(1517,69826370846779),(1518,1135030266031128724),(1519,633902377437140872257697317017),(1520,1085493418707771593),(1521,65894390187793823386845316),(1522,9408924972660920434854),(1523,1085495069049110703),(1525,981902380337037398),(1526,4649056922773817245740),(1527,14899929286),(1528,2576128491365168170659189658861612),(1529,1117010918779699320),(1531,56631627382820),(1532,1139547059999326328),(1534,999917322159054886),(1535,9150670547930928717944),(1536,1026936177184374916),(1537,1117003217701371920),(1538,138553499295951),(1539,981897982156251301),(1541,8412697197792869286036),(1542,77380661366798129219485894),(1543,122408425186410819356295234),(1544,119688342092277903713206338),(1545,436900846203641888),(1546,8523849825),(1548,1040453574143000708),(1549,68725986951193),(1550,9408965499558397796542),(1552,68726725271643),(1553,121504558719084),(1555,8389115936),(1556,486444291670548557),(1557,68726725247067),(1558,68727060406304),(1559,118211594543302),(1560,7933045816475016364064),(1561,115461875736723),(1562,77380661420845722727334094),(1563,1010196855158174857030877593632),(1564,77078319244940828349309135),(1565,1153061709319905485),(1566,633901773121827541579378098328),(1567,139104932995256),(1568,140204444623080),(1569,9372026980363983642793),(1570,436889300592959505),(1571,436892599463739424),(1572,125356742189156),(1573,1842000837849948164),(1575,463926291117498400),(1576,563005485335814217),(1577,633901773084934043534945067157),(1578,55528894341140),(1579,463914747386470468),(1581,56631426162767),(1582,7248584771),(1584,14462814868921438027822),(1585,572013783632502857),(1588,8117472710526579810452),(1589,68725987065881),(1590,12752191527),(1591,633902378359568160582387876014),(1592,139104932864184),(1593,140204444491960),(1594,4686036006804967432240),(1595,1157548812446998676),(1596,77380587588826834210005192),(1597,139103322013844),(1599,15089828501747556081668),(1600,140754199847065),(1601,563012082607030325),(1602,63778253305456582278062212),(1603,1035946125889699974),(1604,126458267238547),(1605,101165338599559),(1606,1049447026616762533),(1607,68915560935102388437680260),(1608,76473782494107423842148514),(1609,463922444504735782),(1610,55614388154938324832272447),(1611,68726724976693),(1612,8892375604550803300525),(1613,572025879736918108),(1614,9187550532977523703905),(1615,77380587633862830148174024),(1616,1139547611097505976),(1617,1121526065091354820),(1618,99517077823622),(1619,9408979025201559150754),(1620,9445818464107209556049),(1621,8892375602350102462660),(1623,563012082741321796),(1624,14765711556),(1625,125908847050953),(1627,77380144848956865694474416),(1628,436899747497435168),(1629,563003285842878496),(1630,4612194978516762697760),(1631,1126026915805282482),(1632,14765670533),(1633,53332488618009),(1634,53329870921750),(1635,53327991848980),(1637,6510329948),(1640,103366241099924),(1641,1013431976714698897),(1642,5192928284427723302344039322550296),(1644,15053034108739421585474),(1645,1085494518957596873),(1646,77380661420846272550281435),(1647,8523413695430057648263),(1648,5839020054),(1649,75321446023236),(1650,125906229469332),(1651,127005942497449),(1652,9445881516150522241214),(1653,97867675377696),(1654,1148550411231821977),(1655,999914030134444192),(1656,391853304252145685),(1657,70126147096801536703266948),(1658,905324691513876628),(1659,125908175888532),(1660,9150490364358582894712),(1661,67627347927078),(1662,1153061708514320574),(1663,1062977070777835684),(1665,14430126287),(1666,110511187460241),(1667,140204444623049),(1669,1148557009912316094),(1670,140754200355017),(1671,14094540948),(1672,68723033915428),(1673,140754200436937),(1674,131398552535110),(1675,1843415),(1676,140754200436967),(1677,140754200355045),(1678,140204444549345),(1679,122060220784775),(1680,136905372795105),(1682,1153045214430625887),(1683,1139547611097506017),(1684,572019281996005414),(1685,81917643235378),(1686,139102650998985),(1688,139103322128580),(1689,3556974614),(1690,8560329692229227577479),(1692,4161241113),(1693,8389115929),(1695,125908846977172),(1696,1031445274437263513),(1697,15503909065),(1698,4026925073),(1699,8892362091551219982469),(1700,125907571474579),(1701,1040457421158686884),(1703,87971199090697),(1704,9408924972660920205478),(1705,3556974600),(1706,1153061706366836926),(1707,65894242622850078675615876),(1708,140754468610253),(1710,69826572509251),(1711,62129789542417),(1712,1135039063399170237),(1713,14899962071),(1714,71335183677961894102401192),(1715,136904701313193),(1716,945863680397541408),(1719,6510067772),(1720,12818587708),(1721,64987400661665223802036359),(1723,17114218662),(1724,120960708944025),(1725,125908847091913),(1726,11946737727),(1727,101165338525829),(1728,125907571515539),(1729,77380587593326032837787810),(1730,12349390995),(1731,8892375602350102446216),(1733,12818284592),(1734,9335137994716412084412),(1735,140204713124024),(1736,140204713017569),(1737,123707407409300),(1738,1324114921872998406),(1739,127008962560169),(1740,4612235519709502054470),(1743,1013429776953188487),(1744,103366442377268),(1745,77380587633858430155210914),(1746,8560068465856640852101),(1747,8449626711987856973988),(1748,8892371067959182630999),(1749,12684083225),(1750,121504558719036),(1751,8389402718),(1752,1139548152262303761),(1753,490936345016475718),(1754,1004372544080191591),(1755,4686036006804967399511),(1756,572025879535558743),(1758,70126220951341722898866310),(1759,16712007849),(1760,139104932864153),(1763,633902075796053850299794063534),(1764,40135731388433),(1765,139103322169492),(1766,101166412406917),(1767,262470492037476336092465086468),(1768,454892702778163205),(1769,53330475188249),(1770,1044962118283943999),(1771,1126026365982359730),(1772,17181909173),(1773,463918595274121235),(1774,9335079445719279796377),(1775,495452590436966473),(1776,495452590638293065),(1778,66496380738436621734060102),(1779,1148557008368713906),(1781,9445818456959444811977),(1782,161631296610313),(1784,12148064409),(1785,1044928033289609351),(1786,311992929976338370547801489474),(1787,76771438557433324471173196),(1788,463918595878494230),(1790,53332488618001),(1791,68726725287996),(1792,563012082741321764),(1795,1148557009912447198),(1796,62127776063527),(1798,68727664771117),(1799,122060220211335),(1801,69826371084375),(1802,2576128491667288936085707345477676),(1803,8389492795),(1805,53332622811168),(1806,139104932995304),(1808,139104932995241),(1814,16711999657),(1815,1071984270166655142),(1816,136904701452441),(1817,130857387729065),(1819,8892402627796626940069),(1820,3910970977696532979718),(1821,144296506903556983148246651605430898327556),(1822,1008926177124515936),(1823,262470492037476332790507159556),(1824,14899929235),(1825,53331481927712),(1826,1153060608667254963),(1828,572024230469533775),(1829,572004986935435337),(1830,12685050031),(1831,1044962122311188615),(1833,103366241099940),(1834,119687567288493311217205314),(1836,136900741767330),(1837,9408965508355497230498),(1838,120959769190533),(1839,990906280721301637),(1841,572025879736934462),(1844,1062976521022226633),(1845,963883583378350217),(1846,54407786769205916978675764),(1847,9408924972109151125670),(1848,891803995416363143),(1849,104465752727718),(1850,1139536058506838112),(1851,309519165997544756919495245870),(1852,495452589698654259),(1853,896286152419237989),(1854,9335137994714801275044),(1856,1062975421308764293),(1858,101165338615944),(1859,140204713058526),(1860,66800826311576018872311944),(1862,9482765963555997745204),(1863,7342691439533838475398),(1864,1008875592206417944),(1865,12148048025),(1866,12349513894),(1867,68723637919792),(1868,16845881383),(1869,139103322169540),(1870,1085497268072390852),(1871,139103322169477),(1872,122060220596390),(1873,626467786025566774630070681732),(1875,6241632277),(1876,108099036849946628),(1878,9408852910117267865652),(1879,9408924972660920434886),(1880,4685936917166730846270),(1881,53330475089945),(1883,8892344063958235553945),(1884,981897982156111924),(1885,1085493419445690537),(1886,1085493417432424617),(1887,360328107061862407),(1888,140754602934456),(1890,1324114921872998423),(1891,68726725247029),(1892,67623992074276),(1893,1819512527668027438),(1894,563000534983155748),(1895,101167217795220),(1897,1040457421158785193),(1898,69218382681307851570864180),(1899,1085469776657326242),(1900,596747854320938922644857962632),(1901,594283460661206683534526627986),(1903,125906699329705),(1904,12819202210),(1905,1324114922074324998),(1907,131398552559686),(1910,14905541230839514701856),(1914,8560329672983143260247),(1915,15503630505),(1916,62126568103968),(1917,72846303991423745358373026),(1918,136905372737705),(1923,69827176570927),(1927,455613017218259945022366154824),(1928,76471568704654801720647842),(1929,9372026980363983503529),(1930,490925348289396781),(1931,14905541237437054664757),(1932,906210496653181138926179958844),(1934,828722811488485439),(1935,69827176136751),(1936,69826572550191),(1937,60452526669359389095264328),(1940,11342766187),(1941,569512871003578977038409326644),(1944,9335097462319832473769),(1946,1117016417612955768),(1948,1148554259388268664),(1949,9335178533710396661980),(1950,9335137994716478775460),(1953,1677901844),(1954,40133852315665),(1956,1085493418036633764),(1958,70126184003803232857030790),(1960,77077839584549018143350918),(1961,77078245453459833969164448),(1962,1062975419631083653),(1964,7342632901535245418628),(1965,136904567095465),(1966,4685936918815998361673),(1967,15503605935),(1968,9445818456959310471328),(1969,77380144848956864352297136),(1972,262474421489161483201370275844),(1973,1071983718196207782),(1974,70126220694607953212260484),(1975,8449369985366338248849),(1976,5132068674705365723200650558799992),(1977,10773348928149528936452),(1979,1677885448),(1982,8892375605646690926754),(1984,17181909161),(1985,495452589698260999),(1986,34156065375092620120088582),(1987,1139536611148849264),(1989,1153061709319626942),(1990,131404391710895),(1991,1085494517682479270),(1992,851279296895164548),(1994,981897982156275784),(1996,222108462850094),(1998,9445881522749135487096),(2000,71335183677961894102442152),(2001,314473646016437503046470615084),(2002,77380661434356521609183406),(2005,1153045214430617801),(2006,136899936329864),(2008,1148540514352070824),(2009,314468809833471633322033012780),(2010,572010484292018208),(2011,20605326119331164229889256190315462700),(2014,77380587633869427754893521),(2015,1148545463832322223),(2016,9408965509455546138784),(2017,104464947290247),(2018,1148512474322190489),(2019,12349513876),(2020,1139547610426384585),(2025,328780366661976081),(2026,40133852299281),(2027,16845881510),(2029,1148554809681158351),(2030,77379554490089513927573649),(2032,139104932995303),(2033,1842034377115516977),(2036,77380587588826833874542796),(2037,15235268792),(2040,124807321821337),(2041,124809201172684),(2042,14905541230839514759200),(2043,77077581330112742876848290),(2045,97868078956706),(2047,127007083077767),(2048,391830761445163027),(2049,1157564208629743736),(2050,53327991832584),(2052,262473816140686350512724017158),(2053,314468810239245947101448929286),(2054,684626314707345432),(2055,14905541226988136923168),(2057,120959433744517),(2058,9445881522739001032736),(2059,1148557009844371552),(2060,139104932921569),(2061,1044961022799741061),(2062,8302034753246746378385),(2063,139103053660328),(2070,1040433780048060578),(2073,15503655084),(2074,999912929481719953),(2075,1013423728363831441),(2076,127008962584740),(2077,1139536614974398628),(2080,97867675435033),(2081,38085332759437676372172844),(2083,454896551270187013),(2085,9335183041156771029112),(2089,1044962122512277637),(2090,9408843893572164288564),(2092,1148513574035177634)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2617403 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c06a82c91439 0x236409885450b9a 0xdc44878498800f 0xa0c00342c981e6) (w 0x137c16788d90592 0x5b40ba85450b9a 0x1e09280a30a92 0x1c47086a303a5)) (q (w 0x1e092816d006e 0x21e462e85d51b21 0x1abc39b8b2283a7 0xde401b84df1292) (w 0x25a42c087a68507 0xa0c42782ab02de 0x74c1858379000e 0x5b4051854902ea))) (q (q (w 0x183c0924007824a 0x36ac4a441d3800e 0x10943d3428389be 0x394c07281850593) (w 0x53419582df19a2 0x206442782ab02de 0x5d400381d30506 0x5b409285490146)) (q (w 0x1c01b8e74800f 0x23342b78000800f 0x12342f440018a8a 0x2e4c5d6837102fe) (w 0x182c2df8b63154a 0x21b2000c5450002 0x430741759aba 0x214a000c1750d5e)))) (q (q (q (w 0x5bc4b487a901ca 0x203c42488890556 0x3ca473941d39156 0x7cc0e985bf108a) (w 0x74e0ba80370616 0x3940c284250f51 0xcac16f8cd11ca6 0x2124155816f029a)) (q (w 0x2e747c241f3901e 0x2f6c1b885cb064a 0x127c47c8e13154a 0x7cc305813116c6) (w 0x5d401b800103a6 0x4c60a6842e8003 0x5b400380a30002 0xc6415341d3824a))) (q (q (w 0x74c4208c490802 0x5b40038001100a 0x3cea000c0a3024a 0x18e47c384df0966) (w 0x4962d780aa800f 0x27642b3835d0fed 0x3f147f881890bf6 0xc747e186a31002)) (q (w 0x401b87db1162 0x2f4463d416d8146 0x25243848bdf14fa 0x74e6c885fb09be) (w 0x545e883cf1641 0x2f7c53e80e301d2 0x137c4a4870903a6 0x74e6c885fb0bf2))))) (q (q (q (q (w 0x17e40e98cd50dfd 0xa0e3518d910e12 0xac40428165022d 0x1f3418a8282859f) (w 0xa0e6c881d30bf6 0x5b414184490fd5 0x377a0b6c0a30002 0xa0e30586e50cde)) (q (w 0x7e45e1827102d1 0x6bc79e8f310ac2 0x20047e18ff112f2 0x5a615885ed0b52) (w 0x6241a28ce303bd 0xc4c7708ed71d7a 0x20042d482b102d2 0x3dba0b4c03706ce))) (q (q (w 0x357c2bb87bd033e 0xd9c0b488ab0c16 0x20043ed812510fe 0x405180370916) (w 0x1c54003416982da 0x364c5668922800f 0xb443058b1485a3 0xc2c1b382b11f86)) (q (w 0x2b340718f0e85a3 0xb441588fc30226 0xac408b42d18616 0x14e420e839f00ba) (w 0x137c1b38eb109ce 0x24540718f2285c7 0xb8c1588113159a 0x49401b816105a2)))) (q (q (q (w 0x5a4003816d0916 0x2be2092c0a30002 0x1d3c124875d0bc2 0x124168c16b1c72) (w 0xd9c2048a8b0aee 0xc3c186860b1c26 0x11cc80d80ee8093 0x16bc6598d3f0d06)) (q (w 0x12447c42e389be 0xb8c3eb8ddf0cde 0x4943f087e50c16 0x40518169000e) (w 0x5a60b682750006 0x182c6ef85c90091 0x10943ea40498506 0x3b7c15580e50602))) (q (q (w 0x1f343e88ce502de 0x40518169024a 0x5a62a58130824b 0xeca0b6c0370596) (w 0x3edc79041cf839e 0xb42165c1e1048a 0x5a400042e3861e 0x2d845204319824a)) (q (w 0xc863a787530e4e 0xcac18583791e21 0x53476f82ab05be 0x5b401b86af1646) (w 0x34fc672883a864b 0x3944b487a8865b 0xc2c0b782ab19ca 0x3d0a0f9c1f31092)))))) (q (q (q (q (q (w 0x2ec4168437181a2 0x124c1658d29175a 0xb2e3058e1306da 0x23e427a830d05c5) (w 0x15c433785c91222 0xcb41b882cb0aee 0x182c0248f831c26 0xc64192817503e6)) (q (w 0x1c26f854b0d5e 0x494051800102da 0x1e38483868003 0x2b3407180730f6d) (w 0xac40b08d93022e 0xdc45287df0146 0x1e0446540498002 0x49601b8001114a))) (q (q (w 0x297418780f32011 0x53430780db05da 0x49445988c110c2 0x4fa092c0010092) (w 0x3fd43bf812f025a 0x1cfc397872909e6 0x42401080d300c6 0x1eda096c14d1e86)) (q (w 0x394c0728185084a 0xaac5d289d10532 0x4be421880702de 0x49600080a3024a) (w 0x4bc09281690091 0x29a000c0010146 0x78c1b740498db2 0xdc458800100c2)))) (q (q (q (w 0x12601b80010092 0x12401b85eb06dd 0x28e31a8f6a8093 0x1a2c19380070855) (w 0x1240008061006e 0x1b543018296800f 0x214c66f89d0824b 0x1246ee8006825f)) (q (w 0x360a0b4c7cf027f 0x1c5413580011ebe 0x1fbc003804909be 0x9ac1458ad482db) (w 0x78e10a883482df 0x7ce5b08a410e5d 0x3fd47cc830f1df1 0x4b407980f103e6))) (q (q (w 0x20844178409029a 0x78a096c82b104e 0x1f8a0f1c0010fde 0x3c40f9826b036e) (w 0x20bc020814d1e86 0x3444158ca51042 0x4b40f180488517 0x4b640e816d02d2)) (q (w 0x11c41a7812f0249 0x31ec33f86870d06 0x4963f784df1612 0x25b2097c16f13a1) (w 0x53413582a903de 0x494652882f036e 0x1c000816d0f9e 0x1240968391027e))))) (q (q (q (q (w 0x4c0bb8dbc824b 0x1c77b8000825b 0x157c14b4007824a 0x1afc2b341258daa) (w 0x4fe1858c910346 0xdc03081d3014d 0x274201bc0070002 0x3b3a053c33d036a)) (q (w 0x2f4409280a7055a 0x1a1c239847106ba 0x3ac48c8c7b0cfe 0x4102053c4df0a8e) (w 0x29c3e7826b0366 0x274416f8001000e 0x3a02092c049006e 0x9ac7af4169832a))) (q (q (w 0x27645e7834082db 0x7e4353831313e6 0x1c2a3816d04d6 0x5b60c881950002) (w 0x2e020b7c037000e 0x12401b812502da 0x4bc0004125800e 0x4fc154412f806e)) (q (w 0x1f5413581b70b82 0x3942a3868b02de 0x4bc6c681e301da 0x401b80a7024a) (w 0x29e024800709be 0x3634053881d0515 0xdc26f8125025e 0x1fbc00080070092)))) (q (q (q (w 0xde01b8048814f 0x25c447b823503b1 0x9b419e81a903f2 0x339401b412584de) (w 0x1a22097c007014e 0x3b4c09285630d8e 0x151c2cb8f31031a 0x414c097847d1dbe)) (q (w 0x29c01b85971da6 0x122c0968001000e 0x400380a70b2e 0x367c1c083a8814f) (w 0x32cc3f880e50682 0x65402484df18d2 0x15842b685fb006e 0x40e41a9859502e2))) (q (q (w 0x40038547014e 0x20bc5dd88348003 0x122c41288291336 0xde61d8f9c800f) (w 0x20c2024cc6d1925 0x4962c180a78002 0x16ec096c71109f1 0x2eea092c1250b7a)) (q (w 0x10c480a412f89de 0x1f3c0ad87d3105e 0x209409280011062 0x20d40ad873a827f) (w 0x20a440e87cf1336 0x109c1cf416d8916 0x4fc0b6882482df 0x48014125824a))))))) (q (q (q (q (q (q (w 0x20c43828006827f 0x20840928001027e 0x239424f88dc800f 0x20c209fc8bb024b) (w 0x1c38a8001093a 0x1e0424f88e482db 0x445d88dd0002 0x1c2409f41778d1a)) (q (w 0x5b42dd81770e26 0x16ea09fc0070002 0x5b63899019093a 0x1c000813f118e) (w 0x4fc0b6888a827f 0x29a09fc0070002 0x258209fc13f1bb2 0x494463416d861a))) (q (q (w 0x1c54384888b1176 0x4003813f0e26 0x496218809c800f 0x1a09fc9b911b9) (w 0x5de05387111a32 0x1c05384f900c1 0x2720d1c0a71bb2 0x20bc218848b1336)) (q (w 0x68c0bb88250e0a 0x18204ec821014e 0x31c41d28c530f22 0x1e04e80070e26) (w 0x10c446d409d814e 0x1bc434740a7919a 0xa9a0bbc8f7054e 0x2046bf41a38382)))) (q (q (q (w 0x17242e385708353 0x17144ef88d4836b 0x29c44241d38b96 0x225c49588d8814f) (w 0x7be4ef884483c7 0x3a8418584e70dd1 0x18845854235854e 0x1b645c8873c84db)) (q (w 0x1392145c89703c6 0x1a0c23885610bde 0xa661a98cf70912 0xefc22686371c6d) (w 0x39dc35c42cb83ce 0xb8e2ea89de85a3 0xc4e27f84d70a71 0xc6624485c30901))) (q (q (w 0x14e2192c5092039 0x2232196c50919de 0xdbe45788bd10b6 0x2cd21b8c3db0bcd) (w 0x26621bccc5b07f6 0x202c231438789a2 0x3ef21d2c3c30792 0x1a941d284571966)) (q (w 0x58c29b847109b2 0x19721d2c4d90a76 0x42c140804300ce 0x16415443cf820a) (w 0x10062bc854887bf 0x151c2c781732059 0x109627d83a48823 0x2a644c984b717c5))))) (q (q (q (q (w 0x42401081048857 0x10be13582a88043 0xb9617982e51c29 0x11265cb8b770eb5) (w 0x2132231c6f90c69 0x11fe19882f505da 0x2f44246c4dd0901 0x125e3438d0e8923)) (q (w 0xc1a24ec15314d1 0x2d1208fc733023e 0x164c2b244b3885a 0x1a7434d8e7689b3) (w 0x14f62d98dbe89ef 0x5e433982e30ad1 0xb8e17782850502 0x76c6f9807f1ed9))) (q (q (w 0xda61b482b1035a 0x15b6289850d1d71 0x34622b7c0011079 0x1c147d245798e2e) (w 0x16ee158898e8b03 0x13142dec2f51341 0x12b424a45bf8a72 0xf641ea45c188d2)) (q (w 0x175c320894087ab 0x172620c84a68b87 0x174e24484c50d79 0x321a2f0c1510499) (w 0x153c2e945e988de 0x316c62b45d3868a 0x342dd878a8bd7 0x25822ddc013002e)))) (q (q (q (w 0x16ec3e645f587fe 0xdae1b587288c07 0x27f2183c3071b41 0x131c615460f89a2) (w 0x18a6155898e8c37 0x3740bf8a871ba1 0x7d40f483068c7f 0x7d6285853683d3)) (q (w 0x14ea183c2b318e5 0x18a43f7464189ae 0x180c0b982f68c53 0x5c00686290ff6) (w 0xcfc252400d8026 0x3db2009c00d0682 0x14145f741738b42 0x161c11c86348c53))) (q (q (w 0x16ac4e642398b16 0x1a6c26982028cab 0x2b2435e864302fa 0xbec2eb8b9f192e) (w 0xd0419e84808caf 0x2242324659801a 0x139232ec3a9075e 0x19742db88730002)) (q (w 0x2fac19f833d0c72 0xf1c1e68f950026 0x19643c5800d0782 0x16bc32b878c8cf7) (w 0x22c1d583af083a 0x19ec69887a101de 0xcfc19e8333090a 0x1e2c13a8f950682)))))) (q (q (q (q (q (w 0x341e683c1078e 0x19ee2d789cc8caf 0xebc242808b01dd 0xcf432b87b70b46) (w 0xf347ca8341067e 0x9d400683c1078e 0x14cc24046578f16 0x18e449983a90cba)) (q (w 0x16dc1a0833f067a 0xf041e383cd1f2a 0x197632b87fb001a 0x1af40bc82df1ca5) (w 0x2f22347c5d71676 0x1204262868f0cf6 0x197443980010f42 0xd0419e83430c72))) (q (q (w 0xf347ca801317d6 0x1fec00683c1078e 0x359a32bc78b0cae 0x16b44e6465d8572) (w 0x379c46987a08cf7 0x1edc1a1812f0f4e 0xd0456e87d50cba 0x4c5f58657067a)) (q (w 0x341e683c1078e 0x67c55b468f84d6 0x1e9c2d682a10f1a 0x1a446398dbf0dda) (w 0x1a243478e3d18e2 0xae432e87b704d6 0xf041e383410686 0x19763c5800d079a)))) (q (q (q (w 0x69a0b9c00d02e5 0x2fac0b987b70566 0x195c1e683c70026 0xf04357867b0f1a) (w 0x18e41a1800d067a 0x127c0b987b68d1f 0x19ec3c6868f0f4e 0xcf41a186390d5e)) (q (w 0xf041e3801317d6 0x5ce32b800d079a 0x1a3e03085a11361 0x1a8c3828ae11869) (w 0x31c471e8f5d0f4e 0x197434787b70c72 0xf041e3801317d6 0xacc32b800d079a))) (q (q (w 0x38f20b9c1730f42 0x28c4240469f9a62 0x343388341067a 0x149a360c7a10bae) (w 0x1b043c6448f891e 0x5cc31c83430cf6 0x19ee00683c1067a 0x139c0a7848f11e9)) (q (w 0x1c146408c350faa 0x10c409787a70d46 0x1a3c3db81730c72 0x4c5f5865d0cf6) (w 0x341e683c1078e 0xf3433d869f0cae 0xd041e083c7067a 0x26b20b9c78b001a))))) (q (q (q (q (w 0x2ef4247c4c505f6 0x1e841a0833d04ea 0xf1c0098beb0002 0x21cc00683cd0782) (w 0x39ca32ec7d502e6 0x15dc731819f0616 0x1e8432b83670c16 0x2fac0b988730002)) (q (w 0xf341e083c70026 0x25f44b0467b801a 0x134c26582e905fa 0x29bc2eb869f9592) (w 0x19ec3db8ed30f1a 0xccc3c286990812 0x2fac00087a1067a 0xf341e083c70026))) (q (q (w 0x195c0b98873001a 0x19ee17a8ac88caf 0x9ac15589350f4d 0x1e2c32e87fb0cae) (w 0x196426289948caf 0xd0419e8add0ff6 0x4c5f580010f42 0x341e683c1078e)) (q (w 0x196632b817310e6 0x175c5e481c30acd 0xd0c17d86bd0baa 0x2fac00087a1067a) (w 0xf341e083c70026 0x19cc0b98873001a 0x2b743fd41c38cb2 0x195c1a0833d0386)))) (q (q (q (w 0xd044ea81c3801a 0x1fec695800d067a 0x70c26286b506e6 0x1e8432b86590ce6) (w 0x2fac0b988730002 0xf1c1e083410026 0x5ce00683cd067a 0x70e284816105ad)) (q (w 0xe0c34484c10031 0x16446b042d78a8e 0x6540b48b810aca 0x159a1b9c54706ba) (w 0x3dc232bc289148a 0x2fe4243867f08e2 0x1966030828d0512 0xb6e399847305b5))) (q (q (w 0x10443178bd10cb1 0x204435386a503f2 0x18ac26f871e8cbb 0x156c32c86d50da2) (w 0x163c2c585910aba 0x19744ec8873036e 0xa240c881950a8e 0x2044770842e8513)) (q (w 0x65443981b7085f 0x19663548ba88ab7 0x1a7a32ec0e90909 0x175c34c8ae51c92) (w 0x38407387aa8d3f 0x1cc03f87aa81c3 0x15142e68c4e81cf 0x343c3b384848d6b)))))))) (q (q (q (q (q (q (q (w 0x1b1e06990008d83 0x255a2acc55911f9 0x1b2c45884890862 0x154c2eb88e718e2) (w 0x1a1c23782931142 0x223c60086910a8a 0x22fc2d985b711c2 0x1a4c15c8d671196)) (q (w 0x134c4b046cb8572 0xba617482fd0996 0xa1c34981bf0549 0x62c15c81790d96) (w 0x18c12d46cb831a 0x1b2c42746d180ce 0x1a5c5bc46cb91ca 0x1b7626685288db7))) (q (q (w 0xe0c13646df884e 0x1b8e5fb88ca84db 0x79c10582171b8d 0x1b2e36588348417) (w 0xa1237cce0111cd 0x1cb606d872385f6 0x1fac06d82ed04b9 0x1cd61778ecc84bb)) (q (w 0x33ca39bc03d2025 0x17bc2b0473b86a6 0x1cee39d8cf68e7b 0x2e2239fc15f0f95) (w 0x143c6b1474781a2 0x45c0eb81128e9b 0x3a4017811883af 0x1d8e15e816103ae)))) (q (q (q (w 0x5242198a5b0905 0x1f2c447847301c6 0x21404587a703ae 0x75e15e8073005e) (w 0xbb4152826504f9 0x26c40df811501a2 0x22c40eb82bd02f2 0x6fe41a88e50ec6)) (q (w 0x12120ebc4ed0935 0x11bc01e827d8072 0x1b2c0df825c8ec7 0x135c4848b64837f) (w 0x2d9212ec46f1286 0x140427d8bd1091a 0x2f4c2e8448d88de 0x25d43d345d1829e))) (q (q (w 0xe423787eb1b02 0xbec47346cb902e 0x25d43d3842b09c6 0x3442378819050a) (w 0x1e9c1bf85d08857 0x22c4215884f01ca 0xd4c0bc86cb04ba 0x205c01c80d11af6)) (q (w 0x1b2e0c6883484bb 0x5e43658b89109d 0x123425146cb81a2 0x10cc39f448d88de) (w 0x131408881490a52 0x1b2c447846f0906 0x10ce24688b104ba 0x20d40428bc50f95))))) (q (q (q (q (w 0x223c2378485068a 0x1234458825d0d96 0x2f42219c43300ba 0x306425284b70826) (w 0x1064250473f88de 0x96441a47678b0e 0x238425384150cce 0x14944fe841d09ce)) (q (w 0x136c5e8814f0a52 0xd1462287cb098a 0x1dbe38d86628edb 0x14822e4c4150b91) (w 0x2da3c1c39917ae 0x8f454e809b1c1e 0x18dc25b81e704a6 0x23843b785c9180e))) (q (q (w 0x1db43c1841d0862 0x1a2c28d8c450f96 0x343c21987eb111e 0x1b04262855f068a) (w 0xf439f81bf04ba 0x1b2c23784850906 0x1234458423d9032 0x2f4394423d847a)) (q (w 0x1b8a129c06300ce 0x11bc13e425d9276 0x10ce25b84a284fb 0x22fc237817904b9) (w 0xf42378c01068a 0x2dc09d80ba84bb 0x5e43a38294816f 0x22fa09dc23d04ba)))) (q (q (q (w 0xbb46e9448d8dc6 0x3240d682a90616 0x259445887a7109e 0x306425285050712) (w 0x5e440c813b091a 0x97401e834508de 0x122201ec23d106a 0x56408580d10866)) (q (w 0x115c2268b651162 0x4ee23783a90882 0x9760f389891c6d 0xe9c12e8c330339) (w 0x1f2c3d3813b06fa 0x22c04480770fd6 0x16d4237805d005e 0x67438d820a8277))) (q (q (w 0x67634587a71866 0x13143ba8ecb1d99 0x62c39b834b109e 0xf6c115819d003a) (w 0x15542a98575122e 0x2d942a287f111ce 0xdf41bf844d1196 0xecc6c3836106ee)) (q (w 0x23642da813b075e 0xf445f846f02f2 0xe440df823d106a 0x1dc54c87a68277) (w 0x6761be85a3075e 0xa52105c6f911c1 0x22c45f1842b0ba2 0x3a6c3f88b590902)))))) (q (q (q (q (q (w 0x232c24280d10416 0x206409d827d033a 0xf445f846f02f2 0x1c8a09dc23d106a) (w 0x258c3d3419d81a2 0x213c072828d050e 0x20d40bc8039033a 0x245c11589ee833b)) (q (w 0x1212105c5450aea 0x67601e846f033a 0x1e9a12ec4dd1ec1 0x14943fc84e71a3e) (w 0x2d945c48155109e 0x34401c84c509c6 0x1fc424284811162 0x5e40ce88e71d36))) (q (q (w 0x8f401e813b08de 0x8241008330807b 0x6762398c328277 0x82617e85df0d79) (w 0xb2211ec76119b1 0x9f6155881901ca 0x9f4155881913e1 0x213c0c2818b109e)) (q (w 0x3cc02f824c850f 0x1d7c3ab872f0eca 0x17e198832b044a 0x12641ff84ad1bed) (w 0x3ee0ad80fb1206 0xa1476680dd00be 0xa1c177826904ce 0x5e443c88d9106a)))) (q (q (q (w 0x19e4450800111ce 0x239c2eb85e50bc6 0x6fc01e88a10002 0x3ee33c80fa850f) (w 0xcc4195822517d9 0xf7407d813b0593 0xbbc13382851d9a 0x22fc41a818d109e)) (q (w 0x239c0bc88d9050e 0x6fc01e88a10002 0xa1e17a86b881f7 0x4473867301f6) (w 0x3ee0df803d1142 0x47e3d3811f19a1 0x6140c5896904fa 0xcac18588350556))) (q (q (w 0x3444427814d05ea 0x4473817901f6 0x3ee0df803d1142 0xa540c2818b023d) (w 0xf44508001109e 0x1ae208fc0fb037e 0x99c3398bed0276 0x5e446c811f1a22)) (q (w 0xc2c7e18331044a 0x228400088e70656 0x3ec3f581bf007a 0x228400088e705ea) (w 0xf641a81bf007a 0x5543e582cf1161 0x1fac01e883502a2 0xf4c1a6403d81f6))))) (q (q (q (q (w 0x47e17a8d4481f7 0x14da0c5c4fb1ac5 0x13620dfc4450e2e 0xd5432e427d8a8e) (w 0xb3e2d28e1c852b 0xbf623980e50905 0xd2e01c80c9067d 0x22ba1e9c5051539)) (q (w 0x44a215cd8f18e6 0x31da219c4830a6a 0x28bc55e8113191a 0x3d8a219c4330d0e) (w 0x3cac420448d8bee 0x12664218359069e 0x3a26cc4d103d9 0x3ae227dcbe306ee))) (q (q (w 0x103625b840d07c6 0x3ae22afca6f1081 0x206a2e8c453088e 0x19762c185f78b5a) (w 0x3ae2360cbef1079 0x140628086cb89ba 0x2104371c6990cf5 0x1c4c371884c8df3)) (q (w 0x1974420870d109e 0x197627c87171092 0x1a32391c5b70d19 0x17de42687050bee) (w 0xa6c34484010949 0x1c14348868d0d46 0xa6e2fb846f109a 0x3ae469684e3193d)))) (q (q (q (w 0xa6c6858f8b0a1a 0x1c14351846f0bee 0x3934319429b909a 0x192c35186d30b3e) (w 0x28f436c868b1226 0x1c147c589f7124e 0x3e040034401909a 0x1c1414d883d0802)) (q (w 0x27da14dc31d109a 0x4152200c7051716 0x17e418a8d0b1f16 0xa6c200891310ee) (w 0x1c1436c87f30d16 0x13ec252429b909a 0x11bc69689930a1e 0x17de3888d128803))) (q (q (w 0x206a325c7f30801 0x1db641d87478c3a 0x21240978acf1085 0x1db414d884f1942) (w 0x4bc421476f909a 0x1c710868f1092 0xe4414d884f0ede 0x1f42003c84d0eda)) (q (w 0x2122347c4c50e4a 0xa6c427812f059e 0x1db41c8884d013a 0x210c15a8060859f) (w 0xacc003884d059e 0x2e444c34007800e 0x3884424829b109e 0xb3e4268007107a))))))) (q (q (q (q (q (q (w 0xc2c1598969190d 0x1db41c8846f059e 0xb3e2b58007107a 0x12044fb8383185d) (w 0x30c2392c46f109a 0x11bc392834513ae 0x20f4167884302aa 0x21243b68431000e)) (q (w 0xb3c42185a11c3a 0x240774007909a 0x1e003881a859f 0x2b1c2708f611d71) (w 0x114475c44e1884a 0x345c41f4725888a 0x2eea3c1c0070edf 0x16cc4248c791a4a))) (q (q (w 0x1e0c41e84df2032 0xa6c427854b1036 0x2134389876d0722 0x1eca3c1c007107e) (w 0xe9429b85d11422 0x349c4248bbb09ce 0xa6c427883d09be 0x20fc42687130eda)) (q (w 0xa6e3c18841000e 0x10942378d031879 0x1c4c3c188410536 0x1c41f865d109a) (w 0x109668b883c8537 0x197414d884300c2 0x1e4268007107e 0x190a14dcaff1081)))) (q (q (q (w 0x124475c47838862 0x128c25e86888923 0x1cfc24240c98192 0x151c23780c90906) (w 0x1cfe2f78e9c897b 0x2c25e478997a2 0x1e461c484a4897b 0x15b46b147978ff6)) (q (w 0x19c03187288adb 0xbc60c782f08f5f 0x15bc206840b094d 0x135c392440d93ee) (w 0x131420e81ec8f7f 0x5023e6c83f03db 0x92c08f47d3813e 0x135c2e887b30fc7))) (q (q (w 0x103442681ed107e 0x21243df87cc881b 0x346c2af440d881a 0x20ec1258af31086) (w 0x174421f88490f66 0xf8c2628eb90e4a 0x212c00386990a66 0x20fa206c4d7081a)) (q (w 0xc746aa455f89ae 0x14cc1f1855f1d72 0x7b441f840d109e 0xd4c341865483db) (w 0x1dcc4a0440d99ee 0x174658c83988abf 0x251a32ace170405 0x116442087b30bae))))) (q (q (q (q (w 0x1c960f6841d1966 0xac1de82491895 0x2e9c62883650c92 0xae2a285d7173e) (w 0x134417a8aaf0d79 0x58427047bf82aa 0x2134003884b0ade 0x1b5432686d289c3)) (q (w 0x143c28a8eb88f9b 0x1ff603a83aa8ff3 0x1c425864b0add 0x71c15f464b8d5e) (w 0x201e0408c84900b 0x202631285131719 0x1b9a136c59104d9 0x1bc07a46198c32))) (q (q (w 0x2d340a481530f66 0x17ac2aa82051706 0xfb44218545174e 0x1e5c3fd83d107c2) (w 0x3304071834506be 0x11bc4fb84830902 0x2104325883b106e 0x1c42586390ade)) (q (w 0x3a34270406f8d5e 0x18e4357806f107e 0x3d63838c3a80df 0x3ae20a9c06f109e) (w 0x212c2b781530ada 0x1bc42786af000e 0xe84023837480df 0x7b429d40478732)))) (q (q (q (w 0x1b6449741538a7e 0x2a7c037435f8916 0x1be23787f909c6 0x340c0378c151099) (w 0xd7c427899308de 0x1bc49e883e80df 0x5840a9406f88de 0x1c643df883f0a0a)) (q (w 0x1bc424835f0d16 0x2704240435f8d5e 0x2f4c262836106eb 0x55421889b50a52) (w 0x1bc424846f09c3 0xd7c426864b1076 0x2684003406f8ede 0x20fc268892d05ea))) (q (q (w 0x1bc42580070cba 0xd7e273868f00df 0x12dc1af8501107d 0x128a1afc99312ce) (w 0x20fc0a7852509ce 0x1f4423784c509ba 0xbcc4b0450180de 0x1b9c560822d0d42)) (q (w 0x29b43e845058d32 0x2da2aac83f00de 0x26d44248259145a 0x4454e881b09ce) (w 0x31143d980ef029e 0x33041a283e107da 0x2134325883b0902 0x11bc3f9883f0aaa)))))) (q (q (q (q (q (w 0xd7c068806f0fa2 0xf4a05bc501077e 0x1fcc01d80ef0022 0x1bc2408391077e) (w 0x11bc05b850106be 0x11bc4a180b68077 0x2dc01d883a816f 0x2de00882ce8077)) (q (w 0xb3e2408e8f0985 0xee01d87f91325 0x49a1afc15911fd 0x1aa461a43d38f5e) (w 0x14061ae8bb68987 0x1bfc6d1823b1391 0x15b638385558d46 0x18d232ec4d70d95))) (q (q (w 0xe04461468f8476 0xfe41bc46cb80ea 0x16740d689be86f3 0xd601a83f487f3) (w 0x241a3b7c0db0fb1 0x8b44ce47978ad6 0x384c47786190d42 0x3b12350c69909e6)) (q (w 0x1fe624d84950cea 0x202e1c584131839 0x2561ad809507e9 0x393a1fac00110e9) (w 0x8ec154480f8702 0x200e0d988031023 0xb6a40ac2d90551 0x39414b48198a8e)))) (q (q (q (w 0x6442b1821b103f 0x9ac2a381b303f2 0x1a3a429c819002e 0xa3437b85630be2) (w 0xaa4152868903f2 0x5c13580cb1006 0x16242c584151032 0xa5a429c54710a6)) (q (w 0x21760c885630436 0x214c42e880303f1 0x9ac2a380171032 0x2f4439e8014802f) (w 0xaa416c868908e2 0x7e413585850716 0x342a38be71932 0x6543c545858c42))) (q (q (w 0xcf240cc1b70e7b 0x2062429c5651486 0x162c0db88531b2e 0x342a380170b0a) (w 0xcfc0ca88528b0b 0x151c2c48587036e 0x1ea240cc00d002e 0x217e0ca87a982e6)) (q (w 0x11f42b2486590a6 0xc54344819110ba 0x200c1548aa90dee 0x151c43281b70b16) (w 0x2064006801704d6 0x158432783a888fb 0x203c1ab8353067e 0x3440c847d0b0a))))) (q (q (q (q (w 0x1cf223ec0170a8e 0x151c00b8853031a 0xe247274017801a 0x151c23e80170b0b) (w 0x17e418a86ac802f 0xb661e182d90bfa 0x3fea23ac47513f1 0x1f3a23ec26b0322)) (q (w 0x20ca2fccdf1029a 0x35f42fc8001184e 0x165c2c9826b1062 0x165c41180170afe) (w 0x11f42b345f9802e 0x12e41f7800e88fb 0x11f2327c50102d2 0xaa416b835905b2))) (q (q (w 0x1a24327833f0e66 0xe241c1846f12ca 0x9ac2a3857f0bf2 0x1ab216bc017001a) (w 0xd6424384e30a2e 0x6216cc4c108de 0x12a426082d90a2a 0x1a2416b873305b6)) (q (w 0xb662a3826b08de 0xa5c36283ef1ac1 0x11f6280819502d2 0xaa420c86f50d1d) (w 0x14060db84a90b1e 0xb6223ec0ed08f9 0x140423e801301ca 0x9ac2a3846f0d12)))) (q (q (q (w 0xb6616b80170b22 0x11f60c88301052d 0x7e420881b31021 0x6ce16b800d04d6) (w 0x14061848a810f9d 0x2ec28086bb11bd 0x1c8426285330a6a 0x18ac28c870105fa)) (q (w 0x2342b38bd1063a 0xb7c10d820d0432 0x11f414b82ad0d5a 0x13040d98191145e) (w 0x1654135873305b6 0x5c2cb85930b22 0x1a5c07280110016 0x1042005c54713b2))) (q (q (w 0x23616981f915da 0x2ee35683c90c69 0x163c05d86a917b1 0x195c0b4833d036e) (w 0x7ac0c882970436 0x34135854703ce 0x2c16b80170b22 0x1a2440a81b2841b)) (q (w 0xa5a10cc54704d6 0x6dc20882d310be 0x164410682190afa 0x1a2400582d7002e) (w 0x121a10cc54704d6 0x18bc5e88beb09c6 0x11f4000841103f2 0x3410c86a50d4e))))))))) (q (q (q (q (q (q (q (q (w 0x9ac34482d905ae 0x18bc43142198a8e 0xa2420881f92076 0x151c35286a708fa) (w 0xab416b800d04d6 0x5c2c982d9113a 0x10442be842e8437 0xa2600b859305ae)) (q (w 0xa24169855b052d 0x164c10c821b041a 0x9ac344800b002e 0x234149420d8a8e) (w 0x151c344820d145e 0x23616b800d04d6 0x1222106c4e30da9 0xd642a3856707de))) (q (q (w 0x9ac5e78341032a 0x236006808d0016 0x2f3a0c8c1911b4d 0x23210cc635062a) (w 0xd640c8800d1dc2 0x7c410c408d8a8e 0x163c0d9800d04d6 0x23407683c1036e)) (q (w 0xb5c00b8591001a 0xd640c883bf0016 0x1964347408d8a8e 0x2c344194191802a) (w 0x44114219906a 0x20c210cc2190437 0x86400b85930b2e 0x9ac18581910c56)))) (q (q (q (w 0x182404685910b2e 0xb5c2a381b70b1e 0x9ac5e7801705b2 0x18ac32c80148323) (w 0x17ec17f81b28433 0x6540b48373052e 0x2340c887a901da 0x5c2c8826b0a8e)) (q (w 0x3e44106400b8016 0x2f442b04017a076 0x41620c8c5fd011b 0x165c6a58fbf0312) (w 0x164c0bb8aa68367 0x37ca0bbc1b7056a 0x8362cb8fc50312 0x151c3d481910029))) (q (q (w 0x6dc0068fbf20b2 0xfb423041918f52 0x14b429580b507e6 0x40ec39042898a62) (w 0x7e411f82610512 0x1c0c37e868704e2 0x65c18a8fd70552 0x14c00a800b0a8e)) (q (w 0x34106817700ae 0x6442bd87a9036e 0x2c2a380168513 0xa242fe800d041a) (w 0x1ea40db8fd7002a 0x14ac1ac8034802f 0x1bf400b87210a5a 0x2c2a38fd70e06))))) (q (q (q (q (w 0x6dc0bb800d041a 0xa242fe81910af6 0x5e18e87a9002a 0x328a0bbc0b7092d) (w 0x3d6418a82bf0bfa 0x2c5e881770552 0x1ea400a81b7001a 0x2f440d94017802e)) (q (w 0x1ea40db800d002e 0x11c405b8484802f 0x2aa40f886ac82ef 0x6ce3868dd88323) (w 0xaa4153826b057d 0x101425689bc841b 0x1b9c37282270c7a 0xf743578b6d0652))) (q (q (w 0xbbc4d0869913be 0x38c09080ce8513 0xd3c19e83b708e6 0x3a41e340cf86aa) (w 0x13741db412181c6 0x1a745f6429389ae 0xa4c4128a610d76 0x47c1958243048e)) (q (w 0x341426287b102a2 0x20cc17a882b0912 0x9cc06742ad8002 0x285c1568355067a) (w 0x1ec41848d44819f 0x285c68282ad85ea 0x350c41180011066 0xb5e4178e311062)))) (q (q (q (w 0x3e3c16b80a90d95 0x206c1778a2285b3 0xd4c41381990bae 0x209a0ccc82f068a) (w 0xebc20e859513ca 0x20bc18481990756 0x209477a88348333 0x6642cd88391cde)) (q (w 0x241c08fff00ea 0x350c41180011066 0xb640678e311062 0x350c71888231062) (w 0x8ca0ccc6030f9e 0xa9c0ee823384e2 0xda4158808b19ce 0x3941a342d98b46))) (q (q (w 0xd3c22683b285b7 0x204434829885fb 0x85c4e6819701d2 0xd4c18c856107de) (w 0x2062a385952072 0x20d214cc1ad05b1 0x2f7438784c51342 0x166c34186070906)) (q (w 0xb5c66d86210882 0x33c50b83bf0792 0x208c41881b705de 0xa640cc80811036) (w 0x1abc6a18e311366 0x2582040c0f90c06 0x1af4067c22507ae 0x2e5c5bb83310656)))))) (q (q (q (q (q (w 0x21245b5884c8333 0x36c0a542d79082 0x3c641ee89ba8297 0x12b434c89a10d72) (w 0x23bc20286990d76 0x1ce448b42d9961a 0x1c242aa42ff95fe 0x5ae0b585768633)) (q (w 0x1a5c3378d150e05 0xca410086b8868f 0xd241cc42f385e6 0x1df420483fd0bce) (w 0xf5c6d943498b8e 0x1ca21acc3d515ca 0x25841a483fd1d7e 0x126c24a846908d6))) (q (q (w 0x1d6c70a879b1582 0x3eb21a4c75f0ec2 0x1374431436982c2 0x165c829437389ae) (w 0x8ee11d84628703 0xb6a0b8c1710695 0x58c81b42db81d6 0x2462d780908697)) (q (w 0x1d9a1ebc7130ab1 0x24405543ed8706 0x2ae1b181d68123 0x14120ebcb730891) (w 0x2dcc0cc43f3975a 0x7be2e281ee8333 0x3372208c3510e7d 0x2c3a217c70f0d52)))) (q (q (q (w 0x2400b4449862a 0x151c6cb8dbd0022 0x1ea2230c3c3077e 0x3c1c73b4463801e) (w 0x1a6427a84f30376 0x1a6c25686ba88fb 0xffe1ff882c8983 0x4a6094812b1341)) (q (w 0x14061fe83fb1581 0x1a141388ebb03f1 0x14ae00088328a0b 0x8a6114822d0aed) (w 0x3ee1cf80fb0739 0x18242ba8e99148d 0xd6e1ad803e8a5b 0x20ca298c4ff0c81))) (q (q (w 0x127c47345339b7e 0x223445e851b0856 0x16b42d988c911be 0x20cc29985b70b42) (w 0x20cc1598d17113e 0x15563868aa0893f 0x32ca2acc35d14fd 0x2a5a2adc47109ae)) (q (w 0x144437f457b9016 0x395406645118d52 0x11c426b8918819b 0x13bc64a8eb08afb) (w 0x2d0436e457f86ce 0x30dc27684e9077a 0x166e17a81988b23 0x168632584d11099))))) (q (q (q (q (w 0xfec06745c79076 0x13041958b970a52 0x5546d783310d7a 0x20dc4228b7705ea) (w 0x33e2d0864b109a 0x20fa2d0c45719d9 0x33e41d85a1019e 0x1df43d182ff0f31)) (q (w 0xe4e33a83928b43 0xf6c35b8697148d 0x1d7426684270732 0x139c41b88450f3a) (w 0x13bc42784e909da 0x278475d805487b7 0x1aa45018fd7017a 0xc74523894b0d56))) (q (q (w 0xe64021802501f2 0x210c1b387f3073e 0x2124277884f09ce 0x168435b40559082) (w 0x15602a84270a3a 0x8ac2ba866f0a86 0xbfc236822103c2 0x20dc422860907b6)) (q (w 0x13a427684ef06ce 0x15442645a19086 0x122c41b88450ade 0x15ac27484ed09de) (w 0x19bc0f0822106ce 0x199202ac5450a86 0x320418b85f11f42 0x154425870b0b4a)))) (q (q (q (w 0x13bc42784e70fe6 0x21042a182211092 0x320440d40558a8a 0x213c424884b0e16) (w 0x16846ef41e189de 0x1540f0856f109a 0xa6a02ac56b0916 0x24d40cf82bf1d76)) (q (w 0x1a045018fd70e16 0xc7452387010cfa 0x213c27387f300aa 0x8841b3884909de) (w 0x141440d40559bf2 0x37840cf88410552 0x88402a86090aee 0x1561b388490fe6))) (q (q (w 0xaa44988505057d 0x15dc6f0819f1082 0x1a2c3f986090c4e 0x13bc4278367063a) (w 0x11b455d8fd683c3 0x1540f083db148e 0x15bc4268849063a 0x13b427383670916)) (q (w 0x5ba02ac4ef109e 0x1e743cf875d0f5e 0x13b427480550726 0xd9c41b884509de) (w 0x1fe202ac7d11bb6 0x109c0b7c77f0ea2 0x126c23480ff06f2 0x20dc422805511d2))))))) (q (q (q (q (q (q (w 0x5ba02ac3670fa2 0x20dc42283590c2a 0x11a4245856f109a 0x3fe33a83670ae2) (w 0x1d743d7896b073d 0x5be236879d0f3e 0x18c393874f1bd9 0xff42f5839f004a)) (q (w 0x20dc42280ff02de 0x15c4115846b08d2 0x9633a83670aea 0xd6430a877b0e85) (w 0x3fe235846906ce 0x54a0b7c50b02a5 0x786387825d1d5a 0x377a14dc161107d))) (q (q (w 0x19bc34d85dd0406 0x1c0a1c9c6bb0d7a 0x210c122862b1b16 0x1af41c9869709ee) (w 0x20dc1048b770d76 0x8b4194420987ee 0x1e1c08f84390c8e 0x177427b8759048a)) (q (w 0x211435d86bd0d36 0xfdc1048393906e 0x1bc41e84c50cba 0x20fc0a9870f1092) (w 0xf6e3878dea8413 0x11643d9824b08fd 0x54e0a985370292 0x1ecc1fec45919a5)))) (q (q (q (w 0x1f4221cc83b0fc6 0x5240b7446b80de 0x11fe01d883c82df 0x213a24dc3631731) (w 0x210458c8b63060e 0x38b430e884310ae 0x3bf442445439036 0x14da2a1c81b0a86)) (q (w 0x150c23f45a18ca6 0x33cc01789a88a87 0x298442745eb8d06 0x14f446988488bf3) (w 0x1c40d87471076 0xe1a2fdc543107e 0x1364003438785ea 0x1c2c2fc46278862))) (q (q (w 0x55401d883d0d22 0x150c41f800709a2 0x1c3138848800f 0x268c3b68543107e) (w 0x13b460940078bf6 0x17e609d81ba8a87 0xfcc30c863b0375 0x131c27786991b72)) (q (w 0x2efc3be87a3099a 0x15ac41b88450a4e 0x133426384ef0d32 0x149407c8061109a) (w 0xfce427814f09de 0xc2c30483f91035 0x18442688ef1582 0x6ea2fdc4f501f2))))) (q (q (q (q (w 0x1df42f1861985ea 0x1b940fd884103fe 0x18240fc85051c26 0x1a1413888f70c46) (w 0x1a6441b88450fe6 0x21340d6859d0bf6 0x1202282c0f900c2 0x35f469d45fb88ce)) (q (w 0x21344248505035a 0x141640d80f900c2 0x2582311c69f1081 0x8841ac8e1303ee) (w 0x38cc7898ed50c12 0x211450586e31082 0xe4431c8699106e 0x3e4030884d0812))) (q (q (w 0x88640d884f0a0a 0x203c0c889d90ff5 0x38cc1c08d970ab6 0x206c31185a30a8e) (w 0x141431c82211076 0x18442683f3107e 0x3e44278837108a 0x886235819188fe)) (q (w 0x13bc1c0cdaf1099 0x1be21f9c83d0ade 0xa9c77d88491886 0x1f444b787f30532) (w 0x213440d81ad0322 0x1c42582210ade 0x6b44988191909e 0x6441398d768443)))) (q (q (q (w 0x1a146bb4299835a 0x6440d685a3101e 0xcbc6ea86448813 0x55c7aa88410bae) (w 0x1ecc12082111092 0x20c6d281d91db2 0xa6420487fb030e 0x168c0d687f303d6)) (q (w 0x25bc3e8864b109a 0x3fdc15442998442 0xc540d685a30813 0xa660c887f30532) (w 0x8b4161820717d9 0x357c52580af065e 0x10d4034824b02ae 0x81e4958190815f))) (q (q (w 0x1ecc127818903b1 0x8646af82711fee 0x39b46de860912e2 0x2cc4719859708c2) (w 0x15ac3f9854b0a8e 0x6440d682070db2 0x2c1a10cc2991076 0x15c32181d9083a)) (q (w 0x36f449c860912e2 0x9540d6868511ee 0x1b6405787b31aee 0x86442085d7108a) (w 0x21344b787d11076 0x1c42582210ade 0xa640c881ad040e 0x8b418a8408845b)))))) (q (q (q (q (q (w 0x21240c881ad0fe6 0xc540d682a8845b 0x8fa127c1910fe6 0x15ec0fc80a10c5a) (w 0x93c340868504e2 0x6b410387f3062a 0x20ec42480af0f66 0x1b644b787d10532)) (q (w 0x8b40e888450322 0xc4469d40a18442 0x914057c1e50ed6 0x1b6442286090c8a) (w 0x142c39041d183f6 0x2840e887030dfa 0x86442085d71c2e 0x212c2b7884d1092))) (q (q (w 0x25bc3e88207000e 0x19ea050c1910442 0x86442080a10d2e 0x212c2b7884d1092) (w 0x64418e8207000e 0x187c18e83f88143 0x782050c1910142 0x28440d41918536)) (q (w 0x7e450189f28143 0xb2c75b819683a3 0x169c7a483511a8e 0x11f41868282840f) (w 0x36b40a942199776 0x20dc17a82191076 0xec2b7884d107a 0x210c6da80071096)))) (q (q (q (w 0x1c64424884d0d32 0x1c425803b0ade 0x2c746dc41538db2 0x8640a9883e8433) (w 0xec2b7884d107a 0x3fa0a9c0071096 0x23a433a80251736 0x212c41b884511ea)) (q (w 0x37b45804025800e 0x14e420e8941073e 0x131469d87d102c2 0x1d644d087530ee2) (w 0x13cc37082e50efa 0x2c641ac802509ce 0x18e441b88451076 0x1c425856f109a))) (q (q (w 0x185430b803b107a 0x1f42012c0a11086 0x139c2df81611a76 0x212c2b7884d11de) (w 0xfca07fc03b000e 0x866003884b0076 0xc3c1008e151f45 0x211469d8a83061a)) (q (w 0x92110c699106e 0x20f424084991286 0x20fc17a89a1098a 0x213405081530432) (w 0x1c425803b0ade 0x115c2e8883a845b 0x8b44808539083a 0x1f440b08481068a))))) (q (q (q (q (w 0x131426584d30442 0x20fc17a89a10376 0x28442181530432 0xec2b7884d107a) (w 0x21220a9c0071096 0x107c0cc42218f7e 0x88406785291972 0x20dc268815505ea)) (q (w 0x1bc2b7884d107a 0x213c3e880071096 0x166c661422182a6 0x192c426815b106e) (w 0x24ac41e84e909da 0x171c41f884f1076 0x36bc41f81530442 0x20ec41f864b109a))) (q (q (w 0xbd40cc8528845b 0x15441e419989a2 0x1c42589b50076 0xe7c3d78e54847f) (w 0x213459b8431099a 0x41b380551bb6 0x56c116823f08fe 0x211441f822101f2)) (q (w 0x210c003884b106e 0x2afc4a040558142 0xe7c015806700c6 0x37d2015c837108a) (w 0x219c3d94221895a 0xe7c01580691092 0x21146ed822106f2 0x146c0a9884f106e)))) (q (q (q (w 0x213425684c500aa 0x20f41b383d50ade 0x210c003884b0076 0x2b43d9402b8142) (w 0x14e417a81650662 0xd141cc839d083a 0x15401587d11386 0x15bc42684c509ce)) (q (w 0x212c01d883d06ce 0xae0508843000e 0x1a629c841d06e9 0x20f41b3802b0292) (w 0x139c02a84c50076 0x1a2015c0a11086 0x1f44037883d06ce 0x210c2738055029a))) (q (q (w 0x1f4201dc1490142 0xec17a814d0412 0x15428d8153109e 0xc6201dc14909ce) (w 0xd9427b406989be 0x1aec35e82450cde 0x1e541da40ad8662 0x82612289610ec2)) (q (w 0x192432284290405 0x1a6c35983650412 0x21145f642098cde 0x8a458c84248443) (w 0x2e5c5bb83910442 0x139c034884d0076 0x1fcc0a9884f00aa 0x88601580a11086)))))))) (q (q (q (q (q (q (w 0x8b61b08b190d81 0x9142e1877303ad 0x1adc2ee8221065e 0x20dc42280ad0412) (w 0xec5cb8b770a36 0x210c3f98069109a 0x139c1c8822d0056 0x2840a9884f00aa)) (q (w 0x88c1138576815b 0x15145d082fe8413 0x30841fd8df48443 0x8843cd85e71282) (w 0x2ddc5cb87610f4a 0x1e541da81d70ee6 0x146c41b88450ec2 0xcba110cb9716ee))) (q (q (w 0x88411fc2290412 0x1a4426803b015a 0x8b401588430fe6 0x213c02a84e70722) (w 0xb22015c0a102a6 0x3f0201dcb77172e 0x1a5c01d814903c2 0x211426282f50d76)) (q (w 0x1542738069109a 0x2843f98153109e 0x15145e58b6a8077 0x32cc1ed88411092) (w 0x2134015883b0076 0x213c02a84e700d2 0x28442187f302a6 0x13dc38788488057)))) (q (q (q (w 0xcac18582250dfe 0xee34b88370662 0x19741fb82f50725 0x250c4374069898a) (w 0x33d407187fb0872 0x213c72e881b12de 0x15bc426805502a6 0x212c424883b00de)) (q (w 0x146c4248069000e 0x1bc2b7884d00aa 0x152034c0071096 0x14b46ef40ad9a2e) (w 0xd9c4748675063a 0x8b605088430443 0x125418e867513b5 0x3dda127c0a11086))) (q (q (w 0x7b41d580d100ba 0x7b6659835319ee 0x13145bb8b97015d 0x42c35a80d10912) (w 0x21141d5805d029a 0x93c1b081ed1082 0xac41e822d1076 0x15bc4268153109e)) (q (w 0x212c0508843015a 0x1aea057c7d1000e 0x5bc26282f50076 0xb5c5d3870f07b6) (w 0xee4208545109a 0x2bc22b87251091 0xdb40f6803b068a 0x8b441d824f06c2))))) (q (q (q (q (w 0xac02a8153109e 0x15bc426883d0fa2 0x212c0508843015a 0x54c427850b000e) (w 0x33c034403b80aa 0x213c050884306ce 0xec037883d02a6 0x2be28d8190815b)) (q (w 0x2bc42485d70ca9 0x245c33884691152 0xf4442080ad092a 0x13f42838eb90922) (w 0x213c0508843106e 0x20f402a802b02a6 0xec037856f109a 0x1a2056c0071096))) (q (q (w 0xac0a9884f0442 0x28442180ad107a 0x276a034c03b00de 0x23a433a8c270616) (w 0x784067814906ce 0x28442180ad00d2 0x1540158153109e 0x1bc2b7884d107a)) (q (w 0xae003884b0076 0x206c4b78dcd1649 0xee01584730fe6 0x20c02ac2bf1565) (w 0xafc4c040698012 0x1a43fd807700a2 0x11cc05080070fe6 0x16e2034c03b0056)))) (q (q (q (w 0xd4c4278eb9127e 0xeac07f8479069e 0xa8c7ac830b0762 0x28434387f3057e) (w 0x367c03480070076 0xac23884730ff6 0x3fc18e884e80df 0x1bc0d582a90616)) (q (w 0x11cc34387fb1b3e 0xa8a037c02b08e2 0x34ec18582a9100a 0x1bc00483551e9a) (w 0x2843e8868700d2 0xac237856f109a 0x1a6003884b0076 0xd742b385d5050d))) (q (q (w 0x3b8c3378841031e 0x1d3c58c868304b6 0x376c41b801d0e4e 0x1a441d8df901e6) (w 0x2134050884308ce 0x20f4003884b0ade 0xec3e8802b08de 0x1c3f9800900aa)) (q (w 0x7601d802b0142 0xa0c58680251091 0xaa46bb830b109e 0x210c034883b0d0e) (w 0x212c2b7884d0142 0xac237883d000e 0x6ac00e87fa804b 0xac239881b004a)))))) (q (q (q (w 0x291c0cf8ab8803b 0x23a442784e71aee 0x28442183670432 0x20f423386870cfe) (w 0x7441f802b08de 0xeb42268eb8804b 0x1bf40e385190e42 0x19fc18e8935148e)) (q (w 0x11bc2b784710d0e 0x20c1aa80071096 0xac23981ab0ff6 0x86442780251076) (w 0xd84304801d107e 0xbc44208aff154a 0x210c0cf81ab0ff6 0xac23986830142))) (w 0x1dc0251076 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16979533911),(1,548888),(3,16711581748),(5,15504023733),(6,163),(7,119860593524869),(9,118207298977924),(10,119860593524871),(11,5172608729973948614067076291772548),(12,119860593524883),(13,657604719426961424),(14,15100969012),(15,270233571573309445),(16,17593863946245),(18,12080193588),(21,14094336052),(25,66800826099900788803485832),(26,4787215711312213236697871265726632),(27,9445881522749135790200),(29,98967389265972),(30,17047003262),(35,98531217821736868141146180),(36,7010591466972223561801),(47,152464114416257643505816111360643816374276),(48,1139537711398584407),(53,1148557009375502556),(54,626464157735029014700353110096),(60,720660062952104069),(62,936859236700397701),(64,127007083143293),(67,9334863232799689334808),(70,8707908163813708087502),(72,76473118411317472434397337),(74,8707854109071897665669),(78,1139536063473451095),(81,628946084029473669839953707174),(83,131954817982561),(85,436896997912944662),(91,98966248267911),(93,76776087835077566113726638),(100,8338914727846705537171),(102,8276203600957061104902096953032736),(103,9408924944068382359604),(112,7896021699202881994838),(115,7895967656007152246870),(122,140204713058509),(123,3173137230899041058820),(125,11953940559863398596612),(128,999908529421893767),(131,17614319682943736301792859883428847636),(143,8389001233),(144,932334193576419462),(146,62128917299273),(147,980486898419940586668629180448),(148,69827377242133),(150,139104932995225),(151,4685981958111478079561),(152,54981420294169),(154,4686036006804967432272),(157,7315234848),(159,74962255825285519300550729),(161,15089733919008555704326),(165,29138735996936),(174,62128917299217),(179,2150098844208105591415719610859524),(180,1062975421308903557),(181,10847180967929773932550),(182,2576128490155799620174094440710188),(184,896314743211597958),(185,80273342496881),(186,131949919002691),(187,986396082614501511),(189,56629077106735),(192,17614096554156082120646062487361650708),(193,1315106069726666756),(197,15101288663),(203,810742502202318980),(204,4612122917074501124128),(205,1026919682362613892),(206,13154820243),(208,1801492083522560018),(209,8486430125394151063736),(211,9408668196554935033929),(212,110513267875973),(215,1008890439170834528),(217,140204444491957),(218,7181492294),(220,1035923583082487942),(221,69827377856572),(223,9187564039927511089359),(224,1035941177416278183),(225,123708950913159),(226,52232104517700),(229,1035946123473518759),(231,70125372288514444963946661),(232,9408857406568056324258),(233,16912310325),(235,1783494178089844768),(241,8456593494),(242,1806001728584532012),(244,138550814466100),(247,98964436107371),(249,122406432757871134803902470),(250,1153061707440685264),(251,8523726907),(252,102266259734690),(255,1819524075560099884),(257,279808000370424893023302664236),(259,5152328795948144091024669315334297),(260,56629546852399),(261,2555860940669245102572236379209772),(262,1116997172468170904),(266,1148557008704381090),(268,98964570120244),(269,139102583586937),(276,56629546967087),(279,139104395993248),(280,1044949476249731207),(281,105015374389413),(282,968375086095523950),(283,65894242622850079749456006),(284,76775645027646455489872070),(285,1080995317175402687),(286,2211045118801780238390740591689772),(287,56629546836000),(297,14647376863807211249673),(302,1153054010859167904),(303,8560329695528098078856),(304,131953274978448),(305,1031423831812808851),(310,1085494519158989007),(315,463922444504342535),(316,51682885181459),(317,454903699236659205),(318,1121523316177797284),(324,4686036000755170132021),(325,876630),(327,1139543211977056457),(328,76473007604735746594119816),(329,123709890871464),(330,115462211051653),(342,92368641433713),(347,8264970091475082723424),(349,136904768397465),(357,628946386297930151885490462885),(358,105016045502636),(359,5071152112789361013403091452731526),(360,2535603291981519605144082547425326),(362,1121523314164293729),(364,314474553042897657137050665020),(365,99515802632216),(366,563017031214342189),(369,8560320682276428357652),(372,37782842991578438863134766),(377,68727664525357),(379,11140505625),(382,1085495067304075400),(383,110621361578704934185582662),(386,16912982196),(387,140204444491945),(388,92368641335345),(393,123709756670112),(394,140200551743650),(395,9445881505701738938530),(400,89160972718468832499482630),(401,29140078297108),(402,1013430876330262673),(403,139104395993241),(406,1013430876330508448),(409,80273342496835),(412,136904567234713),(414,887298196832829572),(415,896305396087570564),(416,950348591616016516),(417,124804368744580),(419,9408839381171007447110),(420,1416267479403036632131254762764965254745407532),(421,123708951216273),(422,1459221259950268420),(427,8560320698774204096645),(428,572025877320769606),(429,7563903741933061734533),(431,436889297707253777),(434,508963389319012425),(436,136904298406024),(437,119989687954832939647385604),(439,76171218578922891765350472),(440,13429734148748914237484),(441,1117016417478754424),(442,990907372111732806),(448,1135006068654194740),(451,68727060865121),(453,963883583378350214),(454,1035941177416278150),(455,1035945575865442438),(465,8117513229722710491144),(466,1153060607929073883),(475,119860593524904),(478,15053020595190753755202),(480,923326993851793540),(482,436891499951816712),(483,932334193106534532),(485,277331515939669825596911108140),(486,986377388634980484),(487,212947752088533837111596621844),(489,21103644608692306631059482537487384585),(490,51132458672198),(491,1139547611030364308),(493,9408924968812025708745),(495,109414159106183),(502,8560329705974398599375),(504,1035950524204638342),(506,68177841807427),(510,1013431976714641553),(511,69827377619015),(512,139102650966178),(513,38387453479846891496267846),(515,7933005284632488460420),(518,76171514195260163705348244),(520,1085494519158907081),(525,131957436235919),(533,1148554806526181472),(535,1148550411634614491),(537,636371608423541608465388740756),(541,2213847997219260760069),(542,2271892347914856037619194541916176),(548,9445881516150320627874),(551,572019281995980887),(561,8855419053362740609158),(566,13503584177088541343790),(570,1139534965237276850),(582,77380144830927622167199917),(583,121504423911449),(587,13758783636),(589,436896997912944648),(590,68725987065873),(591,138555177050236),(599,1031438677367398553),(600,8302034753246343667857),(601,508967237811183693),(602,391853301903335431),(606,8523427206779433664659),(607,14698111124),(608,68725852823612),(609,77380661375804228358594766),(620,8389402704),(624,968389376189669449),(636,17181909145),(637,8043748802220925706402),(640,69827377635407),(641,62129789599789),(648,140754602909886),(657,4169401061505434722336),(661,92367299223639),(664,140752589643936),(665,138555177107580),(670,16712081577),(673,436896997912944672),(676,15436906723),(678,9408965499552088817744),(682,140204511797473),(684,125908510998661),(685,125909182669001),(687,14647165198473687015494),(694,9408979020803647176866),(695,1139528365549494324),(700,136905372786913),(702,123709756448921),(703,6788973832909150150729),(704,77078356174462170967818414),(705,16712007833),(706,1044962122311327879),(710,32989308690452),(712,1010196855158174857030407831584),(720,77380144862468214332571868),(733,1335449),(734,8523849820),(736,51133398310982),(737,802222928558244470100425490481),(740,16040779983),(742,56631426015279),(743,9999654962),(745,5460799251301416796197),(752,11216124826914795126817),(755,13429734148748914294828),(756,126458267238534),(757,574473397017020715468198314121),(762,2150170653798176453410861072367660),(763,139104932995273),(764,572025876179689504),(765,14765555795),(767,9408979020254092533908),(768,1135039063399366860),(769,1335320),(770,1135039063399170220),(771,633901471333153050184327495884),(775,563012082338439200),(780,8523849836),(781,68726725288027),(782,16711753897),(788,15101255878),(793,1080995317645164718),(794,1144046262788145326),(795,1144045712428351662),(799,486444288650190853),(815,860257356205662311),(816,495452590168531017),(842,1121528813467402409),(848,21104030011616605038841566175724806188),(853,140203706269883),(854,1144052860663316666),(856,37782953708079925550268453),(865,9408961004756541432034),(867,47830903496723),(872,31133455808768452505837577),(875,1139543212245459092),(877,16845348961),(879,563003284903239712),(886,1157563659545428159),(889,572019281995808830),(913,140754200109225),(916,1787965337157812228),(917,38387896282777701094899756),(918,68723033800729),(919,1823994134176776196),(920,1842008532686258180),(922,68725651185700),(923,14765301893),(925,70126147051756743531069572),(928,1139543212379906212),(930,3318043),(932,3219749),(933,3252517),(934,1794263),(936,3252519),(938,3350823),(939,1769972931565568044),(940,14352044320389790793794),(941,1783483730447679532),(942,14499618272979467206722),(943,1819512527466643500),(944,1842030525603495980),(945,14429757573),(948,3350833),(951,963853888912793621),(954,3318085),(956,3318087),(958,14942340130748496445506),(959,14610298737421724516418),(960,17114833121),(961,508967238280945737),(962,80273342496875),(964,8892371100950639263949),(965,92368775725188),(966,1026900988382969956),(967,12876304794493026664514),(968,127008023134343),(969,900800198816596040),(971,20937612818534210775861838628795260994),(972,2271899778577775274351287710793772),(976,1134987379439861884),(979,1143994578694602878),(980,131951194325124),(981,963850593599782998),(983,14647043593583743614985),(986,855785088297115668),(987,1035908187637710950),(993,12752044179),(998,9335178533711067709628),(1001,999887088542425223),(1002,684627416702812184),(1009,8389533713),(1014,8560302670631463428232),(1016,16980336836),(1018,9408979020803177095330),(1019,1008886589873487968),(1020,1324114921604702278),(1022,7674750867053080682631),(1027,7785431311701242953865),(1028,1148557009375387855),(1029,77078245336349749439611014),(1030,1012666085185398941849200246788),(1033,950360688592978068),(1035,125908511432852),(1039,846776247694688403),(1059,572025877991931983),(1067,16711983273),(1069,1085493419378811016),(1073,1117012568181407864),(1075,1148550411231920273),(1077,77380144857964065217847501),(1081,1116972980930379896),(1083,1153061709319733421),(1091,1157557610486235262),(1108,68727664844845),(1115,563017031214809165),(1127,68726724984891),(1129,563012082338439193),(1140,463922444504809545),(1141,463924093772251215),(1142,12752191669),(1143,69827377741886),(1145,1148536116574019782),(1147,1071984270166614182),(1149,1153061708313116883),(1157,115462211281029),(1158,32988906012697),(1162,123707407409288),(1163,60480052568134),(1164,120960373399705),(1166,311992929939422362203222278210),(1168,101715094208564),(1170,77380661380308377741394082),(1171,140204713124072),(1172,17114521810),(1173,2089175),(1176,17114267814),(1178,17114267826),(1179,8707894651363880632489),(1186,67707225091501307906940966),(1187,62129655382033),(1190,120960038019220),(1194,92369245610036),(1196,136902688047273),(1200,262470492037476332793191841836),(1201,101167016517767),(1202,896315842521899142),(1203,14765711508),(1207,12416393268),(1216,14161477798),(1217,140204712927420),(1219,572019281996005438),(1224,3557179412),(1225,1818839),(1227,68727664812085),(1229,1144031964371361887),(1231,574464933982412659306904363028),(1232,69827377725500),(1235,62128917020689),(1236,1044961022799585444),(1237,81917643235364),(1239,1026935627428962436),(1242,508960090515644448),(1243,4685981954812271992857),(1246,2271904730338006202848682145497134),(1248,108307264643142),(1250,3557163040),(1251,53332622778385),(1252,1153061709319880926),(1253,1148519071996018850),(1254,76171182117838041390874820),(1255,623994324093810174514053849224),(1256,1139514621721690274),(1257,62128917159968),(1260,16779067539),(1261,9408839381169665228870),(1262,68725986951200),(1263,68727664902197),(1265,76171182117838041390874757),(1268,563012082606768164),(1269,101167217803412),(1270,9335097462319832735945),(1274,9335137992517187502225),(1279,633898146676441616215547707565),(1280,563003283896442905),(1283,68723033899040),(1285,68727664943149),(1286,11878760480),(1287,29139205824520),(1288,572019281995833361),(1289,563017029805252677),(1291,92369245610118),(1293,968336048801783840),(1295,136901345706132),(1296,62128917127235),(1297,563009333827764284),(1298,88512363921416),(1299,1080956276055875657),(1300,1148548759614873695),(1301,1157562001888608368),(1302,75318694191124),(1305,136901815607460),(1306,756683907134595081),(1307,16711663797),(1310,1153061709319880894),(1313,1044961022799282309),(1315,140204511707358),(1317,62126433706001),(1318,563000534983155732),(1319,98410317651988),(1320,55615273738274249043009609),(1321,68723033915417),(1322,563003283762225177),(1323,68725986730009),(1324,6789149486490636394599),(1326,29139205824534),(1327,69827377766453),(1328,572010485164728352),(1330,436900845800652817),(1331,101165338599560),(1333,122603935899680),(1334,118205889388569),(1337,508940846780121105),(1338,67623992074260),(1339,140754200363189),(1340,1013430876867526816),(1343,14430011540),(1345,8389001241),(1346,140204444106905),(1348,60480052420678),(1349,495452589698629654),(1350,508946894765039624),(1351,8892267488468502978696),(1352,572024230469492830),(1353,1044962122512515238),(1354,1121523316177813639),(1357,1761478),(1361,5071216486275903656476699322957944),(1362,60480052568102),(1364,1144046262788087982),(1365,314470321470415540720478142508),(1366,56630419439654),(1368,136904701452472),(1370,828754151395762311),(1371,572019281996062758),(1375,1463706163987136516),(1376,69827377872990),(1380,563017031214735420),(1381,8597223188074167992498),(1382,101165808427141),(1383,136904701681848),(1384,68723436593188),(1389,572024229798355023),(1390,115461875736729),(1391,572025879736934494),(1393,118210654806169),(1395,127005942497415),(1396,495452589698654246),(1401,4685981958109867147281),(1402,12349390911),(1403,828732158008680542),(1407,56631627399206),(1408,463926292795432998),(1410,8892371098750474584199),(1414,69827377872958),(1423,1324114921604702281),(1427,136905372278937),(1429,633901773896658357116427010258),(1431,76473081297118850762317849),(1435,508960090381426713),(1436,12683968544),(1439,1153061709319749822),(1441,4685972948162437439538),(1443,16846086342),(1446,69825498669088),(1450,7674777890300112208007),(1451,1148557009912176828),(1452,139102315454665),(1453,120960373399685),(1454,1117015317564457080),(1455,1139547059596632184),(1457,572019281996062790),(1463,572025879736918076),(1464,9150485859658302169097),(1467,8389361723),(1469,1135030266366763212),(1470,69827176046639),(1472,103366241058964),(1474,37480722203630075017445425),(1476,3557064724),(1483,68725651120160),(1487,59380540940324),(1495,1148557008368713915),(1496,8523595835),(1498,56631627014151),(1499,120960709066900),(1501,4685981958111276752969),(1504,69827377455136),(1505,108312969494662),(1510,131955824771184),(1512,125908712800453),(1513,14430027871),(1514,968382778046119968),(1518,1135030266031128724),(1520,1085493418707771593),(1522,9408924972660920434854),(1525,981902380337037398),(1526,4649056922773817245740),(1528,2576128491365168170659189658861612),(1529,1117010918779699320),(1532,1139547059999326328),(1534,999917322159054886),(1535,9150670547930928717944),(1537,1117003217701371920),(1538,138553499295951),(1541,8412697197792869286036),(1542,77380661366798129219485894),(1543,122408425186410819356295234),(1544,119688342092277903713206338),(1545,436900846203641888),(1549,68725986951193),(1552,68726725271643),(1553,121504558719084),(1556,486444291670548557),(1558,68727060406304),(1564,77078319244940828349309135),(1567,139104932995256),(1568,140204444623080),(1571,436892599463739424),(1576,563005485335814217),(1578,55528894341140),(1581,56631426162767),(1584,14462814868921438027822),(1585,572013783632502857),(1589,68725987065881),(1591,633902378359568160582387876014),(1592,139104932864184),(1593,140204444491960),(1594,4686036006804967432240),(1599,15089828501747556081668),(1601,563012082607030325),(1603,1035946125889699974),(1604,126458267238547),(1605,101165338599559),(1607,68915560935102388437680260),(1609,463922444504735782),(1613,572025879736918108),(1614,9187550532977523703905),(1617,1121526065091354820),(1619,9408979025201559150754),(1620,9445818464107209556049),(1621,8892375602350102462660),(1623,563012082741321796),(1624,14765711556),(1625,125908847050953),(1627,77380144848956865694474416),(1629,563003285842878496),(1630,4612194978516762697760),(1631,1126026915805282482),(1632,14765670533),(1633,53332488618009),(1634,53329870921750),(1635,53327991848980),(1637,6510329948),(1641,1013431976714698897),(1644,15053034108739421585474),(1645,1085494518957596873),(1648,5839020054),(1652,9445881516150522241214),(1653,97867675377696),(1654,1148550411231821977),(1656,391853304252145685),(1657,70126147096801536703266948),(1659,125908175888532),(1660,9150490364358582894712),(1661,67627347927078),(1662,1153061708514320574),(1663,1062977070777835684),(1665,14430126287),(1667,140204444623049),(1669,1148557009912316094),(1670,140754200355017),(1671,14094540948),(1672,68723033915428),(1673,140754200436937),(1675,1843415),(1676,140754200436967),(1677,140754200355045),(1678,140204444549345),(1680,136905372795105),(1686,139102650998985),(1689,3556974614),(1690,8560329692229227577479),(1692,4161241113),(1695,125908846977172),(1696,1031445274437263513),(1700,125907571474579),(1703,87971199090697),(1704,9408924972660920205478),(1705,3556974600),(1707,65894242622850078675615876),(1708,140754468610253),(1711,62129789542417),(1713,14899962071),(1714,71335183677961894102401192),(1716,945863680397541408),(1719,6510067772),(1720,12818587708),(1721,64987400661665223802036359),(1723,17114218662),(1724,120960708944025),(1725,125908847091913),(1727,101165338525829),(1728,125907571515539),(1730,12349390995),(1731,8892375602350102446216),(1735,140204713124024),(1737,123707407409300),(1738,1324114921872998406),(1740,4612235519709502054470),(1743,1013429776953188487),(1745,77380587633858430155210914),(1748,8892371067959182630999),(1750,121504558719036),(1751,8389402718),(1752,1139548152262303761),(1755,4686036006804967399511),(1759,16712007849),(1760,139104932864153),(1764,40135731388433),(1765,139103322169492),(1767,262470492037476336092465086468),(1769,53330475188249),(1771,1126026365982359730),(1772,17181909173),(1773,463918595274121235),(1775,495452590436966473),(1776,495452590638293065),(1778,66496380738436621734060102),(1781,9445818456959444811977),(1784,12148064409),(1786,311992929976338370547801489474),(1788,463918595878494230),(1790,53332488618001),(1791,68726725287996),(1792,563012082741321764),(1795,1148557009912447198),(1796,62127776063527),(1798,68727664771117),(1802,2576128491667288936085707345477676),(1805,53332622811168),(1808,139104932995241),(1814,16711999657),(1815,1071984270166655142),(1819,8892402627796626940069),(1820,3910970977696532979718),(1821,144296506903556983148246651605430898327556),(1822,1008926177124515936),(1823,262470492037476332790507159556),(1824,14899929235),(1825,53331481927712),(1826,1153060608667254963),(1829,572004986935435337),(1830,12685050031),(1834,119687567288493311217205314),(1836,136900741767330),(1837,9408965508355497230498),(1839,990906280721301637),(1841,572025879736934462),(1844,1062976521022226633),(1845,963883583378350217),(1848,891803995416363143),(1852,495452589698654259),(1853,896286152419237989),(1854,9335137994714801275044),(1858,101165338615944),(1859,140204713058526),(1860,66800826311576018872311944),(1864,1008875592206417944),(1865,12148048025),(1866,12349513894),(1867,68723637919792),(1869,139103322169540),(1871,139103322169477),(1873,626467786025566774630070681732),(1875,6241632277),(1876,108099036849946628),(1879,9408924972660920434886),(1880,4685936917166730846270),(1881,53330475089945),(1888,140754602934456),(1890,1324114921872998423),(1891,68726725247029),(1892,67623992074276),(1894,563000534983155748),(1901,594283460661206683534526627986),(1904,12819202210),(1905,1324114922074324998),(1907,131398552559686),(1910,14905541230839514701856),(1930,490925348289396781),(1931,14905541237437054664757),(1934,828722811488485439),(1935,69827176136751),(1946,1117016417612955768),(1948,1148554259388268664),(1953,1677901844),(1954,40133852315665),(1956,1085493418036633764),(1958,70126184003803232857030790),(1960,77077839584549018143350918),(1961,77078245453459833969164448),(1965,136904567095465),(1972,262474421489161483201370275844),(1977,10773348928149528936452),(1982,8892375605646690926754),(1985,495452589698260999),(1989,1153061709319626942),(1990,131404391710895),(1996,222108462850094),(2002,77380661434356521609183406),(2005,1153045214430617801),(2006,136899936329864),(2008,1148540514352070824),(2009,314468809833471633322033012780),(2010,572010484292018208),(2015,1148545463832322223),(2019,12349513876),(2020,1139547610426384585),(2025,328780366661976081),(2026,40133852299281),(2027,16845881510),(2029,1148554809681158351),(2030,77379554490089513927573649),(2032,139104932995303),(2033,1842034377115516977),(2036,77380587588826833874542796),(2037,15235268792),(2041,124809201172684),(2042,14905541230839514759200),(2045,97868078956706),(2050,53327991832584),(2052,262473816140686350512724017158),(2053,314468810239245947101448929286),(2054,684626314707345432),(2055,14905541226988136923168),(2059,1148557009844371552),(2060,139104932921569),(2061,1044961022799741061),(2063,139103053660328),(2073,15503655084),(2074,999912929481719953),(2076,127008962584740),(2081,38085332759437676372172844),(2083,454896551270187013),(2085,9335183041156771029112)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2617403 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a1c10c8d77109d 0xec00e883f0056 0x11bc2b783808077 0x212c00e883f0056) (w 0x33c15f4055800e 0xc7437f82a30e42 0x15427384ef109e 0x15bc41e86870cfe)) (q (w 0x1c425802b08de 0xec012801d107e 0x762748198800f 0x130a012c1550331) (w 0x138c5f5402b8792 0xf64509403b896e 0x1a60af87ba80ab 0x1be4b082450f31))) (q (q (w 0x358a050c7910f51 0x13744a640ad8a1a 0xea2067c0eb015f 0x446f40ff86f6) (w 0x16402883aa82a7 0x646102828482df 0x22520e3c2f90376 0x444841e18002)) (q (w 0x11c44d5848283db 0x86642b8832840b 0x1cd426282050119 0x5e4005800705de) (w 0x346c32685470ac6 0x151c64e86210432 0xfbc65142058b26 0x151c80d89e306ba)))) (q (q (q (w 0x8863d482198b26 0x12fa116c2050431 0x15c00b8147016e 0x8b44ec87a9152a) (w 0x1bc4377800b0b06 0x164c2a38c9d0dd6 0x81468d871d1fb6 0x276411042058a36)) (q (w 0x160c3f442218a8e 0x93e3028d64845b 0x208a12dc40f08bd 0x406c3d4428390ae) (w 0x359435f86c913b2 0x11bc1f6863503ce 0x2c42b868d0b0a 0xa0a143c5470b26))) (q (q (w 0xa0e005820500c2 0x160c1418927050d 0x8142c98547193a 0x32fa102c2051fc2) (w 0x16145e1827308ee 0x65a141c5930a8e 0x328c13e82170ec6 0x62c38e42878016)) (q (w 0x2b3c14e8bd108ea 0x1b0c2c482871a36 0x151c2c985870706 0x2d1c3758aa88317) (w 0x158c6b2828303ce 0x346c00585930a8e 0xa663a68e3c8507 0x93c11c81e71551))))) (q (q (q (q (w 0xfac14c87131a3a 0x62c68d85c90506 0x2c2c98547050e 0x2a54110418b840a) (w 0x79c0f58aa90176 0x151c389824f0177 0x8e668d800b0b26 0xa0e44880610e39)) (q (w 0x359211cc3eb0471 0xa0c38982390176 0x164c2c18d1b0a8e 0x19cc4ef40bb8016) (w 0x2ec38688248473 0x8640cb40bb9a36 0x9f40058ca3042e 0x18438988908433))) (q (q (w 0x7ac356822084fb 0xe2c1df83c9049e 0xd4c2c9800b0a8e 0x161c36181b70432) (w 0x9f410c80bb0b12 0x164c2a385831a36 0x127c45740bb8016 0x8140c580ba83d7)) (q (w 0x2ec2bc88248177 0x164205dc857040a 0x303c776418b98fe 0x8662628b36840b) (w 0x10ca110c3e704b5 0x308c39b424f81d6 0xabc2eb8a1f191e 0x96e0d987eb04d6)))) (q (q (q (w 0x9ac12d8ae705b5 0xabc6ec8693049e 0x4022127ce2d0176 0x2dbc41a425b8082) (w 0x1f3c15a8c7304fb 0x38b4127800705de 0x14c0e180a2849f 0x38c3c681b715ce)) (q (w 0x5846c981e7159a 0xad463983692066 0x2ec12787dd0176 0x70e11c82808147) (w 0x175c0d986191069 0x6ce71680bb104e 0x41c11ccd171045 0x20744158a83048a))) (q (q (w 0x9f2083c2fb01b6 0x41c410859f1a3a 0x38b405d882705f6 0x28e0d980070146) (w 0x127c7e4809d0471 0x20bc71680bb0146 0x9cc56540a39c5a 0x38b441741078142)) (q (w 0x8e624d8e3a8367 0x8e407880d50205 0x175c31f843102b6 0x1dfa081cc83098e) (w 0x35407e87af0156 0x56c0c581048157 0x40c05585d70c7e 0x20cc6418cbd098e)))))) (q (q (q (q (q (w 0x2084411815b165e 0x20ac40e88270f9e 0xad40d98e2d0176 0x281a055c2af000e) (w 0x3154133832b2086 0x1b6406d82ef0502 0x2cbc4198d0d0e3a 0x209c3e7882302b6)) (q (w 0x28c71680bb1056 0xabc00382b50366 0x1cc42c840ab8156 0xad471687ce8207) (w 0xc2c3e1878a8473 0xb5480f832b1982 0xbb42528d030f22 0x11bc15780071c5a))) (q (q (w 0x2ae11c80ab02b6 0x209c11cc3871065 0x2ec71681b30156 0x5cc0db89808157) (w 0x11dc08340a18142 0x138c00740a18142 0x2842378cc11a06 0x145c38e40a18d26)) (q (w 0x1d3405086911326 0x28605581b30146 0x209c558809d0471 0x2ec05580a11046) (w 0x28c41281b31c5a 0x55c50340a19c5a 0x348471688248147 0x282055c0a10b32)))) (q (q (q (w 0xd8c1a440bb9a32 0x36ba0abc72b020f 0x208c055899309ce 0x1c442cc85331c5a) (w 0x36a40d9c0a10176 0x1c4441980ab0142 0x36ba11cc0a10176 0x2ac0d9824f89de)) (q (w 0x36fc41a40ab8472 0x28405d870b0b32 0x13040cc40a18156 0x2ee137881e8157) (w 0x1ba0ccc2ef1419 0x1af45bb85d70bba 0x320c3ee406f8492 0x288c2e989e88367))) (q (q (w 0x57c08942398bae 0x9f6075800684df 0x112c21f8d9f046d 0xa0e0078d56846f) (w 0xc5a143c2f51065 0x1cdc4094299843e 0x26a14dcb5b01da 0x26e05c80b5041e)) (q (w 0x2d600c801508c5 0x1a6456482e91935 0xa0e00a8282841f 0x2d5c36984b70169) (w 0x2d214ec6a30e0a 0x28a161c4db09c6 0x112c05a40a38496 0xbe478a86b88593))))) (q (q (q (q (w 0xae615c800685ab 0xb5e02682231c71 0x28da16dc2b318e1 0x223c05088830cbe) (w 0x127c34a8889060e 0x2202172c2b318e2 0xbbc34c88571592 0x1a5444482e5000e)) (q (w 0x223c1598c71093e 0xe92172c61d060e 0xbbc4d042e98e26 0xc1e239823685e3) (w 0x11341a881cf1e91 0x176c0be8b9e839f 0x209468e88348623 0x3d34004873a862f))) (q (q (w 0x28424288070576 0xc666c083530b56 0x115c3d887e3105d 0xb3c241435d88b2) (w 0xeda167c6a509b6 0x264c4cd43798a1a 0x1ab21c0c52509ce 0x4041c742d385a6)) (q (w 0xe1e1e18fe88203 0xae05084fd0055 0x27221c3c4db070d 0xe4e28988f3082a) (w 0x285c1f1837f0ff9 0xd3c2378bdd0902 0xed64958834874b 0x3ec21f3c4d11065)))) (q (q (q (w 0x146481a43ed8a32 0xfe633f848487e7 0xa4a204c50b1069 0x109629f85410a0e) (w 0xa4c1db84fd0a75 0x109612e8425088a 0x156c65983070a71 0x10a61bb8d72860f)) (q (w 0x3e6211dc4190475 0x8266b7832f0412 0x7c407d82530245 0x6e408d801f15fe) (w 0x8340a38f99033e 0x1dc4104830b061e 0x2d343ac877d0efe 0x20ac40e815b1c86))) (q (q (w 0xfdc1e4868b01f2 0xe0c1c284171052 0x11bc28a84a106c2 0x46e2fc81fe81f7) (w 0x259400382ed079d 0x2074241812381a2 0x122c262815b0fde 0x14aa0a3c46f0712)) (q (w 0x20c40a3882309a2 0x36c1e741478142 0x155c41341b985da 0x2c1a28b8503fa) (w 0x2edc2758c0f03fe 0x20cc3fa901f106a 0x20741988dd30156 0xcbe0ad87ef1056))))))) (q (q (q (q (q (q (w 0xd145e182530739 0x407c41a8bb71822 0xb7c1438b810fea 0xd843f7882b103a) (w 0x109c59b882f0a4a 0x51c29483890706 0x1c091832f02b6 0x122c1c183890372)) (q (w 0x20bc29287ef103a 0x14a420f8427166e 0x14aa091c15b028e 0x20740918823003a) (w 0x51c294841f0a4a 0x76050883102b6 0x20242b680f506f1 0x1b8410441238fde))) (q (q (w 0x51e721877d123a 0x56c23783971ad1 0x94e1a2852b1046 0x94c08580d114fd) (w 0x56c2958823068a 0x1d4c11f816a84a7 0x20d42758c0f028e 0x311c0318a270fea)) (q (w 0x1c129839d0732 0x20ac40e8e430372 0x74414815b0fde 0x14ac411883306c2) (w 0x83407d81c0828f 0x48c10488350616 0x20ac40e84c90efa 0x1a2c1c8836101f2)))) (q (q (q (w 0x208c419801d1052 0x26d44178e1b0a56 0x149c20f8525098a 0xd320a3c15b028e) (w 0x1d643988771176a 0x5ae29284c7077a 0x30843cd8bb506e1 0x75c4b087610e52)) (q (w 0x5ac28e8b77172e 0x10c420f8029017e 0xe7c0858109078a 0x2fe0ad823f073a) (w 0x179a0b5c4d1028d 0x1d44610879b1dc6 0x107c21389610ec2 0x14a45bb8b9703ae))) (q (q (w 0x56c11f816b166e 0x20a40a380bf00c6 0x20744158361003a 0x9200ec1471b5e) (w 0x108c0ad8cbb103a 0xbbc76489de817f 0xd146a783a0828f 0x58429c8489083a)) (q (w 0x38520b5cd3f1042 0xf740a88bc10276 0x4ec0838bf08373 0xf740dc8bb102a2) (w 0xbbc4ef8f1f1342 0x12ac2be8699000e 0xedc41087b1106a 0x114422b845d0e1e))))) (q (q (q (q (w 0x20ac40e85390a76 0x58411788330526 0xb540034107904a 0x19e423383491232) (w 0x75e34c8e4b07fe 0x1d744de874f163d 0x20ac40e84cb041b 0x58411788330c72)) (q (w 0x75c30c423f87a2 0x383447486a083af 0x83411f84691342 0x18e4415881d03ae) (w 0xc3418783d10d32 0x8bc4198ac111de 0x96c41341d782c2 0x1c10380d1142e))) (q (q (w 0x33c0578081050e 0x23bc18781d71042 0x142c27f8835076e 0x20ac40e810709ce) (w 0x58411788330526 0x151c7344081904a 0x33e2ea85d7104e 0x1c6430580a11051)) (q (w 0x1682083c835105e 0xc7467e87010526 0x58421241d78a16 0x3d243568dd6840f) (w 0xaa40e581c103e2 0xa14140817904ca 0x28454d832b0616 0x24ac17783c3077e)))) (q (q (q (w 0x11bc68780d11066 0x3ac60541c182aa 0x16941e183bf08de 0x1f3a075c2bb0b62) (w 0x70400380eb14da 0x148c41040eb9066 0xe9427384d102aa 0x20bc1e1851b1326)) (q (w 0x20820e0c83301d6 0x29320e5c15b1436 0x72c1a78cb1098a 0x11bc68782f501a2) (w 0xcac1858a368397 0x56c0e58007041b 0x20bc17a81c10f9e 0x832075c83301d6))) (q (q (w 0x70600382f502aa 0x134452641cb9066 0x2a1441a420d85de 0x125c117c4d114c2) (w 0x83452b87cf01a2 0x20cc0e581551046 0x8344aa40eb81d6 0xeda0e5c0d11066)) (q (w 0x11bc4c98d030a1e 0x1a129c0eb047f 0x29540e0425b946e 0x20cc0e587cf05ea) (w 0x1e60af80788383 0x72e67e8511076d 0x20d215dc515076d 0x146c5bd42d594c2)))))) (q (q (q (q (q (w 0x1574647432f81d6 0x122414d88130d26 0x1c15784830d0e 0x31fc06e83228537) (w 0x131c2668961077a 0xe04500830d061e 0x20ac40e8519106a 0x56c52e815b07ee)) (q (w 0x8941918180869b 0x20ba0c0c32b0662 0x1a1c117437180de 0x208c241834d0f9e) (w 0x120c23883b702aa 0x3ac419832f0536 0x1bea117c2530382 0x266c312870b0db6))) (q (q (w 0x35c437f429b8a4a 0xedc16a86a90e16 0xa6e41788230536 0x209c47483391041) (w 0x36c2eb86710f9e 0x20a45268ec70d76 0xa1c14d88230142 0x3ac11783e702aa)) (q (w 0x395216ac83304a6 0x175c2ee81830e96 0x29347668ec701be 0x20ac40e8c2d05aa) (w 0x554143829b1046 0x3ac129822f07ce 0x10dc26c42d59066 0x1a2c490826f0f62)))) (q (q (q (w 0x1f3c05f8528865f 0xa1c14d82d5065e 0x208c11783e702aa 0x20cc07581c104a6) (w 0x58c7ea87b0817f 0x1c5c2a08d131042 0x184c5be864681d7 0x8be00088d48383)) (q (w 0xa6e0a680db0645 0xcc44ef81fd1d91 0x77216ac2eb0276 0x1a146c1d9051a) (w 0x23b40034185830a 0xabe1578006865f 0x3ba14bc297000d 0x39400340ef84ea))) (q (q (w 0x3b6076800681cb 0x1a155c2ab000d 0x9d4181426b84d6 0x6360c680068607) (w 0xafa0cac195000d 0x9d40cb42bf84ea 0x66e13a819a832f 0x1a182c2750609)) (q (w 0x28cc00343018602 0xd367e380068673 0x1a1bcca77000d 0x2b8c003438195ba) (w 0xe164e880068707 0x1a1cbc90b000d 0x3504003439d994e 0xf0e13a8cf2874b))))) (q (q (q (q (w 0x1a1e2c9eb000d 0x98c00343e79af2 0x10664b2800684c7 0x1a211c2751c99) (w 0x9d475144279be2 0xd5e1ab80068867 0xb3221cc275165d 0xa4400342cd84ea)) (q (w 0x21e13a80868523 0x1a0b4c169000d 0x9d403044459bb2 0x6760ce800680c3) (w 0x7ba005c00b000d 0x9d401a41ef84ea 0x5de13a8176806b 0x1a05bc275016d))) (q (q (w 0x9d42f5444b9d2a 0x1186749800688bf 0x1a070c0e1000d 0x9d439d40bb8176) (w 0x1e146800684eb 0x127a146cab50f55 0x17fc471446387ae 0x16bc418446388c6)) (q (w 0x103434189cd08cf 0x118c357835319ee 0xbd411c440d815e 0x118c20688bb11ba) (w 0xeac03887a888d7 0x1c647d841500fa 0x18c404c819b0531 0xc741fc870106aa)))) (q (q (q (w 0xb9400682610aaa 0xac05a85070722 0x1f63868445015e 0x20bc4148caf104d) (w 0x11cc0384099868a 0xc1403e8099090a 0x2d4283843f088a 0x28438682e50056)) (q (w 0x2bc206860108d6 0xae23186af0722 0x3802038c43f0591 0xbec526407d82fa) (w 0x22bc68b889e8133 0x17bc2d38560815f 0x6342b4419b86a2 0xad46c942618b5e))) (q (q (w 0x146c1b48891005a 0x9cc0b0828c8533 0x398c18582a3054e 0x227c450889b056a) (w 0x13e4389870d0e2e 0x227414c80a1112a 0x1eec0428a66851b 0xaf44ac887c8533)) (q (w 0x2c9c44e42c9913a 0xd44641889a86a3 0x134444e88571126 0xb22146c28d1122) (w 0x2254450860b1abe 0xaf46c7889b0142 0x2274146889f1c42 0xa3644e82bd0532)))))))) (q (q (q (q (q (q (q (w 0xd34135896301c1 0x208c44e82bd051a 0xa36366860481c3 0x208c13180e70229) (w 0x87401f40e784fa 0x14aa01fc1930ace 0x1314411883505e2 0xfc72d8d3f1062)) (q (w 0x104c090833f0d06 0xecc2d5841506f6 0x201c25783530756 0x3433f846f1b02) (w 0x5a414682968327 0x34fc01f8193032a 0xefc1bd8121067e 0x169c1d586830d0e))) (q (q (w 0x360400688070766 0x13b4055403f86a6 0x208c41282870a4a 0xe3c0b784268157) (w 0xecc2ca846f007e 0x3440383530756 0x52467541219b02 0x5bc343847b0222)) (q (w 0xecc2ca846f071e 0x3440383530756 0x4466c0803f0242 0x44401a85fd1ff5) (w 0xa0c1c7816f0242 0xecc1d58595007e 0x1a0c3438353095e 0x34403846f08e2)))) (q (q (q (w 0xf8c27240359b02 0x446205800e807f 0x3401a8237007d 0x2092090cd8108e2) (w 0x34fc0688833041a 0x3401a82370242 0xa0a090cd8108e2 0x24dc1d783e50816)) (q (w 0x11c434183530b5e 0xd46c0800d100e 0xf0c4f6811082d3 0x20c2088c683075e) (w 0x4442d5846f0436 0xd440383530242 0x5a46c08471001a 0x486000803e8223))) (q (q (w 0x20c4090896f01cd 0x4441d2827d0632 0x11bc01a823702d2 0xd66c0800d08e2) (w 0xf8c232821b1809 0x1f2421b8dfc81cf 0xb0c412820d11be 0x131407383ab06f6)) (q (w 0x367c5aa80b481cf 0x32cc1a9855b09ba 0xa546c087a900ea 0x110c5aa4111806a) (w 0xeac02b80328243 0x12dc25d87d28067 0xb0c0af8033007e 0x1d406880e70242))))) (q (q (q (q (w 0x39e2ca8d348067 0xeac16184b7007d 0x1d41bf8429094e 0x772019c0330243) (w 0x502058c1170162 0x12ec058810d821a 0x16402b8465096e 0xebc60283e3007e)) (q (w 0xcc2d78091095e 0x48403a8cf70702 0xa546c087a90222 0xce1a980351966) (w 0x16423282b10161 0x12bc1d78c0507c6 0x48403a85af0122 0xa546c087a90222))) (q (q (w 0x2461a980351966 0x12dc25d810d1915 0x102c02b8465016a 0x36043d4811119ee) (w 0xd465983e3052a 0xebc2d5883080af 0x1ea4019807500ae 0xd4c01a82951b02)) (q (w 0x34410640578122 0x22b416188e30123 0xecc1d585ab06f6 0x1d4088803300ae) (w 0xd4c1c08d810f52 0xd46598cf7052a 0xea403a833e8067 0x52408040578766)))) (q (q (q (w 0x2641b740b18a52 0x12ec26d837f0162 0x5407383af096e 0x3441c8854b00ea) (w 0xf8c20e84c519ee 0x169c02b84411966 0xcc0068d81052a 0x1d61a980350702)) (q (w 0xebc272808b0865 0x1d419f83cd0686 0x169c02b83e308ae 0xe0465982950066) (w 0xd4c0068d81006a 0x3fcc2f6808c8067 0x52c3f4403589ca 0x52c3ed40578f92))) (q (q (w 0x403429440758f7a 0x15c0198a57011b 0x136c03a805d0066 0x115c22d8441006a) (w 0xea402e841d07c6 0x169c0198353075e 0x5c465f4057898a 0x139423884b919ee)) (q (w 0x30141c790390822 0x146c02b848b0002 0x34b43f8803480eb 0x39e5f085a706a6) (w 0x1fa4080c14f133d 0x205c068809101ce 0x13142d3803306a6 0x4043ec40918a36)))))) (q (q (q (q (q (w 0xd4c03a80910ede 0x1d626285a70066 0x1cb2048c4df03d9 0xe3c81c810182f2) (w 0xcc45787db180a 0x43603a809100ae 0xcfa088c5350281 0x40e466d802f0032)) (q (w 0x14fa090c00d0a8e 0x17422b8111144a 0xcfc6a480c701a2 0xe3c20b83f1001a) (w 0x216c2ad84dd0242 0x33da090c057021a 0xd4c041802d08be 0x1fa406882e2805b))) (q (q (w 0xb419f81211a92 0x34048810d10b6 0x15c2d3803306a6 0x7340cb410d80ea) (w 0x13940808f488243 0x22bc4c98101896e 0x345c01987db01ce 0x40203ac075021a)) (q (w 0x65a080cd1701ce 0x341c34982cb039e 0x238a086cf490b4e 0xbc08687e70202) (w 0x139401f8f490766 0xdf40738993096e 0x169c01983531a2e 0x1f9a017c07500ae)))) (q (q (q (w 0x238c0bc80330e5a 0x484333403f80ea 0xe420a8f4d1c6e 0x17b45fc843917fe) (w 0xd4c01f87f10dae 0xcc3f380570b4e 0xe60178075113a 0x53408881990cd5)) (q (w 0x105467b833f018e 0xe9c0168417180a 0xfc41c788e30d06 0x40e473e89a91e9a) (w 0xd4c00687e70072 0x1d402b85a70066 0x1c5c689402d805e 0x17b438886628073))) (q (q (w 0xe9c20a8039180a 0xb40508f4d071e 0x169c1a98057005e 0x66c42d84e4805b) (w 0x1b5c13a868300ee 0x2405b817719ee 0x169c0198353005a 0x11cc80d80ee8013)) (q (w 0x2424084890d06 0x262d3803306a6 0xb600a844101fd 0xea424084570069) (w 0xcfc1e083c70682 0x240ce85a7001a 0x1134118402f86a6 0x1a0c1cb402d805a))))) (q (q (q (q (w 0xb4017403586ae 0x169c004803506a6 0xbe04687da805b 0xf2420e80b11049) (w 0x8c425d84c50ab6 0xd41e684a30a8e 0x12dc0ce800d0b4e 0x11c41a980090902)) (q (w 0x196c0034039805a 0x14c02c803904c2 0x3401a83cd0462 0xb42388cf7033a) (w 0x1e1a985a70012 0xbc08581490281 0xebc02e804f083a 0x3442ad8033000e))) (q (q (w 0x12ec25b84c519ee 0x8c422d84710902 0x3401a802d079a 0xd4c2d38009033a) (w 0xbc6618824800f 0x116c00389a9031a 0x12042628231083a 0xb42ad8471079a)) (q (w 0x34004819d006a 0x1e2d3803306a6 0x2623984710505 0x1f9a016c2ef0385) (w 0xd6019802f829a 0xcc3f3805d141e 0x33e459c80ba8073 0x300c041818d0496)))) (q (q (q (w 0xd400388dd1062 0x83447140398072 0x13e2778af6807f 0xd4c02c89810901) (w 0x15c20c848880af 0x273a02bc353001a 0xd4c130829107ca 0x119c1d68831000e)) (q (w 0x15e02b803906a6 0x98414883ef139d 0xd4c02b88310b5e 0x20c202bc039000e) (w 0xeca02bc0570556 0x22b42ad807108ce 0x1661a98039000e 0xcc3f38a5711c5))) (q (q (w 0x125203ac05900ae 0x13b4306836d1512 0x9dc0108102811b 0x42c0118b888043) (w 0xd402b87e701ba 0x119c1d740b18066 0xd4c6bd8bf906ee 0x15a01cc0750072)) (q (w 0x2ee01987e71a66 0x1494264808d0779 0x234443889d31caa 0x16401a800711ba) (w 0x1d402b8439118e 0x2c4078872918fe 0x227405d80f310e2 0xd601987e70072))))))) (q (q (q (q (q (q (w 0x55440e80ab1065 0xc0c1ce4039904a 0x79c0f884e316ae 0x20c4685858107da) (w 0xc743f786af0a56 0x134401c40579046 0xfb201cc51b1066 0x284685805701ea)) (q (w 0xc74357852b1062 0xa4c29b40579046 0x1c3c67e81cb08a2 0xe4412850b063a) (w 0x2afc2e1405980ae 0x20847c183671bb6 0x209c00583071052 0x134c564863d003e))) (q (q (w 0x1a7446782c7098a 0x58c1958bed16ee 0xcc412482450612 0x20ac07c814d057e) (w 0x345c411881d0fde 0x1e44d7407585ea 0x12c429c816b0912 0xd2c04f8293142e)) (q (w 0x20cc41787e30f62 0x142c18e8161028a 0x294c19740798f02 0x9141958bed058a) (w 0x53403a83310492 0x20ac17a80790f9e 0x142c41786d9063a 0x345c02c87811066)))) (q (q (q (w 0x6ec09d823c80b3 0x20ac143814d0d76 0xc3c34c86af103a 0x13d41438d39061a) (w 0xcaa03ac52b0d5e 0x16441a40798236 0xbd425a81f300f2 0x1a2c40e882b029a)) (q (w 0x14ac635882504f2 0x58419680808157 0x23bc4d0830b098a 0x81a058c8250a56) (w 0x209405888350e1e 0x2ac3e782f51b5e 0xeda055c8210a56 0x1a6c03740b184ba))) (q (q (w 0x20ac1438a830d76 0xdc2037c833103a 0x1aec41a869b19da 0xc2c14389a10652) (w 0x20ac192834b098a 0x14ac1fb8001103a 0x5942238d171046 0x2684443882e8177)) (q (w 0x14fc262828700de 0x1f3c0b18509064a 0xfdc00084470176 0x1be68b88230a56) (w 0x3eca05dc70f19d1 0x20d44d084d30996 0x20bc123830b0176 0x1f8c0a8811f0656))))) (q (q (q (q (w 0xfdc40e882b050e 0x345c411852b0002 0x2c2037c06f0f62 0x47400f40b18a62) (w 0x1d141238bc100be 0x1ec436380790662 0xc4c0b081630f9e 0x14ac40e882b0956)) (q (w 0x208c00082870c72 0x17ec423401f9a2e 0x1aec03c84cb0efa 0xedc1e8834f0d32) (w 0x14ac40e882b003e 0x4143806f0526 0x7e22b8d171046 0x146c0a680810f9d))) (q (q (w 0x7c68b882300de 0x11740dc87b0803f 0x58429c81bb1e3e 0x139c03a86bb0f9e) (w 0x1a64143801f0156 0x14ac000881d1056 0x1bc1498d171046 0x20a41b38374803f)) (q (w 0x11441db8009085e 0x20d40378293083a 0x7d468b8823003e 0x1c3c03782931042) (w 0xf6a02fc01f106a 0x7c41a805f0a16 0x120a00fc06f0526 0x1a2c02c405f8012)))) (q (q (q (w 0x139c56f882880eb 0x1c640dd8537019e 0x43458075106a 0x7c41782f50526) (w 0x345c411852b00de 0x345c411852b06ba 0xd8c0118e3e80eb 0x12041a283990742)) (q (w 0x9a43d884530012 0xa043f184d30996 0x9f40208a4d050a 0x20ac06882f5142e) (w 0x8e20e8293103a 0x10624483e100bd 0x8e41782930046 0x2d429880590e31))) (q (q (w 0x3f543d8845302c6 0x8c3e7804101a2 0x1bc14980010d16 0x1d4410852b003e) (w 0x1c62011cd171046 0x5942a085390a16 0x8c03782930d16 0x14ac3f187b10002)) (q (w 0x7c4178d171046 0x7cc7fa84088083 0x20ac2738279096a 0x1f3c669814d103a) (w 0xa1c3f187b10082 0x20bc03a88210046 0x40378293003e 0x7e68b88230a56)))))) (q (q (q (q (q (w 0x2094000848b0071 0x143c15d4023803e 0xa1c4d083b48073 0x7c41284d10d5e) (w 0x36ba020c0231046 0x1a6c294802507f6 0x407a02cc4d10d76 0xf3a02fc1231012)) (q (w 0xbb406d806f829e 0x2084011881d00eb 0x2f4a03cc01f104a 0x17c41789b5003a) (w 0x10441980231046 0x7c412814f1042 0x7427384a080bf 0x49a040c14f136a))) (q (q (w 0x42425087af09ce 0x53c40e882b003a 0x3dc02583a28157 0x36406980ab01fa) (w 0x11bc07d901f01a2 0x17c41a80231046 0x207400f88251042 0x7e2025c0411066)) (q (w 0x1b540ff86a703f6 0x6c441483850412 0x1df43c58e71036e 0x2f420f8395012a) (w 0x3dc29384550be6 0x28d403184e70072 0x1284663805d00ce 0x407c025810b1c86)))) (q (q (q (w 0x20bc00e80fb169a 0x1e402f88350102 0x20743f7882b029e 0x20cc011882308de) (w 0x7c41288210082 0xf9c1f4823e803b 0x208c00e87cf0706 0x3ed40c0401d8046)) (q (w 0xbb40aa8b4d1322 0x34468780388097 0x20ac00e804b0946 0x8c411846f103a) (w 0x209441081551c86 0x8c41183b5003e 0x7e3f78400803b 0x208c00e80411066))) (q (q (w 0x2d8c414401d8046 0xc2c1ef40238142 0x391436786970dce 0x209c011882f0e22) (w 0xe342408bd107d6 0x145401c8835203e 0x11bc27385170a1e 0x20c40508a9b06c2)) (q (w 0x11bc251801f003a 0x94c68b8824803f 0x7e00e8831003e 0x113c27a830f05a1) (w 0x207454881f70dca 0x182c34c801f1046 0x7441880a11052 0x12041a2839a8047))))) (q (q (q (q (w 0x1f3c51a800906ce 0x58c20e84511042 0x14ec29b8deb02c2 0x208c0508829037e) (w 0x744188717003e 0x8c4178dad0073 0xab2011c6af050e 0xe429d882f02c6)) (q (w 0x20c401188350e1a 0x75c4174041803a 0xc5c3868163055a 0x7441888350a36) (w 0x20bc22382ac8097 0xa4c02584250a7e 0x8c41a870d0082 0x20d2011c01d1062))) (q (q (w 0x2084579840f1c0e 0x1c418487b1076e 0x14dc41781631ab2 0x137c17480390a76) (w 0x20a4011849f0e26 0x8e00e88310142 0x744188057017d 0xe60118825003e)) (q (w 0x17dc34685a50139 0x1df477640418e22 0x19c418588eb04b6 0x133c2648a910dd2) (w 0x104417860b1996 0x284414881d1056 0x55405f801f1046 0x266c025c01d1062)))) (q (q (q (w 0x20d40118825003e 0x12c41240238072 0x20d401184e72032 0x7441885ab124e) (w 0x15e02b88348073 0x8c273801f0096 0x11cc72f83408097 0xedc05b8b5907e2)) (q (w 0x7c05087ef1f56 0x7441887130046 0xabc1c3807109be 0x31c438983d71b82) (w 0x20c401c804b104a 0x15a01cc639003a 0x20c405088291776 0x208401184e7003a))) (q (q (w 0xe600f88230072 0x208c01c8041105d 0x7e00e8831003e 0xe600e84f91061) (w 0x2fc412850b0045 0x12e00f801d1062 0xa4c29780db01d5 0x2b7c41785090162)) (q (w 0x1f3c222804b106a 0x139c05088290072 0x2fc41288330046 0xe600e8831003e) (w 0x20d438b81071581 0x2fc41280390e1a 0x7c419802309ce 0x38e200ec01d1062))))))))) (q (q (q (q (q (q (q (q (w 0xb842c6401f809a 0x7047048cfa8047 0x88c67d40398c16 0x185c586404b96fa) (w 0x15e0ff8d6e809b 0x3f7202dc0a900b5 0x17cc334405f8a12 0x3e9421186d280f3)) (q (w 0xc3c70a40818d46 0x398c56f88b703ee 0x27634c8a0b0c16 0x2a63bf843d0abd) (w 0x140430a84f50805 0x33643b485e08157 0xbd419581bb0652 0x185c17986150b7a))) (q (q (w 0xc2c00188ef161a 0xbd416c40b18d32 0xc2c05887e10006 0x2c10787dc8163) (w 0x182c30982890fbe 0x2c44778b0d080a 0x2e18587e10006 0x2e005831d0fd5)) (q (w 0x2c62c48f510b15 0x7205ace210039 0x160205fc7050e46 0x342c14e80a10846) (w 0x31e3828f8b016a 0x1ffc18f84df1b45 0x33e35180c70e0a 0x13140678b371121)))) (q (q (q (w 0x1ffc063831f1b46 0x226c34580e10fb2 0x21f438286a3016a 0xae434840bf817e) (w 0x2fe00e8705017e 0x614063cee104b5 0x33e00e87ff0672 0x1ffc0678301018d)) (q (w 0x16b45528892818f 0x182c0ea81df033e 0x95451680a1112a 0x1ffc52587bb1cb2) (w 0x1f6406d82df02b6 0x84c159868b01c2 0x2d444d87ff1cb2 0x31c05f88a1003a))) (q (q (w 0x34e16d8890819f 0x21f2067c01d019e 0x7206cc01d0c3a 0x176410240e790ae) (w 0x182c218806d0f06 0x56c07388930432 0x2fc4508855112e 0x28444a80b51136)) (q (w 0x3843ec80c7019e 0x7406980d90d16 0x2d621a894680db 0x7205fc1df0039) (w 0x3d6c00e40c7831a 0x1ce039801c819f 0x1b3a069c0a11911 0xcc4a240d99656))))) (q (q (q (q (w 0xb9400e40eb9146 0x3f617d8dfe81f7 0x5207fc1db0039 0x13ea080c4e309b6) (w 0xdfc2378d2d059e 0xa6c11281668207 0x41419880430656 0x41e06d82ed0216)) (q (w 0x1f6a084c4310269 0x72086c155029a 0x14f400e41118556 0x4762d4801c8237) (w 0xcf2090c59d0039 0x4b44314123801a 0x1ea400987ab0002 0x341e083cd078e))) (q (q (w 0x38843d441278f42 0x443187a90082 0xf1c1e683c10f42 0x13145ea4041801a) (w 0x1f540ad833f0902 0x1fdc0068341024e 0x1eac3d081231d36 0x16d400e40418082)) (q (w 0xbb40a683ce824f 0x1c622b8070825b 0x1e2209ac5cb03dd 0x58c02f413b877e) (w 0x5062e283ca80bf 0x1e62064c0cb0191 0xcd46e740cb8b8a 0x12e113804a8297)))) (q (q (q (w 0x2aa0b4c6991e3d 0x17742e140ab86da 0x5be15e801c82d7 0x720b8c5b30039) (w 0x95c00e417784aa 0x61e0c3801c830b 0x720c6c5ad0039 0x165c00e41938b6e)) (q (w 0x65e2d7801c832b 0x720ccc5a30039 0x96400e419b8566 0x6c6128801c833b) (w 0x72042c0850039 0x22c00e40898112 0x1fe03f801c8117 0x7203dc07b0039))) (q (q (w 0xac400e407780ee 0x6e60e4801c836f 0x720d2c1a50039 0x62400e41ad835a) (w 0x63e0c7801c8313 0x72041c0830039 0x6ac00e41bd837a 0x6fe0ea801c8357)) (q (w 0x720e0c1dd0039 0x297c3d3401d83b2 0x72e06385648393 0xeba0e6c1ad0b15) (w 0x15920e7c08b024e 0x17540a341d5823a 0x5c40de869283af 0x920dec7a910e6)))))) (q (q (q (q (q (w 0x56c29284ed09d2 0x1fdc02084d10666 0x48c0e787a8804b 0x69c3d541d9867e) (w 0x1e4c2b585e9036e 0x5e40eb41a783b2 0x1ea408e81d50ac2 0x75602083430246)) (q (w 0x1ea40d38eaf0f6d 0x1eaa0ebc33f0686 0x1e9c0db8a510bd2 0xe4402087b7034e) (w 0x7220d3c1d50f1a 0x1ea40d3812103ae 0x69e02081d50f1a 0x5443d385010301))) (q (q (w 0x132c00d89350742 0x21413285e30a9e 0xa040168a4d00ba 0x364c0688915050a) (w 0x6dc17d87850666 0x1e4c0d387f70082 0x16ec091833f039e 0x6e0ea878d0f52)) (q (w 0x9f430183410909 0x6e07c81230036 0x2f920c0c11d0395 0x12220d3c1ad0242) (w 0x48c02080ef091e 0xde20e4c01b0faa 0x72e3d481c902e2 0xb4c15081bd0671)))) (q (q (q (w 0xd041e686890dda 0xabc0e5870b03d2 0x1abc1a187a904d6 0x6f60e488730082) (w 0x4440e681e9067d 0x72402086af0686 0x1e920e5c7a90242 0x1e5c17f8469101a)) (q (w 0x3d120e6cddb06ce 0x318c21e83bd18fe 0xe7c62d81cd0afe 0x314413d86d10222) (w 0x5cc3c2833306ce 0x72c3db85450392 0x1eac020801b0faa 0x32ac01241738026))) (q (q (w 0x49c08881e9067e 0x48c3d481730f26 0x6c3ea80410d5e 0x1e3400987ab0392) (w 0x48c1a181c90302 0x48400e40138f52 0x62400e4025835a 0x5ce0db82a48247)) (q (w 0x36c176843b020d 0x27640d58012820f 0x6060cd8feb054e 0x23540e5c14d020d) (w 0x6c40fc41cd90ea 0x49c1d841b1830a 0x361400941cf8116 0x6dc03f80730372))))) (q (q (q (q (w 0x1f1c5b88a8c8373 0x2ab46fc41d59116 0x43f441d786ce 0xa04013818283b3) (w 0x1d5c173826715a2 0x1fc6bf40278e92 0x2a6c68181a28307 0x6342c141a388de)) (q (w 0x7760c9869283b7 0x2b240688a7504f9 0x6ac0e041df8472 0x45419881af0482) (w 0x2fa0f4c1b70116 0x63c52141ef833a 0xe320c7c1950a8e 0x7c61df8d0f016e))) (q (q (w 0x64e0c9819b0d25 0x8d4273819f17f9 0x4620f9c60b15ee 0x6ac15b4119835e) (w 0x322c0af811883eb 0x81e73d8a9a8233 0x11bc64380531535 0x6e42c140538142)) (q (w 0x46453987bc8413 0x6ac15382ed0616 0x45c0d7827d0292 0x22ac104816f022a) (w 0x6ba08cc58302e2 0x826089811700e6 0xa9c15282330381 0x83e0d281f8841b)))) (q (q (q (w 0x272c18a8271054e 0x9cc0d581bc8427 0x1bca10cc9351262 0x7a210dc60b1e3a) (w 0x49c104814905ea 0x6dc0f688af10fe 0x826063846083d3 0x228c0658201140e)) (q (w 0x6c465440cb90b2 0x2aac02282c1073e 0x37844548ee30c12 0x1161b386991602) (w 0x11405481510195 0x200417a81bb0baa 0xef43aa86d90e36 0xd9c1ac80ab18c6))) (q (q (w 0x216404e88ab03d2 0x22b40f688af114e 0x702022c48b0232 0x31c1e240a983ea) (w 0x216457a8288818f 0x32e45281ad036e 0x11445281ad084d 0x7b445780450196)) (q (w 0x11608c88ad0916 0x32e02280f91d21 0x5460d681210381 0x47405f81890425) (w 0x5444528aa51146 0x90c45587bd010a 0x9041138223048a 0x43a0a8c1b71002))))))) (q (q (q (q (q (q (w 0x9cc2e7801300fe 0xa9c49a81ab04ca 0x281c19481490616 0x32c17781b702a2) (w 0x22b424581ed115e 0x32e02288b10232 0x1632075caa501d5 0x1014630410f85ce)) (q (w 0x3ac58088e9004e 0x22bc0658045114e 0x464456848b03da 0x5440d388a482a3) (w 0x22c431c868504d6 0x31c45141a7808a 0x22940d78b0102a2 0x69c15281ad0356))) (q (q (w 0x6dc10981fb0c72 0x31e40080451162 0x48430f81ad1c5d 0x11449888b082a3) (w 0x67c55680c6834f 0x5444528367034e 0x31e0db80451162 0x67c0d681d71149)) (q (w 0x22c09380a882a3 0x2a60db80c710fe 0x22b40f6811f115d 0x9043de848b0232) (w 0x3a5a054c0a9033a 0x51c2ef8ad117da 0x6b40ca8a92818f 0x377c1b088a5023f)))) (q (q (q (w 0x22bc019887f02d6 0x122c08c88ad03da 0x31c05488ab0c7a 0x19dc2ef87610eee) (w 0x229c688814715a2 0x2a445580cb008a 0x22b424581ed115e 0x19bc35c40c78232)) (q (w 0xd9c0758ec50c7a 0x67c43f88a502a2 0x2fc0df8197032a 0x22b40f688af036e) (w 0x214120848b0232 0x2a4455824b0f7a 0x229c0fe80270e9e 0x7b445782ef0196))) (q (q (w 0x5e408c88ad0916 0x1bfa013c8a3018e 0x79c34081ad18de 0x6dc10982a3054e) (w 0x20040138e970616 0x1c8445780451162 0x122c45681ed0152 0x77c45182090232)) (q (w 0x7b445780a91156 0xbd408c88ad0916 0x22b424581ed115e 0x10ac45840278232) (w 0x30fc45586af0436 0x22940ee887f06ce 0x83407f40458142 0x31e0d580770153))))) (q (q (q (q (w 0x132065c07b03dd 0x66c022404d861e 0x2b042e685f4808b 0x151455586e5122e) (w 0x5f42a940eb8d32 0x61433640ff8bca 0x4a08cc11d0be2 0x3e00c8015001e)) (q (w 0x90405c82210165 0x56304841b0c8e 0x66039807f0391 0x1ce1088217017d) (w 0x2ce0db81b9022d 0x112a05cc2730031 0x22420a3c1110356 0x3f8c1de4151804e))) (q (q (w 0x69e0db811682fb 0x2ba20d7c1cd0fd1 0x5ec5f641b9833e 0x3b9a0bdc10f0502) (w 0x5443ed41bf86c2 0x30340d889fe8383 0x187c28586ab124a 0x726387842f0242)) (q (w 0x79c18d8f8d1cb5 0x77e0db81a283af 0x101a0f4c86d020d 0x22c0d484a51d0a) (w 0x1620f6c46f036e 0x5647e9405985ea 0xc0aa805882b3 0x6e074801a80b3)))) (q (q (q (w 0x6dc0ef81ad054d 0x49c04582fc83eb 0x83660789b48413 0xa9c0fd8271041d) (w 0x2f4009420f8546 0x222c53287c6817b 0xc2c3e180128423 0x8441958455012a)) (q (w 0x69e09e81a6812b 0x38c00c84a303ea 0x17cc04a41f588de 0x17a42738b5d035a) (w 0x7d405b80ef1c82 0x5541768cc10906 0x40c5f9409588de 0x3404a8d2d16ba))) (q (q (w 0x99c0be8330812b 0x11bc49488e48207 0x846270888a82fb 0x34b41c384fb17e5) (w 0x1b6438f8211006a 0x146c04a88dd02fa 0x6f204ac00d08de 0x84623780e30f22)) (q (w 0x32204ac4c50129 0x35ec064c00f0a92 0x3bc2f48d031a5a 0x77a10dc46f016e) (w 0x77400c8117027a 0x330410d816f01c6 0x284237899312ce 0x158a04ac4c5012a)))))) (q (q (q (q (q (w 0x134447141dd832a 0x1a42110c095043b 0x89e38e82258336 0x2544c9851b0a2e) (w 0x83c0ff40958442 0x882107c00d0616 0x218a04ac0950236 0x3a08dc26d0276)) (q (w 0x32209dc44708a6 0x17a46818d7b069e 0x259c66080b701de 0x2de050846f1962) (w 0x81c45240c9898a 0x22ac0ed88a30142 0x3be0b7869302e2 0x345c077892b1161))) (q (q (w 0x22b2064c0950192 0x25606480951a2e 0x4ca064c1090fb9 0x25424580f70186) (w 0x42c021806710e2 0x36c176815b1e86 0x30e44588ad0fce 0x2d7c4c98a6b11c5)) (q (w 0x1f9c061815b01df 0x340fc40c3915a 0x4ce0068ee08213 0x8520b7c00d1ef9) (w 0x3425e41db801a 0x856006844883f3 0x10020e8c00d03a1 0x340d84221801a)))) (q (q (q (w 0x84e00682128363 0x75a0e4c00d0391 0x340f641d7801a 0x30e68b80c2801b) (w 0x8420dec1f90379 0xb0a0f6cc0b1982 0x6206cc0d90726 0x3a42ac41f981c6)) (q (w 0x7cc0db80c28423 0x7ce46e817d118e 0x8ce1c481830025 0x8cc254823b0b1d) (w 0xa9c15289810d0a 0x30c0db81ad1b0a 0x2fe40f641f383e6 0x8440de41ed88de))) (q (q (w 0x46e23787910236 0x11bc08081f50905 0x297c47141018186 0x17a42378d030202) (w 0x7b2080c8ad02fa 0x46c54d874d0826 0x30c08081f31326 0x238c04a82f08187)) (q (w 0x3bc68b817d0186 0x30e68b88ad02aa 0x2cda077c18d0d19 0x122c03a4101812a) (w 0xb0a03ac10110da 0x30c23780b71a06 0x1fa407780c8816f 0x1f943f580b70e3a))))) (q (q (q (q (w 0x30c05080750fbe 0x11bc06c40758a36 0x2de38280ef0d46 0x2f72064c0750186) (w 0x11bc1778a4d01a2 0x254064810111be 0x36603a80ad0a36 0x3442428d0317a1)) (q (w 0x2543f4846f0132 0x3640648075015a 0x1f9406487e90366 0x3a03ac09501b2) (w 0x81c440409983e2 0x284441819b019e 0x223c03a80c31112 0x320c44040ad80ea))) (q (q (w 0x2dc446888901ce 0x1d40618095015a 0x229410388b080eb 0x2840738d171146) (w 0x30c05b8d171156 0x320c45f40ad80ea 0x345c45240b785e2 0x7ac07380b68193)) (q (w 0x2dc17888e0816f 0x1d4056892b03d6 0x3a03ac0c3012a 0x69c4c9409589ba) (w 0x34c00c80a103be 0x1fb203ac0c300ea 0x64c03a40898112 0x345c3ed40758186)))) (q (q (q (w 0x1d346818098815b 0x30c050846f1536 0x68a04cc0c30326 0x14c15a8fad027a) (w 0x160a029c0a11326 0x1d404c80530b62 0x18410e40538186 0x182c0dc8a5880eb)) (q (w 0xf741ec85508133 0x30e1b68b62816f 0x33e30884f51581 0x13d4069c78f09a9) (w 0xd9c5dd83d5095a 0x2344438888b025e 0xbb480740d9913a 0x2dc3be80d302aa))) (q (q (w 0x30c2a28311089e 0x231c06c80351176 0x234443888e300c2 0x2de4728053113a) (w 0xbbc0a6810314a5 0x1a641ee89de81a7 0x36426580d281b3 0x2dc3f388d110e2)) (q (w 0x2dc06788dd11ca 0x14c44e88e511ba 0xbb448687e6816f 0xd9c30585710cee) (w 0x238c03088c71116 0x14c44e88dd11ca 0x22b426f83fc819f 0x1f1c4c384e709de)))))))) (q (q (q (q (q (q (w 0x21c43be81ff1496 0xd445d831111a2 0xbb4029889d11ca 0x239401a88bb0186) (w 0x334a061c053113a 0x1f1c22c80d39e6a 0x12cc45684df1496 0xd445d83d10fce)) (q (w 0x182c3f380c305da 0x227403088c711ca 0x237447180cf00a6 0x238c03088c7089e) (w 0x14c44e88e511ba 0x2dc47289a10187 0x2dc17d80c2816f 0x41406a8020816f))) (q (q (w 0x151424989da8043 0x151c0ee40c389ce 0x2374307888a819f 0x227403088e302b6) (w 0x227206ac7e700a6 0x1af4463805300ea 0x35401a88bb0bae 0x231c03088e305de)) (q (w 0x1d6029889d11ba 0x19c3d78c7f0199 0x34cc26780f10216 0x21c4066c15b01b6) (w 0x2cdc029889d11a2 0x401206ac88b11ba 0x39541de87af0286 0x3660ad8cbb09da)))) (q (q (q (w 0x31fa061c31d0185 0x36c1de82ed208e 0x22ec46888710992 0x227446e808d006a) (w 0x3be0ad852500a6 0x17642168f390a99 0x331406180ef07a2 0x14c44e88e30d46)) (q (w 0x35401a88bb11ba 0x1bfc34b89de8187 0x842eb84e7063a 0x14c44e88d110e2) (w 0x1c840bf818b02b6 0x22ec06186af1c02 0x234443880d5006a 0x14c44e851b11ba))) (q (q (w 0x2dc3f3807502b6 0xd605b90170043 0x151c0d681950b11 0x27c1c5811e80eb) (w 0x1f1c0b1834b028a 0x14c3f388dd1496 0xc7401a88e305de 0x8445680b70a16)) (q (w 0x30e2eb802c813f 0x34424383451445 0x291c31583730186 0x6b41548fd70d0e) (w 0x142c04f88bb0bae 0x22b405b88dd063a 0xd447182ef0042 0xd3c069409f918e))))) (q (q (q (q (w 0x97c22c808906e6 0x28c0cc87c71806 0x1f9c46e88c7013e 0xd44718021115a) (w 0x1aa409d85388113 0x58c1a58f5306e6 0x75405b831d0a16 0x15ac44e888b06ce)) (q (w 0x1f9c46e80530112 0xdca044c021115a 0x11640b185391d12 0xac05187c71806) (w 0x23743f3850b0112 0x238c01088ad016e 0xf4c0854021806a 0x3c406d815b09de))) (q (q (w 0x1c1c01b402b9a66 0x21c4015803591ca 0x1f9c445802111a2 0x36c01f8053113a) (w 0x1b7c06c40378fce 0xde01b88ac807f 0x23dc1ef867d1015 0x3cd2044cd510b12)) (q (w 0x27d4547863700f2 0x58c22e805f033a 0x372408587c700ba 0x1f9c01780db0f02) (w 0x8401b871509be 0x14c44e88e300c2 0xbc507405f9116 0x134c09b40798fce)))) (q (q (q (w 0xbbc27984f50efe 0x1cbc19181fe813f 0xbc06d86c70656 0x18c17788d110e2) (w 0x1f9c445807900ce 0x17e02f8053113a 0x219c18e83f306e5 0x1f9c03c8b7102c6)) (q (w 0xdc010805f11ca 0x137c38a8dea806f 0xef4047809e80bf 0x13cc0328c7f0e52) (w 0x3cc06d810b09ea 0x2941b9406581e2 0x1f1c0b180d30136 0x361c17e835500ca))) (q (q (w 0x42c02e84571e86 0x13bc456805f11c6 0x2344010803709ce 0x1f9c01780db10e2) (w 0x5ba032c053113a 0x49c032408f835a 0x82032c0370042 0x19447284e71d0e)) (q (w 0x1aa414f86fe8137 0x85c0398863003a 0x46465b848d1872 0x85422b8127030a) (w 0xdc03c805d0e1e 0x295c456801d8042 0x194472809b11c6 0xd2032c4e70fce)))))) (q (q (q (q (w 0x21c400388bb2016 0xbc01b802111a2 0x227466280f301b6 0x238a01ac7e700a6) (w 0xd603280351b5e 0x8402f828f1e69 0x17e01a88ad006e 0xc3c00390091175)) (q (w 0x234443888e50656 0x4140798021006e 0x2274176802f01b6 0x72010c7e700a6) (w 0xd445680210a16 0xdec02d401d80be 0x222c09f88e48043 0x2a2017c053113a))) (q (q (w 0x4840d682a50172 0x38c00d4035836e 0x23942778eb08037 0x6dc02440379116) (w 0xd446380370616 0x227444588e509de 0xbe00e802f00a6 0x4f409c8b591545)) (q (w 0x2fe415389812096 0x21cc47181ab0042 0x45c08a80e3093a 0x227447284ef0352) (w 0xbc04581b700a6 0x299c3e34021803a 0xbc04581b70042 0x194405f4021803a)))) (w 0x3b045238edb030a 0x9cc13886810426 0x6940d6831d0546 0x17c1b71262)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,16979533911),(1,548888),(3,16175112393),(4,14161658060),(5,105013562023960),(6,14430052505),(7,14631420108),(9,9798992004),(10,39881687938962874232937166036769054800),(11,5172608729973948614067076291772548),(12,84122438541365),(13,10268876934),(14,136349643374645),(15,3911029531088892821543),(16,1144050652847808565),(17,3959857172),(18,1085494515601801352),(19,123155570753623),(21,314468810091766581101345546265),(22,68726724927508),(23,1148539961777266824),(25,15369576601),(28,572019281995890735),(29,9335056925524334592086),(30,17047003262),(31,1393940870750554917482574897596070177278148614),(32,80273342496892),(34,1139547609955565655),(35,98531217821736868141146180),(37,69825900978223),(38,69827377815599),(39,6788973838407111024727),(41,14429388853),(42,68727664648261),(43,14905541226990620082220),(44,8389402648),(48,1139537709519003701),(52,963858841211682832),(53,1148557009375502556),(54,139104932773974),(55,240186362220007393183593078804),(56,123709689569481),(58,15973802213),(59,13490004103),(61,9731907717),(62,4612194981816908029997),(63,10268778629),(64,633902378470248625024443858997),(65,13490004101),(66,10268844169),(67,9334737104521325355032),(68,5172611207969758108168862672863398),(69,13490135177),(70,508963389251969103),(71,132506722295980),(72,1139532216121892960),(74,123709890969806),(76,55615273738279747003801673),(78,38388006967747942606889026),(80,2040039),(83,131954817982561),(85,572025879065714767),(86,118207701319704),(87,138546787385430),(88,631419546256495281921452195974),(89,15637676185),(90,62129655324689),(93,1148550411231813822),(94,8993669139),(95,1044936280432214152),(99,127556839211143),(100,126458266435680),(101,8892375579807630631045),(102,2292174757820849870430089658146841),(103,129757876101284),(112,117658012811350),(114,10000425012),(115,2040037),(117,21104029996760417836154294109888528428),(118,10000310324),(122,140204713058509),(123,3173137230899041058820),(125,16711950408),(126,68726725287989),(127,563005485335617581),(131,477417847942021145),(132,12483674284),(134,15033630753),(135,68723436593172),(136,1515572),(140,1153054011127627949),(142,16175145189),(143,15504023750),(144,16175145191),(145,8560320671284534231176),(146,62128917299273),(147,16175145161),(148,69827377242133),(150,3173168779738281615380),(151,4685981958111478079561),(152,54981420294169),(153,1564844),(154,8389484597),(160,33853944789819433645621292),(161,15089733919008555704326),(163,1105972),(165,32039854985043498058162180),(168,123159664861280),(169,1080932088410931287),(171,778601282009859692592784109332532559220653321422138359852),(172,436889297707237393),(174,62128917299217),(179,2150098844208105591415719610859524),(180,69827377463343),(181,97927603583770076715204657),(182,2576128490155799620174094440710188),(184,16712081641),(185,11946737817),(186,131949919002691),(187,11879686289),(189,2555893127110266351312701170745364),(192,137455665135748),(193,12349284485),(195,11611185285),(196,15369347237),(198,16712016101),(199,15504023685),(200,490925348289355796),(201,2040009),(202,15638257893),(203,15638241481),(204,15638257865),(205,2039993),(208,1801492083522560018),(210,1433767),(212,110513267875973),(213,1368199),(214,1892519),(215,138548666662965),(216,16174760113),(218,7181492294),(219,1515673),(221,69827377856572),(223,131404995027045),(224,123159664394264),(225,563009331076177940),(226,52232104517700),(227,572025875709927444),(228,140203907670241),(229,58278545891353),(230,138546787033113),(231,1085481872896082073),(232,1148542163887702188),(233,16912310325),(235,1148555358832623791),(236,684615321202122776),(237,140204712976609),(239,1035946125218529433),(240,1139537163924217958),(241,8456593494),(242,1806001728584532012),(244,8854941616816523575321),(245,138555176222816),(247,8892375579807630631048),(251,8523726907),(252,84122639867957),(255,1819524075560099884),(257,279808000370424893023302664236),(258,2576145826152753955805151369797664),(260,132504910110873),(261,2555860940669245102572236379209772),(262,8214690360404970559036311955062816),(263,1819555413051129919),(265,17114267820),(266,1153061708514443436),(268,140200081653880),(269,626467181230566010201473843253),(272,16980304073),(274,2097401),(275,1144052860529279200),(276,56629546967087),(278,1135044010865295384),(279,68177841971287),(280,1044949476249731207),(284,666601471911698492),(295,69827377766487),(311,101165338624145),(315,463922444504342535),(324,4686036000755170132021),(325,876630),(353,139104328851662),(358,105016045436981),(362,68723033874464),(363,3911029531089094148135),(366,563017031214342189),(369,8560320682276428357652),(379,11140505625),(385,103916332482613),(386,16912982069),(400,89160972718468832499482630),(401,29140078297108),(403,139104395993241),(419,9408839381171007447110),(420,1416267479403036632131254762764965254745407532),(422,12349243444),(428,572025877320769606),(429,7563903741933061734533),(431,436889297707253777),(434,508963389319012425),(436,136904298406024),(437,119989687954832939647385604),(455,1035945575865442438),(478,15053020595190753755202),(493,9408924968812025708745),(506,68177841807427),(511,69827377619015),(566,13503584177088541343790),(602,391853301903335431),(641,62129789599789),(673,436896997912944672),(676,15436906723),(685,125909182669001),(703,6788973832909150150729),(705,16712007833),(736,51133398310982),(743,9999654962),(768,1135039063399366860),(771,633901471333153050184327495884),(775,563012082338439200),(781,68726725288027),(788,15101255878),(793,1080995317645164718),(816,495452590168531017),(856,37782953708079925550268453),(867,47830903496723),(872,31133455808768452505837577),(918,68723033800729),(919,1823994134176776196),(928,1139543212379906212),(933,3252517),(938,3350823),(939,1769972931565568044),(941,1783483730447679532),(943,1819512527466643500),(944,1842030525603495980),(951,963853888912793621),(954,3318085),(956,3318087),(958,14942340130748496445506),(959,14610298737421724516418),(960,17114833121),(986,855785088297115668),(993,12752044179),(998,9335178533711067709628),(1020,1324114921604702278),(1077,77380144857964065217847501),(1083,1153061709319733421),(1108,68727664844845),(1129,563012082338439193),(1140,463922444504809545),(1147,1071984270166614182),(1173,2089175),(1178,17114267826),(1200,262470492037476332793191841836),(1217,140204712927420),(1224,3557179412),(1225,1818839),(1227,68727664812085),(1232,69827377725500),(1235,62128917020689),(1242,508960090515644448),(1243,4685981954812271992857),(1248,108307264643142),(1250,3557163040),(1251,53332622778385),(1262,68725986951200),(1263,68727664902197),(1280,563003283896442905),(1283,68723033899040),(1285,68727664943149),(1288,572019281995833361),(1296,62128917127235),(1300,1148548759614873695),(1301,1157562001888608368),(1310,1153061709319880894),(1315,140204511707358),(1319,98410317651988),(1323,68725986730009),(1327,69827377766453),(1328,572010485164728352),(1340,1013430876867526816),(1345,8389001241),(1346,140204444106905),(1349,495452589698629654),(1357,1761478),(1362,60480052568102),(1365,314470321470415540720478142508),(1371,572019281996062758),(1376,69827377872990),(1380,563017031214735420),(1389,572024229798355023),(1408,463926292795432998),(1410,8892371098750474584199),(1414,69827377872958),(1435,508960090381426713),(1439,1153061709319749822),(1441,4685972948162437439538),(1446,69825498669088),(1457,572019281996062790),(1463,572025879736918076),(1470,69827176046639),(1495,1148557008368713915),(1496,8523595835),(1504,69827377455136),(1510,131955824771184),(1528,2576128491365168170659189658861612),(1543,122408425186410819356295234),(1545,436900846203641888),(1549,68725986951193),(1556,486444291670548557),(1564,77078319244940828349309135),(1568,140204444623080),(1578,55528894341140),(1585,572013783632502857),(1592,139104932864184),(1593,140204444491960),(1594,4686036006804967432240),(1609,463922444504735782),(1613,572025879736918108),(1623,563012082741321796),(1629,563003285842878496),(1644,15053034108739421585474),(1648,5839020054),(1656,391853304252145685),(1663,1062977070777835684),(1675,1843415),(1680,136905372795105),(1689,3556974614),(1700,125907571474579),(1705,3556974600),(1711,62129789542417),(1719,6510067772),(1720,12818587708),(1723,17114218662),(1730,12349390995),(1731,8892375602350102446216),(1737,123707407409300),(1738,1324114921872998406),(1740,4612235519709502054470),(1751,8389402718),(1752,1139548152262303761),(1755,4686036006804967399511),(1765,139103322169492),(1775,495452590436966473),(1776,495452590638293065),(1778,66496380738436621734060102),(1786,311992929976338370547801489474),(1802,2576128491667288936085707345477676),(1820,3910970977696532979718),(1825,53331481927712),(1841,572025879736934462),(1845,963883583378350217),(1852,495452589698654259),(1867,68723637919792),(1869,139103322169540),(1871,139103322169477),(1875,6241632277),(1876,108099036849946628),(1881,53330475089945),(1890,1324114921872998423),(1894,563000534983155748),(1901,594283460661206683534526627986),(1910,14905541230839514701856),(1931,14905541237437054664757),(1948,1148554259388268664),(1972,262474421489161483201370275844),(1977,10773348928149528936452),(1989,1153061709319626942),(2015,1148545463832322223),(2026,40133852299281),(2027,16845881510),(2050,53327991832584)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2617403 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x3ce404b80e906b5 0x84c03f8187005e 0x8400e81b70432 0x454063801a8043) (w 0xde0fc8116806b 0x1260db81611b26 0x7600e8021115a 0x18ca010c361023d)) (q (w 0x4bc3dc405b877e 0x1f143e087cb0f7a 0x4bc3eb405f8f76 0x2312032c7df0fca) (w 0xaa039c0a1024a 0x1cc097886d119a 0x66c027407389de 0x28403988831112))) (q (q (w 0x2cda027c0a100ca 0x23844478065819a 0x13c3f5887911b2 0x11400e805300da) (w 0x89c00e805300da 0x269c02f4045803a 0x271c02f404f82be 0x38401384ef02be)) (q (w 0x740508053008a 0x57c0ae805e80e7 0x9c27780731112 0x114070801d0142) (w 0x13c013405f80a6 0x284470805301c2 0x11402f801d05da 0x740598582804f)))) (q (q (q (w 0xb0a013c027008a 0x28418e80811f16 0x11600e80270e0a 0x3843ec88d3113d) (w 0x192027c0531136 0x10c460d887511aa 0x17c4ee87e880bf 0x1f9202fc1550862)) (q (w 0x13c02f88df14ae 0x60c10c404f808a 0x1f2202fc01d056a 0x17c013406582be) (w 0x3b6c523404f809e 0x1a04138827303ae 0x2842738a85063a 0x295c3eb405f856a))) (q (q (w 0x7402f8dae80e7 0x9c027888d00e6 0x16c300404f808a 0x2fc10f8a47031a) (w 0x61c03d80930d02 0x86449a81e702ee 0x1ef4050819b0426 0x36c27383051faa)) (q (w 0x14c0e0887f008a 0x9e027801d004e 0x12d436383210ff1 0x284452836710b2) (w 0x70443f8891004e 0x534027801d00a6 0x9e029804f0382 0x9c022c1930039))))) (q (q (q (q (w 0x1fa401988bc804f 0x16e07087d8809f 0x134c1b2822302d9 0x398c63a807d0996) (w 0x17e64d8545156e 0x215402f80e71125 0x740508895112e 0x89400e405f80a6)) (q (w 0x17c450870d00e7 0x14c036887d03d6 0x31c202fc51b003a 0x7428d81eb0336) (w 0x22cc5b788ca80f3 0x66c05080e718e6 0x15143688d5280f7 0x31cc43c88bf00ff))) (q (q (w 0x1ec04c819b01ce 0x17c00e82ed0336 0x1f416b8b6280bf 0x39c4408ab718ea) (w 0x220c44280db021e 0x31cc447407b8142 0x7402f819b00f6 0x1fc45c405f80f2)) (q (w 0x284462886d01ce 0x14c02f889b1112 0x1f7a02fc027003a 0x1ee00e80a10092) (w 0x1f60b28085022d 0x1fe5b180490fb9 0x175c03e80b50f95 0x31cc03f87eb117e)))) (q (q (q (w 0x1ec1b3819b01ce 0x3ec029805b003a 0x293c152407b803a 0xda4068801b00a2) (w 0x1ec03c401b9b26 0x6a028c05f004e 0x1443f282b505da 0x114013801d00be)) (q (w 0x9e036889e8037 0x11604180770025 0x1ba028cd5f0f59 0x9c17788550ede) (w 0x14c43e80f9003a 0x2242013c01d0326 0x6c0b880271a42 0xef2013c053003a))) (q (q (w 0x1a3202fc1430a86 0xac446406d82e2 0x7ac46a88750326 0x9c00d80730e22) (w 0xc405f402b803a 0x121c0d88109030e 0x1a1c13881a50302 0x34415182a70d02)) (q (w 0x2804262830b0f6a 0xbbc0cd817114c2 0x9c00e801b0056 0x1cbc107832a8063) (w 0xbbc085806700df 0x1dc06e806e80ef 0x229c69980f101e6 0x1cc38b803110b2)))))) (q (q (q (q (q (w 0x740cd80270036 0x21fa015c02b05de 0x1c5c01580310326 0x43400d801d00e6) (w 0x6c039871701f2 0xd7c3e5402b803a 0xa8c34081810196 0xc2c01e819b02e2)) (q (w 0x28ac0c9888f1402 0xac38b88b10c72 0x7400d80730e16 0xfe0ad803e8063) (w 0x56402e81ef0f95 0x133402f803d200a 0x3c4079803f0a4a 0x64c4478cbb0062))) (q (q (w 0x21e445888d902b6 0x1c5c0cd802b1456 0x740b880730e16 0x9e013801b0c72) (w 0x743888171045a 0x93c3f5402b8036 0x5c4039802b0b06 0x9c02d801d0036)) (q (w 0x27042b4402b80a6 0x4640c485f1083a 0x1c3ee403186ce 0x3104015403d8fae) (w 0xae00d801d02e2 0x70400d871700d9 0xac00e8053004e 0xea4118838e8037)))) (q (q (q (w 0x9e721820c803b 0x13c43bc83d9008d 0x26d4776802b840a 0x28842188b37136e) (w 0xe4405381e902b6 0x6b417b403f82b6 0xfe01f88cb008f 0x5d4029c15b020d)) (q (w 0x14a02dc391014e 0xfc053805b10f2 0x2164083403f8722 0xfc029c10d114e) (w 0x14a4277802a807f 0x55421889b51dda 0x1f6c3f087e50006 0x9a015c03f0fd6))) (q (q (w 0x140c0fb875f02aa 0x10c4015860b0072 0x1f943f087db0fd6 0x2322013c03f0006) (w 0x29c083402b83c2 0xe60a78a210722 0x24ac01c81531135 0x14c52b801b004e)) (q (w 0x76430787e48073 0x6c013892b0fb2 0x9e08680390fb6 0x32407b83890179) (w 0x42c082806300ce 0x146c6e58e9f01a2 0xe628d8a9b015e 0xd141cc83610c51))))) (q (q (q (q (w 0x9c28d80af1d36 0x2bc26f8a78807f 0x9c28d803f083a 0xe601380390292) (w 0xe401fc04710c1 0x53442a81068073 0xe6145803900a7 0x1d841ff8cd91581)) (q (w 0x26843ba816b0c7a 0x277c5038bc102d2 0x1a6416e82ef1e2e 0x53468b88a110aa) (w 0x1abc0e98039004e 0x19c0b340398072 0x41a02dc10b00c6 0x15ca01cc03902ea))) (q (q (w 0xe200fc571003e 0x21e40834039829a 0xe61458039029a 0x17e49581db113d) (w 0xbbc14082651aed 0xe4013805f035a 0x225401c892b0ede 0x227a02fc0391256)) (q (w 0x7a036c92b0f02 0x5ec74b82450c7a 0xb414085df0cee 0x24ac44b86d905de) (w 0xe4013806d021e 0x24ac3b7401f80be 0x6ba00fc039003e 0x6c00f80398002)))) (q (q (q (w 0xb42eb813080bf 0x7e06d801f00be 0xa043398ac90261 0x7440bb812280bf) (w 0x39ac008801708e2 0x47c0588fbf0c56 0x151c0c7819500ea 0x36c02f4011835a)) (q (w 0x23340e5401785de 0x2c3200fc01f10da 0x71c55589610452 0xd9c0558c6306b2) (w 0x345c013405f821e 0xd22036c01f0fb2 0x282c3ee85dd0042 0x2dbc0dd8169061a))) (q (q (w 0x1f8400182890d32 0x1fa417787e50fbe 0x8600f806d010e 0x175c0bc80cf0fb9) (w 0xbbc01682850baa 0x44304805080df 0x463f2839100ea 0x34400882390fb9)) (q (w 0xbbc01087eb00de 0x1b424580870fd2 0x4600f87e50fbe 0x7643f080030139) (w 0x6c00f80110fca 0x80c73c402180da 0x3aa2028c10f0502 0xe7c54580290086))))))) (q (q (q (q (q (q (w 0x37d4210860d038a 0x3792014c3670006 0x34401486610c76 0x1aec26285c100a2) (w 0xd1c16e89df1b32 0x146c00582ef0a16 0xd9c3f08003004e 0x6c00887e503b2)) (q (w 0x7c01087eb00da 0x218406d812c8023 0x7e00d8039008e 0x861458d1700a5) (w 0x7c01f81350395 0x2a945a18eb2803f 0x1d947b9824d0a8a 0x1d6c3ab8e390e96))) (q (q (w 0x12c1878eb2804f 0x9a406280268053 0xa2c02d80f705c2 0x18c19181051faa) (w 0xa40ad810b00ce 0x38e42738bb0804f 0x21542ba846f0946 0xa401383370676)) (q (w 0x56c085832300c6 0xa2c0e540278516 0x216468b88548053 0x4431c80270052) (w 0x72a013c0db003e 0x21e2014c02703c6 0x9c01488551256 0xd9c0da81ca804f)))) (q (q (q (w 0xbe40c881c28053 0x1e940e3846c8073 0x43c11587551c72 0x33c46ef85751d8a) (w 0x1419d83f519c2 0xd9c0da80290772 0x7c0088639004e 0x304c3be401f8036)) (q (w 0x9e7218b4d181e 0xa60bc87410fd1 0x1d7a013c155004d 0x2714013867316fa) (w 0x1f8400181551322 0x1f6c00f892b0fd6 0x1f6400f80231a2e 0xa43ee403f803e))) (q (q (w 0x4462a8285038e 0x1f7c01f82eb003e 0x7c3ec892b0fd6 0xbb401380568053) (w 0x372c01fc7db004f 0x24ac3f587e10006 0xa4068801f0fb2 0x2b0406081a08087)) (q (w 0x23dc13f86090d62 0x6b40a082a904ca 0xc2c18683dd03ca 0xa244ef81691342) (w 0x10c3f4869905de 0x4843f080030c72 0x1fac01480110fbe 0xa600f87d91256))))) (q (q (q (q (w 0xa40fd8121011d 0xa600f87df0022 0x10e34c8e1502ad 0xf7402181fb011d) (w 0x26840dd8169061a 0x1f8400186390512 0xbbc00887df0242 0xa400f80870fd2)) (q (w 0x6b400580888087 0x10c3f5861f0242 0xa424580870fd2 0x7c00883910fbe) (w 0x1f84001803e8053 0xfe00f892b0fd6 0x372c26f8e9f0435 0xa42b5803f0087))) (q (q (w 0x7c3ec801f0fd2 0x258428f8bc0807f 0x1a6456d84c717e2 0x26844ef83dd015a) (w 0xfc026869905de 0x1fac01487e10006 0xfe00f87d91256 0x67c3bf836b0ae9)) (q (w 0x19cc33b82a915b6 0x37c0fe827f04ca 0x27147218b4d01ae 0x4cc17581550646) (w 0xc02187db03f6 0xa401f856b0fc2 0x7c3ec892b0fd6 0x80409583308087)))) (q (q (q (w 0x1fa44d081bb038e 0x1fac01f82eb0086 0xfe00f87d91256 0x17c3be81ff1d4d) (w 0x2ac1ac8c631342 0x762021c2ef06ce 0xfc00f804780b2 0x1824435404b8036)) (q (w 0x139c27e8661001e 0x1c3c08e8031042a 0x67c7eb86fc8063 0x1f746f08b010c12) (w 0x1f6c38780bb0062 0x2c02187eb0096 0x7643f080030022 0x6c014803f003e))) (q (q (w 0x146094805e8087 0x23a43ee86711151 0x85405d84e70062 0x1443f5870f0016) (w 0x7ec16a804b0fb6 0xa401f81d90086 0x1f8400180110036 0x30a43214011803e)) (q (w 0x2f3444d401f8bb2 0xc642c81ca8053 0x214201fc22f0515 0x4401f81cb0442) (w 0x8bc44b403f8036 0x442a801b0396 0x20201fc01b007e 0xfc0e64043859a)))))) (q (q (q (q (q (w 0x21f4495888e807f 0x14652b803e8097 0x14e0bc819719fd 0x7427e834f001d) (w 0x42c02e8024801f 0x904430886d02f2 0x2a0c0e5872d029a 0xfc00b813501b6)) (q (w 0x13cc13b8166803b 0x146ca40258776 0x1d3c01289611ed2 0x50433b826902fe) (w 0xe414082850eae 0x2ac02681350046 0xbbc4d081bb07ba 0x82a002c01701b6))) (q (q (w 0x72c09883370772 0x4d406d80230072 0xfc00b801d000a 0x5e26b8094800b) (w 0xc2002c0050041 0x160288005114e 0x1c1ed8c39002d 0x297c3f54017824e)) (q (w 0x7600287d91256 0x1f6c00e82210fd1 0x1f6400887d71a2e 0xd54009401d800a) (w 0x49c0228d87160a 0x6b400587c28043 0x1fa400887d70042 0x1f6c002801d00c2)))) (q (q (q (w 0x1fa434c8997000a 0x86002801d00c2 0x7243ed80590fd1 0x1fac00e800500c2) (w 0x2f02010c0050042 0x132c075810f0256 0x178c00287e10006 0x3fc17789a113be)) (q (w 0x140ec86990a8a 0x14008803d0036 0x5c61c800e8047 0x400380230fd6) (w 0x122c00d87db08ae 0x443eb8127003a 0x1e00280210fbe 0x740038005008d))) (q (q (w 0x34401640078036 0x3e17785d70472 0x3441d98d490089 0xd4c2ad82e300e2) (w 0x1c3f2800f0fba 0x140ec80110fae 0x1f7200bc01b003a 0x1f9400b8197001e)) (q (w 0x76400887d7000e 0x1f6c00e801b000a 0x175407e400f800a 0x3c2a383530ac2) (w 0x4400287d70332 0x1f742eb80fc802f 0x1400387e5002e 0x18245144017801e))))) (q (q (q (q (w 0x10b400f80550a42 0x186c0bf814b099a 0x15142eb8caf0aa6 0x1400587e10022) (w 0x3b342ea80528017 0x1f7417d84d101fa 0x23400887d70016 0x5c3ef8db70fd6)) (q (w 0x7400387e5001e 0x1400e81d9000a 0xc9c44f40058036 0x124002400782a2) (w 0x173c08a400b82a2 0x5cc6c282650032 0x3e00281b7035a 0x4600280370225))) (q (q (w 0x6dc15382ed1ae1 0x3e402c4017800a 0x14005801d800a 0x2c040cf8016803f) (w 0x64273802e8043 0x67c13981891926 0x6dc00b89350426 0x239c01088bd000a)) (q (w 0x2234005801b0002 0x3c002801f0056 0xd200bc01b0002 0x19200cc1b70116) (w 0x52400289c50496 0x8600d800111be 0x6dc0088019024e 0x5e0028017003e)))) (q (q (q (w 0x1400e80491121 0x15245d7401d802e 0x2403588770606 0x28f47c5803b0f9a) (w 0xbb46b7830b167e 0x2635180f50e0e 0x139c381815f0029 0xbb46b789b50616)) (q (w 0x36c43dd808502aa 0x146c00480290862 0x1a8c007804b000a 0x5c450801d113e) (w 0x260c43b80428013 0x224400380910e12 0x6c00e889f0012 0x5c00288a1001e))) (q (q (w 0x271412580688013 0x4409381490052 0x5c0db80090032 0x15fc0054009800a) (w 0xac00281b70012 0x5600d800f003e 0x8240e781bf0c0d 0x8438d841d024e)) (q (w 0x1a2c28d84ef0a4e 0x3c01580090db2 0x52407c804f0066 0x7c00a888d0022) (w 0x140db801b0002 0x1eea000c0050016 0xc8c12380d104de 0xc0aa8027138a)))))))) (q (q (q (w 0x6dc44b800901f2 0xe000887d000a 0x1f444d8a110f75 0x240018891000e) (w 0x21f4002801f036e 0x60078001112a 0x4540d580e30081 0xcac18582a70352)) (q (w 0x440a4808b05da 0x14000801f036e 0x400680048003 0x77c09e89928007) (w 0x140db800f0022 0x394000c0030002 0x1600080ec8007 0x442003c0010699))) (q (w 0x40a340098002 0xc00280128003 0x48001000e 0x0) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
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
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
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
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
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
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h20 h27 h28 h32 h44 h52 h58 h59 h64 h75 h78 h79 h91 h96 h106 h108 h122 h123 h188
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2617403 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4000,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 Z1080 21),(R u37 Z1970 37),Z2800⟩,⟨⟨Z182,Z4106,Z182,Z182⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R (R u106 Z2164 106) u108 108) u122 122),(R u121 Z2941 121)⟩,⟨Z576,Z1544,Z2413,(R Z3262 u123 123)⟩,⟨(R Z904 u20 20),Z1801,Z2633,Z3666⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4022 u20 20),(R u1 Z37 1),(R u1 Z37 1)⟩,Z1129,Z2017,Z2838⟩,⟨⟨Z332,Z4132,Z332,Z332⟩,(R (R u91 Z1389 91) u123 123),(R (R Z2217 u108 108) u123 123),(R u57 Z3118 57)⟩,⟨(R u79 Z657 79),(R u32 Z1608 32),(R (R (R Z2456 u44 44) u64 64) u176 176),(R Z3316 u96 96)⟩,⟨(R (R Z957 u20 20) u27 27),(R (R (R Z1844 u44 44) u52 52) u164 164),Z2682,Z3823⟩⟩,⟨⟨⟨Z88,Z4042,Z88,Z88⟩,Z1182,Z2043,Z2875⟩,⟨⟨(R u1 Z415 1),Z4148,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1447,(R u101 Z2322 101),Z3187⟩,⟨(R u79 (R Z772 u75 75) 79),(R u101 (R u65 Z1703 65) 101),(R Z2487 u108 108),Z3424⟩,⟨Z1020,(R u101 Z1890 101),Z2699,Z3911⟩⟩,⟨⟨⟨Z148,Z4089,Z148,Z148⟩,(R Z1233 u96 96),Z2059,Z2904⟩,⟨⟨Z488,Z4164,Z488,Z488⟩,(R u32 Z1501 32),Z2369,Z3231⟩,⟨(R u79 Z810 79),Z1765,(R Z2588 u122 122),Z3525⟩,⟨(R u21 Z1044 21),(R u101 Z1932 101),Z2769,Z3934⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4006,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1085 21),(R Z1983 u167 167),Z2806⟩,⟨⟨Z186,Z4110,Z186,Z186⟩,Z1325,(R (R (R u106 Z2169 106) u108 108) u122 122),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R (R Z1552 u78 78) u96 96),(R u79 Z2417 79),Z3293⟩,⟨Z922,Z1811,(R Z2642 u123 123),Z3690⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4027 u20 20),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1140 21),Z2023,Z2842⟩,⟨⟨(R u79 Z344 79),Z4136,(R u79 Z344 79),(R u79 Z344 79)⟩,(R (R u91 (R Z1393 u75 75) 91) u123 123),(R (R Z2222 u75 75) u123 123),(R u121 Z3143 121)⟩,⟨(R u14 Z683 14),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3321⟩,⟨Z969,(R Z1865 u108 108),Z2686,Z3866⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4046,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u32 Z1197 32),Z2047,(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨⟨(R u65 Z440 65),Z4152,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u21 Z1462 21),(R u14 Z2333 14),Z3198⟩,⟨Z777,Z1728,Z2537,Z3489⟩,⟨Z1025,(R u101 Z1895 101),(R u37 (R u21 Z2719 21) 37),Z3916⟩⟩,⟨⟨⟨Z159,Z4093,Z159,Z159⟩,(R u57 Z1245 57),(R u57 Z2076 57),Z2909⟩,⟨(R u106 Z500 106),(R u14 Z1510 14),Z2383,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u21 (R u1 Z836 1) 21),Z1774,(R Z2593 u122 122),Z3551⟩,⟨(R u85 Z1061 85),(R u101 Z1936 101),Z2777,Z3938⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4012,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1106 85),(R u101 Z1988 101),Z2814⟩,⟨⟨(R Z270 u5 5),Z4124,(R Z270 u5 5),(R Z270 u5 5)⟩,(R Z1336 u122 122),Z2185,(R (R (R Z3101 u108 108) u122 122) u123 123)⟩,⟨(R (R Z613 u75 75) u108 108),(R (R Z1579 u15 15) u27 27),(R u79 Z2424 79),Z3301⟩,⟨Z927,Z1818,Z2674,Z3752⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4031 u20 20),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1156 85),Z2028,Z2852⟩,⟨⟨Z399,Z4140,Z399,Z399⟩,(R u91 Z1428 91),(R u37 Z2284 37),Z3166⟩,⟨(R (R u14 Z692 14) u142 142),(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),Z2471,Z3327⟩,⟨(R u91 Z979 91),(R Z1869 u108 108),Z2690,(R Z3900 u20 20)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4079,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1215,Z2051,Z2890⟩,⟨⟨Z459,Z4156,Z459,Z459⟩,(R u85 Z1481 85),(R u14 Z2345 14),(R Z3206 u122 122)⟩,⟨(R u32 (R u14 Z791 14) 32),Z1750,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3501⟩,⟨Z1033,Z1905,(R u101 (R u85 Z2745 85) 101),Z3923⟩⟩,⟨⟨⟨Z174,Z4097,Z174,Z174⟩,(R u121 (R u91 Z1274 91) 121),(R u121 (R u106 Z2096 106) 121),(R u57 Z2924 57)⟩,⟨Z516,(R u32 (R u14 Z1514 14) 32),Z2390,Z3246⟩,⟨(R u85 (R u65 Z862 65) 85),Z1785,(R (R (R Z2615 u52 52) u59 59) u179 179),Z3632⟩,⟨(R u85 Z1066 85),(R u101 Z1940 101),Z2792,Z3983⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4016,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1110 85),(R u101 Z1998 101),Z2829⟩,⟨⟨(R (R Z295 u69 69) u78 78),Z4128,(R (R Z295 u69 69) u78 78),(R (R Z295 u69 69) u78 78)⟩,(R Z1340 u122 122),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u57 Z3106 57)⟩,⟨(R Z617 u108 108),(R u91 (R u79 Z1596 79) 91),(R u79 Z2428 79),(R Z3312 u96 96)⟩,⟨Z932,(R (R (R Z1839 u44 44) u52 52) u164 164),Z2678,Z3816⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4037,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1168 85),Z2033,Z2859⟩,⟨⟨Z404,Z4144,Z404,Z404⟩,Z1435,(R u101 Z2310 101),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u79 Z753 79),(R u37 (R u1 Z1677 1) 37),(R Z2483 u108 108),Z3357⟩,⟨Z985,(R u37 Z1878 37),Z2695,Z3906⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4085,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1227,Z2055,Z2900⟩,⟨⟨(R u14 Z470 14),Z4160,(R u14 Z470 14),(R u14 Z470 14)⟩,(R u85 Z1488 85),Z2358,Z3211⟩,⟨Z795,(R u106 Z1755 106),Z2579,Z3519⟩,⟨Z1038,(R u37 Z1910 37),Z2765,Z3930⟩⟩,⟨⟨⟨Z178,Z4101,Z178,Z178⟩,Z1296,(R u106 Z2148 106),(R u57 Z2928 57)⟩,⟨Z565,Z1518,(R Z2408 u15 15),Z3257⟩,⟨Z883,Z1797,Z2623,Z3649⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u37 Z1959 37),Z2796,Z3991⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4001,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u21 Z1081 21),(R u37 Z1971 37),Z2802⟩,⟨⟨Z183,Z4107,Z183,Z183⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R u106 Z2166 106) u108 108) u122 122),(R u121 Z2942 121)⟩,⟨(R (R Z586 u28 28) u140 140),(R (R Z1547 u78 78) u96 96),Z2414,(R Z3263 u123 123)⟩,⟨(R Z906 u20 20),Z1808,Z2636,Z3668⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4024 u20 20),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1130 21),Z2019,Z2839⟩,⟨⟨(R u79 Z334 79),Z4133,(R u79 Z334 79),(R u79 Z334 79)⟩,(R (R u91 (R Z1390 u75 75) 91) u123 123),(R (R (R Z2219 u75 75) u108 108) u123 123),(R u121 Z3132 121)⟩,⟨(R (R Z669 u69 69) u78 78),(R u32 Z1609 32),(R (R Z2457 u44 44) u176 176),Z3317⟩,⟨(R (R Z960 u20 20) u27 27),Z1845,Z2683,Z3824⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4043,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u32 Z1190 32),Z2044,(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨⟨(R u1 Z417 1),Z4149,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u21 Z1449 21),Z2325,Z3188⟩,⟨(R u79 (R Z773 u75 75) 79),(R u101 (R u65 Z1704 65) 101),Z2488,Z3427⟩,⟨Z1021,(R u101 Z1891 101),Z2700,Z3913⟩⟩,⟨⟨⟨Z150,Z4090,Z150,Z150⟩,(R Z1234 u96 96),Z2060,Z2906⟩,⟨⟨(R u106 Z489 106),Z4165,(R u106 Z489 106),(R u106 Z489 106)⟩,(R u32 (R u14 Z1503 14) 32),(R u106 Z2372 106),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u79 Z812 79),Z1770,(R Z2589 u122 122),Z3545⟩,⟨(R u21 Z1057 21),(R u101 Z1933 101),Z2770,Z3935⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4007,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1103 85),(R u101 Z1985 101),Z2811⟩,⟨⟨Z187,Z4111,Z187,Z187⟩,Z1326,Z2170,Z3052⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z1553,(R u79 Z2418 79),Z3295⟩,⟨Z923,Z1813,(R Z2644 u123 123),Z3694⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4028 u20 20),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1142 21),Z2024,Z2849⟩,⟨⟨Z353,Z4137,Z353,Z353⟩,(R u91 Z1422 91),Z2276,(R u121 Z3144 121)⟩,⟨(R u14 Z684 14),(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),Z2464,Z3322⟩,⟨(R u91 Z970 91),(R Z1866 u108 108),Z2687,Z3868⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4047,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u32 Z1202 32),Z2048,Z2886⟩,⟨⟨(R u65 Z441 65),Z4153,(R u65 Z441 65),(R u65 Z441 65)⟩,(R Z1470 u157 157),(R u14 Z2339 14),Z3200⟩,⟨(R u14 Z788 14),(R Z1734 u42 42),Z2541,Z3491⟩,⟨Z1026,(R u101 Z1896 101),(R u37 (R u21 Z2720 21) 37),Z3917⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4094,(R Z162 u20 20),(R Z162 u20 20)⟩,(R u121 (R u91 Z1265 91) 121),(R u57 Z2080 57),Z2910⟩,⟨(R u106 Z501 106),(R u32 Z1511 32),Z2385,Z3239⟩,⟨(R u21 (R u1 Z842 1) 21),Z1775,Z2594,Z3610⟩,⟨(R u85 Z1062 85),(R u101 Z1937 101),Z2778,Z3939⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4013,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1107 85),(R u101 Z1995 101),Z2815⟩,⟨⟨Z285,Z4125,Z285,Z285⟩,(R Z1337 u122 122),Z2188,(R (R (R Z3102 u108 108) u122 122) u123 123)⟩,⟨(R (R Z614 u75 75) u108 108),(R u91 (R u79 Z1591 79) 91),Z2425,Z3302⟩,⟨Z928,Z1819,Z2675,Z3756⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4032 u20 20),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1157 85),Z2029,Z2855⟩,⟨⟨Z400,Z4141,Z400,Z400⟩,(R u91 Z1429 91),(R u37 Z2287 37),Z3167⟩,⟨(R (R u14 Z694 14) u142 142),Z1659,Z2475,Z3328⟩,⟨(R u91 Z980 91),(R Z1870 u108 108),Z2691,Z3901⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4080,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1218,Z2052,Z2891⟩,⟨⟨(R u14 Z460 14),Z4157,(R u14 Z460 14),(R u14 Z460 14)⟩,(R u85 Z1482 85),(R u14 Z2349 14),(R Z3207 u122 122)⟩,⟨(R u14 Z792 14),(R u106 Z1752 106),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3505⟩,⟨Z1035,(R u37 Z1906 37),(R u101 (R u85 Z2746 85) 101),Z3926⟩⟩,⟨⟨⟨Z175,Z4098,Z175,Z175⟩,(R u121 (R u91 Z1277 91) 121),(R u121 (R u106 Z2100 106) 121),(R u57 Z2925 57)⟩,⟨Z521,(R u32 Z1515 32),Z2394,Z3247⟩,⟨(R u85 (R u65 Z868 65) 85),Z1788,(R (R (R Z2616 u52 52) u59 59) u179 179),Z3635⟩,⟨(R u85 Z1068 85),(R u101 Z1941 101),Z2793,Z3984⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4017 u20 20),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1111 85),(R u101 Z2000 101),Z2830⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z4129,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,(R u91 Z1368 91),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u57 Z3111 57)⟩,⟨Z618,(R u91 Z1597 91),Z2435,(R Z3313 u96 96)⟩,⟨Z933,(R (R Z1840 u44 44) u164 164),Z2679,Z3817⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4038,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1170 85),Z2034,Z2862⟩,⟨⟨Z405,Z4145,Z405,Z405⟩,Z1436,(R u101 Z2311 101),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u79 Z759 79),(R u37 (R u1 Z1678 1) 37),(R Z2484 u108 108),Z3372⟩,⟨Z1016,(R u37 Z1882 37),Z2696,Z3908⟩⟩,⟨⟨⟨(R Z139 u75 75),Z4086,(R Z139 u75 75),(R Z139 u75 75)⟩,(R Z1229 u96 96),Z2056,Z2901⟩,⟨⟨(R u14 Z471 14),Z4161,(R u14 Z471 14),(R u14 Z471 14)⟩,(R u85 Z1490 85),(R u106 Z2361 106),Z3225⟩,⟨(R u32 Z796 32),(R u106 Z1756 106),Z2580,Z3521⟩,⟨Z1039,(R u37 Z1911 37),Z2766,Z3931⟩⟩,⟨⟨⟨Z179,Z4102,Z179,Z179⟩,Z1305,(R u106 Z2150 106),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨Z566,(R u14 Z1519 14),Z2409,(R Z3258 u123 123)⟩,⟨Z900,Z1798,Z2626,Z3661⟩,⟨Z1076,(R u37 Z1960 37),Z2797,Z3992⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4002,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u21 Z1083 21),(R u37 Z1972 37),Z2803⟩,⟨⟨Z184,Z4108,Z184,Z184⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R (R u106 Z2167 106) u108 108) u122 122),(R u121 Z2943 121)⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R (R Z1549 u78 78) u96 96),(R u79 Z2415 79),Z3291⟩,⟨Z920,Z1809,Z2639,Z3670⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4025 u20 20),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1131 21),Z2020,Z2840⟩,⟨⟨(R u79 Z335 79),Z4134,(R u79 Z335 79),(R u79 Z335 79)⟩,(R (R u91 (R Z1391 u75 75) 91) u123 123),(R (R (R Z2220 u75 75) u108 108) u123 123),(R u121 Z3137 121)⟩,⟨(R u14 Z672 14),(R u32 Z1614 32),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3318⟩,⟨(R u91 Z967 91),Z1848,Z2684,Z3825⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4044,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u32 Z1191 32),Z2045,(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨⟨(R u1 Z421 1),Z4150,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u21 Z1458 21),Z2329,Z3192⟩,⟨(R u79 (R Z775 u75 75) 79),Z1712,(R u57 Z2490 57),Z3447⟩,⟨Z1022,(R u101 Z1892 101),(R u37 (R u21 Z2710 21) 37),Z3914⟩⟩,⟨⟨⟨Z152,Z4091,Z152,Z152⟩,Z1235,Z2061,Z2907⟩,⟨⟨(R u106 Z495 106),Z4166,(R u106 Z495 106),(R u106 Z495 106)⟩,(R u32 Z1504 32),(R Z2379 u78 78),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z821,Z1771,(R Z2591 u122 122),Z3546⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1934 101),Z2771,Z3936⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4008,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1104 85),(R u101 Z1986 101),Z2812⟩,⟨⟨Z191,Z4112,Z191,Z191⟩,Z1328,Z2181,(R (R (R Z3099 u108 108) u122 122) u123 123)⟩,⟨Z603,(R u32 Z1557 32),Z2420,Z3296⟩,⟨Z924,Z1814,(R Z2645 u123 123),Z3703⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4029 u20 20),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1144 21),Z2025,Z2850⟩,⟨⟨Z372,Z4138,Z372,Z372⟩,(R u91 Z1423 91),(R u37 Z2278 37),Z3155⟩,⟨(R u14 Z688 14),(R (R (R u32 Z1630 32) u64 64) u160 160),Z2469,Z3323⟩,⟨(R u91 Z971 91),Z1867,Z2688,Z3895⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4048,(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z1205 u20 20),Z2049,Z2887⟩,⟨⟨(R u65 Z450 65),Z4154,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u85 Z1475 85),Z2343,Z3204⟩,⟨(R u32 (R u14 Z789 14) 32),(R Z1737 u42 42),Z2548,Z3496⟩,⟨Z1027,(R u101 Z1898 101),(R u101 (R u85 Z2736 85) 101),Z3921⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4095,(R Z164 u20 20),(R Z164 u20 20)⟩,(R u121 Z1268 121),(R Z2086 u42 42),Z2911⟩,⟨(R u106 Z505 106),(R u32 (R u14 Z1512 14) 32),Z2387,Z3241⟩,⟨(R u21 (R u1 Z847 1) 21),Z1782,Z2610,Z3612⟩,⟨(R u85 Z1064 85),(R u101 Z1938 101),Z2790,(R Z3981 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4014,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1108 85),(R u101 Z1996 101),Z2823⟩,⟨⟨Z286,Z4126,Z286,Z286⟩,(R Z1338 u122 122),(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R Z3104 u108 108) u122 122)⟩,⟨(R (R Z615 u75 75) u108 108),(R u91 Z1592 91),(R u79 Z2426 79),Z3304⟩,⟨Z929,Z1825,Z2676,Z3757⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4033 u20 20),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1159 85),Z2030,Z2856⟩,⟨⟨Z401,Z4142,Z401,Z401⟩,(R u91 Z1430 91),(R Z2299 u173 173),Z3168⟩,⟨(R (R u14 Z695 14) u142 142),(R u37 (R u1 Z1666 1) 37),Z2477,Z3351⟩,⟨Z981,(R u37 Z1873 37),Z2692,Z3904⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4083,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1220,Z2053,Z2896⟩,⟨⟨Z462,Z4158,Z462,Z462⟩,(R u85 Z1484 85),(R Z2350 u42 42),(R Z3209 u122 122)⟩,⟨(R u32 (R u14 Z793 14) 32),(R u106 Z1753 106),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3506⟩,⟨Z1036,(R u37 Z1907 37),Z2753,Z3927⟩⟩,⟨⟨⟨Z176,Z4099,Z176,Z176⟩,Z1288,(R u121 Z2102 121),(R u57 Z2926 57)⟩,⟨(R (R Z533 u15 15) u27 27),(R u32 (R u14 Z1516 14) 32),Z2399,Z3251⟩,⟨(R u85 (R u65 Z873 65) 85),Z1791,(R (R (R Z2618 u52 52) u59 59) u179 179),Z3639⟩,⟨(R u85 Z1069 85),Z1957,Z2794,Z3989⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4020 u20 20),Z35,Z35⟩,(R u85 Z1112 85),Z2011,Z2832⟩,⟨⟨(R (R Z322 u5 5) u15 15),Z4130,(R (R Z322 u5 5) u15 15),(R (R Z322 u5 5) u15 15)⟩,(R u91 Z1369 91),(R (R Z2196 u59 59) u171 171),(R u57 Z3112 57)⟩,⟨(R (R Z644 u5 5) u15 15),(R u91 (R u79 Z1598 79) 91),Z2437,(R Z3314 u96 96)⟩,⟨Z934,(R (R (R Z1842 u44 44) u52 52) u164 164),Z2680,Z3820⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4040,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1171 85),Z2035,Z2863⟩,⟨⟨Z406,Z4146,Z406,Z406⟩,Z1440,(R u101 Z2316 101),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u79 Z760 79),(R u101 (R u65 Z1692 65) 101),Z2485,Z3380⟩,⟨Z1017,(R u37 (R Z1888 u5 5) 37),Z2697,Z3909⟩⟩,⟨⟨⟨Z141,Z4087,Z141,Z141⟩,(R Z1230 u96 96),Z2057,Z2902⟩,⟨⟨Z473,Z4162,Z473,Z473⟩,(R u85 Z1493 85),(R u106 Z2366 106),Z3226⟩,⟨(R u32 Z797 32),(R u106 Z1758 106),Z2583,Z3522⟩,⟨Z1040,(R u37 Z1913 37),Z2767,Z3932⟩⟩,⟨⟨⟨Z180,Z4104,Z180,Z180⟩,(R (R Z1309 u28 28) u154 154),(R u106 Z2152 106),(R u121 Z2939 121)⟩,⟨Z567,(R u14 Z1520 14),Z2411,(R Z3259 u123 123)⟩,⟨Z901,Z1799,Z2627,Z3663⟩,⟨(R u21 Z1077 21),(R u37 Z1961 37),Z2798,Z3994⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4004,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1084 21),(R u37 Z1974 37),Z2804⟩,⟨⟨Z185,Z4109,Z185,Z185⟩,Z1322,(R (R u106 Z2168 106) u122 122),(R u121 Z2944 121)⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R (R Z1550 u78 78) u96 96),Z2416,Z3292⟩,⟨Z921,Z1810,(R Z2641 u123 123),Z3689⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4026 u20 20),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1133 21),Z2022,Z2841⟩,⟨⟨(R u79 Z343 79),Z4135,(R u79 Z343 79),(R u79 Z343 79)⟩,(R (R u91 (R Z1392 u75 75) 91) u123 123),(R (R (R Z2221 u75 75) u108 108) u123 123),(R u121 Z3138 121)⟩,⟨(R u14 Z682 14),(R u32 Z1620 32),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3319⟩,⟨Z968,Z1851,Z2685,Z3854⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4045,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u32 Z1196 32),Z2046,(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨⟨(R u65 Z437 65),Z4151,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u21 Z1461 21),Z2332,Z3193⟩,⟨(R u79 (R Z776 u75 75) 79),Z1724,(R u121 Z2516 121),Z3488⟩,⟨Z1024,(R u101 Z1894 101),(R u37 (R u21 Z2716 21) 37),Z3915⟩⟩,⟨⟨⟨Z156,Z4092,Z156,Z156⟩,(R u57 Z1242 57),Z2064,Z2908⟩,⟨⟨Z499,Z4167,Z499,Z499⟩,Z1507,Z2382,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z830,Z1773,(R Z2592 u122 122),Z3547⟩,⟨(R u85 Z1060 85),(R u101 Z1935 101),Z2776,Z3937⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4010,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1105 85),(R u101 Z1987 101),Z2813⟩,⟨⟨(R u14 Z262 14),Z4113,(R u14 Z262 14),(R u14 Z262 14)⟩,Z1331,Z2183,(R (R Z3100 u122 122) u123 123)⟩,⟨(R Z612 u75 75),(R u32 Z1562 32),(R u79 Z2421 79),Z3298⟩,⟨Z925,Z1817,(R Z2646 u123 123),Z3746⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4030 u20 20),(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1154 u151 151),Z2026,Z2851⟩,⟨⟨(R Z379 u136 136),Z4139,(R Z379 u136 136),(R Z379 u136 136)⟩,(R u91 Z1424 91),(R u37 Z2281 37),Z3158⟩,⟨(R u14 Z690 14),(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),Z2470,Z3325⟩,⟨Z972,(R Z1868 u108 108),Z2689,Z3899⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4049,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1214,Z2050,Z2888⟩,⟨⟨(R Z455 u75 75),Z4155,(R Z455 u75 75),(R Z455 u75 75)⟩,(R u85 Z1478 85),(R u14 Z2344 14),(R Z3205 u122 122)⟩,⟨(R u14 Z790 14),(R u106 Z1749 106),Z2560,Z3500⟩,⟨Z1029,(R u101 (R Z1904 u69 69) 101),(R u101 (R u85 Z2742 85) 101),(R Z3922 u20 20)⟩⟩,⟨⟨⟨Z172,Z4096,Z172,Z172⟩,(R u121 Z1271 121),(R u121 (R u106 Z2093 106) 121),(R u57 Z2923 57)⟩,⟨(R Z506 u78 78),(R u32 Z1513 32),Z2388,Z3245⟩,⟨(R u21 (R u1 Z849 1) 21),Z1783,Z2613,Z3613⟩,⟨(R u85 Z1065 85),(R u101 Z1939 101),Z2791,(R Z3982 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4015,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1109 85),(R u101 Z1997 101),Z2824⟩,⟨⟨Z292,Z4127,Z292,Z292⟩,(R Z1339 u122 122),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3105⟩,⟨(R (R Z616 u75 75) u108 108),(R u79 Z1595 79),(R u79 Z2427 79),Z3307⟩,⟨Z930,Z1831,Z2677,Z3810⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4036,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1166 85),Z2031,Z2858⟩,⟨⟨Z402,Z4143,Z402,Z402⟩,Z1434,(R u101 Z2304 101),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R (R u14 Z697 14) u142 142),(R u37 (R u1 Z1672 1) 37),(R Z2482 u108 108),Z3352⟩,⟨(R u91 Z982 91),(R u37 Z1875 37),Z2693,Z3905⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4084,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1221,Z2054,Z2897⟩,⟨⟨(R u14 Z465 14),Z4159,(R u14 Z465 14),(R u14 Z465 14)⟩,(R u85 Z1487 85),(R u106 Z2356 106),(R Z3210 u122 122)⟩,⟨(R u32 Z794 32),Z1754,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3517⟩,⟨Z1037,(R u37 Z1908 37),Z2764,Z3928⟩⟩,⟨⟨⟨Z177,Z4100,Z177,Z177⟩,Z1293,(R u121 Z2106 121),(R u57 Z2927 57)⟩,⟨(R (R Z538 u15 15) u27 27),(R u14 Z1517 14),(R Z2406 u15 15),Z3252⟩,⟨(R u85 (R u65 Z875 65) 85),Z1796,(R (R (R Z2619 u52 52) u59 59) u179 179),Z3641⟩,⟨(R u85 Z1073 85),Z1958,Z2795,Z3990⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z4021 u20 20),(R u1 Z36 1),(R u1 Z36 1)⟩,Z1128,Z2016,Z2837⟩,⟨⟨(R u79 Z331 79),Z4131,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u91 Z1372 91),Z2207,(R u57 Z3117 57)⟩,⟨(R u79 Z656 79),(R u79 Z1599 79),Z2439,(R Z3315 u96 96)⟩,⟨Z936,(R (R (R Z1843 u44 44) u52 52) u164 164),Z2681,Z3821⟩⟩,⟨⟨⟨Z87,Z4041,Z87,Z87⟩,Z1180,Z2042,Z2869⟩,⟨⟨(R u1 Z408 1),Z4147,(R u1 Z408 1),(R u1 Z408 1)⟩,(R Z1446 u96 96),(R u101 Z2320 101),Z3186⟩,⟨(R u79 (R Z771 u75 75) 79),(R u101 (R u65 Z1698 65) 101),(R Z2486 u108 108),Z3384⟩,⟨Z1019,(R u101 Z1889 101),Z2698,Z3910⟩⟩,⟨⟨⟨Z146,Z4088,Z146,Z146⟩,(R Z1232 u96 96),Z2058,Z2903⟩,⟨⟨(R u14 Z476 14),Z4163,(R u14 Z476 14),(R u14 Z476 14)⟩,Z1500,(R u106 Z2367 106),Z3227⟩,⟨(R u79 Z808 79),Z1761,Z2586,Z3524⟩,⟨Z1041,(R Z1931 u166 166),Z2768,Z3933⟩⟩,⟨⟨⟨Z181,Z4105,Z181,Z181⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u106 Z2161 106),(R u121 Z2940 121)⟩,⟨Z570,Z1533,(R u79 Z2412 79),(R Z3260 u123 123)⟩,⟨Z903,Z1800,Z2630,Z3665⟩,⟨(R u21 Z1078 21),(R u37 Z1969 37),Z2799,Z3998⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
