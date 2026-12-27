import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s2696165 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 16912449571) (lf 155653) (lf 155653)) (lf 16040452263) (lf 12396716465226540220432) (lf 1859763)) (node (node (lf 6493974569610265067656) (lf 125358687682646) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12416508055) (lf 1843417) (lf 3547567)) (node (lf 120409073901723) (lf 12953575599) (lf 122610245099679) (lf 3162443)) (node (lf 26940786663461) (lf 14564335815) (lf 68727060930605) (lf 3416479))) (node (node (node (lf 872488965) (lf 12080144436) (lf 872488965) (lf 872488965)) (lf 62126769446929) (lf 6107619411) (lf 16980598971)) (node (node (lf 12013723795) (lf 138553766936676) (lf 12013723795) (lf 12013723795)) (lf 1531963) (lf 53332555817045) (lf 3326235)) (node (lf 123705863954577) (lf 141300197744817) (lf 141302345474209) (lf 3424599)) (node (lf 828759099802173576) (lf 1794253) (lf 1957999) (lf 105562780467216))) (node (node (node (lf 4764917767) (lf 125357211287616) (lf 4764917767) (lf 4764917767)) (lf 1466419) (lf 1531274456545656852) (lf 1153060609606910172)) (node (lf 3556941829) (lf 4094124085) (lf 139103322218715) (lf 3162411)) (node (lf 29139809902597) (lf 1859779) (lf 130307497681093) (lf 3457381)) (node (lf 1053944579064430754) (lf 7315628109) (lf 62129856946257) (lf 117658348077086))) (node (node (node (lf 9740061023700435124228) (lf 1925187) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 11363464594523139899412) (lf 119311441649815) (lf 17248952513)) (node (lf 10671546515) (lf 139101174472885) (lf 6510338135) (lf 3277119)) (node (lf 8412526040113556504708) (lf 56630687948871) (lf 130857387475110) (lf 3408241)) (node (lf 15906349229) (lf 5302181903) (lf 1153054011731837136) (lf 1597603)))) (node (node (node (node (lf 9518817198302440767492) (lf 11274838056) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1450033) (lf 15101206733) (lf 2097368)) (node (node (lf 7674638256168252850312) (lf 131955757547606) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 101167016493206) (lf 8255152219) (lf 3326217)) (node (lf 1279072875734843412) (lf 12819226783) (lf 1008928926440472734) (lf 3342667)) (node (lf 10920688686960707141640) (lf 118761216065732) (lf 110016824881924623630434348) (lf 3539325))) (node (node (node (lf 4630814725) (lf 123157382692916) (lf 4630814725) (lf 4630814725)) (lf 132503030849705) (lf 14295916691) (lf 1711436586065690716)) (node (node (lf 1220629) (lf 138553901154406) (lf 1220629) (lf 1220629)) (lf 4228341787) (lf 8389369947) (lf 3522845)) (node (lf 123158188531856) (lf 9445602264933595545776) (lf 9445746397715736690848) (lf 3211615)) (node (lf 876591) (lf 1925327) (lf 7584211023) (lf 123154966773776))) (node (node (node (lf 10134560903) (lf 131954281152576) (lf 10134560903) (lf 10134560903)) (lf 1482931) (lf 121510599237781) (lf 1153060608667254972)) (node (lf 117110136283269) (lf 68723839311925) (lf 139103322218701) (lf 3309867)) (node (lf 55528894275589) (lf 11953868503918561476612) (lf 129757741613220) (lf 3408231)) (node (lf 7315267629) (lf 14027432077) (lf 1657386792662171728) (lf 10604077086))) (node (node (node (lf 11342520453) (lf 16107724912) (lf 11342520453) (lf 11342520453)) (lf 103915996995733) (lf 972895731106496662) (lf 3187075)) (node (lf 118208171532423) (lf 1135012671898730676) (lf 6376087639) (lf 3440961)) (node (lf 56627600613383) (lf 14430101703) (lf 909419) (lf 3506545)) (node (lf 3288719399) (lf 16040730831) (lf 1153054011597390000) (lf 14362632278)))) (node (node (node (node (lf 1597573) (lf 123156577386536) (lf 1597573) (lf 1597573)) (lf 62126769446959) (lf 15101206673) (lf 17181638840)) (node (node (lf 1812127763) (lf 15033262176) (lf 1812127763) (lf 1812127763)) (lf 12416622761) (lf 14832853203) (lf 3277079)) (node (lf 10551960982613777399822) (lf 1441187619047702576) (lf 193520556818524) (lf 3375445)) (node (lf 1333091880732491784) (lf 118761216065672) (lf 132507057823917) (lf 3441023))) (node (node (node (lf 11074117765) (lf 15772057652) (lf 11074117765) (lf 11074117765)) (lf 106114751766673) (lf 8043744303020015894674) (lf 14020088513050138345532)) (node (node (lf 3556941843) (lf 16913358972) (lf 3556941843) (lf 3556941843)) (lf 16845889723) (lf 68725987057741) (lf 3227943)) (node (lf 811043) (lf 1597507) (lf 8634112179769926238370) (lf 3440993)) (node (lf 1417379) (lf 1679437) (lf 110620845065368920025317422) (lf 138548129792016))) (node (node (node (lf 13355901063) (lf 14362001475) (lf 13355901063) (lf 13355901063)) (lf 1466515) (lf 972894631594852500) (lf 210014909087838)) (node (lf 116560313360516) (lf 4094074925) (lf 1135030266232520908) (lf 3277107)) (node (lf 99517145063557) (lf 13758931077) (lf 1612349146651181094) (lf 3539303)) (node (lf 7315234829) (lf 15906480269) (lf 1657386792661942320) (lf 11274616867))) (node (node (node (lf 9887797121270329483268) (lf 123159530176596) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 846777897163571364) (lf 14564384981) (lf 3260675)) (node (lf 1543675913) (lf 35738356244511) (lf 6376054815) (lf 3547567)) (node (lf 11745435815) (lf 14430036103) (lf 1958123) (lf 3424627)) (node (lf 3154436111) (lf 16040845519) (lf 811091) (lf 15302156388)))) (node (node (node (node (lf 1335443) (lf 15771959336) (lf 1335443) (lf 1335443)) (lf 62126769446957) (lf 1728595) (lf 8389615675)) (node (node (lf 10403094675) (lf 126459138850916) (lf 10403094675) (lf 10403094675)) (lf 1515689) (lf 14698569883) (lf 3473689)) (node (lf 8191075032088930599054) (lf 175926223028272) (lf 141302345490653) (lf 3490133)) (node (lf 6789194545579406164104) (lf 745551) (lf 139104127590573) (lf 9663963152))) (node (node (node (lf 1543577607) (lf 13087801408) (lf 1543577607) (lf 1543577607)) (lf 132504104607889) (lf 1531274456545771588) (lf 141304224768189)) (node (lf 696341) (lf 1548349) (lf 6241820749) (lf 3424553)) (node (lf 1859747) (lf 811075) (lf 1603340847750594628) (lf 3539297)) (node (lf 1532079) (lf 5436448781) (lf 1080995317913796814) (lf 105563719991326))) (node (node (node (lf 1140924423) (lf 15301640259) (lf 1140924423) (lf 1140924423)) (lf 11363464594523139899412) (lf 1540282755446358086) (lf 17249050865)) (node (lf 2080563207) (lf 106115557187765) (lf 53332690034775) (lf 3473717)) (node (lf 125906229436549) (lf 125908377247941) (lf 131407143297191) (lf 3211631)) (node (lf 12684992677) (lf 6376005711) (lf 141303419363537) (lf 12885426211))) (node (node (node (lf 927837190414786694) (lf 15772319828) (lf 927837190414786694) (lf 927837190414786694)) (lf 846777897163456660) (lf 1777879) (lf 3416479)) (node (lf 18790662152) (lf 4362592287) (lf 123710025195679) (lf 3211591)) (node (lf 15503581351) (lf 8486466157489704943750) (lf 68727060930661) (lf 3187075)) (node (lf 11879702695) (lf 53331750412305) (lf 2056419) (lf 1335403))))) (node (node (node (node (node (lf 286725) (lf 16912769148) (lf 286725) (lf 286725)) (lf 12819226767) (lf 15101206735) (lf 1728691)) (node (node (lf 7674566190327676371080) (lf 126458199326806) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12819161239) (lf 1794139) (lf 3358983)) (node (lf 6241345557) (lf 12953575583) (lf 122609976598687) (lf 3195211)) (node (lf 22542605918217) (lf 14027382921) (lf 68726792429645) (lf 3441021))) (node (node (node (lf 2483101701) (lf 13087703092) (lf 2483101701) (lf 2483101701)) (lf 91882494582086001678942224) (lf 5839151123) (lf 16846119099)) (node (node (lf 14161207443) (lf 15435915366) (lf 14161207443) (lf 14161207443)) (lf 4228358203) (lf 68725987057755) (lf 3391773)) (node (lf 123708011454623) (lf 141300197744801) (lf 9445746397716005191888) (lf 3473751)) (node (lf 385069) (lf 1925325) (lf 7584211047) (lf 13087408144))) (node (node (node (lf 4765048839) (lf 126456722931776) (lf 4765048839) (lf 4765048839)) (lf 3959857203) (lf 119311307530389) (lf 1153060609606910140)) (node (lf 5704687637) (lf 68723570860085) (lf 139103053766869) (lf 3195179)) (node (lf 55528894308389) (lf 1613893) (lf 129757741859012) (lf 3506533)) (node (lf 1417261) (lf 7315496973) (lf 62129856946225) (lf 123155906297886))) (node (node (node (lf 9731907719) (lf 1597547) (lf 9731907719) (lf 9731907719)) (lf 1387141674136010772) (lf 122609976533143) (lf 17248821441)) (node (lf 118208171532435) (lf 139100905971885) (lf 53332690001951) (lf 3350935)) (node (lf 1368103) (lf 56630687883271) (lf 1071983720075411622) (lf 3441009)) (node (lf 15906218125) (lf 7449862223) (lf 1153054011731837104) (lf 14227767331)))) (node (node (node (node (lf 1106053) (lf 13087604776) (lf 1106053) (lf 1106053)) (lf 35737416622121) (lf 16174948557) (lf 2097336)) (node (node (lf 7674638256168252833928) (lf 138552827412566) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 104465954029718) (lf 6241869851) (lf 3293453)) (node (lf 1279072875734794252) (lf 864796144299262110) (lf 1843297) (lf 3178833)) (node (lf 1333091880732508196) (lf 972891882010476680) (lf 110016824868412175078228012) (lf 3359103))) (node (node (node (lf 10000343173) (lf 125356405981236) (lf 10000343173) (lf 10000343173)) (lf 106114751783057) (lf 14698602707) (lf 1711436586065690684)) (node (node (lf 172051) (lf 16107044971) (lf 172051) (lf 172051)) (lf 12819341499) (lf 53332555767885) (lf 3359007)) (node (lf 303139) (lf 9445602264933595545760) (lf 1859683) (lf 3318163)) (node (lf 876603) (lf 1794243) (lf 7584210991) (lf 9664552976))) (node (node (node (lf 11208302727) (lf 138551351017536) (lf 11208302727) (lf 11208302727)) (lf 12550840499) (lf 121510330671253) (lf 8255299647)) (node (lf 98966046916740) (lf 4362575917) (lf 139103053717709) (lf 3326251)) (node (lf 99517413531813) (lf 11953940561512599404548) (lf 1892455) (lf 3424615)) (node (lf 4094009381) (lf 14832738501) (lf 1657386792662171696) (lf 15771877406))) (node (node (node (lf 11342585993) (lf 16912449603) (lf 11342585993) (lf 11342585993)) (lf 103916265447589) (lf 999917878962077846) (lf 3195139)) (node (lf 14429708439) (lf 1135012671898730668) (lf 52232909938719) (lf 3473729)) (node (lf 10846892702916925472774) (lf 15503843527) (lf 876643) (lf 3539313)) (node (lf 4228259887) (lf 14966972615) (lf 1007715) (lf 15033172003)))) (node (node (node (node (lf 1204359) (lf 125355600674856) (lf 1204359) (lf 1204359)) (lf 35737416605737) (lf 16174948497) (lf 2056315)) (node (node (lf 5570224147) (lf 15772418144) (lf 5570224147) (lf 5570224147)) (lf 1515701) (lf 16846135515) (lf 3375385)) (node (lf 10551960982613777367054) (lf 1441187619047702576) (lf 1585320401457348688) (lf 3391829)) (node (lf 97318121824421) (lf 118761216049288) (lf 139104396091597) (lf 3473791))) (node (node (node (lf 11074183301) (lf 131953475846196) (lf 11074183301) (lf 11074183301)) (lf 106114751733905) (lf 1744981) (lf 1711436585126035516)) (node (node (lf 46732801122323) (lf 138554572243056) (lf 46732801122323) (lf 46732801122323)) (lf 12550824091) (lf 6510321741) (lf 3309863)) (node (lf 1351843) (lf 565315) (lf 1876069) (lf 3473761)) (node (lf 1532077) (lf 5436448837) (lf 132507192058063) (lf 10940039198))) (node (node (node (lf 13356032135) (lf 14362894422) (lf 13356032135) (lf 13356032135)) (lf 1482805) (lf 990910679573102740) (lf 210014909087806)) (node (lf 1237015) (lf 68723570810925) (lf 1135028616763703500) (lf 3375413)) (node (lf 125906229469349) (lf 15369674949) (lf 1612345298024710182) (lf 3178861)) (node (lf 11879686309) (lf 8707854109071898083468) (lf 1657386792527724592) (lf 11275624488))) (node (node (node (lf 112159850864772) (lf 125358553464916) (lf 112159850864772) (lf 112159850864772)) (lf 846777897163571348) (lf 14564384981) (lf 3293443)) (node (lf 153933104447496) (lf 4362592315) (lf 6375989279) (lf 3178821)) (node (lf 11342766215) (lf 15503777927) (lf 1925347) (lf 3506547)) (node (lf 4228243471) (lf 16040714383) (lf 811059) (lf 15435874339)))) (node (node (node (node (lf 1597587) (lf 131952670539816) (lf 1597587) (lf 1597587)) (lf 35737416572945) (lf 5839167571) (lf 1007707)) (node (node (lf 12013707411) (lf 15301697636) (lf 12013707411) (lf 12013707411)) (lf 12953526453) (lf 16846119067) (lf 3490073)) (node (lf 8191210140627843104918) (lf 175926223011888) (lf 141302345490641) (lf 3539285)) (node (lf 828759099802173604) (lf 12175328519692063703106) (lf 139104127393965) (lf 10939924496))) (node (node (node (lf 4764803079) (lf 116561118134336) (lf 4764803079) (lf 4764803079)) (lf 7084346957107568115856) (lf 1531274456545771540) (lf 141304224653533)) (node (lf 3556941829) (lf 35738222026805) (lf 8389369941) (lf 3457321)) (node (lf 1351717) (lf 1614019) (lf 1603340847750594596) (lf 3375461)) (node (lf 1925295) (lf 6241755205) (lf 1080995317913600174) (lf 10603749406))) (node (node (node (lf 2751537159) (lf 15302418532) (lf 2751537159) (lf 2751537159)) (lf 1387141674136125476) (lf 1540282755446358038) (lf 17249050849)) (node (lf 5838725143) (lf 139101174472891) (lf 6510338139) (lf 3506485)) (node (lf 6641602578041397330052) (lf 125908377182341) (lf 130857387704518) (lf 3285391)) (node (lf 11611185293) (lf 7449747535) (lf 141303419363505) (lf 12886237248))) (node (node (node (lf 927837191354310790) (lf 131955623329876) (lf 927837191354310790) (lf 927837191354310790)) (lf 12416606375) (lf 15101272277) (lf 3449251)) (node (lf 18790645768) (lf 11732417495893935505438) (lf 123710025162959) (lf 3227975)) (node (lf 15503515783) (lf 14027382981) (lf 62129722662989) (lf 3219847)) (node (lf 12819243183) (lf 62128917192781) (lf 2056403) (lf 1925283))))) (node (node (node (node (node (lf 155655) (lf 98967321215016) (lf 155655) (lf 155655)) (lf 16040583343) (lf 16174948559) (lf 137454121795762)) (node (node (lf 7674638247921714299016) (lf 14362173526) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 104465954128038) (lf 6376104027) (lf 3383707)) (node (lf 6241624085) (lf 106115691307167) (lf 1008928926708973726) (lf 3244363)) (node (lf 26940786663433) (lf 14564253833) (lf 68726792429613) (lf 3473789))) (node (node (node (lf 4630585349) (lf 116560312827956) (lf 4630585349) (lf 4630585349)) (lf 106114751783081) (lf 14430150867) (lf 1135045110511911098)) (node (node (lf 14161240211) (lf 15772467302) (lf 14161240211) (lf 14161240211)) (lf 4094124059) (lf 6510321755) (lf 3440925)) (node (lf 105563922088080) (lf 106115557171377) (lf 8302034753247350751392) (lf 3490135)) (node (lf 368675) (lf 1695939) (lf 62129856897103) (lf 116557896908816))) (node (node (node (lf 79187223900077411688054791) (lf 12885778496) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 3557187603) (lf 121510330785989) (lf 1153060609606779068)) (node (lf 46732801122309) (lf 35738221977645) (lf 123709890928845) (lf 3244331)) (node (lf 55528088969221) (lf 55531042086981) (lf 129757741858980) (lf 3539301)) (node (lf 3288703013) (lf 14832771277) (lf 62129856716849) (lf 125354929586206))) (node (node (node (lf 11342520455) (lf 1925315) (lf 11342520455) (lf 11342520455)) (lf 101716973740197) (lf 999917878962176198) (lf 1157563658807279808)) (node (lf 14429642899) (lf 864795044787683500) (lf 6510338127) (lf 3375425)) (node (lf 25841275035655) (lf 12027664488512300269574) (lf 1925227) (lf 3457393)) (node (lf 8707709976289488437388) (lf 14027448519) (lf 1085498367919390896) (lf 14228414548)))) (node (node (node (node (lf 1204357) (lf 116559507521576) (lf 1204357) (lf 1204357)) (lf 62125695688745) (lf 14027432081) (lf 17181638840)) (node (node (lf 1204243) (lf 125359358771296) (lf 1204243) (lf 1204243)) (lf 104465551376534) (lf 6376087579) (lf 3326221)) (node (lf 1302559) (lf 1581121) (lf 53332690051153) (lf 3293521)) (node (lf 1333088032240467976) (lf 114362498449544) (lf 139104396091621) (lf 3383707))) (node (node (node (lf 11074084997) (lf 126455917625396) (lf 11074084997) (lf 11074084997)) (lf 106114751766697) (lf 14430134419) (lf 1711436586065559612)) (node (node (lf 3556941843) (lf 16108052592) (lf 3556941843) (lf 3556941843)) (lf 12685107355) (lf 68725987057749) (lf 3522847)) (node (lf 319523) (lf 9445602264933327044768) (lf 6913040483) (lf 3375457)) (node (lf 10994736881380318609442) (lf 1925339) (lf 7449927759) (lf 15771762704))) (node (node (node (lf 13355786375) (lf 14227767363) (lf 13355786375) (lf 13355786375)) (lf 12148170899) (lf 990910679573217476) (lf 8255168575)) (node (lf 116558232961156) (lf 68723839311917) (lf 1008927827197329612) (lf 3522863)) (node (lf 95119098552453) (lf 14295867589) (lf 61029808365639) (lf 3457383)) (node (lf 3020201997) (lf 15906480325) (lf 13577312605488510795824) (lf 131951999451166))) (node (node (node (lf 756683911430455428) (lf 16913031292) (lf 756683911430455428) (lf 756683911430455428)) (lf 103916265447573) (lf 999917328870719638) (lf 3227907)) (node (lf 14429642887) (lf 1135012671898681516) (lf 6376087583) (lf 3506497)) (node (lf 10847144904496058220550) (lf 13893165191) (lf 1007723) (lf 3359091)) (node (lf 7449485359) (lf 16040714439) (lf 1007699) (lf 15033720928)))) (node (node (node (node (lf 1335431) (lf 126455112319016) (lf 1335431) (lf 1335431)) (lf 62125695672361) (lf 132506252353681) (lf 1024123)) (node (node (lf 3422773267) (lf 131956428636256) (lf 3422773267) (lf 3422773267)) (lf 12953526441) (lf 14832853147) (lf 3408153)) (node (lf 105014166282391) (lf 175926223028284) (lf 193520556818512) (lf 3424597)) (node (lf 101716168335525) (lf 647245) (lf 139104396091565) (lf 3506559))) (node (node (node (lf 13221666949) (lf 138550545711156) (lf 13221666949) (lf 13221666949)) (lf 132504104607913) (lf 51132995625029) (lf 141304224768237)) (node (lf 172037) (lf 16845856923) (lf 8389402717) (lf 3375401)) (node (lf 1368227) (lf 581699) (lf 55531981545509) (lf 3490145)) (node (lf 1925293) (lf 6241787981) (lf 132507192058031) (lf 92369580261406))) (node (node (node (lf 7305658333200028598407) (lf 15033172035) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 33538661834789) (lf 1761367) (lf 210014908956734)) (node (lf 2080563219) (lf 8389107765) (lf 1135030266232471756) (lf 3391797)) (node (lf 125905424130181) (lf 14295801989) (lf 1612349146650951718) (lf 3309933)) (node (lf 12685025453) (lf 1695823) (lf 141303419363565) (lf 12080021539))) (node (node (node (lf 112161729912964) (lf 126458065109076) (lf 112161729912964) (lf 112161729912964)) (lf 828761849185206420) (lf 15101272279) (lf 3326211)) (node (lf 18790662164) (lf 35738356146207) (lf 105784551419033653416149022) (lf 3227973)) (node (lf 15503532199) (lf 127008023109831) (lf 2056427) (lf 3252619)) (node (lf 7449600047) (lf 1712209) (lf 679987) (lf 15436374118)))) (node (node (node (node (lf 873787397950718084) (lf 138549740404776) (lf 873787397950718084) (lf 873787397950718084)) (lf 62126769446953) (lf 6107603027) (lf 1007675)) (node (node (lf 14161191059) (lf 15772450916) (lf 14161191059) (lf 14161191059)) (lf 12416622761) (lf 9224371956933029675162) (lf 3522841)) (node (lf 8191210140077751713934) (lf 141300197744829) (lf 123709890961617) (lf 3359063)) (node (lf 792726454291169416) (lf 1695949) (lf 8855504637150434525356) (lf 92368640737296))) (node (node (node (lf 1543626759) (lf 117660629778496) (lf 1543626759) (lf 1543626759)) (lf 8855301943827497320616) (lf 1531270608053633044) (lf 141304224653501)) (node (lf 5704425477) (lf 4362575931) (lf 8389369933) (lf 3506473)) (node (lf 29140078370853) (lf 1630403) (lf 1603336999258325028) (lf 3391845)) (node (lf 1532067) (lf 7315497029) (lf 1076488969238724782) (lf 13087522846))) (node (node (node (lf 2751537157) (lf 15435874371) (lf 2751537157) (lf 2751537157)) (lf 1387141674136125460) (lf 1540278906820018198) (lf 17249050817)) (node (lf 5838659591) (lf 139100906021045) (lf 53332690034719) (lf 3522869)) (node (lf 8412490009117514285188) (lf 8412670172895966150788) (lf 130857387704486) (lf 3342703)) (node (lf 15906218149) (lf 6375989319) (lf 141303419347153) (lf 548899))) (node (node (node (lf 44533509398541) (lf 138552693194836) (lf 44533509398541) (lf 44533509398541)) (lf 12819308711) (lf 15101272277) (lf 3482023)) (node (lf 10404369013426501148690) (lf 12953575611) (lf 123710025162911) (lf 3293511)) (node (lf 8486285992611741450374) (lf 14564253893) (lf 62129722662957) (lf 3375485)) (node (lf 16040468655) (lf 53331750395921) (lf 2056371) (lf 16107044899))))) (node (node (node (node (node (lf 286727) (lf 105564391079976) (lf 286727) (lf 286727)) (lf 16040452239) (lf 14027448465) (lf 17248755897)) (node (node (lf 7674638256168252850316) (lf 15772336214) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 104465954128022) (lf 6241869907) (lf 3178761)) (node (lf 1279055281267048460) (lf 12819325087) (lf 1008928926708908190) (lf 3293515)) (node (lf 26940786647049) (lf 14564335813) (lf 110016382146554406048989228) (lf 3506557))) (node (node (node (lf 4630683653) (lf 117659824472116) (lf 4630683653) (lf 4630683653)) (lf 97318524493969) (lf 14698586323) (lf 2072701)) (node (node (lf 7748434236364146507923) (lf 131956831289446) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 4228341811) (lf 68725718605909) (lf 3490077)) (node (lf 123158188531870) (lf 141300197695665) (lf 9445746397716005191840) (lf 3539287)) (node (lf 483373) (lf 1794255) (lf 62129856897071) (lf 117657408552976))) (node (node (node (lf 9597689991) (lf 15772155968) (lf 9597689991) (lf 9597689991)) (lf 11289668610479358230546) (lf 121510599237829) (lf 1139548160517701820)) (node (lf 117110136283283) (lf 4362575925) (lf 139103322218709) (lf 3260715)) (node (lf 55528894341157) (lf 55531042021381) (lf 125909249589412) (lf 3359079)) (node (lf 4094042157) (lf 15906513101) (lf 62129722499121) (lf 126454441230366))) (node (node (node (lf 9731907717) (lf 16107044931) (lf 9731907717) (lf 9731907717)) (lf 103915996995749) (lf 999917878962176150) (lf 3162371)) (node (lf 10671546503) (lf 9298023808194401697964) (lf 6510338079) (lf 3408193)) (node (lf 56628003282983) (lf 12027736546106338197510) (lf 893035) (lf 3482023)) (node (lf 1433647) (lf 14966989007) (lf 1153054011731607728) (lf 14362001443)))) (node (node (node (node (lf 1335429) (lf 117659019165736) (lf 1335429) (lf 1335429)) (lf 35737416622097) (lf 16175079633) (lf 1769656)) (node (node (lf 1543675923) (lf 126458870415456) (lf 1543675923) (lf 1543675923)) (lf 12953526453) (lf 14967087323) (lf 3211543)) (node (lf 10551960982613777399830) (lf 35738356260913) (lf 1585320401457348688) (lf 3342673)) (node (lf 1333091880732508168) (lf 118760544960648) (lf 132507057823949) (lf 3408255))) (node (node (node (lf 13221568645) (lf 12080472116) (lf 13221568645) (lf 13221568645)) (lf 132503030833321) (lf 14698569875) (lf 14020088513050138345532)) (node (node (lf 5704425491) (lf 16912449643) (lf 5704425491) (lf 5704425491)) (lf 16845873339) (lf 6510321749) (lf 3211559)) (node (lf 417827) (lf 9445602263833815416992) (lf 15504023779) (lf 3408225)) (node (lf 1433773) (lf 1053962173398220994) (lf 7449927727) (lf 131951059927056))) (node (node (node (lf 11208417415) (lf 14228676692) (lf 11208417415) (lf 11208417415)) (lf 1532083) (lf 990910679573217428) (lf 7449862207)) (node (lf 116560313360530) (lf 8389140541) (lf 1135030266232520916) (lf 3211569)) (node (lf 125905692598437) (lf 15369609413) (lf 1612349146651181126) (lf 3506535)) (node (lf 7315365933) (lf 15906611405) (lf 13577312605488510795824) (lf 138549069316126))) (node (node (node (lf 1140957189) (lf 117661971955796) (lf 1140957189) (lf 1140957189)) (lf 101716973625493) (lf 123709622509781) (lf 3252619)) (node (lf 963857191810515078) (lf 1564735) (lf 6376054863) (lf 3522881)) (node (lf 10847144907794593103878) (lf 15503909063) (lf 1941739) (lf 3391859)) (node (lf 4228243495) (lf 13893165199) (lf 1007667) (lf 15301640227)))) (node (node (node (node (lf 1597575) (lf 11275165736) (lf 1597575) (lf 1597575)) (lf 35737416605713) (lf 8855446076609906966672) (lf 8389615707)) (node (node (lf 10134659219) (lf 138553498501216) (lf 10134659219) (lf 10134659219)) (lf 1581241) (lf 16846151899) (lf 3424537)) (node (lf 105014031999119) (lf 1441187619047702576) (lf 193520556802128) (lf 3473749)) (node (lf 101716168319113) (lf 745549) (lf 139104127590605) (lf 3539327))) (node (node (node (lf 13221798021) (lf 12885450816) (lf 13221798021) (lf 13221798021)) (lf 132503030800529) (lf 51132995510293) (lf 141304224768221)) (node (lf 434197) (lf 9224227824150620029082) (lf 68725718556749) (lf 3408169)) (node (lf 1466531) (lf 680003) (lf 59930162274341) (lf 3514795)) (node (lf 1433763) (lf 7315529805) (lf 131407143362735) (lf 98966650126366))) (node (node (node (lf 1122313) (lf 15033983072) (lf 1122313) (lf 1122313)) (lf 33538661834773) (lf 52232641372183) (lf 210014103650366)) (node (lf 5838659603) (lf 8389107757) (lf 1826911) (lf 3424565)) (node (lf 125906229502117) (lf 15369543813) (lf 127008828350631) (lf 3342701)) (node (lf 15906250925) (lf 5436465223) (lf 132507192107217) (lf 12080930868))) (node (node (node (lf 87420906365063) (lf 14227955796) (lf 87420906365063) (lf 87420906365063)) (lf 846776247694688404) (lf 15101272279) (lf 3350935)) (node (lf 153933104447496) (lf 4362592303) (lf 123710025195735) (lf 3293509)) (node (lf 127004935774343) (lf 127008023044231) (lf 1941613) (lf 3449251)) (node (lf 91277957943850287122137102) (lf 62128917192783) (lf 1666398938913718322) (lf 876579)))) (node (node (node (node (lf 1089541) (lf 105565196386356) (lf 1089541) (lf 1089541)) (lf 62125695639569) (lf 5704933395) (lf 16980599003)) (node (node (lf 10403111059) (lf 131956697071716) (lf 10403111059) (lf 10403111059)) (lf 12953526441) (lf 1810525) (lf 3293467)) (node (lf 106113677910161) (lf 106115691389105) (lf 141302345474257) (lf 3408215)) (node (lf 828755251310133384) (lf 1679555) (lf 9298240007368015970476) (lf 98965710602256))) (node (node (node (lf 2617434119) (lf 123158187999296) (lf 2617434119) (lf 2617434119)) (lf 8855301943827497320592) (lf 12544200348022960848916) (lf 141304224522429)) (node (lf 5704687637) (lf 68723839311931) (lf 123709890978005) (lf 3522857)) (node (lf 55528357437477) (lf 1728707) (lf 1603340847750348836) (lf 3424613)) (node (lf 1925307) (lf 5167947789) (lf 1974385) (lf 116558836432926))) (node (node (node (lf 2751602697) (lf 15436636262) (lf 2751602697) (lf 2751602697)) (lf 1387137825643986964) (lf 1540282755446259734) (lf 17248952545)) (node (lf 10256777031044682629126) (lf 106115557138605) (lf 53332690001999) (lf 3211583)) (node (lf 8412526037914533249156) (lf 1630279) (lf 127008761233574) (lf 3375473)) (node (lf 12684992653) (lf 7449731143) (lf 141303419117745) (lf 1335363))) (node (node (node (lf 97317584773257) (lf 123159664394326) (lf 97317584773257) (lf 97317584773257)) (lf 12819308695) (lf 1777877) (lf 3514795)) (node (lf 102815008776339) (lf 106115691405471) (lf 123710025097375) (lf 3342663)) (node (lf 1384489) (lf 13356277897) (lf 68727060930637) (lf 3391869)) (node (lf 12819226791) (lf 62128917192721) (lf 1859795) (lf 16107462768))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x22d61b084df08b1 0x22de34b87770e61 0x2fc25680f50a22 0x22ee12482869173) (w 0x116a45ec6150ca9 0x17b421c48bf8836 0x17b432a48c18c52 0x23163c0873c9187)) (q (w 0x1c7422f48c78ec2 0x117a464c6930d0a 0x2fc12e48cb89c6 0x233e3c6871c919b) (w 0x1cbc468c7810efd 0x2356288862911a7 0x2246bc5830962 0x157246cc05b00ba))) (q (q (w 0x168c32948db8c02 0x237e467869291bb 0x17d422d48e188b6 0x19042fd844e91c7) (w 0x239e20d843a91cb 0x1df4474c78d0f15 0x13c4316865511d7 0xda423548ed8c2a)) (q (w 0x2e407948ef89f6 0x3241aa845091e3 0x23d6468876091e7 0x97247bc5c90c52) (w 0x23ee16388f9816e 0x36c46548fd8bea 0x1a143c586569197 0x24063c7865691ff)))) (q (q (q (w 0x240e32e865b107d 0x240c44b86631095 0xbfc18281c0920b 0xc16296854e85ff) (w 0x20ea483c47f1049 0x1e04351490988fe 0xc4447f86e48d47 0x24363c687109217)) (q (w 0x1ddc352490f8e3a 0x96612c810b0dae 0x1c0a488c7810dcd 0x1e3439649138ef6) (w 0x145448bc78b122b 0x1a143b685f69233 0x1a143c586548edb 0x1ddc36b491b8dca))) (q (q (w 0x247e3978512923b 0x1cb428a49218cf2 0x1d343b387229247 0x249e2f8853c924b) (w 0x1cbc494c7810e25 0x245648a871c9257 0x157a47fc8ff0e59 0x1cdc39a492d86de)) (q (w 0x1b52498c6ed125f 0x24d618889339222 0x24de33c86d504bd 0x1c4a49cc36f08d1) (w 0x185432849219242 0x24f63bb87149277 0x24fe085843f0d4a 0x1c6433f86db04bd))))) (q (q (q (q (w 0x250e27e84669283 0x1e524a2c5ed0ca1 0x1cbc28b49478cfe 0x11324a4c7130cf2) (w 0x1854329494b869a 0x253e373831a929b 0x22740e049518cf2 0x254e099814b02a6)) (q (w 0x18424aac37108d5 0x1e343724957853a 0x256e372831892b3 0x194c4aec78b0d0a) (w 0x25863c6877c92bf 0x258e374891d04c5 0x52c0e049658622 0x8b611681c092cf))) (q (q (w 0x14524b4c2ef0631 0x15dc323496b8e5e 0x17bc328496d893e 0x25c63c6875e92df) (w 0x163432449738e8e 0x1a9e33f86a692eb 0xe6c364872b0e0d 0x9341394977835a)) (q (w 0xbbc1434979818e 0x6b433b86ca92f7 0x25f646184588d97 0x25a24bfc5f30a79) (w 0x168c32b49698dd2 0x260e0e981c09303 0x1b6a4c2c7810da9 0x10f24c3c7190e6e)))) (q (q (q (w 0x1d9c38b49899282 0x14f421e898b8e82 0x263e1b88468931b 0x1e2a4c8c1750ac1) (w 0x257432b499392b2 0x265e499831a932b 0x1c624a4c9490881 0x180c23449998e6e)) (q (w 0x26762bb86489337 0x1cec4cfc78d0e8d 0x268e30d86549343 0x19524d2c6030511) (w 0x17d421e49a78bde 0x1b2636481ac9353 0x17444b8c9710f15 0x26b64b886529357))) (q (q (w 0x97a4d7c1770341 0x1e2c36a86550bde 0x1b9c4d8c6850cf2 0x153a4d9c3190dca) (w 0x168c4dac6850e8e 0x257446e49b78a5a 0x1ecc3de801c9373 0x26ee25a810a8f7b)) (q (w 0x26f609a81370511 0x9744dfc91d0f05 0x2dc25a82d50c5a 0x270e3bb87829383) (w 0x98c4e2c9bf0c59 0x8744cb8262938f 0x12d431649c98286 0x273644586151397)))))) (q (q (q (q (q (w 0x19744e649cf8cb2 0x273c44489c9107a 0x98c36b867b0f06 0x27360ba880f0286) (w 0xb1c445865d1079 0xf3c1d749cf85aa 0xcc2288453084e 0x151c0ca81dd02b6)) (q (w 0x273444083530a86 0x4d441380b7139e 0x2736304860f110e 0x19924e8c60f0526) (w 0x24cc12e49d38bca 0x18543c1862c93ab 0x185431649d78cf6 0x276e104831a93b3))) (q (q (w 0x27761fa80570725 0x6ec0dc84970c49 0x27862a2887293bf 0x1dfa4f1c6370c09) (w 0x279618a89119222 0x279e36a87810d6d 0xeba4f4c3530a8d 0x188c30249eb884e)) (q (w 0x12d44e2825a93db 0x11624e2c61505aa 0x1a1438e89ef89c2 0x27ce149860e93e3) (w 0x17d412e49f588fe 0x4ec36a826293ef 0x244c3ac49f98cf2 0x1c823acc5b10736)))) (q (q (q (w 0x27f63c889fb8eee 0xb1c18d49ff88b2 0x280e17c83189403 0x1b14502c7750cd9) (w 0x7742cf4a078012 0x702504c5430a8e 0x1ddc35c4a0b85c6 0x282e16e8a0a941b)) (q (w 0xe6c0048a050e09 0x283e469862c940b 0x259c13a4a118a2e 0x284e1ad8a0892cf) (w 0x1c1250ac77f0c55 0x17ac29d4a178eea 0x286e12482749433 0x150a4f8c9f10e21))) (q (q (w 0x50c29e45978b2e 0x287e48b8654943b 0x29a33ac6770ce9 0x17c429c424d849a) (w 0x19e4389873d0872 0xc1c0ec81c08cef 0x92445d827504e6 0x288612786048e7b)) (q (w 0xe4a511c7370e49 0x13842884a2580ce 0x28a60a1818a944f 0x1442515c24f0381) (w 0x116438e86850e5a 0x28be256841b145b 0x10ea518c6150c51 0xc52519c4af0186))))) (q (q (q (q (w 0x144251ac5111262 0x27943164a379256 0x24ce49983149473 0x283c2884a3b84ba) (w 0x179c0eb85e0941f 0x28fe2398608947b 0x11fc1c085e710f5 0x290e488862a9483)) (q (w 0x291e1648a458636 0x1824524c47f10dd 0x18ac2e085149497 0x1e2c3bf87350ca2) (w 0x1bb434286790cfe 0x293630a86e50dce 0xc6c10e847f1019 0x293648382c9149a))) (q (q (w 0x2932527c5810c55 0x1822526c90909c2 0x12d42884a519212 0x285252ac72d14a7) (w 0x178437385770cf2 0x11fc104887b0636 0x241c16483811482 0xa4c5268a510ab2)) (q (w 0x182452582970c2a 0x50c4f04a1582ea 0x19e436a825b0276 0x291c18d85770dce) (w 0x1a0434e49e18592 0x28561b78a148d3b 0x293610e8579148d 0x1452528c0d301f1)))) (q (q (q (w 0x1ec0444a5787fe 0x285650a860a80f7 0x1e0a52cc3f50a2d 0x18a42208a5b927a) (w 0x15142a385770686 0x18b42f6843a94bb 0x19fc3c1871914bf 0x19fe36b86db0cf6)) (q (w 0x1b5e337866d0011 0x17d433d87150875 0x19fc316825d0f06 0x15e42a188808e33) (w 0x27c421d4a618aee 0x7e419449f18836 0x17d421d4a6383fe 0x1b54389825f14cb))) (q (q (w 0x185416a871894cf 0x2854534c0bf095a 0x29b61fa85e094d7 0x106c516c4e11459) (w 0x12b41af836f104e 0x2986530888894df 0x29ac305829314dd 0x17c07c4a15942a)) (q (w 0x138427387c094d7 0x29c621589ec94df 0x29ce05f82c90e31 0x179253ac6cb0eb9) (w 0x29e61fa8a778aee 0xc5253dc3bd0c51 0x28ac1434a7d859e 0x110253fc13502f2))))))) (q (q (q (q (q (q (w 0x9241384a818152 0x2a1615886049507 0x4d40e08a7f049e 0x1a0435f4a8782f2) (w 0x1a0634086dc8d7f 0x18a2503ca070359 0xa4c50d4a898aee 0x2a3605f8a669517)) (q (w 0x110409d83430a8d 0x2a3e05f8713151a 0x17bc33fc67f04b9 0x29cc16480bf1523) (w 0x2a4e36281ac94e7 0x2a563148a5b0875 0x70254bc7050735 0x244431942d985b2))) (q (q (w 0x17f415789669533 0x17b431649678aea 0x19e4389877f0872 0x1d963b387649537) (w 0x145c2e98a9d8e66 0x7043108a20953f 0x4d42f38a3d03f2 0x1b543c08694947b)) (q (w 0x28a2551c0fb1543 0x1ae40c54aa5843a 0x1ae618c86e90cf6 0x9ca553c03304e5) (w 0x2fc12f4aa983b2 0x9c431c86049557 0x2abe1498a82955b 0x1512558c2931175)))) (q (q (q (w 0xb1c4e44ab38b32 0x2ade1a1843c956b 0x1a5255cc4af0a21 0x199c0044abb9252) (w 0x12bc22046678cd2 0x19e4389843a8cd3 0x12bc1af89f0957b 0xdbc4458abf8172)) (q (w 0x2b0e3b386ba9583 0x237c22e4ac58d32 0x1c944a38650958f 0x2b2620d89ee928f) (w 0x117a517c4e1145d 0xd7c5174acb81a6 0x2b363408aaa945f 0x2b3e06982ef1561))) (q (q (w 0x2b4621d8abb01e9 0x2b4e095812f1555 0xc0c191832100f5 0x1ec53e883c80f7) (w 0x17c55887a705de 0x1b9c07a80fb01a6 0x198441e407b8d2a 0x18a43168a61059e)) (q (w 0x1c4c3bf843b0bda 0xdac1be807b0cf2 0x203c3078381070a 0x14c0ba81790526) (w 0x29a441384ad0aae 0xdbc5608a15145e 0x19e43bf89d880f7 0x2e403d4a2f8dce))))) (q (q (q (q (w 0x1a143968ab880f7 0x106c27089ef0e3a 0xdbc1af883d14c3 0x2202534c07b0cba) (w 0x2fc5478a670286 0x1b9c4e7831a94cf 0x203c10e8a670cf2 0x1964444855702ea)) (q (w 0x273e05f835f13e2 0x1ba453ec7770d2d 0x273a560c0f5151f 0x298441349cf895e) (w 0x2b3c18c4a6186be 0x2b5634986e501ea 0x87418c8abd0dcd 0x5d4558880f05de))) (q (q (w 0x222453489cf14c2 0x1ec32c836f157e 0xeba55ec0b9095e 0xe041be836b07a6) (w 0x187c31a863703b6 0x2a1c3028aad0c1e 0x2af420c82490526 0x273c5308557067a)) (q (w 0xdbc55f888714d2 0x4ec0c4463580f6 0x203c556821d11b2 0x107c0ba82490526) (w 0x1f9c42881630832 0x19b421d86591112 0xfec1cd87050cde 0x144428b84e509b6)))) (q (q (q (w 0x19f438987310d76 0x1a5c34c86790cf6 0x18d406980f50d2a 0x29a44e78a610aae) (w 0x2afc444888510a2 0x12bc03d865906de 0x2b2444446358172 0xb1c4a88a668d77)) (q (w 0x2b24407821d095e 0x155c1af86bb14c2 0x12bc33c8a8c8d77 0x209c44086e70286) (w 0xae4564831b101e 0xebc2fd84910c8a 0x15bc2c9858d147a 0x1aec2f385e10412))) (q (q (w 0xd7c19e81750526 0xe0430585570ab2 0x1ec31a860906d6 0x28ca03dc71d06de) (w 0x138441386bb91fa 0x182c14984af0a22 0x1c44369836f0c6a 0x1ee03d86850e5a)) (q (w 0x207a382c2971079 0x1c4414b82931466 0x106c564871d0d0a 0x1ec1af860b0e0a) (w 0x292203dc36f0c6a 0xbcc53a463586de 0x194432a81f50b62 0x182403d8a4092a3)))))) (q (q (q (q (q (w 0x87450049cf8ab2 0x1b94483847f101a 0x290630582930c12 0x2dc2a189c910e5) (w 0x166c483880d058e 0xcf41d7847f06fa 0x15d431081c10c3e 0x3ec550825e8b37)) (q (w 0x18141b5859a9493 0x1a1438e84590832 0x155c1af84e11482 0x9ec149860900f6) (w 0x273c2cdc60b026a 0x182403d890902f2 0x1ec2cd8908939f 0x1c722cdc1790c12))) (q (q (w 0xb1c4f7831b12b2 0x21e443d8a3d0832 0xd7c23f8381120e 0xa4c304807b0aae) (w 0x273c10485590c16 0x182403d89090b36 0x182403d863502ea 0x166e23f86088703)) (q (w 0xe0630582970701 0x27bc163899711f9 0x1b94500495986be 0x21bc4ac871d0d0a) (w 0x5d4406821d06de 0x256632c887b104a 0x1ec1c0865d1076 0x28f61b7886e939f)))) (q (q (q (w 0x230a4e7c293139d 0x1e2c4f7845f159e 0x1442520c4e10e3a 0x1cb456a831b020a) (w 0x138452086850dca 0x5d4406821d0c6a 0x20ec32c887b06be 0x183c03d83810cba)) (q (w 0x197441d8959139e 0x113a082c07b0702 0x27424acc0a9093e 0x273e2ab833d06d6) (w 0x2746270847f06de 0x1c7436a88fd13dd 0x412530c6850cf2 0x252c1d74a6788fe))) (q (q (w 0x18de302861f0c6e 0xac28a83f50725 0xd3434284530e5a 0xebc00e871d093e) (w 0x109c21489ef145a 0xcf440c86370832 0x277428a4a6986be 0x132c22980a901f6)) (q (w 0x18da4eec72d0d26 0x2a9444e49eb93d6 0x211c41888ad0a86 0x19744ee89eb0ade) (w 0x22b24eec6b50cb2 0x22744238831154a 0x27741a6835313d6 0x277632c865d0d6a))))) (q (q (q (q (w 0x106430285750c6d 0x2774342871d13de 0xdbc1b589cf14d2 0x5d4533860f04f6) (w 0x58c09a835f067a 0x4144e8855700a6 0x41608289f50702 0x29021c0c47f0c1d)) (q (w 0x151a31bc72d0f1a 0x2a3c07c49cf86b6 0x138431b851093a3 0xbbc51c4637896a) (w 0xa4c30784611562 0x18dc437887d0c2a 0x21f416784b506be 0x18de082807b13ea))) (q (q (w 0x20ec14d86350c1d 0x29043428a548c6b 0x27d443e84e106be 0x18d24eec07b020a) (w 0x277403d89f50c6e 0xa5c1be860e8c6b 0x15e443985430cca 0x21f450a850b0aee)) (q (w 0x16fc03d8557020a 0x21f425a86288c6f 0x18de31b807b020a 0x21f44f785f51381) (w 0xd7c31a8825020a 0x1df4342871d00f6 0x41443e86150c6e 0x2ec07d463780f6)))) (q (q (q (w 0x2446c869713bb 0x19bc398866d0cf6 0x6b41ed86c50a2a 0xbdc4f0821312a2) (w 0x152c45e865105e6 0x20ec43b884d0fc6 0x19b643d86150cc2 0x1454315820914f1)) (q (w 0x1b94396877d0636 0x108c06e866c8cdf 0x1e2c22c845f0bea 0x138433786850e3a) (w 0x198441d82c90c2a 0x5d4406863710f6 0x20942ab855906be 0x1ec43e8a150c6a))) (q (q (w 0x1ee03d8a3d020a 0x97431bc5ef0c59 0x19e436a877f0cdb 0x19e61048a768cdf) (w 0x19ee22f89150a29 0x12d44e085f51459 0xa5c1c046978c2a 0x1a5a36ac07b0d8b)) (q (w 0xdbc36a883d06be 0x1cc6362884a8dab 0x1b5603d81050daa 0x1dfe3498a610d29) (w 0x1c743a0892713dd 0x1b4c36c86850cfa 0xd4c450814304c6 0x1ec420983930686)))))))) (q (q (q (q (q (q (q (w 0x1dfc07d805700be 0x2dc163847f1166 0x1b9c4fc89e88cfb 0x8744e4831b1142) (w 0x222c16380b70cfa 0x1b5403d855706be 0xdbc0828175103a 0x1a16270880e8cfb)) (q (w 0x1b5621482510c09 0x1dfe25a872d144d 0x15dc317c6150c5d 0x1e7c41984130bca) (w 0xc6c104821b043a 0x1cd439b86ed0f0e 0x12d416784e10a22 0x15644138805103e))) (q (q (w 0xa5c14c836f0c6a 0x1cd603d847f0c1e 0x23663c386db0cd9 0xcf41af86971399) (w 0xdac1b786350aae 0x1ee39a807b08fe 0x18d403d867d1069 0x1e3435a407b820a)) (q (w 0x155e32c85e6820b 0x18d616a80c30cfd 0x96a33ec0990231 0xb54507467f9266) (w 0x1cd630a8697896a 0x15e4314491589ce 0x16c40988a74924f 0x95c1ed81f50bee)))) (q (q (q (w 0x159c0e785c10586 0x18b42878651117a 0x1cb43c887730c52 0x1e343bb87370efa) (w 0x27c438e87210e4a 0x12b430a841b1592 0x1c76212846684af 0x1812390c49f0c51)) (q (w 0x95a159c2b50566 0x244c394425789c2 0x86c18d42b58736 0xb6616f82d88e4b) (w 0xbaa394c1d905d5 0x10c23b9c1af0372 0x6cc17649138146 0x25c42e542e985d2))) (q (q (w 0x16ac10682ed8ca2 0x2736149860a9267 0x27862a383cd0a89 0x62a4f5c34308a5) (w 0xb41c949f98d7e 0x28f6560831a942b 0xc6a520c42508a1 0x12ec31a4a61859e)) (q (w 0x299e3c6873a8c6b 0xc1c07080ff0239 0x13c417c865481ff 0xb5425d871894d3) (w 0x29de2f9853a94eb 0x1b7439f8a7984be 0x1e243c186f10eee 0x2a1e52d862c8dbb))))) (q (q (q (q (w 0x30c25d8a8d91ce 0x11cc3074aad85aa 0x26b64d685ca957b 0x15cc43289130c09) (w 0x3ba489c575075a 0x153a55fc019002a 0x12ec4734ac18be2 0x11dc3064acf8172)) (q (w 0x17f40e9827095ab 0x10ea0ebc1d70c86 0x2b5e25d8a87950e 0x168c3284ad98c2a) (w 0x2b7625d843a95b7 0x1942533ca670f15 0x1ddc3c849ab9356 0x2b8623e860c95bf))) (q (q (w 0xc2a571c65f0c15 0x157a572c1af0366 0x2c0774ae78a5e 0x198c56a4ae9801a) (w 0x18ac4e1873e95d7 0x2bb615582ea9387 0x924553caa7155d 0x10ac27b846495df)) (q (w 0x2bce216846895e3 0x17ac3144af581ca 0x2b6257cc53915ef 0x243c21d4afb8172) (w 0x25843a3490f917e 0x14b42bc85510c56 0x2bf6240860e92c3 0x6cc125815d04e1)))) (q (q (q (w 0x2c063c0874895ff 0x2c0e02880530511 0x25da582c3ed0b75 0x2762583c5ad0b5e) (w 0x25cc2a74b098976 0x14bc2ae4b0b8b96 0x172c3bb8762961b 0x1d8e2bc85510e96)) (q (w 0x258630a85a312c1 0x1d8e29685a30ec5 0x153a463c8c70b95 0x168c2e54b0f8b46) (w 0x2c4e2f5854e9623 0x10fc58aca5b0c61 0x1cfa21fc3450b06 0x262c29c473f8eee))) (q (q (w 0x2b7e56f874a9317 0x26aa3c5c90d0f15 0x1d9c3a6490d8c2a 0x1c4e58087128e9b) (w 0x4143a349ab8aa6 0xb5425d88ec820b 0x2c062bc862a8e8f 0x1ca23a0c7670e81)) (q (w 0x1ca613a82730556 0x1d9e17780d3050d 0x70258bc1790509 0x11bc38e4b1985fa) (w 0x2c6e2c686428e3b 0x21d258ec6431161 0x154258fc87b0b46 0x7ec4c14b218b46)))))) (q (q (q (q (q (w 0x2c8e0548adc9307 0x18a2592c04d0abd 0x19d40044a5b94b6 0x2c9e0bd82888ceb) (w 0x23b2185c2ab0615 0x56413a48ed85f2 0x2cae10082849653 0x92445d81ff0511)) (q (w 0x242e2d1890a965b 0x2cbe3108b2d0381 0xc2a598c52d0aa1 0xe42185c8bb165a) (w 0x2aa413a4b3386e6 0x2cd610e890a9553 0x2cde0b182ef0515 0x86c3d74b398cae))) (q (q (w 0x12ec4764b3b843a 0x1bc437748ed859e 0x1e5c59ec3170ddf 0x2d062968552967f) (w 0x13c453489fd08b5 0x2cb439e830a93fb 0x275a185c24904e6 0x2c8c38a82cf0976)) (q (w 0x275e331860c8e2b 0x2c8e05c841b15b1 0x48e09182ff0659 0x4c17fc00b0199) (w 0x2d1602782849687 0x1d2a5a3cadf0cad 0xd3c2a1474b8eee 0x30c56e4b498b1e)))) (q (q (q (w 0x2d36297855a9697 0x2ab2487c41b121d 0x87c4244aad8c2a 0x1bc4356421f8f42) (w 0x2d3e24086108d5b 0x22a2534c61514d1 0x285c37a4b51859e 0x257250bc34b0736)) (q (w 0x22ca4aeca6905f2 0x13c445e4b5395ba 0xc40ed815c96ab 0x15d43124b578266) (w 0x16f62b885bc8c4b 0xde22dcc5710b71 0xd042984379867a 0x10c619f84308a63))) (q (q (w 0x23ba1aec33b06b9 0x4d40be48ef88ea 0x16ee2b885ba82fb 0x167a2cec56f0b39) (w 0x4cc0ae459f8ade 0x56e099815a82bb 0x5820afc13302bd 0x4cc4c141618266)) (q (w 0x2c162b88b049307 0x16222c5c5670b15 0x159c2c345898ace 0x5b6096816c8b0f) (w 0x5ba0b5c12d02d5 0x4bc123416f825a 0xd2e199834a848f 0xd9a1b2c33506c9))))) (q (q (q (q (w 0xccc1a44367866a 0x16c62b485b08693 0x2bba4d7c065135d 0xa6c4eb4aef8526) (w 0x2d6614c860e93af 0x75a5adc4790c1d 0x30c53a41d785c6 0x2bfe0de8afe94eb)) (q (w 0x2c1a21fc4b7087d 0x2cb439e4b078ad2 0x19ce33980088e7b 0x22335c66b0011) (w 0x1a0c02240098ce2 0x19c636081ac808b 0x6b2341c6c30359 0x1b340fb41ad8d8e))) (q (q (w 0x91e368824683ef 0xe6a360c7010735 0x1c1c1cd46c38e06 0xe6e384839a8d8f) (w 0x17da366c76f0bed 0x1e3435545f78ee2 0x1163c680448d57 0x17da366c7810d99)) (q (w 0x1cdc34d45f78eee 0x1aa637886a88d37 0x19c20fbc6f103ed 0x1de436046718ef2) (w 0x19ae3bd866a8d83 0x1b0a341c77b0d05 0x1dd435846c38ef6 0x1b463ba86f48d63)))) (q (q (q (w 0x22378c7750df5 0x1d6c0d640098eb6 0x1a2e395868a835b 0x1bda34fc72b0d3d) (w 0x1cac37e46f58e56 0x1bee395870c8def 0x1b1a339c72b0ce5 0x1b8c35046c78e56)) (q (w 0x1a2637186888d43 0x72346c6e30d19 0xe9400e46e390ca 0xcfe19f801c874b) (w 0x7219dc33b0039 0xcc400e46fd90c6 0xcf619e801c8663 0x721a0c3410039))) (q (q (w 0xeac00e439f873e 0x1c06405801c8757 0x72381c85b0039 0x20e400e4707909e) (w 0x1c36436801c8e13 0x72395c8690039 0x217c00e473790a6 0x1dbe42b801c8eb7)) (q (w 0x723b8c8230039 0x6c1d7401d8f46 0x1dd63f083ae8037 0xeba008c011075d) (w 0x1fec3ba4017802e 0x1b8e3fd86e2875f 0x1bf2298c1390a61 0x1f7c19846fd8ff2))))))) (q (q (q (q (q (q (w 0xd0609c83408663 0x1c0a380c7d30e01 0x1f9438347038fe2 0x1c263ed87088e0f) (w 0x1caa386c8030e19 0x1fa439b472b8ffe 0x1d6e3fa875a8e6f 0x1dc23b7c7ed0edd)) (q (w 0x1e6c00e47718fae 0x1dd653f828a803b 0x96a3bbc14314f1 0x281a3bcc14312fe) (w 0x5043bdc2450486 0xe4a3c0c26304ba 0x1de23c6c40f06a6 0x14ea3bcc985118a))) (q (q (w 0xc6c2f586e7118a 0x1e6e0a18579149a 0xc6c3d1c66f0dcd 0x1f8606182c70976) (w 0x1a0439f8a7704b5 0x15e431587890f06 0x5d42af47fb8286 0x168c59c8b309017)) (q (w 0x16740f086449047 0x113c22983cd0bf6 0x25da41cc4c711ca 0x14f42b381c9077a) (w 0x168c416484f8a76 0x5d42ae48539066 0x216e3a0853a90af 0x218e2f5885f8db2)))) (q (q (q (w 0x15e40a187fb04b6 0x8ac1188b1890cb 0x1e6a195c32f0656 0x2192197c21d0592) (w 0x9c23cdc7fb0bde 0x1fee57f824b0066 0x1b040a286f30691 0x12c41fb853b0a72)) (q (w 0x174c2f58617095a 0x23443b28b010c66 0xc6c37386eb118a 0x14ea432c21d0af2) (w 0x21a646288d115ee 0x21b620f841d1409 0x3ec472cabb0881 0x15ec1fd8a9e92ff))) (q (q (w 0x16c1ec8a04949b 0x145c0488021083a 0x42c21d80fb0a22 0x24a453e892f0212) (w 0x1b9c37486ed0d46 0x2e4526831b147a 0xb8441e821d095e 0xae444288510fce)) (q (w 0xf6402d886c94ef 0x3ec2208021077e 0x2b7408585110a2e 0x1aa449e892f0172) (w 0x1e243c187870d3a 0x222c2bc84ad0c66 0x221442887e714ee 0x26a412e4a778572))))) (q (q (q (q (w 0x1c624d4c9851252 0x11cc30647199522 0x59c0b48a0694f3 0xcc0ee815c94ff) (w 0x19142fe827104e6 0x1fec1394a918c92 0x8ac0e047fb8496 0x136c4d1422b8462)) (q (w 0xfdc1fd839a8463 0x2aee2bd85c89347 0x3ea57bc5fb08d1 0x25b42e94aff816a) (w 0x1374288496d8a2e 0x1744327851489bb 0x2c6610e831a8c9f 0x2ce62b385690b95))) (q (q (w 0x2d76096812b0315 0x193a5afc69d0ed5 0x1a42327c7390ed6 0x162a348c0df0012) (w 0x14425b0c6c70eaa 0x128426d8231122e 0x2d96181828696c7 0x9241478b6781d6)) (q (w 0x2dae250843896d3 0x12845b6c4db0a21 0x2dc624f899c96df 0x3d226ec4a109b9) (w 0x2a0a5b9c0af01aa 0x230c21d4b75851e 0x1cbc396892911d2 0x2de624f8b778a22)))) (q (q (q (w 0x2dee054813b04ed 0x642526c4ab1499 0x283453e80fb16f6 0x2db62528b6c96fb) (w 0xdb41c54b7f9346 0x2e0e265894a9703 0x19ca5c2c0c9089d 0x14b45874b878156)) (q (w 0x17365af85cc9713 0x4400b801b0e11 0x2e3614782869717 0x2e3e25783fb0a2d) (w 0x2e4602d80d901f1 0x4ac098853b0fdd 0x109423884669727 0x2e5e07587b8972b))) (q (q (w 0x145a4aac0e912a9 0x18ac4574b99895a 0x2c025cdc5670ada 0x21f44398b9d8c2a) (w 0x15e42568868973f 0x2e8e27385149743 0x263a5d2c56d0c51 0x186431640e981d2)) (q (w 0x2e9e0548450931f 0x194a518c5791461 0x10e25d4c1eb03da 0x3ea5d5c3370666) (w 0xfc0c64bad8152 0x1afc34e805b01f2 0x1004360870a975f 0x1c2e1b784648d83)))))) (q (q (q (q (q (w 0x9ca5d8c1c90b11 0x2ed61248bb3851e 0x2e925dbc56b0a75 0x71c3194ba58ace) (w 0x160c1a286769773 0x263e15f898e8cef 0x2be62c183b315f1 0x2cc25ddc0410aa5)) (q (w 0x3ea0f6c1ed03d2 0x21b25dec05d017a 0x2eac21d8441068a 0x11602286929757) (w 0xf745dfc3e30a9d 0x2f0e1708bb49783 0x2eea5e2c03302b9 0x14b429c403f807e))) (q (q (w 0xa3c1708a829777 0xe641cb8400978f 0x2a5c05586d6872f 0x2ec436587569793) (w 0x15a43284bb18ace 0x187432a4bcb8ada 0xf0429c4bcd85e6 0x2f4620985e4979f)) (q (w 0x19425e9c36f0ab5 0x2f56272851507b6 0x18aa5dbc567176d 0xc520e3c585038e) (w 0x9245c64bd785e6 0x2f6601b833a971b 0x2f6e15f82f10629 0x28662c28a19038d)))) (q (q (q (w 0x16c5d78b7b01f5 0x24c21d4b7b8d3a 0x5c3814093815e 0x2ee25d7c0110036) (w 0x1740c84bb98392 0x11c449c4bdd828a 0x1a6c07a4bdf884a 0x2f8e562819097c3)) (q (w 0x17ac5ea4be581f6 0x2f660998bd897cf 0x11aa5f4c0eb0519 0x211c5c54beb89ae) (w 0x2fae1af8bea9717 0x194a5f6c6b102dd 0xf2c2684bef8c3a 0x6c19e4bf188a2))) (q (q (w 0xecc1db88c097e7 0x1b1c3aa85869183 0x16c63ae85b08eab 0x281a3aec6f1152d) (w 0x2f6c5de8b9116e6 0x84c10586ef0d3a 0x23041ec897697eb 0x145c28884dd131e)) (q (w 0x2fd438d87390f12 0x2fd625682130416 0x2dcc17a82cd140d 0xc6c5ed8bbd1722) (w 0x1ce4377869d0632 0x2f5a503c4ad0a22 0x84c3644bd7857e 0x5e42ae4bf78416))))) (q (q (q (q (w 0x5c39b4bf98b6a 0x2fee443801b0022 0x2ff614783030651 0x2f1c5fe81d71789) (w 0x2f16170828f1786 0x2f6a5fec6ef17ad 0x29825edc98f1222 0x24445eb4bff8dde)) (q (w 0xae44ec4c01931e 0x30161678a0e9807 0x29b62d0857714d9 0x301e1b880ed08d1) (w 0xc52604c6ef0629 0x187415e8c0b9236 0x2f365e68976981b 0x303e53e86e90629))) (q (q (w 0x1a42608ca8f01f5 0x10ec07a82f9083e 0x24a439c869d16ee 0x2ef2609c5110e5e) (w 0x18843234c158d3a 0x306605c8b76982f 0x1c2e23884250e15 0x11aa60dc5a10ca1)) (q (w 0x8040e04c1d86be 0x17e4310855f0ab6 0x307e32486450b2a 0x281a610c36f0721) (w 0x1922503c4e717ea 0x5740ee80a916f2 0x9245418aef04e6 0xabc3fd4b798526)))) (q (q (q (w 0xe9c26847fb8c4a 0x27964f289d897eb 0x572611c4e70f9d 0x30961498a8315de) (w 0x2e445b98bbd0dad 0x5960b2818e9723 0x139c613c615141d 0x12d41678a389853)) (q (w 0x290e52183149473 0x30ae27284db0d8d 0x30b627284db152d 0x2daa60cc4af1831) (w 0x11cc227441d883a 0x24c42884b6b884a 0x63c56280f89263 0xa1445d816301a6))) (q (q (w 0x454041418f8492 0x5f41444083822e 0x45e2568510822b 0x9c21fec3fd0a2d) (w 0x1452562c1370266 0x30c607d8c2f916e 0x2fce1b4837117e5 0x22b400d80170e55)) (q (w 0x10341a883929867 0x30d630b8628881b 0x160454cca990635 0x244418d4c37859a) (w 0xda428184649873 0x30f620383909877 0xe42206c0670819 0x14c261fc0630826))))))))) (q (q (q (q (q (q (q (q (w 0xbc1c445318ae6 0xd741c44c418722 0xbe427389949887 0x1142623c5a3188b) (w 0x24ac21d4c49818e 0x2e4625c5111257 0x313e23c89f2989b 0x18324dcc6151371)) (q (w 0x124c3124c518526 0x2cc40c085ca98a7 0x11aa62ac7650a76 0xcfa62bc37101da) (w 0x245c3284c59885a 0x31762d18c5b8a22 0x2c5a62fc29b0c1d 0x1a745284c618612))) (q (q (w 0x276417787891562 0x185416784b51472 0xc6c296884e94a3 0x1bbc39f888303ce) (w 0x139426d807b02fa 0xe3414287890f06 0x2f64041862d141e 0x38409d8b570572)) (q (w 0x1cf4545827301ce 0x21443f387e9110e 0x12b460086150492 0x2204149838110de) (w 0x145c57c86c08107 0x24f43a0872f0f06 0x136c5d587171252 0x20c0548c1309ca)))) (q (q (q (w 0x104c2568a070f82 0xe04332886f0b7e 0x1f9c0bf850b139a 0x222c149888510a2) (w 0x17402b8881107a 0x313c02f87a700b6 0x313c41e888b14a2 0x304c36b8c2c8107)) (q (w 0x2a406684af011a 0x8745778273149a 0x1964437888914ee 0x21443f389cd0702) (w 0x92441e8881110a 0x16c02e80830526 0xbe44ca408d989e 0x2cc43a586e8909f))) (q (q (w 0x2df44b4818e940f 0x21bc4448a77043a 0x27341c0808d0cb2 0x92441e88810106) (w 0x22f2041cc4f0526 0x19844e6408d922e 0x2ef45d5418f8106 0x139434e8b7b127a)) (q (w 0x235405487890f06 0x29dc2568bb50c52 0x22143f3838110de 0xa6c30a85790492) (w 0x20c440818f1112 0xbbc5bc418f989e 0x75c273886f0652 0x2a4461287c10892))))) (q (q (q (q (w 0xb845e28bc30c1a 0x5fc0c7888b0cba 0x20e62780830536 0x2b720c7c3e90b75) (w 0x7b418c41d78172 0xca65e0851483db 0x153a224c04306c9 0xca448bc3db07ae)) (q (w 0x25a60b882848653 0x29361a380bd0881 0x18aa528c5a10aa1 0x4419e4a778592) (w 0x114426284bf012e 0x1892548c051089a 0xe842674af98562 0xd4c0ae44cf89aa))) (q (q (w 0x2d5e25a88d489ab 0x1e25bcc47f0c21 0x1e608d81190406 0x4662d1861505d9) (w 0xde208dc65b0c19 0x18544d642ed87d6 0xdbc57a49ad8af2 0x2df62c6864096f7)) (q (w 0x116a025c04b1649 0x2072592c72d119e 0x2c942884bc1896a 0x8042ac817c964b) (w 0x19743064bc580a6 0x318e02687009827 0x319617c84e71301 0x319e2e88a9d0a2d)))) (q (q (q (w 0x10ec494872f144d 0x31a63428c26944f 0xd2a26ac35509a9 0x572635c6670de6) (w 0x1572636c2751552 0x1512637c55b00f6 0x14bc2a14c718a5e 0x2cae1028b2a98e7)) (q (w 0x114a63ac42508d1 0x1c0226ac47f09aa 0x2b9a63bc0c9018e 0x2d145584c7982f6) (w 0x19643054b458492 0x31f6027817c98f7 0x31ba50fca1f0a21 0x16a43284c7f8a5e))) (q (q (w 0x117c492854e9903 0x320e32e860a924b 0x321623c836f0711 0xe32643c4250899) (w 0xd4c2264a5994b2 0x131c3244c8988f6 0x323620785e89917 0x14ea647c0ed18e9)) (q (w 0x10845924c918a5a 0xc6a649c4a309b2 0x18125dcc2cd1772 0x2f8436d4c958a5e) (w 0x325e34e80f497c3 0x32662268035089d 0x12bc472c8e501e9 0x3d264dc0d30172)))))) (q (q (q (q (q (w 0x2e43344c9d816e 0x327e2d08c7e8cd3 0x972650c4e11571 0x12ec4f24ca3930e) (w 0x2762653c2cf194b 0xdac2ad4ca9859e 0x2f4e2978bd29957 0x32b619c83331439)) (q (w 0x10f2657c1dd02b5 0x32c619983370186 0xe3a659c35308a1 0x31046214cb586de) (w 0x27e64fc87449887 0x11a265bc6810e89 0x133265cc46707d6 0x1b4c12e4cbb88fe))) (q (q (w 0x11dc4a14cbd8eda 0x113c1e584509287 0x2fc65f8844e997f 0x32b2660c78913b1) (w 0x2b7c2a74cc3918a 0x331e2408608998b 0x119a664c68104bd 0x1cea665c46500a2)) (q (w 0xf342ce49b7936e 0x10942398cca999b 0x334623c8608999f 0x11dc669c65f0c11) (w 0x335e2c6854499ab 0xce619c8335161d 0x32a66cc26b0a89 0x150a66dc00b0026)))) (q (q (q (w 0xcd44f74cdd86a6 0x11c45c14cdf866e 0x12542274ce1884a 0x32c22844958932) (w 0x339627e895499c7 0x167a673c35308a5 0x14bc2a341e383c6 0x13fe27f852499d3)) (q (w 0x972675cca30879 0xb345274ced930a 0x28be517831a949f 0x2bea677c1e10b3d) (w 0x185453a4afb859e 0x33c623c860c94eb 0x2a52679c21d0ba1 0x96a67ac0bf0c2a))) (q (q (w 0x246432b4cf78592 0x33ee1a9838899f3 0xe2a67ec369080a 0x5dc0cf4cff87ce) (w 0x321e1a98c8682ef 0x150a680c42b08cd 0x32bc2a14d038bfe 0x34162ff8caf8a8e)) (q (w 0x67a319c2c70c65 0x131c2264d0782ea 0x342e0ba82889a13 0x1162686c3a10a0d) (w 0x343e19b833509c6 0x9ca688c1db02b5 0x54c50d4d138522 0x1a40cf4d158522))))) (q (q (q (q (w 0x346616483149a2f 0x1c1a68dc0670715 0x21e400b80110036 0x119c1bb8c589a3b) (w 0x8941164c5988d6 0xfb40268378845b 0x28ca68fc3890726 0xe6a51bc4af146e)) (q (w 0x1822690c3c1090a 0x185446a4d2388fa 0xdc0ad4d25895a 0x15142a181d91a4f) (w 0x16344ba86410bf2 0xa643084d298cb2 0x34b6297880a9a57 0x34be256861518b5))) (q (q (w 0x19f254dc4ad1535 0x102400b467d812e 0x446194d318806 0xac0cc4c33915a) (w 0x1dec12e4d338066 0x185416a89ca8ef7 0x252e262894a9397 0x33da69ac3d706cd)) (q (w 0x328267bc12b025e 0x34de45f88cf0e5a 0x2d6c3f34d3989c2 0x17dc3c886549a77) (w 0x2ac41778c188bef 0x1f8c69c8c1981a6 0xa4c69d838109c2 0x301625a8c049a77)))) (q (q (q (w 0x1240d04d3d8c2a 0x3506240811a9a7f 0x3d269dcd3b0fd5 0x7546994c0f981e) (w 0x350e1498afc9a67 0xc044b44d3b9a76 0x351e2bc853a9a8b 0x35260a8802b033d)) (q (w 0x2c326a5c4130725 0x139c5bb4b0d82f2 0x25164a2845a9a9b 0xd0c1a9853d0fdd) (w 0x106c3f1847b0726 0x1ff26a7c1310256 0x8242d085c317a2 0x354602f80fa97a3))) (q (q (w 0x9d26a9c21d16b9 0x11c46594d558c06 0x17fc4f44d57884a 0x356e0fe8b049ab3) (w 0x2b6a5a3cb470aa1 0x327c3f94d5d89ae 0x2c8264fc65115b6 0x1942590c131025a)) (q (w 0x145a6afc61509c2 0x12b44734d61896a 0x1fbc2bc8b9291cf 0x2eb602b8bac9727) (w 0x96c69d82d50fa9 0x34ec3ea812b025e 0xb5412d4d63930a 0x1f5405b825e9acb))))))) (q (q (q (q (q (q (w 0x359e095812f1a76 0x353c5e88d5f0fd5 0x15c3cc87fd0826 0x2d740c6821b043a) (w 0x1e3c35b812b025a 0x4bc3b686d90e82 0x18ac2bb86d30262 0x33dc34087890c2a)) (q (w 0x358c69d87d50592 0xa5c3ec82990fa2 0x2f461e383928f33 0x1fca67bc3c70a85) (w 0x1e641c047f39642 0x4bc31a47998fc6 0x18d63cc8d3b0faa 0x26723ccc24f0509))) (q (q (w 0x12043f5499d8572 0xa5c3054b219466 0x354e6a987fc9a9f 0x2c826b1c2990c15) (w 0x2b4c36d89990836 0x2c863048d3b0faa 0x2b4e69d8ad30fa9 0x2b4c36c8ac316b9)) (q (w 0x268a6b4c7fd043a 0x295c28a80610d12 0x1a6c497861b01f6 0x97c36986db0eda) (w 0x1c001812f017e 0x1fdc3ee81310256 0x1ff469d87d50836 0x19743ec8d6909c2)))) (q (q (q (w 0x200432c865b0fd6 0x348a003cb210c6a 0x1c3f186898cb6 0x1f8a590c6351002) (w 0x197414b800716f2 0x96a6b4c6351002 0x166c3f14d6b858e 0x4bc6b54d6d800e)) (q (w 0x1a0469d87d50256 0x11fc3f14d6b8e72 0x8740c44d6f800e 0x97c22d87d101e2) (w 0x23a464f85ed16b2 0x1cb435f8681119e 0x4ac097812d0e72 0x35a43ec8d3b0faa))) (q (q (w 0x35b427086590ffa 0x2c843f586351002 0x2a44f541899ade 0x231412f853d13d7) (w 0x127c55286b7130a 0x4bc0968d6b0a22 0x34ec3ea81310256 0x192c5b085ca8263)) (q (w 0xc641fb83b50c36 0x1dac28a8511193e 0x1afc0c488e90dd6 0x2d743f786b51586) (w 0x2d643e8821d0262 0x1fdc3ee81a51ade 0x35a43ec80070fc6 0x35b427086590ffa))))) (q (q (q (q (w 0x2c843f586351002 0x4c623f8c12800f 0x6963ec8189852e 0x27ba31ac2f90629) (w 0x192e5ea83d70bda 0x1f9a590c9db1919 0x1824646c00708f2 0xb242568cc09ad3)) (q (w 0x2b4c40087eb0d02 0x1f546b486590cbe 0x27143f54ad39a76 0x4bc32c865f1002) (w 0x28fc69d87d50256 0x1c3f38ad30fc6 0x1f643308d68825f 0xa5c609412f825e))) (q (q (w 0x1ff410e81a495a7 0xdbc3f941a5825e 0x20045c98353071e 0x2d740c68057034a) (w 0x4bc3fe812b025a 0x267c00387e708e6 0x1b643a08ac30da6 0x11cc5ac412b9ace)) (q (w 0x1f4400387e7025b 0xb1c131412b8256 0x2b0c0978d52834b 0x12b438c47f38db2) (w 0x1fcc5ac87d08e33 0x1e00387e708f2 0x327c1a586d11859 0x15fc3f780bf0882)))) (q (q (q (w 0x185425686290af2 0x197433188010fd6 0x1ff43fb87dd0006 0x1f5409587e3025e) (w 0x266436988e91a76 0x1f6434087890db6 0x359c6468609000e 0x1e56f8ada8007)) (q (w 0x2d12095c3d103c5 0x11d4672412f8526 0xf462388c8683c7 0x33f23c6c47b0f19) (w 0x159c69047d188e2 0x19de25b86768fab 0x28623ecc56716c1 0xe745fa47dd838a))) (q (q (w 0x1f9e10c8c368fc7 0x33e067800d01a1 0x34628283a70a11 0x2bca282c4b71181) (w 0x12ac1cd4509812e 0x14b450e47eb8942 0xc05a8b868fdf 0x1fde0a4825e8fe7)) (q (w 0x1ff60b4805b0319 0x98a400c00318d5 0xae421d88c1930e 0x261e3208643093e) (w 0x192250cc5310c09 0x19644e64a1d879a 0x108c06b845c95e7 0x97c65b853c968b)))))) (q (q (q (q (q (w 0x3d446f88be96bb 0x17bc2fa8a8691bf 0x2d8644e8bae950f 0x28125c3c0d708b5) (w 0x22fc22c80d706c2 0x29ec21c4a058006 0x2e4e4688929096e 0x725d7c4b50f61)) (q (w 0x1eb400b80110036 0x30de2f68c8097eb 0x2b6a635c8c50eed 0x9246894c819232) (w 0x13c029846a990f 0x124026846a991b 0x33061b78af0993f 0x1942672c3551a35))) (q (q (w 0x116a67ec61b09d2 0xd9a275c0db09d6 0x13bc4bb4d138dfe 0x1e2268dc00309d2) (w 0xed42884b3d967a 0x196430443b58a2a 0x254600189509a43 0x1e02583c003160d)) (q (w 0xc53f47818006 0x199e001866694ff 0x19aa004c0030011 0xc436466b8006) (w 0x19d6001867490db 0x19ca36bc0030dad 0xc36446738006 0x1b2e00186ca8d93)))) (q (q (q (w 0x19c2549c0031525 0xc34146718006 0x6b600181ac8d07 0x1a425d5c0031755) (w 0xc5e646918006 0x25de0018976979b 0x2e425fbc00317ed 0xc5e44b918006)) (q (w 0x2ec60018bb09793 0x250a001c0030ef5 0x196443d477b81d6 0x19646b1494390fa) (w 0x139c4d38a3a9a77 0xf433a4d5385f2 0x40c058810f0222 0xed41ed839b0182))) (q (q (w 0x1aac2b485110a2a 0xf6376892f0dca 0x25da058c6730d91 0x2daa081c6c1042e) (w 0x1444428884d093e 0x24a44978d0f1962 0x1b9c376803d119e 0x354c05483150dca)) (q (w 0x139c17c86570462 0x44646d8288807b 0x1582355c52f10ad 0x2f7c1b78d0f8502) (w 0x22040a1880e9aa7 0x354e6a98b5a9acf 0xf4604cc090f2d 0xef42c4403d85f2))))) (q (q (q (q (w 0x50c29687ef0a76 0x7740e985e49ad3 0x14b42d18b469ad7 0x18433386869adb) (w 0x97c3fb814300c3 0x2a4c358816a8d0f 0x35be27786568d63 0x46a6b8c47916b1)) (q (w 0x1284625411b88ee 0x138432b4d7389b2 0x4400b876e9aeb 0xe6a6bbc8930036) (w 0x1041eb8d798cea 0x143c0138345011e 0x10ec21c8459117e 0x1e5449489fb125e))) (q (q (w 0x138420d878f0f22 0x10b407284669af7 0xf2e1e58a1c9afb 0xe2a50ec14304bd) (w 0x32fc64c802b078a 0xb40cd4d7f869a 0x36c46f4d818342 0x36161488a829b07)) (q (w 0x361e26f84d9152d 0xa2c14381711455 0x30c3364a2b8532 0x19b646889850976) (w 0xe2a466c2c71199 0xd542298d898056 0x363609d85449b17 0x224a6c7c0831aed)))) (q (q (q (w 0x11fc43c4d918902 0x15bc2ba86429b27 0x181404e86e29b2b 0x15cc2ba8aa704e6) (w 0x2a5c37883669b2f 0x366e58386529b33 0x23a46cec61511b9 0x15cc2b78cdc9b3f)) (q (w 0x26b62d189ac99bb 0xc7e190831f0c15 0x15cc2b78d8d0315 0xa6c1c386109b1b) (w 0x150c2a285e11a4e 0x15bc2b881b50cc2 0x58c142429b8ae6 0x36366c688189b43))) (q (q (w 0x349c6d0c2491b41 0x15cc2b781b50a8a 0x36342b9856f0a86 0xc9c44e831f0412) (w 0x357c5ad8bfa9b1b 0x198c4588d770b46 0x363435a88e90cba 0x22b41d683a90746)) (q (w 0x3636193889d0536 0x34ba60ecc1d0aa9 0x36964438da389c2 0x368e66e8da310f1) (w 0x33c26d3c58112ed 0xe8c6d18bfb052e 0x168c6c683ad0752 0xa6e44e829b115a)))))))) (q (q (q (q (q (q (q (w 0x224c6d1c297169d 0x133214dcd8d0536 0x2d3c1d683a319ba 0xc942ba856f0c82) (w 0x363414d88b11b2a 0x5f4142429b913a 0x133632e8d94864b 0xae426682d51161)) (q (w 0xa1463e82869b1b 0x363412d824118fb 0xc7c0dd86b7130a 0x20640a182970a96) (w 0x139c08c4d8d8536 0x198c4588d770af2 0x8e467888ad0cba 0x3ac3e5805f0f5a))) (q (q (w 0x6440c581630516 0xc7c10481431b1a 0xeb45fd88190536 0x8e614b83a30752) (w 0x22c23d6c9f90a75 0x19744fcc8ad0ec6 0x2b546c74d8d8cc2 0x2fec2998da11b1a)) (q (w 0x363e1d183a9075a 0x8246c782391061 0xa5c14d8819063e 0x4bc12483248473) (w 0xc962a5831f0376 0x35dc2bc84e10231 0xe8c3308663115a 0x183445883ad0752)))) (q (q (q (w 0x1a6c64e4c139826 0x133415c825b0db6 0x1db420d8d92899b 0x22c430a8d650da6) (w 0x50c29680d3099a 0x58c6c6860a899b 0x90460984cd0516 0xc7c0dd820918fa)) (q (w 0xc9441882390a96 0x8e614b829b1032 0x120465d429b852a 0x190430883ad0746) (w 0x15bc2ba88b10cba 0x369443c43258536 0x120423f84791aee 0xeb41d483a30c22))) (q (q (w 0x8d4456829b0b46 0x21e2266c3250472 0x24bc55e8517095a 0x1744270876917f6) (w 0x198c6bb83ff121a 0x168c1d683a90746 0xa6c19284cd115a 0x8e4119823517ea)) (q (w 0xeb41d483a30412 0x8e63318cc68467 0x15cc2b88c6f1126 0x344a119c233114a) (w 0xd7c565429b8cea 0x15e42e54325851a 0x15c42b988568747 0x151469385428753))))) (q (q (q (q (w 0x15cc2b781b5099b 0x197c20a85e08c83 0x15c463787699126 0x8ec11e85730ade) (w 0x215e0dd8233036a 0x6ec44e89530a89 0x6fe2b9856f037e 0x215a486c9a508cd)) (q (w 0x23a44be43a98752 0x9241424857919e 0x924489828892a7 0xaec16286ca92fb) (w 0x16bc2d687eb134b 0x9044ca8b771476 0x34c145828905de 0x138441880bf11be))) (q (q (w 0x159423c888712fa 0xea4452820910c2 0x21e411988471126 0x2b2e23f84810532) (w 0x2d62609c4bb14e5 0x91453f4acb9596 0x2f740c58cbb8486 0x16144c28a0d04b6)) (q (w 0xc6c52386e70dd2 0x227430a82c90286 0x159432c86411162 0x2294423820910c2) (w 0x6d411e88190752 0x62e41881bb0466 0x224c689c4ad14e5 0xa4c0c586089a4f)))) (q (q (q (w 0x17826b2cacb0c1e 0x15c43038d8d8826 0x6d411e823b0ade 0x20c26c7c1bb0466) (w 0x22c44be84ad14e6 0x104c43c85e10cb2 0x15bc2b8847f08f2 0x6d411e823b108e)) (q (w 0x35946c781bb0466 0x15bc2b887691596 0x6d4565823d0476 0x1523b4c1bb0466) (w 0x156031807701ce 0x1de17780d30519 0x2b2e30b84a70c51 0x15d415c82c91639))) (q (q (w 0x14c6474b1d8ade 0x64c2a2405382fa 0x35963b485730ade 0x26a2029c47100a5) (w 0x35c42184d8f817e 0x2a2c3028443013a 0xeb42ba8b590492 0x64e3b481930ae6)) (q (w 0x110e43c84811a4d 0x20c4693c0bf144d 0x11e4443841b0326 0x168c503831a8327) (w 0x196432388ad0572 0x64c24f84ad1162 0x58c104856f0aea 0x358c6b2889d0ed2)))))) (q (q (q (q (q (w 0x8cc42383a9114a 0x196c4fc41939b26 0x22740c988930cbe 0xea445282091aca) (w 0x2d646b1876902c6 0x15bc2b88d8c8327 0x6ec119823d0476 0x22c211dc1b50326)) (q (w 0x197c32c88931a26 0x64c11e88470476 0x6d60dd8233036a 0x9243028b5b0861) (w 0x10cc0da88310526 0x4c2b983ad0aea 0x1da40dd819302fa 0xe0443c41b58752))) (q (q (w 0xa4c0c541b5836a 0x62e11d8193036a 0x64e2b9856f0a89 0x41651481051661) (w 0x11fc43c80bf1391 0x178c4568609163a 0x211c2b785710316 0x20644e68831052e)) (q (w 0x190444e41b58532 0x182c4e68299036a 0xe046978878836b 0x168c32e88b109c2) (w 0x198c4498c6f114a 0x198445685730ae2 0x2d6c4434233836a 0x8ce14b82330477)))) (q (q (q (w 0xbbc0be8d6d037d 0x58c2188ab10026 0x9244be86051226 0x22b41d681bb0aea) (w 0x224c63788a50cb2 0x15cc2b881b50cb6 0x3ec52b86868377 0x1d3c34e8681125e)) (q (w 0x2b6c41185ef0ea2 0x10f41a38a04837f 0x35ec49489fb0956 0x15940df878f0f22) (w 0x34c20d8d7310c2 0x2fc46f80d701ba 0x17bc56d41bf89c2 0x1c4434088e91556))) (q (q (w 0xd0c09d843d0e36 0x6fc44e85430326 0x106c0dd8831017e 0x1154270838110f2) (w 0x15c463788a50ade 0x224c32c88ad0ae6 0x6ee11d81b50cb6 0x29fc462857d1921)) (q (w 0x2b405d82f30dce 0x272459a831b020a 0x2274163821d0286 0xa6466e88311032) (w 0x21842b284e10526 0x15c463788a50b46 0x211c32c88ad0ae6 0x6d432d88930466))))) (q (q (q (q (w 0x64c04141bf8376 0x224c14e82651032 0x221c21286050cb6 0x6ec2b98575037e) (w 0xd545d34193836a 0x1b5440c86e31392 0x3374074889d0532 0x10943038659115a)) (q (w 0x15cc2ba81bf110e 0xb1c01e87cb0376 0x64c4188233108e 0x3a60da865b1126) (w 0x316c39c85ef1599 0x15ec54f41938a22 0x64c26d8c2b1346 0x191c36486cb093e))) (q (q (w 0xae415d82c502ce 0x22744e481050286 0x206432080bf043a 0x21e414982991062) (w 0x22942d181bb01d2 0x196444988ad18de 0x15942b885750cb6 0x6d443085730ade)) (q (w 0x366a074c233108e 0x4bc6cb419396c6 0xae40c982ef0492 0x19dc47489d91772) (w 0x1cbc39686ef11a2 0x17941fa85170e72 0x12b433288a51802 0x15bc2b8850b18de)))) (q (q (q (w 0x6d40c588610ae6 0x22c430a8233108e 0x36441c0887901d2 0xe1c4e941938c1e) (w 0x64c44e85430902 0x62c2b9856f0ae2 0x183c0748233036a 0x22c41c084428327)) (q (w 0x20c4119884701d2 0xa4c0c9c60f0326 0x1f745838d5e8377 0x23444748bd70636) (w 0x1cb425186ef118a 0x235c50787390e5e 0x185443084e10a2a 0xfd42b98c6f114a))) (q (q (w 0x6d428586650bca 0xb242b785710316 0x3a445881bb1062 0x2c1a0dfc233108e) (w 0x71c2c1823b8946 0x153c29d85130636 0x1d0449786e70f12 0x261434082f3133e)) (q (w 0x19fc36986d90db6 0x50c26b835f04b6 0x3ac40c8b9508d2 0x109430282410532) (w 0x21e43e581bf110e 0x20c41648d13007a 0x21842ba852d0376 0x22c430a81930c0e))))))) (q (q (q (q (q (q (w 0x15cc63788a5108e 0x142c33285e507ea 0x62c11981b501d2 0x19020c5c56f0ae2) (w 0x6fe44e81bb0532 0x20620c5c1930316 0x20c4164879b0532 0x64c11988470376)) (q (w 0x197c45680e91162 0x6fc0da818b1126 0xb543cd40e98326 0x32440c085508317) (w 0x31520c9c8c50e96 0x1e0c3c2899f0e7e 0x1cea0dac52d0efa 0x25da0ddcc911b3e))) (q (q (w 0xc3c46e41bf8546 0x1d7c3c98b010b96 0x1d244cf874d11a2 0x71e30a85a30af2) (w 0x25da119c9310635 0xc6a11ec57d0af6 0x27fc56d42659822 0xeb60e38b888753)) (q (w 0x3672221c14304b5 0x50c6a34565967e 0x90c12d456f8a5a 0x13942d686508ae3) (w 0x15d602e89dc8ae7 0x1a422f1c6710ea5 0x29fc2a945e5848a 0x191e3398bf68c83)))) (q (q (q (w 0x1a1e09f82130321 0x1b8e0a283470a79 0x2fba3a9c4ef152d 0x30dc22c476985e6) (w 0x234458447cb87ae 0xf642d485d08fbb 0x1b7e36f82fa9033 0x121630b84850c51)) (q (w 0x144428a84a31345 0x35c06e86749047 0x211e02e86d69063 0x218630c82c30c55) (w 0x145243cc61515b5 0xbcc36448879346 0x2c4c46e489385ee 0x229620d8b92913b))) (q (q (w 0x22b6131813d0f01 0x1542458c1630aa9 0x168c56d89138bd6 0x25f65bf85149263) (w 0x15421fec4b107f9 0xe2a4e9c1ef03ea 0x24a435d49dd87ea 0x37407b46bb8d02)) (q (w 0xb2c44949f980b6 0x2a7e3398892940f 0x20c433a836308b9 0xd145e78438959b) (w 0x6ac123876c9613 0xd845df41ab8ada 0xf7c49d4b1d940a 0x2a5a59ac4ef08b2))))) (q (q (q (q (w 0x2436b81ab163a 0x6ae4cf88cf0836 0x1faa58ec5850c55 0x18643154b3f9062) (w 0x2dfe19988008c33 0x20020e5c1cb0321 0x29dc4224b93804a 0x2efe2b3856d174f)) (q (w 0x98a5e7c1430349 0x224a62ac2c5028e 0xb3458e46878d0e 0x33762078388963b) (w 0x33f41b3854d0ed9 0xd9e47483990912 0x26021cccbed1525 0x2cba59bc931166e))) (q (q (w 0x5ec2af4b2f81d2 0xc0409a81c097db 0x3a4143828905fa 0x4f416282629a8f) (w 0xf7c30d839a9acb 0x16226bdc6570caa 0x50c3bb8263039e 0x36362d586568b13)) (q (w 0xa8e30e82a30ca9 0x2a4a6c8c3d70a29 0x2a5a6c9c215041a 0x15c26cac4b7094e) (w 0xbd454945718586 0xeec40042f185e2 0x344217ac43b087a 0x9543b640318062)))) (q (q (q (w 0x4dc09a828484ab 0x4f416882629a23 0x366e2cc815a9b2f 0x284a0e0c0e90381) (w 0x3a43ba4a1381d2 0x1cf6074873c8eeb 0xb62504c0e91411 0x3a44c142d981d2)) (q (w 0x48e07481229307 0xc2a505c0e91415 0x3a4008430b81d2 0xcae074832a8023) (w 0x5a115c0e90455 0x3a400d401781d2 0x307e0748c1e8037 0x2fca548c0e91521))) (q (q (w 0x3a41164bf381d2 0x34c60748d30845b 0x1dc2074c0e91455 0x7bc1cc4a2b8022) (w 0x368600d870c8733 0x10242018d310022 0x36a60b882d89b4b 0x28ae00d80171455)) (q (w 0x36ae008801b0e01 0x96a6d6c03b08b9 0x5c6d04daf8bde 0xb143644da18022) (w 0x2fc4144db18576 0x36be6d7862c9b67 0x36d609b813304e9 0x20aa6dbc0bf1065)))))) (q (q (q (q (q (w 0xdac1c64db9817e 0x8dc0d04dbb880e 0x14fe2bc853e846f 0x2afe09a8abf0511) (w 0x70202cc05901f1 0x3612114c229045e 0xc1c0e0422f82a6 0x15c4ee43078612)) (q (w 0xbd24eec0fb0a2a 0x5c6d54d858052 0xbf617e81c09b57 0x342a6dec3471af1) (w 0x18044054dbf8492 0xf5c1cd4dc19a16 0x14545b783b51062 0x370e19a84e1017a))) (q (q (w 0x6826e2c1750509 0xc0417e42298452 0x384073876e85fb 0x2bc05e86749b8f) (w 0x372e2d586529b93 0x2314494852d1611 0x34b458286aa9613 0xe1412782289b9b)) (q (w 0x8a60ba8dc11a16 0x172a5d4cba90625 0x342c3fa4dcf8b56 0x14d440047f5826e) (w 0x10f412f83bb0052 0x12ec16a8b148a6b 0x2c142ae48019696 0x37461a1838c962b)))) (q (q (q (w 0x2c126e9ca9d0ba1 0x342c46d828b040a 0x1162685c1751b82 0x288c49788bf1b86) (w 0x28c19f4dc18836 0x1c226e1c5310c0a 0xc1c07082851b52 0xc2a6d4c24901ce)) (q (w 0x37561248aa91a8e 0x24aa6a2cd4505b1 0x24ae20d8ca1095e 0x2b5e30a82cf15ad) (w 0x14c430286391399 0x328612482731a2a 0x183c0d083850ac1 0x115407780a31942))) (q (q (w 0x282c4c18b2b1a7e 0xa0c18387290556 0x9245548273061a 0x259c6e14ca19516) (w 0x4bc142817102ea 0x2a2c13981511942 0xc1a4b3c2491a2a 0x2b5a141c2831a66)) (q (w 0x2bf444b4ad78836 0x282c650cad71256 0x2ba4141828502e2 0x259c04b80cd15de) (w 0x92405c84550866 0x3c0668db492cf 0x10cc4b38d158032 0x274597860492cf))))) (q (q (q (q (w 0x8bc066814b0a62 0x32845058aef155e 0x2cb414481351baa 0x2e421989671b7e) (w 0x25c17f49678492 0x9cc505872885ff 0x12bc57e883e965f 0x36a43dc84f1121e)) (q (w 0x2a2c1398aa902a2 0x2962650c0d30492 0x2bf422e883f06be 0x1c4449488cf0e5e) (w 0x282c42584bb15ba 0xd4141828502e2 0x3bc0668aef0056 0x10cc650809705fe))) (q (q (w 0x34c124841b08aa 0xb6417e89688507 0xbfe1248bb31552 0x3324b4c2491a89) (w 0xbfc04b896915de 0x10cc68a84330506 0x282c56c884a8507 0x70217fc41b0572)) (q (w 0x52c298809d150a 0x2bbc557822f0e12 0x2ac46df8b2f05fe 0xa240b98135165a) (w 0x52c55742ff8492 0x4d417f89691a8e 0x9244b382830512 0x8a458242838172)))) (q (q (q (w 0x236c405860f040a 0x8a614486010516 0x2e44958afd1051 0x2c02141c2990506) (w 0x1ac11b42ff91ea 0x23d620d8afa846f 0x15e425d80b91529 0x25a62da855c92cf)) (q (w 0x2c9252ccadf1661 0x2e45684a8589c6 0x2cbe2d18b1295bb 0x1daa650c6d71b0d) (w 0x7142e54d158dde 0x5de03281769a67 0x9e4125814b0381 0x12b4568424b84e6))) (q (q (w 0x34fe2bf8da684f3 0x24a4270872f022d 0x262e4c584389a8b 0x2b7620d84bb15b9) (w 0x351e2c7834f0a91 0x3662556caad0505 0x22fc22e84ef0076 0x106c34a871f01ee)) (q (w 0xc17b8ba89b4f 0x1a041318c550292 0x26a4373878f0e36 0x8446e74ba9887a) (w 0xe4c1f283789b53 0x5d41144dc3871e 0x263412a87109bab 0xa6457e4255887a)))))))))) (q (q (q (q (q (w 0x5541ab85489baf 0x3a618380e89bb3 0x26aa6edc9851199 0x2c0c19e49ab82c6) (w 0x377e061892a9bbb 0x377c44b4de18506 0x379622b85529bc7 0xd0c14489ab0879)) (q (w 0x15142a486010a56 0x12dc25389769357 0x178e2f185869bcf 0x18546af85c11529) (w 0x1cbc28784ad0836 0x10ec388892911d2 0x37a627084ad0836 0x2cda6f5c3ff0a2d))) (q (q (w 0x1c8c511874d0f2a 0x8b419087989bdb 0xbc636b82f08643 0xa32132c22104c9) (w 0x2fc56b43098612 0x2486490843a8f33 0x346a400c6151001 0x237c17982f7042e)) (q (w 0xc5210bcc0f147a 0x13844874c119822 0x375c6f088969bdf 0x4cc09a819a9bc3) (w 0x202c1c281a09be3 0x106c51b4df382ea 0x2ab65568de09beb 0x35e61b183611af1)))) (q (q (q (w 0x1aac6e682050515 0xa421e4de182ea 0x2614494825f05ea 0x36f61a28dbc85eb) (w 0x17cc2f782551751 0x2ea61228dbd04ab 0xe6c549857b1b51 0x1a043fb86750dae)) (q (w 0x33ac38d82c50576 0x3da675cdbd087a 0x37434a871f1b5a 0x10ec1a38b3e9b53) (w 0x174a6d6c41b087a 0x2fc46f4dbd8422 0x33aa6fcc2831bef 0x33ae5d48ddb0ec2))) (q (q (w 0x224c37382190635 0xb1c4668a3b130a 0x106c21e83470ce6 0x376e06e80d7017e) (w 0x1f2c6b7830f0ba1 0x233c474876504ba 0x1c6c38887170d02 0x37467585a91bb6)) (q (w 0xa0c05f8df901ae 0x8440fb47cb8836 0x1b2444983e102da 0x1abc62a8459140a) (w 0x19ac339868113f6 0x19441a387970f22 0x1f2c2f7824304aa 0x106c67583950b52))))) (q (w 0x35c14180bf02fe 0x17da0b6cdf901ba 0x10ec62a85351126 0x7de21e83470ce6) (w 0x1b4c467836708b1 0xd1c41886ff03ee 0x2fc20d843d0876 0x7de30d80dd01ae))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,51177427936563469212387987540404125700),(3,1616859344019447902),(4,1805979735667294212),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,657604719426961424),(24,98967322140813),(30,436884902009806879),(31,1612345298024325127),(34,84929621543246900267909127),(37,127008760733831),(41,8486470664935945076903),(42,891803996355960967),(44,153933104422919),(48,19948751844240868136501252),(59,97867675459607),(60,549707643026093256057979797638),(61,127006949040225),(65,1026920227353051177),(70,194072191680574),(73,1531274456545288211),(88,262463237744553761983627837444),(103,14228553877),(104,123160269340830),(116,774712055513211030),(127,999901932284960910),(129,152464114477142015958780054190553332850734),(130,33249260523574189116170278),(136,1071983717256577174),(138,69520023831396705119682694),(139,1585335794821480533),(140,4612194984565821653040),(141,139103322169528),(145,633893309312739995191319216287),(149,138554573168781),(150,14430150825),(151,12752167047),(152,139102516682936),(173,810742502202318980),(174,1026915284316102788),(175,1026919682362613892),(176,1026919682631049348),(178,10920688690259443122183),(181,1324083581899038726),(182,28082233585715377627689975511412916289),(183,1324114368627269638),(187,1040432680335081607),(190,1035923583082487942),(196,16980287681),(197,563012082606710825),(199,131957436063918),(201,8539926918379562255679575762018345),(210,1387144422915080212),(213,4605244096116613686030880140575284350716788740),(214,1806001728584532012),(218,115154353777909426801123369),(221,37783101313563211451580452),(223,2150158270771006118244577354039340),(224,102266259734690),(227,13245325257006199382081),(229,10920747237604623458312),(235,186925366026322),(241,123709487833223),(246,108210667235642776568184879),(251,3791270980257190630588271152373781763304341527),(267,17614035724258431715652636339012272145),(271,8855301925678172479529),(276,8523224517305122963606),(277,869296994543485073),(278,869296994543542434),(279,125906699329705),(280,210013231210558),(281,3579091739246523285552),(283,1085468676608802961),(284,1843393),(285,2535576054278599099717986134999084),(286,2292182188181463838263381710028846),(291,1801471740275482642),(293,56826302738953897734586516),(294,7748447747163028619411),(298,144296506802132552102375228945347467444230),(299,37782695435645196773670965),(300,27807507699143586621849612),(306,4169256927620828897288),(316,4612122914325990129684),(321,92914571714612),(333,30830486412040401280090116),(337,210013029638203),(345,124258908332187),(346,12950091770787864870978),(364,869298644079460514),(372,138551351550132),(374,1035950524204638342),(376,2150098845719631791801134055735300),(378,69288037731723697135179020372218626054),(382,106115691282594),(383,13614260143428863828028),(386,1612349146651205702),(387,105014904504479),(388,801736952080752790),(389,7084378486152579170452),(399,12953575601),(400,77680605182212025919783074),(402,103370500236973927715029079),(404,13209454080476299665487),(405,77378373745326614956474513),(407,4612194980714980483113),(408,80273342496835),(412,196820165517379),(413,887298196832829572),(414,896305396087570564),(415,950348591616016516),(416,124804368744580),(420,1459212463857246212),(421,1459221259950268420),(430,1026937276964839556),(434,1468220762757849094),(444,1035945575865442438),(448,1745080),(459,1513271053555212304),(460,32040297639337375192899590),(461,15053020595190753755202),(463,923326993851793540),(465,13577366650333441073200),(466,932334193106534532),(468,36876406926329292692013126),(469,986377388634980484),(470,4612194981816908169281),(471,119860593524899),(474,193520556818509),(485,1153060606586691772),(488,125908847091925),(510,1585335794821341201),(518,118761014304901),(526,1531277205727518788),(536,981902380739747986),(543,309521885785468468857410125844),(545,11363649245956354228265),(548,1468220762757849127),(578,1711436585126060123),(586,986407079945396372),(614,8707894651362471149736),(615,138553499295956),(618,8117526753722108256404),(622,1585320401255964703),(629,1540281106178916383),(639,68010194893607205894095007),(642,14021056788617746849869),(644,972895730300788883),(664,15436906723),(671,13134644792563807584292),(683,1139543212849496240),(690,37783101291024319976538160),(695,107599010140683813456879657),(696,1387177408666705956),(697,1720442134777831503),(698,153935184994309),(707,13429734148748914294828),(708,60487095108641117244522027164792856596),(709,13429788191944442740780),(715,1139536614974398660),(717,2097365),(718,1080994217999302828),(719,1135039063399170220),(728,15053047628335000698926),(732,131957436235982),(733,131957436039342),(734,131407076245678),(742,10367579136663048814640),(753,277331515939669825596911108140),(754,212945635988693620552458354692),(780,1711436585125773371),(786,138555311210682),(791,1711436585126035516),(793,14020088505352482988085),(794,175926223011871),(795,1711436584052031539),(800,487301963791058876397327476192998517260292),(803,2150098845719447346883892655210500),(805,115465403821309382422569039),(807,15938495839774628634672),(819,1751936540138848260),(820,186923486978116),(822,1878069769794977845),(823,15385147558008749203476),(824,1751958533056086060),(825,1823994134176776196),(826,1842008532686258180),(827,1878069770868924493),(828,1085498366039531569),(829,3579091736498750930966),(830,8191075032088595030158),(831,2398355985748044693540),(832,3547445),(833,1769972931565568044),(834,963862685744357416),(835,1000345016164403387604566089736),(836,16980386005),(837,3318029),(838,3350797),(840,25994340227052891329839108),(843,563017030140936245),(845,3514649),(846,3547417),(847,3318043),(848,3350811),(849,3416349),(851,3514653),(852,3547421),(853,130857387729065),(854,3547423),(856,32038674249289998237229062),(860,2398355979150169522212),(861,15976758422209103929397),(863,3547433),(864,277330608654923736974124138512),(865,14499618272979467206722),(866,1745089),(867,14942340130748496445506),(868,1819512527466643500),(869,1842030525603495980),(870,1878068121400131634),(872,3252549),(874,137454121820307),(875,1787965337157812228),(878,14056905428455328612372),(879,14462535618802949144606),(881,13134536697925339521029),(887,3547457),(888,3252551),(890,3318085),(891,3318087),(893,3318097),(894,80273342496875),(896,756685010740740136),(897,1026900988382969956),(898,117660160016448),(899,954843394345042004),(900,864771401797632064),(901,127008492937429),(902,1134987379439861884),(905,2941269),(906,671105069659865153),(908,4612122914324513988628),(910,1013431976379195542),(912,1711489362825265260),(914,1441187618913329169),(916,76169411045734638519992468),(917,1080944183911415920),(920,138552760303680),(922,68725987065909),(923,963850593599782998),(926,6789217059728782442644),(927,3449189),(928,3481957),(931,4612077878328374501407),(933,3449191),(934,3481959),(937,119687567279483363183394882),(938,2271899778577775274351287710793772),(940,2271904730338006202848682145497134),(941,1035908187637710950),(942,12064648055249806393410),(945,4612194981816907989030),(946,3481969),(947,101167015649303),(948,210014103412795),(950,1860053722890649650),(951,1008886589873487968),(952,810728206269186100),(953,138551351550127),(954,1040435979876663446),(955,107605761626495690282967060),(956,15385039458423552778281),(957,123709488251039),(959,226507784724567),(960,51177427936563469212387987541813526534),(965,3137877),(966,1085493419378909320),(972,562997787881906229),(973,4612194980714644938793),(977,11843372695856515293204),(982,32644723813277031559643172),(990,711649014467035166),(1000,1085493418707820751),(1002,15053034108739421585474),(1004,307042076661112988414421516332),(1006,229256563695676),(1008,562996687028002864),(1009,138553499295951),(1011,563012082002829357),(1013,123314344747336099095494722),(1015,13134545706772720951337),(1017,222655533981702),(1018,828755251108692070),(1019,11363649242107861958661),(1021,76171587928187214358814888),(1022,1333122117302255623),(1024,563009332754137141),(1029,127008761233577),(1036,1657386791655301168),(1041,1010265462141191375150966882370),(1048,1842020080779714564),(1052,633901773527669425848832401556),(1059,14647012054641986838534),(1063,495447640419729439),(1065,1080990366486618164),(1067,1860038328989564990),(1069,1914089222039158820),(1071,1391671665264181284),(1072,1711436585125765173),(1073,1391679912071176228),(1074,2535581006945598197911548173189161),(1076,15385147566807594008612),(1078,262468981064678267941168398340),(1084,1720443784716410974),(1091,1010265461698437987236542365762),(1097,1819512527936544812),(1102,115465624150921100168577086),(1106,15385147574503235821645),(1110,6247244621162532862840330308976646),(1112,1612380483202375750),(1114,12618036870511105556559),(1115,2892057),(1116,4612122919273994035222),(1117,104465954152598),(1118,210015110283326),(1119,1540282755446382614),(1120,1535760461839237140),(1121,210013029818430),(1122,3416421),(1123,1607847196761096240),(1124,1265563178176659478),(1125,1540284404713701407),(1126,1387155418836803634),(1127,3383639),(1128,3416445),(1129,3121505),(1130,4612235516962065334364),(1131,4612235513113774637133),(1132,15790975927630359339028),(1133,130857387319462),(1134,1720442135448969278),(1135,423386199433068564),(1136,1265563178176757782),(1137,1540282755446104086),(1138,414377899525849108),(1139,12544348973408069525524),(1140,3383679),(1141,3137917),(1142,562997787881906207),(1143,123709488226454),(1144,153937332322312),(1145,972894631594729605),(1146,68725315903553),(1147,37783433377478385121067088),(1148,169328817643570),(1149,169329153187890),(1150,169330361245749),(1151,194071185047614),(1152,228705801322558),(1153,141304223498304),(1154,141295566454848),(1155,119309091897396),(1156,119309897203776),(1157,34155954856766561615052848),(1158,8191327264456402321558),(1159,3468402264857574031380),(1160,3121473),(1161,1612356293946564646),(1162,68725986730015),(1163,1612345298024800335),(1164,210562987049040),(1165,176479804309566),(1166,3449141),(1167,1873550777609060432),(1168,29319919527918515348176916),(1169,226505905651792),(1170,33249260510085932839911446),(1171,14020088513050473963612),(1172,3416405),(1173,53332153114644),(1174,127008761372838),(1175,3514721),(1176,14094924823110016024614),(1177,4501514520122959978537),(1178,1391648023146627120),(1179,1878030185027371028),(1180,1040450275608510614),(1181,210015110414430),(1182,3449173),(1183,27808430166961558508437516),(1184,1535756613347213332),(1185,1157541660789178452),(1186,14094852763866106617878),(1187,188574432346206),(1188,3579082728199984545812),(1189,1013428677710069965),(1190,210015110414398),(1191,228702781145136),(1192,7748182559818357853107012967604268),(1193,104465954152614),(1194,999917878961758343),(1195,140751985352873),(1196,972894631594008597),(1197,226503757905968),(1198,562997786539589663),(1199,549499632041312304),(1200,4612194981816908087334),(1201,1445688469291827220),(1202,19647332235247981995261972),(1203,4612235519711112765522),(1204,1085494518957334694),(1205,228704928907344),(1206,7464798320405253933127126395519024),(1207,210014103650355),(1208,3137905),(1209,3023207),(1210,9445872508951536042172),(1211,262470492037476332793191841836),(1212,959370087072440467),(1213,101167016362047),(1214,123323420617485105863835714),(1215,414377899525832712),(1216,1720437186975481918),(1217,105015844151461),(1218,3416373),(1219,5192923331761277002917761473871892),(1220,25692699239112873404039188),(1221,32644723813301223768604740),(1222,30528992889958886600376340),(1223,1711436584052072507),(1224,130857387475113),(1225,3137857),(1226,495447640419844144),(1227,169878909059120),(1228,3514709),(1229,972895730301034646),(1230,1153060607592603709),(1231,3383655),(1232,2941285),(1233,123314603042287727034376258),(1234,15089914069593136472110),(1235,210013029646387),(1236,15384967400829514850324),(1237,39216871003065760433300672767087656980),(1238,4612194981816908103728),(1239,1040432680804884615),(1240,126045754128802428943106068),(1241,28412155116925685023932436),(1242,1860047126156558406),(1243,1607847196291276870),(1244,4612194981814492184624),(1245,10478313637150787272716),(1246,12349366422),(1247,3121461),(1248,563017030140600370),(1249,1607853794636169276),(1250,563003283292438564),(1251,37783433282875301464145940),(1252,34155880939183128199897108),(1253,208915598680117),(1254,2097333),(1255,1031448573777313925),(1256,21542125576),(1257,1612345298024652847),(1258,1445688469291941908),(1259,123709555220661),(1260,208915598639164),(1261,175933739245628),(1262,871594420434165997898608394260),(1263,138555311251631),(1264,125909249663140),(1265,9482765988852080984242),(1266,563000535318773820),(1267,2531625),(1268,125909249728676),(1269,990910679572062229),(1270,1017933926403367090),(1271,1540284404713799750),(1272,3579082729299831734292),(1273,1769653),(1274,1745077),(1275,1387154318989631508),(1276,1261055727171174407),(1277,3449175),(1278,4501397412237050896406),(1279,1724930340168548422),(1280,175926222954544),(1281,175926222913567),(1282,3813571725788028250200155760373684982306095108),(1283,1819512527936544829),(1284,9298240002969432588484),(1285,1139514621721690274),(1286,3449129),(1287,4612235510914550038588),(1288,4612235510914415722556),(1289,76171182104325592368906373),(1290,972891881876004997),(1291,262473514794756239832709087236),(1292,1126026365982359730),(1293,101167217803412),(1294,11363649242107862130708),(1295,549492487162134590),(1296,137454121795771),(1297,3514711),(1298,972891881875841157),(1299,3579082729299831832596),(1300,10920927384338698674214),(1301,981897982156111924),(1302,436899747228958790),(1303,563000535318757424),(1304,1711436585461653596),(1305,1531277205324841013),(1306,3579091739246523301948),(1307,436900846606368821),(1308,563017030140698686),(1309,2398355985748044693524),(1310,292766964349321236),(1311,17181630677),(1312,972895731307806868),(1313,4612235516959917588540),(1314,4612235516959917572144),(1315,4612235516959917514800),(1316,238718270457413640),(1317,140751850356820),(1318,1531279404817883141),(1319,14020088513050473668653),(1320,1612420065151172646),(1321,193522435891294),(1322,226507784724574),(1323,1585329197751713809),(1324,1724939137335468070),(1325,1535796200598241372),(1326,567044848352607465658708041748),(1327,114860497212360430753120276),(1328,175930249584688),(1329,9445602263833815408807),(1330,1531274456545517588),(1331,3137893),(1332,1720443782971269151),(1333,153934379532305),(1334,1153054003207970897),(1335,117658348167263),(1336,1017933926738911410),(1337,563000536660975669),(1338,8389304373),(1339,14020088513050138124341),(1340,140751918506168),(1341,14020088513049064480837),(1342,3449113),(1343,2150190453584585897409895756611588),(1344,1531305793096949828),(1345,103366442524836),(1346,3579082729299630088214),(1347,4612100396326377119764),(1348,1711498158918287452),(1349,12148048020),(1350,37783433282890147018801172),(1351,2629913),(1352,4564077015301645584507787325751447),(1353,1783483730447679532),(1354,37783433354950489835978772),(1355,14610298737421724516418),(1356,4612172457769041362992),(1357,15385147560759206117436),(1358,3023201),(1359,262463238002884740209226858500),(1360,2531609),(1361,20736802824),(1362,89464680070542517336350758),(1363,846777897163571333),(1364,828761849185280148),(1365,1387155418031472676),(1366,138549807210581),(1367,12617949348),(1368,12752167062),(1369,1139536614974136484),(1370,4169419059958408093716),(1371,1531332180906229780),(1372,193520556818517),(1373,13577312605488041033805),(1374,14430150840),(1375,963871487273754782),(1376,1612349146651058246),(1377,3481897),(1378,103366442524835),(1379,1265559329550417942),(1380,1540284404713824326),(1381,1711436585126027349),(1382,1012738319093439253098075930628),(1383,186925366042709),(1384,414377900465373204),(1385,16980312257),(1386,140752589611192),(1387,562997787881906196),(1388,562996688168910868),(1389,1720442135448969310),(1390,68725315903510),(1391,3137895),(1392,140752589594808),(1393,16175079608),(1394,105565935476894),(1395,127008962560166),(1396,117658348609669),(1397,123709488111800),(1398,1135012672032972972),(1399,12617949317),(1400,1013430327178879174),(1401,16980517045),(1402,118761685827731),(1403,1130522268155822230),(1404,138555311210687),(1405,68725181661249),(1406,1843384),(1407,18790547461),(1408,14020088513050473963580),(1409,109413756452999),(1410,131957435981998),(1411,33551491928950896100589612),(1412,15385048483766427336781),(1413,34156213174254881468891184),(1414,130857387729071),(1415,1612350795918622790),(1416,1657386792527913008),(1417,1612356293946564678),(1418,8855477611152677388454),(1419,1040435979876712623),(1420,1441214007528095785),(1421,9445872513900143747260),(1422,14020088513049668362285),(1423,1080990368634101844),(1424,96723511387633340935315516),(1425,68725315903548),(1426,3579091739247999860758),(1427,1040432680938946695),(1428,8449437547608159715461),(1429,131403989008559),(1430,101167217893526),(1431,1612356294147891270),(1432,1612349146651205670),(1433,1040450275138142343),(1434,14094852772111974023247),(1435,115465624470698664615796830),(1436,202317723689008),(1437,1080943079768596521),(1438,1715907196317302832),(1439,2150175606465433851069546549665796),(1440,1612345298226036774),(1441,14228299911),(1442,188022327394323),(1443,4058747620860099018790),(1444,132506520928461),(1445,1531292598487629877),(1446,130857387729094),(1447,17181712568),(1448,1135033556780195901),(1449,102767992907182118389039124),(1450,1720443782971244575),(1451,563017030879158366),(1452,1769641),(1453,1761464),(1454,30528992813381748808515604),(1455,3023129),(1456,1026940575633997924),(1457,53332421550142),(1458,869295895098941590),(1459,968380035106226335),(1460,118210453479583),(1461,120960709206164),(1462,23623114843),(1463,193520556793941),(1464,1153060605445120093),(1465,153937332396051),(1466,106115490029732),(1467,3579091739247865479188),(1468,17181614264),(1469,127008090284179),(1470,9445872513900143747292),(1471,3689691126247949647876),(1472,7969930302377627287687),(1473,1139529467276443853),(1474,8117540287063797440645),(1475,1540282755446358035),(1476,1612350795918647366),(1477,981897982156210240),(1478,106115624247446),(1479,1585329197751640141),(1480,14647975849154721423391),(1481,30225949706249592599814150),(1482,122060220833942),(1483,968379483134885918),(1484,1585335794821406800),(1485,208924121587772),(1486,1711436585461653564),(1487,114857251049340192068108348),(1488,126035128889805808591347748),(1489,193520556703775),(1490,208915598762076),(1491,114855036976131106944147509),(1492,1182076984553898246082989165493461736971468806),(1493,6896281739058667973788143892611076),(1494,18791702665),(1495,1134986277444886544),(1496,307042983687456031321362907180),(1497,869298094323679380),(1498,106115490029716),(1499,195720251220004),(1500,14020966716625669070893),(1501,1603340847884836932),(1502,153937332477957),(1503,1711473419906539573),(1504,1134999471584419880),(1505,139101174407316),(1506,131404995559591),(1507,139101174407332),(1508,262470492037476332790708486148),(1509,25636462686),(1510,63472786966907651102848931733105393708),(1511,11363649248705133223956),(1512,1067471872701530248),(1513,130857387729111),(1514,1720568579890094159),(1515,175930249584699),(1516,108312969494662),(1517,563000535318749215),(1518,1333121018260430853),(1519,127008023158934),(1520,20736819220),(1521,1265537886321934344),(1522,216195324518236168),(1523,1720568578346590287),(1524,968378385436033183),(1525,972895727079120967),(1526,127008761233543),(1527,210014103388219),(1528,76170591758970140204089492),(1529,8043748802220791185540),(1530,981897982155816976),(1531,14905446628855839596585),(1532,132506655146159),(1533,981902380337037398),(1534,238052656554043),(1535,238052656554032),(1536,68725651284027),(1537,208919893876828),(1538,563017030140936257),(1539,118761685926023),(1540,210560839303228),(1541,549490835948290108),(1542,51681409089595),(1543,292768064666255380),(1544,292768064666238984),(1545,68725181521973),(1546,238049972002821),(1547,1139540462862303419),(1548,815204865176936471),(1549,210022760923230),(1550,886432171481282684980134993958),(1551,633901773564576422045146382498),(1552,1040450275608494216),(1553,1134993975838253151),(1554,1026924081281597608),(1555,563003286044246076),(1556,563003285909766175),(1557,14942340134597927993410),(1558,14610298741271156064322),(1559,154487894032464),(1560,436900846270316552),(1561,1080983771162443888),(1562,1711436585126035547),(1563,1720437186371412047),(1564,209461327659056),(1565,972895731106570399),(1566,972891332254245000),(1567,1085486270740832391),(1568,118761216065669),(1569,8412688191693260423366),(1570,495449289687171103),(1571,4169428084750654242847),(1572,7969952822025031950483),(1573,3579091739247865643028),(1574,436900847076155474),(1575,1761461),(1576,17181638837),(1577,138555311235258),(1578,11363649248705133256724),(1579,122060287959175),(1580,69823657410009289765077124),(1581,549499634189058140),(1582,4501514517374382620764),(1583,14497095861),(1584,1040432680939151519),(1585,7342560826347343609896),(1586,14093821435703349223455),(1587,4169459609949858037808),(1588,64683730018394713165889576),(1589,126041880375618785197236244),(1590,68915560935102388437680260),(1591,130857387704417),(1592,129757876101284),(1593,129757876101316),(1594,972895731307823254),(1595,7859128219301800099880),(1596,127008962560135),(1597,16980517048),(1598,8486358059002610696360),(1599,130857387728993),(1600,4501514517374382620752),(1601,16980123832),(1602,127008023118020),(1603,103366241099924),(1604,1031448024491663570),(1605,9445872506202488479932),(1606,999917878961823879),(1607,972895731307823239),(1608,1603340847884836900),(1609,563003285842878486),(1610,1126026915805282482),(1611,29058318356),(1612,990910679573217413),(1613,83019638153284),(1614,18790916118),(1615,999917878961578119),(1616,2150175607069896720337864199553028),(1617,1535760461839351828),(1618,562996687028076604),(1619,68725181521982),(1620,208915598639169),(1621,130857387704527),(1622,1603336997177827369),(1623,8449626707038980866180),(1624,186922681524277),(1625,1031443076219551892),(1626,1040450275608395912),(1627,2924853),(1628,972895731106570390),(1629,2150190453584401461496005454520324),(1630,36875853429412795251048468),(1631,972894631594926228),(1632,1040455223679320279),(1633,1878056574447427625),(1634,1724939137335443526),(1635,2097377),(1636,1950087779065298964),(1637,999917878962176135),(1638,1080994217999245484),(1639,122060220833927),(1640,2097367),(1641,16175079640),(1642,16175079639),(1643,1139543212245663908),(1644,8707894651363075236021),(1645,12080816263),(1646,1085491219751551172),(1647,188022998622275),(1648,139102651064525),(1649,65289853518029061671239812),(1650,7969952820925654245509),(1651,1031445275444158612),(1652,127008962543780),(1653,10323037390634055758059607120224242288054914662406),(1654,1878034033519509524),(1655,1135039063399170237),(1656,17181630648),(1657,13577312605486631624745),(1658,4612172457770383720501),(1659,1031448573509214404),(1660,495449291633590334),(1661,1031443076219535558),(1662,210014103625815),(1663,8228220748206714683528),(1664,999919528296767638),(1665,129757741736132),(1666,8449559153044570308740),(1667,1040432680335081608),(1668,9335065929974743187652),(1669,1080990916511342742),(1670,1008928925903593630),(1671,1071983718196256919),(1672,12752191651),(1673,563003285440045109),(1674,3023169),(1675,828755251310133381),(1676,1441220604597878837),(1677,262472003526792244406432153644),(1678,981901280825409620),(1679,8818579613909079687364),(1680,16980517080),(1681,17181712597),(1682,563009333559541845),(1683,3579082729299831832629),(1684,9335137994716076212392),(1685,17181638825),(1686,127008962560169),(1687,563010433071169621),(1688,123709689569415),(1689,13577312605488510509093),(1690,1468229559052197894),(1691,436900846740611094),(1692,53332153114646),(1693,16980517033),(1694,68725987065921),(1695,2535581007852476998544656895000622),(1696,16980385976),(1697,1843381),(1698,1535796198920347733),(1699,132506520756388),(1700,6789217063577542893701),(1701,1085486270606614664),(1702,3579082728198776283156),(1703,2097345),(1704,153934379515921),(1705,130857387614421),(1706,950360688592978068),(1707,125908511531156),(1708,125908377297060),(1709,131957435982001),(1710,1720497661390233703),(1711,1720443784515035223),(1712,193522435891280),(1713,2097321),(1714,11363487112520941248532),(1715,8412679160296561352741),(1716,7383678546518012167724833513504809),(1717,1085498366040055973),(1718,4169428086951623770150),(1720,1761449),(1721,3579078225700204462100),(1722,1720435537305329726),(1723,1008926177124515936),(1724,2150190460839210870385628521054212),(1725,1010274528383776625181474701374),(1726,122060287959187),(1727,7969952822025636069509),(1728,828759099802173573),(1729,423386199433142292),(1730,56494218272293881969218881507607855110),(1731,119687567288493311217205314),(1732,7969930297429825069189),(1733,8117540287063663362181),(1734,1720437186371239983),(1735,1878047778421571637),(1736,1585320401457242183),(1737,14610330271413866733609),(1738,119688268305299409180672066),(1739,1387137825308483604),(1740,262474119257666047147430658054),(1741,76473302878739515617616004),(1742,1720443784716410942),(1743,1860055373164896318),(1744,1135026966690889852),(1745,17181712577),(1746,1135030815786934396),(1747,69122005968800584523338127358726160404),(1748,1873545279245025287),(1749,981897982156013608),(1750,56494340006370119272365526436832010260),(1751,114859316620739711664037924),(1752,14905446628856040955950),(1753,1008905279020638229),(1754,101167217795220),(1755,1080962874132307989),(1756,1026919677798555669),(1757,1040445326530584712),(1758,13577312604387119996975),(1759,1040432681140428950),(1760,129661205300313452152791061),(1761,8486475169086804394118),(1762,1040435979876712617),(1763,1008893737839919200),(1764,1842018981268070406),(1765,1720442135448633391),(1766,1080990919531282601),(1767,1657386792527462447),(1768,114362497957957),(1769,1589832798251384880),(1770,1040432680335065238),(1771,1843369),(1772,129757741392005),(1774,7342632901535245418628),(1775,53332153114677),(1776,8855477612800938156182),(1777,9298167887641705095221),(1778,108202661326193491427246103),(1779,2535563671855448907461402672087084),(1780,4612194978517433884692),(1781,1585329197751697425),(1782,12655295179367144808542),(1783,3579082729299831341076),(1784,101166882300067),(1785,8523413694878959665321),(1786,436900846740611125),(1787,423386199433322518),(1788,761160019911286806)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2696165,get4 s2696165 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2696165 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x31543fb8a9f0ca9 0x1c6c388868111d2 0x37406b80bf03ee 0x16ac4ca41f78c36) (w 0x1b24449821106cf 0x51c2be885e872b 0xd1c339839518aa 0x7dc2f9824304aa)) (q (w 0x37e406b80dd02da 0x5b614180bf0836 0x1cbc3fb8b3f0a21 0x36b438d89290d02) (w 0x364456441f7817e 0x14dc6de86c884ab 0x2aac21e86730576 0x1d9462a87f704ba))) (q (q (w 0x1cbc39986811252 0x7dc1fb85150e72 0x37406b80bf0836 0xe5617c898083ef) (w 0x360a29ac2211215 0x246432845f789e2 0x17bc5d485a907ee 0x37420d8d7303ee)) (q (w 0x7de05f84e111be 0x180412789690381 0xd2a32ac307051a 0x3614131466b8da2) (w 0x1b9c4c289291352 0x26aa37fc31b0d5f 0x223c446814f0b32 0x115c6ea80e919d6)))) (q (q (q (w 0x106c06980d701ba 0x13a427788550fda 0x1f0c1298db30532 0x196c32c889509e2) (w 0xa0c5568627120a 0x86425c8d1a8b33 0x28f456882f305ee 0x36cc2cc82c7181e)) (q (w 0x241414182530836 0x196444a88550c4e 0x2d1a2cccaad0cb6 0xa1c14482ef02c6) (w 0x168c55986010a56 0x3754074888f029e 0x22343e18df701a6 0xa646d9816d0bee))) (q (q (w 0x189c482828304a6 0x196444a88550fda 0x3a62cc8aad0cb6 0xa646ea414f89c2) (w 0x8846e98a5682db 0x53c6fa459987fe 0xce2074c28301d2 0x358a0a7ccb10e26)) (q (w 0x2a7428a471381d2 0x306c63747cb8b92 0x242e51184588fef 0x2cda48cc9410875) (w 0x267c474845b01a6 0x17cc2a74941919e 0x26ae32e8d4e92d3 0x295c45bc8b71aa1))))) (q (q (q (q (w 0x2a7e2f9898c953b 0xcac19682db0455 0x3da08fc303023e 0x19746d1422b97c6) (w 0x1a043a0877685b7 0x31f2195c71b0e2e 0x1dda196c28514c6 0x331a4cec263133a)) (q (w 0x26ac6ef883f1206 0x298c4e6881e94c7 0xfdc5e44aad9356 0x14545c78b6f00b6) (w 0x1c9c34e80bd01f2 0x138445f88cf0e5a 0x2ab469c890295a3 0x26ac531881f1832))) (q (q (w 0x240e556890309c2 0x207a531c1d902b5 0x366c2a34aad95e6 0x5642a34af38a86) (w 0x5546744b3f86ae 0x23a4498415586ae 0x17c5f24931933e 0x10ec5b88776968f)) (q (w 0x1dde4c28929118a 0x157a0fec1fd1619 0xbf41424b71962a 0xc0e1818d109753) (w 0x165a550caa104c5 0xebc0e04597869e 0x188463785b50b66 0x164c2ca85f90c3e)))) (q (q (q (w 0x191424f8c4c8b6b 0x316a2dac41b0b6a 0x17e43098c6f0b42 0x16d43248643093e) (w 0x1a040d245b589c2 0x127c0d2c43b0e36 0x187c1b58d769793 0x164c5e48645183e)) (q (w 0x2f243244be38fda 0x20a46d9814317c6 0x240c20d8cc70b6a 0x331c2da888c9793) (w 0x2e449545b59792 0x19542ac838c9793 0x369c07d80d300ae 0x16cc2eb8d770906))) (q (q (w 0x22443f688550a96 0x164c2ca85f70f86 0x104c4ed85568ab3 0x1a6c07d805f0f52) (w 0x98c4c286e70db6 0x77c1e945578572 0x18846bb82e50816 0x16cc2ac89870c3e)) (q (w 0xd0c1a2849f0aae 0x1a6c4cc843d0876 0x50c13186db130a 0x106c5e488291b66) (w 0x331c15c8903061a 0x36e4495888c83bf 0x19642da81df198e 0xf4e2d98caa83bf)))))) (q (q (q (q (q (w 0x2fd22abc481111d 0x10142098515116e 0x7e42f3455987ea 0x704183828d0402) (w 0x2b343ab85888b6b 0x1c5c12286810e82 0xd1c21d89190e36 0x50c296898d068a)) (q (w 0x2c22c4c0bf0836 0x1db46b282450486 0x1d1439d81e70d02 0x184c310853b0382) (w 0x192432285770b2a 0x36a41a38589093e 0x14b43bb898d0e3e 0x21543f688910286))) (q (q (w 0x189c20d888d111e 0x2fc48186590b7e 0x19643048ddf0902 0x1a1c6bd41e783be) (w 0x3c433986bf11d2 0x1cb405780dd1062 0x28b41a383450e72 0x262c2888c4b164a)) (q (w 0x190c3228577093e 0x162648184e10836 0x246bd82a7048d 0x20c458486cd11d2) (w 0x1cb405780bd01ba 0x312c5928a2d0e5e 0x1384296841b0a22 0x1edc06985b48013)))) (q (q (q (w 0x1f5c2fb88df0ab2 0x1d0c29c424789c2 0x164c1238dc1086e 0x127c32485770b2a) (w 0x184c30f86210012 0x20a427085890bfa 0x20bc32c86090902 0x20b4415852d1042)) (q (w 0x3242004c1df03ce 0x261c36c85770e82 0xb920f3c14304c6 0x2b343ab8d690386) (w 0x32f44678741048a 0x1b4c36c8333068e 0x98c4c686130c42 0x106c0a1852d03ce))) (q (q (w 0x240c15c830d0c4e 0x120444641e7817e 0x377c304855703ce 0x2432c81df0b7e) (w 0x1c8c3a6832883cf 0x6ac5028a970e5a 0x26320d5c41b0dae 0x12ac0d58145068e)) (q (w 0x35cc62580dd01ae 0x6ae296841b11be 0x29fc33983630aa5 0xc6c179821317ee) (w 0x3704376874f062a 0x13840d580af017a 0x240c30484811052 0x208441782b90cb2))))) (q (q (q (q (w 0x264c4d341ab8a5a 0x20ac0d5882c848f 0x260ef800903ce 0x15141c381d30bd1) (w 0xc420d5c543099a 0xae43c0820b05ee 0x22440d585f91636 0x18242c68cc710aa)) (q (w 0x377c4fc8d650cb2 0x1c6c377869d0d02 0x34a424f841b0876 0x77e05c80091206) (w 0x20a424f841b144d 0x34a40ef8cc70172 0x2012004c0090cb2 0x196466341df9bbe))) (q (q (w 0x79c0ef881083cf 0x90c32040098012 0x1b4c46641df848a 0x106c693888c854f) (w 0x17e430987f685cb 0x69620d81a48623 0x12bc16389c91129 0x6964818143034a)) (q (w 0x69444684af05c9 0x331c06181a58012 0x10de4638c9085cb 0x204c404881703ed) (w 0x20420fbc81b1206 0xb940fb8539998e 0xc1c3ba41f78012 0x2f2c5338bb685cb)))) (q (q (q (w 0x15663398db08aaf 0x30c0fb865b0349 0x6946ef8810834b 0x1b9a0d2c1f70cb6) (w 0x1bfc18d83331352 0x106c51e80dd01ae 0x1626663889483ef 0x14cc0fb82c71205)) (q (w 0x16240fbc903043a 0x14e400481a51bbe 0x221a2c4c0c31bbe 0x7dc40845938d96) (w 0x30c32d8ddf112a 0x69600481a50b12 0x224a0fbc05b01f1 0xc6418d86730396))) (q (q (w 0x1bb435e80dd01e2 0x370405780bd15a2 0x3c62708903043a 0x20cc410882f1256) (w 0x72c66388288397 0x72e0d288050012 0x3c432d892b1051 0x20a44198821105e)) (q (w 0x69440281cb0cb6 0x90c4bb40098012 0x6960bc830881e3 0x2ce20e5ccfd12ed) (w 0x1332184cbcb12e2 0x8446d845898386 0x16d616389648b2b 0x10c2123c2471475))))))) (q (q (q (q (q (q (w 0x97224cc0a50932 0x1b9c4748985134e 0xada2ebc3130dca 0x17a61278a210932) (w 0x36fa320c4751981 0x1ac6dd46438522 0x195619b886c8c93 0x13aa343c1c91761)) (q (w 0xcd414d44eb8842 0x1af619a8b928537 0x92a366c137157d 0x36d439e424b958a) (w 0x1c8e25d8a868dff 0x3662199c333142d 0xc9c190473d866a 0xc9e2b38d3e8643))) (q (q (w 0x35e211ec5670479 0x36d4185474d866a 0x1dde5e589508617 0x1af23fbc65b15c1) (w 0xb5433646bd8076 0x21b65818c788cdb 0xa1a443c65b198d 0x55c0668307012e)) (q (w 0xa4c5418aef04e6 0x34c59648b78492 0x231e15c8a0b147a 0xa2417781630d71) (w 0x2bbc09d8dc71176 0x8746308a0b1506 0x196c3f688950f86 0xa4c63d8249139a)))) (q (q (q (w 0x2449589030bee 0x6bc00981148d73 0x9cc61280cd1b8e 0x231c124829315de) (w 0x1fb444a87c3043a 0x10cc1498c7b1a82 0x33648185f71256 0x1f0c10e88c7116d)) (q (w 0xa4c63d87ed112a 0x10cc2fb80cd1a82 0x1ae449582931206 0x24ac40840cd8012) (w 0x2406682931a82 0x10f40358dd08013 0xffc1af89290f56 0x32041d4878f07ea))) (q (q (w 0x15b44518bcb1156 0x342c38984e10836 0x138446f8d3b01a6 0x3344488712819b) (w 0x45632d8d62819b 0x260048299019a 0xa32066c4f10729 0x168c14d43a98bfa)) (q (w 0x100c00845f78b52 0x26c435a45fd8812 0xc5235cc1430d6e 0x2e40044247848e) (w 0x22de1ab838e8013 0x2372463c0db13f9 0x282c12548df9226 0x13fe20184fe8497))))) (q (q (q (q (w 0x168414682ef0cad 0x34c2af85610c02 0x23a44f7845b06be 0xd02481c4e1119e) (w 0x244e00b801b0022 0x373248cc4ef0535 0x19642cd4951840a 0x33224b8c87112cb)) (q (w 0x1b0428a49878286 0x24bc5ea8d51076a 0x1b4c36d88e90d36 0x21dc406814304be) (w 0x1824483847f10e6 0x2db41eb86c09317 0x27bc6a883b50a2a 0x1b6c467869b125e))) (q (q (w 0x20340a182630da6 0xb1c439884d10ee 0x1384304890708fe 0x262a4c6c0090b7e) (w 0x17d42f683370842 0x242df84e1131a 0xcdc4438970866f 0x292219bc6590012)) (q (w 0x23144ce49718286 0x3d24c5c143130a 0x2f8412f48e191c2 0x1dda4c6c24501ae) (w 0x97c2f7899d97aa 0x261447487391aca 0x50c34a86930d3a 0x2fdc44989b29363)))) (q (q (q (w 0x276e0a182bb058a 0xbcc4c28bf7129d 0x19cc4ed824704c6 0x26c407d89f900ba) (w 0x263427088671156 0x35924d8cab50286 0xbdc4498db1132e 0x13844c689b30ce6)) (q (w 0x1b224cbc05d00b6 0x23821b3c89306ce 0x175a470c42301ae 0x19cc44983670576) (w 0x16c02e8997027a 0x175e27088e1043a 0x87434d86ed1401 0xb141b34997913e))) (q (q (w 0x175c07d49b38576 0x216444d889f132e 0x3d24cbc54b1362 0xee06e803b1192) (w 0x315413181490005 0x171410c81ca8007 0xed428a831b07ee 0x2614474892f0dce)) (q (w 0xbdc00186d30db6 0xec163824705e6 0x115434288171012 0x121c22c403b9036) (w 0x1bdc3638d350293 0x23262ca89b28397 0x72c24380dd08b5 0x224c12341cb8d8e)))))) (q (q (q (q (q (w 0x14541fb81cb1192 0x1ce462a8511076a 0x1a4c34e8985119e 0x206c01d80fb0d2a) (w 0x202440b88130d0a 0xee2a58455132e 0x28a2243c98518d5 0x215a4cbc31903de)) (q (w 0xc644ca86e50bee 0x1743398a0709c2 0x874410882f00b6 0xfdc0e548579066) (w 0x25b428883b506ce 0x1d9439c83110546 0x1a7409f88cf11d2 0x3ec5f286930d32))) (q (q (w 0x20bc2a582b910ae 0x1384470821d1042 0xa6c0a4413f9066 0x145441883f71346) (w 0x233c506892f17ba 0x1b9437486ed01ba 0x4fc18d8a3d0466 0x208410e84e111c2)) (q (w 0x20cc402882f1056 0xee19b854b0076 0x223209fc8871129 0x221c4384149910e) (w 0x4fc55a81488547 0x20343448810827f 0x209434488288293 0x2401d8149027e)))) (q (q (q (w 0x16340d5403b866e 0x4fe2978d210cb2 0x77431d803309a9 0x27a42cd854315e6) (w 0x33f42c9414986a6 0x261447487391aca 0xbdc34a86930d3a 0x175c4ca80fb05e6)) (q (w 0x21ec19bc21d09c2 0x4fc0a4884d10ee 0x31fc2d0852f0012 0x14bc0a482a289ab) (w 0x135601d800909aa 0x164e26184cb1b55 0x2426a81491019 0x209226ac03b0a5e))) (q (q (w 0x14bc00484d50292 0x26ac41d403b8076 0x175e6e9851489ab 0x120c1b5834d1715) (w 0xfd44d183910726 0x16c02e86750bae 0x211441b8be500ae 0x23a44b7825e90af)) (q (w 0x25b639c872d0d02 0x72c328861d0d91 0x171c243871f0f1e 0x145428883b507ee) (w 0x215c106821512da 0x138442288370a96 0x193a10ac143131a 0x1eb435f86b90b82))))) (q (q (q (q (w 0x19cc359816f1452 0x50c5f2805b00ba 0x121c4b5416f8b56 0x14ac0b785c30b8a) (w 0x263410a85a118de 0x138441b847f0a96 0xdcc02a416f8286 0x5bc424405582f6)) (q (w 0x13542cd865d0cb2 0x1974420881f0012 0xec00484d50b36 0x24142cd82a282df) (w 0xec004862702de 0x8564d5880682df 0x5bc297814909a9 0xee01d8009042a))) (q (q (w 0x273c0b7c03308a5 0x192c28a421586b6 0xa6e1ef829a89ab 0x170e4498bf70631) (w 0x224c18a85950631 0x171648c845c8b2b 0x27a2172c9bd05c9 0x32c22745c78a5e)) (q (w 0x187c21386d51932 0x16ac0e58db08c3f 0x14441da851504ba 0x1ce44718945186e) (w 0x261446788e91206 0x3d434a86930d3a 0x21ec68584e101a6 0x21c441d8d3b0532)))) (q (q (q (w 0x242a5884d10ee 0x1fd411441cb82ea 0x8a60ba854b0532 0x268a325c2990701) (w 0x192c0e5448b8916 0x251c22c41cb8076 0x1ae60fd81c08c9f 0x240e5890716b1)) (q (w 0x45601d81150076 0x4540e5c65d1ac5 0x1dc18a403b8076 0xb1c12e824101ea) (w 0x45610c889280ef 0x16842b088db0649 0x17b4461865105de 0x23a446784e11206))) (q (q (w 0xd0419e880a864b 0xc1c0a68d068f5b 0x39c07087ad04fe 0x1fd64a886aa84ff) (w 0x215e15e82cb0d91 0x45618a81150635 0x36c2181c3030d99 0x68e2ca81150346)) (q (w 0x2c5457345958ce6 0x98c0e2831a8d9b 0x10c22f48db858a 0x246623d8ce69207) (w 0xebc00b801b0675 0xa2a4a3c35b06b2 0x2dc01d405180a2 0x251402d829a92a3)))))))) (q (q (q (q (q (q (q (w 0x7da4b5c0f908be 0xebc19e41f781ba 0xd541a68429084e 0xe4c227836b06e6) (w 0xcfa4b6c47f0722 0x10a42af804b026a 0x114c017837f0bfe 0x25b623f896d089e)) (q (w 0x87416582bd06cd 0x2fb419f49b1822a 0xd542ff842906f6 0xdee229844f12da) (w 0xd9c4b580dd0fe5 0xaf434e88cf11d2 0x8cc39c872d0596 0x8741bd849f0a22))) (q (q (w 0x2d6432e8805103e 0x2ac05a89070b36 0x1f5c410882f0a96 0x2094344882909c2) (w 0x2fda1bdc0a90012 0x25ae18d831505e6 0xdec41989071a41 0xee4a8803b0012)) (q (w 0x28aa1bdc1ef0ab1 0x19ca2acc4c30996 0x12cc4bb4951848a 0x874110879c9367) (w 0x1de44f582628f3b 0x16c636585b0939f 0x98a060c0c10ce5 0xa324edc19113ce)))) (q (q (q (w 0x24d422149e784a2 0xd4c6818cb2926b 0x109c22649eb8b1a 0x238c12e49fd8986) (w 0x1a543498985119e 0x281605b8a01993a 0x27ba503c69d14d5 0x2a8407d49ef8bea)) (q (w 0x288616380b7142f 0x98a513c5fb0899 0x10141c84a3b996e 0x299e04b80ca9493) (w 0x25d469485f919b1 0x25d62c68b7d18f6 0x3d2306c2970c19 0x12cc28b40b5816a))) (q (q (w 0xbdc1058318950f 0x26c45b686c69543 0x17b44a049b1876a 0x289c322494195b6) (w 0x289e56287d68c8b 0x20c2543c3fb150d 0x17457f4abf80ba 0x23a446784d4958b)) (q (w 0xb2c109831a89ab 0x2b862d18cfc95a3 0x2bfe05d80ad0ce9 0xcfa4a0c8e91281) (w 0x2dc03b4b038022 0x4cc09c89e880ef 0x2c562bb8b109613 0x2c6e1c9804d0711))))) (q (q (q (q (w 0x117a5bec0e70519 0x2e1a5c9c0dd06c6 0x65c1c944238846 0x2df60bd8b7c970f) (w 0x254e0ba829112a5 0x2504372872d1361 0x1de63bc894e9363 0x290a1e5c3cb0b39)) (q (w 0x1e1453b459d8592 0x159c0a18bb70e82 0x6c37e494f8ada 0x11925d8c0170022) (w 0x20ba237c42508de 0x135c32b4ba7974e 0x2f26145890d05de 0x1bf25f0c9930ca5))) (q (q (w 0x315c1b48d7d1882 0x16cc5a64be388ea 0x2fd62a788a2969b 0x2f8e442840317c5) (w 0x333c54883550df9 0x1fe4212871d08de 0xdbc5fa446f88ee 0x267c1af856b0ad2)) (q (w 0x159c3148a918efa 0xb244174bf58ada 0x2fd260cc2b915de 0x290a5fac8af0976) (w 0x15b42b38c1905f2 0x198c3064c19915e 0x1f2460c88451837 0x11dc5fa846b01d6)))) (q (q (q (w 0xa5c5488ba697eb 0x3234235890d0526 0x159c5fa86fd01da 0x22bc23b8d7d0ada) (w 0x11dc6be846f10ee 0x2ec2237cbe3110a 0x1822260c4c10992 0x243623b84c98cb6)) (q (w 0x226a237c88508de 0x1e3c455898b1a52 0x265405b8657043a 0x211440b882f05f2) (w 0x46c30682990526 0x1306260865b0ad2 0x205c422894f1135 0x34ac3068947105e))) (q (q (w 0x262e212844d18a2 0x20bc5e5866d0f1d 0xbe42ce49d793ae 0x16744eb88448b3b) (w 0x262c43b8c51105e 0x1304457856d0ace 0x1bbc16786349317 0x211417c86570f2e)) (q (w 0x24ea4ebc5690cc6 0x131443b866d0f1e 0x275c628898b105e 0x13044578bb10ad2) (w 0x13ec27b87c908ee 0x221423784d709fa 0x130610e8c4488df 0x2d92336cc4f1109)))))) (q (q (q (q (q (w 0x27dc21d498b852e 0x2a466628bca93af 0x50c18289a1176d 0x87458549a18ad2) (w 0x1eac0338d4a96cb 0x19644578a470436 0xd5c5b286091156 0x205c42289a11136)) (q (w 0x159c5ad8299052e 0x11e42b585690ada 0x1eae1b788a306be 0x1bf46be84d71521) (w 0xdbc1b888a30f56 0x11e42b5856906be 0x23443908c988ad7 0x2f2c45c878f10ee))) (q (q (w 0x119437e80d309ae 0x15b42b38c0708d2 0x1c8623c856b15ea 0x21dc05f84ad1529) (w 0x159c3908419084a 0x3ac3e4456d8ada 0x1c8626b84e708d6 0x21dc05f8ab713b9)) (q (w 0x1e5c34e8419084a 0x1e54497878f1252 0x1f2605f80f48f57 0x4422883e71b11) (w 0x21dc670835513fa 0x119437e80d30f92 0x1a743d58c0708d2 0x15b44578bcb0f2e)))) (q (q (q (w 0x11e42b5872115ea 0x11bc448866d105e 0x15e4692446f910a 0x15b627087348ad7) (w 0x123c1d58d7d06f1 0x1344026802b074e 0x32cc22683890726 0x152409c85ff0bba)) (q (w 0xd4c2e389e91a8e 0x150c2c784d08cdb 0x32cc22985ff084e 0x16f46b5472186a6) (w 0x1cd60d7839d0816 0x35ac209812900f1 0x13441d3848f0b7a 0x5f41468ae50e6a))) (q (q (w 0x11340d7859118e6 0x4c12880970132 0xcc0658d0502b6 0x1e639083530cda) (w 0x124c5ca8c9506f1 0x113426883a7091e 0xcf421480970136 0xe241c98069009a)) (q (w 0x1c841a985dd0b1e 0x119a026cb090cbe 0x102c00d8379091e 0x25c1c7839307ca) (w 0x113406581970026 0x15242ff81530c1e 0x1346ec8c730a86 0x13632f872106a6))))) (q (q (q (q (w 0x1524307826f00f1 0x197c39083530cc2 0xb1c01e404d809a 0x144a03cc7cf00d3) (w 0x197c45941299346 0x12fc2924197912e 0xf0c03843e589f2 0x13e61de85868787)) (q (w 0x30e0618ca31695 0x1812292cd150b9d 0x209a2c3c1370272 0x1f922e7c8250012) (w 0x1192336c7e90012 0xa5c56a472186d2 0x217e42f8a1c8f57 0x1c8627d84750e41))) (q (q (w 0x35f445ccc41067d 0x100c1b4872118ae 0x337227dc4fb08ea 0x44619833b17e6) (w 0x268623a80170036 0x27765fd80091a39 0x2a462a385ff08c9 0x2ade27285a90cad)) (q (w 0x2b5607680e50675 0x3d407d80391755 0x64c3c84b4b949a 0x21e42d181190f1e) (w 0x32fa08cc5790a5a 0x9432a41938c06 0x3ec220843b0072 0x8443604ba781ea)))) (q (q (q (w 0xcfc232420f841e 0x1d5c2c54bab867a 0xfec55d458b8d96 0x1dd410281109577) (w 0xf23bac1af02f2 0xb24189403d8592 0x159610e85649763 0x18325dbc09701dd)) (q (w 0xa646834be38cc2 0x4d409c855e97eb 0x19b260cc7e906de 0x31c2336c7f70236) (w 0x127c65447f78b1a 0xad615a84f4983f 0x10ea27ac2c71b1d 0x26fc4e54c4d883e))) (q (q (w 0x4e409989e0937f 0x1b924f0c5450b3e 0x2fa43d94c619b3e 0xbbc09a813705f2) (w 0x4cc0d889e08f67 0x26dc5dd49e18272 0x1c2c232875b06be 0x3c00c8625092e)) (q (w 0x15e421281bd002a 0x1d741b249b79006 0x2eee3fc87df0ebb 0x11262a884490a9d) (w 0x8fa61ac4a31869 0x31ae0cf8df100d6 0x1cda42dc5eb10b5 0x27a43f2800919a2))))))) (q (q (q (q (q (q (w 0x244fa870698e3 0x27d600a8019001e 0x200c4f085790e05 0x5400780190b7e) (w 0x4cc0d88c6a98fb 0x2f92635c1b7026a 0x11e41814c8d843a 0x306264ecad3052e)) (q (w 0x646384ca38076 0x4e40998015001e 0x11341a189b698e3 0x1c1c24f84250b0e) (w 0x18542738d2511aa 0x3ac23c87030f7a 0xc0c40189e118fa 0x16fc14b8c9d137a))) (q (q (w 0xc0e00a800f0032 0xae41648aaf0fad 0xa6463548d58266 0x1f7c46a88650fa6) (w 0x1c0c40187090ff2 0x3c00c85bf13c2 0x1ac00e4865802a 0x641048221033a)) (q (w 0x4d40998015001e 0x8261818864833b 0x67610e819d0fa5 0x88665189f51831) (w 0x15441fd80431775 0x17ac6ba85d10a9e 0x8c455b88dd0b46 0x267c10482210eb6)))) (q (q (q (w 0x1bac3b286e511d2 0x64384819d0632 0x6761818015001e 0x168c3f480b7066d) (w 0xa643b887010f66 0x6741778d110526 0x1c2410482210eb6 0x5400780190606)) (q (w 0x2d3a0cec7f90fbe 0x1fb2104c663053e 0x2dc2110c19d0472 0x6dc09c81350b7e) (w 0x6c41758a268273 0x88414981bd837a 0xbfc2e5430384a6 0xbfe2bc85a30c2a))) (q (q (w 0x1ac447482ef17dd 0x10c3be82991a22 0xc1458081e90432 0x168c30a896105fe) (w 0x4e43ad87f9038e 0x1c2419787d30592 0x5400780190442 0x6440183030ee2)) (q (w 0x1fc209cc015001e 0x4e62df813913c2 0x6400780cb1071 0x4e432d8c710b7e) (w 0x7a60ce87ed08fa 0x131c64583cb0c89 0xc0c13681e88607 0x16fc23e8c711072))))) (q (q (q (q (w 0x4e432d866d0362 0x16d20d8c19d0fda 0x1c2410e81430f66 0x2439b82210172) (w 0x1dc409c81b10fca 0x5400780190e06 0x7a414c87d283d3 0x4e40ce87ed0cda)) (q (w 0x6743f6865b18e2 0x1cdc23b8c510272 0x196c0d887e50012 0x5400780190272) (w 0x119209cc19d0fda 0x158c3ad419d88ee 0x7a623c8baa8363 0xe941d5850b0a0e))) (q (q (w 0x168c0d842218272 0x1c0410e89950b42 0x46c32d8d2b0502 0x11a43de82f90682) (w 0xcfc0ce84d708ee 0x156a0d8c139067a 0x26e44ca875b0b42 0x4e419e8341043a)) (q (w 0x9b45ac870084db 0x67426b81b10e1a 0xbe41108d7708ee 0xe9419e83ab0f7a) (w 0x67609c833f073e 0x6c6075847908d1 0x4e419f833d033a 0x2bc05e8672833b)))) (q (q (q (w 0x156c10085ba8443 0x16c423426d8abe 0x63412282431b26 0xc0e0a18a1d1452) (w 0x2eca182c47308a1 0x112219bc24905b2 0x141a1e5ca970de2 0xcfc19e81e90362)) (q (w 0x6745c5829715d6 0x4e41d5839f074a 0xd042df8a08833b 0x6c609c839f0676) (w 0x189c0d8818b0e05 0x277423e8d088363 0xcfc19d81b10e1a 0xeac1cf83a5033a))) (q (q (w 0x15e419541b18272 0x282425687030876 0x277420d80bf0e1a 0x16fc23f81e98e0e) (w 0x6745fd833b0682 0xe7c1d281b11aee 0x1c5a283c1390756 0x158e21d8a9510b6)) (q (w 0xcec1a085bf03d1 0x6c46bb819d17f6 0x4e41d5839f074a 0xcfc19d850719c6) (w 0x32a0d8c13904a6 0x1ac20b41e984a6 0x338a283c389071e 0x4e4129833f0676)))))) (q (q (q (q (q (w 0x28245b045b588fe 0x277419d83410b7e 0xe7c1d5819d0b6a 0x33d2322c139074a) (w 0x15e42408d77095a 0x1c1c5fd841b0c8a 0x6742da89dd0e1a 0x4e41d2839f0756)) (q (w 0x2fc16482648c8b 0x1ac104801d0e12 0x19141c7850700ae 0x16d438389dd0e1a) (w 0xcec2df81b10e02 0xe941d5819d067a 0x1c1a0d8c139073e 0x141c28f844d0e26))) (q (q (w 0x1bf42df89570712 0x2fec19f833d0676 0xe7c1d283ab033a 0x8260d887710272) (w 0x82423f82830e0d 0xe941d5819d17f6 0x8260d88139073e 0xa4c12487fb0c09)) (q (w 0xcec1a085bf1412 0x4e41cf83ab067e 0x189c10481b10ee2 0x99623f844c8413) (w 0x99412489e318a1 0x82438689dd08fe 0x67419f833b0682 0x4e41cf83a50756)))) (q (q (q (w 0x11720cec1b10ee2 0x33dc50441b18bda 0xc9c16b862a8413 0x274c0f642d78d96) (w 0x244458c41ed8a5a 0x141e167862f08bb 0x110a28fc36b1885 0x110e4c288d10c6e)) (q (w 0x16d64c288d11b5d 0x2632061c2d50185 0x1992317c0ad0286 0x12c428b424b8496) (w 0xdd61ba8b4c8c6f 0x57a322c0570721 0x19b62298919006e 0x57c1a98d051911))) (q (q (w 0x19b623e866d0066 0x113464c835302bd 0x5be01b816e8e27 0x1c4c38bc3531a09) (w 0x182a389c16f02be 0x150a3d9c2970cc2 0x1c5c65947bd8b1e 0x1f7e2808d008e2f)) (q (w 0x2ec233fc2c90cfd 0x6c431447f1843a 0x1b4c34088cf0f12 0x1fe621283048363) (w 0x109401b80330609 0x1fee4ac8262860b 0x20e62ad83f108c9 0x211e1f683f108d5))))) (q (q (q (q (w 0x98a42dc52d16b9 0x3122432c0b705aa 0x16411148d58852 0x1a0c33986cf01ba) (w 0xc6c18a81eb0d92 0x14441ec840080b3 0x50c42d42238a2e 0x145e27b8d008803)) (q (w 0x3372367c501128d 0x17fc2a3485b86de 0x255e23f83531966 0x258621480c7089d) (w 0x1aee39c86bb0e5d 0x24c02d83bf16fd 0x2b1407d810b0882 0x1a6c353899901ea))) (q (q (w 0x11e469043bf8172 0x36c20d8a848883 0x2a8461586c8936f 0x27762708c2693a7) (w 0x27861b7803b104d 0x424f1c3e7082d 0x22e21b4cbf306d2 0x20e41f4804f0146)) (q (w 0x14bc573826d108e 0x13e1b7847918fe 0x9b41ce83e90a3d 0xf1451543e98ab6) (w 0x175a28fc48f07ce 0xbe44f24839843a 0x379a4fac2cf1173 0x35c44024a278b52)))) (q (q (q (w 0x20cc42984c11453 0x20d421985cf0882 0x31142d08d0e8983 0x2ade10e8a28950b) (w 0xfa42ff8469150a 0x14cc260836f16b6 0x173c220883308f2 0x2652260c8350866)) (q (w 0x20ac0278853156e 0x20cc3eb82f90982 0x20d421985cf0882 0x11e456944c189ce) (w 0x207a575c835156f 0x10cc2e78aeb0982 0xd7c58944c1906a 0x267c474846b11ba))) (q (q (w 0xc644ca86e509ae 0x2c4e30d8ada95d7 0x1be437886c3185a 0x20ac2c4858a8d87) (w 0x1b0c224852b0a5a 0x172c1fd83f70aee 0x267c474876519e6 0x20bc41086e50dd6)) (q (w 0x20cc10e817f0012 0x20d421985cf0882 0x34042cb83688b13 0x2b6c41584d708d6) (w 0x1f5c2f5852b0a5a 0x20d4220883308f2 0xd7c4cd828c8de3 0x266e2a8854f02c6))))))))) (q (q (q (q (q (q (q (q (w 0x73c4bb89d31625 0x33cc2e583fb07ee 0x1bc44cd899f0ebe 0xbcc177882f1042) (w 0xc6c23c8aeb05ee 0x173c2208833043a 0x73c2c546f1906a 0x33cc2e5852d07f6)) (q (w 0x1e4c3a587651336 0x162418d86f10f22 0x2bac17782f305ee 0x11e4417882d10a6) (w 0x11040758833043a 0x10cc2e784c10f6e 0x17fc1f441cf906a 0x73c1b78939009e))) (q (q (w 0x110423c87d701d6 0x1edc41a84330b9e 0xca41e5404f8982 0x13c51441cf971e) (w 0x13e41a84330b9e 0x11e40278ad3103d 0x13e41a84330b9e 0x2fbc2e581670479)) (q (w 0x267c47487651662 0x1b9437584ed09e6 0x87417c8319132a 0x13c2648828847b) (w 0x20d421985cf08f2 0x20943448834809f 0x33943cf43cb809e 0x20e42cc835f07ea)))) (q (q (q (w 0x209c0ce84e1124a 0x34c07580e701c2 0xd540338dc28983 0x58c52c44ed8016) (w 0xea630983a915b6 0xd342ac861f1455 0x18c1c8839306da 0xfd43cf84ed0ee2)) (q (w 0x20cc42988390b32 0xda423444ed9052 0x10946708b950a02 0xea436a84ec8ab3) (w 0x209c270899505de 0xf2c41484c10ab2 0x1f5c41585310a5a 0x13c4838825106a))) (q (q (w 0x20cc40f821d10a6 0x370a1d4c82d100a 0x2f9406580570026 0x15642a4813b0066) (w 0x99426080a90c76 0x17fc29588291966 0xd4c0a486090d12 0x20cc429821d0752)) (q (w 0x241c41288350fae 0x20b440f8805009e 0xf2e07585588753 0x1f5c1d4803b104e) (w 0x13c4128965120e 0x2a145ef43a9906a 0x221c4f088271052 0x13c41288350076))))) (q (q (q (q (w 0x319444388288983 0x1b9447484c1105a 0xea43db82f90632 0x20d44b28833043a) (w 0x207c402804f104a 0x241c30743a9852e 0x241c5ac804f0752 0x2c14088404f809e)) (q (w 0x2f92088c4610eea 0x141a0a2c145017a 0x11862bc83a98976 0x87430a82cf1489) (w 0x252c3908a2a8983 0x9b2276c481084a 0x15661b7852f09f6 0x39428d8c410ee1))) (q (q (w 0x182449c846501da 0x13b42ac83e90bfe 0x16fc3eb864106de 0x2ffc3cb44ed8902) (w 0x874416804f10f2 0x12a44ec4559900a 0x172c40c857f056a 0x1b9c37588d10eca)) (q (w 0x20bc41082cf14c2 0x214c22a804f0a16 0x1564402821d0b7e 0xad417c89b8856b) (w 0x2014416804f043a 0x156633187aa856b 0x323a2c4c0eb0e39 0x106c625461f86ee)))) (q (q (q (w 0x1c7605c86f1895a 0x1eae53583ff185d 0x262a24cc4990565 0xa5c307481981d6) (w 0x214e25689b69073 0x23a4361c6c30891 0x1c744834925933e 0x11e4413804f09c2)) (q (w 0x8e4414471d9072 0x13b4419471d8e3a 0xa0e14188049073 0x119c4dbc4970c09) (w 0x31ca4f0c0970136 0x147c1c44a298b1e 0x28aa522c70b06de 0x2a161e28a598806))) (q (q (w 0xb3c546c0b91519 0x127c54284bf104a 0x13c38e881f0c2a 0x18b464b8788950b) (w 0xb3c05c80d315d7 0x127c25f8d01104a 0x209c52c804f0c2a 0x207c1e2851f150a)) (q (w 0x1476414851d0e3a 0x139c17c808d0a25 0x296607587b6811b 0xfd423c8d01011a) (w 0x1474027851f093e 0x307a046c71d103e 0x1384289872f11a2 0x127c1fa808d104e)))))) (q (q (q (q (q (w 0x13c38e881f0a3a 0x11cc2128464811b 0xf1404684d08a27 0x13c28e850b0c4e) (w 0x14762c88c72811b 0x25da28fc6151149 0x17fc5044a85916a 0x2c4e23f8cb306a6)) (q (w 0x168c4cf88e91139 0x2ae42728b4a913b 0x140c5154ab9895e 0x29245154b4d8a02) (w 0xcca524c7d706d2 0xda41c44b4f804e 0x2d762388ce106a6 0x157a5b0c36908d5))) (q (q (w 0x16ec1b7852f0402 0x2dbc0e742018b72 0x16e61ce8d0c839f 0x11a25b8c627009d) (w 0x3941444bab86ee 0x25cc2e44bb184a2 0x1c7441c86648b93 0x20e60278627147e)) (q (w 0x20cc40f8b590569 0x189c51f871d0cca 0x14a41cc839009e 0xbbc5ac828d13be) (w 0x32c51c809b0daa 0xe241c984630056 0x109465f834d0816 0x1c7440f86150c4e)))) (q (q (q (w 0x14c451f865f1052 0x28e204dc839009e 0x26c5a687b705f2 0x20a438e881f0c2a) (w 0x13c51f88390cbe 0x189c3f18a2a8137 0x28fc41c865f009e 0x25ce212844f197e)) (q (w 0x18141aa80a10ee1 0x114422789730926 0x2e546678531084a 0x2341c944938136) (w 0x299c64c80350056 0x109404d8b950926 0x299c2478d00806b 0xe4c1e7802b09a2))) (q (q (w 0xf441a9808d009a 0x197c02786271aae 0x2e5404b833c809b 0xd204dc513199e) (w 0xd651f8839009a 0x109464c8a6717bd 0x112c522404d806a 0x1eda026c035009a)) (q (w 0x2e5416780eb1852 0x127c38e881f009e 0xfac2d98d0e8897 0x112c2478a2b1972) (w 0x183c0268cbf089e 0x20e432f8829006a 0x28aa01ac425147e 0x35f43b8404d898a))))) (q (q (q (q (w 0x124e23880348897 0x11cc64c809b16d5 0x12fc026409b884a 0x20e64fb8a32809b) (w 0x2f7a4b9c2050b75 0x2e224fbc35515aa 0x1b1a515c39515be 0x18b427788930782)) (q (w 0x33f449d86530c56 0x1b4c34088e90f12 0x1243834a338c2a 0x135251cc0970056) (w 0x75435c44d589c2 0x1ae60cc81d58556 0x5d41488d491515 0x2dc413429182a2))) (q (q (w 0xd7c4588be8948b 0x3ac233846b0c06 0x35406c82f08c07 0x10ec1dd8b7e81ab) (w 0xdcc5f642f1887a 0x27b621789ec9163 0x9cc13e89730ab9 0x93256fc2490bd2)) (q (w 0x93612482730502 0x5e458682050519 0x6c5a48ade840b 0x157c14683ed0556) (w 0x10a42fd82490a5e 0x10bc051809d085a 0xaac13e827295bf 0xf4c00d42ab8492)))) (q (q (q (w 0x151c2a283cd0b3e 0x22ec16e826b161b 0x17ec0d9852f0bd2 0x10bc051842d0852) (w 0xaac56f855c85bb 0xaae297809d05ba 0xfb45828b490035 0x1814311855f0aba)) (q (w 0x6e429782490556 0x22ec1378b0c85bb 0xac416e824d012e 0xacc31082af0c46) (w 0x14bc0d982ab0c0a 0x784557424d8492 0x5e40e081570a8a 0xaae12680190a5e))) (q (q (w 0x9bc2a2859112e5 0x81414682890382 0x93400c8249012e 0xaac2ae855f07da) (w 0x78413b42b18a5e 0x2caa0f0c1570a8a 0xac40f081c10526 0x6412682ab0aba)) (q (w 0x22c20f0c2490a5e 0x1fdc3ff424d8a5e 0x200c155c1330272 0x5ec59f833c8563) (w 0x14bc2ae855b026a 0x17544e642b383c2 0xcec136854305bb 0x14bc126833d074a))))))) (q (q (q (q (q (q (w 0x14bc59f82b303c2 0x1ffc16e854483c3 0xacc0f081330272 0x67439541e18a5e) (w 0xace1bb8bec849b 0x1eba09cc1390ffd 0xb7640d88490e4a 0xdde31283a70b75)) (q (w 0xbf416c815716e9 0x17ee34e88f08bd3 0x203a310c9d11405 0x87a395c80d0012) (w 0x251c2a1421f9676 0x30e20d80c28fef 0x1ffe43d88b31112 0x23c643d80b916a5))) (q (q (w 0x251e2138cdb08a1 0x25ce58281b90c49 0x11424c1c24f1305 0x1b40158c6f0bfe) (w 0xe241c784130bb2 0xd4c28e445188fe 0xd3420583928a3b 0x2b140fb86d693a3)) (q (w 0x22f40fa893a95bf 0x2306460843c961b 0x16220e8c1d10785 0x11ec4a543c389fa) (w 0x252e23f8cfa8b13 0x17a242dc47510b5 0x159c2c545e98602 0x1c4e23f87128b17)))) (q (q (q (w 0x1b322b4c5690b61 0xebc4d045b18a5e 0x1b3610d8b46875f 0x83a4c6c0ad1319) (w 0x1740a241a98352 0x40e0d48102828b 0xa120d4c0bf1069 0x1fd4458833d0142)) (q (w 0x14bc6968de102ea 0x55412640a18272 0xa546e2420f84a2 0x2e945a7429585fa) (w 0x28a24d0c4390876 0x22944d04a29869e 0x2686008824c914b 0xdd4320834f075d))) (q (q (w 0x103242dc5bf10b6 0xa745ad4b3b88f2 0x29a44c98634968f 0x2d3e2708c5c969b) (w 0xdac2db818f0711 0xa3c5d445b798de 0x23e616a88f896a7 0x24b25bac3570a8d)) (q (w 0x145c269492d8a5e 0x1f3a269c477172a 0xa6440e4b7f9316 0x9fc14c8dc4974b) (w 0x2274372427f95d2 0x2ece56a84689753 0x20d25d2cba515f9 0x24143064bbb816e))))) (q (q (q (q (w 0xa4c1854be99096 0x2fbe05481a917db 0x2fce2858197198d 0x267c50e86e303bd) (w 0x1adc35a8985118a 0xdbc454852d0322 0x77e43588af06be 0x2dfa35aca9f1311)) (q (w 0x1712371c0d301b6 0x9144718cbb00b6 0xc0c5ee81910bea 0x233c5618a1d18aa) (w 0x1a543498699130a 0x87443588af01ea 0x12045f4814317e6 0x2e922e2cba50a16))) (q (q (w 0x142c2408be9179e 0x1b9c5ee859491c7 0x238c36c89851586 0x22bc2e280d701ba) (w 0x12045f4821d10d6 0x222c5d28bf30a16 0x152458a88a88b2b 0x1d94131813b0b8e)) (q (w 0x2c6437386eb130a 0x2e941a9821d058e 0x12042858be917e6 0x341d084308b8b) (w 0x362ff8d051412 0xc6c06b80dd0d5d 0x21f420d82c7147a 0x22845f4821d0b8a)))) (q (q (q (w 0x2e94285886b0b2a 0x10c64458bf30902 0x10c62188d43009d 0xd7c295857716c9) (w 0xd3c1c485470a92 0x12045d28da51b42 0x2ea4501459597e6 0xd7c3e785c585f2)) (q (w 0x13dc6808af101d6 0x2f4c45485a30b2a 0x50c45084fb0402 0x16fc24088030276) (w 0x2fcc10e8c4f106a 0xd3c50a44f7974a 0x36946d085950e1a 0x3ac27e85171afa))) (q (q (w 0xd7c1b885c50f9e 0x168c5d2821d0902 0x165640184fb17e6 0x36946d0834f0711) (w 0x200c27d859515e2 0x17c3d845958902 0x368438681df1676 0x145c4778d7d08d6)) (q (w 0x78c07584fd10fa 0x8f42be87cf0786 0x168c2ca88a1086e 0x313c41a848110d6) (w 0x13dc5d28bf3043a 0x2ecc1c441df8862 0x9b46d285ff1882 0x200c1b7864109f6)))))) (q (q (q (q (q (w 0x78e5f985bf0902 0x120428581df17d1 0x77e21881e31152 0x77e0ef8d431775) (w 0x78e21384bf1911 0x37ca218c6611ac5 0x18041278b59045a 0x1ce426a422d8532)) (q (w 0x95227bc6930d3a 0x95627087270e72 0x1845588a1d1069 0xbbc21e802505e2) (w 0x1e545ea8d750bde 0xfe43888ac91446 0x145426a83d707b6 0x1a04270841b10d6))) (q (q (w 0x287440e406184aa 0x1af4558816d106a 0x194417785ef087a 0xf5c1ef88a919f2) (w 0x233c4748ac9116a 0x184397872d1252 0x106c40182550d02 0x3a440e406189c2)) (q (w 0x1843f5883100ba 0x34c43588af0956 0x312c07a80dd01ae 0x1c6a030c41b09c2) (w 0x225a074c831182a 0x92437181df1a6e 0x77c44b84e1009e 0x1384425841b146e)))) (q (q (q (w 0x13a12ac1df112e 0x18407d42f1939a 0x1ce4069869d17de 0xc3420d8511164a) (w 0x12bc0ef889704aa 0x77c44b82f109c2 0x1840ef8de280c3 0x188c2138c9480c3)) (q (w 0xf4c0e08da1049e 0x1474297880317f2 0x361c4be42559452 0x1d61e4807485e3) (w 0xe421e4c4af10f9 0x29bc28843db86da 0x16c02281f687f3 0x11605e8dc91062))) (q (q (w 0x11421d80e904f1 0x2fdc18c81ef03e6 0x106c1cd86c712ee 0x45a022c4d909be) (w 0x147c39740e989c2 0x351421c83b31732 0x209c2e780610836 0x8842e141ef904a)) (q (w 0x1bbc34e8bb903ee 0x106c21d8821105e 0x173c4128061131e 0x1ce407441f3904e) (w 0x209c2e7806103e6 0x328408b40e9904a 0x1e1c34e892f03ee 0x2bc05e80e90f12))))) (q (q (q (q (w 0x106c410882f0876 0x209441385cf00c2 0x372407a40e983de 0x137c26c84570736) (w 0x7dc08b898f008a 0x1a7439787871772 0x1c6c49489990dde 0x173c03081ef01d2)) (q (w 0x209c410882f104a 0x3d455f80fa808b 0x1c74600881e81d3 0xb342c28a9883df) (w 0x2a8440f41f38426 0x16c0b243b38e3a 0x2e641ec8b4b1b92 0x283453e892f022e))) (q (q (w 0x1b9c37486ed1252 0x20bc365820b0766 0x207c0f781f31042 0x2dc441a84ad0e3a) (w 0x64402f839682cb 0x121420e84f90a6e 0x2e641ec85050736 0x24a43ab870f022e)) (q (w 0x1ba450686e711a2 0x18da0c8c6ed125e 0x137c26c839b1346 0x124c41243979046) (w 0x10765a0882a8767 0x372a21cc4e11619 0x234452782d71126 0x45437286e711d2)))) (q (q (q (w 0xb3c30a86c70736 0x322216bc4a9097a 0x2344580882b1ab2 0x20143368b190dce) (w 0x185423d82cf16b2 0x32a22bcb71106a 0x2c4c1f780330cfa 0x20ac1a985491296)) (q (w 0x148428385770af2 0x23402684c50a32 0x25743db8457093e 0x20cc01a821d104e) (w 0x2dc441a8d230cbe 0x2d64402871d103e 0x2cf430c403588f6 0x1302026c2bf05e6))) (q (q (w 0x112046c04f0af2 0x207a022c433095a 0x1542046c08d0e3a 0x268a065c5a702ce) (w 0xeca22bc579186a 0x2bec0274485895a 0x209420d871d103e 0x33544134035806a)) (q (w 0xad44134493806a 0x20cc38e881f006a 0x11dc5ac42b58926 0x124c41984ed056a) (w 0x182201ac035104e 0x139c50f42b58cca 0x20a4242804e8927 0xbe42494485806a)))))))) (q (q (q (q (q (q (w 0xd460288288927 0x185426b871d103e 0x23441944c1809e 0x19dc497822289b3) (w 0x1d4450387490e9e 0x13b453f841c89db 0x20bc47280bd015e 0x1c7440f81f31042)) (q (w 0x20ac0b2870f009e 0x34c01a88290b7e 0xd5c1a88a491a02 0xecc0f78d7d0ee2) (w 0x13044028485009e 0xdc41af834316b2 0x2be1b7882d06fe 0x23441583570895))) (q (q (w 0x20141b880af1066 0x1362046c4c116b2 0xbc1a8882b1492 0x11ac2158ad506ae) (w 0x20143eb808d08ca 0xad2046c4c116b2 0x13c313871d006a 0x102c50a8d46815f)) (q (w 0x119c2498a58817b 0xd441485470bfe 0x1304242871d103e 0x1eda1bfc04f0c2a) (w 0x3ac10d805f0c42 0x104c680879f01a6 0xdfc01683931492 0x35f462b8771017a)))) (q (q (q (w 0x2bc04684c1100a 0x2f65ac871d103e 0x340439c80d3140d 0x104c1b48b990f3e) (w 0xe4c1c783f50816 0x23426088050fae 0x2d6402780af0766 0x45a046c0351052)) (q (w 0x19dc376873913a6 0x3e434a869b0d3a 0x12140f98821105e 0x1c7440f804f0766) (w 0x34f207cc0351052 0x1e7c10d819113a6 0xcfc1b480670762 0x119c2358d01085a))) (q (q (w 0x15c64f80f901a6 0x20ac0b281f3011a 0x16fc1d981ef017a 0x208441787d7015e) (w 0x13044028485009e 0x207c01a882916b2 0x1c4c6ac408d8e3a 0x2ff43cb40af84ca)) (q (w 0x2c7205ecbcd12ee 0x3e616682131872 0x1b94376892f09a9 0x2344ee882682cb) (w 0x12d438e881f059e 0x23601a8829009e 0x64630a84e11809 0x1c7440f80450505))))) (q (q (q (q (w 0x241c01a8829009e 0xd60468479104e 0x1d32022c14d1a2d 0x23622f804f816a) (w 0x12c428783b70c51 0x36c211804e816b 0x1d62027c4e31196 0x136c3bb414d8946)) (q (w 0xb6401a41ef8c36 0xa0e170803483e7 0x2d12170c3bb14f5 0xf22002c0050e7a) (w 0x372c3aa437f896a 0x22f432983e312ee 0x24a42e0891e8767 0xf26256843b152a))) (q (q (w 0xa121f1c96904b9 0x93220ec1750fea 0x2cbc56d444b9756 0x222469c887a890b) (w 0x262c3e64493912a 0x124c260c0d301b6 0x18443e44939112 0x130456e44d99116)) (q (w 0x2403087ff0482 0x11e423f887b1112 0x2d9c44444c18c1a 0x24544ee82410f9a) (w 0x185416a84b51382 0x19744598895052e 0x1c62260c2390982 0xcc65744ed817e)))) (q (q (q (w 0x11fc1a98cb313d2 0x141e36e862889f3 0x24da287c0bf121d 0x1f2413c86950bea) (w 0x262c3df4279817e 0x1bc228ec0d301b6 0x104058451f89c2 0x287c16982c303ea)) (q (w 0x34bc59280b3018a 0x147c516861513ba 0x2c6256841b09c2 0x120423c847f0925) (w 0x7d63d9824918be 0x1302249c9bf10c9 0x7d60fa80350f66 0xe22260c4ff1865))) (q (q (w 0x287417a436d86da 0x2a5c5ea85ef0bda 0x139c1da8b731722 0x36607a80d909ba) (w 0x328217ac4710795 0x35440fb8511011e 0xd2047ca6b07fa 0x394126428f851e)) (q (w 0x2dc01a43fd81da 0x13fe340886489bb 0x39456a833d0711 0x145c1b440ed81da) (w 0x147e23a80e515ea 0xd229bc6251431 0x12c411d459594ea 0x169e34186de8477)))))) (q (q (q (q (q (w 0x16ea2e0c8e91abd 0xefc37645c38cc2 0x27fc49d43bf9632 0x171e2e087108b8b) (w 0x149418d45cf91ce 0x27ec4f7825a8a4b 0x357c3cb87910d02 0x2a846d8896a8c33)) (q (w 0x18a623c84d88c43 0x2dea31bc60904aa 0x136419d866d88f2 0xac429782551162) (w 0x17542a18545006e 0x9562978c6f0c6e 0x358c158c5db1be5 0x31e231bc52f0532))) (q (q (w 0x2f64177817b00a2 0xd412082510cfe 0x3012028c13b03c2 0x19de07280e114de) (w 0xa1c1778be11a31 0x144436833b0cee 0x150c2a280370c2a 0x31bc2d085d50c0e)) (q (w 0x1460f080350a5e 0x31bc0f086370355 0x27b400d41ab8a5e 0x19dc1ab833a8cef) (w 0x6ac2c8858f0382 0x14bc63785b317f2 0x146028852f1162 0x6ae4748d5f10dd)))) (q (q (q (w 0x29dc302877d084e 0x70430a8a710c46 0x1ef42bb85910022 0x16840288c73195e) (w 0x31bc31b85b317f2 0x78401a8d130a5e 0x151409d89c480a3 0x90412781c10b22)) (q (w 0xd42978bf900a2 0x2c243f2405183c2 0x78401a8d1300a2 0xf5c3aa405184aa) (w 0x24bc5cd862b0a2a 0xcd425184b111a2 0x18644ee878f0f2a 0xf5e30a8d5f09c2))) (q (q (w 0x189230cc35310dd 0x32542338497892e 0x2b545ec8251085a 0x344c1eb86190566) (w 0x4ec01b81b30386 0x150c2a284cd0266 0x1445ac86090baa 0x14cc2df82550592)) (q (w 0x31bc2d081e1006a 0xf3c63940518a5e 0x14bc10a8a1306b6 0x95629786d5049a) (w 0x144186850b0569 0xf3e2cf84cc86b7 0x12d431988d30a21 0x16d439743d78aee))))) (q (q (q (q (w 0x4ec25a859f8a22 0x47453783d70a8a 0x157c1f883f304fa 0x34102837d0b76) (w 0x14bc63780a3014a 0x11fc26c82c904a2 0x19946b1860b06b6 0xd4186850b00a2)) (q (w 0xe741e7400d83c2 0x18944b981b304da 0x31bc0f0800d0c0a 0x19946b182510a5e) (w 0x36186850b00a2 0xe84136837d1411 0x22c4126800d074e 0x11e41ad80510a5e))) (q (q (w 0x344c43d400d86b6 0x185452340a59166 0x15dc2ca880d043a 0xd5c05284d918e6) (w 0x3423f815508f2 0x78401a805106b6 0x14623c8cb4801b 0x3542102c2c70a49)) (q (w 0xd6e10e83ff0b9a 0x1da102c21d0409 0xe9e377869d0d02 0x1954555805b1545) (w 0xe9c38d843d0bea 0x8141fd83f70666 0xdac5e280110906 0x168443780bf003e)))) (w 0x40b 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,51177428023221085793878941840464576518),(2,846783027168961058541333479443),(3,1616859344019447902),(4,16979255381),(6,1135034115059097665),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,657604719426961424),(24,98967322140813),(26,1474612),(29,139103724535895),(30,563003284097769503),(31,1612345298024325127),(34,828757450534731909),(37,127008760733831),(38,563009331411771440),(39,6937277362911205783909408464011295),(40,127008023019656),(41,8486470664935945076903),(42,127004264505479),(44,29233155003409967067571156671931067075947470667780),(48,138546787311701),(52,53330676457503),(58,114910508982404),(59,11807303469802111639605),(60,9297870650066969567285),(61,127006949040225),(65,1026920227353051177),(70,56830176156968597671105409694923145234),(71,479164098140097501676616102536498739552260),(73,1531274456545288211),(77,999920077985456290),(80,8855477612800938156164),(82,76171182027701718755057717),(87,8449599694788139319464),(88,37782843009597786450051125),(90,114860939934234693262360653),(94,20771337602317228685814129921599324204),(96,14942159966418610831366),(97,562997787881807922),(101,13208377720165357707305),(102,14093821435702678134815),(103,14228553877),(104,123160269340830),(106,262463238002884740210099412996),(108,38094646344438330236559806722780034610093120282644),(116,15090697708023262289940),(118,7969961828122493116548),(120,2150158270771006118239079124811820),(124,4612235513111626752041),(127,999901932284960910),(129,18611342099260499994968268333807779889),(130,33249260523574189116170278),(136,72544072550039134290772134),(138,14906410425567597305916),(139,1585335794821480533),(140,4612194981816908365865),(141,139103322169528),(143,77380587377133458239512721),(145,633893309312739995191319216287),(148,8276094662233603991441755194736706),(149,138554573168781),(150,14430150825),(151,12752167047),(152,139102516682936),(156,1966243),(159,9335137995816191819944),(162,454910294830161925),(164,9335083949870810562728),(166,170159794904020160678759362092146545410094),(167,508963388446498869),(170,127008962322565),(173,810742502202318980),(174,1026915284316102788),(175,1026919682362613892),(176,1026919682631049348),(178,176478126530639),(181,1324083581899038726),(182,127004935733398),(183,990910679572848773),(187,1040432680335081607),(190,1035923583082487942),(196,16980287681),(197,563012082606710825),(199,131957436063918),(200,68725987008577),(201,972894631259168916),(203,1157563651021733984),(206,80273342496881),(209,14906410425567597305909),(210,1040429382202810518),(212,1135006070466060309),(213,124829487036505857838555220),(214,1806001728584532012),(216,93394131737687874263891990),(218,115154353777909426801123369),(221,37783101313563211451580452),(222,1135012671562997812),(223,2150158270771006118244577354039340),(224,102266259734690),(227,13245325257006199382081),(229,16980123817),(231,487342837754783080039576437392414482276418),(232,1207024624592855044),(234,105016045478050),(235,186925366026322),(239,16913277052),(240,15504023733),(241,125909182669013),(243,16980517089),(244,81923415244853),(246,13209309965288424874031),(247,945820043700552429873440235564),(249,869298643609600052),(250,1581168),(251,153937466695687),(254,127008962388143),(256,1080995317578129614),(258,805523445317008543384365582629860303071238871040807173244640492331044),(260,9298240002969432629444),(263,8855477612800602611846),(266,8449626720235536687237),(267,17614035724258431715652636339012272145),(271,1080969473349263401),(272,1824004582758588422),(273,106397868842561390946910224),(276,15503532182),(277,1771072098453525004296),(278,1040437628808536226),(279,125906699329705),(280,210013231210558),(281,3579091739246523285552),(283,1085468676608802961),(284,1843393),(285,309518561313305554164122075180),(286,279807698139019523464284676127),(291,3468280653922062213140),(293,42706317697550471646345480833531658388),(294,131951194325124),(298,623997346519035185675663745158),(299,37782695435645196773670965),(300,27807507699143586621849612),(306,120960574963908),(310,1080990919330218182),(316,4612122914324044087318),(319,571992982248997157312444563589),(321,139101174472756),(327,12953526324),(328,127005741097093),(330,8523265054649974333602),(333,4095636590559383044100),(337,139102448779348),(339,1855529780083335218),(341,139103724937379),(344,636374026791901365712392224937),(345,127008761372807),(346,1135039062526853312),(363,309519165886877803276120105018),(364,869298644079460514),(365,16980385985),(366,96722920871109211657732156),(368,1711436586065436741),(370,1040432680536367254),(372,138551351550132),(374,1035950524204638342),(376,8276203673190637121831117018202178),(378,1139528917520236703),(382,106115691282594),(383,4612194981816908087344),(385,51181281710768431140497359612051505172),(386,118211795525765),(387,105014904504479),(388,62129588387888),(389,864792295672823956),(392,1720513061867757662),(399,12953575601),(400,9482495745932913852578),(402,1860113650837889111),(403,309519165997544756919495245870),(404,13209454080476299665487),(405,12581165902558564524052),(406,633894820470041541673427026088),(407,4612194980714980483113),(408,80273342496835),(409,32040223973969267557703684),(411,869294245563089044),(412,196820165517379),(413,887298196832829572),(414,896305396087570564),(415,950348591616016516),(416,124804368744580),(420,1459212463857246212),(421,1459221259950268420),(429,279807698323468949251504111633),(430,1026937276964839556),(434,1468220762757849094),(435,1000289707808124493122096201772),(436,981902929958592674),(438,972891882614456455),(442,1085494519158989007),(443,9298289548613519884462),(444,1035945575865442438),(445,17613609744135224265723279428187897860),(447,138552692973661),(448,1745080),(458,14093821435703147896863),(459,1010265462141191375150966825026),(460,32040297639337375192899590),(461,15053020595190753755202),(463,923326993851793540),(465,13577366650333441073200),(466,932334193106534532),(468,4612194984564613455913),(469,986377388634980484),(470,4612194981816908169281),(471,8302016736099391078512),(473,4259612494375747470105333765986047986839797804),(474,193520556818509),(479,34155844167305915420606505),(481,123709488275615),(484,2535603291982294453978966109339668),(485,9335025397028340646047),(487,623994323798635247736668389544),(488,125908847091925),(489,132506655146191),(493,972891882613964935),(497,886458159475190208738879774740),(498,68010158000121807321170079),(500,72544072599584778646880454),(508,1585384727182581852),(510,131955824976004),(512,31133566403653505653219348),(518,118761014304901),(526,8855477612800938229929),(529,188022797295635),(536,16174817449),(539,34156213174254881670037540),(540,1720443783642538031),(543,309521885785468468857410125844),(544,16980517079),(545,126035128835757662777286697),(548,108210888628097960200814670),(549,594281042293027106007618306180),(552,5213176025060740139787669700919393),(555,8276163990502839726534314276036674),(558,1715933584797696041),(560,4612194980716322758697),(567,876630),(578,14094924823110016024646),(579,15385071001762416369684),(581,1010193228122421061514877747227),(585,68725986730020),(586,986407079945396372),(587,138555311251642),(588,1017931177758515355),(608,4868335444393043154981467324670064),(612,16980386008),(614,8707894651362471149736),(615,138553499295956),(617,76170628670475435045912726),(618,1860180166660776015),(620,138552828133500),(622,1474581),(629,188022595969055),(630,563003285440004149),(634,1878047778421612597),(635,154487893975119),(636,8449626716386843066536),(637,123709488226466),(639,238052656455716),(642,14021056788617746849869),(643,309521886043794948979329105940),(644,972895730300788883),(647,3468402264857574285334),(649,122060220833990),(651,1013430327178879126),(654,7822288779843306422295),(655,1013428127349883027),(664,15436906723),(666,34155954856766561615052817),(667,76170813164936120302518450),(668,140748763430952),(671,13134644792563807584292),(683,58830650851364),(684,15101255873),(689,309517654545131344502293037076),(690,37783101291024319976538153),(692,33854018585804027250196524),(693,4612194980717128302677),(694,68725987008565),(695,107599010140683813456879657),(696,1387177408666705956),(697,1720442134777831503),(698,153935184994309),(707,16778936483),(708,123709354033357),(709,37480722248663321169739820),(713,9335047913926496157736),(715,139103590695117),(716,4169459609949992132625),(717,2097365),(718,4612235516959917514783),(719,37782510954696407897251876),(723,32038895686787773401235486),(728,1080990919531282598),(730,15385147558008749203492),(731,72544072590572081229889633),(732,123160269267102),(733,131957436039342),(734,131407076245678),(736,1860055372963520599),(737,1157556509699743918),(738,4612181466069284307014),(739,1535796199792844887),(740,1616854396015837264),(743,4612181467718551773204),(747,4169459609949992255536),(753,277331515939669825596911108140),(754,212945635988693620552458354692),(756,1031430430359199906),(763,4169464099250867585028),(765,238049971847176),(766,123709689569413),(769,886432171481282706973655941223),(774,17181638849),(783,1040450275608535175),(784,14906410421716555046953),(786,138555311210682),(788,138553029460092),(791,454911394677334035),(793,14020088505352482988085),(794,175926223011871),(795,8892407130847908143273),(800,127008694296791),(801,127005741097110),(802,118761216065545),(803,2150098845719447346883892655210500),(804,1040445326530781329),(805,1745065),(807,4501501001627026997318),(819,1751936540138848260),(820,186923486978116),(821,1787984032748314628),(822,15503909011),(823,15385147558008749203476),(824,1751958533056086060),(825,1823994134176776196),(826,1842008532686258180),(828,1085498366039531569),(829,3579091736498750930966),(830,8191075032088595030158),(832,3547445),(833,1769972931565568044),(834,963862685744357416),(835,37480832969660160073408558),(836,16980386005),(837,3318029),(838,3350797),(840,25994340227052891329839108),(843,563017030140936245),(845,3514649),(846,3547417),(847,3318043),(848,3350811),(849,3416349),(851,3514653),(852,3547421),(853,130857387729065),(854,3547423),(856,32038674249289998237229062),(858,30528513261094473681895444),(860,472950223541155074972583215240),(861,1589824000480518197),(863,3547433),(864,277330608654923736974124138512),(865,4259929636046356571905761915381018138847576130),(866,1745089),(867,14942340130748496445506),(868,1819512527466643500),(869,1842030525603495980),(870,292756518183534609),(871,69219231389185426411004063),(872,3252549),(874,137454121820307),(875,1787965337157812228),(878,14056905428455328612372),(887,3547457),(890,3318085),(891,3318087),(893,3318097),(894,80273342496875),(895,828761847910023316),(896,756685010740740136),(897,1026900988382969956),(898,117660160016448),(899,954843394345042004),(900,864771401797632064),(901,127008492937429),(902,1134987379439861884),(906,671105069659865153),(907,69218973125743050730143876),(912,123709488251087),(913,562996686692442132),(914,1441187618913329169),(916,76169411045734638519992468),(917,1139528367697362984),(920,138552760303680),(922,1085493967792218277),(923,963850593599782998),(927,3449189),(928,3481957),(931,4612077878328374501407),(933,3449191),(934,262474421489161483201370275844),(937,119687567279483363183394882),(941,1035908187637710950),(942,262470492332633250670230126598),(945,4612194981816907989030),(946,3481969),(947,101167015649303),(948,210014103412795),(950,1860053722890649650),(951,1008886589873487968),(953,138551351550127),(954,127005942472854),(956,30527885995230375845429289),(957,123709488251039),(959,226507784724567),(960,51177427936563469212387987541813526534),(965,3137877),(966,1085493419378909320),(972,562997787881906229),(973,4612194980714644938793),(974,756683909819277361),(977,11843372695856515293204),(981,4169401061502011752465),(982,8523156959461079302276),(985,1974465),(996,153937332576278),(997,4169459615997507649616),(1000,1085493418707820751),(1002,15053034108739421585474),(1004,307042076661112988414421516332),(1006,229256563695676),(1007,986407080079646870),(1008,562996687028002864),(1009,138553499295951),(1011,563012082002829357),(1013,123314344747336099095494722),(1015,13134545706772720951337),(1016,96718677764131257546350633),(1017,222655533981702),(1019,8707894651365021622478),(1020,118211795779732),(1021,762636354053312221766629105700),(1022,1333122117302255623),(1024,563009332754137141),(1029,127008761233577),(1036,118210453455007),(1048,1842020080779714564),(1052,102770058298488782059905044),(1059,1076479072627450006),(1063,495447640419729439),(1065,563003285574426655),(1067,1819512527936528430),(1069,1085494519159070935),(1071,267425577478387965482737369108),(1072,1711436585125765173),(1073,1391679912071176228),(1074,169333179719716),(1076,15385147566807594008612),(1084,1720443784716410974),(1091,2072801),(1097,1819512527936544812),(1102,1860048775423770686),(1106,4650222659586080175621638772194707298239266894),(1110,6247244621162532862840330308976646),(1112,15503999111),(1114,12618036870511105556559),(1115,1031443075212312709),(1116,563000535318757407),(1117,104465954152598),(1118,210015110283326),(1119,1540282755446382614),(1120,25692699239116721896062996),(1121,210013029818430),(1122,3416421),(1123,549486988798468127),(1124,122105677222671446914342965),(1126,1387155418836803634),(1127,3383639),(1128,3416445),(1130,972894630655205523),(1131,4612235513113774637133),(1132,15790975927630359339028),(1133,11807303351597028188180),(1134,1720442135448969278),(1135,115465624150921100168511526),(1136,51682885140499),(1139,12544348973408069525524),(1140,3383679),(1141,3137917),(1142,562997787881906207),(1143,123709488226454),(1144,12544921009184215793746),(1145,972894631594729605),(1146,68725315903553),(1147,37783433377478385121067088),(1148,169333179719730),(1149,169329153187890),(1150,169330361245749),(1151,194071185047614),(1152,228705801322558),(1153,12617996332613679366151),(1154,141295566454848),(1156,119309897203776),(1157,1932095923027591238),(1158,16980386007),(1160,3121473),(1161,124809201172684),(1163,1612345298024800335),(1164,1031448024491663508),(1165,176479804309566),(1166,3449141),(1168,29319919527918515348176916),(1169,226505905651792),(1170,562165247730158334401667718816080211836994),(1171,14020088513050473963612),(1172,3416405),(1173,53332153114644),(1174,127008962699430),(1175,3514721),(1176,1860048775423967270),(1177,4501514520122959978537),(1178,250083535267882063511752671273),(1180,1040450275608510614),(1181,210015110414430),(1182,3449173),(1183,27808430166961558508437516),(1184,15237839329344845758551),(1185,1157541660789178452),(1186,14094852763866106617878),(1187,8080646798915438805127),(1188,3579082728199984545812),(1189,125908377272518),(1190,210015110414398),(1191,4612167959117216260137),(1192,14942159966420623998980),(1193,127006345175209),(1194,999917878961758343),(1195,125908376912020),(1196,972894631594008597),(1197,226503757905968),(1198,562997786539589663),(1199,549499632041312304),(1200,990910679572979859),(1201,1445688469291827220),(1202,16980517077),(1203,4612235519711112765522),(1205,14906410421716555104297),(1206,1040452474497532052),(1207,210014103650355),(1208,3726481021160122384392),(1210,9445872508951536042152),(1211,262470492037476332793191841836),(1212,959370087072440467),(1213,101167016362047),(1214,123323420617485105863835714),(1215,414377899525832712),(1216,1720437186975481918),(1217,105015374389413),(1218,3416373),(1219,15975335260535250034708),(1220,25692699239112873404039188),(1221,106114818760854),(1222,47832312872979),(1223,1711436584052072507),(1224,130857387475113),(1225,3137857),(1226,495447640419844144),(1227,792371089379829924499756015657),(1228,3514709),(1229,886430358055547184898269569122),(1230,7748752015258965038000574357315628),(1231,3383655),(1232,8855419053362740609158),(1233,123314603042287727034376258),(1234,15089914069593136472110),(1235,210013029646387),(1236,15384967400829514850324),(1237,2072769),(1238,4612194981816908103728),(1239,1040432680804884615),(1240,250466599549441634000837836016213566169129),(1241,2150175606465544500002193808932908),(1242,1860047126156558406),(1243,1017936126030790834),(1244,4612194981814492184624),(1245,10478313637150787272716),(1246,12349366422),(1249,1607853794636169276),(1251,37783433282875301464145940),(1252,34155880939183128199897108),(1253,208915598680117),(1254,2097333),(1255,69292256807205571728195901653097193508),(1256,1085486271747956872),(1258,1445688469291941908),(1259,102770058275970783923052564),(1260,208915598639164),(1261,18135842865286575351300104),(1262,563003285909987388),(1263,138555311251631),(1264,68312389455026564260602003),(1265,8855446084306689687696),(1266,563000535318773820),(1267,104464745939091),(1268,125909249728676),(1269,9335137994715808047252),(1272,3579082729299831734292),(1273,1769653),(1274,68725651283999),(1275,1040449725718372514),(1276,1261055727171174407),(1277,3449175),(1278,1139531116745236676),(1280,3468379732013882720276),(1281,175926222913567),(1282,423386197755600918),(1284,9298240002969432588484),(1285,1139514621721690274),(1287,4612235510914550038588),(1288,4612235510914415722556),(1291,270245117116448776),(1293,101167217803412),(1294,11363649242107862130708),(1295,549492487162134590),(1296,35737684967432),(1297,3514711),(1298,972891881875841157),(1299,20771479621279251839931340023090495532),(1300,132506655170765),(1301,34155954888307702462160927),(1303,563000535318757424),(1304,1711436585461653596),(1305,6267574085787558647063809985314860),(1306,3579091739246523301948),(1308,954846144130785364),(1309,1607818055877165076),(1310,292766964349321236),(1311,17181630677),(1312,972895731307806868),(1313,4612235516959917588540),(1314,117659824472085),(1315,4612235516959917514800),(1317,140751850356820),(1318,1531279404817883141),(1320,1612420065151172646),(1321,193522435891294),(1322,226507784724574),(1323,1585329197751713809),(1325,1535796200598241372),(1326,567044848352607465658708041748),(1327,114860497212360430753120276),(1328,175930249584688),(1329,851279296895164548),(1330,1531274456545517588),(1331,98966181159044),(1332,1720443782971269151),(1334,1153054003207970897),(1335,117658348167263),(1336,1017933926738911410),(1337,563000536660975669),(1338,8389304373),(1339,14020088513050138124341),(1340,140751918506168),(1342,3449113),(1343,2150190453584585897409895756611588),(1344,1531305793096949828),(1345,103366442524836),(1346,3813571725788089097428966604677465285943738412),(1347,193521630584909),(1348,1711498158918287452),(1349,12148048020),(1350,4612235508165301149756),(1351,2629913),(1352,69219194500201977594020004),(1353,1783483730447679532),(1354,37783433354950489835978772),(1355,14610298737421724516418),(1357,15385147560759206117436),(1358,4169401061502011736081),(1360,175926222905385),(1362,89464680070542517336350758),(1363,846777897163571333),(1364,828761849185280148),(1365,1387155418031472676),(1366,1139543209761308724),(1367,12617949348),(1368,12752167062),(1369,1139536614974136484),(1370,4169419059958408093716),(1371,16980304065),(1372,871612556682229075378531115028),(1373,13577312605488041173069),(1374,14430150840),(1376,1612349146651058246),(1377,3481897),(1378,18790817797),(1379,1265559329550417942),(1380,1540284404713824326),(1381,1711436585126027349),(1382,1012738319093439253098075930628),(1383,186925366042709),(1384,175926222889001),(1385,16980312257),(1386,968382232652865668),(1387,562997787881906196),(1388,562996688168910868),(1389,1720442135448969310),(1390,68725315903510),(1391,14647975850254233051154),(1392,1720437186975457367),(1393,16175079608),(1394,105565935476894),(1395,127008962560166),(1396,117658348609669),(1397,4612235508163488694292),(1398,1135012672032972972),(1399,12617949317),(1400,1013430327178879174),(1401,76473007717332334281031812),(1402,118761685827731),(1403,1130522268155822230),(1404,138555311210687),(1406,1843384),(1407,1842008535035191302),(1409,65894242622850079749456006),(1410,131957435981998),(1411,33551491928950896100589612),(1412,15369674915),(1413,34156213174254881468891184),(1415,1612350795918622790),(1416,1657386792527913008),(1417,9298240002968560173204),(1419,1040435979876712623),(1420,1441214007528095785),(1421,118761216049287),(1422,14020088513049668362285),(1423,1080990368634101844),(1424,96723511387633340935315516),(1425,68725315903548),(1426,3579091739247999860758),(1427,1040432680938946695),(1428,8449437547608159715461),(1429,131403989008559),(1430,101167217893526),(1432,1612349146651205670),(1433,1040450275138142343),(1434,14094852772111974023247),(1435,115465624470698664615796830),(1436,202317723689008),(1439,125909249466501),(1441,14228299911),(1442,188022327394323),(1443,14429888681),(1444,132506520928461),(1445,841883855432596268745663037460),(1446,562997786539687967),(1447,4501514517374382604375),(1448,1135033556780195901),(1449,7121258461852519940258),(1450,1720443782971244575),(1451,563017030879158366),(1452,1769641),(1453,1761464),(1454,76473007681313984837451938),(1455,3023129),(1456,67103426741923787264245910),(1457,53332421550142),(1460,118210453479583),(1461,120960709206164),(1462,23623114843),(1463,193520556793941),(1466,125909249327237),(1467,3579091739247865479188),(1468,17181614264),(1470,1040435979473903751),(1472,7969930302377627287687),(1473,1139529467276443853),(1474,8117540287063797440645),(1475,7969930296329575407781),(1476,1612350795918647366),(1477,981897982156210240),(1478,106115624247446),(1479,1585329197751640141),(1480,14647975849154721423391),(1481,1540287703718486023),(1482,122060220833942),(1483,968379483134885918),(1484,1585335794821406800),(1486,1711436585461653564),(1487,114857251049340192068108348),(1488,126035128889805808591347748),(1489,193520556703775),(1491,841883855432555732500256227348),(1493,8523368657784918950023),(1494,18791702665),(1495,1134986277444886544),(1496,118209849376915),(1498,106115490029716),(1499,963857191810539654),(1502,153937332477957),(1503,1711473419906539573),(1504,1134999471584419880),(1505,139101174407316),(1507,139101174407332),(1508,115460385735012014806450286),(1509,25636462686),(1511,11363649248705133223956),(1512,1067471872701530248),(1513,130857387729111),(1514,1720568579890094159),(1515,175930249584699),(1516,108312969494662),(1517,563000535318749215),(1519,127008023158934),(1521,16175005889),(1522,216195324518236168),(1523,1720568578346590287),(1525,972895727079120967),(1526,105565264199828),(1528,76170591758970140204089492),(1530,127004935749768),(1531,14905446628855839596585),(1532,132506655146159),(1537,208919893876828),(1538,563017030140936257),(1539,118761685926023),(1540,210560839303228),(1541,549490835948290108),(1542,51681409089595),(1543,292768064666255380),(1544,292768064666238984),(1545,68725181521973),(1547,1139540462862303419),(1548,15503482966),(1549,15101264065),(1550,886432171481282684980134993958),(1552,1040450275608494216),(1553,1134993975838253151),(1554,1026924081281597608),(1556,563003285909766175),(1557,14942340134597927993410),(1559,154487894032464),(1560,436900846270316552),(1561,1080983771162443888),(1563,1720437186371412047),(1565,972895731106570399),(1566,972891332254245000),(1567,1085486270740832391),(1568,118761216065669),(1570,495449289687171103),(1571,4169428084750654242847),(1573,3579091739247865643028),(1574,1531274456545263635),(1576,17181638837),(1577,138555311235258),(1578,11363649248705133256724),(1579,122060287959175),(1580,69823657410009289765077124),(1581,549499634189058140),(1582,4501514517374382620764),(1584,1445724207446810686),(1585,7342560826347343609896),(1586,14093821435703349223455),(1587,4169459609949858037808),(1588,64683730018394713165889576),(1590,68915560935102388437680260),(1591,130857387704417),(1593,129757876101316),(1594,972895731307823254),(1595,7859128219301800099880),(1596,127008962560135),(1597,16980517048),(1600,4501514517374382620752),(1601,16980123832),(1602,127008023118020),(1603,103366241099924),(1604,1031448024491663570),(1606,4169256917176542199816),(1607,972895731307823239),(1608,1603340847884836900),(1609,563003285842878486),(1610,1126026915805282482),(1612,990910679573217413),(1613,83019638153284),(1615,999917878961578119),(1618,562996687028076604),(1619,68725181521982),(1622,1603336997177827369),(1625,1031443076219551892),(1628,972895731106570390),(1629,2150190453584401461496005454520324),(1631,972894631594926228),(1633,1878056574447427625),(1634,1724939137335443526),(1635,2097377),(1637,999917878962176135),(1638,1080994217999245484),(1640,2097367),(1641,16175079640),(1642,16175079639),(1643,1139543212245663908),(1645,12080816263),(1646,1085491219751551172),(1647,188022998622275),(1648,139102651064525),(1650,7969952820925654245509),(1652,127008962543780),(1654,1878034033519509524),(1655,1135039063399170237),(1656,17181630648),(1657,13577312605486631624745),(1660,495449291633590334),(1663,8228220748206714683528),(1664,999919528296767638),(1673,563003285440045109),(1676,1441220604597878837),(1677,262472003526792244406432153644),(1678,981901280825409620),(1679,8818579613909079687364),(1681,17181712597),(1682,563009333559541845),(1687,563010433071169621),(1688,123709689569415),(1689,13577312605488510509093),(1693,16980517033),(1694,68725987065921),(1696,16980385976),(1697,1843381),(1699,132506520756388),(1702,3579082728198776283156),(1704,153934379515921),(1705,130857387614421),(1706,950360688592978068),(1707,125908511531156),(1709,131957435982001),(1710,1720497661390233703),(1711,1720443784515035223),(1712,193522435891280),(1713,2097321),(1714,11363487112520941248532),(1715,8412679160296561352741),(1717,1085498366040055973),(1718,4169428086951623770150),(1720,1761449),(1723,1008926177124515936),(1726,122060287959187),(1727,7969952822025636069509),(1728,828759099802173573),(1733,8117540287063663362181),(1734,1720437186371239983),(1738,119688268305299409180672066),(1739,1387137825308483604),(1742,1720443784716410942),(1744,1135026966690889852),(1749,981897982156013608),(1753,1008905279020638229),(1755,1080962874132307989),(1756,1026919677798555669),(1761,8486475169086804394118),(1762,1040435979876712617),(1763,1008893737839919200),(1765,1720442135448633391),(1767,1657386792527462447),(1771,1843369),(1774,7342632901535245418628),(1778,108202661326193491427246103),(1779,2535563671855448907461402672087084),(1780,4612194978517433884692),(1781,1585329197751697425),(1782,12655295179367144808542),(1783,3579082729299831341076),(1785,8523413694878959665321)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2696165 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe340bc84070b75 0xd6c3d382050abe 0x144395886f017e 0x31cc09d802d0aee) (w 0x1684299835716ea 0x342cb803b18de 0x8160f080350a5e 0xe9e04280571441)) (q (w 0x136c4a483c10fb1 0x1e9c54e83ff06b6 0x4ec01881d3074e 0x3fc0e081c31566) (w 0x63c1ea83f107e6 0x1f0407081a50b76 0x214410e80bf188a 0x14bc299872b10de))) (q (q (w 0xec15586270b42 0x19b412881e1006a 0x814579824d0686 0x22c40068c6f03c2) (w 0x55405040318a5e 0x211a018c0310532 0x2d6c49682010502 0xc444484790143)) (q (w 0x31bc0f0803b08de 0x522018c00d0a5e 0x784018847f16b2 0x4fa018c00d0a5e) (w 0x78400680311a76 0x9442168c94801b 0xc629782b317b2 0x11a20a4c63716b1)))) (q (q (q (w 0xdbc21581558502 0x69623c8b5b125a 0x13e2100c0bf11cd 0x24a4100883b084e) (w 0x69441e8d5f0f1e 0x4fc514884b1716 0xd43d985b30292 0x14bc63785a103c2)) (q (w 0x19942cd41a5801a 0x78401d850b040b 0x20ec2e382008557 0xd401d884b0556) (w 0x14bc63785a103c2 0xaac23c883c8557 0x20f42978c6f0142 0x3600681a50556))) (q (q (w 0x2aaa050c27910dd 0x1eaa0d8c4ad0362 0x6c440687a509c2 0x4ec0fa80850142) (w 0x44467484d9070a 0xf341e3812b06be 0x2b9c12080d30aee 0x2cac3ba84cd079e)) (q (w 0x6bc0fe8179040e 0xa5c305865d0c1e 0x31bc36281e1006a 0x6ac39640858a5e) (w 0x12d426e85111896 0x1064051898b14de 0xd5c1d282510c0a 0x19742d081e109b2))))) (q (q (q (q (w 0x14bc63782970c16 0x28240d9837716b6 0x2c141ce8c79079e 0x78436280850b86) (w 0x69409c852f18de 0x3414b860b0cba 0x4e4116841c810b 0x6940068085052e)) (q (w 0x21653a8870801b 0x78401a830d120a 0xe0414b860b0cc6 0x29d441d40a1852e) (w 0x56c01680508223 0x7846398ce903ba 0x4ac1ab83fc8257 0x6bc5828af6834b))) (q (q (w 0x14bc2a284cd0062 0x213c3e141ab83c2 0x35dc68087df09ae 0x204444a883f043a) (w 0x9b40d78b048363 0xf340d8865b079e 0x11e430488470356 0x4ac0d28bd30b42)) (q (w 0x3405081e10a5e 0x1b9c2f78cec8257 0xb2410e8b19148e 0x6ae400880c834b) (w 0x20ea0d8c80110f5 0x6ac0d881a51002 0x181420c803509ba 0xddc63c827b04aa)))) (q (q (q (w 0x6bc0d98b050b62 0x14bc32d81df079e 0x15dc30481e10c1e 0x21fc01d86648357) (w 0x6ae1e681aa8363 0x3ec34a898510c9 0xe4402b803509ba 0x4ec0d78b05031e)) (q (w 0x77c0d58545099a 0x182429781b10cb6 0x29da0c7c1e10142 0x151412e85770bde) (w 0x266409d86810f0e 0x106c21e88c10e36 0x28220d5c2c9017e 0x56c016852f17a2))) (q (q (w 0x33a40f08c7303ba 0xec32d887e835f 0x126c06780a68363 0xcf400d842f192a) (w 0xd4c1a7835706d6 0x5ec140827b0272 0x6bc0c7855d0ab6 0x14bc304860f0362)) (q (w 0x11fc04240cf83c2 0xd406780858902 0x77c44b418f83c2 0x34095818f035f) (w 0x6c6240887e831f 0x6c20fec00910fd 0x4ac067818f0076 0x4fa067c00d03c2)))))) (q (q (q (q (q (w 0x124464a412b83c2 0x21401a413f8c46 0x21609581af03c2 0xc456a849718b1) (w 0x16442a18545006e 0x35da018c52f0366 0x7042c7824f14e2 0x7841ba8031099a)) (q (w 0x1fb4095852f17f2 0xada018c08519a6 0xc1c080862305d2 0x85424c4037849e) (w 0xfbc07f811d0ede 0xa0401b8d7707d6 0x93c2ae855b16fa 0x704183858f0baa))) (q (q (w 0x1fb42978bf9099a 0xd4c438403783c2 0x16442a183430356 0x1f0c304860f006e) (w 0x14bc018887f169a 0x4ac0d7883f0592 0x334c0f080350142 0x11143024037810a)) (q (w 0x6ac12d88710482 0x150c2a283430276 0x1a040d9859118a6 0xb2424f89d90f12) (w 0x4fc26840ff835e 0x13340e0858f049e 0xc443f803701fe 0x21466987ed107e)))) (q (q (q (w 0x2840678bf90256 0x340f080350a5e 0x1074458820e801b 0x3414c86ab0292) (w 0x356c6f9400d8a5e 0x5d414c880b0aba 0x5dc07083408063 0x5d402281d315ca)) (q (w 0x192201bc6011b8a 0xc1c11f8ae906ba 0x5d409c8321006e 0x2cac6e285bb073a) (w 0x92c0b040378c02 0x1442022c139052a 0x29bc25a808591fe 0x21fc3a387c28143))) (q (q (w 0xd426c80a110e2 0x114572814b0396 0x26bc1a080e1012e 0x2cac01b8d810336) (w 0x2bf41c081750b42 0xbbc6b882291ac6 0x2d6401886011b8a 0x7ec02240378532)) (q (w 0x2fd40d0809703a6 0xdcc1c2827f0f5a 0x18046e280371322 0x2bf46b882290062) (w 0xa6409c8b591ac6 0xd2018c00d02ea 0x30ac0d140378d2e 0x28627f8744808b))))) (q (q (q (q (w 0x29f454b800515bd 0x59425284b3119e 0xc6c11986e50dd2 0x108c56f40cf89c2) (w 0x185436e892681ff 0x182080c579095a 0x309208ec00908c2 0x2c9c0738ae515da)) (q (w 0x4ae1248293025e 0xe4c1b5834d1b55 0x37407980570722 0x1044001880f07ca) (w 0xf0c090869d0d02 0x1ed43c4879d0422 0x18542ce8b9d148e 0xb5457e8297100e))) (q (q (w 0x20244098579016e 0x2202079c47d102e 0x24ec3e284ef0786 0xb5c1d985a905f2) (w 0x9744ec82430952 0x15fc474898511a2 0x69437286e70b02 0x210410e861514c2)) (q (w 0x1e6c42c889b0472 0x4fe01a80b705aa 0x3ca0a4c47d1835 0xd4018800d027e) (w 0x218c31840f39a86 0x50c25d88650dba 0x201c420883b0af2 0x29d4406413f85aa)))) (q (q (q (w 0x8743f0887282c3 0x8e409f8161065e 0x350c01a80f309ba 0x77a079c031001a) (w 0x3ce079813f910e 0x98c36d899911e1 0x227c0a1841b1b6e 0x8e442482c910f6)) (q (w 0x58644381df006a 0x102449c8c4101d9 0x13ec1f483af0bfe 0x584444836f0c82) (w 0x3b640d81390902 0x27dc212851904c9 0x13020b0c59b0e16 0xb74208812107ca))) (q (q (w 0x2a413189850dce 0x1e22090c589089e 0xb2424f89d909fe 0x1b9c20882dc82ef) (w 0x219401589850726 0x22c4126835508a6 0x5dc09085ff0852 0x5844448b4d0f9a)) (q (w 0x2124164847d0272 0x26144e741218292 0x127c22141618286 0x50c090416182c2) (w 0x206c44381df01da 0x3cc6a1889f006a 0x3012076c031001a 0x2c5a079cb250bda))))))) (q (q (q (q (q (q (w 0x20c44a41218602 0x34f444a41779036 0xe0443d418f9092 0x63c45941a58012) (w 0x5dc27081f5034a 0x22520bbc8950526 0x3b40bb80350ada 0x3401881a51166)) (q (w 0x6961fe844a831f 0x63e0c78b5b1111 0xfd42d082f919f1 0x310426b85610f9a) (w 0x694232828101d6 0x2bd41f485ff08d2 0xec444847906de 0xa5c4248035014a))) (q (q (w 0x123c1f88c328357 0xdbc3858d531afe 0x6c621284731932 0x10940d883fd1271) (w 0xec10241b188e6 0xa5c0d581b11112 0x3444a8177031e 0x20320bbc0ed0062)) (q (w 0xec40e8d13040a 0x3b40188807101e 0x63e1498035052e 0x145424f83f512d9) (w 0x81426c41ab8a22 0x291401a832f0076 0xe5a0d8c293052e 0x29f449781f70cea)))) (q (q (q (w 0xb2458c86e90dda 0x226c440803b1142 0xd405680bb0362 0xec43541b18526) (w 0xd442c8851065e 0xec55a88a08367 0xe5a0e9c293006a 0x1bb453e892f01d2)) (q (w 0xb2444d8b190dd2 0x6cc01a81d3065e 0x3641a441d38526 0x17cc122853d0d22) (w 0x23142438a1d0af6 0x1b9437388e9130a 0xe6455240d988de 0x91412f86d91586))) (q (q (w 0x36418c80d50d22 0xaec237821d01ea 0x16c02e89c9058a 0x9141bd40d9991a) (w 0x1bb450e83030632 0x1a6434d89851586 0x1744e4821d0d2a 0x1b9c4cb41e180b6)) (q (w 0x97c36c89851586 0x8743338671048a 0x7ee4e482c50576 0xc6450e80d50bc9) (w 0x36439c86ef0d02 0x78407a81fb0de6 0x874646805d00b6 0x3564e482c508de))))) (q (q (q (q (w 0x6c40e98d671102 0xc4006854b0366 0xa4c01a817701da 0x62c42540d9831e) (w 0x2104382803b02ee 0x63c1498035001a 0xfa206cc0d9052e 0x2e8a0c7c47906de)) (q (w 0x1ed434e83f50e72 0xff407587c91882 0x11e41b7893901a6 0x6c6406818f0bfe) (w 0x31041fa8c2f0f91 0x11940d280d309ae 0x2bd40c785ff1272 0x3441d847906de))) (q (q (w 0x3641498035052e 0xf9c2dc8416834b 0x11941a080eb00ce 0x24e40288c8515ea) (w 0x17fc23c836f180e 0x24e41a18c9a80a3 0x11e40c785ff00a2 0x6cc55a88728367)) (q (w 0x340d284dd0362 0xd40bb80ed0062 0x1f120d2c0d90526 0xb1c4e480690796) (w 0x5dc09c800d006a 0x3640d284730526 0x6c61498035016e 0x326417789e70e01)))) (q (q (q (w 0x135c03d8593048e 0x2e542348cb91756 0x2dc03487b501d6 0xd401881b1058e) (w 0x69421284730526 0x1442db41b181b2 0x130c2658b8b13ee 0x6c45ef83fd1932)) (q (w 0x109423980ed0272 0x14614b80d9034a 0x362080c0bf0201 0x144076866519a2) (w 0x20c01a4051852e 0x2bbc09082d881b3 0x1445ad41a58492 0x2e8c17d88bc8363))) (q (q (w 0x1b74397878f08ae 0x1b843658143090e 0x15e430a8933035a 0x1e6c16982c309c2) (w 0x22fc02085f6835b 0x3142708ac91abe 0x158c38f878f0166 0x24d2020c4ad1742)) (q (w 0x2ce12182bb05e6 0x2fc38883c90b81 0x1854270841b0402 0x21cc00488a1018b) (w 0x1020d9c3811102 0xd22020c5790836 0x2314468853f05c2 0x1c7c481818c83a7)))))) (q (q (q (q (q (w 0x16c06e81d30d6e 0xb0c54986d10dae 0x1e6c05d80ad05a6 0x24cc020884d035a) (w 0x155c19785790c2a 0x1362020c14309c2 0xe0412980410076 0x5dc02881b10366)) (q (w 0x35441e4041801a 0x152c305865d017e 0x340bb81b30286 0x1441c0886f10a2) (w 0x40426c40d58362 0xe04020886f01aa 0x1440d881b30286 0x203a020c00d02ee))) (q (q (w 0x1441c040d58076 0x404062880c8203 0x10440780d5103a 0x6c40bb803104a6) (w 0x20342b5881c8083 0x204c34283810e56 0x33e15c80ce818b 0x213443b824904e6)) (q (w 0x21dc06740d58012 0x246a067c009109a 0x224c1b383190c3a 0x2f9402e805b0ce6) (w 0x309455781c30276 0x35405488e1019e 0x21dc426821d09c2 0x273433280091076)))) (q (q (q (w 0x3141c080830a96 0x1c7c25a8868819f 0x6fa06ac8730af2 0x230c61b8b9f016a) (w 0x1d04474892f0f0a 0x108429d873b0e86 0x24cc06a845b0be2 0x14742bc84e10c2a)) (q (w 0x37a44398877109a 0x4ec4e6865d09b2 0x2a46128aaf0386 0x6940908c6d05b2) (w 0x4e41c08083019e 0x10401a80c50492 0xc400680510362 0x2732020c17701da))) (q (q (w 0x146313830d0cca 0x21c425d841b1529 0x48419b80a90702 0x15e430a8051107e) (w 0x21fc124888d0272 0x20e1c0887080a3 0x14444b80b58012 0x1b5a028cb5b10fe)) (q (w 0x27e459a8d95000a 0x10d4295818f10fe 0x152c29f853b068e 0x1a54219889110aa) (w 0x2b2c243878f0e3e 0x50c36e8a31096e 0x289a002c88d0af2 0xa1417786531b96))))) (q (q (q (q (w 0x2aac181824102c6 0x28c400287450d02 0x1e6c43082d30c2a 0x121c36e86b70f1e) (w 0x224442a85791b66 0x223402880350286 0x2d6c43f40059022 0x1600288970012)) (q (w 0x14401a818b1021 0x10444681770062 0x2722062c0ed001a 0x2414067c2c7016e) (w 0x225c01d887f14f2 0xd40028871018a 0x34446817700a2 0xc407680411022))) (q (q (w 0xd0c3fc8870800b 0x27243bc80a91b66 0xec43f821d006a 0xb1c01a832f112e) (w 0xa4c14b8035107e 0x1044468811000a 0x3401880ed02ee 0x104c620876e800b)) (q (w 0x1b9c39287a9187e 0x2bd41648263130a 0x11041b78479035e 0x3212018c143017e) (w 0x28fc4fb8d530bb2 0x1fb4002803110e2 0x16d2018c00d111a 0xc6c37389850ff6)))) (q (q (q (w 0x11fc21381970592 0x1062df859b12ca 0xb2405f89630e49 0x104438800900c2) (w 0x102c3d48d770436 0x182020c4050826 0x21fc438800914ea 0x168433c40518062)) (q (w 0x1e245198a6114ee 0x261434080f90dce 0x185416480b7179e 0x1442cd8965032e) (w 0x215400285bf0082 0x3444681431122 0x20fa018c03110fe 0xc600280310f66))) (q (q (w 0x21546d9843f042d 0xb2430a82531122 0x8dc43887a90836 0x34ec0d781750702) (w 0x5b4069887f0532 0x14006888d1ae2 0x10601888110fda 0x20440208431107d)) (q (w 0x1572018c0050062 0x3772020c1750562 0x7544c88c87012e 0x190c4a982490bb6) (w 0xd0404b872880a3 0x10402881a10092 0x5d44a982910c86 0x183c63d82490fda)))))))) (q (q (q (q (q (q (q (w 0x1064e686610526 0x31b404b812b0edd 0xa4c63d8249001a 0xd402089cd0cc2) (w 0x2baa028c0050062 0x2a406488710976 0x346c21180fc812f 0x12f4254887f020e)) (q (w 0x276431580eb03a2 0x233c3e1868b0d3e 0x224c10d86a311a2 0x1a5434982f905ee) (w 0x215407a8c0f147a 0x31606986151122 0x3e406280b90105 0x20fc17582a10c2a))) (q (q (w 0x16fc4e681970cc2 0xae4020881118f6 0x25c12482931552 0x14400f8aef0572) (w 0x1854006888d01a6 0x31ec2df89cd032e 0x1401880350526 0xae465288708083)) (q (w 0x21c2028caef0192 0x1443b780c7194e 0x22ec1858b2705de 0x10441f82490526) (w 0x273463d8661032e 0x16fc01880350526 0x145718031800a 0x29dc2bb8b208083)))) (q (q (q (w 0x261434086e70f12 0x2032028c2c90c2a 0x97413181430e46 0xd4164805109ba) (w 0x1b5c253875280a3 0x27e421d8459168a 0x233c34d899906be 0xd1c36986db19ba)) (q (w 0x10fc46082630686 0x50c20d80bf0c2a 0x201c41b884505aa 0xd4028883b0e0a) (w 0x120444381df1a46 0x2b62028c0050cbe 0x36e4420841b0592 0x34028888110e6))) (q (q (w 0x221c0ef80351a46 0x197c4e680050cbe 0xa6414b80050062 0x140188cd50082) (w 0x144446b814c8063 0x13846af843909aa 0x24bc3be88e90c2a 0x37414d40418f0e)) (q (w 0x173c41e405181ae 0xa5c041cd13017e 0x7dc0608262812f 0x1bbc34e86810c42) (w 0xb240a187970c5e 0x21bc41d880d1abe 0x25c4398877109a 0x1ec0aa4097852e))))) (q (q (q (q (w 0xf43df40c58062 0x1b2c3f540d59a26 0x359421d8aa117aa 0x24a447486ed0e72) (w 0x1a4c34d869d130a 0x17bc2fa82430d2a 0x3b605f897101f6 0x1b6c31089511439)) (q (w 0x24bc55c41018dda 0x16c080869b1332 0x1c1405f80ed00ba 0x11bc440885110de) (w 0x11e426c803b0e56 0xd4018800d0b36 0x182c3048d63139a 0x1c146898a4a8077))) (q (q (w 0xd401d860b0062 0x41e3048479139a 0x486397878f1339 0x20c4908a6d1a49) (w 0x115425680bf0836 0x15b4083412b89c2 0xc44e680350076 0x41e1a88c848077)) (q (w 0xf4c5c585d90e12 0x17fc2158c6f0566 0x1401d86610062 0x4e623c836f15ea) (w 0x176430780c50ac1 0x4e460387091882 0x198423c836f15ea 0x143a062c0050076)))) (q (q (q (w 0xd412b809700a2 0x152c5ac860f0526 0x31441e84e1001a 0x212c018883b095a) (w 0x1401d86610cb2 0x29340474051803e 0x1a4c388872d100e 0x39c19287a102da)) (q (w 0x20dc3ed817b00aa 0x12b4422800d1082 0x212c01888530f72 0x1984062883d0cb2) (w 0x10e202ac0050076 0xf7c2b4871111d2 0x13b4169808f8586 0xd412b80970402))) (q (q (w 0x3840b6860f0526 0x16fc2a580510e12 0x214c3dc800d0fb6 0x20f432c884b0062) (w 0x198441d8055018a 0x13b2028c0050076 0x95c1008083011e 0x22f43c588e680ab)) (q (w 0x22ec18582ef0152 0xb940e18055006a 0x2c9202ac4e10a96 0xc420d84ad01a6) (w 0x198441e86591096 0x181c02a80050076 0x20ec42987b900a2 0x138432c884b0b7e)))))) (q (q (q (q (q (w 0x1984062883d0062 0xda028c0050076 0x138402883810526 0x185401880c5107a) (w 0xec33086591096 0x344c06c4037800a 0xbbc0758ab080a3 0x15661489e50f6a)) (q (w 0x14439b8291101d 0x29bc43780e101ce 0xc40068c0509c2 0xe0426c8615006e) (w 0x1401d86590526 0x1a14028886e811f 0x22ec1778a1f09c2 0x12d404789bd02da))) (q (q (w 0x185401b8031001a 0x1964149838109b2 0xa4c5ad80050076 0x25e4c988bc811f) (w 0x4e627080c59a32 0x2b433981f700b1 0xe400140598176 0x13dc02c80fb1402)) (q (w 0xbcc44980bd02ca 0x4844c2813905ee 0x1045078b1d0946 0x213443984e111ae) (w 0xb2430a886f10ee 0xc2001c4d91a26 0x1ec2020c0371a26 0x15c02f8c210826)))) (q (q (q (w 0x2284435881d01da 0x1964018800d0082 0x11bc23c80050076 0x23c01a8d7108aa) (w 0x41c19f4041806e 0x31bc1598d1d0bb2 0x1f7c23585ff0a06 0xf43df80eb1272)) (q (w 0x306457a804110fa 0xc22a847906de 0xc42df800d0a96 0xdc002803b0cb2) (w 0x1142001c08f006a 0xdbc30f8c1913ee 0x11fc01d803108aa 0x10600283810532))) (q (q (w 0x344458d670925 0xd401d86590062 0x141c08299011e 0xe42020c0030082) (w 0x1cb42ec81ab175a 0xdcc19285610d26 0xc23f803b02f6 0xc402084e1000a)) (q (w 0x1b4c03b803480b3 0x23c19286e50d26 0x17e0188041006e 0x2a41fa864501f5) (w 0x1a4c39681ab0a2a 0x70203bc47f0062 0xba403982b703ca 0x125405340738132))))) (q (q (q (q (w 0x177c2ee801b00e6 0x1ce21484050826 0x2fc205ec2c913b9 0x10a428580a7092a) (w 0xa6422883550676 0xe04140827b00b2 0x1ec01d8659026a 0x11fc002803100be)) (q (w 0xbcc08140a78006 0xc5418d83b503de 0x70437687390386 0xadc34d869d09ee) (w 0x3ec61882e9058e 0x15c05380a90132 0x2f2c18880730722 0x1dc46788e919be))) (q (q (w 0xd541a6815f0676 0x9f4140827b08a2 0x17c09a817900f6 0x16fc006854b00b2) (w 0xdc01d86610cb2 0xa6423f808f006a 0x138400280030702 0x1132001c0410062)) (q (w 0x21c2002c42508e6 0x15e4283403183fa 0x12c59940378286 0x1062fe8c408077) (w 0x10242018d311605 0x166167881c8097 0x2e14064816f1aa9 0x1ce02c880680bf)))) (q (q (q (w 0x268203bc2cf1079 0x20f203dc01b002e 0x182047c83b0012 0x20f204cc00911ea) (w 0x203a053c83f08ee 0x11e443740ed88f2 0x11fc314410788fe 0x130c265807a8243)) (q (w 0x4e6204807a826b 0x2e720a6c29d0069 0x224a0aac87911d6 0x32442e586f7038a) (w 0x1cfc3b284491b3a 0x1e0c3c2891711d2 0x14b451888f70efa 0x18542bc85a3038e))) (q (q (w 0xbe4630863482bf 0xe4c214804a82db 0x5be1a981e31912 0x5d603d8d3107b5) (w 0x102c1a78b871a8d 0x1df41fd892482ef 0x168c2bc892711ee 0x1b0a0bcc6150a5a)) (q (w 0x5e4258850d0b92 0x185429688790ae6 0x12b45a741798af2 0x168c0bc417b8c2a) (w 0x15f40a3843682f3 0x186c62d418b8432 0x33e42458084831b 0x18d408782a50d96))))))) (q (q (q (q (q (q (w 0x84410c86ef0d5a 0x139c6328c450f2e 0x1ed2087c5a305f2 0x2024087818f81d6) (w 0x197440380d3102e 0x196440d865b1022 0x43e40e8003102a 0x20320cbc2af0c49)) (q (w 0x2054076847f02f6 0x206c11c88110006 0x2440641a58f66 0x69440e80ed08fe) (w 0x55c16f8270834b 0x316c5ad86848357 0xc40a85a30c2a 0x204425687b31036))) (q (q (w 0x2e520d6c2970472 0x135c34284e7031e 0x168c40884b518b6 0x203430a8003102a) (w 0x1ecc40d8239035a 0x5e44758a30835b 0x267c39c81ce82f3 0x6c62d186930d3a)) (q (w 0x6b440e81a515a5 0x6ce2f68c5a834b 0x294a0dfcaa70069 0x2e440641c58d0a) (w 0x15f4699853a83a3 0xe4c10a8c6283a7 0x113421485ff0712 0x142438041e186a6)))) (q (q (q (w 0x7962128cbf1afe 0x7940158cff1b55 0x29042848c070e02 0x796238842508ca) (w 0x123c0f2835515a9 0x31d421284650fa6 0x326456a41e588e2 0x1f4c63a81e5089a)) (q (w 0x7961af842508e2 0x204a0f7c62700e5 0x8ec0028b1d06b2 0x1e5c4ec8651093e) (w 0xc40a88090f12 0x135c12382f30c2a 0xf43da80eb172a 0x109465f80a90592))) (q (q (w 0x7ee0d2880708e6 0x14c0dc8d470a6d 0x97409d8241051a 0xbbc0fd868104c6) (w 0x3ac5ca84d7048e 0x1ed416483a10006 0x694403881d007a 0x11cc2128cbf0152)) (q (w 0x14c689880c80a7 0x14e40e81a5100e 0x18d20fdc9f30069 0x7f63cb86ef00e6) (w 0x14c100c0ed03f5 0x69415a405388aa 0x14e02984790a16 0x81e18a82ef025d))))) (q (q (q (q (w 0x81c376892f0389 0x69440381ef18ee 0x34c5f641c5806a 0x108c0464207834a) (w 0x1ce4396869d119e 0x81c649881714a6 0x205401a83b1038a 0x14c342880f0006)) (q (w 0x7ac542408d903a 0x346418d85f50486 0x1bb412e88db0946 0x1a6c4c2866f119e) (w 0x71616486950d26 0x12d40d280bd100d 0x14c40e808d101e 0x69403989dc811b))) (q (q (w 0x234406881d095a 0x152029c053101e 0x1cc0d28807095a 0x201c40e8d13006a) (w 0xbe404b4055834a 0x36ac28087b50c6a 0x201c5ca8cb909ae 0x25a046c425034a)) (q (w 0x63c31a82f909ce 0x6940f78807011a 0x14c40e8055101a 0x156558803480a7) (w 0x1a540e284b10cdd 0x11540768052811b 0x236c078825c80a7 0x25e18a831b03d6)))) (q (q (q (w 0x2f630b84a3141d 0x2f040d2807318d1 0xd2078c81d00a6 0x197c2cd418f95de) (w 0x36841678b8a838b 0x1c6c3c48a5e840f 0x83c354810a841f 0x52c01a420f8976)) (q (w 0x85e13a80348297 0xd210cc8bb0069 0xa4c01a422984e6 0x8de16f8034845b) (w 0xd211dc2770069 0x32401a40c7818e 0x8fe13780348193 0xd20a8c1510069))) (q (q (w 0x99c01a42478492 0x92e13480348493 0xd20a9c1530069 0x56401a415782ae) (w 0x56e129815a82b3 0xd212ac25305cd 0xb8c01a425784d6 0x996541803484b7)) (q (w 0xd2133caaf0069 0x2a2c01a42698dfe 0x9b64e6803484d7 0xd2137caa90069) (w 0x2cb401a42719416 0x9d6594803484e7 0xd213bcb8d0069 0x2f1c01a42799786)))))) (q (q (q (q (q (w 0x9f65da803484f7 0xd213fcb690069 0x31dc01a428191e6 0x4be09780348523) (w 0xd2149ca1b0069 0x94c6db4295990e 0x8be11780348537 0xd214ecb3f0069)) (q (w 0x94c53342a198a2 0xaae4b08034854b 0xd2157c25314c5 0x25e401a42b191aa) (w 0xad62f480348567 0xd20d4c2530351 0x94c4a342b7968e 0xb661298cda8587))) (q (q (w 0x2ba16ecb530069 0x94c38b40af84a6 0x17e02f803484a7 0x21d201ac1ab0069) (w 0x168c22441ab8006 0x38439b42df8a5a 0x17c42a842e181ce 0x1bbc02242e38876)) (q (w 0x1efc00487c085cb 0x6ac004888285cf 0xbae3d18b1885d3 0xbee31380730cdd) (w 0x24c209cc4030271 0x29f407f430189c2 0x25ac37286e9119e 0x129427086c7152e)))) (q (q (q (w 0x1fcc47040ff8966 0x224c54981f70dae 0x2b445508ac505e6 0x3fc0b284f7062a) (w 0x2ac47040ff89c2 0xb64015833c8607 0x2464214804b0712 0x78c644835302de)) (q (w 0x147c21285888097 0x11d464c416f8032 0x3354126430b884a 0x11d42128c070616) (w 0x27c24e416f82de 0xc2e0fa8848813f 0x12fc212872100f5 0x5be66a816f098a))) (q (q (w 0x182188c3b5152d 0x24a44eb40618012 0x347c6b54321930a 0x1c9444487a70826) (w 0x98c4c286e71632 0xc96407813b02b6 0x98c1af81810aa5 0x177418d86811296)) (q (w 0x222437387490f12 0x222c175866f0c66 0x152429585770c76 0xd4c001888313d2) (w 0x60643782c7093e 0x2a40c080330649 0x41c304880f0006 0x21bc1a980af058e))))) (q (q (q (q (w 0x2c0168dc2815f 0xc057825312ae 0x2be4378353020e 0x26ca0c0c3c509a1) (w 0x101c5c04325894a 0x244c2c687f6866f 0x2d64036434789a2 0xd1c2138cb30056)) (q (w 0xf142078413080a 0xd461a9838f0712 0xd4c67089fd068d 0x1fc2f343598fa2) (w 0x177451f407f8a52 0xac01983930a92 0xcf2019cd5706a6 0xce58480331afa))) (q (q (w 0x183c39a817702b5 0x351c1c9802d1a8e 0xcc24784d10302 0xd4c0b7836f06b2) (w 0x19642f0403386a2 0xfb40e287e30b1a 0xc6e183790706 0xce1a983510066)) (q (w 0x1945a4878d09a1 0x32cc4f582530bfe 0xcc00582d90586 0x8540f4400b86a6) (w 0x113422985ff0852 0xdb2005c3530016 0xd1a019c017080a 0xcfc1c4844d081e)))) (q (q (q (w 0x2c2419e839f074a 0x5de1a9800b0562 0xce019840b1635 0x60614e85ff0501) (w 0x6041a9803302ed 0x8fc2a440338016 0x2c6c304860f0bba 0xac458481810756)) (q (w 0x2c01984271966 0x327c1c7400b86a6 0x11fc005403386e2 0x5de03183368017) (w 0x60646788e91289 0xa2a10ac7d90ba5 0x9da11fc2b5051e 0x2ac074425387fa))) (q (q (w 0x22b2055ca7d15be 0x1554340816902ce 0x19bc31687490f12 0xa0616a85a30c2a) (w 0xa3e07481f715fd 0x1162027c4eb009d 0xd84467899f1582 0x2512158c4df0b4a)) (q (w 0x233c47484e10b46 0xb6607a86930587 0xcde0c18cbb04bd 0xb0c06988fb00a9) (w 0x1cb417785ef0d02 0x14440428c5b0e72 0x1cc4ec43478b46 0xd663e982f486a3))))))))) (q (q (q (q (q (q (q (q (w 0x69440380690521 0x28ac65988128523 0x20440f284e70522 0x20544b2816f1036) (w 0x10940d288070006 0xa461ac87b508e6 0xf441a981770b25 0x28ac62288130f3a)) (q (w 0x206c40881e50b46 0xc40a896502de 0xd643da81a5100e 0x11cc1488ccb09ae) (w 0x22e43da4177884a 0x127c40e88070786 0x20443e9809b00e6 0x7960bb81a500a6))) (q (q (w 0xbe445e81ef1811 0x79426b84fd0f6a 0x204440e81a5100e 0x3f20bbc17700a6) (w 0x42434f825d012a 0x224c51982f315c2 0x1f9c4f2878f0d4e 0x202440b82fb11b2)) (q (w 0x5dc40781a5100e 0x25600188150b46 0x1e44340874b07c5 0x13bc1b08adb0f2e) (w 0x23e20f2c5a30c2a 0xb5c0d382431466 0x7ec05b809503ca 0x6944038809102e)))) (q (q (q (w 0x20542d18177101e 0x256086847d0006 0x1cc04a81c51035 0x25609f8627034a) (w 0xc40a807302d9 0x206c0d3c1a5100e 0x69c40e41e5903a 0x1ed444381e4834f)) (q (w 0x105409241e5812a 0x6940f2865f0a46 0x29a2092c09508fa 0x5dc40781e583fa) (w 0x196c0d28807103a 0x1ed423e81250a4e 0x79440e4125812a 0x2543da8125098e))) (q (q (w 0x5dc40781a5100e 0x215c1088366812b 0x1b1c08a82cb057a 0x1b94396851507ee) (w 0xb1c4ea81a2822b 0x22d402a86c7016e 0x34c2f785ed05de 0x23a40c08adb0cae)) (q (w 0x12cc2528115119e 0x259440d85a3068e 0xc40a8809102e 0x201c0788177101e) (w 0x5dc3428125834a 0x204204ac0951022 0x25426b84c9024a 0x3c429c412588fe))))) (q (q (q (q (w 0x11f40f04177824a 0x20440bb85190a36 0x60604a812501e2 0x69440d81ef02a9) (w 0x3c440881770cbe 0x49440e809509ae 0x204a04ac003102a 0x1e3a04ac0950302)) (q (w 0x25440688790fba 0x4960d6862700e6 0x17ac4cf80ed1335 0x1ed407582ef15b6) (w 0x203c2d18657072a 0x3ac02a82a702ab 0x195c3da85ef05de 0x203c2d1839515b6))) (q (q (w 0x5de04a880d00c2 0x4520c0c0430d61 0x202440b8b6f171e 0x207208ac095101a) (w 0x6b609281a3910e 0x24bc0d681151021 0x201c0bb879511d2 0x25d208ac125034a)) (q (w 0x14c40841258cb2 0x197c663405399aa 0x494078881102ef 0x201a08ac1151036) (w 0xbdc6c641ad834a 0x1c041a7851e83c3 0x4e4020803b0712 0x1f4c320847510b6)))) (q (q (q (w 0x205201dc36f0a5e 0x14a020c1150006 0x43c2334053824a 0x150c5ec8544821f) (w 0x255408785ff085a 0x18f440884e70f6a 0x182426b86270cb6 0xd5c1578256822b)) (q (w 0xaba0f2c5430a8a 0x10241c98257005a 0x794677834f0a8e 0x1e2402b85fa83cb) (w 0x150431584090726 0x203415c857719de 0x34c40e8615012a 0xe4c24e813880af))) (q (q (w 0x76412a802d055a 0x7662a48257055e 0xd5c6d5809f0681 0x332c02b81d9069e) (w 0x17e42ff872108ce 0x135c08a866503ca 0x6945ad80530082 0x15e22a80ed0c12)) (q (w 0x27e07181a70f69 0x332c233881b0682 0x1ed2071c6270bfe 0x201c16480eb02da) (w 0x38c0c78115834a 0x135c2ff8467021e 0x206c00188150082 0x1154076860900a6)))))) (q (q (q (q (q (w 0x27c0ce405780ae 0x43c3138115053a 0x10426b84671996 0x14c40d8003102a) (w 0x15c22a80ed0c12 0x5d42738810813f 0x255464f834f0f6a 0x2a42019c4d70066)) (q (w 0x38e1ab88b7005a 0x151c1b4802d17a1 0xcfc1ab854301c6 0x27c216842b0066) (w 0x1f4c02980ed00ae 0xce22a804109ae 0x185403984bb1519 0x203c3958061034a))) (q (q (w 0xce04a880d0066 0x10621680e508d9 0x2e3c029c6e70089 0xb1c35d83210a22) (w 0x3b422081fb1036 0x2e424f8809102e 0x133c395880d0012 0x15e04a850b0066)) (q (w 0x6b2039ca810475 0x23441a8405780ae 0xcc24f8adb0f1e 0xc40a81a50012) (w 0x25440680610c2a 0x24a446888a4813f 0x7ea071c0610836 0xbdc1938a95017e)))) (q (q (q (w 0x38c3c788dd0ed2 0xcc24f85331012 0x18540d288070836 0xc40a85a300c2) (w 0x120404f84ef09d2 0x15c4088095101a 0x27c0bb881a813f 0x80404fc0571022)) (q (w 0x134c206870081c7 0x45462b8d7d0f3a 0x206c40e85190fc2 0x33544438609100e) (w 0x25440680e3034a 0xec40a84750066 0x15c408809f101e 0xee22080f08067))) (q (q (w 0x139455d81d312ed 0x1d940f6876909b6 0x1bbc4cf88e902aa 0x205c39c872d0e66) (w 0xcc409852d1012 0x15e39788c50b46 0x16456c809503a1 0x2034030841b0012)) (q (w 0x57a02cc1ad012a 0xcc40988170976 0x205402c8095101a 0x206c0d288070006) (w 0x24a45a5409f8346 0x14440d8874909ca 0x168c02b80b9039e 0x14b402c8809102e))))) (q (q (q (q (w 0xcc4098003102a 0x25440684af1036 0x694403809f1022 0xec66a88108067) (w 0xce02c880f0066 0x1882003c0071711 0xa1201dc5750ce6 0x23a446f40578d72)) (q (w 0x290202cc5a3133e 0x8440c040958056 0xca04fc5510a9e 0x12bc0d540e3845e) (w 0x296052884881db 0xa0c15a865d0659 0x3c611682470006 0xb9c1708307050d))) (q (q (w 0x9b432d8031188a 0x91c132818f02ae 0x31ec44487e90b46 0xc600182e9045a) (w 0x9cc05c80d31479 0x87401882b904e2 0x31ec44480f1011e 0x1fa4437817f045a)) (q (w 0x2ec02e8a168063 0x1afc3fe803a811f 0xd2a078c6ef0d3a 0x12ac4c48b071662) (w 0xbcc10981850dea 0x2dbc1228093083e 0xec18a831b0c42 0x267c50b805b011e)))) (q (q (q (w 0x1b9c49789990da6 0x1b6c34d80f5130a 0x2214083805b84c6 0x21fc001888310a2) (w 0xb1c32c860903ce 0x29442f04093816e 0x25fc1c387490306 0x111c295886f0642)) (q (w 0x15242a2849f0686 0x4ec6b3858d024a 0x182416380b70126 0x5fc32c80031106) (w 0xca049c65904da 0x20f2049c0931a76 0x1742049c0930f66 0x43e1ff8d5116be))) (q (q (w 0x100434d87c90691 0x7c53f80ad0202 0xa1406982e10482 0x30ac4ca82ef0516) (w 0x15ec33886c90de6 0x1f040b1816702d2 0x2cc0c58105086e 0x214444285a3188a)) (q (w 0x220406c8d67043a 0x222401980031106 0x4064d5883d0126 0x33cc2eb82e50ed5) (w 0x4f402d4115843a 0x1b1c4ca88931192 0x128408a83f70a1a 0x2fc2d1821d0956))))))) (q (q (q (q (q (q (w 0x4f60d98c4a824b 0x1ba44948a7d174d 0x11609e80450dce 0x55663383fb07ee) (w 0x41c01880bf024a 0x4042d1860f0702 0xc4418851110a 0x24c4448033043a)) (q (w 0x112018c9ab107a 0x33c4404045817e 0xfec1fb8045015e 0x874428888518ce) (w 0x168c4d5883d0066 0xc44180931112 0x12241b28006808b 0x5a434189770df2))) (q (q (w 0x2bc44081050316 0xbcc17b83fb07ee 0x168c10e89950bae 0xc4418033024a) (w 0x2202080c88510a2 0xeec46287ef015e 0x143467981150ec2 0x221402281250202)) (q (w 0x26ac41e803310a2 0x220c04988890b46 0xc6018822d0006 0xc6018888710fd) (w 0x63c17040459ac6 0xbbc17c87c100aa 0x9340708bb6815f 0xb7a080c12f00aa)))) (q (q (q (w 0xf840b586b30dee 0xa24069811303e2 0x58c02186ad0e96 0x28ac6b687970f22) (w 0xc1c3e08a6f18ca 0xa54440814b0202 0x8bc1238267031e 0x220c444817f0fd2)) (q (w 0x24c057814d0006 0x21fc32e883d0062 0x202021c0450cb6 0x1e9c024808900ea) (w 0x754101853501de 0x29bc09380a305de 0x9cc1708605050a 0x54c124853102e2))) (q (q (w 0x53400188830fd2 0x54415c887f107a 0xc1c0248bb680eb 0x5c4080827300ae) (w 0x15a024c24b029a 0x92c0b880490056 0x96c138807504d6 0x197432d80430c72)) (q (w 0x22243f4814d008a 0x14a021c0310126 0x1aec190813d150e 0x22141c0886f095e) (w 0xc44185a310a2 0xc2022c299016e 0x11443f40498396 0x10c024883d1bae))))) (q (q (q (q (w 0xb1c04988890062 0xc60218049107a 0xca021c2b504a5 0x278c1c5404582a6) (w 0x1efa024c4630b72 0x982029c87109c6 0xca02bc62d12b2 0x14046bb4075833e)) (q (w 0x84c36540818a06 0x269418a831b05e6 0x12d450840899542 0x28e00188828127) (w 0xe02057cd710065 0xfc07b40ef845a 0x3de0ce81f4807f 0x1782083c1770499))) (q (q (w 0xc12681b70b7a 0xadc01941138676 0x138439b8051022b 0x19643868d131a7a) (w 0x6740fa87db0226 0x1c1c083876f0676 0xf341ce824d0816 0x3045fb405186ba)) (q (w 0x15c3bc8263048a 0x1f6c3fe8571059e 0x2f8c35f86810f0a 0x1fbc0a187450e82) (w 0x934096803301b2 0x1dbc1a183310dfa 0x1d6c2398703020e 0x10942c386130006)))) (q (q (q (w 0x15e19d873700a2 0x93402b84411005 0x1d1202bc7370676 0x50c3f7862f01e2) (w 0xc23f875b03f6 0xcc437e80f70fb6 0x144381833b0686 0x192c019405780ae)) (q (w 0x14602880570227 0x2a405f822d042d 0x185419d813714ba 0x41c3b78707095a) (w 0x2f640288cd70e1a 0x14202bc24d0682 0x932028c05706a6 0x110439b405792ca))) (q (q (w 0x93402b870700c2 0x103c09c40578e1a 0x49623b8af0820f 0x182093c0eb05c1) (w 0x13f4040412d959e 0x4de59180608103 0x2c4a08bc11700c1 0x91c16e41398016)) (q (w 0x55e2b385e282a7 0x2d7204ec09d13c1 0x2b74030416b9612 0x2c6058806082eb) (w 0x12a03fc41500fd 0x168c11e404b88f6 0x52e0a58032830b 0xca0cfc2250065)))))) (q (q (q (q (q (w 0xa6401941a3846a 0x69e14f8032834b 0xca0d6c2270065 0x194019406b80d6) (w 0x5460a8803280cb 0xca0b8c1710065 0x5cc0194195832a 0x5360a6803282e7)) (q (w 0xca0cdc19b0065 0x68401941998332 0x5f60bf817c8067 0x56a0aec17f02b9) (w 0x5fc036415b82fe 0x12602480d080db 0x9da046c2c90119 0x17741c440d1856a))) (q (q (w 0xd042a184790c12 0x5fe19e824d00a2 0x150c2a381dd02b5 0x6860ca8b7882b7) (w 0x189c25a820713b9 0xe941d5839f00ae 0x197c330876f0266 0x65455e87370342)) (q (w 0x7d43844195849a 0x68602b819d1a26 0x6840d8ccd50edd 0x7a43fc41a1849a) (w 0x6ce0d0870700a2 0x15a0dbc1c50499 0x1dbc0d987370ada 0x69457141b7836e)))) (q (q (q (w 0x1c24689876f0397 0x1c1c126805701ee 0xbb403f40f7836e 0xe4c68f838900ff) (w 0x7432f840f0902 0x1c2468986cd0ede 0x56c381814303ea 0x1c1c05f800301ee)) (q (w 0x15c0ce81b3036e 0x761a08051049a 0x347c1c4807f00d9 0x103c240814d0726) (w 0xc00e805115c6 0x1b622a824d0cbe 0x277405482b90451 0x74123822d1256))) (q (q (w 0x1b43b78057095a 0x1c1c1168b7880db 0x65203fc01d00da 0xa140dc826702fa) (w 0x181457c8625032e 0x19840de833f0756 0x1c1c123822d00fe 0x189c1a0824d00da)) (q (w 0x15e00e800300ae 0x15c39b801d0229 0x5fc099854680db 0x15c39b834100a2) (w 0x14406c81b080a3 0x93402b873700da 0x2b7c54b401d803a 0x15e1068dce80a3))))) (q (q (q (q (w 0x1b61108c4d0ce5 0x1fe236837d08cd 0x1a5407d80390d21 0xe604880bf0642) (w 0x8412c85f5127d 0x20e2010c023004a 0x424352893d123a 0x1a5407d80210072)) (q (w 0x2112010c0bf0642 0x110441e403983ea 0x24618581f51096 0x10ec2fa85f110bd) (w 0x121207bc1430656 0x18ca08ac7950e9e 0x19ac5494133895a 0x1efa0a6cd65179e))) (q (q (w 0x21a0bfc86f09fa 0x97a023c08b008e 0xda2043c0ad048a 0x31d42988251136e) (w 0x2b544fb807f0ede 0x301c3f68355069a 0xd7c140407f884a 0x135c0b18c1c8117)) (q (w 0x267c4748b371792 0x2fac44e41958b46 0x720cbc8e91302 0x9aa0cecddd191e) (w 0x256a0d8c0c9060a 0x3ac02a819505de 0x6943074195845a 0x2043ef8b60836f)))) (q (q (q (w 0x2061a7835707fa 0x2520dcc1970dc9 0x7fc0be402f805e 0x9440728bb1050e) (w 0xa244c18032812b 0x5c40e040e58516 0x73e0228292837b 0x52c6e383070431)) (q (w 0x1d20e8c7ed02a2 0x1960b9806501ca 0x1d614281d50335 0x39617b85af1299) (w 0x27e205ac1a50169 0x74e06e8363158e 0x75602e814113b5 0x23a402c876914fd))) (q (q (w 0x87444983130dca 0x1b9c01d41d98b46 0x1b6c4c2869b0077 0x75433981d91aca) (w 0x51c29d41d9843a 0xb4c2c289c30b0a 0x7cc0b88152828f 0x6c00e4153846e)) (q (w 0x64a008c011002e 0x99200bc25103d2 0x6e0d2825b0296 0x1ca0a5cbbf115d) (w 0x15242a283430c02 0x1041c28d7c80e7 0x10603380630342 0x2a6c4c783bd02ad)))))))) (q (q (q (q (q (w 0xb2446884ad0266 0x3c00a801c80c7 0x93c0de400f8032 0x56143828b0386) (w 0x25a00cc0290665 0x1a5434d89850dda 0x98c62a80188053 0xca200cc9851352)) (q (w 0x1ce43a8879717ce 0xda461e807a80cf 0x14c404e407b801e 0x33841e880978022) (w 0x109415281e91972 0x10942398b6b1932 0x1ee206807a813b 0x3c17780151125))) (q (q (w 0x50c51d87ee802b 0x55e28186ce8267 0x852099c3430265 0x1bac4c287651aca) (w 0x33ca0c9c21d0dce 0x1bac0c987650b4a 0x1a40ab87c68327 0xd0c16387791132)) (q (w 0x874001809b000a 0x2bc24f80ed001e 0x22a42208003114e 0x412076c003096a) (w 0x874059818b14fe 0xd4c45041578b46 0x21f416380051392 0x2720d0c49f1166)))) (q (q (q (w 0x6f624f809d8006 0x7843b48d9712ed 0x23a44c283f70a1a 0x272437286e70326) (w 0x12cc25282c70636 0x213443d8b1f043a 0x2dc0d081bd10ee 0x3b400184b5015e)) (q (w 0x23a44b78a1c8327 0x1a0403389768343 0x2f94082833702ce 0x19e5838143028a) (w 0xc3c61584871201 0x19c1058bf70d0e 0x16c16282bb160e 0x12bc0c9405b8286))) (q (q (w 0x21f400588a080cf 0x2dc09941458882 0x110443e82c7000a 0x12d4057849f028a) (w 0x1ad2033c06701da 0x3b60a184010bea 0x2232033c4af00cd 0x1e3c59b413382de)) (q (w 0x4c04a41458e92 0x27415140138006 0xd3404b4095835e 0xa940f48cb907a2) (w 0x142398b6b1932 0x1efa002c003084a 0xbbc4cf817f0c06 0x26e43728b1f02da))))) (q (q (q (q (w 0x335443d821d1632 0x11dc164800308aa 0x6ac4388477036e 0x65a04ac005012a) (w 0x11e43b4814d05ee 0x34c474898509ea 0x75451e86e50dce 0x225410e8b190b46)) (q (w 0x223c16388910882 0x12ec0d780af0006 0x6ba04bc0b90972 0x25e25d8097110e) (w 0x25204ec4c9035d 0x19e033849f012e 0x212a04ac4bb035d 0x184204bc83f095a))) (q (q (w 0x12bc41d414d834e 0x254438416d907e 0x87c087409586fe 0x5b2087c8490f42) (w 0x5b603381bd156e 0x21ea0bfc49f0009 0x4520c9c8b3095a 0x2520c0c9310302)) (q (w 0x60204ac16d02fe 0x24bc30e857d03d6 0x1f2c2eb8cf90e5a 0x5b62d185151902) (w 0x2720bfc5ab144d 0x142c002883b0976 0x25204ec49f08ee 0x14ac58541818ab2)))) (q (q (w 0xb42a485470aee 0xd5c620839306be 0x1d7c1af89b4805b 0x8242e881250a56) (w 0xd5c01683f5020e 0x60404e402d88ee 0x3172033c09500ce 0x353204ac61509ce)) (q (w 0x1a543e4409d85f2 0x8605f83210042 0x26144948a651439 0xb1c06783be824b) (w 0x65e17c8b768303 0x11d447785170021 0x6f600781c0834f 0xe0c00f03e5)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,231),(2,120960709206069),(3,4501514517374651056198),(4,16979255381),(5,16175112405),(6,1892581),(7,163),(8,14631420108),(9,118209849221161),(10,122108296858494894344757288),(11,7969952819275111628853),(12,567608602120696844904411353793161001803796),(13,139099831173160),(14,9798992004),(16,240188176088437732735728394270),(20,46691283510215941041864468669145718804),(22,41875550212574274400128151109352874032),(23,972895731307323525),(24,16980295766),(25,828759099600601128),(26,8449478081654073696308),(27,309521886228262389716424663060),(28,7517069376),(29,8438175673580064192084518423904262),(30,563003284097769503),(31,108209191496115227516272647),(32,8191322722370713198645),(33,72543998754043543086465076),(34,125905154768936),(35,7674638256168252833927),(36,4868332969419585071858312650293384),(37,8449622216635707572277),(38,563009331411771440),(39,846835615589746799793427546143),(40,5679337159514837245444047673565202),(41,8265096195010676318292),(42,12751913012),(43,1657386792527454249),(44,1860048775423705126),(45,92798047644405389432108484972677025800998373298610196),(47,8117540287062052216884),(48,8322211925),(49,69288544858817991858380675735959748652),(50,101165137190952),(51,14429167669),(52,53330676457503),(53,9731907624),(54,122416283436329225825599492),(57,841870561786871402707760619572),(58,57128534180342357764096040),(59,963875881762865213),(60,9297870650066969567285),(61,72543592930189614590787717),(63,68917036832274616145191008),(64,594280437830117291547010785376),(65,64684615462117398385696821),(66,495449291633688638),(67,169328347742227),(68,15090877862453650563113),(69,33067081976156728010444570468542652436),(70,46691668915620048241965111134101348372),(71,270245117452124165),(72,68177237819456),(73,563017030140821564),(74,4612194981816639914015),(75,9298167925025503092800),(76,5839167553),(77,999920077985456290),(78,3579082728198977609748),(79,487303127007551872439725161050508020252712),(80,196271214600228),(81,14362132566),(82,76171182027745700227063861),(83,977386678698819648),(85,15534000700569934118953),(87,1761320),(88,3911146640624740483125),(89,3726535069304258691113),(90,1139533857470210088),(94,563003286044237884),(96,14942159966418610831366),(97,562997787881807922),(98,563001634830401589),(99,117107988783156),(100,117107988668468),(101,13208377720165357707305),(102,14093821435702678134815),(103,508962287592579113),(104,1031430428412788788),(106,7822131124719961251893),(108,1026874047126208553),(113,125906698272808),(114,1720443784045010991),(116,15090697708023262289940),(118,31133566480222945857052692),(119,1744948),(120,8782545832801776912244984919654418),(121,37782510954696409709289494),(123,32644723786275775565864980),(124,4612235513111626752041),(127,262472608211112520201905078313),(128,8855401030164447002676),(129,18611342099260499994968268333807779889),(130,33249260523574189116170278),(131,15101280465),(135,594269252609481776669936394260),(136,954868682507943989),(137,1744936),(138,1927602769834524742),(139,1585320401457307733),(140,4612194981816908365865),(141,139103322169528),(142,4169419072055183679529),(143,77380587377133458239512721),(144,16913211516),(145,633893309312739995191319216287),(146,126034243351505879311917076),(147,87421308928086),(148,8276094662233603991441755194736706),(149,633898144978859209746169897013),(150,22817726549),(151,12751790132),(152,139102516682936),(153,1026938926835466336),(154,1139542661952872654),(155,5839167548),(156,1135033014474604692),(158,4058720597063177510932),(159,1843324),(162,15348519814128739344478),(163,4612235513113841410093),(164,15101239489),(165,1711506409751666741),(166,140751985451048),(167,508963388446498869),(168,90718635196456),(169,869298642803392552),(170,153825908883381834241826273520291886268436),(171,18777495630926099686827799996226748420),(172,125905155432500),(173,8449626707035758698537),(174,1026915284114505769),(175,309519165886922851918522531905),(176,1032507282617142320124358205481),(178,176478126530639),(181,9335083945472898539728),(182,279806489213199925879486677032),(183,15101255893),(184,11745419304),(185,11208286248),(186,5839167510),(187,1974497),(188,2535581006945672002919285763260482),(189,4612194981816639873109),(190,1035923583015108649),(191,2535581008456939921866618655162412),(192,4169378538557683441705),(194,34155954888292308963631135),(196,16980287681),(197,34156213151735781605679149),(198,495449291633688667),(199,12617556020),(200,68725987008577),(201,9298239993615932465245),(202,534855082600662143901303734320),(203,29319919527918514206924820),(204,6789194543930004275240),(205,828759099600830504),(206,534855084593230300673674985604),(207,106114751782952),(208,1022631563796573044972198371348),(209,132504104607784),(210,1515560),(211,123709488201878),(212,1134975281522974741),(213,14227914836),(214,97318524297256),(215,16912449632),(216,118211795263540),(217,968354193227153461),(218,115154353777909426801123369),(219,1769512),(220,97024266985870224637354046),(221,37783101313563211451580452),(222,12483674284),(223,846777896961876020),(224,106115557081140),(226,16175079637),(227,13245325257006199382081),(229,16175079464),(231,1031425479670136872),(232,67706635043419715031957544),(233,3800421137434477232135),(234,2213848006016427524101),(235,186925366026322),(236,153825244208459952529327438605452329500678),(239,16913277052),(241,125909182669013),(244,81923415244853),(250,1581168),(251,153937466695687),(258,1135039062526828736),(263,562996686692188172),(267,828760198978109492),(271,1080969473349263401),(273,106397868842561390946910224),(276,846777896961998900),(277,1771072098453525004296),(278,1515572),(280,210013231210558),(281,3579091739246523285552),(284,1843393),(287,8449478071757395116084),(291,1466420),(307,12617809972),(308,828749752678121524),(309,11007066164),(310,2097204),(311,828760199582089268),(312,1139514621251829812),(313,101166815035444),(314,8449437545956878884916),(316,139101174136884),(317,139101174267956),(318,106115489759284),(319,118210453299252),(321,139101174472756),(327,15090697708023262388265),(333,1080925488924762133),(336,17181638708),(341,990910679572701236),(344,15237519568273341603919),(345,959370087072161844),(346,1031430430359044148),(353,15237519568273341603862),(364,4169428084752130424852),(365,16980385985),(367,108210888641608759284252750),(369,886467830881747137868582928404),(371,1139528367697281054),(373,309519165370242858526209024020),(376,8276203673190637121831117018202178),(378,1139528917520236703),(382,106115691282594),(383,4612194981816908087344),(384,15237519568273341603878),(385,6308945939),(388,62129588387888),(389,16107044928),(392,980554900497293909560847351874),(399,12953575601),(400,15384998935372755279892),(402,262472608211071987804788867116),(407,4612194980714980483113),(409,32040223973969267557703684),(412,196820165517379),(436,981902929958592674),(447,138552692973661),(461,15053020595190753755202),(465,13577366650333441073200),(468,4612194984564613455913),(470,4612194981816908169281),(474,193520556818509),(481,123709488275615),(488,125908847091925),(508,1585384727182581852),(510,131955824976004),(544,16980517079),(558,1715933584797696041),(567,876630),(585,68725986730020),(612,16980386008),(620,138552828133500),(642,14021056788617746849869),(649,122060220833990),(664,15436906723),(684,15101255873),(690,37783101291024319976538153),(694,68725987008565),(695,107599010140683813456879657),(697,1720442134777831503),(709,37480722248663321169739820),(716,4169459609949992132625),(717,2097365),(719,37782510954696407897251876),(723,32038895686787773401235486),(738,4612181466069284307014),(747,4169459609949992255536),(769,886432171481282706973655941223),(774,17181638849),(794,175926223011871),(803,2150098845719447346883892655210500),(807,4501501001627026997318),(820,186923486978116),(823,15385147558008749203476),(825,1823994134176776196),(829,3579091736498750930966),(830,8191075032088595030158),(832,3547445),(833,1769972931565568044),(836,16980386005),(838,3350797),(845,3514649),(846,3547417),(848,3350811),(849,3416349),(852,3547421),(863,3547433),(864,277330608654923736974124138512),(866,1745089),(867,14942340130748496445506),(868,1819512527466643500),(869,1842030525603495980),(874,137454121820307),(875,1787965337157812228),(887,3547457),(893,3318097),(906,671105069659865153),(914,1441187618913329169),(920,138552760303680),(934,262474421489161483201370275844),(942,262470492332633250670230126598),(945,4612194981816907989030),(946,3481969),(947,101167015649303),(948,210014103412795),(950,1860053722890649650),(953,138551351550127),(957,123709488251039),(959,226507784724567),(960,51177427936563469212387987541813526534),(972,562997787881906229),(985,1974465),(1002,15053034108739421585474),(1004,307042076661112988414421516332),(1007,986407080079646870),(1008,562996687028002864),(1015,13134545706772720951337),(1016,96718677764131257546350633),(1020,118211795779732),(1022,1333122117302255623),(1036,118210453455007),(1048,1842020080779714564),(1084,1720443784716410974),(1091,2072801),(1097,1819512527936544812),(1102,1860048775423770686),(1110,6247244621162532862840330308976646),(1116,563000535318757407),(1118,210015110283326),(1120,25692699239116721896062996),(1122,3416421),(1123,549486988798468127),(1126,1387155418836803634),(1127,3383639),(1128,3416445),(1133,11807303351597028188180),(1136,51682885140499),(1140,3383679),(1142,562997787881906207),(1148,169333179719730),(1150,169330361245749),(1154,141295566454848),(1156,119309897203776),(1157,1932095923027591238),(1158,16980386007),(1160,3121473),(1163,1612345298024800335),(1169,226505905651792),(1172,3416405),(1173,53332153114644),(1175,3514721),(1182,3449173),(1184,15237839329344845758551),(1185,1157541660789178452),(1189,125908377272518),(1191,4612167959117216260137),(1198,562997786539589663),(1199,549499632041312304),(1202,16980517077),(1203,4612235519711112765522),(1211,262470492037476332793191841836),(1213,101167016362047),(1214,123323420617485105863835714),(1216,1720437186975481918),(1218,3416373),(1219,15975335260535250034708),(1222,47832312872979),(1226,495447640419844144),(1229,886430358055547184898269569122),(1231,3383655),(1233,123314603042287727034376258),(1235,210013029646387),(1237,2072769),(1238,4612194981816908103728),(1240,250466599549441634000837836016213566169129),(1244,4612194981814492184624),(1245,10478313637150787272716),(1251,37783433282875301464145940),(1253,208915598680117),(1256,1085486271747956872),(1260,208915598639164),(1262,563003285909987388),(1263,138555311251631),(1266,563000535318773820),(1272,3579082729299831734292),(1274,68725651283999),(1277,3449175),(1278,1139531116745236676),(1280,3468379732013882720276),(1281,175926222913567),(1282,423386197755600918),(1287,4612235510914550038588),(1288,4612235510914415722556),(1295,549492487162134590),(1297,3514711),(1298,972891881875841157),(1303,563000535318757424),(1304,1711436585461653596),(1305,6267574085787558647063809985314860),(1306,3579091739246523301948),(1308,954846144130785364),(1310,292766964349321236),(1313,4612235516959917588540),(1322,226507784724574),(1323,1585329197751713809),(1325,1535796200598241372),(1328,175930249584688),(1335,117658348167263),(1337,563000536660975669),(1338,8389304373),(1342,3449113),(1347,193521630584909),(1348,1711498158918287452),(1351,2629913),(1353,1783483730447679532),(1355,14610298737421724516418),(1358,4169401061502011736081),(1360,175926222905385),(1366,1139543209761308724),(1382,1012738319093439253098075930628),(1385,16980312257),(1387,562997787881906196),(1391,14647975850254233051154),(1404,138555311210687),(1406,1843384),(1411,33551491928950896100589612),(1415,1612350795918622790),(1416,1657386792527913008),(1420,1441214007528095785),(1423,1080990368634101844),(1432,1612349146651205670),(1436,202317723689008),(1441,14228299911),(1446,562997786539687967),(1448,1135033556780195901),(1450,1720443782971244575),(1451,563017030879158366),(1453,1761464),(1457,53332421550142),(1462,23623114843),(1463,193520556793941),(1473,1139529467276443853),(1480,14647975849154721423391),(1481,1540287703718486023),(1482,122060220833942),(1483,968379483134885918),(1484,1585335794821406800),(1486,1711436585461653564),(1495,1134986277444886544),(1499,963857191810539654),(1502,153937332477957),(1503,1711473419906539573),(1509,25636462686),(1511,11363649248705133223956),(1515,175930249584699),(1517,563000535318749215),(1528,76170591758970140204089492),(1531,14905446628855839596585),(1537,208919893876828),(1539,118761685926023),(1541,549490835948290108),(1542,51681409089595),(1544,292768064666238984),(1545,68725181521973),(1547,1139540462862303419),(1553,1134993975838253151),(1556,563003285909766175),(1565,972895731106570399),(1570,495449289687171103),(1571,4169428084750654242847),(1579,122060287959175),(1581,549499634189058140),(1601,16980123832),(1622,1603336997177827369),(1628,972895731106570390),(1633,1878056574447427625),(1634,1724939137335443526),(1635,2097377),(1638,1080994217999245484),(1642,16175079639),(1647,188022998622275),(1650,7969952820925654245509),(1656,17181630648),(1657,13577312605486631624745),(1660,495449291633590334),(1673,563003285440045109),(1687,563010433071169621),(1696,16980385976),(1710,1720497661390233703),(1712,193522435891280),(1714,11363487112520941248532),(1726,122060287959187),(1733,8117540287063663362181),(1742,1720443784716410942),(1778,108202661326193491427246103),(1779,2535563671855448907461402672087084),(1781,1585329197751697425),(1782,12655295179367144808542),(1783,3579082729299831341076)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2696165 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x9c2091c00f0245 0x3c1b441c3801e 0x78600782fc83bb 0xad208fc00f023d) (w 0x3c04d41e5801e 0x79e00782f48137 0x8fa025c00f0095 0x3c06841ed801e)) (q (w 0x10e007804281a3 0x672040c00f0101 0x3c0a9419d801e 0x3e007807482a7) (w 0x269a03ac615138d 0x1fc20f7c24112f6 0xb2417c89d91222 0x7ce273813c83e3))) (q (q (w 0x552010c2c70041 0x27620aac0bf043a 0x162a0fdc2c908ba 0x172c1dc85f30196) (w 0x42c4668d6519e6 0x1a8c4c287650ed2 0x1b9c375899f11d2 0x168c1638b190dca)) (q (w 0xc62085c21d017e 0x1a43e641b98372 0x7f60d28cf080d3 0x5ac0ee83e70a25) (w 0xd4c1e889fd026a 0x5ae23c84251706 0x11e461d81350009 0xa5c5ad41ff884a)))) (q (q (q (w 0x212a100c0031086 0x33940244203852e 0xff41f3802f06aa 0x4d40ee8cb90a26) (w 0x2e0c0ff80050986 0x1cc4212850b08f2 0x10403d81b2800b 0x4f426b8c571afa)) (q (w 0x7cc3dc8b970fbe 0x182432e883b021e 0x2fc41d402f88f2 0x1824101865d005e) (w 0x168c002847916b6 0x1992002c30b0402 0x11e45ad8609052e 0x2102017c6270a16))) (q (q (w 0x12630a80370d8a 0x210a002c02f0009 0xbe001888f0ab2 0x2414306813f107d) (w 0xda03dc00508f2 0x8e4421410f817e 0x289209ac003111e 0xd5c016821f0822)) (q (w 0x331443c402d88f2 0x11a4233835f09ae 0x56c29585ff0b46 0xb41fe81a7069e) (w 0x11e45ad8297107e 0xb618585a30c4e 0x12403f80a90ff1 0x2232024c47902de))))) (q (q (q (q (w 0x185405b80370ab2 0x20ec0878840806f 0x4d40168049006e 0x1403d86150616) (w 0x21d2002c0af00ce 0x180a016c0030302 0x168c4cf88e91aba 0x172c1fd858a806f)) (q (w 0x1b4c3af88db19e6 0xbcc17b80370dca 0x168c10e895f05de 0x24bc04481288093) (w 0x266c3a8874f0dde 0x186c0dc82ef0c9a 0x1efc07580490bd6 0x87462385a3109a))) (q (q (w 0x168c0a781548093 0x1ec05b804880f7 0x5ac016862708f2 0x11e429986090cca) (w 0xc34285845508de 0x1260678898805b 0x7fc450407f8006 0x1ec06788730f8a)) (q (w 0x1fc10e8c4703f6 0xb622a846f005a 0x219c22a810d0041 0x1f3203dc16b10f6) (w 0x21ec14d807b013a 0x11e4304866502d6 0x1ee016830d0a16 0x22ca034c1e700d1)))) (q (q (q (w 0x16a034c0690926 0x4941de872f16de 0x189c14d80f701da 0x50c03480a510f6) (w 0x229c433807b113e 0x11bc0018067005a 0x141868455015e 0x223c0858870805b)) (q (w 0xc313865b02d6 0x16e23c86090a66 0x16c0d782c9145d 0x6143e1405b843a) (w 0x4cc0ff888f10aa 0x21ca034c00302de 0x12431380670216 0x245c679407b8006))) (q (q (w 0x168c3a4876105be 0x37c115407f8a5a 0x55c0c2802700ba 0x23140438cad0fde) (w 0x1a3c37c807f130a 0x4140b381690d06 0x1ec0a180b30316 0xc03480490b46)) (q (w 0x16c10e845508de 0x19c0578005005a 0x1df41778036804f 0x22644ec85650f8a) (w 0xcbc164861503e2 0x19c02d8027035e 0xb405784790006 0x1041c94027800a)))))) (q (q (q (q (q (w 0x1ebc27e80810822 0x1b9c31a87250f9a 0x221c0d782c90cde 0x22540b7887b08f2) (w 0x6bc1648074806f 0xdc44f8143110e 0x22540b7887b0536 0x2bc0028067004e)) (q (w 0xf0c3e34005805a 0x344c4544027911e 0x50c249402d90ea 0x7d40058841006f) (w 0x44422a85bf0122 0x16fc04881f5015e 0x20fa020c455000a 0x16fc0fa804119aa))) (q (q (w 0x65c3e74041800a 0x35443e81a91846 0x277c0be828c8093 0x7a400b86d515f2) (w 0x445f889d10056 0x3ac61d8b950fbe 0xc00585310882 0x5e2128479180e)) (q (w 0x271c3fe80870181 0x50c44986bf0d02 0x1eec3e380f90f12 0x18544f289d90f8a) (w 0x5c03c82c9007a 0xc22a800b08de 0xf628580af0882 0x1154435802110f9)))) (q (q (q (w 0x86086803d0882 0x1e040c385f3007d 0x84c05b89c704ba 0x1a74340899f0636) (w 0x1e243be82f70dde 0x21344ec861513ca 0x2bc0108d130592 0x11542378003005a)) (q (w 0xf4024803d0882 0x22e43e140218882 0x6bc164816f002e 0x29cc43840178882) (w 0x6bc00b8cd5007b 0x19c02080af0042 0x682002c0050882 0x2b7c34a8693130a))) (q (q (w 0x2dc25988e1152e 0x242a00bc4a509c2 0x1e00381150bda 0x2812010c08d01e9) (w 0xfdc491403f858e 0x72436540418562 0x3945eb831b0faa 0x23a437689d90c56)) (q (w 0x1a54349869b11a2 0xbcc32340498c2a 0x1a5400c889280b7 0x6605f80fb1822) (w 0x2302014c2c90051 0x3d44188023004a 0x2fc16480190052 0x12dc1cd86c70836))))) (q (q (q (q (w 0x50c031401994e6 0x167c39781eb0426 0x12b408b8a350466 0x2b32012c0610592) (w 0x23f407d897d0046 0x2614349872d04c6 0xb1c0a28ded1282 0xfc06b80d3016e)) (q (w 0x734130402389c2 0x3f4000824500e2 0x2a1c4d186a10d1a 0x12d416a8d611bd6) (w 0x3674154848d09ce 0x24bc4dd810910f2 0x1e1c34086a911d2 0x22244e587890efa))) (q (q (w 0xc441888510a2 0xc444584b505aa 0x23a000c0b7000a 0x60c13140298282) (w 0x1a74340830101f6 0x20c44be87390e5a 0x17605b8a010052 0x44c41d8c8310f9)) (q (w 0x47c1734063834a 0x2a7416c87a501b6 0x21d414b865d09c2 0x19e001847f1212) (w 0x316c39c85ef130d 0x168c05b80170a22 0x15a00bc4e10082 0x129419287650fb2)))) (q (q (q (w 0x33e4042879307f6 0x25f202bc5a31302 0x1a6349872d01d2 0x15c2d381670602) (w 0x36c16082d1002e 0x138416c805d0082 0x2dc41b8843108a 0x15e0338ad2802f)) (q (w 0xa5c02b81210c1d 0x141858063002e 0x5e05b80610006 0x21d443b884d0045) (w 0xc0d2811310f6 0xbc2011c01700c2 0x37406b88310dae 0x24bc59c8cdf150e))) (q (q (w 0x1bac37688cf0eca 0x87458c8a3d0dca 0x15e1638029016e 0x28d411980dd00b5) (w 0x3fc01f830300b7 0x15c43388ab09c2 0x5c16380230052 0x6000856d0002)) (q (w 0x1840d7818910e1 0x44c09b8870802f 0x1a0406588ac8047 0x74c38d85f30e92) (w 0x4b425d80c30642 0x8c36288710836 0x215441f801705aa 0xc44780b71122))))))) (q (q (q (q (q (q (w 0x35c06e81d8802f 0x6bc05a821d147a 0xc447889110aa 0x21fc05b8017058e) (w 0x8144384023800a 0xc34011862714ea 0x444a887f002e 0x4dc41d4001800a)) (q (w 0x8e09f8000802f 0x15e24086630299 0x1760a180a10add 0x44c02b80171079) (w 0xe2202bc2d5000a 0xd4c083849f0116 0x20dc24081e30096 0x2dc42280031086))) (q (q (w 0x18c02e884080c7 0x15c0a480031086 0x17611c883c80af 0x8e400b4063800a) (w 0xc2c02b806305aa 0x6da00bc0230002 0x304c43d40578902 0x19e02b800080c7)) (q (w 0x1c600287e110dd 0x1d6175849f0095 0xb5400280b71102 0x2dc03a4079865e) (w 0xcbc16a80031132 0x9143a68b0e80eb 0x234447c8bbf0be6 0x12a425e899f130a)))) (q (q (q (w 0x75417586e50dce 0xc3416a80b714c2 0x1e403a807b843a 0x19c01180170002) (w 0xc609887480eb 0x87403a807100f6 0x1c603380170046 0xfbc015867d03d1)) (q (w 0x252c1c981390022 0x41c28c8521098a 0x78c1a98cc70096 0x2f5c58340118902) (w 0x28cc25484bd0dce 0x2f3c07c89c702c2 0x1f34008889f0286 0x189c2408615169a))) (q (q (w 0x219c00188a705aa 0x222403180b71156 0x8c00b806700e2 0x222a000c001000a) (w 0x2a451e40118062 0xb444740178572 0x14089886e8047 0x400588808057)) (q (w 0xac01b800510de 0x21fa015c0050022 0x4437802b038a 0x29d4008402b800a) (w 0x20ea015c02b000a 0x42df81f50226 0xde3d98000805b 0x184000812b107d))))) (q (q (q (q (w 0x72c01680370056 0x6940f740378002 0x34c2a688e90eda 0x27c427080830e22) (w 0x210c30a843b1bde 0x197c3308097107e 0x18420d80bf006e 0xc002802d0012)) (q (w 0x182a016c02b0002 0x1e640304037834a 0xc543b380f48097 0x1362031c6e70d2a) (w 0xdc32c80050226 0x44c01140058002 0x15cc08140238006 0x288c37787950636))) (q (q (w 0x1d3433d845f0e4e 0x185401080bb015a 0xb244ee84b1017a 0x8627080c505e6) (w 0x19cc128801f0039 0x3740328015050e 0x213401080d301ae 0x314177811310ee)) (q (w 0x6942df8d1309c2 0x197c01180050056 0xb400080370cb2 0x16b41b085c4802b) (w 0x106c253801909de 0x22440898871007a 0xb4011801510aa 0x401b865f0cb2)))) (q (q (q (w 0x223a002c0050056 0x22a432f81430926 0x2c4b2859b1132 0x5600280010006) (w 0x197c0a18493107d 0x25942cd88411096 0x16fc0fa80050016 0xa402d40198002)) (q (w 0xb1c01f830301fe 0xac002801f89c2 0x330c42c40218032 0x8e66f800b0e3e) (w 0x25943c788d10295 0x138401180211796 0x16fc0fa802b000a 0x259400040218002))) (q (q (w 0x35c337803a8047 0xb2405b80f5097a 0x124147839b03ee 0xb616484e909de) (w 0x2e00581c51119 0x224c3938b930ce5 0xb44c68c0b01e2 0xac30a82c90052)) (q (w 0x1400c81470286 0x54000800b0a5a 0x8401181af0c2a 0xa60e28854802b) (w 0x2c014894f0029 0x640108023035e 0x20ea005c0050002 0x2c01c88370162)))))) (q (q (q (q (q (w 0x42df81f50056 0x21dc426801e802b 0x16fc2708015004a 0x2c01580050002) (w 0x7d40bb883e800b 0x5600280010b7e 0x2c000817710e1 0xd843274001800a)) (q (w 0x2002c4ef0b5a 0x600a802b0096 0x2e44582db1079 0x56441802710e9) (w 0x413d81590085 0x7e02089b08033 0x9e40f2818f0201 0x8600082830f66))) (q (q (w 0x3ba011c1270f81 0x8c02a40258002 0x220c4dc82ef05f2 0x6f2011c0010006) (w 0x2a240394027982e 0xa6000892911a2 0x42015c5a30279 0x410b402d80c2)) (q (w 0xee00082288073 0x32201ec001018d 0x4123403f8002 0x12e00081588093) (w 0x15202dc00104cd 0x413440558002 0x19e000826a80cb 0x702038c001031d)))) (q (q (q (w 0x413640738002 0x1e6000826e80eb 0x9ca03dc0010385 0x413a407f8002) (w 0x20e000827c8103 0x4ba042c00101b1 0x40df40878002 0x22e0008aac8113)) (q (w 0xaaa046c0010541 0x4159408f8002 0x25e00081e48123 0x9fa01ac0010069) (w 0x4116409d8002 0x17e000805e8143 0x112052c00103d9 0x406840458002))) (q (q (w 0x2c60008100815b 0x38a059c00102a1 0x40e740b58002 0x10e0008042816f) (w 0x74200dc0010035 0x40ca40bb8002 0x2fe0008152817b 0xa2000c0010361)) (q (w 0xa630a88d11806 0x280a060c1a50235 0x5c400740c3843a 0x124012887d00f6) (w 0x31605a81a5008a 0x31606280af0059 0x21bc0e5819110e1 0x314012887b015e))))) (q (q (q (q (w 0x3263328074818f 0x1b04334806f0665 0x83c3c183b9127a 0x21444ec83d909b6) (w 0x12b45088a0f08de 0x2d415c85331256 0x31c0d280b70152 0x1be0628615015e)) (q (w 0x2a40378ad710fd 0x31406380af016e 0x2b5c444406f834a 0x31c057806f0396) (w 0x69405b80a9018a 0x1cc0b8819a80df 0x21ec41d80c58346 0x2d40d28045004a))) (q (q (w 0x69406240c780de 0x20f4495883e818b 0x2a405a8045018a 0x31c03781a5016e) (w 0x72c037830b015e 0x31405f8848818b 0x1992037c0b500de 0x1d4007817100f6)) (q (w 0x69405a80450092 0x15c186806f0b7e 0x66451c80a4801f 0x20ec039819f02e2) (w 0x2dc05a8045004a 0x20f2022c00f034a 0x2bc02280bf026e 0x3e05a82b9001e)))) (q (q (q (w 0xc42022c0a116b5 0x16b453e892f1722 0x280c62286e90dda 0x1be17c8b6309ce) (w 0x2c442e883b70eb9 0x16444e876502d2 0x1b94375861b09e6 0xbe4501895f132a)) (q (w 0x88a02cc5a3043a 0x234439c8b990a0a 0x2e4434a869d1252 0x12b45fb8a930df6) (w 0x2f6c10d82130416 0x2d0c0be4073895a 0x27ec027407f80fe 0x1e5c3c884b10d3a))) (q (q (w 0x18545aa8871143e 0x13c430589430cbe 0x21dc43a886f10f6 0x284022800d004a) (w 0x1cc037404f85f2 0x220c305865f10fe 0x34237888910a2 0x13c01680a1001e)) (q (w 0x13c01688ed008a 0x334437404f808a 0x114006802510ea 0x87450186e511d2) (w 0x28a037c00f009e 0x1bc01689b912ba 0x11417c804f043a 0xae401d404f801e)))))))) (q (q (q (q (q (q (q (w 0x1fc032406f8152 0x12401280738512 0x1fe050800f001a 0xa415c80a900c5) (w 0x49c02580710102 0x197c43f84ad00fe 0x1f0405080110c16 0x124012886f1112)) (q (w 0x283a014c04f008a 0x138449584ad00de 0x184025c6150092 0x1be3b9817c80c7) (w 0x21c427084b501e5 0x1fc4a1865f01a6 0x9443d87bf0c16 0x2960508029009e))) (q (q (w 0x1f0c03f80d302e9 0x13c305865f00c6 0x2d601480a50142 0x2d40318afd1129) (w 0xa601480a50142 0x49c03880170101 0x1243e0807f01a6 0xa410e804f008a)) (q (w 0x21c200bc0a1001e 0x5c01482d915fa 0x2a4069800d10ea 0x39c070801d0102) (w 0x9402787bf00fe 0x5c04c80a10092 0x20ec04e886e802f 0x20f2014c017004a)))) (q (q (q (w 0x13e00b80a116b6 0x182c32f8063107d 0x9441d804f0142 0x240644063802e) (w 0x9400b883b009e 0x260508afd00c6 0x25443e401783ea 0x1efc438801906fe)) (q (w 0x34012887510de 0x13e00487b3002e 0x22a4054837f0055 0x6404081af1846) (w 0x12401280110086 0x2843d98017001a 0x34ba00cc04f0012 0x220c43f85a314de))) (q (q (w 0x64027800d008a 0x5e0508afd002e 0x1e0c4cf893d05c5 0x2a425d862d0efa) (w 0x2042d186150572 0x220c016888900e2 0x5c40c8029024e 0x58c05687b3001a)) (q (w 0x2840048097050a 0xdfc62d40178092 0x3458f887100a6 0x8426c86150f66) (w 0x2400b8455004a 0x2edc04182b9026e 0x25c043801708aa 0x28457e8009015a))))) (q (q (q (q (w 0x22540c98dee8033 0x34c3d9802510f6 0x2a400b84550042 0x64070801d0102) (w 0x2404b8087015a 0x1dfa014c0a10092 0x3443a88710586 0x136401480ad01a6)) (q (w 0x9422a80090042 0xae400b8137002e 0x64070801d00e2 0x2404b8087015a) (w 0x5c3318122802f 0x5f40fc80350032 0x3402480a1050a 0x2404b8087001e))) (q (q (w 0x244044801c8013 0xf401f801c801b 0xfc0598038801f 0x160c52d8668802f) (w 0x3a00cc4b5068a 0x49c032828902e6 0xc5a007c049002e 0x1a8407e807d05e6)) (q (w 0x83c08486c1083e 0x6405c81d70736 0x2db41fc800f10de 0x24bc2b980931852) (w 0x1bbc35488e9127a 0x1e243be87830f0e 0x185403b84b513b2 0x440518881110a)))) (q (q (q (w 0x16fc057883d10a2 0x5e2007c009034a 0x22144448017896a 0x214400880a31102) (w 0x24007866503fa 0x3c057887e801f 0x3c0578030801f 0x662bc8b56801f)) (q (w 0x42007c1f5001d 0x22040518851002e 0x21fc0078009110a 0x40ce400f815e) (w 0x3a000c4730092 0xbbc0dd400f810a 0x114007887e802f 0x860c8800f8012))) (q (q (w 0x8ca014c3b500a1 0x138410982cb01fe 0x24bc11880288057 0x1bb40b288e914fa) (w 0x2a4c55086e50dd2 0xac2708303181a 0x57431f805e8053 0x12403380790076)) (q (w 0xc6004808d0142 0x1154016894300e9 0xd600780250322 0x20ec42580a10095) (w 0x9401a88490116 0x23201ac1f5001e 0x2c201cc6650242 0xc44ca803f05de)))))) (q (q (q (q (q (w 0x242df8841043a 0xc940c68976807b 0xbdc17984e10056 0xc242eb899507f6) (w 0x1a2015c4e1043a 0x28401889410152 0x1c19a802b108a 0x11542d18041007a)) (q (w 0x2a3c56f402b89c2 0x2c417780290632 0x8740188303007e 0xac42188a310ba) (w 0x16fc00184e108aa 0x3c01c811308fe 0x812014c0350b7e 0xd42df80290c4e))) (q (q (w 0x9e03d80268053 0x9c0b881ad0065 0x14441c6849f199a 0xd7c3d2872d00d6) (w 0x1c2cc894107ea 0x13840d2801b02da 0x2c7c43b883b09b2 0x6ac43985bf0006)) (q (w 0x3c22a8035005a 0x7a00dc0090052 0x21340d5801b0142 0x1154016883b10ee) (w 0xa401a800f09c2 0x189c33280368037 0x7e01a85bf0036 0x8442081191085)))) (q (q (q (w 0x1384001801b003e 0x6e0048035001e 0xc8c02d81db008d 0x21c18f831d03c2) (w 0x127c6c5808f003a 0x14542888baf07ea 0x18341af872d14ae 0x48445480071282)) (q (w 0xa5c00184e11142 0x3c14b81310012 0x2952003c01b006a 0x2427088991282) (w 0x185400182970032 0xd400784e1000e 0x26ac26c40078036 0x1c00d800f08aa))) (q (q (w 0x21cc0bd88988037 0x185400180190012 0x138401a80070036 0x379445e4007801e) (w 0x15414482ef02c6 0x267c050804901a6 0x1c54033401991d2 0x231c3e180a10176)) (q (w 0x18420d8615107e 0x1c007802510e2 0x14b400c81748037 0x3c012887100c2) (w 0x1c4468003111e 0x1b436440198012 0x2a845de81f71bce 0x1b94349871117ae))))) (q (q (q (q (w 0x1400d80f90032 0x106c4488855107e 0x21c40308615111a 0xc447800f004a) (w 0x259c0fa8009000e 0x21c4030841b0c2a 0x3c003888d004a 0x1e0bb80058012)) (q (w 0x2222007c009113e 0x26c43d4019921a 0x302c24f84bb09ae 0x77c30a82cf13ea) (w 0x21243e682f90032 0x1c44480050ab2 0x106438a887a8033 0x1dec1e180eb00ca))) (q (q (w 0x212406081a503be 0x6444480050ab2 0x3ac039401b800e 0x6c02480a10786) (w 0x222400280030032 0x2ac54b4019800e 0x13a42c186e90faa 0x290c4f2831509de)) (q (w 0x3c30a80191816 0x1a24002400f859e 0xa14037800c8037 0x2840248003010e) (w 0x34177800e801b 0x77c18688ab10ce 0x44c00380050036 0x21ea007c0070616)))) (q (q (q (w 0x64003800f0132 0x77a003c0070616 0x3e00284770992 0x226402c80bd0f89) (w 0x1423b800310b2 0x1c23780af043a 0x5fc1d140198012 0x21d446887651462)) (q (w 0x26b437386eb10ba 0x15e402682f90186 0x1efa00dc007043a 0x57c06583dd1bce) (w 0x71c08c8339017a 0x1423b852d075a 0x6c10e8579009a 0x6430a800701f2))) (q (q (w 0x2bc05080130002 0x7e001800f08de 0x6c00f83a90029 0x400c857901f2) (w 0x28423780af0026 0x142c001800f0c2a 0x44000c007000a 0xafc166809e801f)) (q (w 0xa141778a43135a 0x14b40e38b3102c6 0x18542bc80a30b46 0x220400381a5001e) (w 0x240248001110a 0xbfc15c80708023 0x87400780a30046 0x1c00088810022))))))) (q (q (q (q (w 0x24340d740018012 0x4002850b0016 0x242ac88408017 0xae4038801c801f) (w 0x6d426b8b9d18ae 0x4c01785a30232 0x15e428580a70142 0x1c0028001001e)) (q (w 0x140058559015e 0x6000800500ba 0x142858d41035d 0x15c002400b8142) (w 0x743b98070801f 0x5f43b187c501c2 0x154043828502c6 0xc02489b905de))) (q (q (w 0x257418686270142 0x40078007043a 0x290a008c0090016 0x189c0068b5105de) (w 0x15e4186800f0c2a 0x1c00180111132 0x21d2006c0090016 0x4444c800d023a)) (q (w 0x3c00380030002 0x8e4002400d8012 0x4ec00b80b0800b 0xae402d80710076) (w 0x16fc2d181b5173a 0x284024800108aa 0x144208579001e 0x240058007001a)))) (w 0xc00680051086 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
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
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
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
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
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
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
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
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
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
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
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
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h12 h14 h16 h27 h28 h36 h44 h52 h58 h59 h63 h64 h91 h100 h116 h122 h123 h124 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u78 := (R u14 Z671 14)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2696165 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4013,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1168 85),(R Z2034 u36 36),(R u121 Z2943 121)⟩,⟨⟨Z400,Z4125,Z400,Z400⟩,(R u91 Z1375 91),(R u124 (R u100 Z2266 100) 124),Z3339⟩,⟨Z660,(R u91 Z1584 91),Z2421,Z3661⟩,⟨Z990,(R u100 Z1849 100),Z2768,Z3875⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4036,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1202,(R u57 Z2076 57),(R u121 Z3138 121)⟩,⟨⟨(R u65 Z446 65),Z4146,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1447,Z2330,Z3449⟩,⟨Z812,Z1641,Z2477,Z3719⟩,⟨(R Z1040 u116 116),(R u101 Z1891 101),Z2806,Z3903⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4071,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1235,(R (R Z2143 u44 44) u58 58),(R Z3205 u122 122)⟩,⟨(R u14 Z476 14),(R u14 Z1506 14),Z2358,Z3517⟩,⟨Z897,(R u101 (R u65 Z1704 65) 101),Z2573,Z3780⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u37 Z1913 37),Z2862,Z3971⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4092,(R Z164 u36 36),(R Z164 u36 36)⟩,(R Z1313 u58 58),Z2205,(R u124 Z3308 124)⟩,⟨(R u91 Z550 91),Z1539,(R u63 Z2388 63),Z3610⟩,⟨Z934,Z1782,(R (R Z2645 u116 116) u123 123),Z3827⟩,⟨(R u85 Z1111 85),(R u37 Z1971 37),(R Z2906 u116 116),Z3992⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4020,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1182,(R u100 Z2048 100),(R u124 (R (R (R Z3099 u116 116) u122 122) u123 123) 124)⟩,⟨⟨Z404,Z4129,Z404,Z404⟩,(R (R u91 Z1391 91) u123 123),(R u37 Z2284 37),Z3359⟩,⟨(R (R u14 Z694 14) u16 16),(R u91 Z1596 91),(R Z2433 u127 127),Z3670⟩,⟨(R Z1010 u28 28),(R (R u100 Z1865 100) u116 116),Z2777,Z3879⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4041,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1215,(R u121 Z2100 121),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z459,Z4152,Z459,Z459⟩,(R u21 Z1461 21),(R u14 Z2339 14),Z3458⟩,⟨(R (R Z829 u76 76) u78 78),Z1654,Z2486,Z3752⟩,⟨(R u21 Z1052 21),(R u101 Z1896 101),(R u63 Z2814 63),Z3909⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4075,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u121 (R u91 Z1265 91) 121),Z2156,(R Z3210 u122 122)⟩,⟨Z505,Z1513,Z2369,Z3524⟩,⟨Z903,(R Z1734 u36 36),(R (R Z2593 u116 116) u122 122),Z3786⟩,⟨(R u21 Z1080 21),(R u101 Z1935 101),(R (R Z2880 u52 52) u64 64),Z3975⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4096,(R u100 Z183 100),(R u100 Z183 100)⟩,Z1320,(R Z2220 u123 123),Z3318⟩,⟨Z556,(R Z1549 u78 78),(R u63 Z2394 63),Z3616⟩,⟨Z946,(R u100 Z1796 100),(R u37 (R u21 Z2716 21) 37),Z3831⟩,⟨(R u21 Z1130 21),(R u101 Z1987 101),(R Z2911 u116 116),Z3998⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4025,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1191,(R u100 Z2055 100),(R u124 (R (R Z3104 u116 116) u122 122) 124)⟩,⟨⟨(R u1 Z417 1),Z4135,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u91 Z1422 91),(R u101 Z2307 101),Z3427⟩,⟨(R Z748 u16 16),(R (R Z1627 u16 16) u28 28),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3707⟩,⟨(R (R Z1015 u28 28) u52 52),(R (R u100 Z1869 100) u116 116),Z2792,Z3883⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4045,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1222,Z2112,(R Z3183 u58 58)⟩,⟨⟨(R u14 Z465 14),Z4159,(R u14 Z465 14),(R u14 Z465 14)⟩,(R u85 Z1488 85),Z2343,Z3501⟩,⟨(R u21 (R u1 Z849 1) 21),Z1659,Z2537,Z3760⟩,⟨(R u85 Z1061 85),Z1905,Z2829,Z3916⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4083,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u121 (R u91 Z1277 91) 121),(R Z2167 u122 122),(R (R u63 (R Z3232 u59 59) 63) u64 64)⟩,⟨(R (R Z511 u76 76) u78 78),(R u14 Z1517 14),(R Z2379 u78 78),Z3559⟩,⟨Z923,(R u100 Z1751 100),(R (R Z2616 u52 52) u59 59),Z3792⟩,⟨(R u21 Z1086 21),(R u101 Z1941 101),(R (R Z2884 u52 52) u64 64),Z3981⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4115,(R Z270 u5 5),(R Z270 u5 5)⟩,(R Z1336 u122 122),(R u100 Z2251 100),Z3323⟩,⟨(R u12 Z567 12),Z1556,(R u63 Z2401 63),Z3620⟩,⟨(R u91 Z967 91),(R u100 Z1800 100),(R u101 (R u85 Z2742 85) 101),Z3837⟩,⟨(R u21 Z1141 21),(R u101 Z1998 101),(R u57 Z2926 57),Z4002⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4029,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1197,Z2064,(R u57 Z3112 57)⟩,⟨⟨(R u65 Z437 65),Z4141,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u124 (R u91 Z1429 91) 124),(R u101 Z2320 101),Z3436⟩,⟨Z772,(R (R (R Z1631 u16 16) u28 28) u64 64),Z2464,Z3713⟩,⟨Z1036,(R u37 Z1879 37),Z2797,Z3898⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4066,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1228,(R (R Z2138 u44 44) u58 58),Z3188⟩,⟨(R u14 (R u12 Z472 12) 14),Z1500,(R u14 Z2347 14),Z3510⟩,⟨(R u85 (R u65 Z875 65) 85),(R u37 (R u1 Z1678 1) 37),(R (R Z2562 u52 52) u58 58),Z3764⟩,⟨(R u85 Z1066 85),(R u37 Z1909 37),(R Z2853 u127 127),Z3966⟩⟩,⟨⟨⟨(R u12 Z146 12),Z4087,(R u12 Z146 12),(R u12 Z146 12)⟩,(R Z1309 u28 28),(R (R Z2191 u44 44) u59 59),(R u124 Z3301 124)⟩,⟨(R u12 Z517 12),Z1527,Z2383,Z3568⟩,⟨Z929,Z1755,Z2639,Z3820⟩,⟨(R u85 Z1107 85),(R u37 Z1960 37),Z2893,Z3987⟩⟩,⟨⟨⟨(R Z349 u69 69),Z4119,(R Z349 u69 69),(R Z349 u69 69)⟩,(R Z1340 u122 122),(R u124 (R u100 Z2257 100) 124),Z3331⟩,⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),(R u63 Z1563 63),Z2412,Z3644⟩,⟨(R u91 Z980 91),Z1817,Z2764,Z3866⟩,⟨(R u85 Z1156 85),Z2020,(R u121 Z2939 121),Z4007⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4014,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u85 Z1169 85),(R u100 Z2042 100),(R u121 Z2944 121)⟩,⟨⟨Z401,Z4126,Z401,Z401⟩,(R u91 Z1384 91),Z2276,Z3340⟩,⟨(R u14 Z678 14),(R u91 Z1585 91),Z2426,Z3663⟩,⟨Z992,(R u100 Z1851 100),Z2770,Z3876⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4037,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1205,(R u57 Z2080 57),(R u121 Z3150 121)⟩,⟨⟨(R u65 Z447 65),Z4148,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u21 Z1449 21),Z2332,Z3452⟩,⟨Z813,Z1642,Z2482,Z3721⟩,⟨(R u21 Z1044 21),(R u101 Z1892 101),(R u63 Z2811 63),Z3905⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4072,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u57 Z1242 57),Z2147,(R Z3206 u122 122)⟩,⟨(R u14 Z478 14),Z1507,Z2361,Z3519⟩,⟨Z898,Z1712,(R (R Z2588 u116 116) u122 122),Z3782⟩,⟨Z1076,(R u37 Z1915 37),Z2863,Z3972⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4093,(R u100 Z174 100),(R u100 Z174 100)⟩,(R (R Z1314 u28 28) u58 58),Z2214,(R u124 Z3309 124)⟩,⟨Z551,Z1544,Z2389,Z3613⟩,⟨Z936,Z1785,(R Z2646 u123 123),Z3828⟩,⟨(R u85 Z1112 85),(R u37 Z1972 37),(R Z2907 u116 116),Z3995⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4021,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1187,(R u100 Z2049 100),(R u124 (R (R (R Z3100 u116 116) u122 122) u123 123) 124)⟩,⟨⟨Z405,Z4131,Z405,Z405⟩,(R (R u91 Z1392 91) u123 123),(R u37 Z2285 37),Z3378⟩,⟨(R (R u14 Z697 14) u16 16),(R Z1603 u127 127),Z2435,Z3689⟩,⟨(R (R Z1011 u28 28) u52 52),(R u100 Z1866 100),Z2778,Z3880⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4042,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1216,(R u121 Z2102 121),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R u14 (R u12 Z460 12) 14),Z4154,(R u14 (R u12 Z460 12) 14),(R u14 (R u12 Z460 12) 14)⟩,(R u85 Z1475 85),Z2340,Z3460⟩,⟨(R u21 (R u1 Z836 1) 21),Z1655,Z2488,Z3756⟩,⟨(R u21 Z1057 21),(R u101 Z1898 101),(R u63 Z2815 63),Z3912⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4077,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u121 Z1268 121),Z2161,(R u63 Z3226 63)⟩,⟨(R (R Z506 u76 76) u78 78),(R u14 Z1514 14),Z2372,Z3525⟩,⟨Z920,(R Z1735 u36 36),Z2594,Z3787⟩,⟨(R u21 Z1081 21),(R u101 Z1936 101),(R (R Z2881 u52 52) u64 64),Z3976⟩⟩,⟨⟨⟨(R u100 Z186 100),Z4099,(R u100 Z186 100),(R u100 Z186 100)⟩,Z1325,(R Z2221 u123 123),Z3319⟩,⟨(R u91 Z557 91),(R Z1550 u78 78),Z2395,Z3617⟩,⟨(R Z957 u27 27),(R u100 Z1797 100),(R u37 (R u21 Z2719 21) 37),Z3832⟩,⟨(R u21 Z1131 21),(R u101 Z1995 101),(R u57 Z2923 57),Z3999⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4026,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1193,(R u100 Z2056 100),Z3105⟩,⟨⟨(R u1 Z421 1),Z4136,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u124 (R u91 Z1424 91) 124),(R u101 Z2310 101),Z3432⟩,⟨(R Z749 u16 16),(R (R Z1628 u28 28) u64 64),(R (R Z2459 u16 16) u64 64),Z3708⟩,⟨Z1016,(R (R u100 Z1870 100) u116 116),Z2793,Z3884⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4046,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1225,Z2117,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z469,Z4163,Z469,Z469⟩,(R u85 Z1490 85),(R u14 Z2344 14),Z3505⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 (R u1 Z1666 1) 37),Z2541,Z3761⟩,⟨(R u85 Z1062 85),(R u37 Z1906 37),Z2838,Z3962⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4084,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1288,(R Z2169 u122 122),(R (R u63 (R Z3233 u59 59) 63) u64 64)⟩,⟨Z512,Z1518,(R Z2380 u78 78),Z3563⟩,⟨Z924,(R u100 Z1752 100),(R (R Z2618 u52 52) u59 59),Z3810⟩,⟨(R u85 Z1103 85),Z1957,(R (R Z2885 u52 52) u64 64),Z3982⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u78 78),Z4116,(R (R Z295 u69 69) u78 78),(R (R Z295 u69 69) u78 78)⟩,(R Z1337 u122 122),(R u124 Z2252 124),Z3325⟩,⟨(R (R (R u12 Z586 12) u16 16) u28 28),(R u63 Z1557 63),(R u63 Z2402 63),Z3632⟩,⟨(R u91 Z970 91),(R u100 Z1801 100),(R u101 (R u85 Z2745 85) 101),Z3840⟩,⟨(R u21 Z1143 21),(R u101 Z2000 101),(R u57 Z2927 57),Z4003⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4030,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1199,(R u57 Z2067 57),(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨(R u65 Z440 65),Z4142,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u124 Z1433 124),(R u101 Z2322 101),Z3437⟩,⟨Z773,(R (R (R Z1632 u16 16) u28 28) u64 64),Z2469,Z3715⟩,⟨(R Z1037 u116 116),(R u37 (R Z1888 u5 5) 37),Z2799,Z3899⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4068,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1229,(R (R Z2140 u44 44) u58 58),Z3198⟩,⟨(R u12 Z473 12),Z1501,(R u14 Z2348 14),Z3512⟩,⟨Z883,(R u101 (R u65 Z1692 65) 101),(R (R Z2563 u52 52) u58 58),Z3775⟩,⟨(R u85 Z1068 85),(R u37 Z1910 37),(R Z2856 u127 127),Z3967⟩⟩,⟨⟨⟨(R u12 Z149 12),Z4088,(R u12 Z149 12),(R u12 Z149 12)⟩,(R (R Z1310 u28 28) u58 58),(R (R Z2193 u44 44) u59 59),(R u124 Z3302 124)⟩,⟨(R u12 Z519 12),Z1530,(R u63 Z2385 63),Z3569⟩,⟨Z930,Z1758,(R (R Z2641 u116 116) u123 123),Z3823⟩,⟨(R u85 Z1108 85),(R u37 Z1961 37),Z2894,Z3988⟩⟩,⟨⟨⟨(R Z352 u69 69),Z4120,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u91 Z1369 91),(R u100 Z2260 100),Z3333⟩,⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),(R Z1574 u27 27),Z2413,Z3645⟩,⟨(R u91 Z982 91),(R u100 Z1845 100),Z2765,Z3868⟩,⟨(R u85 Z1157 85),Z2025,(R u121 Z2940 121),Z4008⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4017,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1170 85),(R u100 Z2043 100),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z402,Z4127,Z402,Z402⟩,(R (R u91 Z1389 91) u123 123),(R u37 Z2278 37),Z3341⟩,⟨(R u14 Z690 14),Z1587,(R Z2431 u127 127),Z3665⟩,⟨Z995,(R u100 Z1853 100),Z2771,Z3877⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4039,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1213,(R u121 Z2093 121),(R Z3155 u127 127)⟩,⟨⟨(R u65 Z450 65),Z4149,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u21 Z1455 21),(R u14 Z2333 14),Z3454⟩,⟨(R (R Z824 u76 76) u78 78),Z1643,Z2483,Z3722⟩,⟨(R u21 Z1045 21),(R u101 Z1894 101),Z2812,Z3907⟩⟩,⟨⟨⟨Z113,Z4073,Z113,Z113⟩,(R u57 Z1245 57),Z2148,(R Z3207 u122 122)⟩,⟨Z479,Z1511,Z2366,Z3521⟩,⟨Z899,Z1729,(R (R Z2589 u116 116) u122 122),Z3783⟩,⟨(R u21 Z1077 21),(R u101 Z1933 101),Z2869,Z3973⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4094,(R u100 Z177 100),(R u100 Z177 100)⟩,Z1316,(R Z2217 u123 123),(R Z3314 u127 127)⟩,⟨(R u91 Z554 91),(R Z1547 u78 78),(R u63 Z2390 63),Z3614⟩,⟨Z942,(R Z1787 u36 36),Z2700,Z3829⟩,⟨Z1128,(R u101 Z1985 101),(R Z2908 u116 116),Z3996⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4023,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1189,(R u100 Z2050 100),(R u124 (R (R Z3101 u122 122) u123 123) 124)⟩,⟨⟨Z406,Z4133,Z406,Z406⟩,(R (R u91 Z1393 91) u123 123),(R u37 Z2291 37),Z3380⟩,⟨Z724,Z1606,Z2437,Z3694⟩,⟨(R (R Z1013 u28 28) u52 52),(R (R u100 Z1867 100) u116 116),Z2790,Z3881⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4043,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1219,(R u121 Z2106 121),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R u12 Z462 12),Z4155,(R u12 Z462 12),(R u12 Z462 12)⟩,(R u85 Z1481 85),Z2341,Z3467⟩,⟨(R u21 (R u1 Z842 1) 21),Z1657,(R u57 Z2490 57),Z3758⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1901 101),(R u63 Z2823 63),Z3913⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4081,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u121 Z1271 121),(R Z2164 u122 122),(R u63 Z3227 63)⟩,⟨(R (R Z507 u76 76) u78 78),Z1515,(R Z2377 u78 78),Z3543⟩,⟨Z921,(R u100 Z1749 100),Z2606,Z3789⟩,⟨(R u21 Z1082 21),(R u101 Z1937 101),(R Z2882 u52 52),Z3977⟩⟩,⟨⟨⟨(R Z188 u76 76),Z4100,(R Z188 u76 76),(R Z188 u76 76)⟩,Z1326,(R Z2222 u123 123),Z3321⟩,⟨(R u91 Z558 91),(R Z1552 u78 78),(R u63 Z2398 63),Z3618⟩,⟨(R Z960 u27 27),(R u100 Z1798 100),(R u37 (R u21 Z2720 21) 37),Z3833⟩,⟨(R u21 Z1133 21),(R u101 Z1996 101),(R u57 Z2924 57),Z4000⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4027,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1195,Z2057,(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨(R u1 Z423 1),Z4137,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u91 Z1425 91),(R u101 Z2311 101),Z3433⟩,⟨Z756,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3710⟩,⟨Z1017,(R u37 Z1873 37),Z2794,Z3885⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4048,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1226,Z2122,Z3186⟩,⟨(R u14 (R u12 Z470 12) 14),(R u85 Z1493 85),(R u14 Z2345 14),Z3508⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 (R u1 Z1672 1) 37),Z2551,Z3762⟩,⟨(R u85 Z1064 85),(R u37 Z1907 37),Z2839,Z3963⟩⟩,⟨⟨⟨Z139,Z4085,Z139,Z139⟩,Z1293,Z2170,(R (R u63 (R Z3234 u59 59) 63) u64 64)⟩,⟨(R u12 Z513 12),(R u14 Z1519 14),(R Z2381 u78 78),Z3564⟩,⟨Z925,(R u100 Z1753 100),(R (R Z2619 u52 52) u59 59),Z3816⟩,⟨(R u85 Z1104 85),Z1958,Z2887,Z3983⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u78 78),Z4117,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,(R Z1338 u122 122),(R u100 Z2254 100),Z3327⟩,⟨(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),Z1561,Z2404,Z3635⟩,⟨(R u91 Z971 91),Z1808,(R u101 (R u85 Z2746 85) 101),Z3854⟩,⟨(R u21 Z1144 21),Z2011,(R u57 Z2928 57),Z4004⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4032,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1200,(R u57 Z2070 57),(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨(R u65 Z441 65),Z4143,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u124 Z1435 124),Z2325,Z3439⟩,⟨Z776,Z1636,Z2472,Z3716⟩,⟨(R Z1038 u116 116),(R u101 Z1889 101),Z2802,Z3900⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4069,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1230,(R (R Z2141 u44 44) u58 58),Z3199⟩,⟨(R u12 Z474 12),(R u14 Z1503 14),(R u14 Z2349 14),Z3514⟩,⟨Z894,(R u101 (R u65 Z1698 65) 101),(R (R Z2565 u52 52) u58 58),Z3776⟩,⟨(R u85 Z1069 85),(R u37 Z1911 37),(R Z2858 u127 127),Z3968⟩⟩,⟨⟨⟨(R u12 Z155 12),Z4089,(R u12 Z155 12),(R u12 Z155 12)⟩,(R (R Z1311 u28 28) u58 58),(R (R Z2194 u44 44) u59 59),(R u124 Z3303 124)⟩,⟨(R u12 Z521 12),Z1533,Z2386,Z3570⟩,⟨Z932,Z1763,(R (R Z2642 u116 116) u123 123),Z3825⟩,⟨(R u85 Z1109 85),(R u37 Z1969 37),Z2899,Z3989⟩⟩,⟨⟨⟨Z369,Z4122,Z369,Z369⟩,(R u91 Z1372 91),(R u124 Z2261 124),Z3335⟩,⟨(R Z644 u5 5),(R u91 Z1580 91),Z2415,Z3649⟩,⟨Z985,(R u100 Z1846 100),Z2766,Z3873⟩,⟨(R u85 Z1159 85),Z2026,(R u121 Z2941 121),Z4009⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4019,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u85 Z1171 85),(R u100 Z2044 100),(R u124 Z3097 124)⟩,⟨⟨Z403,Z4128,Z403,Z403⟩,(R (R u91 Z1390 91) u123 123),(R u37 Z2281 37),Z3351⟩,⟨(R (R u14 Z692 14) u16 16),(R u91 Z1591 91),(R Z2432 u127 127),Z3668⟩,⟨Z1001,(R u100 Z1855 100),Z2776,Z3878⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4040,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1214,(R u121 Z2096 121),Z3158⟩,⟨⟨Z455,Z4150,Z455,Z455⟩,(R u21 Z1458 21),Z2335,Z3456⟩,⟨(R (R Z826 u76 76) u78 78),Z1650,Z2484,Z3724⟩,⟨(R u21 Z1046 21),(R u101 Z1895 101),Z2813,Z3908⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4074,(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z1256 u27 27),Z2154,(R Z3209 u122 122)⟩,⟨Z495,(R u14 Z1512 14),Z2367,Z3522⟩,⟨Z901,Z1732,(R (R Z2591 u116 116) u122 122),Z3784⟩,⟨(R u21 Z1078 21),(R u101 Z1934 101),Z2875,Z3974⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4095,(R u100 Z180 100),(R u100 Z180 100)⟩,Z1319,(R Z2219 u123 123),Z3317⟩,⟨(R u91 Z555 91),Z1548,(R u63 Z2392 63),Z3615⟩,⟨Z943,(R Z1788 u36 36),(R u37 (R u21 Z2710 21) 37),Z3830⟩,⟨Z1129,(R u101 Z1986 101),(R Z2910 u116 116),Z3997⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4024,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1190,(R u100 Z2054 100),(R u124 (R (R (R Z3102 u116 116) u122 122) u123 123) 124)⟩,⟨⟨(R u1 Z408 1),Z4134,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u91 Z1421 91),(R u101 Z2304 101),Z3424⟩,⟨(R Z747 u16 16),Z1608,(R (R Z2456 u44 44) u64 64),Z3696⟩,⟨(R (R Z1014 u28 28) u52 52),(R (R u100 Z1868 100) u116 116),Z2791,Z3882⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4044,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1221,(R u121 Z2109 121),(R Z3182 u64 64)⟩,⟨⟨(R u12 Z463 12),Z4158,(R u12 Z463 12),(R u12 Z463 12)⟩,(R u85 Z1482 85),(R u14 Z2342 14),Z3500⟩,⟨(R u21 (R u1 Z847 1) 21),Z1658,(R u121 Z2516 121),Z3759⟩,⟨(R u85 Z1060 85),(R u101 (R Z1904 u69 69) 101),(R u63 Z2824 63),Z3914⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4082,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u121 (R u91 Z1274 91) 121),(R Z2166 u122 122),(R u63 Z3231 63)⟩,⟨(R (R Z508 u76 76) u78 78),(R u14 Z1516 14),(R Z2378 u78 78),Z3546⟩,⟨Z922,(R u100 Z1750 100),(R (R Z2615 u52 52) u59 59),Z3791⟩,⟨(R u21 Z1085 21),(R u101 Z1939 101),(R Z2883 u64 64),Z3979⟩⟩,⟨⟨⟨(R u14 Z258 14),Z4114,(R u14 Z258 14),(R u14 Z258 14)⟩,Z1328,Z2250,Z3322⟩,⟨(R Z560 u76 76),Z1553,(R u63 Z2399 63),Z3619⟩,⟨(R Z962 u27 27),(R u100 Z1799 100),(R u101 (R u85 Z2736 85) 101),Z3835⟩,⟨(R u21 Z1140 21),(R u101 Z1997 101),(R u57 Z2925 57),Z4001⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4028,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1196,Z2061,(R u57 Z3111 57)⟩,⟨⟨(R u65 Z434 65),Z4139,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u124 (R u91 Z1427 91) 124),(R u101 Z2316 101),Z3434⟩,⟨Z767,(R (R Z1630 u16 16) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3712⟩,⟨Z1029,(R u37 Z1875 37),Z2796,Z3886⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4065,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1227,Z2135,Z3187⟩,⟨(R u14 (R u12 Z471 12) 14),Z1496,Z2346,Z3509⟩,⟨(R u85 (R u65 Z873 65) 85),(R u37 (R u1 Z1677 1) 37),Z2560,Z3763⟩,⟨(R u85 Z1065 85),(R u37 Z1908 37),Z2851,Z3964⟩⟩,⟨⟨⟨Z141,Z4086,Z141,Z141⟩,Z1294,Z2188,(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨(R u12 Z516 12),(R u14 Z1520 14),Z2382,Z3566⟩,⟨Z927,(R u100 Z1754 100),Z2636,Z3817⟩,⟨(R u85 Z1106 85),(R u37 Z1959 37),Z2888,Z3984⟩⟩,⟨⟨⟨Z331,Z4118,Z331,Z331⟩,(R Z1339 u122 122),(R u124 Z2255 124),Z3328⟩,⟨(R (R (R u12 Z589 12) u28 28) u44 44),(R u63 Z1562 63),Z2409,Z3639⟩,⟨Z972,Z1811,Z2753,Z3861⟩,⟨Z1154,Z2019,(R (R (R u57 Z2929 57) u58 58) u59 59),Z4005⟩⟩⟩,⟨⟨⟨⟨Z35,Z4035,Z35,Z35⟩,Z1201,(R u57 Z2074 57),(R u121 Z3137 121)⟩,⟨⟨(R u65 Z443 65),Z4144,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u124 Z1438 124),Z2329,Z3447⟩,⟨Z811,Z1637,Z2475,Z3718⟩,⟨(R Z1039 u116 116),(R u101 Z1890 101),Z2803,Z3901⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4070,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1232,(R Z2142 u58 58),Z3200⟩,⟨(R u12 Z475 12),Z1504,Z2356,Z3515⟩,⟨Z896,(R u101 (R u65 Z1703 65) 101),(R (R Z2567 u52 52) u58 58),Z3778⟩,⟨(R u85 Z1073 85),(R u37 Z1912 37),Z2859,Z3970⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4090,(R u12 Z158 12),(R u12 Z158 12)⟩,(R (R Z1312 u28 28) u58 58),(R (R Z2195 u44 44) u59 59),(R u124 Z3307 124)⟩,⟨(R Z538 u27 27),Z1537,Z2387,Z3608⟩,⟨Z933,Z1765,(R (R Z2644 u116 116) u123 123),Z3826⟩,⟨(R u85 Z1110 85),(R u37 Z1970 37),Z2905,Z3991⟩⟩,⟨⟨⟨Z396,Z4124,Z396,Z396⟩,(R u91 Z1373 91),(R u124 (R u100 Z2263 100) 124),Z3337⟩,⟨Z656,Z1582,Z2417,Z3651⟩,⟨Z989,(R u100 Z1848 100),Z2767,Z3874⟩,⟨(R u85 Z1166 85),Z2031,(R u121 Z2942 121),Z4010⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
