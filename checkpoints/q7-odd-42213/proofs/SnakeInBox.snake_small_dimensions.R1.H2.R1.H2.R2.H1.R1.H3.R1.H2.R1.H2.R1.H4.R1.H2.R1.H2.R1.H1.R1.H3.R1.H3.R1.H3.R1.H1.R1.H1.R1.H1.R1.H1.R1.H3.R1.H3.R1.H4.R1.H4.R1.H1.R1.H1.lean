import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H4_R1_H1_R1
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
private def s2722931 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15772418144) (lf 57349) (lf 57349)) (lf 1044931881915957384) (lf 5436465223) (lf 563017030879117372)) (node (lf 756688309476966532) (lf 106114751766673) (lf 1810525) (lf 3227943)) (node (lf 10256632912558071889926) (lf 35738221977645) (lf 1062977070777794724) (lf 15771762704)) (node (lf 15100813457) (lf 1614019) (lf 9372022478413690945710) (lf 105565196386356))) (node (node (node (lf 873787397950718084) (lf 16644923512) (lf 873787397950718084) (lf 873787397950718084)) (lf 4094042157) (lf 6510223439) (lf 141304359002361)) (node (lf 927837190414786694) (lf 12550856883) (lf 1810637) (lf 3277119)) (node (lf 17593863946248) (lf 139101174472877) (lf 66527500755045) (lf 10201423896)) (node (lf 1368227) (lf 6912925767) (lf 1007699) (lf 123157516910646))) (node (node (lf 13221798021) (lf 3288719399) (lf 5839151123) (lf 17249018081)) (node (lf 12013723795) (lf 1499191) (lf 53332690051153) (lf 3195229)) (node (lf 10805797013) (lf 12953575607) (lf 909419) (lf 1597603)) (node (lf 125906229502117) (lf 57179973910536) (lf 1126035161941164210) (lf 136352327729216))) (node (node (lf 13356032135) (lf 16040583343) (lf 47834259308566) (lf 3326221)) (node (lf 1253525) (lf 4228358203) (lf 15504023779) (lf 3252619)) (node (lf 999903581619568782) (lf 35738289143840) (lf 16980484301) (lf 2080931)) (node (lf 100617059360903) (lf 5436448837) (lf 8389615707) (lf 16644595832)))) (node (node (node (node (lf 548871) (lf 126459138850916) (lf 548871) (lf 548871)) (lf 385059) (lf 7449862223) (lf 139104127525053)) (node (lf 11611021453) (lf 12953460905) (lf 1567320846287716428) (lf 3195179)) (node (lf 10268893319) (lf 11658630518499585720364) (lf 495453140528414758) (lf 10200834072)) (node (lf 15100813465) (lf 1613893) (lf 17248936145) (lf 123157382692916))) (node (node (node (lf 4630585349) (lf 2081003) (lf 4630585349) (lf 4630585349)) (lf 7315365933) (lf 6510223377) (lf 17249067257)) (node (lf 7674566190327676371080) (lf 32988906012708) (lf 53332690034775) (lf 3227973)) (node (lf 720660063086346376) (lf 16980091061) (lf 15638257893) (lf 17046896664)) (node (lf 29140078338053) (lf 56630687883271) (lf 679987) (lf 15772074038))) (node (node (lf 2617319431) (lf 3154436111) (lf 14832836819) (lf 3162371)) (node (lf 29138736029715) (lf 34088551858214) (lf 53332622934096) (lf 3318163)) (node (lf 990879889287708812) (lf 17114341567) (lf 1958123) (lf 15301640227)) (node (lf 8412526040113556504708) (lf 647235) (lf 17114783975) (lf 1597526))) (node (node (lf 1677795335) (lf 35737416622097) (lf 16711884953) (lf 3293461)) (node (lf 12147925125) (lf 8254906427) (lf 59930162274341) (lf 3342715)) (node (lf 35736342700049) (lf 141300197744817) (lf 9298226494919463764140) (lf 1376323)) (node (lf 8486322024707295297670) (lf 7315497029) (lf 16980599003) (lf 2080963)))) (node (node (node (node (lf 1106053) (lf 138553766936676) (lf 1106053) (lf 1106053)) (lf 1433773) (lf 16040730831) (lf 1139548160517701820)) (node (lf 918828891648401540) (lf 3691421747) (lf 1810651) (lf 3326251)) (node (lf 12282159239) (lf 139101174472891) (lf 131407143297191) (lf 100065759117336)) (node (lf 106113677861009) (lf 11953940561512599404548) (lf 17248886961) (lf 15772057652))) (node (node (lf 9463472261) (lf 15906250925) (lf 14027448465) (lf 17249067201)) (node (lf 1543675923) (lf 103915996995749) (lf 140202833862875) (lf 3195211)) (node (lf 972865490711134344) (lf 35738356244535) (lf 136904835915945) (lf 12080930868)) (node (lf 10773348923200854310916) (lf 5436399685) (lf 2023635) (lf 12885450816))) (node (node (lf 4765048839) (lf 4058562945784431820814) (lf 118761350267028) (lf 3252619)) (node (lf 10268876947) (lf 105015642742935) (lf 9445746397716005191888) (lf 3309933)) (node (lf 990895282853150860) (lf 12819292335) (lf 68726792429645) (lf 1925155)) (node (lf 10846928735012479320070) (lf 1794253) (lf 136905775456473) (lf 15302418532))) (node (node (lf 9739988966106397196292) (lf 97318524493969) (lf 6376104027) (lf 3293463)) (node (lf 1237015) (lf 16845873339) (lf 486445941139210276) (lf 98965710602256)) (node (lf 1319065) (lf 9445602264933595480224) (lf 16040911055) (lf 15302197348)) (node (lf 128104984289447) (lf 15906513101) (lf 2072701) (lf 876630)))) (node (node (node (node (lf 1335431) (lf 136354877866086) (lf 1335431) (lf 1335431)) (lf 1925307) (lf 14966972559) (lf 9445881521099733975230)) (node (lf 13892722831) (lf 3691405331) (lf 1843421) (lf 3277117)) (node (lf 18143619768329) (lf 106115557138605) (lf 9076843046387410583718) (lf 10201251864)) (node (lf 319523) (lf 1026932878448541828) (lf 1153052362329948336) (lf 105565330604086))) (node (node (lf 11074117765) (lf 12684992653) (lf 15101206673) (lf 141304224751809)) (node (lf 10403094675) (lf 103366241173652) (lf 17114603743) (lf 3342667)) (node (lf 1532059) (lf 106115691405495) (lf 16712016041) (lf 12886237248)) (node (lf 99517145063557) (lf 57179973926980) (lf 2056371) (lf 125357211287616))) (node (node (lf 13355786375) (lf 12819226791) (lf 52232641470487) (lf 3326211)) (node (lf 1220755) (lf 1107989974220161174) (lf 9445746397715736690848) (lf 3260783)) (node (lf 14966841495) (lf 1581121) (lf 13429788191944845393964) (lf 16644333688)) (node (lf 127005338443943) (lf 1925327) (lf 140754200477912) (lf 1925187))) (node (node (lf 84122371432581) (lf 11879702673) (lf 6376087579) (lf 3195173)) (node (lf 47830433718279) (lf 1548349) (lf 1062977070778040516) (lf 13087408144)) (node (lf 10805780625) (lf 565315) (lf 16040714415) (lf 16644374648)) (node (lf 792726454291169416) (lf 14832738445) (lf 68726792364093) (lf 2080854))))) (node (node (node (node (node (lf 286725) (lf 136354475212896) (lf 286725) (lf 286725)) (lf 1044931881915941000) (lf 6376005711) (lf 68726725247036)) (node (lf 1207006484530044932) (lf 12953460909) (lf 68725987057755) (lf 3309863)) (node (lf 10256777044238822162438) (lf 68723839311925) (lf 1892455) (lf 136349106503696)) (node (lf 15101075617) (lf 1630403) (lf 17248936173) (lf 12080144436))) (node (node (node (lf 1089541) (lf 16912449643) (lf 1089541) (lf 1089541)) (lf 7315267629) (lf 53331750412305) (lf 17249067261)) (node (lf 44533509398537) (lf 12282388627) (lf 2072797) (lf 3309887)) (node (lf 17593863929864) (lf 16980123837) (lf 7047274597) (lf 15771828248)) (node (lf 1466531) (lf 5839052807) (lf 1007667) (lf 125356540198966))) (node (node (lf 7231862348606289805445) (lf 4228259887) (lf 12470404365078690807826) (lf 17249018049)) (node (lf 14161207443) (lf 34638307680295) (lf 53332690051105) (lf 3277149)) (node (lf 14832378011) (lf 140200686117047) (lf 876643) (lf 704547)) (node (lf 125906229436549) (lf 647245) (lf 17114800375) (lf 138551351017536))) (node (node (lf 7305658333200028598407) (lf 16040452239) (lf 51682885550102) (lf 3178773)) (node (lf 99516071190661) (lf 4094124083) (lf 8634112179769926238370) (lf 3187075)) (node (lf 999903581619536014) (lf 35738289045536) (lf 16980484269) (lf 12080971828)) (node (lf 127005875364007) (lf 6241787981) (lf 8389615675) (lf 16912449603)))) (node (node (node (node (lf 286739) (lf 15301697636) (lf 286739) (lf 286739)) (lf 483363) (lf 4058707078566841466894) (lf 1153060609606910172)) (node (lf 13758505101) (lf 11879653521) (lf 15101305051) (lf 3244331)) (node (lf 12282175639) (lf 11658900736126696767532) (lf 468430992672604198) (lf 10939990040)) (node (lf 12953329809) (lf 6778626117) (lf 16040730801) (lf 125356405981236))) (node (node (node (lf 2483200005) (lf 138555109113976) (lf 2483200005) (lf 2483200005)) (lf 11879686309) (lf 12396644407632502292496) (lf 141304358969569)) (node (lf 7674638256168252850316) (lf 32988906012692) (lf 53332690001999) (lf 3293509)) (node (lf 7969714099905612644488) (lf 16980091053) (lf 128108608659625) (lf 1376291)) (node (lf 55528894341157) (lf 126457663250626) (lf 67076786634802) (lf 136351656640566))) (node (node (lf 4764803079) (lf 7449468967) (lf 14564237461) (lf 3187075)) (node (lf 29138736029701) (lf 34088551858198) (lf 53332622934048) (lf 3342687)) (node (lf 990895282853200020) (lf 12819325111) (lf 1925347) (lf 15302156388)) (node (lf 1368103) (lf 12175328519692063703106) (lf 17114783927) (lf 15033172035))) (node (node (lf 1140924421) (lf 35737416605713) (lf 136904298930329) (lf 3326229)) (node (lf 1220741) (lf 12819341499) (lf 486445941139456068) (lf 83572547584016)) (node (lf 53328528744465) (lf 869299194305052832) (lf 1957999) (lf 1597608)) (node (lf 97318121824421) (lf 7315628109) (lf 16980598971) (lf 15033172054)))) (node (node (node (node (lf 1204357) (lf 17047519332) (lf 1204357) (lf 1204357)) (lf 1925293) (lf 14966972615) (lf 1153060608667254972)) (node (lf 1171471) (lf 3959857203) (lf 16980353243) (lf 3178801)) (node (lf 1253401) (lf 12685107381) (lf 9076870068535266394310) (lf 105563317338136)) (node (lf 123708011454617) (lf 15369609413) (lf 1153052362330144976) (lf 136351522422836))) (node (node (lf 10000343173) (lf 12684992677) (lf 15101206733) (lf 141304358772929)) (node (lf 5570207763) (lf 99517816152213) (lf 15101321435) (lf 3244363)) (node (lf 972865490711117960) (lf 35738356211759) (lf 16712016101) (lf 12214255651)) (node (lf 99517413531813) (lf 4765294601) (lf 2023603) (lf 13087801408))) (node (node (lf 9597689991) (lf 11879702695) (lf 120960373522580) (lf 3260675)) (node (lf 99516071190675) (lf 135801968320663) (lf 8302034753247350751392) (lf 3342701)) (node (lf 10805797015) (lf 140200551833775) (lf 68726792429613) (lf 1335403)) (node (lf 10847144907794593103878) (lf 1925325) (lf 141303956185305) (lf 15435874371))) (node (node (lf 84122371432583) (lf 11879702697) (lf 6241869907) (lf 3326231)) (node (lf 30238247673875) (lf 12819325083) (lf 130307766132933) (lf 100065222246416)) (node (lf 1319057) (lf 1153027620231053472) (lf 16040911023) (lf 15436415078)) (node (lf 97318121808009) (lf 14832738501) (lf 68727732019293) (lf 1925206)))) (node (node (node (node (lf 1597575) (lf 138553901154406) (lf 1597575) (lf 1597575)) (lf 1053944579064430754) (lf 16040714383) (lf 9445881521099197104318)) (node (lf 11745222791) (lf 12282405043) (lf 15101305037) (lf 3162431)) (node (lf 18143619751945) (lf 12953559221) (lf 9076870068535266164902) (lf 123155503644696)) (node (lf 417827) (lf 1630279) (lf 1153052362061512880) (lf 12214362166))) (node (node (lf 13221601413) (lf 15906349229) (lf 1008921229322190992) (lf 17249050849)) (node (lf 12013707411) (lf 99517749035156) (lf 17114587355) (lf 3293521)) (node (lf 1794203) (lf 12953575611) (lf 1117020816129425576) (lf 548899)) (node (lf 125906229469349) (lf 43985163288584) (lf 1859795) (lf 126456722931776))) (node (node (lf 11208351879) (lf 11745419407) (lf 52232641372183) (lf 3350935)) (node (lf 12147925139) (lf 1107986125593821334) (lf 9445746396616225063072) (lf 3285391)) (node (lf 855771900466610318) (lf 35738356260897) (lf 16980484325) (lf 16912449571)) (node (lf 100616656707719) (lf 1794243) (lf 136905708339416) (lf 1597547))) (node (node (lf 92918464454789) (lf 106114751766697) (lf 14967087323) (lf 3227941)) (node (lf 47832447000599) (lf 35738222026805) (lf 1062977070778040484) (lf 9664380944)) (node (lf 12953329817) (lf 581699) (lf 140203773452463) (lf 16912810108)) (node (lf 1044931881915957412) (lf 15906480269) (lf 68727664902236) (lf 125359358771296))))) (node (node (node (node (node (lf 548869) (lf 138553498501216) (lf 548869) (lf 548869)) (lf 385069) (lf 7449747535) (lf 139105067180221)) (node (lf 9731940485) (lf 11879686289) (lf 68725987057741) (lf 3326247)) (node (lf 10268893331) (lf 68723839311917) (lf 56631493189671) (lf 138548129792016)) (node (lf 10805780625) (lf 1728707) (lf 17248936169) (lf 13087703092))) (node (node (node (lf 1409359877) (lf 16913358972) (lf 1409359877) (lf 1409359877)) (lf 4094009381) (lf 6510223437) (lf 141304359002337)) (node (lf 2951695242168969052172) (lf 6863008549520194945170) (lf 16980353229) (lf 3350935)) (node (lf 119307280507017) (lf 12685058221) (lf 8121032807) (lf 136349643374616)) (node (lf 1859747) (lf 6912794631) (lf 811091) (lf 126456051843126))) (node (node (lf 1105927) (lf 7449485359) (lf 1794259) (lf 17248821441)) (node (lf 7748434236364146507923) (lf 34638307680279) (lf 53332689952801) (lf 3342685)) (node (lf 14832607387) (lf 12953575599) (lf 1007723) (lf 1335382)) (node (lf 6641602578041397330052) (lf 630851) (lf 16712130791) (lf 17047224384))) (node (node (lf 1122313) (lf 8781505959783715618958) (lf 16711950553) (lf 3227925)) (node (lf 10268876933) (lf 4228341811) (lf 1876069) (lf 3219847)) (node (lf 999903581216882830) (lf 35738154827808) (lf 15906480301) (lf 12215189558)) (node (lf 127005875298439) (lf 7315529805) (lf 13946297033705294348346) (lf 16913031292)))) (node (node (node (node (lf 548883) (lf 15772450916) (lf 548883) (lf 548883)) (lf 876603) (lf 14027448519) (lf 1153060609606910140)) (node (lf 13758472325) (lf 12953460881) (lf 15101305051) (lf 3260715)) (node (lf 100615582834823) (lf 106115557187765) (lf 495453140528185382) (lf 11275534360)) (node (lf 15100813457) (lf 5167947781) (lf 15906709713) (lf 126455917625396))) (node (node (node (lf 4630683653) (lf 17047683192) (lf 4630683653) (lf 4630683653)) (lf 12685025453) (lf 15101206735) (lf 141304358969537)) (node (lf 7674638256168252850312) (lf 29140413874196) (lf 1576312652513886286) (lf 3342661)) (node (lf 972865490711134356) (lf 9298023808194401697964) (lf 16712016103) (lf 1376419)) (node (lf 55528894275589) (lf 113263053914246) (lf 2056439) (lf 138550679928886))) (node (node (lf 2617434119) (lf 4228243471) (lf 120960776290500) (lf 3195139)) (node (lf 1243006692703223812) (lf 30239925518358) (lf 53332622835744) (lf 3178861)) (node (lf 990895282853200012) (lf 140200551866551) (lf 2056427) (lf 15435874339)) (node (lf 56628540203047) (lf 1695949) (lf 16577781943) (lf 15033983072))) (node (node (lf 1677795333) (lf 1369121227842879504) (lf 136354476007576) (lf 3211543)) (node (lf 1482901) (lf 12685107379) (lf 486445941139456036) (lf 10939924496)) (node (lf 53330676293657) (lf 1153027620231151792) (lf 1648378493627121710) (lf 1376342)) (node (lf 92919941079177) (lf 14027432133) (lf 17114816731) (lf 15301640278)))) (node (node (node (node (lf 1335429) (lf 15435915366) (lf 1335429) (lf 1335429)) (lf 1532079) (lf 16040714439) (lf 9445881521099734106334)) (node (lf 9731956871) (lf 3557187603) (lf 15101305037) (lf 3211569)) (node (lf 18143619768341) (lf 139100906021045) (lf 9076870068535266394278) (lf 10201096216)) (node (lf 1335331) (lf 13758931077) (lf 1153052362330144944) (lf 138550545711156))) (node (node (lf 11074084997) (lf 11611185293) (lf 123709085556881) (lf 17249050873)) (node (lf 3025491222364862709779) (lf 103915996881045) (lf 140202833862863) (lf 3260747)) (node (lf 155037179789339) (lf 1432179870104240174) (lf 15638241449) (lf 12215148598)) (node (lf 95119098552453) (lf 5436399625) (lf 2056419) (lf 12885606464))) (node (node (lf 10134560903) (lf 12819243183) (lf 120960776175764) (lf 3293443)) (node (lf 10268876947) (lf 855784546461073558) (lf 9445746397716005191840) (lf 3211631)) (node (lf 14966595739) (lf 17114325175) (lf 68726792233005) (lf 1925283)) (node (lf 100617059377319) (lf 1695939) (lf 1153058410315186392) (lf 15436636262))) (node (node (lf 92918464454791) (lf 106114751783057) (lf 8255152219) (lf 3195163)) (node (lf 47830433718291) (lf 16845889723) (lf 128108474179749) (lf 105562780467216)) (node (lf 1581217) (lf 1153027620096835744) (lf 17114718415) (lf 1376363)) (node (lf 128104984289445) (lf 15906480325) (lf 68727732019261) (lf 16643981398)))) (node (node (node (node (lf 1335443) (lf 17047535718) (lf 1335443) (lf 1335443)) (lf 1417261) (lf 8781650092566125265038) (lf 9445881518900173848766)) (node (lf 13892706439) (lf 12550840499) (lf 16980386013) (lf 3211583)) (node (lf 17593863946260) (lf 139101174472885) (lf 9076870067985174806694) (lf 125354526933016)) (node (lf 811043) (lf 5839118407) (lf 1153051262549885104) (lf 13087719478))) (node (node (lf 11074183301) (lf 15906218125) (lf 1728595) (lf 17249050817)) (node (lf 14161191059) (lf 846776247694688404) (lf 17114587343) (lf 3277139)) (node (lf 14698373275) (lf 140200686117051) (lf 1925227) (lf 1597475)) (node (lf 125905424130181) (lf 57179302821896) (lf 1859763) (lf 12885778496))) (node (node (lf 11208417415) (lf 16040452263) (lf 51682885648454) (lf 3211529)) (node (lf 10268876933) (lf 1107989974220062870) (lf 1859683) (lf 3309935)) (node (lf 999887088542466190) (lf 35738356162593) (lf 15906676941) (lf 16912769148)) (node (lf 127005875314855) (lf 1053962173398220994) (lf 140754200363224) (lf 1925315))) (node (node (lf 92919001325701) (lf 97318390276241) (lf 14967070875) (lf 3309861)) (node (lf 47832446984211) (lf 68723839311931) (lf 1044961022799544484) (lf 123154966773776)) (node (lf 15100813465) (lf 680003) (lf 131407143362735) (lf 2080936)) (node (lf 8560081976655523119240) (lf 8707854109071898083468) (lf 68727664902204) (lf 126458870415456))))) (node (node (node (node (node (lf 155655) (lf 17047486560) (lf 155655) (lf 155655)) (lf 483373) (lf 6375989319) (lf 141304224522429)) (node (lf 112709673787525) (lf 106114751733905) (lf 1567305453124927564) (lf 3162411)) (node (lf 100615582834835) (lf 68723570810925) (lf 495453140528414790) (lf 17046831120)) (node (lf 12953329817) (lf 1859779) (lf 16040927409) (lf 12080300084))) (node (node (node (lf 2483101701) (lf 2080875) (lf 2483101701) (lf 2483101701)) (lf 7315234853) (lf 53331750395921) (lf 141304359002305)) (node (lf 6493974569610265067656) (lf 1482805) (lf 1826911) (lf 3178821)) (node (lf 119307817394313) (lf 139100905971885) (lf 8121032805) (lf 138548666662936)) (node (lf 1351717) (lf 56630687948871) (lf 811059) (lf 12214689846))) (node (node (lf 1543577607) (lf 4228243495) (lf 1728659) (lf 9482770506747171569856)) (node (lf 1220629) (lf 34638307581975) (lf 53332555735073) (lf 3211615)) (node (lf 846764701211852940) (lf 140200686117039) (lf 1941739) (lf 15033720928)) (node (lf 8412490009117514285188) (lf 745549) (lf 16712130743) (lf 704579))) (node (node (lf 13745036271623) (lf 1450033) (lf 15101272217) (lf 3277077)) (node (lf 12147957909) (lf 4228341787) (lf 59930162520101) (lf 3277179)) (node (lf 1318945) (lf 106115691323553) (lf 139104127590573) (lf 12886278208)) (node (lf 8486285992611741450374) (lf 6241755205) (lf 17114833147) (lf 2080835)))) (node (node (node (node (lf 9518817198302440767492) (lf 136354743648356) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 10994736881380318609442) (lf 14966989007) (lf 1153060609606779068)) (node (lf 112711552835717) (lf 1466419) (lf 16980353243) (lf 3309867)) (node (lf 12282159251) (lf 12953559227) (lf 495452590436827174) (lf 98966247473176)) (node (lf 15101075617) (lf 6778560517) (lf 17248919761) (lf 12080472116))) (node (node (node (lf 4630814725) (lf 17047715964) (lf 4630814725) (lf 4630814725)) (lf 11879686285) (lf 123709085573265) (lf 17249067233)) (node (lf 7674638256168252833928) (lf 32988905898004) (lf 1576312102422495310) (lf 3162443)) (node (lf 972861642219094152) (lf 1564735) (lf 15638257833) (lf 12080021539)) (node (lf 10773132750418740527108) (lf 126457193447558) (lf 2023651) (lf 17047142454))) (node (node (lf 4764917767) (lf 7449600047) (lf 120960776290452) (lf 3227907)) (node (lf 1243022085866012676) (lf 34088551759894) (lf 53332488618016) (lf 3244397)) (node (lf 990895282450497676) (lf 17114325179) (lf 1941613) (lf 15436374118)) (node (lf 56628540137479) (lf 1679555) (lf 2039929) (lf 15301640259))) (node (node (lf 1677860873) (lf 106114751783081) (lf 1794139) (lf 3277079)) (node (lf 12147925125) (lf 12685107355) (lf 468429893160960036) (lf 11275468816)) (node (lf 53330676293649) (lf 1153027620231151776) (lf 17114718439) (lf 15033761888)) (node (lf 128104447402149) (lf 14832771277) (lf 17114816699) (lf 15435874390)))) (node (node (node (node (lf 1597573) (lf 15772467302) (lf 1597573) (lf 1597573)) (lf 1925295) (lf 16040845519) (lf 9445881521099734106302)) (node (lf 11745239183) (lf 3959873587) (lf 16980386013) (lf 3178813)) (node (lf 13745439023113) (lf 16980091067) (lf 8781695141208057757862) (lf 13087473688)) (node (lf 303139) (lf 15369543813) (lf 1071986469257216176) (lf 17047126068))) (node (node (lf 13221568645) (lf 15906218149) (lf 14027432081) (lf 141304224751841)) (node (lf 10134659219) (lf 103366241173668) (lf 15101321423) (lf 3293515)) (node (lf 1269907) (lf 1432179320012849198) (lf 136904835899561) (lf 12885426211)) (node (lf 125905692598437) (lf 5436383241) (lf 2056403) (lf 123158187999296))) (node (node (lf 11208302727) (lf 16040468655) (lf 52232641470535) (lf 3318163)) (node (lf 12147925139) (lf 1107989974220161190) (lf 9445746397716005126304) (lf 3244399)) (node (lf 10403111055) (lf 17114325167) (lf 13429720636300764741676) (lf 16643981347)) (node (lf 96218610196615) (lf 1794255) (lf 140754200477928) (lf 876611))) (node (node (lf 92919001325703) (lf 12953460911) (lf 8255168603) (lf 3178789)) (node (lf 30238247673863) (lf 9224227824150620029082) (lf 130307497435301) (lf 9664225296)) (node (lf 1843361) (lf 1597507) (lf 17114718383) (lf 1925288)) (node (lf 128104447385737) (lf 13758931085) (lf 68727731888189) (lf 16912449622)))) (node (node (node (node (lf 1597587) (lf 16643981419) (lf 1597587) (lf 1597587)) (lf 3288703013) (lf 1712209) (lf 9408965512754617893054)) (node (lf 13892968591) (lf 12148170899) (lf 16980353229) (lf 3244351)) (node (lf 13745371906056) (lf 12953559213) (lf 1908841) (lf 126454038577176)) (node (lf 1351843) (lf 6912860231) (lf 1007715) (lf 12214517814))) (node (node (lf 13221666949) (lf 1433647) (lf 6107619411) (lf 141304224555201)) (node (lf 10403111059) (lf 103366241058964) (lf 1843297) (lf 3178845)) (node (lf 14698373275) (lf 106115691372719) (lf 893035) (lf 1335363)) (node (lf 99517413499013) (lf 57179973926920) (lf 1728691) (lf 15772155968))) (node (node (lf 13355901063) (lf 12819226767) (lf 51682885648406) (lf 3293449)) (node (lf 12147957909) (lf 9076653868811560468630) (lf 6913040483) (lf 3342703)) (node (lf 999903581619568790) (lf 35738289143856) (lf 15906676909) (lf 2080803)) (node (lf 127004935774343) (lf 1679437) (lf 2056315) (lf 16643981379))) (node (node (lf 92919001391241) (lf 11879686313) (lf 9224371956933029675162) (lf 3211559)) (node (lf 47832446984199) (lf 68723570860085) (lf 1062975421309026468) (lf 125353990062096)) (node (lf 12953329809) (lf 811075) (lf 140203773255855) (lf 100067638165556)) (node (lf 1044928033423917192) (lf 1695823) (lf 68727664771132) (lf 15033262176))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x11722f2c5450bc9 0x12ac22e48318742 0x128c3084833874e 0xb7241bc2f9106b) (w 0xb6216ac2d50b66 0x6e415f42dd8536 0x8d40a3483981d2 0xd1c10d483b8466)) (q (w 0xfdc048433d867a 0x192c33b81b0907b 0x28241fc00f0c92 0x16f428a484184c6) (w 0x3ec08e48438b66 0x156c01f8398908b 0x17a4305844d089e 0x1bc0904847888a))) (q (q (w 0x212e2d182ca9093 0x113a426c5a908bd 0xb2a427c60b0b6e 0x179c30548518522) (w 0x414084802090a7 0x215e2d6860a90ab 0x86a42cc17d0261 0x141a19dc33b068a)) (q (w 0x189c307434589be 0x39c227485b8bce 0x200c0c187c090bb 0x21862ad885290bf) (w 0x218e3e187c50f72 0x1df43bd88610ee1 0x219637286b090c3 0x216a433c5e70c1d)))) (q (q (q (w 0xd5c10d4869863a 0x21b62d2845c90d7 0x21be1a483410f5d 0xb62438c35505a9) (w 0x1832439c5cb06aa 0x203410d48758bce 0x21de0cf81b30376 0x219a43cc1d70435)) (q (w 0x1b9433a487b8c4a 0x19b633681008ceb 0x4a243ec17102b5 0x9ec10d487f82e2) (w 0x220e14882ac9103 0x92612682490591 0x572126c28906e9 0x170c3fc488582e2))) (q (q (w 0x22262ad8612910f 0x1e5a32bc6570ce1 0x1b2435b467181ce 0x222e10783cb0d1e) (w 0x22362a485770435 0xae2447c3110642 0xdb2448c0db053e 0x6cc15f48938512)) (q (w 0x225e19782d8912b 0x22660bd834906e5 0x1a46107865b0d21 0xb5244dc5cb05b1) (w 0x13ba44ec34103b6 0xca4307489f8b4e 0x228e2f5821a9143 0x113a452c1710255))))) (q (q (q (q (w 0xa6c15c48a78946 0x19ce32d86729153 0x82455c22b0435 0x3123f0c7590fc2) (w 0x36415188ad826e 0x22c60ea82d4915f 0x114a459c34d0435 0xa2410148b58b7e)) (q (w 0x6840ff48b78376 0x18f41ba48b9833e 0x5ec09448bb8512 0x22fe2e582da917b) (w 0x21ea347c68f041d 0xfd42c948c1892e 0x231614483729187 0x231e2b1827f0b39))) (q (q (w 0x21563a287c910a9 0x1ebc08681070041 0xc8c1ba48c98fd2 0x37409948cb830e) (w 0x198c3718686919b 0x1b52467c0cd041e 0xee2468c3cb10ca 0x179c30a48d38712)) (q (w 0x1a2c370864e91ab 0xc9c10d48d7801e 0x16fc303845291b3 0x114a303c2bb057e) (w 0xc5446c48db8902 0x23662dc861e862b 0xb3246ec3030bf9 0xa4415448df8396)))) (q (q (q (w 0x238e14d82ba91c3 0xb22472c13b08fd 0xa4416448e78b4e 0xc5c195821a91d3) (w 0x1962476c15111d7 0xa7c06246598cb6 0xd2c119821a8cb7 0xa6c16e82bb0572)) (q (w 0x23c6150821a91df 0xdba479c5c50bad 0xe0c1d648f58672 0x10342b283dc91ef) (w 0x23e61c1859b0b2a 0x23ee2cd82310b25 0xeb247ec5930ad2 0x17bc10d43ad8826))) (q (q (w 0x2406181836491ff 0xd92481c0fb08c5 0xc7c19d490584ce 0x241e0ba837506e6) (w 0x3a484c41f099d 0x15a2327c6510c9e 0x19462ca859b07e2 0x472485c13902bd)) (q (w 0xfa42fd490d81e2 0x78c47882d8921f 0xa6c15b49118342 0x24560ec821a9227) (w 0x133a46bc8d7041d 0x168c15549178852 0x1a2e345820e9233 0xf2a48dc59f09d5)))))) (q (q (q (q (q (w 0xc3410d46b38d66 0xc94189821a861b 0x247e2d085fe923b 0x20ba490c5df0bfd) (w 0x249631489238c6a 0x249e2f684bb11c9 0x202494c173015d 0x8cc15c4081806a)) (q (w 0x24b631a85d69257 0x1bba497c13905ed 0x159c27d493180de 0x192c324800e9267) (w 0x192e06382b88c93 0x185a49ac0fb08c1 0x153447f49378686 0x24e625d861e91ff))) (q (q (w 0x185a49dc1dd0ecd 0xa44166493d8bce 0x31c240844e927f 0x250e07d82cc9283) (w 0x11844a2c5a90599 0x25261cb84fc928f 0x187a4a3c0fb128d 0x32c091494b86aa)) (q (w 0x253e0ba836a929b 0x52a4a8c06111ed 0xcbc1b04953826e 0x255e04480aa92ab) (w 0x256615585a30bfd 0x256e15580c708a5 0x257622382a30b81 0x22ba4afc0d91159)))) (q (q (q (w 0xd3c30f48af888e 0x24ee49d879892c3 0x176a4b1c0790151 0x1fc056496588d2) (w 0x25a609d814a92cf 0x1df24b5c6430f89 0xe0c1d6496d80fe 0xf2c43286c6875b)) (q (w 0x2144b144af895e 0x258e177832c90cb 0x25824b7c149045a 0x3c423049618bde) (w 0x2824b9c16312e3 0x2364439497584b6 0x2b246cc10b06aa 0xc64186497782f2))) (q (q (w 0x259e1458966861b 0x25e6187831f0435 0x16524bdc4650bb9 0x141a1f8c59b07e2) (w 0xc324bec4610b4a 0x25fe1b9836f04ea 0x17624c0c0970159 0x2240a8498388ca)) (q (w 0x261e2bd821a930b 0xb6a4c4c4df0a11 0x142a4c5c05f00c2 0x138428a498d8b4a) (w 0x4cc01a82ba931f 0x9dc1b9499181c6 0xdd419f89789327 0x25e447a499586e6))))) (q (q (q (q (w 0x265414182770436 0x26562b5850c91eb 0xdbc1ba82830675 0x26662408454932f) (w 0xdca4cdc0df057d 0xc64186833b04a6 0xdd4140833a933b 0x25c132499f86de)) (q (w 0x267419d82751343 0x26764cf8319061a 0x118a4d1c98d08c1 0xd0c16b49a58742) (w 0xd415f49a78b96 0x156c30649a98066 0x26b61d084609357 0x1462455c2551155))) (q (q (w 0x26c0b149af80b2 0x26ce07384509363 0xf024dac5bd056d 0x16f415d49b78712) (w 0x196632c800e9373 0x14324ddc5c90a29 0x25c0b149bd8742 0x22ce1a988b2937f)) (q (w 0xb6a4e0c1c30575 0x96614d82dd04b2 0xaea4e1c5cd05b9 0x96c0b1492b9256) (w 0x2ba12dc35105aa 0x137c28549c58872 0x23ba4e4c3a1138f 0xe841de425984b2)))) (q (q (q (w 0x272e04c841c91df 0xdca4e6c8ff0c2d 0xb5a4e7c1830676 0xc4410d49d180ba) (w 0x16e430b49d38642 0x275e01b845093ab 0x23fa4ecc34105a9 0x276e30e86190aee)) (q (w 0x277614d810b10e5 0x15bc4b0886b13b5 0xa0c1ba49df8b92 0x16d427f43198632) (w 0xd3c30c49e18c16 0x18724f1c8ff0436 0x71a30dc61b0b5a 0x210230ec039046a))) (q (q (w 0xec41e441b8836 0x210602d8974907b 0xa9230ec19f0c39 0x15242c042a58346) (w 0xeae1c183aa8b03 0xe62271c38709c5 0x6840f443998702 0x79e0d081e683d3)) (q (w 0x15a21d7c383075d 0x67c0e345698a8e 0x7160cf81c4838f 0xb720e4c19f0391) (w 0x171c2eb42dd8b8e 0x22ae0cf88aa92eb 0x155a2acc53f0ab1 0x6640e845578a7e))))))) (q (q (q (q (q (q (w 0x74e0cc81d283a3 0xe42221c37d0885 0x65c0d7439186f2 0x15b62a0856c835f) (w 0x22720d8c1970361 0x1d84464489d8222 0x21960c288649193 0x24424e4c5231391)) (q (w 0x84c47c49118b9a 0x267e0bf899e91f3 0x2672423c3db108d 0x65c41f499d82fe) (w 0x195632a800e907f 0x3a326c64d001d 0x1a1c107400f8ca6 0x1a1e344820e8ca7))) (q (q (w 0xf2a107c68d041d 0x1ac41e546898d5e 0x1abe35a83ca8d1b 0xf2a358c6b70795) (w 0x1af422143cb8d72 0x1ad637385e48887 0x1a6a2f2c6e90bc9 0x1b8c329469b8dc6)) (q (w 0x1a2637186888ca7 0x1b0233cc6e50cf1 0x1b9432646b78dca 0x1a1e37286868c9b) (w 0x1992346c6e50d19 0x1b8433d46658dc2 0x1a0637086808cf7 0x1b62354c6e10d51)))) (q (q (q (w 0x1b6c00746b98db6 0x83e36d820e801f 0x197a357c6db0d5d 0x1b24334465f8d92) (w 0x1aae36486aa8cd3 0x195235dc6c90d75 0x1b2435846558d92 0x1a1635286848d63)) (q (w 0x1982335c6a50cd5 0x1f7401046618d4a 0xf561ea80208d4b 0x821c2c3850041) (w 0x1cf401043818702 0x1b063ed80208d7b 0x821bbc3770041 0xe1c01043838706))) (q (q (w 0xf3e1e78020870f 0x821edc3db0041 0x1f4401046c98ed6 0x1b6e3d980208db3) (w 0x82370c7e50041 0x1f2401046e38fd2 0x1b9e3ce80208dcb 0x82374c7d50041)) (q (w 0x1f3401047178e2e 0x1dae3c280208e7b 0xf72010c6f90041 0x1d041ee401f803e) (w 0x5e00b83dc8df3 0x1be200dc01b07b9 0x1d5435243dd8eaa 0x138e0d284e28d4b))))) (q (q (q (q (w 0x1b0235ec1950d79 0x1cfc1bb46c18ea6 0xe1e0d2838686ef 0x1b62364c72d0d91) (w 0x1ce436d46d98e96 0x1b863ae86e08db7 0x1b92371c7610dc5 0x1cd437346e58e8a)) (q (w 0x1ba63a786e88dcf 0x1cf237cc70b0e2d 0x1cc43b547178e8e 0x8637680208e7b) (w 0x211a376c91105a9 0x169c156474187a2 0xa5414988d68eab 0x6c00f87e08ed7))) (q (q (w 0x14623c2c821002e 0x164a3cec1dd0b9a 0x6a2c9c55d0866 0x183a3d9c4b1096a) (w 0xa4415547c98476 0x1f4614f82ba8f9b 0x22cc44d47d58376 0x1f761d0878c8fb7)) (q (w 0x1f96297856f0b29 0x118c22083a30c9d 0x6e415d47e988be 0x24462938812908f) (w 0xe024f2c5270f45 0x115442e89e7888e 0x27ae293881093d3 0x7fc16b834d1155)))) (q (q (q (w 0x15bc29788430402 0x13aa1a6c1dd0b96 0x76447f49ed8712 0x1f9430b85150abe) (w 0x14d427085c90ade 0x15bc0ee851493df 0x27ce19f837293e3 0x5424fac38908a5)) (q (w 0x17ea30ec2bf0c3a 0x228a4fbc4ed0b3e 0x228e309860f0462 0x86a4fcc5e70c31) (w 0x193a140c28104ea 0xa7449749fb81e6 0x40c007866e93fb 0x27fe14c82ca8207))) (q (q (w 0x16a416540f381e6 0x280e2f5860e9403 0x113a007c00f0ccd 0x113a333c4a301da) (w 0x7c36d4a0581de 0x1b8a503c0170036 0x282641480170036 0xdc2505c62713f1)) (q (w 0x2240534a0d8692 0x204a508c095141f 0x13b43a44a1389da 0x27ea50ac197033a) (w 0x31c46d49fb81ee 0x15142fe8822942f 0x1a5c1844a198a7e 0xcd410786a08613)))))) (q (q (q (q (q (w 0x31c227469785c2 0x287601d83989437 0x17fa50fc5450bf5 0x5d45064a218bc6) (w 0x28363188a0c9447 0x26822acc2230ab1 0xd544fc49a186a2 0x90c12082ce944b)) (q (w 0x287e29f8a1e944f 0x2882514c2210c05 0x5fc5064a2b85fa 0xf8448d85fa945b) (w 0x3c0674a2f8aa2 0x28360ba8a0c801f 0x2622027c04f0a15 0x13b2518c2450482))) (q (q (w 0x10242834a3389be 0x1340274a35880e 0x28de2b7859a809f 0xdb251cc4df09d5) (w 0xfac2784a3b8686 0x1b0c2444a3d87ce 0x16e43074a3f8d5e 0x1a443694a41857a)) (q (w 0x1f122acc53f0ab2 0x20ba521c6230c7a 0x291652187c30c62 0x13a523c3eb09d5) (w 0x8842fe4a4989be 0x13a41e042218aa6 0x17cc27385aa9497 0x17ce48d85fc89cf)))) (q (q (q (w 0xe0248dc0b1001d 0x10a41e04a4d8082 0x7c00d86d8949f 0x88c5144a51802e) (w 0x294e2b7861e9453 0x114a52ac0ef0dc1 0x67c5264a5781da 0x281e3df8a06949b)) (q (w 0x21d252cc57511a9 0x29761938a5b8ac6 0x297e04c84310155 0x155a433c62310cd) (w 0x114a530c6b10da2 0x15bc28a49ed93da 0x15cc0f1851494c7 0x299e3118a5c94cb))) (q (q (w 0x7c00b801b0dc9 0x1a8419b4a698fe6 0x29ae2da861e8d43 0xa0c13b833d1399) (w 0xe3c1de42838c62 0x29b607688a8939b 0x17a43c24a6f8636 0x144c12e821a94e3)) (q (w 0x158c2da85eb0a32 0xe6212ec6130c1e 0x29ce227845107e6 0x2a2009c01301b6) (w 0x29d604c843102e6 0x146a53bc5eb0c19 0x158c3064a798ae6 0xef253dc21b062a))))) (q (q (q (q (w 0x29fe2288a7d8712 0xfcc540c0170731 0x144a541c44f08a2 0x276a542c6150b6a) (w 0x2a1e192891d06ae 0x2826414801f1411 0xc32544c4150c3d 0x267c4ce897f04c2)) (q (w 0x109c267497f82fe 0x267621484cc884f 0x2a2e0d1819f056d 0xaea52eca5d0679) (w 0xc6c15f4a8d8b72 0x2a462f085fa951f 0x185a271c54b09c5 0x9e447f821b069e))) (q (q (w 0x15d447e4a93850a 0x12be24184ae952b 0x2a5e2b0849f10a5 0x2a6613c80970155) (w 0x2a6e2bb83570c2d 0x2a76076891d0571 0x293a549ca930b35 0x1a40904a4f80de)) (q (w 0x2a8607682bc953f 0x13aa518ca3106c5 0xe62551c38b0aa2 0xde41dc4aa587ea) (w 0x28d42664aa786f6 0x2aae1cf83b89553 0x7f2368c6ab0da1 0x7341644aad80ca)))) (q (q (q (w 0x73c1664aaf8666 0x1a2c32a89fb1563 0x10042834ab38d1e 0x2aa65548ab5880a) (w 0x2aa55bc6d50ad9 0xd92018c0ad0062 0x75416b4ab984d6 0x27c629789f09577)) (q (w 0x26721d6c05f0759 0x3c416a4abd82d6 0x2b0606f82b8957f 0x1b22561c5cb1279) (w 0x182a562c1050212 0x129c22e4ac78c76 0x2b2e2ad860a9593 0xcf2566c40d11ed))) (q (q (w 0x15bc1414acf8abe 0x154430042838b92 0x26be02b89ae8c03 0x24f2568c1e105a9) (w 0x1e40994ad38c4e 0x42403c86c895ab 0xcf41b74ad7820a 0x14943b94ad98632)) (q (w 0x10427a81c695b7 0x4b402a813295bb 0xaec49581c695bf 0x2b8604480ae838f) (w 0x13ea571c98d1061 0x175a572c55f0382 0x2ba62e28ae78a5a 0x175a575c4e109f5)))))))) (q (q (q (q (q (q (q (w 0x4a2576c6290a66 0x4443644aef80f2 0x274416e4af1821e 0x241a16ec29b0b8e) (w 0x216a187c30f0502 0x19624e8c3230946 0xf2c3f480f501f2 0xa041ba4af38d66)) (q (w 0xe2422642818316 0xc3e187899e95eb 0xdbc30d825712f1 0x2bde48381750692) (w 0x79a57cc5c313f1 0x125c3094afb84a6 0x270607489c095fb 0x132a57fc22d014d))) (q (q (w 0x2c0e2418b018952 0x2c161828a2906c9 0x2c1e0cc819b0591 0x10e41dd806f0ded) (w 0x2c261bc837b083e 0x2c2e1be837b1269 0xdd41b782f31155 0x113401f844e961b)) (q (w 0xae414f8a4c807f 0x5b408e4b0f857e 0x2c3e58784529623 0xdda589cb0b0f8d) (w 0x14e43b44b158172 0xdf414885aa962f 0x24d438a4b1986fe 0x2c762bb861a9637)))) (q (q (q (w 0x98e30d826302c5 0x1f3a58ac0e51629 0x149c0328769116e 0xdec1dc83bb0a3e) (w 0xc8c30748b786f2 0x182c31187e6963f 0x1f3c29384ea9643 0xdfc1bc854f0ab6)) (q (w 0x10e426b4b219642 0x294e2e48a529647 0xdec2b6850f0fa6 0x1b7c3f3837f0792) (w 0x1cec5828b258d22 0xcc4199832f0fae 0xe5421b83fc964f 0x2642a780170942))) (q (q (w 0xd6c37b8603010a 0x58c3ec8b2702de 0x1bda593c32f02e2 0x874135821b012e) (w 0xd9459287d90e7e 0xddc59384c30bee 0x4e40b8813702c6 0xb1c25385ab0bbe)) (q (w 0x118422e80f1058a 0x1f5c39d837d06f6 0xcc4199832f06fe 0x21404b88ec858b) (w 0x186a2fbc7d90e7e 0x17dc20d48ed8c46 0x128c1bb88ed12e6 0xdf41bd8171026e))))) (q (q (q (q (w 0x1f8c3f38b15065e 0xdf41bd8ac9058a 0x128c2f38b20858b 0x17de0dd82be8837) (w 0x23b62e4856f0c29 0x233a20dc41b0fcd 0x178c2618a290482 0x16ac1b0835f0556)) (q (w 0xdf4148830311d2 0x3400287d70e76 0x2bbc1bb48cf86fe 0x59c0b786f7026e) (w 0x20e43b44973962a 0xd8417c813706ee 0x3c4467878312e6 0x106c3f1846108ba))) (q (q (w 0x4ec1be837b058a 0x1f1c3d8879b0226 0xdec23042c58f96 0xdc095441b86fa) (w 0x1da24b9cb1508aa 0x119c4b94a2980fa 0x1f1c0be841b01e2 0x4dc1bb4973858a)) (q (w 0x12d430d497392e6 0x5c1bb4aef8aea 0x25ca590c42d003e 0x4ca162c2c50932) (w 0x1941de4973806a 0x1fc3b44b258256 0x10a437b81910252 0x1fc37b4191916e)))) (q (q (q (w 0x1f2c1dd84290ed2 0x4a4096806508ce 0x2fc1bc837b02f6 0x25c451488bc817f) (w 0x2fc1bb837d06f6 0x2fe3e382c5162a 0x232a162c3230c25 0xa2444c48b78512)) (q (w 0x1f9c465c631117b 0x5ec09649718ed2 0x2c562198b209453 0x186a590c4f708a5) (w 0x12f430d4b278972 0x3ac1bb4b298aea 0x2c4c38a4b2b8172 0x2fe3cd80bf165b))) (q (q (w 0x48a597c5e71535 0x5ec1b74b3180de 0x5e403f81289667 0x2be63108af8966b) (w 0x2cde22783f308a1 0x1bda59cc5730b2d 0x2cf603c8b3b922e 0x1e459e816f0ded)) (q (w 0x16c458b8964967b 0x2d0601b8132967f 0x2cfe05f8b3f0fbd 0x113c22881431681) (w 0x2fc3ef8469167e 0x1e6c59683771656 0xc0c1b040bf826e 0x2cae2b585068287)))))) (q (q (q (q (q (w 0x1f1a58ac7d91629 0x2d062538b3f88ba 0x13ea5a1cb170bb9 0x5dc26a4b458ab6) (w 0x11ac5858714968f 0xdec22e4b498f96 0x18a43f34b4b86fa 0x2d3e25b84d0969b)) (q (w 0x11f420784330035 0x1f2a23ec4d509b6 0x5f423e4b518932 0x2d443ec8b0b0e2a) (w 0x1f1c5a487cb0c82 0x25da23ec79b017e 0x10a437b828b012a 0x175a4bbc077083e))) (q (q (w 0x170c4bb83b90a3e 0xdec58587150fce 0x1f1c05f876906f2 0x11f65a6847d0f36) (w 0x2b411782f310d5 0x5e404a80a902c6 0x107c21480650dee 0x1cfc1bd8aa7077a)) (q (w 0x263a117c3790fb2 0x1f3c2e4856f03be 0x149429387690fa6 0x8be253822f0a3e) (w 0xdaa179c0770401 0x1dc3b4486b8676 0x1f9c117845c92ef 0x1f1c084837d06f6)))) (q (q (q (w 0x2cb423e87df017e 0x25dc095422f8f36 0x119c23ec0e10212 0x8bc3e580bf0312) (w 0x1e6c1be837b1636 0x42409440bf8f8e 0x25de589879a845f 0x1672589c4b909ad)) (q (w 0x119c38a4b1b8512 0x18bc3f34b2d92ee 0x6c58a4b4989b6 0x2c265848b48962b) (w 0x10cc21684b31629 0x2d463ec84db09aa 0x70c52680db13d1 0x163c27d84f908fa))) (q (q (w 0x1c545a8873f1692 0x11f659681771612 0x11f42dd8b2d10b9 0x1c540bb8b0888fb) (w 0x1da223ecb2d08fa 0x11f623e858f8a6a 0x113a584c17d0e29 0x1bc5844b51888e)) (q (w 0xf2433e86bb0856 0x2d240d784bf078a 0x2a9c1de8227083e 0x1f3c29384ef09d6) (w 0xde4002837b08fa 0x12641538b2d06fe 0x10ae2ad8a76878b 0x11f621687d91629))))) (q (q (q (q (w 0x1aee1bc837b0779 0x29de219849b1691 0x2c642ef8b4108fd 0x111405f837d06f6) (w 0x29dc24c8b4908fa 0x2cb41e2878302ee 0x17b423f43c58f36 0x104430d447d8962)) (q (w 0x2d0c3ef4a77881e 0xf143ef8641078a 0x2c56246847e9613 0x1c52596c5310bb5) (w 0x1f7c584846b12ee 0xc0c15443c5878a 0x2c5c5a685dc9613 0x2c2c3cd4b1788d2))) (q (q (w 0x2ba58bcb170e2a 0x2d0e21b8b418116 0x165258bcb170f8d 0x2cba5a4c59d0822) (w 0x15e42ca4b2f8c46 0x2d3646787b08af3 0x2d4e1be837b167d 0x1f2c19783491699)) (q (w 0x2d364bb879b078a 0x1f4c46782c70a1d 0x18c42b5856f0f62 0xdfc1bd86190c3e) (w 0x25dc3cd83c50f96 0x5e459d450f894e 0x3c45a6815f02ce 0x2d4c25387c70836)))) (q (q (q (w 0x1c541e287cb017e 0x1f8c3f3848112ee 0x5e438a48cf8946 0x5c438a4b3b92ee) (w 0x111c32d4b5592ee 0x14c3d88b3d06ee 0x57c0ae812b0692 0x106c3f380f116aa)) (q (w 0xf143e580bf0f8e 0x129c4bb871501ce 0x14c0944b5796a6 0x4a25acc9770e2a) (w 0x196c5ac8377167a 0x3c40ae81910f62 0x11243e3841b16aa 0x39c5a984a716ae))) (q (q (w 0x1f2c05f88cf0f06 0x12044bb8715078a 0xdda0aecb170fbe 0x1f540c8c07700fa) (w 0x1f7a224c1bb0406 0xdda467cb170a4e 0x252414e81ff10f2 0x26e415d822d0322)) (q (w 0x6ec2fb84490faa 0x1cfc07388cf0f9e 0x147c4bb87150fb2 0xa2c22441918ed2) (w 0xee421486f70ed2 0xde41bd80e70b1e 0xf143e589770e2a 0xccc26283608893))))))) (q (q (q (q (q (q (w 0x25c432987b1154e 0x19dc17c85ff0bc6 0x1f5c39d81af057e 0x1c5407382a7000a) (w 0x154c27781a712ee 0x1f3c1bc837f09d6 0x1f2c3cd8b530892 0xa3c15d4005878a)) (q (w 0x13ac0d3800509ce 0xdfc1bc837d09de 0x1f3c4bb871501ce 0x163f181910892) (w 0x129c59d8b4d02bd 0x106c22e86f701e2 0x1f9c55387c70852 0x1e0c05f837d06f6))) (q (q (w 0xf143e587e3000a 0xcbc2878b3e8323 0x14540e588e9059a 0x13843f385c90ade) (w 0x2c643e987cf0bbe 0xdf41bd85250a4e 0x1e6c00287830522 0x147c58b87df0fc6)) (q (w 0x3840a540058322 0x5c40af835711d6 0x1c5405f87d90e7e 0x1f9c002815d12ee) (w 0x1174253841b01e2 0x163e3837d06f6 0xb6a05fc0e108a1 0x39c15d415d8546)))) (q (q (q (w 0x6be0c4812c8323 0x182a1bcc32f06bd 0xf162f3855b0c46 0x141c224c24b0ad9) (w 0x40433786b90a16 0xdf41e4837b08c2 0xb041bf800d0012 0x1f1c2928113000a)) (q (w 0x362e5894a8013 0x129c3f3856f11b1 0x1f4c22e80050b9a 0x163e1be837b0a1f) (w 0x3c4337c1cb10e1 0xdec23089c70fce 0x163c290800506fa 0x176623485d88b1f))) (q (q (w 0x113235cc6410bb9 0x189442946f7892e 0x77416d473b892e 0x171c29c89648f37) (w 0x1f7c2c787c68f63 0x163e3b480050f62 0x1ec62e3853312c9 0xdec3e380090a1d)) (q (w 0x1f3c3d887df06fa 0x27e2004c0050b1e 0xdee2e583550c46 0xaea1bec52d1259) (w 0x24f2287c1bb01a6 0x29622c7c5cb0ad6 0x149428347b1896a 0x1f5e2af84fa8f9f))))) (q (q (q (q (w 0x13f243cc1bb11c5 0x10b454a444b8896 0xb32467c62f079a 0xd3c4fe48d9909a) (w 0x86c47f891d125b 0x5224b8c28504f2 0x235a4bbc49b0116 0x2abc16683310162)) (q (w 0x9bc44048d78592 0x15cc13985949103 0x8024fec61311d6 0xb5a52cc1d904e6) (w 0x17242894a958b9a 0xfac23883ca954f 0x15bc2e4851a962f 0x175623285d49633))) (q (q (w 0x141c285824b03a1 0x2cf6270879c9677 0x4661df81190999 0x1be259fc0ed0575) (w 0x1c8c00b801b003e 0x2b0e4598ac2969b 0x3ec5a9c84d0595 0x2d5e175821a96ab)) (q (w 0x2d66307860b0476 0x17f40158659162d 0x2d6e15485ff0556 0x7e25aec10b05a9) (w 0xaaa5afc03d0066 0x424452476b8ed6 0x2d8618385fe914b 0x1ec0da827d03f9)))) (q (q (q (w 0x2cf62958b3c96c7 0x180a2f2c4770bc9 0x2d9618382a9044e 0x3fc166805108c1) (w 0x65c0cd8b0896cf 0x1af403e872a96d3 0x5ec0998055020a 0x1cba514c4691452)) (q (w 0x2cf43954b6b96d2 0x66c0cc82cc96db 0x2dc60be813296df 0x1af25b9c1110d79) (w 0xe842854b7581d2 0x2de629c872a96ef 0x247255dc33f1575 0x6645bb4b7b832a))) (q (q (w 0x11a44d94b77833a 0x211e07788469367 0x14bc3a68b770e85 0x2dd25bec51f0e56) (w 0xa6c16d81db01ae 0x6e401981fe96ff 0x2df4168803396e6 0x1745ba4b81816e)) (q (w 0x2dfc05b8b8105ae 0xb4c019405d8536 0xce02e8b7d016e 0xadc169c75116f5) (w 0x9540fd4b758536 0x2df45ba81d505aa 0xd4416a4b758066 0x2e435e4b7b83aa)))))) (q (q (q (q (q (w 0xd2c16a82f703b6 0xad40d98b7b0436 0x16b40198b75007a 0xa6c3a8819500ba) (w 0xb540878b728067 0x6e416981d506a2 0xcc14d82b90576 0x187c253845e8067)) (q (w 0x2e60f1898e80bb 0xaea019c0330e55 0x7c35e42b58b7e 0x24f2169c0170036) (w 0x2dba4c7c56f0b92 0x1abc2214b6f81f6 0x15ac253861a8887 0x14e431485d696e7))) (q (q (w 0x18b45bc85d696eb 0x25942d9819096f3 0x111c09b865a96fb 0x21fc03e80770d7a) (w 0xcc39982cd01e2 0x39c395819b0332 0xcc3998b6f0e12 0x76453c40338e86)) (q (w 0x18c42b7865094f3 0x21ae0bd886a96ff 0xc64186833d1325 0x23442b6431995b2) (w 0x145420a88f691a3 0x43403b81289327 0x1f415186bc95b3 0x77456c812905b6)))) (q (q (q (w 0x2dda35ec10b0b9a 0x1af43a64ad98a4a 0x1caa35ec72b15b2 0x2c1c197836b0512) (w 0x1af25c0c737030e 0x1d5a35ec737030e 0x2e0439986bd1452 0x2da4154873705f2)) (q (w 0xcc397819701c2 0x5d447a4a298336 0x23d63218751032a 0x1cda5b5c03316d5) (w 0xb4a47acb6b11ea 0xb4e3a884a10922 0x8042b889af11ed 0x77459e82890a2a))) (q (q (w 0x1d343a4872b09c2 0x2e0628f85250a4e 0x804586836905a9 0x1940a5805f03fe) (w 0x10541de818f11ee 0x14541cd838908da 0x138459e8453089e 0x264c3ce436983ba)) (q (w 0x13ba4d7c9af161b 0xda43a48b8393ea 0x2e040ce81970ea2 0xe2422843698eae) (w 0x6740cb874909de 0x2cf420a8514970b 0xb4c2368b8509c2 0x77429783690932))))) (q (q (q (q (w 0x2e045bb872b0e9a 0x1cdc0ce85ab087a 0xaa417c80c716d6 0x66c47a8757055a) (w 0xcc3978a29032e 0x173456c874c85a7 0xb4e47a875705a6 0xda64f78acf0fc9)) (q (w 0x1c2416989430e65 0xb4e0cd81991452 0x1cdc141863106d1 0x2dac3a6872b0e92) (w 0x1d440ca85250a4e 0x147c31685d686d3 0x2da439b47498b86 0x1cbc1b487570e92))) (q (q (w 0x1cda1b4c75f0066 0x1d7c2e18b6b16f2 0x1ccc19a8b068e93 0x1a6c10582090d7a) (w 0xc38480cd0cc6 0xab40638b6b0016 0xcc397819b032e 0x1d32001c7490eae)) (q (w 0xe6c2b5850916da 0x6740cc846100ba 0xdaa005c3430b96 0xa840ba872b1102) (w 0xd0c00580f11136 0x28540018b6f0e66 0x66c15482f90bea 0x1cbc0cb8751032a)))) (q (q (q (w 0x1d7c2d085df0066 0xb4c5b5873706d2 0x2e15082d68007 0x240a02ec63106dd) (w 0x16dc22941958742 0x67625c84d48333 0x136a104c2711301 0xf8c244420b881e)) (q (w 0x2e62e680b885a7 0x13321b4c2a1125d 0x188c3074489883e 0x179c15482f90946) (w 0x1d6c0cb819b0ebe 0xe019872f0006 0xd92019c62915cd 0x1f4099419782da))) (q (q (w 0xe00187428337 0x17d62b084330b39 0x2c2c004c0090e29 0x1af6311898e8d37) (w 0x271a019c5c90065 0x14844c447098a42 0x1cae2908a488e2b 0x27c2397c28d1459)) (q (w 0x14bc52c47338b92 0x1d0e0c689768e6f 0x29e23a4c53f162d 0x123c3a0474d8a5e) (w 0x1d462908a328e83 0x218a3abc3d9119d 0x39c4f4475b948a 0xc6631883188ebf))))))))) (q (q (q (q (q (q (q (q (w 0x27f2431c63114b9 0x16bc28d48cf8a5e 0x170c57645178a2e 0x143e14f850e8a37) (w 0x28ba009c4470025 0x16dc59048f587c6 0x128c30786131482 0x2a92497c0ed0652)) (q (w 0x184c2db84530082 0x3b419488a11482 0x6b415649438946 0x263e31288d492ef) (w 0x11824e3c62f1645 0xe844f4c44101ea 0x27c629c897493df 0x14224fec5cb1449))) (q (q (w 0x239e122824311ce 0x285602084f50731 0x137c512c3a10a0d 0xee421e89f49453) (w 0x3ec08f49f588ba 0x28be4068a50945b 0x184a519c5cb0b81 0x742193c563064e)) (q (w 0x3d422f4a418092 0x1a3436384ac9493 0x29663f3882714a3 0x58a52ec481099d) (w 0xa641664a7982e2 0x38c56a4acf81fa 0x119c0c9813281c7 0x2b662bd861e95ab)))) (q (q (q (w 0x20a2126c1870499 0x21ac18d824d0c62 0x2a2c15f81b30512 0x1c5a126c0e70636) (w 0x41438b4ae7820e 0x39c5474aed8212 0x14742a48986960f 0x7c010451d8b92)) (q (w 0x261e380801b002e 0x2352105c20b09a9 0x12743084b0b8c42 0x10cc24d84d6962f) (w 0x2c8e0b48ab89643 0x52c12f823916ad 0x8e60af88850292 0x97e06d87d50025))) (q (q (w 0x5a3eac5270771 0x27f221ac435085e 0x16ec2294b578c4a 0x13341f184ca96d3) (w 0x1926001864896d7 0x1962326c0030c99 0xc32746598006 0x195600186548c9f)) (q (w 0x1a42347c0030d1d 0xc34546918006 0x194e00186528d17 0x83a343c0030d0d) (w 0xc3f4420f8006 0x40e00181028fd3 0x3a445c0031115 0xc48d400f8006))))) (q (q (q (q (w 0x156600185589237 0x27ea34bc0030d2d 0xc55949fb8006 0x2bce0018af29567) (w 0x1daa46bc00311ad 0xc5ad476b8006 0x27c631a89f08007 0x2d6e32a868303a5)) (q (w 0x1abe16986af0d85 0x742361c6550d1d 0x2c402786550d06 0x2dbe33b81b096db) (w 0x14525bbc84305b5 0x2de627081dd0a56 0x7425c0c4290e09 0x2c2a5c2c68b0d02))) (q (q (w 0x171440e4b0b8b86 0x6c38b4b878b86 0x2e26400801f002e 0x2d325c5c6590795) (w 0x12962528b8d8926 0x2e3e210839d0771 0x5560a7815502a1 0x178c2f085511115)) (q (w 0x7ea5c8c5ff0c06 0x182a5c9c201006a 0x8ec0a84b958b72 0x68448a4b97847a) (w 0x121a5ccc517122b 0x20fa5cdc6890d7e 0x20fe15482ab0056 0x2e7611d823106e1)))) (q (q (q (w 0x1daa336c64d0cd9 0xabc07c8027043e 0xaa25cfc11d0246 0x12a43594ba18356) (w 0x7544784ba38956 0x171c16a82d911e3 0xb5447887da974b 0x2e9e459861e91e3)) (q (w 0xb2a3cdc5cd0f35 0x2eae1488ba981f6 0x2de25d6c2890eed 0x16447b4b798b9a) (w 0x2ebe294851480b3 0x244c1478ba90f51 0x1842894ba9856e 0x2ec62a585490a2a))) (q (q (w 0x4ca5d9c0df0e45 0x1a925dac131016e 0xb5c3d44bb78212 0x2b560728ad49773) (w 0x23625ddc5c90c2d 0x20d44124bbd81f6 0xb342d48934977f 0x2f0e06387cc9783)) (q (w 0x117a5e2c0dd0251 0x17245694bc781fa 0x153421e85c095a7 0x129c4a54bc98a96) (w 0x135a4a5c5490a9a 0x2ec447b4bcb8932 0x2f3629787769763 0x5bc5e7c28b0e01)))))) (q (q (q (q (q (w 0x203443b84fa97a3 0x152c2a38219042e 0x3ec500893490ef 0x14542e4882897a7) (w 0xc0c58b882497ab 0x2c5e2a6835f05f2 0x15240308bcd17a9 0x2f561ec88f70a96)) (q (w 0x2f362a48bcd0a2d 0x2f340f88aa71051 0x2f543bb854b0a92 0x2f3e0b48bce979b) (w 0xbe45604bd58e46 0x3ec325811c97af 0xbe41ad8bd70e46 0x1efa325cbad0f7e))) (q (q (w 0x1a925e7cbad179e 0x7cc0948109020a 0x1c8c0c880e7108e 0x192c1b28167179e) (w 0x1efc2e587a904ce 0x20a43f985b3175a 0xd7c5eb8bd4979f 0x16cc1338bcf06c6)) (q (w 0x2efa5e7cbad0f7e 0x151c2a682f90606 0x12b42618b90977f 0x16ac1d384770d6a) (w 0x193c220846108be 0x137c3ec82cd039e 0x1a1c363820f0d16 0xb1c46b43a78a7a)))) (q (q (q (w 0x6ac0d683a701fe 0xd9415482ab0662 0x99c3ec853d06be 0x2f3440b8291155e) (w 0x2efc1d3cbad0f7e 0xaa223bcbad0f7e 0x203427d81a7177e 0x2f3c3c8829108ee)) (q (w 0x20a42e587f30f52 0x2eb43df854b0a8e 0xa3c1488bb888ef 0xcbc27d81a70552) (w 0x99c2a5854706be 0x11dc5df8bad0f7e 0x222a35acbad0f7e 0x2efc3df4bb98666))) (q (q (w 0x12e430f4bcf975a 0x15242a6832f1052 0x1efc1338547162e 0x2f441b14b17975a) (w 0x2eb43df826717a3 0x1c8a5eacb171002 0xe9c0b687a916ba 0x2f541978bcf06ca)) (q (w 0x20343f98b171002 0x2eb43df82670d6a 0x6e435243a788ee 0x2cd40ff8109020a) (w 0x5bc38080df00fe 0x2eb43df826706ca 0x1ad40cb87228d6b 0x1efc13384b91002))))) (q (q (q (q (w 0x15242a6861f175a 0xde41d3879108ee 0x20a45d687bf04ce 0x2f2407889ac86f3) (w 0x2f3440b829b05b6 0xe845e946b58fe6 0x2f5c3258723162f 0x7fa325cbcd102e)) (q (w 0x13344004bc9834e 0x20a430f84a70972 0x15242a6832f06b6 0x4a415981fe979f) (w 0x59c07880fb0e46 0x1efc13383630596 0x1ea4325828f175a 0x1e443f983790d6a))) (q (q (w 0x1c8a159c477074e 0x1a940638077145a 0x1940f989a9057e 0x1a1c55a8ab683e7) (w 0x13b41988bcf0452 0x28940f98bc90566 0x192c147829f155e 0xde417c86b50f52)) (q (w 0x2eb43df853d0fe6 0x21dc29084df08ee 0x2f3440b83a70f22 0x18a42e185d683e7) (w 0x7ce0f988210567 0xd8a1bcc35516b9 0xc0434843a782da 0x7cc414447785f6)))) (q (q (q (w 0x192e1d08ae283e7 0x1ad61d480ff1345 0x1e420f9c1f30eed 0x1c8c1af8bbf0322) (w 0x192c23180fb058e 0x129c3f987a90742 0x185c30d85b30b96 0x205c13385490a9a)) (q (w 0x26a65d687bf179a 0x99c4d4832f17a1 0x7d428f8bad0f7e 0x2cd24d4c1f30eee) (w 0x26a2571c0d1020a 0x7ca4d4c1f30b22 0xcbc5934bc98b22 0x2ea43914bcf8a92))) (q (q (w 0xc0c3c882bf01be 0x2f3c133835f05f2 0x1ddc0fa8bad0f7e 0x20045e487f303e6) (w 0xbe430641f39352 0x99c2a3854d06be 0x2f245d687bf179e 0x7cc41289a91002)) (q (w 0x7d629c877683e7 0x20a24d4c32f157d 0x7ac27d41f383e6 0x7cc2a5854703e2) (w 0x2ea61d087f2957f 0x20325d6c16d1765 0x2f3440b8abf1392 0x1ddc3f981f30396))))))) (q (q (q (q (q (q (w 0x151c2a4859503e7 0x19543414abf8c52 0x2afc4144bb39676 0x2f260d382ae957f) (w 0x28920fac1f5157d 0xe6255fc8310b4a 0x113c22a85bf108e 0x4b25e6c3d301da)) (q (w 0x1f943bb4bcf81c2 0x2f460f985470c62 0x15242a685cb126d 0x1bc5d483be926f) (w 0x1fca5d4c41f0e02 0xd2430d84a7032a 0x1ea45e888170a92 0x2eaa0cac631126e))) (q (q (w 0x3245594937865e 0x6544144bd18196 0xbe415541958f7e 0x6560ca872297ab) (w 0xaa25c5c0c91715 0x286c5cf4bd78526 0x187c2d887f308da 0xd941b0832f0486)) (q (w 0x14f42a4854d0606 0x286e39181f50fb2 0x13945cfc46d1799 0x120450d879110ee) (w 0x17c432384cd094e 0x5b426784bf06b2 0x246a43bc72303ea 0x21dc3bb491b805a)))) (q (q (q (w 0x151c2a48597083e 0x286a43bc19503e6 0x133426784a70902 0x286e391816d097e) (w 0x15b436a8b030d19 0x1fcc4e48a290496 0x203426f8aa31552 0x5b43ec853d0a6a)) (q (w 0x1ddc0fa88210a4a 0x20360ca872310ee 0x15242978bb1154d 0x21de2e4854b07b2) (w 0x191c40688170eee 0x6542f88359097e 0x1cac32a464783ea 0x20043178828901b))) (q (q (w 0x1b3632986cc9763 0x2ec25e6c2950205 0x43c4af46478c8e 0x1c024afc4470546) (w 0x5b40b488010872 0x2ea621c8ba89763 0x1ddc29788170a3e 0x15240f985950b32)) (q (w 0x2e7c3c84bd98a8e 0x133c24088291436 0x1ddc29a8bd91002 0x16542cc841f1762) (w 0x7cc2a385490c8e 0x191e0fa8723032a 0x10941c58a47099d 0x291e32686949437))))) (q (q (q (q (w 0x2e7e136806d00d2 0x2f6641286231051 0x200426784810c15 0x107c5d888171752) (w 0x16542cc851f0a5e 0x191c412877717b2 0x151c2a4854d032a 0x1a420cac72303e6)) (q (w 0x11c42fd46478496 0x3e432c47238bc2 0xbfc2fe4ba981ea 0x17c47b4bb18bc6) (w 0x2f6e0b6814297b3 0xee254fc0f9153d 0x172c4a54bdd8716 0x1245e0494b9052))) (q (q (w 0x229a5efc0fb0096 0x1a1c33f4be188da 0x100c20383b897c7 0x74a5f3c38917cb) (w 0xc6c1b54be997c6 0x2fb606f819497d7 0x11525f7c17d0329 0x119c0ca4bf1806e)) (q (w 0x22925fac80117e7 0x20f43528bf780e6 0x52c0a881370076 0x84c24c80e108aa) (w 0x72c286483d832a 0x1f412f86a497f3 0x2fbc3bb8adf0266 0x20040ca8bf317da)))) (q (q (q (w 0x2fee319889897e7 0x18940c4849d0339 0x2fbc41e419d832a 0x864109819d065a) (w 0x2fd45f988291002 0x20040ca81f317f6 0x87c154419d9052 0x8662cf85088427)) (q (w 0x200634586650199 0x192c41ec1cb06f1 0x152c3bb8733102e 0x152e414894b032a) (w 0x2eda4a5c07d1789 0x2cd41948ae31072 0x2eb60ca819d175a 0x133a5dbc4a91115))) (q (q (w 0x107c240843b175a 0x153431185990c16 0x151c1ec83d30a92 0xf4e0ce84bf03e6) (w 0x80c0fc852f03d1 0x2b8c08486a50372 0x1c041ecc07f166a 0x6740f9821702de)) (q (w 0x85c1ec443b832a 0x67210bc19503e6 0x121421343d9933a 0x9ac198888a884f) (w 0x14f41b283610486 0x1a962a587a90fb2 0x2b8e134833306c5 0x1a9417e83050d22)))))) (q (q (q (q (q (w 0x12ac25484270796 0x10ec10b870107b2 0x1ddc1e9882517da 0x6743ec853d0f7e) (w 0x1e442a587a91052 0xd240bd8bea842f 0x1e4410b819503e6 0x3fc32742179052)) (q (w 0xf66198868a87a7 0x9b221dc6230c19 0xd8434a821f02de 0x3f4163864d06be) (w 0x2abc32581cf134a 0xaa40158877102e 0xa4441487d90556 0x1ddc10b854b0f52))) (q (q (w 0x1a9610b8bbf033a 0x6560ca81f31131 0x6520f9c18706d5 0x20a435287bf0c62) (w 0x1a960e786b4832b 0x121433d8b910361 0x1f6429e888b0d16 0x130c1b2453d833a)) (q (w 0x209429e821f16ca 0xcc4199861b0c46 0x129c1488549065e 0x291c136453d833a) (w 0x87c0b780ff01fa 0xd8447482cb0482 0xaa4015853d06be 0xa4441487d90556)))) (q (q (q (w 0x12ac10b854b0f52 0x6743df81950952 0xc0c21d8824833b 0x15343df819d05f2) (w 0x67610b88290a8e 0x85e123824f0a11 0x6741a486310c35 0x15244148195094e)) (q (w 0x6760328a7c832b 0x1fca21dc187179d 0x21dc4144195832a 0x65429288170eee) (w 0x2d5a0cac1f51042 0xea423041f58972 0x16aa29ecba90cb2 0x12e44e3447588ea))) (q (q (w 0x15261aa86bc8a8f 0x1f122a5c5530bf9 0xcd22a6c79903ea 0x178c2fe46b58d3a) (w 0xc2c10786988e03 0xc040d582ae8617 0x152e182854a8d33 0x1dde2a285430b55)) (q (w 0x1e462f386231141 0x14a42b784e1154d 0x1efe2e582de8f53 0x2f5a3ecc3230f31) (w 0xc8c1b847f385fe 0x20861f48602902f 0x2782412c05b03cd 0x156c44482f91792))))) (q (q (q (q (w 0x18ec31e87b69053 0x172c1a18a0a90ef 0xb5a444c7a30f72 0x2d244cc1a30342) (w 0x3f423040b581fa 0x27862b78bba9143 0x1724270856f175d 0x291e2da84f89417)) (q (w 0x263e2e4857b131d 0x27fa53ec52909f1 0x138453e49ff81fa 0xcf60ca833c94fb) (w 0xcea10dc1950435 0x654376433b832a 0x9660ca82588ddb 0x1942483c195120d))) (q (q (w 0x6544754651832a 0x24760ca891c91d7 0x25e2186c1950619 0x65447e4979832a) (w 0x265e0ca899691fb 0x22aa4efc19513bd 0x65445948ab832a 0x267e0ca899e9167)) (q (w 0x274a4e7c195139d 0x65418a49d3832a 0x278e0ca89e2862b 0xd323edc1950fb5) (w 0x65400b434d832a 0x228e0ca88a2802f 0x7a00dc1950035 0x6543d9401f832a)))) (q (q (q (w 0x9760ca825c8f67 0x2a0a53dc19514f5 0x6545434a83832a 0x2a060ca8a80950f) (w 0x25fa54ec1951539 0x654549497f832a 0xc660ca83189527 0xa0a431c19510c5)) (q (w 0x6541874283832a 0x2bde0ca8af6861f 0x2d62140c1950501 0x6545614b57832a) (w 0x22060ca88809587 0x25c2467c195119d 0x65421a4971832a 0x8e60ca8238886b))) (q (q (w 0x2dfa435c19510d5 0x6545d24b59832a 0x2e460ca8ba696ff 0x24525ccc1951731) (w 0x6544784915832a 0x24058866c832b 0x1d84505874e8cdb 0x1b82478c1a10e96)) (q (w 0x5c39e4ba5820a 0x2eb608882d4974f 0x2a9a5d7c3330d1d 0x269c3734bbb8ade) (w 0xc263298308934f 0x2efe00b801f0dcd 0x9e44d0c5731341 0x7c3704bc583c6)))))))) (q (q (q (q (q (q (q (w 0x7c00d86e897af 0x14bc58c4beb802e 0x2d9e1488b6697db 0x186c506857712f1) (w 0x2fbe1a486310512 0x2fce00f801b174d 0xdbc1ba827b0679 0x14d40db87d697eb)) (q (w 0x2fee078812c8faf 0x5400c81a1134d 0x6524d3c01d0346 0x18625fec10b06aa) (w 0x42c1aa88730b72 0xf1c2564bff8b96 0x22041b543c38786 0x218c44943c78676))) (q (q (w 0x5c00f86c890c7 0x300e44083729803 0xc74545862710c5 0xdbc19c888090c7) (w 0x22044f94c0586ea 0x27ce602831113a6 0xc54602c3571639 0x30261ab821a980f)) (q (w 0x16e414e888d0c3d 0xa840a982f69817 0x2cea0cac1950436 0xc0c30142f7809e) (w 0x303e2d182a8981b 0x2f5e00b801b17ad 0xd7a608c4e9107d 0x304e154883f043e)))) (q (q (q (w 0x305617d83010d1d 0x118260bcc0f0bfd 0xaea60cc0ff0746 0x13ba60dc1a3033e) (w 0xd5c4fc4c1d89be 0x307e15d83150b66 0x135a131c35704c5 0xd5c56c4c2182ee)) (q (w 0x15ac30d4ad98b92 0x188c60388669847 0x309617e8360980f 0x55c4758271014d) (w 0x309e042814902a2 0x2942614c097014d 0x19c0904c2b88e2 0x34406e871680cf))) (q (q (w 0x9cc13f821a985b 0x22409c821a985f 0x30c647581510296 0x86a619c1bb1225) (w 0x2cea1a5c3510696 0x2cf440e4c3589be 0x9bc13d8194986f 0x30d20cac34306da)) (q (w 0x12f45034c358cfe 0x26c0314c398976 0x4dc11c406383ae 0x68445f87348137) (w 0x3a437c42398346 0x12f45c44c3b81ae 0x1dc0314c3d8976 0x2e861808ba080c7))))) (q (q (q (q (w 0x14bc2b7827f0b29 0x300600d8c00987f 0x86a5dfc01b177d 0x7ac27e43398672) (w 0x14bc3ce41f183e2 0x74a620c79b0b7a 0x2b3c4ff8c43848e 0x311e0ee8a94988b)) (q (w 0x52c1e3c139078d 0xfe414380909893 0xcec624814706d6 0x76c5d643f9878e) (w 0x8be03b822e975b 0xcea04dc1050135 0x2ccc1ba8c4b84f6 0xc4444089ce9667))) (q (q (w 0xcfc19c49cf8642 0x43c08887168673 0x313610f8364867f 0x26a627c3e30771) (w 0x89c154409b803a 0x314e21684d698a3 0x242c10d4c558c76 0x19144624c578696)) (q (w 0x1e6c3a74c598682 0x156c5234c5b8346 0x6c2523cacb0a6a 0x317615682ab044a) (w 0x9620d7c10b035d 0x43c3f04c5f8216 0x264c28c4c618222 0xc22631c5311327)))) (q (q (q (w 0xce445843098452 0x16602c820098cb 0x98420a821b04fe 0xb5429888430f3a) (w 0x171c16d82a10b7a 0x23ce29888f28f3b 0x1c0a499c1b71265 0x4243f04c6780de)) (q (w 0x22541fc4c69820a 0x145241cc31b1072 0x12343c248958ae6 0x31b6240860298d7) (w 0x24b610d88ff1259 0x1e1248bc16f122d 0x12dc62a4c6f896e 0x31ce25d878498e3))) (q (q (w 0x284263ac16b0e05 0x18ec5654a1180ea 0x156c29a84fa98ef 0x6ec194899a98f3) (w 0x307e60f82be9337 0x1ae263dc1050dcd 0x11ae23586b98a72 0x2dd263ec4a71061)) (q (w 0x24744964b758b86 0x31fe03b86e2925b 0x320603e80770dc1 0x320e06f891d057d) (w 0x2cb260fcc1b183d 0x6cc10d4b2d8b8a 0x321615c82bf053a 0x9f45084c87923a)))))) (q (q (q (q (q (w 0x32260e685089423 0x21222bfc57f0c3d 0x126c6354c8b82d2 0x12c425a87848937) (w 0x32362708c7898d7 0xcea639c4bd18e5 0x15dc3284c8f8ac6 0x162328c979063e)) (q (w 0xa844218415185e 0x1660ee879b1882 0x2466181891911b9 0x318a5d2c1091749) (w 0xd2c5bf4c4183ba 0x324618187cc98c7 0x31ea649c5af09f9 0x4143714c7b8212))) (q (q (w 0x262c1c14c958212 0x325e1988bb89317 0x1b820f4c25303d1 0xdaa64cc10f0222) (w 0x14dc2ed4c9b92f2 0x327e1238696993b 0x1b342ab4ca1859a 0x328e2b589bc8d9b)) (q (w 0x1e12485c34f1215 0xd4416f4ca5885a 0x32a621984da994f 0x310608885c71881) (w 0x5225a3c4b9168d 0x6d41a54cab8276 0x32be1838c9e995b 0x1eba5fac97917e9)))) (q (q (q (w 0x25e41ba4cb18066 0x61c5fa4cb3830e 0x32d63408ba297eb 0x2fd41a3826f06e5) (w 0x67c0d081fa868f 0x32de183869697eb 0x1b0a1a3c187068d 0x5bc4ce4cb9839e)) (q (w 0xab418081b09977 0x9c410d4cbd8556 0x19e432e4cbf84fa 0x2ebe1988bae9983) (w 0x17242bd83571279 0xc4419d8c029987 0x2cce0bd8b330642 0xc5c4758c2f0af1))) (q (q (w 0x10ac6178b489807 0x10ae29a855b1806 0x16f415088950435 0x2d262e6834b05be) (w 0x652185c2250615 0x24920cac9f30bce 0x3ec5884c038be2 0x331e21483be998b)) (q (w 0x1cd463d80dd184d 0x42436d40dd80fe 0x23ac12e4c27820a 0x12f45df425d8e9a) (w 0x23ac307474d8976 0x158c25e89e29993 0x23ac307860d094a 0x129638585e71536))))) (q (q (q (q (w 0x2cca665c19f18f1 0x312c1b74ccd8e8e 0x333e0ba8c4b920e 0x273e0c189cf1895) (w 0x135a625c2551145 0x27e2668c413081a 0x105e2f38617082e 0x53a669c0b705b5)) (q (w 0xdb20a7c15102a6 0x8020a9c60d191e 0x2b4a1b6c8b91102 0x2fd459948b98af6) (w 0x323e2bd851495a7 0x23da646c1bb1919 0x156c206871d05e6 0x15cc2cd85951732))) (q (q (w 0x24541448bf513a6 0x22e2179c3110642 0xcf64e98321067a 0x226245cc5210ee5) (w 0x158c61f4cd58682 0x86c48a8c8e987f 0x14943dd4c8f8b92 0x24542be851499af)) (q (w 0x17a42f58a070436 0x28222bec7390b5a 0x86a66cc56f0ae2 0x29943098cdb8ac6) (w 0x337630785b50bd6 0x260266fc34f0435 0x44447b498184f2 0x78c63885171692)))) (q (q (q (w 0x2dda670c8eb02ee 0x4f423f4b778b9a 0xda61b4821a88ff 0x2b0a671c5611411) (w 0x2b0e475832b0aee 0x124e2f484930c21 0x145a604c34f1811 0x15cc6704ce58396)) (q (w 0x2baa670c8eb0656 0x129c4fe4aeb8a52 0x1bb61a586ec99cf 0x27f2674c4230999) (w 0xd2c1b44c3d987a 0x30021b4c6110ace 0x12ec5f545678976 0x33b6149888a99d7))) (q (q (w 0x329e2e681e3194d 0x1ec263dc10b18f5 0x18ec2fa47b18c4a 0x151e0c085468beb) (w 0x2992665c1a51995 0x88c2ac4a658b9a 0x2e462e58b908ab3 0x321a05ac2990169)) (q (w 0x2a2c6424c879836 0x2b0e3118ac29517 0x96261ec1f51879 0x16cc6054c1b9836) (w 0x239e0e688e69817 0x31121e3c175078d 0x189c0ca4c45800e 0x1662978058832b))))))) (q (q (q (q (q (q (w 0x15f2252c6230949 0x5d4624457d8b6a 0xfe60ba83f89893 0x372328c6310ca1) (w 0x14bc12e40dd82e6 0x2c3c0088aa484bb 0x18442df845309ee 0xafc25182b90b72)) (q (w 0xe62587c32901da 0xfd42ee84f3007e 0x182c23285b1089a 0x18dc4c185ad092e) (w 0xfd64978942807f 0x2d22eec5231451 0x5cc50840b58882 0x250e0d18c0a925f))) (q (q (w 0x20e204dc0d10135 0x18fc4e740d182ea 0x194619186509073 0xda206ec10b01b9) (w 0x17141be436991d6 0x27e44c78b5686fb 0x273e1a78a7a931f 0xb5a508c40d0a25)) (q (w 0x17ac66d4c0b8696 0x23ac309c60f0c26 0x17ac499821a990b 0x31e21b4c3690b6a) (w 0x5a45984cdb8376 0x16b42dc82de99df 0x31be2598c6e99e3 0x98c10d88eb14b5)))) (q (q (q (w 0x3212131c6231216 0x10545ec4a5b980a 0x2de65bc8b3d00b2 0x26fe1a589bf18ad) (w 0x179c66189cf0d79 0xf744f14bd98c46 0x170c46a85750aee 0xd5c2bf46218c42)) (q (w 0x10bc26b457f897a 0x2d5c12a859a885f 0x1ecc00f8ba698af 0x2a2a3d9c4b50962) (w 0x22e43b84ba7862a 0x33ce29387709173 0x33d62d785bd05b1 0x188c35e8c3f1165))) (q (q (w 0x30bc47c8c8e987f 0xd3c55384bb191f 0x188c35e856f11da 0x6943994cf78bce) (w 0x148440e4733987e 0x14944044c3f9026 0x282c0f587e49013 0x1f962ad8aeb0c46)) (q (w 0x332c2ad849d119d 0x42c67a4cf98c76 0x33f629287fc99f7 0xd9413389090b39) (w 0x33fe292878c9213 0x1b8a680cac31039 0x14943d24d038222 0x341e06f8c869a0b))))) (q (q (q (q (w 0x86a684c5270ff5 0x202218ac3151406 0x15bc4dd48098a4e 0x26ee0d081a50ec2) (w 0x20fa501c5b50c1d 0x1de2685c20705f6 0x338466e4d0d8c6a 0x128c5e28c8499c3)) (q (w 0x125c6704bc58dfa 0x343e2e68169178a 0x1daa456c4471159 0x1a6634c82af035a) (w 0x1cf23b5c6370ba9 0x127c6004d11821e 0x128c1624d13891e 0x345601e8454858b))) (q (q (w 0x9d61b882751145 0x339e2658ce70ef9 0x1f262f387c910a5 0x1bb467384810efa) (w 0x1cb43b2811d01e2 0x128c191827499cf 0x1cb43b386ef0682 0x345e0b5816d02ce)) (q (w 0x1cd437987d9133d 0x5b40b58d170f32 0x158c30847d999ce 0xb6a4cfc6ed11d6) (w 0x267a673c1a30342 0x1cb437682110b72 0x267c439877c933f 0x1d9408e80f10946)))) (q (q (q (w 0x345e14782de933f 0x5b43ec863d0ecd 0x78c68b47d9933e 0xc844e982ab0672) (w 0x1c324cfc5cd05f2 0x158c57e47d98fb2 0xd845ca88969a2f 0x125c68b82f90476)) (q (w 0x339c3b3876f0dda 0x201a44bc5cd01e2 0x1dba5cac63b0c46 0x1d943ec88970c76) (w 0x339c3764897823a 0x3ac0a84ce78b9a 0x18ec68b4d19810a 0x1bb639686ed0656))) (q (q (w 0x4ec0ab84350151 0x21407580650292 0x1bb40788af1023e 0x1dbc0b484970dde) (w 0x225c0b387d90ece 0x2640b141578eca 0x228c0f18cf0886b 0x1dba376c3710c1e)) (q (w 0x68467847d98fb2 0xb7a376c60f0dda 0x1bb44cf81a30342 0x1bb607883410b9a) (w 0x18fc24b82751261 0x47c1a083230e5a 0x18fc24b87630dda 0x55e0ab87d90306)))))) (q (q (q (q (q (w 0x1bb61b78c4b06e9 0x55e38681570ec9 0x1e723ecc53112e9 0x225e0ee850318b6) (w 0x7ec5c982370391 0x228c118834a9147 0x694270861105ae 0x225c62085b50b7a)) (q (w 0x8c60ee85cd0a62 0x19540d6855b101d 0x158c10d823f182a 0xa8430882ad0556) (w 0x173416f8cf1051e 0x1f043ac87df103e 0x2e4c1aa882c9727 0x77407880f501f2))) (q (q (w 0x83e10786a09727 0x1f040b68b930239 0x8c60ab84a30462 0xa3c486895505bd) (w 0x95410d46a18556 0x69454a82eb04ab 0x7ec620822d0b7a 0x24360ee8531112e)) (q (w 0x5b40ee85cd0d41 0xabc0d3890d0f82 0x8c60ab823105f2 0x1d1c19f8b630695) (w 0x16f416b8c8b0dfa 0x14c43ce8c4101e2 0x8c440187470f6e 0x8c60ab81dd0b9a)))) (q (q (q (w 0x55c11889f10f25 0x1eac31a88f28463 0x1f62118c1570462 0x10b4538433f8c6e) (w 0x9fc463860b0bea 0x173466e8b490476 0x125c19f875903ba 0x472305c52f01e2)) (q (w 0x1f043ac84bf1a1e 0x2c3219fc33f0c16 0xcfa305c1dd0b9a 0x1b44a6433f8a5e) (w 0xcfe31d833e8c6f 0x1eac2e285310ed5 0x8c60ab8231067e 0x7e219fc6390fb1))) (q (q (w 0x11b42288037149a 0x16fc150888116be 0x276416b810f18c2 0x7742e6889d0682) (w 0x8dc0fd46a18eb2 0x16e41b383390c1a 0x27cc0ee879b05aa 0x20e419f86a0846f)) (q (w 0x23ca19fc33f0eb2 0x8c419f87ab0c72 0x64305423182ae 0x128c19fccdd1406) (w 0x99c55643678b9a 0x2f12305c3650246 0x182c0b681690e8e 0x1e5c0ee82af034e))))) (q (q (q (q (w 0xd9c17c87c50e66 0x156427643678e66 0x244438383df04d2 0xcbc4978cd9074e) (w 0x33c43aa86e30a2a 0x204c0d381b50b6a 0xda40fe86110926 0x22bc108827f0ac6)) (q (w 0x17342f887611692 0x3c417d84a303ba 0x5b40918065023a 0xe9e5e4860a86d3) (w 0x2e540ee816d06d2 0xa2c4d043698c46 0x5a43a386fd11d6 0xabc0d3860b02da))) (q (q (w 0x1e5c0ee836905f2 0x55c11883670c46 0x8c60ab83671486 0xcfe2e68497067d) (w 0x7741d382f90c76 0x16d40d28b5686cf 0x99c0fe89af06d3 0xb7c653832f06be)) (q (w 0x145a1d3c1dd0b9a 0xe6c0fe84d70b16 0x21342308065094e 0xe9a249c5a9023e) (w 0xa3c0d3849301e2 0xcfc17c82ab055e 0x59c31d81dd093a 0x18ec670433f86ce)))) (q (q (q (w 0xcfc24b87310b9a 0x8c611881570a9a 0x55a19fcc150d31 0x227a118c2310a5e) (w 0xd9e0d68977071e 0x8da1d3c3ed0731 0x59c08e80f1133e 0x65211bc63d13e6)) (q (w 0x6562e68cd5067a 0x14bc0ca82370f2d 0x55c2e6823119aa 0x8c624f874c832b) (w 0x172431284b9131d 0x8c41b442378bce 0x33dc35e8a9b11da 0x1ebc2f385c90c46))) (q (q (w 0x55c0ca852f0e6a 0x11e433a8134832b 0xa4c155413588be 0x1c4439987288463) (w 0x2f8a0abc19502ae 0x8941ad81d30f7a 0x1f34170824700d2 0xb2c1668a2d023a)) (q (w 0x65607d82911106 0x1e2411bc49d046d 0x1e5c39880fb1622 0x55c28181950f02) (w 0x2d409a867e832b 0xb845ad81d30882 0x1f34123806900da 0xa445d582cd145a)))))))))) (q (q (q (q (q (q (w 0x4d607d82c1000a 0x140c09a89d10f2d 0x1cf20cac19502ae 0x3644a9433d81b2) (w 0xc0462682ae86d3 0x124e2f3872888f3 0x124c30786230e51 0x55c3e682f90946)) (q (w 0x118a0abc1950e1e 0x65607f82cd00a2 0x23da249c4a31991 0x146428a84150036) (w 0x17a422989150726 0x13842d685b70bd6 0x44456644158a56 0x9cc2b98b490b36))) (q (q (w 0x337412e8c850656 0x128c0ee85cd0a5e 0x6c00f838084bb 0xcae1cb839307ba) (w 0x2a0400f838508a5 0x12761ee801b002e 0xd822a6c2731145 0x11b4227455982da)) (q (w 0x1aec08b841a8c17 0x23ac2c186108c1b 0x16dc2dd88950a2a 0x63c376463997c2) (w 0x1a860bb8c548ceb 0x239235dc3e10779 0x1dae25185e9088a 0x321446781d90a99)))) (q (q (q (w 0x1536297863b19f2 0x18fe191863f0ce9 0x124a33ac1f50ec1 0x1df23cec5e71986) (w 0x153625187610a9a 0xf142b084b10939 0x172439d88ed0f62 0x2e54063854d0bce)) (q (w 0x201a2a6c1570946 0x2e542a687470f3a 0x25c1ab82648a9b 0x30c42bd81d904e2) (w 0x10f45f047d982e6 0x227e14888de913b 0x14bc0ee863904b9 0x128c2a487610b9a))) (q (q (w 0x31c2a684bf0efa 0x28fa12ec54902ae 0x22745b345498802 0xb341238b5b097e) (w 0x1ebc07d82911756 0x32406580c70a06 0x974002854d02ae 0x2eac11c879c82af)) (q (w 0x1af4476832f02b2 0x55e0ab85e70c46 0x55a0acc8f30ef9 0x1d1c3ce415786fa) (w 0x97625e8b0a8473 0x12ec25e849f17e5 0x1af44768a9b16ae 0x17242f387310c46))))) (q (q (q (q (w 0x55e0ab879706fb 0xe6401d80370151 0x18e621f845e8a9b 0x2432486630199) (w 0x227401582a8913b 0x231e2208bc69147 0x1ca2467c1731861 0x110422f48eb82ae)) (q (w 0x1292336c89d0cda 0x129647585c902ae 0x1bda054c0950151 0x7c1ee83850702) (w 0x1d04219801b002e 0x119c24b84db0416 0x129437bc17d0c76 0x23ce508859691d7))) (q (q (w 0x1f32486c02b1139 0x245614888a39146 0x186a4a9cc2312f9 0x344c25d885b111e) (w 0xd245948a971802 0x30e46028492911f 0x274439c85e7152e 0x128c0ba86ec92ab)) (q (w 0x263e3b086ed8646 0x2e0a4cfc42517b9 0x30124d0c43d0b4a 0x1cc45f9821b0976) (w 0x2ca418e83210622 0x218c44743118692 0x216c2478bf307ba 0xd2454b8b290622)))) (q (q (q (w 0x16e40d982b68623 0xa2444981530676 0x1e5c3b0877d063a 0xd3c59441538622) (w 0xd3e53d8a070643 0x6941ee84450b81 0x16a4418485b8346 0xe1417685c090c7)) (q (w 0x7c00b801b0436 0x2ca425d84e307ba 0x2cbc2f38af90d7a 0x12f4310488f8b86) (w 0x223c5ab885b07ae 0x179c1e287c90c1e 0x18862e18b2f152e 0x188212ec57504b9))) (q (q (w 0x2ec15246218946 0x2d5a05dc5c108a6 0x2c7a152c5e706ae 0x17a4195488f8946) (w 0x1462449cacb148e 0x1bc66349af91be 0x114c063882893e7 0x280e54b8c3c9053)) (q (w 0x28463be84b10ed5 0x315a521c4b111d9 0x15d42e4861b0a76 0x10b424b87b1096a) (w 0x15845088c010efa 0x214c3be453b8c0a 0x1cb429d4605892e 0xf143be453b8c0a)))))) (q (q (q (q (w 0x12f46024605892e 0x13942f888608f63 0x184e4e9861290c3 0x20c2508c7470dd9) (w 0xd245944a47887e 0x137c22289ec94e3 0x1af459487fd1712 0x2a5c3a380e1054a)) (q (w 0x1fec68488530a9e 0x182a4f6c8070946 0x31c6428b2f0b62 0x183c17c87470556) (w 0x1e843c482910bce 0x2e22501c3f51406 0x2a06449848f093e 0x24cc61785790435))) (q (q (w 0x14d42ad85b50bd6 0xcbc0c188168af3 0x16b444748179756 0xc7415b488f99aa) (w 0x2bf254dc19f0346 0x2b3624b887b19c6 0x1d0442785610939 0x1d0456682f91786)) (q (w 0x86a3a0c49708ce 0x12c423e82ef180a 0x1f245a68acd888a 0x1d043948a9710f6) (w 0x1bdc3874741892e 0x12c44fc47418e82 0x1f242e588b3169a 0x125c3948711152e)))) (w 0x186a3a0c7410dee 0xbbc10d8577126e 0x24de22284b108fa 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,170161456337575601869779096912309474443270),(2,1491011),(4,548888),(5,1107989974488637606),(6,1148555359906676919),(7,2435204416456364179460),(9,125358822563987),(11,119860593524869),(13,119860593524871),(15,119860593524883),(16,657604719426961424),(24,7674638256168252850309),(25,17114800359),(31,16980582625),(39,468430992672219143),(44,1040432130579251350),(46,1148524020603781280),(49,7305698876042773708935),(51,144128933447737351),(64,756695457309204614),(77,999920074293977235),(84,7674566190327542120583),(90,391843405895991315),(92,8781695141208258961583),(93,5071211535724672334564730135298228),(95,118761350267033),(104,869294245227544724),(110,76472675419210187302641718),(113,7969808679346279424133),(121,34088551653395),(129,25994340335139282386731012),(140,31435650401713008331137047),(154,3763527634444456501268),(161,562985691710398496),(167,990895282249171084),(169,140754468479028),(170,1004423675800354956),(171,9335092931777203462169),(172,140754536046823),(174,1107986124788383891),(200,99517749035161),(202,423386197420032007),(203,436884902009765913),(204,138003474841748),(205,7969754636150751002757),(206,108311090102342),(215,1013428675696337044),(216,1315106069726666756),(226,810742502202318980),(227,8412530547011919970436),(228,1026919682631049348),(232,1324087980348203014),(233,1324114368627269638),(243,1035923583082487942),(244,1035927981732978822),(248,8449626707038779547815),(249,869299194305052825),(250,140204712927415),(260,7674633757517434462344),(261,9445746396616225054880),(263,3910993502292410744876),(265,270245118056210477),(267,468430992672546863),(268,554003234286264358),(269,102266259734690),(272,563017030409003053),(279,761196308224704647),(280,32989308690452),(283,1148557008704381090),(284,9445881522747994800224),(292,30239925592079),(294,106115020169369),(298,860289795288826018),(300,9076622342513583374484),(301,999899734335553686),(302,140204713124047),(303,118759403888787),(305,9408979010354259689622),(314,5192923322692747408753945948192913),(320,9445602263833949520017),(321,1148544911525945506),(338,9445881522747256332450),(345,17114800360),(346,116010624778388),(354,140754468831425),(361,1567320846287716433),(362,104465886920854),(366,1121500773102297223),(377,5192923326320926833658784505430040),(379,88859885128367218314625047),(388,32947139582506186584784942),(389,37480611406061045989883941),(390,869298644079460514),(391,140750441693329),(392,1153061709319512116),(394,77380587498728999716487330),(396,1148524019999588512),(400,140754602811579),(403,1153060607593193645),(405,125908712800453),(412,869299743725289634),(413,106115691282594),(414,810729855536627764),(415,8194355953691415560143200380420102),(418,495453140528439366),(419,9445881489758484709529),(421,105015642783906),(422,1148544910854791304),(423,348491518001475296417444019626290676252736),(435,468429890140667909),(436,120958896832659),(438,8560158547195238596744),(443,80273342496835),(444,140200014823577),(445,140204712902839),(446,1148557008704012340),(448,887298196832829572),(449,896305396087570564),(450,950348591616016516),(451,124804368744580),(456,1459221259950268420),(460,125358017388676),(467,125358352932996),(469,15436726471),(470,14966907031),(471,15436669062),(481,192420978090061),(482,140204712960220),(483,7121289983751175291035),(485,15053020595190753755202),(487,923326993851793540),(489,119989097627488584571437060),(490,932334193106534532),(492,119687567144360528807575596),(493,986377388634980484),(494,119860593524899),(504,1153052362061488304),(506,17181941941),(508,58337607546889627984101508),(522,626473528497010444405973524628),(523,9445881522749001294014),(525,5839020054),(531,563003284902903825),(533,9445872502352989462690),(535,77379554490089513927573649),(538,8191286718314249896081),(541,118760209064086),(545,262470492332655769768214151186),(548,201218077605927),(549,8560320698775277699221),(565,136904298537113),(570,441403896880578610),(571,15089914069593136472110),(572,292763115857379348),(574,9408852908469007302810),(575,9224371956933029675195),(580,114905475432480),(585,1153060609606402210),(589,1117016417478754424),(590,8412706209390170570900),(594,1139537711398584407),(599,2535563673064743729522496907083842),(625,15436906723),(627,37782953708079925550268453),(647,1031423831812808851),(651,1071984270166769830),(653,17114800357),(654,631419243840446821342454792354),(669,77380587624855631228805288),(670,1012666085185398941849200246788),(675,140202833838225),(676,307041169708493862059874246722),(677,563017030409134125),(678,68916446482411162749247630),(683,1639370194458083372),(684,436884902144081945),(691,1148540514352070824),(692,1135037413527748780),(694,201218077605934),(700,77380587638366978658607266),(702,5132071145749814730407088525484096),(703,1148555360443424943),(704,1144045712428351662),(711,9445881522745243000943),(713,9445804950009323200717),(746,1153058410315186401),(748,140754200477849),(750,60480052568151),(754,1837536825943253050),(761,4612172464368527114300),(762,1139538264174731440),(763,1031427680908943508),(768,4612235513113438953532),(770,139103590686888),(771,9482765972356721836180),(773,9150593987836841754772),(774,468422194498838549),(777,9445872497404247654562),(781,1153061708313116862),(782,68916889132202542184530068),(784,140754603188473),(795,29139205824517),(796,51683154124822),(799,1139534415548391586),(803,15089936610131060293671),(804,1751936540138848260),(805,468430992404308006),(806,1769950938648330244),(807,1787965337157812228),(808,77077581316609641717039266),(809,1751958533056086060),(810,1823994134176776196),(811,3318039),(812,1842008532686258180),(813,7748447747163028619411),(815,3318025),(816,3350797),(818,3252501),(819,139102718148789),(820,3318037),(821,3350805),(822,28412966737620186494451716),(823,140200014692391),(824,139648245604404),(825,3350807),(826,139103321907363),(828,3219749),(829,3252517),(832,3252519),(834,3350823),(835,1769972931565568044),(836,14352044320389790793794),(837,1783483730447679532),(838,14499618272979467206722),(839,1819512527466643500),(840,1842030525603495980),(843,3910998008641286946860),(844,2150185501824687082370019671310342),(845,5839020087),(848,1139534415682830543),(850,468430991934283783),(852,3252549),(853,3318085),(855,307041169708493862060008505410),(856,14942340130748496445506),(857,14610298737421724516418),(858,1765446242529656878),(859,3219805),(860,136904298922153),(861,468418896635412488),(862,140204712976574),(864,80273342496875),(865,262463237744553761983627837444),(868,92368775725188),(870,32947139744644019507281964),(872,2990405),(876,1026900988382969956),(877,864771401797632064),(880,1134987379439861884),(881,139647775719556),(882,80273342496854),(883,819735405523927094),(884,1035908187637710950),(886,140754468479138),(891,16980385945),(892,684627416702812184),(896,68726724984891),(900,544992186539229222),(906,544996034964398118),(907,1008886589873487968),(913,68726725271643),(917,544992186538844167),(919,140200686092433),(921,1148557008704037033),(923,127005338443912),(925,140204713017569),(926,810728206269186100),(928,633901773084934046833144250392),(929,1013422626436186257),(932,15053034108739421585474),(934,1148540514217672758),(936,544994935452770340),(938,54429382639636),(939,9408974512256620175567),(941,990897479460094016),(943,66498889887485050399801476),(949,16980361435),(955,7181320242),(962,1117012568181407864),(968,140204712886453),(973,1040432131183288470),(974,1153061709319823522),(980,140203236565190),(984,140754602811567),(985,9408852910117267865652),(991,9408695262138332397718),(996,1153061709319733421),(998,32989040254996),(999,544996034964373574),(1000,99516809379987),(1002,544991085618315332),(1003,125909249401001),(1004,631425893117021212385293271185),(1005,9408663734191759048854),(1006,1035926876180766772),(1008,1116972980930379896),(1010,1148557008704413865),(1012,14647138180723541983236),(1017,68723436593188),(1024,262460819450183656762079592452),(1028,126459139006569),(1030,1002768005627685544232784904196),(1035,5192923324203904620166305114660889),(1040,563000536124137532),(1042,1035923583082487951),(1044,77380587539282839255679029),(1048,56631157776466),(1049,463924093772251215),(1050,139105000063164),(1051,139105000063037),(1052,1139534413736255650),(1053,779213455983067284),(1054,140200014716967),(1055,247607957346947703477347958790),(1056,113260906021007),(1057,1071984270166614182),(1058,391843406298685460),(1059,99517749076101),(1060,17593863946257),(1061,67624126308374),(1062,51682885394454),(1063,9445872506202152960148),(1064,34088551882774),(1065,1153061709319864540),(1066,84122774044758),(1067,1153060609405583580),(1068,1013428673683046536),(1069,1126035160598937763),(1070,990910679371653273),(1071,1116981226327769152),(1072,1153060608197492904),(1073,56631157776435),(1074,936832844864536709),(1075,140204712886460),(1076,1148557007965921461),(1077,7121289985950399873177),(1078,54432134520902),(1079,12953575478),(1080,140200014823574),(1081,140200014921878),(1082,1153061709319864508),(1083,141304223498304),(1084,1031424932129874068),(1085,1148557008301686972),(1086,855768601864618126),(1087,84122707067016),(1088,869296994543542434),(1089,30240126828564),(1090,999883789940473998),(1091,16712130646),(1092,77078356079876674463203382),(1093,262470492037476332793191841836),(1094,1148549309102653602),(1095,1153060605781270691),(1096,12617949331),(1097,9445872502353862181033),(1098,9076843046387410395302),(1099,1121523313090568342),(1100,135252682399907),(1101,1148522370866495638),(1102,108097937136992260),(1103,91812912341014),(1104,391858252256043027),(1105,18135916674785815323361286),(1106,972861642084778119),(1107,139102718148756),(1108,103366375415956),(1109,105015844151461),(1110,97866602414227),(1111,12282151059),(1112,855784546259771542),(1113,1148522920622260386),(1114,120959433859220),(1115,1153060605781155993),(1116,1035953269896061033),(1117,1139516821214666912),(1118,1153061705292783769),(1119,1148518522240155798),(1120,140204712927420),(1121,9445804950007913750725),(1122,1153027620230996128),(1123,51682885427219),(1124,1143998428126150710),(1125,140200685936793),(1126,972865490711019653),(1127,9335043388883439091857),(1128,33551602609416438540681262),(1129,108308875313222),(1130,9445881522749001547998),(1131,144296838723723621971026709771024144056324),(1132,423386197419933718),(1133,115461875466333),(1134,563017030878896181),(1135,91812912316438),(1136,32989040255012),(1137,100617461989524),(1138,1126021967399051474),(1139,468430989786751023),(1140,34088551882790),(1141,1139537714418712663),(1142,1153061709118496990),(1143,468430991934390280),(1144,10939580516),(1145,609138439122582330599483760816),(1146,563007134804615245),(1147,13826056326),(1148,77380034150470326601253037),(1149,1153052362061512877),(1150,77380550686333686760734924),(1151,1148555905367113890),(1152,562985691106377760),(1153,423386198426705945),(1154,97311141625888),(1155,140750441808034),(1156,633896635297198113816643600416),(1157,1148539963320828054),(1158,166646381761675270),(1159,563017029805252677),(1160,139653278539881),(1161,103366375415972),(1162,2213857015963320467462),(1163,53332488495121),(1164,563009331411722260),(1165,2545947948336170573830),(1166,103915996954786),(1167,68725651431484),(1168,137997098647612),(1169,141304291860604),(1170,17249017980),(1171,140202498285778),(1172,936845489248239752),(1173,99517749108884),(1174,1148517422460141730),(1175,95119098388615),(1176,92368640614409),(1177,9335097462319832473769),(1178,391858252256043033),(1179,2854842510815179173187732172294356604497076249),(1180,9408965512754617868478),(1181,1040437078246555702),(1182,9445881522749001547966),(1183,30240126844950),(1184,118761349423125),(1185,9408839381174900383916),(1186,45633423851542),(1187,391851654179504153),(1188,1044961022799282309),(1189,761196308224721029),(1190,238708374114467845),(1191,106115624304816),(1192,13826056359),(1193,5192928275057256392261615642787862),(1194,140754603188288),(1195,7674638263316085088398),(1196,563000534983155732),(1197,8117513256110117003314),(1198,1126035161940942995),(1199,1499283),(1200,1148553160883421371),(1201,9298023808193998979227),(1202,136905708339353),(1203,7674606730971398152334),(1204,990912327162527892),(1205,141304291860544),(1206,139648245571721),(1207,5111711971772919535662975979520140),(1208,1148517422661386385),(1209,7969736621752241520773),(1210,140754200363191),(1211,454892702778163205),(1212,106115557081250),(1213,140754200363233),(1214,4058752127208035762198),(1215,1153027619626958993),(1216,936844940499099784),(1217,140754200477921),(1218,8117414164280642797713),(1219,981897982155816976),(1220,495453140528439334),(1221,74356280534697629862477956),(1222,468430991665971238),(1223,140754536079553),(1224,7969808689242353901701),(1225,9076843046387410321542),(1226,1076417492458979366),(1227,1153027620096721056),(1228,118760410349661),(1229,1139536611954204825),(1230,53332622442513),(1231,468429893093924934),(1232,8117233982358436864036),(1233,3837386685926659637270),(1234,56631157776406),(1235,140200685887542),(1236,100616454529047),(1237,1153060609606852796),(1238,56630687973398),(1239,609136625549358428167443202070),(1240,8191210148874247389319),(1241,1121511769090990233),(1242,124807187701924),(1243,108308875313160),(1244,124806717800596),(1245,15571148963),(1246,495453140528324646),(1247,67102135271651103980306577),(1248,125906229543045),(1249,1040435979809628310),(1250,8301827554674377588872),(1251,9408852909568585629841),(1252,56631627538470),(1253,8781650092566125265041),(1254,468429891281420293),(1255,633902378470293639577623445666),(1256,17114833089),(1257,1139516821281816738),(1258,9445881518900173586611),(1259,972892978166177925),(1260,106115154362518),(1261,77380661402821425928437922),(1262,140200014946457),(1263,9445881510652762488994),(1264,1153061709118496958),(1265,77380661402821424854696098),(1266,1026920778719633462),(1267,950367834143244420),(1268,47833453633555),(1269,1135032458745421929),(1270,77380587534781434825744480),(1271,56630687506451),(1272,139104932520105),(1273,468427692258304017),(1274,66496380783476466768281670),(1275,4612172464368527310884),(1276,9445881522749001416894),(1277,14647012062339038109700),(1278,1153061709319749815),(1279,47832917008403),(1280,45633893752854),(1281,633902378470284650522927628384),(1282,990910679371653253),(1283,981897982156210240),(1284,139652608147660),(1285,140203236565158),(1286,140200686092464),(1287,6494033124651959435400),(1288,1153060607861727328),(1289,9371972869540100718628),(1290,128106796458149),(1291,115461875015701),(1292,16912310332),(1293,3837377684776531107872),(1294,125358017388685),(1295,8389484636),(1296,68725651243067),(1297,1153061705292939440),(1298,495453140528414807),(1299,30239858483222),(1300,495453140528439383),(1301,68725651284027),(1302,391843405828882440),(1303,1026940575633997924),(1304,31435871794158843363450912),(1305,9408965501757622247602),(1306,468430992672809039),(1307,9445881511203122577584),(1308,486445941273698372),(1309,9445881489759759950000),(1310,468429892825489444),(1311,37480611536681379444654146),(1312,1324087980348203017),(1313,9445881521098727366875),(1314,17247993920),(1315,56631157809239),(1316,423386199231766547),(1317,4021858637960634998792),(1318,108312969494662),(1319,468427692124086289),(1320,32040076422541273222185026),(1321,1148555359436914878),(1322,9297974246605583335548),(1323,120960373522613),(1324,9371378387241522544716),(1325,9445881522747390787746),(1326,121502545084448),(1327,932341890627543180),(1328,269902968788186869195566759980),(1329,9408947490659057287334),(1330,1044962122311065775),(1331,140204712566957),(1332,119860593524822),(1333,9408947493957323702462),(1334,12617965749),(1335,12953510069),(1336,140754602811585),(1337,1026939476390346884),(1338,113809185407112),(1339,1153061706366836926),(1340,999903581149773966),(1341,77380587633839737786450082),(1342,129757876101316),(1343,7969939277135114453000),(1344,77380587539285038010277984),(1345,8412697201091672653972),(1346,633902378211985201893505482950),(1347,77380661402821425861402786),(1348,77078245480477032680317118),(1349,846776247426293908),(1350,138000857333908),(1351,106115020128404),(1352,68726725247067),(1353,633902378211985201891961487505),(1354,1040435979809603750),(1355,140754603188429),(1356,936844940499099788),(1357,139101174407331),(1358,99517749117090),(1359,47830903496711),(1360,103366241173668),(1361,563007134804754509),(1362,130307430326404),(1363,9408911461862038323398),(1364,3837386691975785865248),(1365,468430991464718404),(1366,8560081976655523119113),(1367,463906499438460975),(1368,463901001544548359),(1369,144296838723706290810476723457673614475268),(1370,468430992672694351),(1371,215511728767022),(1372,292766964148076561),(1373,9076667379610442653865),(1374,53332622385169),(1375,495453140528382039),(1376,103366241173657),(1377,1148557005885464738),(1378,92369245626500),(1379,1139548160517742812),(1380,122601385640006),(1381,1153060609606852828),(1382,633902377437140878854767083682),(1383,47832447107091),(1384,855784546259615879),(1385,77380587552778792448893081),(1386,1013416029299212421),(1387,756688860172394633),(1388,1148555359436914863),(1389,126455112474729),(1390,1049447026616762533),(1391,972865490711117959),(1392,7674638263316085088392),(1393,292764215503224849),(1394,1044961022799421613),(1395,67706598095883976588689504),(1396,17181909223),(1397,129757876101284),(1398,1008890439305035872),(1399,1153061707440578750),(1400,100616589467780),(1401,2150168177918503742550628370685956),(1402,120960776290373),(1403,1153061707239137442),(1405,1035925232349929606),(1406,1153060608667295932),(1407,57128128270896396512624776),(1408,436899747497435168),(1409,563003285842878496),(1410,563000535318634528),(1411,106115020128409),(1412,562985691106394148),(1413,1148557009912447198),(1415,2072757),(1416,436884899660742676),(1417,9445881507354093682848),(1418,9224385468831423414426),(1419,463918594536169497),(1420,1148545463832068262),(1421,9445795942808658911401),(1422,1153061707239112879),(1424,1153045214564819104),(1425,292766964148019217),(1426,534838459649448171793478631492),(1427,1153061708313141438),(1428,140754602811582),(1429,1076417492459208774),(1430,136904701575337),(1431,140204713099439),(1432,17593863929873),(1433,9445872482559229968537),(1434,761192459732680849),(1435,118761350340756),(1436,8707908164912011411631),(1437,88859885128367218314625030),(1438,1040457421293019305),(1439,12148162724),(1440,7674768869354546274440),(1441,923334691372802184),(1442,1139538264443338916),(1443,1153061707440685272),(1445,6308945987),(1446,981897982155882520),(1447,9445746396616225063119),(1448,120960775782547),(1449,423386197889835030),(1450,423386197889835033),(1451,77380587633858430155210914),(1452,631425590922509368908993396908),(1453,30830043577577798159613956),(1454,104465886920857),(1456,563017029805056045),(1458,563000534513369133),(1460,124809335308436),(1461,53332622811168),(1462,17282053276049279438216880597648973828),(1463,1747451633954234372),(1464,1013428673683030152),(1465,1153061705090981983),(1466,17114800297),(1467,8781695141205171814550),(1468,1040457420286271650),(1469,100617059377302),(1470,1121523862712123545),(1471,75262642858011976906588310),(1472,1134986279256858705),(1474,32038674285319895036256262),(1475,16712130662),(1477,17614096554156082120614521895129235460),(1478,9335047910078071111704),(1479,468427693399597124),(1480,77078245444448234050519202),(1482,17249050720),(1483,1067474069577007252),(1484,71939646596761015184359593),(1485,32040076413534073967444034),(1486,9445800424966601416864),(1487,163422896224259102404061036553),(1488,454899300049502253),(1489,119687567288493311217205314),(1490,1134991228871409788),(1491,9334867748498441519252),(1492,15089828501747556081668),(1493,391847256133115929),(1494,104465886945415),(1495,14905446628856175190060),(1496,68726724976693),(1497,2109625644049131934423140899274756),(1498,972865490711109768),(1499,17614238573116594006839822205619388460),(1500,17614096554156082120668585983862038572),(1501,1148545463832297670),(1502,423386197419933721),(1503,981897982156128310),(1504,3210048751038498021398),(1509,1153045214564843680),(1510,212945636025596127444004290564),(1511,118757994471574),(1512,144296838723706290810587421937615168020501),(1513,391851654649405465),(1514,103907406004244),(1515,1135026966690889852),(1516,1148557008704020642),(1517,4612122903329531928601),(1518,468429891953074246),(1519,391843405828792327),(1521,1328620168083259436),(1522,57180980633668),(1523,108308875436111),(1524,32040297616812779986280454),(1525,1035947774888738918),(1526,1148544911861424294),(1527,1148539963723554978),(1528,990910675210543237),(1529,981897982156111924),(1530,127555161366691),(1531,972861642084851847),(1532,752161617890566214),(1533,972865490711117847),(1534,9408663730893022838937),(1535,1153061707239055513),(1536,119860593524904),(1537,17249050873),(1538,140754602934447),(1539,9408979010358152175778),(1540,140200551743650),(1541,9076622340864987152546),(1542,563009333223759925),(1543,67623992074276),(1544,18112131092258351762118115267283402758),(1545,2028404388097684947838993942331398),(1546,14905446628856040955950),(1547,563000534983155748),(1548,47834259185671),(1549,1107986125795016852),(1550,468430992873914404),(1551,77380661434346622715986068),(1552,1153045214564942032),(1553,1153061707239112815),(1554,562985691710447648),(1555,864775251229179968),(1556,6494042131851214160008),(1557,32040076422542922489626690),(1558,1008890439170834528),(1559,102266461036706),(1560,76472675441733133845823633),(1561,1031427681043259561),(1562,118478567708927282362368006),(1563,9371977422623053520998),(1564,1148540514217754688),(1565,815235105438089240),(1567,1144040764491112553),(1568,9187519004478375534743),(1569,1324114369768120326),(1570,1324114371378864147),(1571,1040435979809603753),(1572,66498041368788355784130708),(1575,468425493705179204),(1576,490925348289396781),(1577,9445746397716005118112),(1580,1013416031312748704),(1582,10773348928149528936452),(1583,9076622342513583399060),(1585,9187302802008508219542),(1586,58337423092961339508015254),(1587,1116971880478351369),(1588,1116976830361927800),(1589,9408956494009484279928),(1590,121504424362044),(1591,1117016417612955768),(1592,1139534415548506272),(1593,1148554259388268664),(1594,9150233644883486449689),(1595,1139548160047980764),(1596,1139536614974103716),(1597,84122774044726),(1598,122602459422802),(1599,9371707181903916376196),(1600,9297920205609078169724),(1601,815247201072857241),(1602,1153060607593136290),(1603,99517480640660),(1604,4058752127208773836847),(1605,35735805804561),(1606,1139537714687156393),(1607,348491517697194590451075377167460298203298),(1608,562985691240636436),(1609,1112516666678870180),(1610,139648245620868),(1611,2150158270771006118245676999958572),(1612,1135007721545826428),(1613,7121298993149788831904),(1614,1121531562515169449),(1615,3910998008641286930471),(1616,262462633466178955450008305686),(1617,1076417492459118630),(1618,9150598490336890814584),(1620,9445746396616225038496),(1621,990912325283381388),(1622,7047480487808664354949),(1623,37782842860965802996572199),(1624,136904701296694),(1625,9445602257236074447001),(1626,89162190343223924555874370),(1627,37782842860965802996572206),(1628,17614360195764928077432756408097587204),(1629,53332622712849),(1630,88255274473445787856699396),(1631,837766848812695697),(1632,2400521),(1633,1153061709319823535),(1634,3579060199205053341716),(1635,468427692258238472),(1637,139103590228131),(1638,77380587516749994960035936),(1639,1153027620096778402),(1640,9445746396615621009568),(1641,9076622340864584360083),(1643,1035933475532513344),(1644,131407143452876),(1645,1139536614974202025),(1647,1148522920018280610),(1650,1071984270166769703),(1651,127005875339414),(1652,436900846203306001),(1653,9408875428115539132518),(1654,2150158270771006118239079124811820),(1655,35735805788177),(1656,1130507972356915350),(1657,125355600846953),(1658,124807321936022),(1661,124807321936025),(1662,1035951067718557792),(1663,1035926878462746676),(1664,9335088433127459405926),(1665,1144014920800682116),(1666,1035927977974374454),(1667,99517480640665),(1669,247607957531442167461877792774),(1670,141304224088184),(1672,6752319061932744146996),(1673,139103053660328),(1674,990910678431998085),(1676,990895282853126277)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2722931,get4 s2722931 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2722931 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3240658bdf0ca9 0x1f24566887a95f3 0x2b0c5df4acd892e 0x125c54b887b159a) (w 0x111425988e4959b 0x2072472c4970bd2 0x1664297856b0bba 0x2b1c2f58c2f0bea)) (q (w 0x239450485610866 0x2b3624b8acd1026 0x15ac586c5dd0f75 0x30bc2fa85990a5e) (w 0x15842198ac70bd6 0x1ce424b88e5140e 0x2be434745618f72 0x47409083330662))) (q (q (w 0xa4407d8bab1742 0x125c25b86a08bd7 0x114c50e81488beb 0x15e62bc88928d43) (w 0x308a472cb7312f9 0x3ec5e9897d065e 0x28762d88452940f 0x10ae3a3842b1501)) (q (w 0xe12540c42d169d 0x32c1b34ac787ba 0x2be607d812086cf 0x118a18ac3270629) (w 0xa2c1004327894e 0x3ec1938a06963f 0xe2450e893c864f 0x153c30484eb054a)))) (q (q (q (w 0xa942518852854b 0x1cb417c87cd018e 0x2ca43d88cde854b 0x183c2b18d1309d7) (w 0x17742b582a510ea 0x2b6c2f384df0e5a 0x1772152c7710a06 0x163e3b283550b1e)) (q (w 0x12f4304c4bb145d 0xa942c787a313fa 0x12f42b342a5952e 0x179c3b988ed0acf) (w 0x1d8a152c2a5152e 0x12f4675458f87ea 0x29ec1908bea90a7 0x214c6038c05091e))) (q (q (w 0x2a5c2f3874f0f1a 0x1df4152858e8643 0x23b44e887ba854b 0x30e4603458f8bce) (w 0x214e54b88690e72 0x123c61c8c05069d 0x1ce454b85e710a6 0x273a188c2a70622)) (q (w 0xd3e2f38b290f62 0x301a3d8c4df1551 0x18263a5834f0c12 0x2182429c1cb19e1) (w 0x86a152c2a50946 0x231c44e486184f2 0x21d62d0883090d3 0x114a49ec1e51529))))) (q (q (q (q (w 0x39c62f49cf81ce 0xa94311877c940f 0x1e462518790854b 0x1cc22984470dc5) (w 0x22c04280ad0a9a 0x30c413c8a99012e 0x1d8438384a301c2 0x10dc218849c8a9b)) (q (w 0x5bc50ec7070a9a 0x38425184cd02ce 0x111409d86a094f7 0x133453d816707a2) (w 0x2872350c0e10946 0x2ce250ec0e10946 0xbdc2314a7b84f2 0x2a5641883a10b4a))) (q (q (w 0x384467852914f5 0x156c3b08707103a 0x2b403986e294f7 0x233c13c80970062) (w 0x1d8420f84290e0e 0x10c4504407382e2 0x9e653d8707086e 0x234253dc01b0709)) (q (w 0x169421f8a250a82 0x2ce63258831039a 0x184a5a4c9d11039 0x14bc4dd859b0ae6) (w 0x2ce45a482890c7a 0x2dac20f84210902 0x184e15284cd0996 0xdd417c81131229)))) (q (q (q (w 0xa94144863d02ce 0xcbc5a980ff02a6 0x24309816706e6 0xa2431e88c70226) (w 0x59c1b94153854a 0x18f44e8898e8c27 0x2d3e31e8b329693 0x22da5a9c4250795)) (q (w 0x228a45bc2a50c7a 0x179c451c60f05f2 0xa440ca81710a9a 0x120420f88c70226) (w 0x2d7e26684290996 0x330c1be89bb0629 0x8221bec3210a5e 0x1c1c18a807f02f2))) (q (q (w 0x2d7c1be87970ec2 0xa9421084291672 0x107c5b581130012 0xc562658481099a) (w 0x10a438381790a99 0xc5431184cd083e 0x179c14888a2862b 0x2a5c61c858e9147)) (q (w 0x44c25188a28b1f 0x228e1488195118e 0x5bc350841f0a99 0x228a350c1670f8a) (w 0xc5445b86a10c46 0x2d7e2108b389147 0xe844fa8b63884a 0x1a8425180e106fa)))))) (q (q (q (q (q (w 0x22dc0898009054a 0x1a821bec8a3062a 0xc5445b837d0c46 0x1a0c32b8100862b) (w 0x2a544d2804d0882 0x1ccc3dd864b1062 0x44c15287c50f32 0xb4a1bec315116e)) (q (w 0x2a5421f867f0d6e 0x1d3c68046579062 0xd8419786bd0f4a 0x15342f3860f05f2) (w 0xc542f881710cae 0x1334214841f06fa 0x1b8a2a6c4cb0902 0x2cd404a80e501aa))) (q (q (w 0x1c1c085817912ce 0x10a42a686230f5e 0xc5415284cd083e 0x1d3406e82628a9b) (w 0x22fa131cbfd0de6 0x540d0873518f6 0x128c3e482630346 0x5bc3508623152e)) (q (w 0x22dc152854d02ce 0x2cd2131c37d062a 0x18f458d431581ba 0x82404c858086fb) (w 0x165c0bc807f12ce 0x11bc59c827882f3 0x17c41e288270d5e 0x98c5b581130012)))) (q (q (q (w 0x120426684290842 0x128c3ad446f8996 0x54c2c0c5f10a9b 0x20720a9c26309ca) (w 0xe6c1d085891732 0x107c21889f51126 0x233c10882150412 0xf1438380e100fe)) (q (w 0x5bc2518ccb0a6a 0x98c15281530413 0x20720a9c46f02ce 0x3c4237c7af00b2) (w 0x209c51f843f08be 0x108432b8481078a 0x17c426684cb16d6 0x162666581130012))) (q (q (w 0x13942f88b4f0a99 0x82415282631996 0x98c152858902ce 0x30dc3d7415382a6) (w 0x128c07083148413 0x9343988b4e84c7 0x153612687b8862b 0x16264cd83150f01)) (q (w 0x107c2088a5d1125 0x18f4144837d0b2a 0x5e21bec55b0a6a 0x3f41e941798516) (w 0x73450d88d087a7 0x163c4e485dd09be 0x12ac08980090c46 0x54c3e287bd0952))))) (q (q (q (q (w 0x1272208cb490f72 0xcbc0638b290ed6 0x219c17c83610f9a 0xb322c7c623152e) (w 0x116c2978cd919ca 0x137c1dc881d0736 0x28fc1ef8a1b0716 0x209c25484ab099e)) (q (w 0x5c404d876b00e6 0x17c42c7881301c2 0x104414884a7054a 0x1a86089800902a6) (w 0x1abe2a085dd1029 0x2fa2350c4a30d41 0x214416683330662 0x1d6e0738ba68d6f))) (q (q (w 0xc842ee86090f15 0xd84197861b0ad6 0x179c476886705f2 0x2ada304c623152e) (w 0x272440ac68d0496 0x1e2a449c6af0bba 0xc84449874b0eb6 0x12042678425180a)) (q (w 0x179c31188ed0c12 0x1e5a304c1130012 0xa94304875b961e 0x54c25484ab094e) (w 0x1602208c6a10822 0xbe4484458189ca 0xf1431189ab0902 0x145a304c55b0bce)))) (q (q (q (w 0xb3440e81cb19b2 0xee41cd845b0742 0x133c51f83df07ce 0x1a8641384a90956) (w 0x1a84251809b00e5 0x182407081710ed6 0x17c429a837d0b02 0x129c0898009054a)) (q (w 0x1ce148841102a6 0xefc1dc80290721 0x1624304879686fb 0x18a2c4c5351336) (w 0xe5c1c083ab184e 0x16cc3038ad90afe 0x179c15d8c1f174e 0x1f140dd80e70a1e))) (q (q (w 0x1622031c7810e72 0x1ce152841100e6 0xe5e31389a71665 0x2d742b5893b1619) (w 0xe5c3cc8355001a 0x20721cbc5e71112 0x2d740e581dd1392 0x1f143d7881310de)) (q (w 0x54c25382a5072e 0x301439a8492872f 0xeae2f3862313fa 0x1cc208c153094e) (w 0x224c26f8a1a8b13 0x44c004805908de 0x204c08587af0ec2 0x12ac15285890f5e))))))) (q (q (q (q (q (q (w 0x181e03981530952 0x2e8a313c5350c11 0xf9c350c37d0d52 0x1c1a444c4cf0772) (w 0x222420f842902f2 0x156c5bc846f0742 0x139408980090a6a 0x1ebc0858761104e)) (q (w 0xe6c1d0820882f3 0x181c2c481788413 0x1ce0a982a500e6 0x5e61d08bdd1125) (w 0x124a2c4c74f0925 0x30142c481790e96 0x44c004862311da 0x131425484ab094e))) (q (q (w 0x181e2f3815300e6 0x228e60c80491289 0x2274450c4411141 0x1602484c3a10d4a) (w 0x2284326458193a2 0x181a32ec0710cba 0x116c4d745818b02 0x330465e48a18736)) (q (w 0xefc014890900e2 0xa441d086a50772 0x23b46028588928b 0x25142c4c5e70c46) (w 0x129c089858102de 0x13940a98073098a 0xa432e45818c0e 0xe8435283b9077e)))) (q (q (q (w 0x5bc2c4865d8012 0x181c2c0831500c6 0x13142538113054a 0x1f12031c15300e6) (w 0x18c3b082a5169e 0x5bc3b58a1c862b 0x1cc0b384a7062a 0x9e22c0c15300c6)) (q (w 0x5bc4a284a30ed6 0x44c2c084e5062a 0x18c03984c5094e 0x18e031875b02a6) (w 0xe240f842798822 0x274c1dc8cfb06d6 0x1f14104886f13b2 0x96c3b084c5072e))) (q (q (w 0x9e43d784a70216 0x59c152806302a6 0x98c383415380e6 0xa9413c815302de) (w 0x2552031c06300e6 0xc9a039c5f1148a 0x32432c41538742 0xed423141f18196)) (q (w 0x145af4209899a 0x96e5b584cd0582 0x18c15384a50e3e 0xa94313858e84c7) (w 0x98c25380730946 0x9e63118a5a84c7 0x132c22f843f05a5 0x15b44be42d3899a))))) (q (q (q (q (w 0x1afc16984ab0742 0x2d6c32686490daa 0x32c064833317be 0x2c445d58121059a) (w 0x142f8826301f6 0x98e03982910582 0xb040028b630cb9 0x98c0b6871f02de)) (q (w 0x18c03982a7094a 0xb4c262865c85a7 0x98c0b6816f0e3e 0x18c03982a7094a) (w 0x96c5ec871e84c7 0x98c031870f0e16 0x301c1a78b8c84b7 0x129c3858623152e))) (q (q (w 0x98c031870f04b6 0xfd4398849284b7 0x129c2f38623180a 0x96c07d81210412) (w 0x1e44387420984c6 0x1cc131820902da 0x18c394820980c6 0x2dac21f854884b7)) (q (w 0x118c22f84cd0996 0x29141b84263904e 0x4e45d58881065e 0x3440ba814b0f2e) (w 0x1d843e284a30646 0x96c07d811d018e 0xb4e10482a50be2 0xc563e28a45131d)))) (q (q (q (w 0x1f143cb80ed01a1 0x18f413a434f8ec2 0xc8c2518bab065e 0x1d843e28707069e) (w 0xb4c0b3825b02d6 0xd9213ac209054a 0x2d6c5598c150426 0xb3468583330caa)) (q (w 0xa442f58bab0192 0x3ec0b682c1000a 0x1a341ef8cd88427 0x3114297867f0a2e) (w 0x72c1cd89ef103a 0x3c2208acf126a 0x12ac254876b0426 0x2f7c0128263094e))) (q (q (w 0x3ec5888121104e 0x82413a825b02da 0xa942f882c1000a 0x1c2c56188668413) (w 0x141a109c2090e22 0x84a12dc5a508ae 0x18c39480630946 0x1cc2f883148427)) (q (w 0x170400b8a7a84c7 0x216c10d82ed0976 0x27e430b84170aee 0x138c2ac895d065e) (w 0x219c1e287c905f2 0x18c2528623152e 0x9d62e585e70426 0x133410485f10cad)))))) (q (q (q (q (q (w 0x120413a42d38996 0x8243d282630996 0x207403184a505a6 0x98e03184a505a6) (w 0x2ea4013875505ed 0x1a1408e812308b6 0x32c064853c84eb 0x8241d5427584ea)) (q (w 0x142a169c263094e 0x115c12dc25b0892 0xf2c36a82750b4a 0x5e444442758d1a) (w 0x129425484ab0742 0x98c3f3882700c6 0x209c3f38275084a 0x12a4255820905a6))) (q (q (w 0x1e5a0bcc21304c6 0x8240bc877f06f6 0xaaa0bcc263094e 0xdec40e427599da) (w 0x98c25381790f4a 0x18e1048063094a 0x2eb20bcc10f1a05 0x2c3c03142098696)) (q (w 0x18c0b6807280c7 0xc8c45d40738426 0x5b415287c502ce 0x18e039821300c6) (w 0x129438f40738a4a 0xa2431e8ad28427 0xa9410980630a3e 0x149c3dc426380e6)))) (q (q (q (w 0x18c15287e505a7 0x1cc13187bb0f8a 0x2744039881c84c7 0xbb6131811302ae) (w 0x55c17680730f75 0x2022131c2630226 0x98c031851f0c12 0x99c244859a85db)) (q (w 0x23b419784a706c6 0x188c176856f0d7a 0x179c13180630a3e 0xbb6488806284c7) (w 0x105441a431584c6 0xaa406382f90946 0x138449982911106 0xc8e15280630a3e))) (q (q (w 0x207457581a70f5e 0x1cc13183150ab6 0xc42131c2630f2e 0x153438e43118c46) (w 0x1c4c18e89b4862b 0xc544cd81bb19b6 0x188c19043158a4e 0xc744dd8bd8863b)) (q (w 0xc7615380630a3e 0xc7440e8c8d05d9 0x1ce0398263054a 0xb12131c80900c5) (w 0x156c29287bb0c7a 0xb4a131c06304c6 0x98c2528063116e 0x18f41798374858b))))) (q (q (q (q (w 0x20dc15442f38512 0xbcc3c0857d0522 0x24cc27c81a70726 0x13942ad84e115d6) (w 0xc540b3851f058a 0x98c152806300e6 0x1cd45a78798858b 0xa9418a84a5058a)) (q (w 0xd3a162c26300c6 0x44c0ab82a70622 0x55e1528263058a 0x149425183c51039) (w 0x1e72131c0631012 0x147c4dd89110c46 0xc8c3cb406380c6 0x1f942ad8aeb034e))) (q (q (w 0x11ba031c2a500c6 0x128c07080dd0fb2 0x129403187350de6 0x1cc0ab816f054a) (w 0x18e58782630a06 0x1c7a039cccb16f1 0x1ccc17640dd8a4a 0x1cc152806304c6)) (q (w 0x18e03182a504c6 0x1d941d083270ef9 0x1bdc38688b90ee6 0x1ce031876f0c76) (w 0x1ca0abc0630edd 0x14ea039c1570c0a 0x302a131c63b0b9e 0x183c2b185ad0b72)))) (q (q (q (w 0x27240e5826315fa 0x125c39687730ee2 0x1ce0ab80730c76 0x31c403781810ddd) (w 0x20a41c4832b077a 0x1dcc38687630742 0x31dc2f485b70c76 0x55c37b8073092e)) (q (w 0x18ec1fa407395b6 0x1ce0ab807304c7 0x249a0abcba90d59 0x21dc66642a5888a) (w 0x18c38d80630f6e 0x17d42b042c580e6 0x20e2176c06310ee 0x1cc37b87130e16))) (q (q (w 0x28443db42c5858a 0x205a179c06310ee 0x223c39a43118512 0xc9a188c3111072) (w 0x2a6c39843158fba 0xb1403983111072 0xb16031887705e6 0xb1417982ed00e5)) (q (w 0xbb650089ac858b 0x18c5ca806313d9 0xc4625389a485e7 0xbce03182f30e35) (w 0x1a2c32a83d31561 0xbca18ec331175e 0x17d43a043218dee 0xc8e38582a70c76)))))))) (q (q (q (q (q (q (q (w 0xc8419182630e1d 0x35463f42f385e6 0x201c2518a028643 0x18c08985cf172a) (w 0x27bc1b38ab28647 0x1a6c1488ba10d5e 0x1e5a1b3c2f3058a 0xcc41b38263062a)) (q (w 0x137c10b83230c76 0x1cd2162c2c505e6 0x17d456643158cea 0xc5456643678c76) (w 0x18ec2fa82c5062b 0xb1603982f30646 0xc541628b1705e5 0xbcc191863b0bea))) (q (q (w 0x24dc1b342c580e6 0x21ec3e4878b145e 0x1d2c4098263152e 0x18ec24b85f5058a) (w 0xb1603982f30646 0xb12179c06d1399 0x110452442c59012 0xe844f78bb2862b)) (q (w 0x82610486e28647 0xd9e07c83a912f9 0x332c24b857918ed 0x18c5ca842b06f7) (w 0x1432039c2c500e6 0xdea162c97d058e 0xa4c685437b8c76 0xe3403683bc872f)))) (q (q (q (w 0x12b452886c70c9a 0x118c21f85410812 0x1a9449a800512fa 0x27bc1d082c101f6) (w 0x1d3c25c8278871b 0x18c03987fd092e 0x14521d5c073103a 0x2da4208c51312a2)) (q (w 0x201c5ca8238882b 0xeaa031c3ab00c6 0x18a11cc06311d6 0x2272031c23904c6) (w 0x18c3bc42398162 0x18c686877d0c42 0xeae329869284c7 0x6b434382fb0551))) (q (q (w 0x2e840e98b5b0cfe 0x23a44ff82cb01fe 0x23743de42fb8522 0x15043e744178f1e) (w 0xfa42ab442b8a86 0x2ad4201886c88df 0x106402980a08913 0x14e092815f10fa)) (q (w 0x1ed2050c4b915ed 0xa445e644ad80c6 0x48c155804700da 0x26dc22944e3823a) (w 0x150e03082de8a77 0x18fa2a4c0630e89 0xa922a6c745092e 0x9408e42a58922))))) (q (q (q (q (w 0xea44a3455b8242 0x109c1e54561839e 0x9a43488b550956 0xd841b1830505fa) (w 0x28ac34545639606 0x1845054579960a 0x16fc59b40618f52 0x1606434866c8afb)) (q (w 0x16260e189b91291 0x142a2c7c4830795 0x1cac09080490096 0x17ae51383628bd3) (w 0x48414b80490d85 0x17ac16582cf0ab6 0x12e44a9429781e6 0x18160c18c588beb))) (q (q (w 0x2a2a303c27f0695 0x18c3c3430d861a 0x188629c8bf48c13 0x1b22313c28917e9) (w 0x6400a801d0a72 0x18a42e185d88c7f 0x1c2c3ac87610caf 0x19d6556872c8cdb)) (q (w 0x6940d080191325 0x1abe4dd874e8d27 0xc0c39880e10579 0x1af60cf81a305f2) (w 0x1afe21f847108b9 0x1cb2361c3e7189d 0x22fa363c74f0a5e 0x7419886e70216)))) (q (q (q (w 0x68400c80150346 0x1b1e36386ae8e67 0x11523a0c5ed10b5 0x68c0c8475598da) (w 0x67c27d475b833e 0x19d41df476b834a 0x67c1338597083e 0xb1c4d246758342)) (q (w 0x1a742b68337146a 0x1ccc34886870dbe 0x153c2a9867506be 0x1b8c35e83a10ea6) (w 0x2724125856b09be 0x18c3ae85250bba 0x19d600a801d0032 0x1acc34183d305ed))) (q (q (w 0x26b422e84090d62 0x17f41c785a10bc2 0x177455186751472 0xe843a9873f09be) (w 0x18c3ae85250d7a 0x289440a850a8ceb 0x167c2f086c3156a 0xe242fe86030772)) (q (w 0x1d2c3b584fd0a9e 0x1cfc0d2819f0cea 0x149435e83a10ea6 0x1b220d2c0630eba) (w 0x1b1c0d2874b0a6a 0x5400e86db0cda 0x224a0d2c70b0032 0x224a33ac5ff0d7e)))))) (q (q (q (q (q (w 0x122433a85030bc2 0x1af41d085030e7e 0x1d7429284df1546 0xa4484467580c6) (w 0x1d6c39e86990772 0xe8433a83bf0092 0x92c39f86bd0ea6 0x14940d285dd1392)) (q (w 0x18c3ae870b0d8e 0x6400a801d0db6 0x1104326469d8cda 0x29045b6867f08c2) (w 0x1d6c39e86990d3a 0xefc1dc80290092 0x17744e4824b0cea 0x149435e81a509be))) (q (q (w 0x1cfc031875d0742 0x5400e86db0ea6 0x19b438586c70032 0xe2427487548093) (w 0x19b655a8aaa834b 0x1b9233acb370731 0x1a7600c8015003a 0x14941df40498092)) (q (w 0x1afe14481f88d7b 0x10ee385843b0091 0x8403284290d79 0xe840708b350252) (w 0x1cb421d84670e8e 0x5ec00c8015003a 0x23ba21dc0490e16 0x11a45e746c78712)))) (q (q (q (w 0x5ec21d87590e16 0x12221dc0490e16 0x32dc00147338c4e 0x26b423185a10882) (w 0xb3435281cd0742 0x1f84039875d0596 0x6400a801d0c7e 0x140c1ac87530e7e)) (q (w 0x1a7421d80f10522 0x1cb2001c51f0092 0x1ccc36440738c4e 0x6400a801d0006) (w 0xd0463d82d48007 0x5400e80030dce 0x12438581a10032 0x1cc40c8870a8007))) (q (q (w 0xe0d1819f0006 0x1c2c2e1862d0bb1 0x67c35f45d98092 0x1af403286c90342) (w 0x5400e85d90fc2 0xc1cf84210032 0x1cb22ecc7610092 0x17643a3870b08d6)) (q (w 0x3c41a485f488d7 0x1d1c31987450876 0x14941cf80490bb2 0x7400a846b0fc2) (w 0xe3b080190006 0x10ee0cf81a3167d 0x1cc2235c39d08c5 0xf443a045d99542))))) (q (q (q (q (w 0xcbc5ed43d787ae 0x18b624c84548beb 0x68c17c83030bb1 0x33bc01045d9833e) (w 0x1c2c58380488c7f 0x334447b469d833e 0x18cc0c18b128d7b 0x1c2e04481468d7f)) (q (w 0x222a399c0c71331 0x1cfe24284830956 0x28ca3a0c48114ad 0x1164266474b8536) (w 0x2fe23480be8ea7 0x1d5621f872308b9 0x2a9a316c4670c59 0x16d42f685ef191e))) (q (q (w 0x18bc476856f0a5e 0x1d6e2d084608bdf 0x14a42708c930a31 0x1dc03e86e48f23) (w 0x1936064864c8f3b 0x18bc2338499168d 0x137c10b8a308f93 0x18ae3158b468f9f)) (q (w 0x1f6659b8a1508a1 0x133412183310e7d 0x1cfe1b28361099e 0x1f966228cb5118d) (w 0x176c2d886751365 0x6ec0dc853908d2 0x19c63cb86710efa 0x14e42ed85b114e5)))) (q (q (q (w 0x20560bc82da8ceb 0x6ec0dc80ed0ce9 0x201c662834e8ceb 0x205e3fc872908ca) (w 0x10a4383864312fd 0xc6c14048298ec2 0x1c1c0e5836d0ba6 0xe84032806f128e)) (q (w 0x1d8418682150ff2 0x1f1441483bf018e 0x148c23288070f2e 0xa063fc83a11026) (w 0x1bc3838539163d 0x251c0e5812100ca 0x3ec40b828102da 0xe8423288070e52))) (q (q (w 0x1a419142818ff2 0x5e4631430d80da 0xa041b6c7af0ec2 0x9c414e8a9c8503) (w 0x205e3b08201197e 0x1fe2414c16d069d 0x1cdc54e483795f2 0x1ca43b0883700ca)) (q (w 0x77c40b42b18562 0xac444886e300ea 0x20b429881b90e0e 0xdb407d88291092) (w 0x201c3fc8281103a 0x6e40d9867508ca 0x19c439487970376 0x12142674281905a))))))) (q (q (q (q (q (q (w 0x1df21b6c4250563 0x10468a42818502 0x19c62ae84f88a63 0x325409883210259) (w 0xc8407289728643 0x1cde234867582fa 0x59c2148a5d089d 0xc84383844701aa)) (q (w 0x1dc01a807f0dc6 0x10464a432188d2 0x2eba40bc12f08a2 0x38440b482984d6) (w 0xc8423489650b62 0x1fe240bc737100e 0x4bc21e80f1135a 0x207440b80e10fb2))) (q (q (w 0x201c1908469165a 0x4be3be882d0e6e 0x17443ec80c70559 0x1ebc14885b1034e) (w 0x31243e243218b8e 0x23843b082f90606 0x114c27b8857105e 0x13de0db85b1034e)) (q (w 0xbe41818ccf0f89 0x13dc251882f11c2 0x1c1a27bc1a70ec2 0x19403782010516) (w 0x204c4e481210396 0xc8415680c709ee 0x3ec1488b87034e 0x1ca444385c70f5e)))) (q (q (q (w 0x205465682d68643 0x12ac23144f78ec2 0x1cde29c85d68ba3 0xc3c38343218642) (w 0x1d840b6816b0f8a 0x11342d88982861f 0x82c2598a0907da 0x11940b384d509b6)) (q (w 0x201c24c830f100e 0xc3e3948321061e 0x2382190c7c50c86 0x4bc19047d985f2) (w 0x13da190c82d0efa 0x1b8c15481db051e 0x300c41788af0606 0x248a27bc1a70b8e))) (q (q (w 0x13da40ac8e10606 0x69c40a87af02f2 0x20bc251814e89ef 0x20720a7c2f90606) (w 0x16a416b81dd135a 0x3c40a782a9051e 0x1ebc2e3834b16fe 0xe40da803d102a)) (q (w 0x69c3b087f909ee 0x1df40978321061e 0x2382097c82d0502 0x2504157414f834e) (w 0x482140c303182e 0x5a187c069009a 0x3072190c4a10922 0x1ca227bc81d187e))))) (q (q (q (q (w 0x13dc409481581c2 0x205e24a8ca889ef 0x20de59d86850e91 0x88e114822306c9) (w 0x3de03480f70241 0xe441784a302a1 0x23840e482f9060e 0x1d841a780d102ea)) (q (w 0x327c10e87c5034e 0x5e2114c2cb059a 0x1b8a1a7c77d0372 0xce402f8c470182) (w 0x3063b081b7167a 0x86c42bc1b50ef9 0x51c3478139047e 0x8c01c803d0caa))) (q (q (w 0x59c3f388270ec2 0xc1c1498295023a 0x16a4230804b055e 0x69c031882f055a) (w 0x1fe43cb80f1023e 0xf1c3be485b82f2 0xe40ba814710ae 0x1d8442d80c702f2)) (q (w 0x20741d48322878f 0x8c16087e7188e 0x69c15485a7051e 0x305c3a485fc8647) (w 0x1184191877c8753 0x1fe40d382a90b52 0xce417c879701e2 0x4bc1a783c70466)))) (q (q (q (w 0x14f440e43238ec2 0x101c1d48a65052a 0x21345b4897908c2 0xaa424085a30b52) (w 0xf4191851f182e 0x1f9c3b080230082 0x1fe4031882f034e 0xf1c17c879701e2)) (q (w 0xea201ec12f069e 0x32c230853d080e 0x168c2d48295109a 0x30440e82a9055e) (w 0x8cc01e81c9038a 0xd3c3cb83c705f2 0x20bc0d387e701e2 0xf609787f900c6))) (q (q (w 0xa240ba886f06d5 0x31944bc40418582 0x1df43b080410466 0x9bc545403d807a) (w 0x4740b3836b01da 0x2a2c137894e8083 0x1fe407d8041018e 0x1d8419d803d0f5e)) (q (w 0x2382020c31b0366 0x209c5d582cd195e 0x20bc14880fb06b2 0x1043cb81a700c6) (w 0x4bc01e87af0ff2 0xe7452c403d8efa 0x117c020c46108e2 0x12040b680ed1342)))))) (q (q (q (q (q (w 0x9b419883aa8183 0xd941b0806f144e 0x204c2a980c10242 0x17e447087970376) (w 0x20bc0d3882707d6 0x7163be80fb00c6 0x1e5c2cf81bb1425 0x9be0d388e10bfa)) (q (w 0x11841d980c10241 0x204c4d08a3d09e2 0xc0c3cb81bb01da 0x69c24081c504de) (w 0x1df407d8063105e 0x204c0dd87968183 0x7160d389f7181a 0x1441d9800f1459))) (q (q (w 0x3ec5e989ff059e 0x19fc4f78c4484df 0x2ebc34380f70caa 0xe3c137833306b6) (w 0xccc5f18c4284df 0x169416582cd1832 0x13dc27785030b4e 0x325a191c813104e)) (q (w 0x11842f0884b073a 0xc8c137891f0bfe 0x6ec40985530aa2 0x69c3f38827054e) (w 0x3040e28a2b01f6 0x20bc01e87c50efa 0x30609787f900c6 0x3020e2c2911611)))) (q (q (q (w 0x7143cb81bb1222 0x18c417803d0f8a 0x1df40d3812f0ff2 0x28b462280ce8183) (w 0x19fc621800117be 0xb345d786870cd2 0x3ec16583330662 0x1d8406d8208819f)) (q (w 0x16c40bc82588413 0x1d84277838908a6 0xbe42ff84810b4e 0x20bc3cb82091152) (w 0x8263fc80630b46 0x82461f81790f35 0x69c3cb81b30372 0x9b2104c4e5051e))) (q (q (w 0x195434a80f900ce 0xd84121868f0d0e 0x104426406786ca 0x19c020c16d022a) (w 0xa4c1578c170196 0x1df41048303052a 0x20bc0d387e7104e 0x16a43e287f900c6)) (q (w 0x18c41785530aa2 0x1ebc097803d0ff2 0x16a402042098182 0x966121820e8083) (w 0x104111836506c2 0xa4c1578c1707d6 0x1df40dd87970606 0x69c41382091026))))) (q (q (q (q (w 0x1f143fc8063105e 0x106060812f007a 0x237417c8a6d0f2d 0x20bc2d180410bfa) (w 0xf43e287f900c6 0x10606087af025e 0x6e454e817916f5 0x1ebc3be829b0ec2)) (q (w 0x10458487970182 0x1f14031882f034e 0xf609787f9007a 0x10640384670ce9) (w 0x111c12f82810f2d 0x1204253809a8183 0x201c21484cf099a 0x1b8c0608467024e))) (q (q (w 0x25b4383877d00ee 0x18c41781a7006a 0x5c404d40c18ff2 0x133424084a70137) (w 0x2322104c429099e 0x21740958797038a 0x201c23384990312 0x1fe4031882f0412)) (q (w 0x3040d3844701c2 0x1b8c0b8822e8413 0xaba104c0e10412 0xa5413582691002) (w 0xc0c58483650526 0x82401181b90f2e 0x1ca441781a7104e 0x4bc3fc8063007a)))) (q (q (q (w 0xd8411082588413 0x7141b285a30526 0x1e5c40983031612 0x69c41381b9037a) (w 0x4bc3fc8063105e 0x8be64a81288443 0x82438381850442 0xf439480c101c2)) (q (w 0x8ba060c77d025e 0x5420c2c0e102ce 0x6d4104c14912c6 0x18c0c280390372) (w 0x616070816706b2 0x8bc383803914e9 0x12444038a0902de 0x59c0c284990942))) (q (q (w 0x5bc020403981c2 0x1df401c807f0e0e 0x1ca43fc812f0182 0x32841654039807a) (w 0xa4411488e08083 0x32540de810b0f5e 0x3840d3882701e2 0x3063e2824d0f2e)) (q (w 0x20ec47082f907f1 0x1d844ec81370f5e 0x7b403b86e3034e 0x61c060894b0252) (w 0x1ca4126879701c2 0x1df401c87c5007a 0xf61f083908073 0x18b2060c491089d))))))))) (q (q (q (q (q (q (q (q (w 0xdc4f3412f81c2 0x4bc56f8133089e 0x28da01bc1890932 0xfbc5f941858c5e) (w 0x2c9a110c47b081e 0x10c45f942298ad6 0x22c21b8a98845f 0x10b42198bf2849b)) (q (w 0x9ae4bc837084b3 0x2fca137cb750ec5 0x10dc5f942818276 0x265c13b8978852b) (w 0xc8e483817504ef 0xcee195855d14f9 0xd3e03680690c9d 0xd6e3d4806111ed))) (q (q (w 0x310a12cc48d04b1 0xea616682cb0cfe 0x5bc37882a5045d 0xfbc240841f099e) (w 0x186c2c58372845f 0x59c3c083490c62 0x9643c484cf045e 0x1e5c1108481083e)) (q (w 0x3ec1aa877e8443 0x9660b68562845f 0x2ac21d5c2f91a31 0x160c30743b3809e) (w 0x2645f943c78c22 0x136411084d487c3 0xfbe07289d68443 0xcf21fcc0e517e1)))) (q (q (q (w 0x191440b433d81d6 0x13562488caa881f 0xa0226cc16b1091 0xa060b1815f0132) (w 0x22c0aa8a9912f1 0xcf60bf8731067a 0x22c19e80950155 0xcf6240828d02fe)) (q (w 0x2352277c623152d 0x179c30c8b5704c2 0x13de4468b9089e3 0xb5a2b1c0cb0c99) (w 0x162e2e5861f0b72 0x952200c4010911 0x220a12ac2eb045a 0x9e4a680cb004e))) (q (q (w 0x13a423786d10079 0x224a244c02f044e 0x169417b44e98a06 0x2a2222ec46308ba) (w 0xff22fcc8f70826 0x1f8a043c395010e 0x98416f460f80c6 0x2e62e681e30172)) (q (w 0x98614d82eb0571 0x2f413080c31385 0x22a405b89c2817b 0x2f42e082f105ea) (w 0x2de14d84e10b9a 0x13ec11d80db0579 0x13840f1821b0382 0x2f605b801d0536))))) (q (q (q (q (w 0x173405e829b19a5 0x13ec11d82bc817b 0x43c05c40c38382 0x2dc05e80c30436) (w 0x2de14d84e1003a 0x111419586710035 0x17c16f82f50b82 0x86c14d851111ee)) (q (w 0x1a4c2708a6515ca 0xe0205cc5710b9a 0x1b2205ec4fd1292 0x79405e81c3167a) (w 0x138405b80b90a32 0x2f205cc5cd0d26 0x144c0f283830386 0x1a4c05b84e10a2a))) (q (q (w 0x2de29480b90b9a 0x300205cc32b09f1 0x22aa05ec48b092a 0xf9444540c38542) (w 0xd941b086030486 0xc22087cb051456 0x16842fd85ff05c2 0x2d545de845f048e)) (q (w 0xb9c05a41c381f6 0x5b408d869f066a 0xed462184cf0d02 0x2b3c4ff824713de) (w 0x78e2ec8558816b 0x149c130c52511e1 0x1c24224834485cf 0xbc60c689c685d7)))) (q (q (q (w 0x12e401084391795 0x1d1c0b381690c5e 0x1d742ec81e306c2 0x6402487390a92) (w 0xbd6197801d002a 0xb32184c11506c1 0x13c21dac2cb1886 0x2cac30f44498c4a)) (q (w 0x58227dc5df0b3e 0x18c453845118272 0x17060738c3a8a33 0x21622c4c0ef0b11) (w 0x18f4376461188ce 0x18b60b989be8c4b 0x1fa22e8c39d0ba1 0xccc2f5463d9696))) (q (q (w 0x1876076861c8bd7 0x17a22bcca1f0af1 0x287c08745e98a42 0x1936292881a821f) (w 0x290a20bc53f082d 0x3082338c62f0bda 0x276a33ac48d0966 0x22cc005467f9166)) (q (w 0x1a4e1828b228017 0x22ca33fc5cb0cfd 0x17ba368c34905ea 0x230c47e45ef8972) (w 0x23fc12985148ddb 0x17fa129c5c90b6a 0xb2a3cdc5e108e2 0x18aa170c2e305c2)))))) (q (q (q (q (q (w 0x134a171c49908ca 0x3645a8462b885a 0xa843eb821a8fd3 0x18c3bd48018b7a) (w 0x91c127850c9077 0xefc01e83bc9093 0x142c429800c807b 0x129c2d2884b8ad6)) (q (w 0xd544d289ad12fa 0x119435c484d8742 0x16e443946b98ef6 0x4ee09d8b1490a7) (w 0xa5a2f2c2e90bc9 0x83610682070662 0xc7214bc46716e1 0x12ec30c431d955e))) (q (q (w 0x16fc4c845ed8bda 0x21665d2885787de 0x2e044f581450a75 0x111c28788910cb6) (w 0x1943bd8c8100fe 0x196e02388a28a77 0x5f414b88590259 0xa5e402846701ce)) (q (w 0x39c099825f1901 0xd415a425f8ef6 0x97a01ac0e707de 0x14ec094425f82e2) (w 0x11a4415829701ce 0x273a12fc17104be 0xa5e42383950b7e 0x1dec14b8ba504bd)))) (q (q (q (w 0x15fc5eb42978942 0x20bc2d985b9054a 0xa5c12f8ba5108e 0x39e073877b190e) (w 0x17ea12fc16706c9 0x148451c4297890a 0x8f41fd856887df 0xfee32386de847b)) (q (w 0x1ac436e82eb14c1 0x15a607089f48a77 0x191e200842511a1 0x10fc512824b0ad2) (w 0x1e3c418864b0b4a 0x96a2b4c3a10f06 0x177c006425b8b4a 0xfa41e985fb0efe))) (q (q (w 0x10941df83b90052 0x1b5436b868d090a 0x12ac25387830f1e 0x20921f4c7970952) (w 0x23fc6788a790fae 0x20960788355001a 0x1b3c5d1846f052d 0xa4412877f07a6)) (q (w 0x1e3c39883bf0772 0x129c3c683a10f06 0x17ea014c78b0f2e 0xa421284c10a76) (w 0x142c2cf84dd0053 0x15b411f82050496 0x1e3c2b583e905d6 0x12a425583a10f06))))) (q (q (q (q (w 0xa43ca42978f1a 0x12ac3c1878f0c12 0x8fc1d085030952 0x137c26e859f040a) (w 0x81632b87928053 0x1e4a014c7970052 0xa467f846f8a36 0x140c3cb84df0f16)) (q (w 0x33fc237878a8053 0x1e5a237c5030a46 0xa5c5124205840a 0xa410286090f2a) (w 0xa63cb846f0a06 0x24d43bf88530019 0x1e5c25380290e1e 0xa64d680f10742))) (q (q (w 0x1e2c16f88010ec5 0x15ac28685dd0396 0xe84398823f0052 0xa63cb85cb0a4a) (w 0x14942b5866f0a19 0x24d43bf89ad01e2 0x8163cb870f0742 0x342b68bf919e1)) (q (w 0xd54014820507d2 0x24d44d6877f01e2 0xe8430487950a4a 0x1e5c25584a70e1e) (w 0xd3c21283be840b 0x96c36a86d70d1a 0x1e3c25584a9040a 0x27bc1d085250f06)))) (q (q (q (w 0x1a0422e42058e1e 0x3ec20084250d66 0x20c4231843f0232 0x14943c1878f040a) (w 0xefa08cc3a10e1e 0x1b5c346834f0d76 0x882102c56d0daa 0x88631788170f66)) (q (w 0xf0212dc17d0f11 0x1f7214bc38b11ea 0xe5422a438b8a06 0xa16142886087d3) (w 0x48222ecc7d09ad 0x2a7c32c453b869e 0x9be13787968caf 0x1e0202cc73100b1))) (q (q (w 0x7ea13dc27b1916 0x1c3c378827b0a5e 0x3c40ee807d00f6 0xd343cb427b80b2) (w 0x15413d8d108cdf 0x344213dc0590cde 0x9ec0da834d00aa 0x187a13dc79700b2)) (q (w 0x86c28e857b075a 0x311c2dc85bd0542 0x1734398827b1166 0x16602c81dd0f2e) (w 0x16dc21e8ac90c3d 0x16602c876284f7 0x21321a6c4210999 0x1e34137879319fe))))))) (q (q (q (q (q (q (w 0x42c3c3879700b2 0x1164014888a875b 0x2c042658b05084a 0x1e343c1878f099e) (w 0x9bc3c98a2b00b2 0x13422081008053 0xf2c32588310ce6 0x114a080c425098a)) (q (w 0x129c1c482810942 0x402140c4c90772 0x1e3c01484c5148e 0x1643c682c10f06) (w 0x1e4c30487950f0e 0x1084387810b04de 0x5c41aa82808053 0x1bc43c387dd19fe))) (q (q (w 0x3841378793122e 0xa402c810b0f2e 0x1e4c67f8355075a 0x164387879704de) (w 0xe2426083b88053 0xa424084530ad2 0x1e340708cff0fba 0x9bc3c9878700b2)) (q (w 0x43c26740298e1e 0x44c08c8786821f 0x9bc3c987890052 0x1bc2014c0590f1a) (w 0x10041df806f0a8e 0x1e5c3c1878f1856 0x1b0c2408029097e 0x1e4c29287870742)))) (q (q (q (w 0xa0602c878d04de 0x4bc1c48be51735 0x1e0c3c782810e1e 0x1b0c2388029097e) (w 0x1e4c29287870742 0xa0602c878d04de 0x1d8c088892f0c59 0x13ec2ff83ab0e7a)) (q (w 0xd544af87870742 0x172c39881690de2 0x1643c685250f2e 0xeae0b3826f0f26) (w 0xee41d6c389025d 0x1e1c26983a1083e 0xa41d5870f08ce 0x1643c68525094e))) (q (q (w 0x9bc3c981670502 0x11221d5c0290932 0x1f743c34449892e 0x904122850c88b3) (w 0x137c51a82ea89f7 0x100c528466f8a4a 0x1b4c2ab837d0e46 0x2c1434886df0cde)) (q (w 0x14942bc86a91456 0x1e3c34886cb0786 0x2c1451584bf0f06 0xd8a1e1c26f0f26) (w 0xf0c201c84909f6 0xeac13787930a4a 0x1e3439884490f2a 0xa425384590502))))) (q (q (q (q (w 0xa0602c87970b96 0x3c4117884b1449 0xe8441889a50b4a 0x1e4c02c878d0a4a) (w 0x1c3c140879704de 0xa43cb84b90f0e 0x12fc12d8220845f 0x8bc01484670f2e)) (q (w 0x340e589948053 0x20c43cb84a7117e 0x14941d089ad01e2 0x16fc2db80590f1a) (w 0x1e4c0148787087a 0xf942fd402984de 0x15a2117c4850992 0x1643c6848119fe))) (q (q (w 0x290212dc26f0f26 0xdf42ee89c90496 0x2e8c1df86810d52 0xb043c1878f0982) (w 0x1e3429287dd0d86 0xa06137879300b2 0xa0412dc25b0231 0x1e4c02c878d0f0e)) (q (w 0x18c45ff428184de 0x9bc3c981190f2e 0xa43c080590f1a 0x132c3c383ab894e) (w 0x44c08c42818502 0x2694200843f0202 0x1e0c3c784c91062 0x1643c685250582)))) (q (q (q (w 0x9bc3c987870502 0x1e1a080c7870756 0xa0408084c304b6 0x1643c6826f0f26) (w 0xa4302878080b3 0xa602c87890ec6 0xa5202cc3330ca5 0x18c446241018862)) (q (w 0x1d8c46587968233 0x1fc0808b4084b7 0x13340b786f10516 0x1e24152842117e6) (w 0x5c41ff87970ec6 0x1e24255825b0f02 0x1c3c07d846a8503 0xa43bf84ab0502))) (q (q (w 0x2d44f442818f12 0x48432d855b0cb2 0x2fbc3c040b581f6 0x1e3c05a8b52852b) (w 0x1c3c58182810f06 0x1e54014877f0f12 0x2d613787930c12 0x2d4262816d0385)) (q (w 0x1dfc3c4870f0f1e 0x1e4c30487950052 0x5b414a40b584de 0x2d426484cf094e) (w 0x1c3c3cb87630e62 0xcf45f940b58f12 0x1bc428c8bef0202 0x1cc40b6816b0f02)))))) (q (q (q (q (q (w 0xa9438787630f12 0xe2c4f441c38f2e 0x156c32d800f0fca 0x12140e18121023a) (w 0x1e3c38780fb016a 0x1e54014877f0f06 0x1e2413787930c12 0x11044d687e4816b)) (q (w 0xbb20e1c3d30cb2 0x1dfc1d0846f058a 0x2eba14ac7970052 0xb3c2d1878b0a96) (w 0x1e340e983b500c2 0x1e3c2f5856d052a 0x1b7434182810f2e 0x9bc3c986090f2a))) (q (q (w 0x1f520e9c0290efe 0x18467f4295871e 0x116c14a878b06fa 0x70c011873d03a6) (w 0x1a9c35983cb0d62 0x1e3c3c184850d12 0x1e5c26082810906 0x9bc3c986090f2a)) (q (w 0x1863c480290efe 0xeec1df85270721 0x18400083a30cb6 0x130404d8bef0f02) (w 0xa43bf8731094e 0x120405a87970ec6 0x1e0c24286890d4e 0x1e543c484830f1e)))) (q (q (q (w 0xa0413787930c12 0x2b404583e080c3 0x5c4145807f015e 0x107c21486f103a7) (w 0x18426687630f12 0x1e2405a8797054a 0xa06318834680c3 0x406152810103a5)) (q (w 0xa043c0816f0de2 0x1d8c3c4873100c2 0x1d8a030c0b50f2e 0x245c37887970202) (w 0x18603080b50f12 0x1e0205ac25b0169 0x462030c0b500c2 0x1843c340b58692))) (q (q (w 0x184233822080c3 0x4063cb806102fa 0x18425f8cff0719 0xa43c3877f0f1a) (w 0x404387826f0f26 0xa42f787968053 0xa603087310ec6 0xa2030c8570ebd)) (q (w 0x12d462941018632 0x88629387ec83a7 0x25e212dc3e7121d 0x36c52a426f8e8a) (w 0x26d422582be8503 0xba434885e4852b 0x27fc19983d885d3 0x19f433d8669019a))))) (q (q (q (q (w 0x160218cc02b0362 0x12444b44195832a 0xe2e0b68122867b 0xfa21c8c16d0241) (w 0xa6c0c843ab892a 0x9de13b8906876b 0x288209dc4b30275 0x91c18543bb85fe)) (q (w 0xb8616682cb05c2 0x32e2185c02b0b01 0xa4442882cd048e 0x79c57d8c288787) (w 0xf2c5d18ce883cf 0x57c20c815a87b3 0x15c02a82d482bf 0xf96537802887c3))) (q (q (w 0x1c9a113c227055d 0x18c3f7441981ce 0x112e03187ea8893 0x2e2a22cc0630fd9) (w 0x32441f446b8196 0x310444b446f8556 0x13ee35c88048967 0x171416b85bd0965)) (q (w 0x32432b44b383ba 0x17441e5811d0196 0xc1618286908ad3 0x12ca171c2e30ef9) (w 0x26ec01c81fb0c0e 0x18a43be81dd0a5a 0x482259ccb115d2 0x2414296c20300ca)))) (q (q (q (w 0xa9c252882f0606 0x3ec40387c502da 0x26457f44a58e52 0xad422742098412) (w 0x12a431c458188d2 0x1796596877c8b8b 0x17be01480ed151d 0x14b614e8c2f0a59)) (q (w 0x1b8c48281df03f5 0xaec42382f901b6 0xa43b0852d056e 0xe41ac816d094a) (w 0x119440381590ba6 0x1794234872901f6 0x25ac3be84b30ff2 0xc841f4415982b2))) (q (q (w 0x26450741df802e 0x12962aa860287d3 0x118a259c3311849 0x3321d1c0ff0746) (w 0x90417d452d988a 0xce019815885f7 0x3020acc08510a9 0x16ec53940c1888a)) (q (w 0x13342388a3e8aab 0x25c1ab816088e3 0x24b448e870a82c3 0x58606b813702c2) (w 0x9622e9c017158d 0x12cc2e88b031772 0x1dd43b3877b0dde 0x179607d82c1000a)))))))) (q (q (q (q (q (q (w 0x281407785310569 0xa6460c800e81df 0xad616080050b52 0xa2298c91d0051) (w 0x3b40144605961e 0x174e00d85d281db 0x1802303c34f1299 0x190c13b4601890a)) (q (w 0x18e6396860982ea 0xea2321c1cb1631 0x31442fe43a98ac6 0x36c3e84653860e) (w 0x195e24c87e881b7 0xb5a02cc33100b1 0xd2c040808503ce 0x306c495811115e2))) (q (q (w 0x171c019872d11c6 0xa2040c1730536 0xfb42ce41e78636 0x62c1468b408637) (w 0xa363a080288317 0x5d4396863104ed 0x196c0e1434b8efa 0x196e07d855b0242)) (q (w 0x47a21ac4bd0869 0x242334c06d0196 0x5d419e84d5063e 0xda4364409187a2) (w 0x2d0c600431f9a32 0xc0c60788dc867b 0x19be52f8c0086d3 0x48403289711251)))) (q (q (q (w 0xa439680fb0efa 0x19ce31c876702da 0x22c33980810ec9 0x133420f8abd0dde) (w 0x5b408980ed0052 0x2063b686390ece 0x3ec3b285c71835 0x5cc498467381e2)) (q (w 0x146c543861d0242 0x170c39684a10c52 0x18e43b3816d0ce6 0x3b404084a70efa) (w 0x1152040c76d0052 0x16c42ed8add0942 0x15f459b81911256 0xa4040870d08d2))) (q (q (w 0x148c3b8408181da 0x114c2608393077e 0x1acc21e85ff069e 0x17444d684630eb6) (w 0xe841ef87750ed2 0x181c5d4419193de 0x1dd43b483cb0d66 0x10843a9457d87be)) (q (w 0xc0c0c8857d1066 0x128431c876702da 0x646019877313de 0x6421a6c4ab0699) (w 0x18e43b3816d1606 0x15f63b4834e8323 0x1bbc04581730151 0x2e8c266841f0146))))) (q (q (q (q (w 0xf7c3ba87690afa 0xd94051c06501ea 0x18e43b3830302da 0x364364811d0246) (w 0x5b40c880c701d6 0x1b220c8c6390ece 0x12840ef87e9114a 0x11a41e883cd01c2)) (q (w 0x77e03281910e1a 0xe843b885230779 0x128422a83890726 0xcc3b981df01c2) (w 0x1db40c8870d08d2 0xa2040c77b0102 0x5040b140df81be 0x2eac3b2414182ca))) (q (q (w 0x2740a0832f06aa 0x12f407580d90d92 0x1db41528c0101da 0x31c08e80f10efa) (w 0x1c3431c876702da 0x19fa04ec08101c2 0x506314829b1256 0x59659485ed1801)) (q (w 0x1df20c8c29f0051 0x11ec0efcc01097a 0x184099429f8102 0x5b4386846915be) (w 0x18e43b3872d02ce 0x13d40e340618052 0x11542d885bf0bb6 0x11a42c080ef10ba)))) (q (q (q (w 0x19cc4d240ef8052 0x1dcc01480ef0e1a 0xf2a0e3c4a70066 0x32c32c83d1869a) (w 0x15a407a8a9f0716 0x5b458184cb090a 0xd3c1a686b288f7 0x12142b480f508f6)) (q (w 0x1c340b68b030996 0x129c3ba876908d2 0x9d223dc6390ece 0xd841b2824308f2) (w 0x11e624184ca84eb 0x11ec227844503bd 0x2043bd829f038e 0x50a0e3c76d013a))) (q (q (w 0x18a42ba861b065e 0x18e43b382a51802 0x27bc1a741df8efa 0xa7e01987730ed2) (w 0x18a42ba84311525 0x1cb414f83bf0a3e 0x170c01987730742 0x17940a08764853f)) (q (w 0x1dec39686ef0d26 0x71c04e86390ece 0x2694260829f0eda 0x1acc3be82a51802) (w 0x3bc38686730ba2 0x1dd43b481df0052 0x71c04080330ee6 0x120c240809d0eda)))))) (q (q (q (q (w 0x29a077c77b090a 0xec10441df92de 0x1b2418f8c0107f2 0x26c5fb84550182) (w 0x1bbc38682a708d2 0x59c0b7816d00c2 0x18e43b3848101de 0x3be04e81c70102)) (q (w 0x1b241fc803b03bd 0x26c22a831f054e 0x11a45fb816700c2 0x1bbc0b6870d038e) (w 0x27431c876702de 0x221456b80a680c3 0x29e0448145045a 0x4dc364807914e9))) (q (q (w 0x2fdc04480a7028e 0x11a40e3809900c2 0x59c0b6870d013a 0x18e43b3816f0dde) (w 0x86c490857e80c3 0x170c0308c090a22 0x3bc39683030efa 0x59c3bd81c70132)) (q (w 0x18e43b3816f0dde 0x4b40718ac480c3 0x27423480610052 0x1c340b786ef02ce) (w 0x18631c876702da 0x18460084690181 0x18e43b3816d0e1a 0x1df2030c09d0102)))) (q (q (q (w 0x2b1203ccc01054a 0xa4099812d006a 0x29e3148b28806b 0x1df40a180e3865e) (w 0x11a401a86390ece 0x38c5d5403582e2 0x1e401a870d0efa 0x1dec3b6809d0102)) (q (w 0xd5405340ef80c2 0x1e43be80ef0eca 0x5cc52f40ef8102 0xaf4377822b046a) (w 0x30243b285b904b2 0x50430a8a87065e 0x170c2ba8629014e 0x1d9c39687750ed2))) (q (q (w 0x3bc014877d0c72 0x20403c80350e1a 0x1dec04e876d038e 0x21d42ff403580c2) (w 0x21c04a86c880c3 0xcb4116823b12ae 0x233c09b813912f2 0x22c396814902a2)) (q (w 0x53412a815a80f3 0x2ac02a82850272 0x36436480950152 0x1cb454c807901d6) (w 0x3941d540798116 0x12e4268408188ce 0x237410f8c0e810f 0x256180822306ca))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,10939588632),(2,1491011),(4,548888),(5,77078097640790622163222690),(6,1148555359906676919),(7,2435204416456364179460),(9,125358822563987),(11,119860593524869),(13,119860593524871),(15,119860593524883),(16,657604719426961424),(19,247727118711201797),(20,1474612),(24,7674638256168252850309),(25,2040039),(26,138555176583265),(27,1013428674287050900),(28,2080933),(30,11953958589105315053572),(31,16980582625),(32,32038895677778925147488278),(36,12886237208),(39,468430992672219143),(41,537323407446474332455985873033),(44,14352044306644888641580),(46,1148524020603781280),(48,4612149940872228298812),(49,16979533911),(51,144294180267732053650733324577071138226180),(57,15570837667),(60,66498594847676158715363473),(64,123708816695429),(67,9445881507354093748432),(72,986394431199510660),(74,562985691106353184),(77,122060555886739),(80,1153061707440464034),(81,34064875171075012991923770839217135625),(83,140204444344510),(90,140200685936800),(91,127008962437301),(92,8707908163813708087502),(93,5071211535724672334564730135298228),(94,123709890871464),(95,136903292125337),(96,14698610836),(97,860288146155643045),(103,2150187984051626183588825012731929),(104,869294245227544724),(109,12148048019),(110,1035911485299957784),(111,10268876852),(113,140204444344383),(115,138550613057660),(118,1220660),(121,34088551653395),(123,30238717452295),(128,1148524018724503604),(129,25994340335139282386731012),(135,2535541388632694783153534759567392),(140,1148524020603625632),(151,15101100185),(154,3763527634444456501268),(157,137454054760658),(161,562985691710398496),(167,90713736273973),(169,77380660763244850986803225),(170,1004423675800354956),(171,11990775497364351410180),(172,689133765847523414),(174,1107986124788383891),(175,932349587209011350),(176,77077212170041940662968465),(178,9445881518897891885224),(188,139650258886788),(194,9408884439714115485872),(197,936861435388108936),(200,12013690932),(202,28412966742138079974432772),(203,436884902009765913),(204,138003474841748),(205,7969754636150751002757),(206,108311090102342),(210,65287455058441276850929701),(215,1013428675696337044),(216,1315106069726666756),(225,67964833663589081705067494736411017220),(226,562985691240636452),(228,1026919682631049348),(232,1324087980348203014),(233,9445881507354093674656),(241,6014201571313411670041),(243,12953559092),(244,1035927981732978822),(248,15089733919008555704326),(249,869299194305052825),(250,140204712927415),(258,18445188634452426693913051465051742226),(261,9445746396616225054880),(262,19949674366113580356673558),(263,3910993502292410744876),(265,9334863232799689334808),(267,468430992672546863),(268,554003234286264358),(269,102266259734690),(272,125352446599254),(275,490925348289355796),(276,1153061707440439407),(279,563017030140936269),(280,32989308690452),(283,1148557008704381090),(284,108099036849946628),(286,138554371768461),(292,30239925592079),(294,112711687209105),(297,631425288912419899384035377314),(298,105016045478050),(301,68727664648261),(302,140204713124047),(303,88515048603696),(304,89618318696548),(305,16979918935),(309,77378373754329416970027168),(311,106115557081174),(314,17614096554156082120668584334258864148),(315,140750441693344),(316,1148557008100360354),(317,77078097870489597529219142),(320,1135006621899997308),(321,1148544911525945506),(322,102266460979345),(326,115461875015732),(330,8560320693825529356452),(331,563007134804582408),(338,2089179),(344,563003285104599072),(345,17114800360),(346,3209981195395692404740),(354,33249297426088228964261943),(361,1026926276277772352),(362,104465886920854),(366,1121500773102297223),(368,307041168638452087100130238486),(369,16711950504),(371,10939736169),(372,37481238784529428497416236),(373,110621177075235400071102534),(374,463918594536169494),(376,1148541614937571473),(377,468429891281559557),(378,1148523470914871417),(379,88859885128367218314625047),(381,144296673280162957671179105701973771821095),(386,123617277219031559224901678),(388,2398355985746165424149),(389,3468379719367552835590),(390,257522661627167861782427672585),(391,21442624430087),(392,122602459422742),(394,51682885181459),(396,2150183032291469042063326497144853),(397,9445795942808457617584),(398,144296839149656702550584573363150118862852),(400,14832746629),(401,17181450402),(403,633902372972501819284898897945),(405,125908712800453),(412,869299743725289634),(413,1040457422635385037),(414,65894058020281562489299080),(415,8194355953691415560143200380420102),(418,495453140528439366),(419,9445881489758484709529),(421,1581224),(422,53332153065504),(423,1787965337627672585),(429,140203236565198),(435,4058752127208035393543),(436,563009331411722276),(438,68725986926624),(443,80273342496835),(444,140200014823577),(445,139103590686889),(446,11953958589105986699334),(448,887298196832829572),(449,896305396087570564),(450,950348591616016516),(451,124804368744580),(453,436884899660726280),(454,3837386690875602952217),(456,436884899660742664),(459,30225580753349873957486598),(460,125358017388676),(465,51682885427207),(467,125358352932996),(468,2068969204282341653205597420691462),(470,15100747845),(471,15436669062),(473,3837386691972967055367),(474,100617461989529),(477,68725651234869),(481,17614360195764928077464281604348329988),(482,140204712960220),(483,1139548160719028412),(485,15053020595190753755202),(487,923326993851793540),(488,1010191112170163814090788061216),(489,14647106643980540108804),(490,932334193106534532),(491,140204243116195),(492,67798659881706363680014104443079622673),(493,986377388634980484),(494,119860593524899),(496,104465886683271),(498,12953509940),(500,7637744775168665985160),(503,544994935452770372),(504,1153052362061488304),(506,17181941941),(509,13540410107939457957927),(512,468430991934496847),(513,3837386676580475330592),(519,1013428677173059744),(520,9076870068535266394318),(522,609138438975003868361523757204),(523,864790092891242603),(524,138550612819992),(525,5839020054),(531,563003284902903825),(533,66527634972742),(535,77379554490089513927573649),(538,9408771827179080302737),(541,1482915),(545,262470492332655769768214151186),(548,139103656943718),(549,139103254290528),(556,139103522725988),(558,633893310308972252761967747154),(565,2150158270771006118239077379776518),(567,247607957346947703477348016134),(568,2515281263461018213571061480964128),(570,441403896880578610),(571,15089914069593136472110),(572,563003286044237856),(574,9408852908469007302810),(575,9224371956933029675195),(580,59928820097061),(585,1153060609606402210),(589,1117016417478754424),(590,8412706209390170570900),(594,563000536124063789),(598,139101106806848),(599,2535563673064743729522496907083842),(601,562985691509088288),(618,120407261872268),(620,53327991848977),(625,25994340362177373765050388),(627,37782953708079925550268453),(628,31133566502751391032377410),(629,1153061706232332450),(631,17114833101),(632,77380661434359819607441570),(635,77078245372370848803291298),(637,138555176222816),(647,1031423831812808851),(651,1071984270166769830),(652,17114456257),(653,17114800357),(654,631419243840446821342454792354),(662,727992162744884645496250081284),(664,103915527094324),(669,14647012049694654382098),(670,1012666085185398941849200246788),(673,74356280566225577106915463),(675,140202833838225),(676,16979878009),(677,563017030409134125),(678,139103321989206),(682,1026945524106952836),(683,1639370194458083372),(684,436884902144081945),(685,17593863946245),(688,463918594066161671),(689,14499438108649850052614),(691,140202699489448),(694,201218077605934),(700,14610384306913283522592),(708,127558718234757),(709,9408911456361728368806),(711,1010196854899879905402200621122),(713,9445804950009323200717),(736,99515802632216),(738,53332421566486),(744,53332153065494),(745,981900731069595794),(746,1153058410315186401),(748,89618586804285),(750,60480052568151),(756,36573806527539157284364295),(757,292764215503224854),(758,1153061708849963198),(759,12953354292),(761,4612172464368527114300),(762,7047219239441146486809),(763,1031427680908943508),(764,9408965512752000385158),(768,4612235513113774497852),(770,2072628),(772,16711688354),(773,9150593987836841754772),(774,468422194498838549),(775,68177841807427),(776,123705327009928),(777,1153027620231053345),(781,1153061708313116862),(782,8412706192895818137760),(784,136901010202787),(786,16980123810),(787,127556302217379),(789,8302034753247350743200),(790,8191178622027722571921),(795,29139205824517),(798,1787980734951243780),(799,44131105681782115425001492),(801,1148545463832068135),(803,18445188634456356403893157350601146414),(804,1751936540138848260),(805,468430992404308006),(806,1135033558257049705),(807,1787965337157812228),(808,77077581316609641717039266),(809,563017027187785773),(810,1823994134176776196),(811,15101264019),(812,1842008532686258180),(813,67964833663589081705067494736411230233),(814,31435871731116694447521808),(815,3318025),(816,3350797),(818,3252501),(819,139102718148789),(820,29138736037893),(821,3350805),(822,468430992672677956),(823,65893984233305267651092620),(824,140203236532443),(826,140752589643984),(828,3219749),(829,3252517),(831,9445881505702342918306),(832,3252519),(834,3350823),(835,1769972931565568044),(837,1783483730447679532),(838,14499618272979467206722),(839,1819512527466643500),(840,1842030525603495980),(841,562985690569318417),(843,3910998008641286946860),(844,2150185501824687082370019671310342),(845,5839020087),(846,12148039704),(848,17614380562366242903174474958121779266),(850,468430991934283783),(853,3318085),(855,15570591846),(856,14942340130748496445506),(857,14610298737421724516418),(858,1765446242529656878),(859,2150187977402165231818591191613446),(862,9445746396615083819142),(863,1148541614803255489),(864,80273342496875),(865,57180846399558),(867,887266308109557768),(868,92368775725188),(870,32947139744644019507281964),(872,1148522920622260345),(876,1026900988382969956),(877,864771401797632064),(880,1134987379439861884),(881,139647775719556),(882,80273342496854),(883,819735405523927094),(884,1035908187637710950),(886,77380550686333686760734917),(891,16980385945),(892,684627416702812184),(896,68726724984891),(900,544992186539229222),(906,544996034964398118),(907,1008886589873487968),(917,544992186538844167),(919,140200686092433),(921,118760409899029),(923,140754200477865),(925,140204713017569),(927,170158797699022539169002621727426616852512),(929,1013422626436186257),(932,15053034108739421585474),(933,9408965501757622247605),(934,1148540514217672758),(936,544994935452770340),(938,563009333156831302),(939,9408974512256620175567),(941,67625804152854),(949,129757943210147),(955,7181320242),(962,1117012568181407864),(968,8523427195233286537380),(973,68725852823612),(974,761192459464155222),(980,140203236565190),(984,3837386693625053306912),(991,9408695262138332397718),(996,17114603673),(998,32989040254996),(999,3837386693622905561120),(1002,544991085618315332),(1003,125909249401001),(1004,103907540246564),(1005,9408663734191759048854),(1008,1116972980930379896),(1017,68723436593188),(1028,126459139006569),(1030,1002768005627685544232784904196),(1034,17046872088),(1035,1153045214162165920),(1040,563000536124137532),(1044,122105418783589787157012497),(1048,56631157776466),(1050,139105000063164),(1051,148380394030805228115620728096892842852358),(1052,1139534413736255650),(1053,92367299223639),(1054,140200014716967),(1055,247607957346947703477347958790),(1056,113260906021007),(1057,1071984270166614182),(1058,391843406298685460),(1060,468430990793498671),(1063,9445872506202152960148),(1064,34088551882774),(1065,140204578365590),(1066,84122774044758),(1071,1116981226327769152),(1073,56631157776435),(1074,936832844864536709),(1075,140204712886460),(1077,7121289985950399873177),(1079,12953575478),(1080,140200014823574),(1081,140200014921878),(1084,1031424932129874068),(1086,855768601864618126),(1087,84122707067016),(1089,30240126828564),(1093,262470492037476332793191841836),(1096,12617949331),(1098,9076843046387410395302),(1100,135252682399907),(1101,1148522370866495638),(1102,108097937136992260),(1103,91812912341014),(1104,4990047236500343779694526687797298),(1107,139102718148756),(1110,97866602414227),(1112,855784546259771542),(1113,1148522920622260386),(1114,120959433859220),(1118,1153061705292783769),(1120,140204712927420),(1123,51682885427219),(1126,972865490711019653),(1129,108308875313222),(1131,144296838723723621971026709771024144056324),(1132,423386197419933718),(1133,115461875466333),(1134,563017030878896181),(1135,91812912316438),(1136,32989040255012),(1137,100617461989524),(1138,5192928265382676990855906528378902),(1139,468430989786751023),(1140,34088551882790),(1142,1153061709118496990),(1144,10939580516),(1145,609138439122582330599483760816),(1147,13826056326),(1148,77380034150470326601253037),(1149,1153052362061512877),(1151,1148555905367113890),(1152,562985691106377760),(1153,423386198426705945),(1155,140750441808034),(1157,1148539963320828054),(1158,166646381761675270),(1161,103366375415972),(1162,2213857015963320467462),(1163,53332488495121),(1164,563009331411722260),(1165,2545947948336170573830),(1167,68725651431484),(1170,17249017980),(1173,99517749108884),(1174,1148517422460141730),(1176,92368640614409),(1178,391858252256043033),(1180,9408965512754617868478),(1181,1040437078246555702),(1182,1040435979809603719),(1183,30240126844950),(1185,9408839381174900383916),(1187,391851654179504153),(1190,238708374114467845),(1195,7674638263316085088398),(1196,563000534983155732),(1197,8117513256110117003314),(1198,1126035161940942995),(1199,1499283),(1200,1148553160883421371),(1202,136905708339353),(1205,141304291860544),(1208,1148517422661386385),(1210,140754200363191),(1211,454892702778163205),(1212,106115557081250),(1213,140754200363233),(1214,4058752127208035762198),(1216,936844940499099784),(1217,140754200477921),(1218,8117414164280642797713),(1219,981897982155816976),(1220,495453140528439334),(1221,74356280534697629862477956),(1222,468430991665971238),(1230,53332622442513),(1231,468429893093924934),(1233,3837386685926659637270),(1234,56631157776406),(1236,100616454529047),(1238,56630687973398),(1240,8191210148874247389319),(1244,124806717800596),(1245,15571148963),(1246,495453140528324646),(1248,125906229543045),(1250,8301827554674377588872),(1252,56631627538470),(1253,8781650092566125265041),(1255,990907379897245849),(1258,9445881518900173586611),(1262,140200014946457),(1263,9445881510652762488994),(1264,1153061709118496958),(1265,77380661402821424854696098),(1266,1026920778719633462),(1268,47833453633555),(1269,1135032458745421929),(1271,56630687506451),(1272,139104932520105),(1273,468427692258304017),(1277,14647012062339038109700),(1279,47832917008403),(1283,1107986125795115161),(1285,140203236565158),(1286,140200686092464),(1291,115461875015701),(1292,16912310332),(1293,3837377684776531107872),(1297,1153061705292939440),(1298,495453140528414807),(1300,495453140528439383),(1301,68725651284027),(1302,391843405828882440),(1306,468430992672809039),(1309,9445881489759759950000),(1311,37480611536681379444654146),(1314,17247993920),(1315,56631157809239),(1317,4021858637960634998792),(1318,108312969494662),(1319,468427692124086289),(1320,32040076422541273222185026),(1321,1148555359436914878),(1327,932341890627543180),(1328,269902968788186869195566759980),(1329,9408947490659057287334),(1331,140204712566957),(1332,119860593524822),(1333,9408947493957323702462),(1337,1026939476390346884),(1339,1153061706366836926),(1343,7969939277135114453000),(1344,1153045214430691535),(1345,8412697201091672653972),(1346,633902378211985201893505482950),(1350,138000857333908),(1352,68726725247067),(1358,99517749117090),(1359,47830903496711),(1361,563007134804754509),(1362,130307430326404),(1363,9408911461862038323398),(1364,3837386691975785865248),(1365,468430991464718404),(1367,463906499438460975),(1369,144296838723706290810476723457673614475268),(1370,468430992672694351),(1371,215511728767022),(1372,292766964148076561),(1373,9076667379610442653865),(1374,53332622385169),(1375,495453140528382039),(1376,103366241173657),(1377,1148557005885464738),(1378,92369245626500),(1381,1153060609606852828),(1384,855784546259615879),(1386,1013416029299212421),(1389,126455112474729),(1392,7674638263316085088392),(1393,292764215503224849),(1394,1044961022799421613),(1395,67706598095883976588689504),(1397,129757876101284),(1398,1008890439305035872),(1399,1153061707440578750),(1400,100616589467780),(1401,2150168177918503742550628370685956),(1402,120960776290373),(1409,563003285842878496),(1410,563000535318634528),(1412,562985691106394148),(1413,1148557009912447198),(1416,436884899660742676),(1419,463918594536169497),(1420,1148545463832068262),(1422,1153061707239112879),(1424,1153045214564819104),(1426,534838459649448171793478631492),(1427,1153061708313141438),(1431,140204713099439),(1432,17593863929873),(1441,923334691372802184),(1442,1139538264443338916),(1446,981897982155882520),(1452,631425590922509368908993396908),(1453,30830043577577798159613956),(1456,563017029805056045),(1458,563000534513369133),(1461,53332622811168),(1463,1747451633954234372),(1466,17114800297),(1467,8781695141205171814550),(1470,1121523862712123545),(1472,1134986279256858705),(1474,32038674285319895036256262),(1479,468427693399597124),(1483,1067474069577007252),(1486,9445800424966601416864),(1487,163422896224259102404061036553),(1488,454899300049502253),(1489,119687567288493311217205314),(1492,15089828501747556081668),(1493,391847256133115929),(1495,14905446628856175190060),(1496,68726724976693),(1498,972865490711109768),(1499,17614238573116594006839822205619388460),(1501,1148545463832297670),(1502,423386197419933721),(1504,3210048751038498021398),(1512,144296838723706290810587421937615168020501),(1513,391851654649405465),(1514,103907406004244),(1517,4612122903329531928601),(1519,391843405828792327),(1523,108308875436111),(1524,32040297616812779986280454),(1526,1148544911861424294),(1533,972865490711117847),(1535,1153061707239055513),(1536,119860593524904),(1538,140754602934447),(1540,140200551743650),(1542,563009333223759925),(1544,18112131092258351762118115267283402758),(1545,2028404388097684947838993942331398),(1546,14905446628856040955950),(1547,563000534983155748),(1548,47834259185671),(1549,1107986125795016852),(1556,6494042131851214160008),(1558,1008890439170834528),(1561,1031427681043259561),(1562,118478567708927282362368006),(1564,1148540514217754688),(1570,1324114371378864147),(1582,10773348928149528936452),(1587,1116971880478351369),(1588,1116976830361927800),(1589,9408956494009484279928),(1591,1117016417612955768),(1593,1148554259388268664),(1594,9150233644883486449689),(1596,1139536614974103716),(1597,84122774044726),(1601,815247201072857241),(1602,1153060607593136290),(1604,4058752127208773836847),(1605,35735805804561),(1608,562985691240636436),(1612,1135007721545826428),(1613,7121298993149788831904),(1614,1121531562515169449),(1617,1076417492459118630),(1618,9150598490336890814584),(1625,9445602257236074447001),(1629,53332622712849),(1631,837766848812695697),(1634,3579060199205053341716),(1635,468427692258238472),(1643,1035933475532513344),(1651,127005875339414),(1655,35735805788177),(1656,1130507972356915350),(1657,125355600846953),(1658,124807321936022),(1662,1035951067718557792),(1666,1035927977974374454),(1667,99517480640665)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2722931 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa204ec3250051 0x6cc01440a9837e 0x36615b80288157 0xa2077c2bb0051) (w 0xaf401441418572 0x53615f8028828f 0xa2074c0e90051 0x34c01440d781ae)) (q (w 0x5460dc802881a7 0xa20adc29b0051 0xc4c01441b3853a 0x6ee0dd80288373) (w 0x7220dfc1c10051 0xca401441c1854e 0x7264898028838f 0xa20efcc1b0051))) (q (q (w 0x2774014420991c6 0x8ae49580288447 0xa2116c9b90051 0x299c01442358cce) (w 0x4e009802884b3 0xa214dca9d0051 0x17dc014429d85ba 0xade4e08028853f)) (q (w 0xa215cc8790051 0x25c401442bb8a1e 0xafe5be8028857b 0xa216ecac10051) (w 0x250c014431387ea 0xc964968028863f 0xa2194c8910051 0x344014432d9866)))) (q (q (q (w 0xeae641802881a3 0x84a05dc2a70175 0x18740144213854e 0xfe62c4802887eb) (w 0xa221dc43b0051 0x273c014444f8e96 0x134634e802888f7 0x105a05bc0b70051)) (q (w 0x281c0144417854e 0x143e572802889eb 0xa2288c5c10051 0x2a3401440e781ce) (w 0xed61da80288ad3 0xa220cc4190051 0xa54014457d9a0e 0xa061408028852b))) (q (q (w 0xa20b0c1610051 0xa9c03c402981b6 0x1d14322827680f3 0x261419240db8306) (w 0x6e40a342778a62 0x119c01b42a78366 0xbf617e8304806f 0xbc6258848d05e1)) (q (w 0x3ba182c1771641 0x18c451d448d8b66 0x128c3fb457f8512 0xfac2ab45818606) (w 0x162618185ff11ba 0x29ca2d9c28f01dd 0x1645b745c1888e 0x92c12788e88bb7))))) (q (q (q (q (w 0x1db405a87f8849f 0x17960c888ac816b 0xbe43b680df053d 0x99c29a82028bef) (w 0x181e0dd82bb0f3a 0x185665f88df03f1 0x15f425c82570c3d 0xcbc0e587eb03f2)) (q (w 0xd7c3fc82cd02de 0x185437d879f06ca 0x1e742fb874501e2 0x1e7c24685690576) (w 0x3bc0d9828f0412 0x95e30381bb01be 0x181c12b825f0251 0xaec3ce85f701be))) (q (q (w 0xa7c3b642578eda 0x95c3da80df03ce 0xd2408c876c84af 0xdc208cc7b502f6) (w 0x18c41a4817504de 0x97e2bb87b50512 0xa7e53b84bb14d1 0xaee30d859b07e2)) (q (w 0x184a14fc437053d 0x27ec36b43f18512 0xec41db82eb0242 0xfbc3a8802f1552) (w 0x1e7c3e3852709be 0x1bec14f85990a9e 0x186c25384cd157a 0xa7c29a87ec853f)))) (q (q (q (w 0xaec29787ef07e2 0x97c06d87eb0692 0x1c643da86310512 0x2aea08cc76d0232) (w 0x15fc137857713aa 0x4641a185cb0eda 0x1cda08cc7b50c62 0x1fd43b685c30c62)) (q (w 0x17f208cc7b50232 0x11142e9425f8b46 0x27c10d426f888e 0x15d425e841d12c2) (w 0x17e02f8542853f 0x59215dc5af14d5 0x5dc25c862f1642 0x28a20b2c3550b96))) (q (q (w 0x294c30f87730ad6 0xb9427387f28687 0x1f54134833708ae 0x10a40528361099a) (w 0x20c21a86ef02de 0xe5435186611802 0xe245c786b10796 0x1d9c18187690eea)) (q (w 0x20ec24182a50696 0x16c36488db0046 0x152c2ff85fd0c02 0xd0c2db85df19e2) (w 0xc0c16081630126 0x1cb42e584f51076 0x1dc4070895f0ece 0x5c4085835519e6)))))) (q (q (q (q (q (w 0xd2c0b2876f0eda 0x22d444d405b8ef2 0x1dca041c0e1072a 0xb7c49e81cb1392) (w 0xaa2049c5cb06aa 0x24c14782ab0616 0x159c04186c9008a 0x13d402d8303094e)) (q (w 0x172c1aa872d0226 0x257c41d87710ece 0x294a02dc34b0ef2 0x1a32041c35510a6) (w 0xbf451586010906 0x15b436a86df0d0e 0x15ac30f85df0a96 0x137c38a87cf1552))) (q (q (w 0x1da43ba80830ee6 0x5b43bc876d1076 0x1d9c0b2876f0e1a 0x172c1aa82d50396) (w 0x28c36440938696 0x3ac091811d1202 0x20ec0b680c701da 0x1dcc56d864a8147)) (q (w 0x129c1aa82d50396 0x339a052c7790eda 0xe540aa83fd0476 0x2940f286c9011a) (w 0x1284266841f0146 0x129c2b3876d12be 0x5b41aa82d50ef2 0x1d9c0b2876f0e1a)))) (q (q (q (w 0x1484049408d8696 0x20e04187730ef2 0x254237828f1135 0xd2c3b387690606) (w 0xd3453040938e1a 0x1da43ba820f0e02 0x18b437740a38486 0x296396821d0d26)) (q (w 0x28ac24284830145 0x65c1b08243041e 0x28e41d877502da 0xb0405183e50ecd) (w 0x3ae0b287648147 0x18aa0aac62f15dd 0x59624c84b702ee 0x2b6c1d08af50771))) (q (q (w 0x300413786710ee6 0x59405e841f0866 0x2f4043876d0efa 0x21e3be862f02ca) (w 0x24c4178818d0679 0x3ec07540bd80ca 0x1df40aa80bd0242 0x119c386826706ba)) (q (w 0xcbc3b3876d010e 0x1bbc2a3877c817b 0x2f41b2816582d2 0x1d9c04384670e1a) (w 0x5941b040bd8932 0x21c233870d017a 0x3aa05ec4990ece 0xd6c3b98adb071a))))) (q (q (q (q (w 0xfd425f862f03a6 0x119c24c870d02ee 0x2f418182f9010e 0x1df43b6883b0ece) (w 0x5b41a640878696 0x21c3b7834b0ece 0x51c0df8324817b 0x56c076853101d7)) (q (w 0xb54049877103c2 0x257c04680830d92 0x2ea43b2802306aa 0x1cb407880f901f6) (w 0x1962046c1130ed2 0x156c090804b8096 0x120c1e5808d08c6 0x1dd418a84cb16d6))) (q (q (w 0x1df441d85cf0ed2 0x1dbc1a5876702da 0xa7a049c0bd010e 0xa3419084cf083e) (w 0x293427b85b708a6 0x172c253876702da 0xc9410a801112be 0x24c1a5877d0e5a)) (q (w 0x182a008c0870ede 0x16dc2ef85ff0902 0x440a382f909ee 0x173c3968325042a) (w 0x24c25381131076 0x460ad877d010e 0x4404e80a9028d 0xbe4075401182b6)))) (q (q (q (w 0xb543b880a303c2 0x2bc436480a50106 0x3c4f4839b0022 0x173c3b4872d02b6) (w 0x156c25381131076 0x484034811d018e 0x1df41aa876702da 0x1dbc1a5809312be)) (q (w 0x1d243804011810e 0x193c32c820f0af2 0x25448080c90486 0x1d940088bdb0606) (w 0x2f441d87690eea 0x1a42ad811d0126 0xd2c3b3816d0242 0x2fa2008c0870ede))) (q (q (w 0x24fc04a80c91566 0x20e2f5820d0522 0xf2a04ec3a1019d 0x2c142428ba30cb6) (w 0x3c14c89e9013a 0x48403480110106 0x1da43ba811d0ab6 0xd2c3b3816d1076)) (q (w 0x1dbc04984a9017a 0xdb41e54011810e 0x12a4008808d0107 0x1d9c0b680bd0126) (w 0x1da43ba877d0696 0x21c3b7883b0b9e 0x8ac3ed877c8023 0x1c340ad872d01be))))))) (q (q (q (q (q (q (w 0x1d9408587650022 0x1d9a046c0110e1a 0x128433740938696 0xa9415e82770112) (w 0x24a04ec72d064a 0x28e043876f1976 0x3c421a824d1801 0x25c13281cb11b2)) (q (w 0xaf404e83570aee 0x28c37782a50e5a 0x1c340b8877d01be 0x3062051c08d0022) (w 0xe540e1847b087a 0x26c2011c3df0046 0x26c01186c9158a 0xf7c2508ba30796))) (q (q (w 0x12ac25387690eea 0x21452f40238952 0xbf455c409b857a 0x12cc1e58691014b) (w 0x26c377816f084e 0x300404f8163158a 0x1dd411f83570046 0x129c15287690e5a)) (q (w 0xbf2011c4a90956 0x2ebc1b0836304d2 0x5bc21386b10796 0xc9404e821d0dde) (w 0x28c25584a90046 0x234049877d02e2 0x1da4396877501be 0x1c34043876f1076)))) (q (q (q (w 0xf4c2e240238022 0xac211868b0d62 0x1f3439f8331175e 0x24041218427038a) (w 0x236181816f06c2 0xd3402d84e514c1 0x28ac38084810906 0x2343b2820f0216)) (q (w 0x25448083610486 0x1da43ba816f084e 0x1c34043876f0b9e 0xd2c3b383030022) (w 0x1e202dc83b0046 0x255a03cc4a1086e 0x10d44858c09050a 0x2642188865158a))) (q (q (w 0x1bbc03c8c010ace 0x5c4011872d00b6 0x1df415280110e1a 0xb8c3bc40118eda) (w 0x98c3b640238022 0x1de4011876f006a 0x13442840118022 0x168c5b2402391d2)) (q (w 0x16e65d8070806b 0x1532038c4b7085d 0x1d64312407980c6 0xa243108838810f) (w 0x1e603c8011010e 0x3012043c63b0625 0x20b431d84ef18d6 0xfc3ac863b190a))))) (q (q (q (q (w 0x1cec3fc403f892e 0xc22046c3ef0a9e 0x3cc32a833f182a 0x1fc4160800510a2) (w 0x23040648bd48127 0x24c19887f91566 0xb04002808d071e 0x12b455787f11742)) (q (w 0xa4426f83b300f2 0x16dc45340798a4e 0xbe4070883508ce 0x213a046c54f0556) (w 0x31c24b84670c76 0xeb41f7854f011a 0x21c14880790e32 0x1ada03cc03f08b2))) (q (q (w 0x21e14880070162 0x1e422482370ff1 0x26b203cc03f0e8a 0xc74163808d8882) (w 0x2272049c2c1000a 0x276352809313fe 0xfe01f806300f1 0x4403d80750fc1)) (q (w 0x27e15c801080f3 0x42051c1b70021 0x42054c4e10fae 0xcb400840bd8a6a) (w 0x3ae1aa8728819f 0x12a079c1dd0021 0x961e083b9004a 0x21f2025c07f0021)))) (q (q (q (w 0x1fe0b8815f1082 0xfe008837b007d 0x29a20afc6350625 0x58e49c861f097a) (w 0x420b2c52f0021 0x80c008415182a2 0x6fe0558010836f 0x4203bc0770021)) (q (w 0x6ec00841c38a6e 0x776001874e8377 0x34e069819101dd 0x3420f0c2f910d5) (w 0x4408984d101be 0x7960fc801081a3 0xc920ecc1d90021 0x7e64c082bd15c2))) (q (q (w 0x42101cb750021 0xc357420d993a 0x8ae45e8010842b 0x4211bc3470021) (w 0x38401b419b8336 0x7fe0ff8010806f 0xd6c141840d0b35 0x14a431887a90ade)) (q (w 0xe6c0e58bc08477 0x93607d85130a2a 0xb3c141c39b0c85 0x93415d832f17a6) (w 0xa162e4856f01f6 0xa6617c830305b9 0x8e214fc2fb11d1 0x214401182398056)))))) (q (q (q (q (q (w 0xb5c0ea8530857b 0x722167c15b1132 0xb5c0ea83250156 0x172c0ad82cf1132) (w 0xed2055c01106aa 0x2b420e4c0ab0072 0x12341a88a4d0222 0x10ec14d895f08a6)) (q (w 0x16c40ad849901da 0xb7e458801085bb 0x5041a882cf0021 0x56c076843b0536) (w 0x5b437e42cf85ba 0x5bc38d42dd8dd6 0x5b440342e382d2 0x2ac16781c90e52))) (q (q (w 0x171c32089828157 0x76e0ed80108393 0x82167c0630f3d 0x1efc0788c8b0a8e) (w 0x68c0e487e105ea 0x1ce43b083f30342 0x54a0e4c3810092 0x445f686e90a46)) (q (w 0x68402481c90dce 0x1b6437283cd11ee 0xe043b0862f0726 0xfcc1f687610d7e) (w 0x7f400841c98702 0x2f4039838085cb 0xe62039c1c90732 0x170c2ea42f18392)))) (q (q (q (w 0x1cd217dc62f0a66 0xf741eb83270b96 0x1f8417382f502aa 0x23c431783a105f6) (w 0x12417884e50ec2 0x1b941c081c900e6 0x7263cd847880e7 0x189a173c5390021)) (q (w 0x440ee80490a5e 0x1b8a17ac38105e3 0xef41d0874f17da 0x6840bf80af00ca) (w 0xe9c00882890702 0xe24527802107ee 0x23dc039871705ea 0x2be3728399079a))) (q (q (w 0x3c407d87bf0e69 0x13a217dc1a10346 0x14bc37484df0cda 0x1714090806503fa) (w 0x99c2a8876105f6 0x78c0cb85f3065e 0x2bc39c816d0bb2 0xe241bb80630dc2)) (q (w 0x1b641c081a1149a 0x1b94039871705ea 0x1bc01040af8022 0x293403281fd0516) (w 0x4429c82f50342 0xbd61c080af0eb2 0x1d6401986c70dd1 0x1b9417a8381015e))))) (q (q (q (q (w 0x26ec29186e8815f 0xe04057851f0db2 0x2bc2728260815f 0x38c1b042618702) (w 0x189c39c816d0bb2 0x170c1eb832b0022 0x1d8410a82610eb2 0xe1c28f8b450dc2)) (q (w 0x1cc38b8381149a 0x31e400840e3815e 0xc47842158eba 0x14a44dd400389ca) (w 0x1b6a130c0af0702 0xe0417c85d90e5e 0x131c027812085eb 0x1acc0128659069e))) (q (q (w 0x19b424284830796 0xbd42fe859f0c06 0x293c01080c90196 0x984374854f0ec2) (w 0x1c5c07180af0006 0x1b041bb838900e6 0xb1c09040258702 0xae40fe86e700ca)) (q (w 0x99c2b680110a12 0x5b40f18197042e 0x79c35887390dba 0x1214241859f0cda) (w 0x51c17c86030bfa 0x68c2a784f3004a 0x98437480c70342 0x1c5c05780e30006)))) (q (q (q (w 0xe24526838100e6 0x1daa001c6c106ee 0xe040578003017a 0x256417a86e28007) (w 0xe240718a4f0042 0xf02012c0730e2e 0x7f40328123098e 0x9400885350516)) (q (w 0x293c01081a1149a 0xe2407180af0702 0xe0421d80730e2e 0x8541c0800305e2) (w 0x2bc1c08a4d070e 0xf5c12e83dc8007 0x1d6437185c309de 0xbc2012c6e10a92))) (q (q (w 0x57c3c240738226 0xf3c1ea83db00c6 0x2ea057c6e1004a 0x179c2e18867062e) (w 0x98c4f886e30946 0xe1c0318785015e 0xf6c1ea83850006 0x1b943708025079e)) (q (w 0x2be17182dc804b 0x74a05dc545082d 0x151417440e38c5e 0x68e1e6833a82bf) (w 0x1c20c5c4370315 0x18cc05040718302 0x60629f86cc8143 0x5820e9c53f14c1)))))))) (q (q (q (q (q (q (q (w 0x49c0294161803a 0x49e29082ea80a7 0x26a0f1c5b104f5 0x5cc13b409b802a) (w 0x856293829683fb 0x4210bc4df0bd1 0x9fc008426184fa 0x6d60da801084c7)) (q (w 0x4213bc2870021 0x14ac008427b8512 0x9fe145801084fb 0x420f5c1eb0021) (w 0x9c4008427384e6 0x1f603e801084e3 0x4203dc07b0021 0x754008407580ea))) (q (q (w 0x75e0eb801083ab 0x420dec1bd0021 0x7b400841f783ee 0x7be0f7801083db) (w 0x420fdc1fb0021 0x150410240118402 0x8160dd84fc8403 0xa1e37c8c7b0251)) (q (w 0x13f2144c5cb0071 0xce464d428b817a 0x27243724297830e 0xa6a15cc1cb0db2) (w 0x69c01281c50366 0x1b8a163c19f0436 0x1b6c06881c10f52 0x7060cf8383058e)))) (q (q (q (w 0x7ce474832f03e5 0x3cc37381c50db6 0x8cc0df82b90dd2 0x72c0d380250146) (w 0x7640e0423383d6 0x1f640f941c18466 0x7ce01281c50db6 0x1ba40f981bb0571)) (q (w 0x7ac0e581a70382 0xda414b86da8383 0xae405c82050a9e 0x1b9c07981d50dd2) (w 0xe1c01282330382 0x7ac1ea83db034e 0x2e6001819f03de 0xb9c2eb85c30dc5))) (q (q (w 0x18a437141c18fc2 0x7e20e0c7e10382 0x5c4025865d083e 0x261c11181ef8dce) (w 0xf6c1e78525122e 0x7ce37c819f07aa 0x1ba42b78165154d 0x11342408c1683f3)) (q (w 0xe140d3800308da 0x88e0cf80250606 0x8ce372883d1391 0xa5e47082390f99) (w 0xc0c36d8631046d 0x26b43724237804a 0xb1e059889c8573 0x6b416382970571))))) (q (q (q (q (w 0xa441d987cd11c2 0x6b6089852509be 0x6b214bc24f1911 0x6b611986e7046e) (w 0x7cc4c383b503dd 0x34436d86e5122e 0x44c00181ad051a 0xf541ed83cf070a)) (q (w 0xa2a0d6c7170a4a 0xa3406886db03e6 0xe1408983870006 0x1c5c0d686d90dca) (w 0xa2c11b814e83df 0x1b641c3800303de 0x285c157414f835a 0x180c01241ef982e))) (q (q (w 0x384229848103c2 0xe141b486db04f6 0x67c0d380a30a9e 0xc05e828b09f2) (w 0x1ba20f0c025070e 0xe0c1c381ad1776 0x12fc0f086d90dc6 0x1ba40d686e283e7)) (q (w 0x6b60f086d9097e 0x6b60d6816503e5 0x1cc0d6812f0e2d 0x168c4ad40738006) (w 0x153c30185fd0902 0x6b60f781a709fe 0x113c373814f03f1 0xe1c2ff85df0dc6)))) (q (q (q (w 0x11ec24084670706 0x12406f838508a2 0xc01280d10226 0x147437441e180e6) (w 0x6cc0a781bf0172 0xbe414c86e3029a 0x5c402581e1050e 0x120438b8917130e)) (q (w 0xf54228847b08ce 0xe141c183cf07b6 0x34406f86db0092 0x941c3800300e6) (w 0x2f410240498226 0xe1400180be80e7 0x1243f0803303ba 0x59453140498226))) (q (q (w 0xe0c28940b981e6 0x1b8c1c3856f1376 0x9bc22640bf82ca 0x12640c7840f0416) (w 0x18fa0a7c6450006 0x12437c84db0872 0x7760018455018e 0x7740f0c62f0dc5)) (q (w 0x53c36d849902ee 0x7762a386e2829f 0x12437c8cef0042 0x7ce13d837283df) (w 0x7e63e686e70682 0xcbc1a08bab0dcd 0x81637280490df2 0x7e417c827b06e1)))))) (q (q (q (q (q (w 0x1b6c0c18645040a 0x1afc371418383de 0x10b4219849c83df 0x31c0ee809103de) (w 0x117437440918306 0x13f427f87910b1a 0x10f41c2819f0342 0x63c35e809108a6)) (q (w 0x1b941c380030c8a 0x1b8a048c183018e 0x1fca0cfc4d70972 0x19c2938bb11496) (w 0x1bc0b486930db2 0x10e41378021035a 0xddc20f842d0866 0x32c1c380030d82))) (q (q (w 0x1b6c18181830192 0x12437c80250122 0x53c37284650fc2 0x840f0819e8043) (w 0x7ca010c49902ee 0x1b8c3188175040a 0xacc37140918db6 0x1214252414f85ce)) (q (w 0x19541e58baf0307 0x32407b85d10cb2 0x12141ec419f8196 0x196434a857904da) (w 0x32c06485630c9e 0x5b418181c90d32 0x2fa0d0cbdb0486 0x85c37480bf8b92)))) (q (q (q (w 0x25414586d90342 0x1f8448086e30446 0xddc048816d029e 0xe1c00180250d82) (w 0x12437c80210e2e 0x2fc37140218dca 0x2fe29381c08123 0x118c21f8a3509d1)) (q (w 0x137c1d080fb126a 0x10fc29e86de829f 0x27bc1d084e9024e 0xc341df8ab50343) (w 0xe8455182f3029e 0x24437484df06ee 0x9402486f9017e 0x1cc36c81c10dca))) (q (q (w 0xe00183870042 0x9613f818d1389 0x19a45ad4049810a 0xb92028c0510742) (w 0x1ce13f80f302ca 0xb544ae81db0005 0x86a042c5c719ea 0x1402048c26304e6)) (q (w 0x24fa05fc55d0726 0x169407d89350a0a 0x6b603e8ad4829f 0x2ed4098810d0005) (w 0x78603b800283bb 0x1c9a0f7c3a11345 0xac0d841f980c6 0xa4c3f982ab040b))))) (q (q (q (q (w 0x82e33c868705fe 0x88e24584951699 0x43608681070005 0x8ce08481050005) (w 0x8de250839308a9 0x6da143c1071315 0x18c4115428b84fe 0xa360dd80ee8457)) (q (w 0xa320eec8cd03b9 0x30b2146c0130322 0xa66096813100ee 0x4245768c2d0335) (w 0x7fa0cdc1710532 0x66a0f4c1b703d2 0x30c008419b88d2 0x86a061c2d505b6))) (q (q (w 0x22cc15082d503aa 0x98c0db42998fb6 0xa8c0ed81c08543 0x5720e0c87310e2) (w 0x1dc03e8003020e 0x5340df8324820f 0x14c411f88070e8e 0x53611f874701be)) (q (w 0x27fc557829f1825 0xccc148802306be 0x3cc0b280108047 0x76c573829882bb) (w 0x6dc00880a3037a 0x1ff438a87fb017a 0x9a437e804b02ba 0x1d1c13382450482)))) (q (q (q (w 0xc03e8128837b 0x21cc0ed82a3185a 0x59c197810b05aa 0xc0c0de890106be) (w 0x53418180230f42 0x20143ff87cb0f6e 0x201c0cd88030896 0x18c413d8cb28047)) (q (w 0x8c403823f0e8e 0xbc01688828047 0x53634386b4805b 0x117a0dec2ff0461) (w 0x162a118c461080e 0x8ac403423f8622 0x82c2048ab68483 0x1ffc4de89c91062))) (q (q (w 0x200c22588050046 0x2e43fe42458336 0x172c2de815b048a 0x27c3fd40b9900e) (w 0x1ff461689c9048a 0x2e416d80f303b6 0x201c14c821d0b96 0x3cc5bb40b98e8e)) (q (w 0x201a122c1650ade 0x2e2134c0f110e2 0xe8413481cb131a 0x201c07882450ffa) (w 0x3cc0f787fc8173 0x1b0c51541ef8396 0x1b5410e868d0d0e 0x102411f856d0da2))))))) (q (q (q (q (q (q (w 0x26b44d2856b087e 0xa1a11fc3a112fa 0x91458c884300fa 0x1ff40b2856f02ba) (w 0x1f2c05c81ef047e 0x112c40287ff0e8e 0x1edc011819b1006 0x8e40385cb0482)) (q (w 0x4205cc0f319f9 0x8c28f80b9020e 0x201c0cd88030b96 0x1ff450587fa8047) (w 0x66c40185250a4e 0x1d5427440b9900e 0xefc1de84010912 0xe840d381e500ca))) (q (q (w 0x7be0698002820f 0x7de03b807d03ee 0x21fa049c2c30125 0x79411fc15115da) (w 0x41c0e280df03ee 0x1fec3fe84df1546 0x1e843e580bd02ca 0x201412087b70046)) (q (w 0x66c40180b90896 0xe9c2bb85968173 0xbbc23d821b154a 0x6fc09280c5028a) (w 0xa340c883290376 0x30b400181c5088e 0x7ec03b807d034e 0x20143a380b90022)))) (q (q (q (w 0x201c0cd88030896 0x8c3d082410f6e 0x1f40f681ee8173 0x27243fe40c580ee) (w 0x41e05e81650ff6 0x69c0e280df047d 0x200c2258805036e 0x51612087b70336)) (q (w 0x23a4197813700fd 0x12c062800315da 0x72c0a2807700fa 0x1e8405c81cb020e) (w 0x3c403f40238046 0xeac09c8c09127e 0x1fe0e588070e8e 0x1fc3d0810b0531))) (q (q (w 0x1fe403874703d6 0x185a005c5cb0015 0x4b205cc5870b22 0x5c403e805315da) (w 0x1ff40d5809c80a7 0x2f40b281070ff6 0xa4408987ff0a3e 0xc940e28c910056)) (q (w 0x9cc13188070e8e 0x200c22588050046 0x27612087b70336 0x274604805303fd) (w 0x71464881a7018e 0x2c3d083250272 0x201412087b7100e 0x1fc0cd88030896))))) (q (q (q (q (w 0x1d1c048827f04e6 0x2942005c02304c6 0x30c0ff402397ce 0x1fe03d828a80a7) (w 0x2762a981ab09d9 0x6da061c44b1009 0x75c02b821b037e 0x5940ec889480af)) (q (w 0x157c131859c818b 0x10040d04107817a 0xc3455182f3077e 0x4e626f85250742) (w 0x1c241a283fb024d 0x61447d8252824f 0x63c13541458ade 0x15e02b81fa830b))) (q (q (w 0x7c00d80170005 0x5a00dc42d002f 0x1f4010401f902e 0x646151818f80ee) (w 0xeaa0cdc00b0fd5 0x19ec36741a1837e 0x2ec41141a78362 0x5b4055871083af)) (q (w 0x28fc239847483d7 0x1f400141ed8522 0xa9c1398057036e 0x34c05e80df0756) (w 0x1ec410540d38376 0x90c13686950d1a 0x2f6c48080950392 0xf0a0e4c16d0606)))) (q (q (q (w 0xcc45d785db101a 0x714181809506c2 0x69e0d3858883df 0x5540fbc5ed002d) (w 0x26400b423f8c5e 0x9161258b848483 0xb120d0c1a10649 0x7ea114c32f0452)) (q (w 0x61c05a42538396 0x61e0e581e4816b 0x6060de81811231 0x83c2f181a70fe5) (w 0x9b421381810196 0xd84121820b0d2a 0xc0c0b68095032e 0x2542618b648303))) (q (q (w 0x82e2a88c0c834f 0xa4418c81a70329 0x69e64881c50056 0x7920dfc1bf0541) (w 0x1c6a134c2d104aa 0x4140c7426b8336 0x2a12099c12d0266 0x764008426d8b92)) (q (w 0x288a008c16504e6 0x9841f4428785f2 0xaf402c866284c3 0x21c02cc02b019a) (w 0xa360d381ab010f 0xa7e3408c450c9d 0xa360e2828d1921 0x277c136809111f1)))))) (q (q (q (q (q (w 0x15bc2e484b912c2 0x9b6317867102ca 0xd5c04b827104c9 0x1eb2150c57b03b2) (w 0xaf40e242a386aa 0xae60378b9e8567 0x5a159c2b31921 0x4dc01042c3891e)) (q (w 0x22c03a807b0292 0x8613f8b430942 0xb92045c21f175d 0xa0a4c1bb017a) (w 0x5600e80150032 0x214200cc16b1661 0x133a00ec143022a 0x21c64842d188e2))) (q (q (w 0xb9638982dd838a 0x23fa174c9fb127d 0x15bc52982bb018a 0x74c5d842eb802a) (w 0x19ac35641d3840e 0xbbe0798b18840f 0x5cc5a182410159 0x906025827f015b)) (q (w 0x2d0c0568431002d 0x63c09440ad84fe 0x2b60b980ac85e3 0x48c37982f580ca) (w 0x90438142fb99de 0x1c0a120c41f0852 0x1d400142fd933a 0x18bc18280168613)))) (q (q (q (w 0x1822071c17701c6 0x9c4614430b802a 0x6f4183888a84e3 0xe9423543118f9a) (w 0x5ac17e4313873e 0xc5600a832285fb 0x62e032818b18cd 0xc5e2508491002d)) (q (w 0xc6617f83070d15 0x241a10dc0150435 0x5447f431d802a 0xc8e00a85308643) (w 0x278a193c01512f1 0x5414d4329802a 0x40600a81008537 0xeaa192c0150649))) (q (q (w 0x54328432b802a 0xcde00a8ac2865b 0x28219cc0150925 0x5460440a1802a) (w 0xcf600a84f08677 0x19fa12ac01504a9 0x5401b433f802a 0x7f600a81fc806f)) (q (w 0x9e211dc0150475 0x542754279802a 0x34e00a80d28687 0x6120d0c0150341) (w 0x541344185802a 0x24600a809084d3 0x51202bc01500ad 0x5414c4145802a))))) (q (q (q (q (w 0x5600a826c8533 0x2aaa06ac0d5031d 0x354096426d8842 0xeec0a6412d8262) (w 0x130c29d8ba28263 0xbf617e8702868b 0xf2c1a781f10715 0x5b458184ab1746)) (q (w 0x4840108c74868f 0x47c59380c71006 0x1e14193818b0aee 0x9ec0ba82a5141a) (w 0xd2428c86310e4a 0xc520c5c7c1105a 0xc9c1b543158c8a 0x9ec16a81d502ea))) (q (q (w 0x3ec3d5834101e2 0x1fd43e087250316 0xc9e07981fa8317 0x9e216fc35105bd) (w 0x20b41a5c4ef18e6 0x50a1a7c82b0946 0xc0c64880fb033e 0x207c3fa816d1606)) (q (w 0x67e392818b0fbe 0xd4603280ad18cd 0x62c41682a50722 0xd1a1aec7251006) (w 0x207c3ef835f86da 0x1c940c5816d0fea 0xbf403c80ac8317 0xd7407c80f50316)))) (q (q (q (w 0xa940cf87ab12be 0x1c94401834f105a 0x16d42fc40798fea 0x2c6428a884300be) (w 0x3cc0cfc3550317 0x126415280e285fb 0xd7603c882d01c7 0x172c1aa8305047d)) (q (w 0x12e41ae43058c5e 0xd2a03cc079105a 0x8ac416434b8946 0x14a1aec7c100f2) (w 0x59407982db0322 0x257c17840538b9a 0x646070810b02e2 0x341318585036d))) (q (q (w 0xb642dc829917fe 0x3608585cb06aa 0x23c07283950085 0x1f40da800d18e6) (w 0x3608581c10532 0xc0c0a1882906c9 0x10e25584a90d62 0x1332047c04b0159)) (q (w 0xac404787030086 0x207c3ef82a50482 0xd743fa882d00f2 0x1eac416834b1056) (w 0x396152808e8087 0x5bc381882d00f2 0x1e2021c35d0086 0x36021882d001a))))))))) (q (q (q (q (q (q (q (q (w 0x31bc26a8ca509a5 0x62423380810076 0xee070812f0932 0x31a43088657031d) (w 0x3440184670076 0x3540ee400d80f2 0xee233817d035e 0x4ca021c4b90609)) (q (w 0x356070807982e2 0x1a2a088c1110005 0x32432783470306 0x3dc55784b30196) (w 0x5b41818291108a 0x3d407c835e825f 0x1ca440a80788267 0x1fe203cc9650b86))) (q (q (w 0xce20a1c00d0406 0xc2c0064183965e 0x47c17a86f48313 0x3ec3e282a509b2) (w 0x17445818082823f 0x2b437a408381f6 0x272a0c7c06500de 0x5c1d785750862)) (q (w 0x2b401080751872 0xcc0b3816b0dea 0x63c09082a5001a 0x31c07d87c5054a) (w 0x1edc3cc8143023e 0x3417389750312 0x47e03d830880eb 0x3403a862912d5)))) (q (q (q (w 0x1d4320897a80eb 0x201a03ac00d05ce 0x1d40a180fb1622 0x626662814282d7) (w 0x13ec0c1c5e70305 0x3403a816b0312 0x2b2c2da8b448313 0x63c5d08812831f)) (q (w 0x3dc32a8bab175e 0xe4403816d0946 0x34173882f104e 0x32c03a81430522) (w 0x9740fb418f8192 0x340a18bab065e 0x2b438241af89de 0xa94090806500de))) (q (q (w 0x6bc27d816d01f6 0x340028189031e 0x5aa0c4c0750286 0x140c485c3031e) (w 0x4bc481416b801a 0x207441388070742 0x2ec041412f800a 0xd640b680f703e2)) (q (w 0x20e03a8143000a 0x19403780ad0df9 0x62607d82a50242 0x5c2ba84310b35) (w 0x2bc152827f0042 0x31c041818902ce 0xb9c089812f1922 0x1d400680330286))))) (q (q (q (q (w 0x15d4161402182d6 0x13bc2e18b0b067a 0x1eb43d784ef0e9a 0x2c42041c021001a) (w 0xc6a099c16d0266 0xc5c00b81990aca 0x301419480a70c32 0x31c2fa82a50b86)) (q (w 0x301419482630266 0x141738143094e 0x1ebc2e180750f4e 0x5b417d40a7801a) (w 0x5ae0f883d08267 0x2a7c24282a50266 0x1ebc58180a70996 0x1e843d3816d0106))) (q (q (w 0x50c00280750042 0x4ec540801e8043 0x16b42d8849902ee 0x3423282e70baa) (w 0x3417389750042 0x249409787ae803f 0x190431480750066 0x860a1800d003e)) (q (w 0x1fe03f84d90e0d 0xb9c16c85b9010a 0x2f6c19780390b8e 0x190440389250042) (w 0x1d4006801f0c52 0x1fe01c807e8107 0x201c03f81790105 0x7c31486410042)))) (q (q (q (w 0xd7a010c00d05ce 0xa2c383407f82da 0xe41c5801900ca 0x1fc265848502d6) (w 0x2c0c01080f501f2 0x1f9c403882702da 0x7c3148641124a 0x50c00682e700ea)) (q (w 0x86125850a803f 0xb9c394846900f1 0x1a8200fc01f001a 0x234c28040758982) (w 0x41c051855f083e 0x80c00f40798742 0x1704001400d801a 0x12a425584e8803f))) (q (q (w 0x1a2c5f482e880ff 0x20e07b82c1000a 0x2161d28069077d 0x28e26c845b13e5) (w 0x130c0b686530261 0x1441d1830f0eb6 0x32c064824716b6 0x4d407d8bab059a)) (q (w 0x112440d40518522 0x6f439983ba814f 0x41e255820081eb 0x4d407d80f70751) (w 0x23944d2412f8522 0x75416b41318742 0x40e08181208267 0xf209dc063105d)))))) (q (q (q (q (q (w 0x97c155414382ae 0x45e08b814282af 0x1b14273843f090d 0xa4c3f98bb10776) (w 0x322c03382151752 0xc0c006816900de 0xfe01f87f68287 0x1fe20b5c27f03f5)) (q (w 0x17240c141198232 0x1fbc3fb87f90c46 0x1c1c032807282ef 0x5a0bcc0190246) (w 0x104c3d441838346 0x29144f0418986b6 0x9340b6832f0b6a 0x594307812f1756))) (q (q (w 0x34053856f0b92 0xa8c02f85f8825f 0xbbc28a88430b6a 0x15bc09787ad01e6) (w 0x29c0b2882f0b92 0x54402405f801a 0x18c053882f00be 0x60a02fc00d02ee)) (q (w 0x10e424c80710cea 0x20e013808280e3 0x1ed2097c44309cd 0x2fa416440db81b6) (w 0xccc04141778d2e 0x87c5ed80bb0662 0xc0c1ac81c5032e 0x15bc0cf408382da)))) (q (q (q (w 0x1e7c2e680f30ff2 0x1fac3f781650106 0x60c00a87f88307 0x60e02f81190fde) (w 0x1443d78039064d 0x14641387e7103a 0x9ec0288315100d 0x14640e87c502ca)) (q (w 0x1eec13d86310639 0x16ec2708a82831f 0x93406384bd0976 0x17240b28135050a) (w 0xcb450641358ade 0x5943cc827b0476 0x17242b7813505fa 0x173c236818f02ca))) (q (q (w 0x6120c7c183001a 0x1eec602827b0692 0x63c00a84b90c5e 0x1460c1805f00a2) (w 0x3245d483450c79 0xf2c08786b30196 0xd341b68275021f 0x1f4c3fe816d1606)) (q (w 0x6161ac80bb0606 0xdb43d7810f02f1 0x20c5818039069a 0xc0c3f3880702da) (w 0x43e0c283590176 0x2bcc15c84570779 0x32430681a509ce 0x2ec41dd8637018e))))) (q (q (q (q (w 0x83c14981bd0fe6 0xdb40c082430a4e 0x65c581834d012a 0xc0c0b6808317b6) (w 0x20e00683590176 0x20c09a82fd0f41 0x59408785c90ade 0x342e7846d030a)) (q (w 0x20e028818300be 0x2074071c4b901c5 0x72c0b58706821f 0x3ec49f81359916) (w 0x1ca0b5c0510306 0x50c1cb4073823e 0x253406480f900ce 0x33bc0b48c8b0d26))) (q (q (w 0x257c039870700de 0x1f9c01c816b0f5e 0x43c0b284bf0606 0x17c1ac80bb0106) (w 0x43c00a818300a2 0x94c16440518106 0x19e1488bd080bf 0xeec241812f03a5)) (q (w 0x1be14987f31762 0x2a4200dc4330035 0x109426383110aae 0x25dc369826d0782) (w 0x1a44013802d00da 0xa440de85251566 0x343e68883044a 0x155c24185fa804f)))) (q (q (q (w 0x26241b686cf0626 0x4544fd82190a1a 0x2acc1e181cd049e 0x324065800d0a4a) (w 0x21460840738522 0xfac037842104da 0xbfc3f98bb10776 0x324006852500e6)) (q (w 0x10141be406f8522 0x7c428386ad0796 0x12140d583b30626 0x2d94470859f0bc2) (w 0x149403783070ca6 0x219a037c291001a 0x1ce17c87f90b02 0x32041c16d09c6))) (q (q (w 0x7d43fc40858186 0x20c042803f0f3e 0x1faa041c1190fee 0x72405dc7f90086) (w 0x24644ac879f07d6 0x149404183031922 0x14408c8cef0fe2 0x22c2ac4083801a)) (q (w 0x195460a88e1032e 0x2abc042816d01ee 0x1f1c3f88291007e 0x128c1e38162807f) (w 0x13bc2e58355066e 0xfc3cf87f90bce 0xfe3fb80cb0192 0x1f3c10b82b90205))))))) (q (q (q (q (q (q (w 0x1bc0c08197012a 0xc0c06480cb02da 0x3429287c70fe2 0xf8c1f383c080df) (w 0x17840f886c5090e 0x24fc3298b65039e 0xcc408a811b00ce 0xa44557801d03de)) (q (w 0x324065800d0a4a 0x7405d879e803b 0x1f1c041803f00de 0x7602881190fe2) (w 0x1eb201fc0631009 0x19f462e4067859e 0xc3432a85a709be 0x47409180f900da))) (q (q (w 0x344f78525108a 0x220c17087cc80df 0x7ca041c29101f6 0x12b43e1408590de) (w 0x345228083010a 0x2eac42480268107 0xe8421589ef0a4a 0x130c4314027801a)) (q (w 0xab2042c9590556 0xefc01784c510c6 0x34292806d077a 0x1a401e408b8742) (w 0x19dc33e86490d56 0x26b402682448177 0x169c2d48a250a16 0x10ac29281b1055a)))) (q (q (q (w 0xc1c026c00d0742 0x4e4042808b0176 0x149404181bd004e 0x341d0842b13de) (w 0xf0a013c06f02ce 0x220c3e68669044a 0xe8421589ef01f6 0x142a041c00d037a)) (q (w 0xc1c2d38a25048a 0xef401782af055a 0x10ac292800100da 0xbe00681bd0742) (w 0x134183822702ad 0x20c09c802f0176 0x27bc29283a1037a 0x5b4013402f801a))) (q (q (w 0x10c033402780de 0x9c01f838d0276 0x9e0068525005e 0x212421f8a350401) (w 0x53c49a89a512fa 0xe8429280fb1756 0x802017c00d13de 0x169421f84090042)) (q (w 0x14944d289ad12fa 0x8600689ef0742 0x3e408b85631869 0x9c065802f0042) (w 0x8600685250742 0x92c34286df0ad9 0x106c512850b05ee 0x841e4837f0d36))))) (q (q (q (q (w 0x144292801d0742 0x894441401d801a 0x7438c40218f9a 0x2d640ba8b9c804f) (w 0x8ec31883490b2a 0x9ec10981650ade 0x9c00e871f0e26 0xb92017c01d0e52)) (q (w 0xd6410987270e42 0xfe00e8027005e 0x59407980eb0315 0xbaa021c56f0b92) (w 0x87438e833b0312 0x1c440e2803f0356 0xbc39485c90086 0x1c7c01382130e4e))) (q (q (w 0xa1c48a402f803a 0x1a941a4813101fa 0xbc2928027003a 0xfe318827b001a) (w 0x16e40e58ca30c2d 0x4c4078889b05aa 0xfc38883410b96 0x149401387290c62)) (q (w 0x74389800d005e 0x3f40d4889c807f 0x1494352802111c2 0x2452010c307001a) (w 0xac46b809313fe 0xa443528c91038a 0xc0c00685250012 0x247c36180748087)))) (q (q (q (w 0x14941d089a5135a 0x1d4431404d801a 0xe844ac82ab00a3 0x305a036c00d0a4a) (w 0xe8411c883f00a2 0x1b4058800d0a4a 0x29fa037c009009a 0x15d403781e3008e)) (q (w 0x31c11b80c1002e 0x3429283a100da 0xee2041c009009a 0x21621284851042) (w 0x1c4407580830e39 0x11b439087290086 0xc0c04285cf097e 0xe8400e81f9007e))) (q (q (w 0x340178525004e 0x2c2448682aa8107 0x26942d484410e56 0x214041807f1062) (w 0x7e401f83030742 0xbc013800d0a4a 0x164a041c01d0012 0x12c455f80170ad6)) (q (w 0x2f403c833f094e 0x33c430b408b8c5e 0x17744e4856b0396 0x4c4078808b0e3a) (w 0x20c38d862f02aa 0x1c4407587290b96 0x740fc87210086 0x340178525004e)))))) (q (q (q (q (q (w 0x131c0304083807e 0x2b403283bf098a 0x12fc0578729054a 0x20c04a83030742) (w 0x74017852503f2 0x186006803f004e 0xa44010875b0ca5 0x16842a540218742)) (q (w 0x129c04588310e3a 0x1c44075833f02aa 0x1c6c394862f0042 0xfc041821d00c2) (w 0xbc292802703f2 0xb0a00ec01d001a 0x8143e64027893e 0x12142c7402f91c2))) (q (q (w 0xd601a8b60807f 0x1860cd86f70fed 0x14a041c14511d9 0x1fbc029c01d0216) (w 0x104404085548117 0x15bc3ab8467002e 0x31c3fc86710b92 0xc0c045879f0f9a)) (q (w 0x17c43f78165003a 0x740cd806101b6 0x10b425a808280c3 0x1fe4040c35b0c5e) (w 0x18603087ef04fa 0x186030819b0039 0x72041c46701a9 0x20c005408b81c2)))) (q (q (q (w 0x72005c061003a 0x1860d68233025a 0x20e00e81910f3d 0xbac2088b9711e5) (w 0x129c133832f0576 0x32ec48083610902 0x23c379816f122e 0x5c4152856f02ca)) (q (w 0x19c07083030b92 0x7400685030016 0x64400e40938f5e 0x69a049c0930177) (w 0xbaa061c01d0226 0xd6c05484130676 0x20bc054c5c90f52 0x75c04984e50186))) (q (q (w 0xd6403185030016 0x44c14640c3801a 0xaaa064c00b003a 0x7408982a9010e) (w 0x2282043c2911742 0xb4450d86c309ba 0x5bc48b8cbb069a 0x59404787051702)) (q (w 0x27ac40885c9054a 0x75c06180c9105e 0x74089800900c6 0x341ac85030016) (w 0x1fe2061c0930522 0x35606180cb8152 0x36e00e811305b9 0x140c04987f1010d))))) (q (q (q (q (w 0x128c43387f8810f 0x36c3fb808705f2 0x1fc406a87ed1742 0x24c14885030186) (w 0xaa411c82aa810f 0x72049c01d0226 0x30e04387b5016a 0x4a40f280f1113d)) (q (w 0x35600e804b04ee 0x74417822b0f85 0x340618063010e 0x1994340852c81b7) (w 0xa4407f809281c3 0x74089819481f3 0xa4415582a90056 0xcd424283ba8207))) (q (q (w 0x24fc12381031746 0x38434f80f910a2 0xaa41558a190056 0xa4400e81130012) (w 0x116c4cf40e18016 0xe74205410b9746 0x93c08584c9007e 0x19640bb84290492)) (q (w 0xf4c3dc82d30dea 0x2a404780fd01fe 0x44c0048041054a 0xbfc1838291003a) (w 0x2c006806301c2 0x30c06d87bd0f8a 0xf02047c0870a06 0x1bd407ec42900d6)))) (q (q (q (w 0xb405480e505a6 0x2c00e87c5011e 0x23e2818087001a 0x18c4197803900bd) (w 0x17e13d837506d6 0x17a07fc17b0039 0xbe4148817b02ca 0x30c006806301c2)) (q (w 0x23c06d8503010e 0xde43cc405f803a 0x21c02f87c51276 0x8ac3d74087803a) (w 0x21c02f801d00a6 0x14c06487ba80a7 0x1ac401f820a80bf 0x2ebc25584a90d22))) (q (q (w 0xc0c15981030662 0x2455781a71742 0x21e148801d0226 0x167c1e982970631) (w 0x1ac042825b0082 0x10a466386a10772 0x2407281270dea 0x8404387c50522)) (q (w 0x17c1d0801d0226 0x12ac006806303ae 0xb1c273807480d7 0x6f41dd80850056) (w 0x1ac17f87010fe6 0xa4400e81130012 0x75c02f83a10d4a 0x19b2035c00d00c6)))))))) (q (q (q (q (q (q (w 0x1a3c4458655005a 0x10fc0e682ff045e 0x231c08185a10b4a 0x8403588310c96) (w 0x240438cd70d4a 0x17c029801d0226 0x17e006806303ae 0x23841b2821f005d)) (q (w 0x2e8c1e5867b08ee 0x24262842500fe 0xa44557801d0226 0x7b2017c4a90956) (w 0x245c1f3807509be 0x12ac017865d0772 0xe8400e81130012 0x10fc323865c805f))) (q (q (w 0xbc4188abf1976 0x193405387c3155e 0x44c00481d700be 0x18c1488053003a) (w 0x2124128402f801a 0x73412488e7049e 0xb4592405f8522 0xb2c4ff865501e2)) (q (w 0x44c004814d0d1e 0x8a035c291003a 0xeec07a879b07d6 0x5f403582ff0e02) (w 0x7423381130012 0x34045806303ae 0x7408980210d4a 0x3d2011c3a100be)))) (q (q (q (w 0x5f4035812b033a 0x17c01189a501e2 0x22c35280210742 0x74233811319ae) (w 0x8e006806303ae 0x7408980210085 0x75c00580530046 0x72011c00d00c6)) (q (w 0x2fec16540438f92 0x8a2035c291003a 0xe840be806b0c5e 0x8c326882f0116) (w 0x2c006806300a6 0xbc0cd801d08ce 0x8ac40e400b803a 0x172011c053003a))) (q (q (w 0x2452017c0ff05f2 0x7408980f9011a 0x17600685250d4a 0x1c1a017c349005d) (w 0x205401680d501fa 0x10401783d30072 0x17c010805d0632 0x14941d080ff0856)) (q (w 0xa4400e81130012 0x86006802306b2 0xd6417c8a4506dd 0xd2400e817b00ba) (w 0x18c0118021105e 0x182010c00b001a 0x840cd819308ce 0xefa005c01d0016))))) (q (q (q (q (w 0xe7c2108a3500b6 0x2a8c2d585e11116 0x197c00380b309be 0x2abc34780590bb6) (w 0x32440e2802b0522 0x44c00482b30662 0x1e0068525003a 0x5bc010c0e50df5)) (q (w 0x7400380950047 0x2c3f787f10ff2 0x32ec010400780a6 0x2cc26f85ab02be) (w 0x44c15e80590bb6 0x2abc3f887f9003a 0xa4415588e10056 0x1fbc00387f700e6))) (q (q (w 0xd92003c00b00a6 0xc04470821f0046 0x2c3fc801d000e 0x1fac02187f8800f) (w 0x2d400587b5000e 0x1e62003c01d0016 0x1e92005c0070176 0x86029801d0322)) (q (w 0x44c004807f1349 0xa4c5c24023803a 0x92c011804f0126 0x2742ee89c91546) (w 0x332011c30309be 0x4023803d040e 0x14401a40018162 0x1b4000806f0126)))) (q (q (q (w 0x241d0804d010a 0xc0c011801d0226 0x40c88d048003 0x18c029801d03ae) (w 0x1c0058021001a 0x743e487ae8003 0x40cd801d0076 0x19a000c007003a)) (q (w 0x3400380010176 0x1ebc115801c8003 0x605d8001000e 0x600080070105) (w 0x1e4098aeb1039 0x6ec05e822d1689 0x39c00080df0002 0x1714100400b8002))) (q (q (w 0x2f4c19982c513de 0x3ec2e885250742 0x3405480a6801b 0x1fdc00587270fc6) (w 0xadc64c401d905e 0x19c000815b10e6 0x54a00ec82f003a 0x18bc04080a70c9a)) (q (w 0x1fdc00e8805017a 0x76417800b0e4e 0xd8408e81db1351 0x27c17c80c70502) (w 0x7403380ab019e 0x76000800b0e4e 0x743e181bb0bdd 0x7600086050002)))))) (q (q (q (q (w 0x51a010c0010c09 0x3b40e382350b7e 0x11b400081bb0002 0x74415800b097e) (w 0x200c24b83c48017 0x74415882d0016 0x2c28d882e8017 0x1c62005c0010c0a)) (q (w 0x34a00ec00104ae 0x42f240238002 0x32ec1b680748057 0xbe171802d922e) (w 0x58421880310611 0x1bac05681730132 0x1c7c06e83a1005e 0x2c27280a90122))) (q (q (w 0xa9438c871b0e42 0x12f40dd80ed054e 0xa9411b8b4d0002 0x11b4160800501da) (w 0x401187250e52 0xbc2f78712805f 0xbe00081bb0046 0x9bc190847f0435)) (q (w 0x12e458e8223169a 0x37403c833b0686 0x18bc05f80810e3e 0x438c81bb017a) (w 0x8c392802f0e52 0x136448d8018805f 0xc2200cc001149e 0x5cc056809b02c2)))) (q (q (q (w 0x29a425e80190df6 0x4640b680f7054a 0xbc16080050ff2 0x6ec05e80bf0fd6) (w 0x32c3f740318002 0x17ba018c0310a4a 0x1ddc35940358002 0xad4007829f0882)) (q (w 0xd34090855b00d2 0x340b68b1106da 0x3ec2e282c1000a 0x2124083403b8002) (w 0x27bc17689a5058a 0x2a466b87bb0742 0x171416080050f8a 0xf6005803b01f6))) (q (w 0x28b416680c70b65 0x6dc0fd80650396 0x3ec0dd80bd04f6 0xd401e40418002) (w 0x401780310376 0x7b 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,53),(1,9798992004),(2,1491011),(3,1144044058730872932),(4,548888),(5,1876092),(6,299612622925977302982317236249),(7,2435204416456364179460),(8,15503581320),(9,125358822285364),(10,17114652897),(11,14631420108),(12,3837359652781003251718),(13,15101280465),(14,15368634392),(15,1026939472229482628),(16,253),(17,1876121),(18,123704790057096),(19,16980353230),(20,11007057972),(21,10067542163),(22,170158797841031597974295253716771889479697),(23,136354810224664),(24,9150616508028028633143),(25,2040039),(26,1581220),(27,1843353),(28,2080933),(29,37783396411919996394332185),(30,9150616508028028723255),(31,123315045764145496264917058),(32,1031430423378845721),(36,123704790024325),(37,10268844169),(43,8560127016499953066036),(49,16979533911),(51,100063880618038),(56,1153048513569628305),(59,10268778631),(61,9731907717),(62,10268778629),(63,31133566534280987074461762),(64,1148545463832322273),(72,1523889),(79,125906363514932),(80,17114603713),(81,3837359668728082669585),(82,1012672734978306524923184807953),(83,126452159684710),(84,17114652901),(85,100609676443681),(86,14630920328),(87,1008889889078911009),(91,127008962437172),(92,9408965512754282086577),(94,1908965),(95,127558718431396),(96,14698610836),(98,135255434215599),(103,125906699345972),(104,12953264180),(107,10000425012),(108,103366039732276),(110,1035911485299957784),(111,10268876852),(113,2089185),(114,17114013841),(116,10000310324),(117,105015642619928),(118,1220660),(119,97867541938228),(121,15503646887),(123,30238717452295),(128,140200685862964),(134,100615582834820),(136,100615448576132),(140,704576),(143,9799082121),(153,1107989974220161199),(154,76775349573405229459906582),(156,309521583627872601837033406489),(160,103366039601204),(164,1031421082832273460),(168,11074052148),(169,77380660763244850986803225),(170,140202833731774),(172,689133765847523414),(173,12282388532),(174,127005875372168),(178,1908967),(195,96768030212135),(208,140199410737204),(217,12550823988),(220,12685107252),(221,15369281588),(223,127554959769652),(225,16712016101),(232,1324087980348203014),(234,12282355879),(236,15503581351),(237,12282290311),(239,1107986123714625588),(240,84122438541444),(243,12953559092),(244,8560325178182092259462),(245,5608247083309310836769),(253,127555161342116),(254,9408830365177337749556),(255,127554490237064),(256,2251604984737215724848239918391314),(257,2089209),(260,100616321007668),(262,136905708314840),(267,4464575992126815543303),(269,12483674284),(272,125352446599254),(278,124805576818740),(280,47834259382294),(281,10268893316),(283,125908578574484),(286,138554371768461),(287,1148553160010858686),(298,12819341489),(300,140204712501300),(304,932340241360101512),(308,7047507517102942773384),(309,15033171992),(311,14161658060),(312,788217905451991176),(313,1450159),(316,140204712902876),(319,1450129),(321,1148545463831027751),(322,77077581330136376671658009),(324,16577388709),(330,8560320693825529217076),(333,11946803252),(334,1121500773101920308),(336,140203236122769),(338,2089179),(339,102815344263220),(347,125906027847732),(351,1121523861571182644),(361,1026926276277772352),(362,104465886920854),(367,12282355862),(371,2040041),(377,468429891281559557),(389,2040001),(395,1810638),(399,9408839381174766108724),(401,12685000756),(402,140199410892852),(405,95668518723636),(417,140754602811564),(422,53332153065504),(423,16644014200),(424,1117012562408579081),(435,4058752127208035393543),(438,68725986926624),(454,3837386690875602952217),(460,125358017388676),(474,100616321048628),(496,104465886683271),(508,127558717841460),(513,3837386676580475330592),(522,609138438975003868361523757204),(524,138546787024920),(531,563003284902903825),(533,66527634972742),(556,139103522725988),(574,9408852908469007302810),(582,135800693096500),(589,1117016417478754424),(599,2535563673064743729522496907083842),(601,562985691509088288),(620,53327991848977),(628,31133566502751391032377410),(631,17114833101),(647,1044961022799355956),(648,81922609283096),(651,1071984270166769830),(685,17593863946245),(688,463918594066161671),(692,137999716352052),(757,292764215503224854),(814,31435871731116694447521808),(824,140203236532443),(841,562985690569318417),(856,14942340130748496445506),(886,77380550686333686760734917),(929,1013422626436186257),(939,9408974512256620175567),(941,67625804152854),(962,1117012568181407864),(996,17114603673),(999,3837386693622905561120),(1008,1116972980930379896),(1028,126459139006569),(1034,17046872088),(1051,148380394030805228115620728096892842852358),(1066,84122774044758),(1071,1116981226327769152),(1093,262470492037476332793191841836),(1163,53332488495121),(1167,68725651431484),(1187,391851654179504153),(1199,1499283),(1214,4058752127208035762198),(1234,56631157776406),(1238,56630687973398),(1266,1026920778719633462),(1271,56630687506451),(1315,56631157809239),(1337,1026939476390346884),(1361,563007134804754509),(1364,3837386691975785865248),(1374,53332622385169),(1393,292764215503224849),(1409,563003285842878496),(1410,563000535318634528),(1416,436884899660742676),(1419,463918594536169497),(1441,923334691372802184),(1499,17614238573116594006839822205619388460),(1502,423386197419933721),(1513,391851654649405465),(1519,391843405828792327),(1538,140754602934447),(1587,1116971880478351369),(1588,1116976830361927800),(1589,9408956494009484279928),(1605,35735805804561),(1629,53332622712849),(1643,1035933475532513344),(1662,1035951067718557792),(1666,1035927977974374454)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2722931 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x2a467e838d0ff9 0xc4017803d100e 0xf607187f88063 0x14941c640438062) (w 0xe6c1978bd2808f 0x76404b851704ca 0x1c42af85830436 0x2443838007103a)) (q (w 0x139407682a701c6 0x322c00080bd0376 0x1e25f804701f6 0x18bc66b81530f75) (w 0x10400387c50102 0xc40178043017a 0x319c13f8148800f 0x1f02018c00100ca))) (q (q (w 0x1c3fa4041806a 0x3041a881208087 0x5b4089846d01da 0x136000880301f6) (w 0x251c0e580310241 0x20641d080fb02da 0xbc021882d0152 0xa2018c0071006)) (q (w 0xc402040298002 0xc600080070376 0x11f409f850f0435 0x126c13787850b5e) (w 0x31ac0aa823f180a 0x4197882d0c5e 0xbc58b80428083 0x2f40dd80bf0082)))) (q (q (q (w 0xbe00080070062 0xbc40c80811059 0x1e0188007017a 0x1442017cc670241) (w 0x27c07582d503b6 0x17f2018c0010e22 0x169448f8409106e 0x26b4022897d0eb6)) (q (w 0xbe428889a50742 0x27c078871f01ba 0x1c4401880b7019e 0x74004800b0046) (w 0x1e7a004c0070002 0xd9c0e8401d800e 0x1ac410086830a1a 0xe844f784031606))) (q (q (w 0xdb43d380a90f4a 0x44c3cc81eb0f5e 0x400580050f42 0x8dc060801707fe) (w 0x40dd803501da 0x2c0548d048017 0x44c00e846d0f5e 0x1eba004c0070012)) (q (w 0x26004800701c6 0x7ec0ff825507c1 0x3b404f400b83b6 0x2a004c0090002) (w 0xa415b87e1017a 0x1eac0ad81bb019e 0x1e0008009000e 0x6ec10680ed0919))))) (q (q (q (q (w 0x15a004c001000e 0x419181b904e6 0xa40018009052a 0x1c0e183f90376) (w 0x1a4c44540078002 0xc03e81e88013 0x7600080d88017 0x502011c00101dd)) (q (w 0x407640318002 0x10e00080d68083 0x56a022c00101d1 0x40d9404f8002) (w 0x14e00081de80a3 0x82202bc0010645 0x411640598002 0x176000825880b7))) (q (q (w 0x79a009c0010025 0x4007405f8002 0x186000829a801f 0x402034c0010539) (w 0x415f406b8002 0x1be000831e80db 0xcaa038c0010649 0x42b440738002)) (q (w 0x1e600083b480eb 0x37a040c0010831 0x40fe40838002 0x21e000848c810b) (w 0x542045c00101a1 0x4055408d8002 0x24600081a0811f 0xa000c001037d)))) (q (q (q (w 0x1ec0244093808a 0xc602f80308093 0x24a028c0510435 0x23401140438086) (w 0x47c0564023808a 0x4a403e81e0808b 0xc6020803080bf 0x14c16d81db0085)) (q (w 0x86010808080f7 0x44000805100c1 0x494015400182ca 0x1f403b801f0006) (w 0x1c008c0830002 0x1f0403187c2803f 0x19e03387aa80a3 0xc404685bf14e5))) (q (q (w 0x11b400380350082 0x116440840318116 0x10a03bc007101e 0x13c03d404380d2) (w 0x257c08882de80d3 0x1ee027802300c2 0xd8c032826702b9 0xb6c078808f0242)) (q (w 0x173407982d7065e 0x4f40a5408f809e 0x15c402b821b002e 0x8f404485970ae6) (w 0x10e40b280251686 0x96003818d04fe 0x15e3e0808b0e49 0x39437f816f0059)))))) (q (q (q (q (q (w 0x1f2440487fb0742 0x204c03b880b0a06 0x1c74003880f0fda 0x109c004402d800e) (w 0x2b422086ff0462 0x1945ef800f054a 0x17ac09084b30ab6 0x204c0b68b031622)) (q (w 0x1c3f6880b01f6 0xb400387ed008e 0x1440787a300ee 0x12ec13c4009800e) (w 0x1741a18027002e 0x1fdc3fc84ef0c46 0xbcc0078b10802f 0x3ec1d0804713de))) (q (q (w 0x1400b80670ac2 0xd3c01080090a42 0x32ec55484ae801f 0x9c200bc16f122e) (w 0x1bec025812902b2 0x1fe40b88091002e 0x137c0028aa30106 0x14843f88719001e)) (q (w 0xdc3f540178012 0x5e3fa8719002e 0x1bec15280130089 0x85c00c87f908da) (w 0x44c00284bf02da 0x1c0048521002e 0x5c01e87ea802f 0x29444540178fea)))) (q (q (q (w 0x2eda010c483007e 0x109c01084cb160a 0x137c25987cf1552 0x291a013c16f0a42) (w 0x197421084e900fe 0x10ac26f8aa3004e 0x1ca2013c5210742 0x9c135803701c6)) (q (w 0x2400b800f000a 0x39465d86f2804f 0x2a8c3d7800500fe 0x3c26f803704d6) (w 0x1c440048521002e 0x340234027804e 0x1409c400d800a 0x240078027001a))) (q (q (w 0xac02f4009802e 0x1ba006c1710106 0xd5c1088463094e 0x31a4011882d0122) (w 0xe84392800d01e2 0x132007c009002e 0x243d5800f097e 0x38c401400f802e)) (q (w 0x26004882d001e 0x172c16b81d500c1 0x3e02780eb0e52 0x1e4086828900a5) (w 0x13c011800f0106 0x13c1a98132801f 0x1ec00440178b96 0x5c02780608013))))) (q (q (q (q (w 0x16c0628072802f 0x207401c8815010e 0xe62013c7290012 0x111c09b84530e86) (w 0x10424c8025023e 0x201c0318009103a 0xec4038049000e 0x3ec4178c8b0e0e)) (q (w 0x1ebc3fc802700c6 0x215403e8000804b 0x243f78719001a 0x2e40c382cc8003) (w 0x2c03a8087051e 0x3c403e808d0046 0x8cc084810506ae 0x7c0418091001a))) (q (q (w 0x2b8c010400b804a 0x245c213834d0966 0x12fc39086eb015e 0x1c413083168043) (w 0xa8408f8173010a 0x12fc23680130042 0x2438f80630102 0x9aa010c0070082)) (q (w 0x2c38f8021002a 0x9400080050012 0x1e9400f87108003 0x1bea000c0090002) (w 0x4c07b8019008a 0xa943f5846d02da 0x1c1108113007a 0x401280050f3e)))) (q (q (q (w 0xec07187fc8017 0xa0c2314019814e 0x59414284a7177a 0x2400c802181f6) (w 0x66000800b004a 0x11437980a31579 0x12fc23680130182 0x1c02089e50226)) (q (w 0x12643768414804f 0x18bc338801b0eae 0x5942b780270f42 0x1c02085c900c6) (w 0x243d280010016 0x1fd4000c019004a 0x206400887248017 0x4600380010012))) (q (q (w 0x2c000804d0f55 0x2062005c011097e 0x200c4168009002a 0x2072000c0010016) (w 0x24007808f002e 0x15413440018002 0x13c014801d0006 0xb9c01c806c8007)) (q (w 0x410187290002 0xe8409a89468013 0x207417387f901f6 0x243d780010066) (w 0x2600082030072 0x10a005c2030001 0x1a401180590006 0x242e3804f0072))))))) (q (q (q (w 0xd2000c00b0002 0xe00087c50072 0x30426c80450de9 0x2623680fb0026) (w 0x1fc4d280f10019 0x7c3dd84df1546 0xb4c3dc81190e26 0x22005c0070002)) (q (w 0x14020800b0226 0x4640288799097e 0x12fc01880070002 0x5fc07d802e800b) (w 0x1eac03587f502ce 0x400280570f82 0x843dd40058006 0xb4c3cc871302a6))) (q (w 0x18bc01b80070002 0x400181190f6e 0xc0508030800f 0x1aa003c005000e) (w 0x400387c110be 0xc00b80050006 0xc10187c48007 0x1830b0002))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H4_R1_H1_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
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
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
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
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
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
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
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
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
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
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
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
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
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
  intro h20 h28 h36 h44 h58 h59 h63 h64 h78 h79 h92 h100 h106 h107 h120 h122 h188
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u56 := (R u120 Z2859 120)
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
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2722931 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4136,(R u1 Z3 1),(R u1 Z3 1)⟩,(R Z1040 u92 92),(R u37 Z1959 37),(R (R Z3183 u58 58) u190 190)⟩,⟨(R Z191 u100 100),Z1222,Z2329,Z3501⟩,⟨(R Z533 u15 15),Z1511,(R Z2593 u122 122),Z3913⟩,⟨(R u79 Z812 79),(R u101 (R u65 Z1692 65) 101),Z2858,Z4035⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4157,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1078 21),(R u36 Z2016 36),Z3291⟩,⟨(R Z349 u69 69),(R u121 Z1274 121),(R u106 (R u78 Z2373 78) 106),Z3610⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z1541,Z2649,Z3934⟩,⟨(R u85 (R u65 Z868 65) 85),(R u36 Z1773 36),(R u57 Z2924 57),Z4056⟩⟩,⟨⟨(R u65 Z71 65),(R u21 Z1130 21),(R u57 Z2080 57),(R u120 Z3307 120)⟩,⟨(R u65 Z446 65),Z1341,Z2437,Z3743⟩,⟨(R u78 Z698 78),(R u79 Z1585 79),(R u37 (R u21 Z2716 21) 37),Z3992⟩,⟨Z927,(R (R (R u36 Z1844 36) u44 44) u164 164),(R (R u121 Z2945 121) u122 122),Z4076⟩⟩,⟨⟨(R u65 Z130 65),(R u85 Z1170 85),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3380⟩,⟨(R u106 (R u78 Z498 78) 106),(R u21 Z1449 21),(R u121 Z2516 121),Z3854⟩,⟨(R u79 Z774 79),(R (R (R Z1629 u28 28) u64 64) u160 160),(R u120 Z2793 120),(R Z4016 u63 63)⟩,⟨Z979,(R u37 Z1906 37),(R u57 Z3111 57),Z4098⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4141,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u21 Z1049 21),(R u37 Z1972 37),Z3204⟩,⟨(R u78 Z287 78),(R u120 Z1226 120),(R (R Z2354 u14 14) u42 42),Z3519⟩,⟨(R u79 Z543 79),(R Z1521 u14 14),(R (R Z2616 u59 59) u179 179),Z3920⟩,⟨(R u78 Z816 78),Z1712,(R u120 Z2893 120),Z4041⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4161 u63 63),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1085 21),(R u36 Z2029 36),(R u120 Z3295 120)⟩,⟨Z401,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2383,Z3635⟩,⟨(R Z612 u92 92),(R u78 Z1545 78),(R u120 Z2674 120),(R Z3939 u63 63)⟩,⟨Z900,Z1785,(R u57 Z2928 57),Z4060⟩⟩,⟨⟨(R u1 Z91 1),(R u21 Z1141 21),(R u106 Z2144 106),Z3317⟩,⟨Z462,(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3756⟩,⟨(R u78 Z719 78),(R u79 Z1589 79),(R u101 (R u85 Z2742 85) 101),Z4001⟩,⟨Z934,(R u37 Z1878 37),(R u121 Z3036 121),(R Z4084 u107 107)⟩⟩,⟨⟨(R u36 Z150 36),Z1190,(R u106 Z2265 106),Z3418⟩,⟨(R u78 Z502 78),(R u21 Z1462 21),Z2560,Z3872⟩,⟨Z794,Z1641,Z2804,(R Z4020 u20 20)⟩,⟨Z988,(R u37 Z1911 37),(R u121 Z3137 121),(R Z4102 u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4146,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1060 85),(R u101 Z1987 101),(R Z3209 u122 122)⟩,⟨(R Z296 u69 69),(R u57 Z1239 57),(R u106 (R u78 Z2362 78) 106),Z3525⟩,⟨(R u79 Z555 79),Z1530,Z2639,Z3924⟩,⟨Z820,(R Z1737 u42 42),(R u120 Z2903 120),Z4045⟩⟩,⟨⟨(R u65 Z62 65),(R u85 Z1106 85),(R u120 Z2047 120),(R u120 Z3299 120)⟩,⟨(R u1 Z408 1),Z1319,Z2411,Z3663⟩,⟨(R Z616 u92 92),Z1554,Z2682,Z3984⟩,⟨(R Z906 u20 20),(R u36 Z1819 36),(R u121 Z2937 121),Z4065⟩⟩,⟨⟨(R u1 Z104 1),(R Z1154 u151 151),(R (R u106 Z2167 106) u122 122),Z3322⟩,⟨(R u78 Z486 78),Z1384,Z2482,Z3816⟩,⟨(R u78 Z723 78),(R u79 Z1596 79),Z2770,Z4006⟩,⟨(R Z957 u20 20),(R u101 Z1891 101),Z3086,Z4088⟩⟩,⟨⟨(R Z162 u20 20),Z1214,(R u37 Z2278 37),Z3428⟩,⟨Z512,(R u85 Z1482 85),(R (R Z2567 u58 58) u178 178),Z3901⟩,⟨(R u79 (R u78 Z804 78) 79),Z1656,(R u120 Z2838 120),(R Z4026 u20 20)⟩,⟨Z1022,(R u101 Z1934 101),Z3158,(R Z4127 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4151,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1073 85),(R u101 Z1999 101),Z3260⟩,⟨(R u79 Z335 79),(R u57 Z1251 57),(R u106 (R u78 Z2368 78) 106),Z3602⟩,⟨Z570,Z1537,Z2644,(R Z3930 u107 107)⟩,⟨(R u21 (R u1 Z842 1) 21),(R Z1761 u100 100),(R u120 Z2909 120),Z4050⟩⟩,⟨⟨(R u65 Z67 65),(R u85 Z1110 85),(R u120 Z2057 120),Z3303⟩,⟨(R u65 Z437 65),(R (R Z1337 u92 92) u122 122),(R u79 Z2418 79),Z3670⟩,⟨(R u79 (R u78 Z647 78) 79),Z1580,(R u120 Z2691 120),Z3988⟩,⟨Z923,(R (R (R u36 Z1839 36) u44 44) u164 164),(R u121 Z2941 121),Z4071⟩⟩,⟨⟨(R u65 Z118 65),(R u85 Z1166 85),Z2183,Z3327⟩,⟨(R u106 (R u78 Z492 78) 106),(R Z1390 u92 92),Z2486,Z3822⟩,⟨(R u79 Z769 79),Z1606,(R Z2777 u56 56),Z4012⟩,⟨Z969,(R u101 Z1896 101),(R (R Z3101 u92 92) u122 122),Z4092⟩⟩,⟨⟨Z178,(R u120 Z1218 120),(R u37 Z2291 37),Z3489⟩,⟨Z521,Z1500,(R Z2588 u122 122),Z3905⟩,⟨(R u79 Z808 79),(R u37 (R u1 Z1666 1) 37),(R u120 Z2842 120),(R Z4031 u20 20)⟩,⟨(R Z1036 u92 92),(R u101 Z1940 101),Z3178,(R (R Z4132 u63 63) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4138,(R u1 Z6 1),(R u1 Z6 1)⟩,(R Z1041 u92 92),(R u37 Z1960 37),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R (R Z272 u5 5) u14 14),(R u120 Z1223 120),Z2332,Z3505⟩,⟨(R Z538 u15 15),Z1513,Z2594,Z3915⟩,⟨(R u79 Z813 79),(R u101 (R u65 Z1698 65) 101),(R u120 Z2887 120),Z4036⟩⟩,⟨⟨⟨Z35,Z4158,Z35,Z35⟩,(R u21 Z1080 21),Z2020,(R u120 Z3292 120)⟩,⟨Z372,(R u121 Z1277 121),(R u106 (R u78 Z2374 78) 106),Z3611⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u78 Z1542 78),(R u36 Z2650 36),Z3935⟩,⟨(R u85 (R u65 Z873 65) 85),(R u36 Z1774 36),(R u57 Z2925 57),Z4057⟩⟩,⟨⟨Z87,(R u21 Z1131 21),(R Z2086 u42 42),(R u120 Z3308 120)⟩,⟨(R u65 Z447 65),Z1352,Z2439,Z3746⟩,⟨(R u78 Z701 78),Z1586,(R u37 (R u21 Z2719 21) 37),(R Z3997 u107 107)⟩,⟨Z929,(R u37 Z1873 37),(R u121 Z3026 121),Z4077⟩⟩,⟨⟨Z139,(R u85 Z1171 85),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3412⟩,⟨Z499,(R u21 Z1452 21),Z2537,Z3866⟩,⟨(R u79 Z775 79),(R (R (R Z1631 u28 28) u64 64) u160 160),(R u120 Z2794 120),(R Z4017 u20 20)⟩,⟨Z980,(R u37 Z1907 37),(R u57 Z3112 57),Z4099⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4142,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u21 Z1053 21),(R Z1983 u167 167),(R Z3205 u122 122)⟩,⟨(R u78 Z288 78),(R u120 Z1227 120),(R u106 Z2356 106),Z3521⟩,⟨(R u79 Z544 79),(R Z1524 u14 14),(R (R Z2618 u59 59) u179 179),Z3921⟩,⟨(R u78 Z817 78),(R u36 Z1724 36),(R u120 Z2895 120),Z4042⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4165,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1103 85),(R Z2035 u56 56),Z3296⟩,⟨Z403,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2387,Z3639⟩,⟨Z613,(R u78 Z1546 78),Z2677,(R Z3981 u20 20)⟩,⟨Z901,(R (R Z1812 u100 100) u107 107),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4062⟩⟩,⟨⟨(R u1 Z92 1),(R u21 Z1142 21),(R u106 Z2158 106),Z3318⟩,⟨Z473,(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3757⟩,⟨(R u78 Z720 78),(R u79 Z1591 79),(R u101 (R u85 Z2745 85) 101),Z4002⟩,⟨Z936,(R u37 (R Z1888 u5 5) 37),(R u121 Z3038 121),Z4085⟩⟩,⟨⟨(R u36 Z154 36),Z1196,Z2268,Z3420⟩,⟨(R u106 (R u78 Z503 78) 106),(R u85 Z1475 85),(R (R Z2562 u58 58) u178 178),Z3895⟩,⟨Z795,(R Z1653 u92 92),Z2806,(R Z4021 u20 20)⟩,⟨Z1016,(R u37 Z1913 37),(R u121 Z3138 121),(R Z4124 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4147 u63 63),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1064 85),(R u101 Z1995 101),(R Z3210 u122 122)⟩,⟨Z300,(R u57 Z1242 57),(R u78 Z2365 78),Z3545⟩,⟨Z565,(R u78 Z1532 78),Z2641,Z3925⟩,⟨Z822,(R u106 Z1755 106),(R u120 Z2906 120),Z4047⟩⟩,⟨⟨(R u65 Z63 65),(R u85 Z1107 85),(R u120 Z2051 120),Z3300⟩,⟨(R u1 Z415 1),Z1322,(R u79 Z2412 79),Z3665⟩,⟨(R Z617 u92 92),Z1558,(R u120 Z2684 120),Z3985⟩,⟨Z920,(R u36 Z1822 36),(R u121 Z2938 121),Z4066⟩⟩,⟨⟨(R u65 Z115 65),(R u85 Z1156 85),(R (R u106 Z2168 106) u122 122),Z3323⟩,⟨Z488,Z1387,Z2483,Z3817⟩,⟨(R u79 Z751 79),Z1597,Z2771,Z4007⟩,⟨(R Z959 u20 20),(R u101 Z1892 101),Z3095,Z4089⟩⟩,⟨⟨Z172,(R u120 Z1215 120),(R u37 Z2281 37),Z3430⟩,⟨Z515,(R u85 Z1487 85),Z2579,Z3902⟩,⟨(R u79 (R u78 Z805 78) 79),(R Z1657 u92 92),(R u120 Z2839 120),(R Z4027 u20 20)⟩,⟨Z1027,(R u101 Z1936 101),Z3166,(R Z4128 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4152,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z2000 101),Z3261⟩,⟨(R u79 Z343 79),(R u121 Z1265 121),(R u78 Z2370 78),Z3606⟩,⟨Z576,(R u78 Z1538 78),Z2645,Z3931⟩,⟨(R u21 (R u1 Z847 1) 21),Z1765,(R u120 Z2910 120),Z4051⟩⟩,⟨⟨(R u65 Z68 65),(R u85 Z1111 85),(R Z2059 u100 100),(R u120 Z3304 120)⟩,⟨(R u65 Z440 65),(R (R Z1338 u92 92) u122 122),(R u79 Z2424 79),Z3694⟩,⟨(R u79 (R u78 Z648 78) 79),(R u79 Z1582 79),(R Z2697 u100 100),Z3989⟩,⟨Z924,(R (R (R u36 Z1840 36) u44 44) u164 164),(R u121 Z2942 121),Z4072⟩⟩,⟨⟨(R u65 Z126 65),(R u85 Z1167 85),Z2188,Z3328⟩,⟨(R u106 Z495 106),(R Z1391 u92 92),Z2487,Z3823⟩,⟨(R u79 Z771 79),Z1609,(R u120 Z2790 120),Z4013⟩,⟨Z970,(R u101 Z1898 101),(R (R Z3102 u92 92) u122 122),Z4093⟩⟩,⟨⟨Z179,Z1219,(R u101 Z2304 101),Z3491⟩,⟨Z522,Z1501,(R Z2589 u122 122),(R Z3908 u107 107)⟩,⟨(R u79 Z809 79),(R u37 (R u1 Z1672 1) 37),Z2850,(R Z4032 u20 20)⟩,⟨(R Z1037 u92 92),(R u101 Z1941 101),(R (R (R Z3179 u58 58) u64 64) u190 190),Z4133⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4139,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u21 Z1044 21),(R u37 Z1961 37),Z3193⟩,⟨(R u78 Z284 78),(R u120 Z1224 120),Z2343,Z3506⟩,⟨(R u79 Z539 79),Z1515,Z2610,Z3916⟩,⟨(R u78 Z814 78),(R u101 (R u65 Z1703 65) 101),(R u120 Z2890 120),Z4037⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4159,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1081 21),(R u36 Z2022 36),Z3293⟩,⟨(R Z377 u136 136),Z1282,(R u78 Z2375 78),Z3613⟩,⟨Z600,(R u78 Z1543 78),(R u36 Z2655 36),Z3937⟩,⟨(R u85 (R u65 Z875 65) 85),(R u36 Z1775 36),(R u57 Z2926 57),Z4058⟩⟩,⟨⟨Z88,(R u21 Z1133 21),(R u121 (R u106 Z2096 106) 121),(R u120 Z3310 120)⟩,⟨Z455,Z1353,Z2444,Z3749⟩,⟨(R u78 Z707 78),(R u79 Z1587 79),(R u37 (R u21 Z2720 21) 37),(R Z3998 u107 107)⟩,⟨Z930,(R u37 Z1874 37),(R u121 Z3027 121),(R Z4078 u63 63)⟩⟩,⟨⟨Z141,Z1180,(R u106 Z2261 106),Z3415⟩,⟨(R u106 Z500 106),(R u21 Z1458 21),Z2541,Z3868⟩,⟨(R u79 Z776 79),(R (R (R Z1632 u28 28) u64 64) u160 160),(R u120 Z2795 120),(R Z4018 u20 20)⟩,⟨Z982,(R u37 Z1908 37),(R Z3129 u63 63),Z4100⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4143,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u21 Z1057 21),(R u101 Z1985 101),(R Z3206 u122 122)⟩,⟨(R u78 Z291 78),(R u120 Z1228 120),(R u78 Z2359 78),Z3522⟩,⟨Z546,Z1527,(R (R Z2619 u59 59) u179 179),(R Z3922 u20 20)⟩,⟨(R u78 Z818 78),(R u36 Z1725 36),(R u120 Z2897 120),Z4043⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4166 u63 63),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1104 85),(R u120 Z2045 120),Z3297⟩,⟨Z404,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R Z2406 u15 15) u63 63),Z3641⟩,⟨(R Z614 u92 92),Z1548,(R u120 Z2678 120),(R Z3982 u20 20)⟩,⟨Z903,(R (R Z1813 u100 100) u107 107),(R u121 Z2935 121),Z4063⟩⟩,⟨⟨(R u1 Z102 1),(R u21 Z1143 21),(R (R u106 Z2164 106) u122 122),Z3319⟩,⟨(R (R Z481 u14 14) u42 42),(R (R (R Z1365 u28 28) u59 59) u155 155),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3810⟩,⟨(R u78 Z721 78),Z1592,(R u101 (R u85 Z2746 85) 101),Z4003⟩,⟨Z954,(R u101 Z1889 101),(R u121 Z3040 121),Z4086⟩⟩,⟨⟨(R u36 Z156 36),(R (R Z1205 u20 20) u56 56),(R (R Z2274 u100 100) u107 107),Z3424⟩,⟨(R u106 (R u78 Z504 78) 106),(R u85 Z1478 85),(R (R Z2563 u58 58) u178 178),Z3899⟩,⟨Z796,(R Z1654 u92 92),(R (R Z2830 u56 56) u63 63),(R (R Z4024 u20 20) u107 107)⟩,⟨Z1018,(R u101 Z1932 101),(R u121 Z3143 121),(R Z4125 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4148,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1066 85),(R u101 Z1996 101),Z3258⟩,⟨(R u79 Z331 79),(R u57 Z1245 57),(R u106 Z2366 106),Z3546⟩,⟨Z566,Z1533,Z2642,Z3926⟩,⟨Z830,(R u106 Z1756 106),(R u120 Z2907 120),Z4048⟩⟩,⟨⟨(R u65 Z64 65),(R u85 Z1108 85),Z2052,(R u120 Z3301 120)⟩,⟨(R Z429 u137 137),Z1331,Z2416,Z3666⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R (R Z1577 u15 15) u63 63),(R u120 Z2686 120),Z3986⟩,⟨Z921,(R u36 Z1825 36),(R u121 Z2939 121),(R Z4069 u107 107)⟩⟩,⟨⟨(R u65 Z116 65),(R u85 Z1157 85),(R (R u106 Z2169 106) u122 122),Z3325⟩,⟨(R u106 Z489 106),(R Z1388 u92 92),Z2484,Z3820⟩,⟨(R u79 Z754 79),(R u79 Z1598 79),Z2773,Z4008⟩,⟨Z967,(R u101 Z1894 101),(R Z3099 u122 122),Z4090⟩⟩,⟨⟨Z173,Z1216,(R u37 Z2284 37),Z3443⟩,⟨Z516,(R u85 Z1488 85),Z2583,Z3903⟩,⟨(R u79 (R u78 Z806 78) 79),(R Z1658 u92 92),(R u120 Z2840 120),(R Z4028 u20 20)⟩,⟨Z1028,(R u101 Z1937 101),Z3167,(R Z4130 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4153 u63 63),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1076,Z2009,Z3262⟩,⟨(R u79 Z344 79),(R u121 Z1268 121),(R u78 Z2371 78),Z3608⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),Z1539,Z2646,Z3932⟩,⟨(R u21 (R u1 Z849 1) 21),(R u36 Z1770 36),(R u120 Z2911 120),Z4052⟩⟩,⟨⟨(R u65 Z69 65),(R u85 Z1112 85),Z2064,(R u120 Z3305 120)⟩,⟨(R u65 Z441 65),(R Z1339 u122 122),(R u79 Z2428 79),Z3703⟩,⟨(R u78 Z654 78),Z1583,Z2700,Z3990⟩,⟨Z925,(R (R (R u36 Z1842 36) u44 44) u164 164),(R u121 Z2943 121),Z4073⟩⟩,⟨⟨(R u65 Z128 65),(R u85 Z1168 85),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3352⟩,⟨(R u78 Z496 78),(R Z1392 u92 92),Z2488,Z3824⟩,⟨(R u79 Z772 79),Z1614,(R u120 Z2791 120),Z4014⟩,⟨Z971,(R u101 (R Z1904 u69 69) 101),(R (R Z3104 u92 92) u122 122),Z4094⟩⟩,⟨⟨Z181,Z1220,(R u101 Z2317 101),Z3495⟩,⟨Z528,Z1504,(R Z2591 u122 122),Z3909⟩,⟨(R u79 Z810 79),(R u37 (R u1 Z1677 1) 37),Z2851,(R (R Z4033 u20 20) u63 63)⟩,⟨Z1038,Z1957,(R (R (R Z3180 u58 58) u64 64) u190 190),Z4134⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4140 u63 63),(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 Z1046 21),(R u37 Z1969 37),Z3200⟩,⟨Z286,Z1225,(R (R Z2351 u14 14) u42 42),Z3517⟩,⟨Z541,Z1518,(R (R Z2615 u59 59) u179 179),(R Z3917 u63 63)⟩,⟨(R u78 Z815 78),(R u101 (R u65 Z1704 65) 101),(R u120 Z2892 120),(R Z4040 u107 107)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4160 u63 63),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1083 21),Z2026,Z3294⟩,⟨Z400,Z1288,Z2382,Z3632⟩,⟨Z609,Z1544,(R u36 Z2661 36),Z3938⟩,⟨Z883,Z1782,(R u57 Z2927 57),Z4059⟩⟩,⟨⟨(R u1 Z90 1),(R u21 Z1140 21),(R u121 (R u106 Z2100 106) 121),Z3313⟩,⟨Z459,Z1358,Z2450,Z3752⟩,⟨(R u78 Z718 78),Z1588,(R u101 (R u85 Z2736 85) 101),Z4000⟩,⟨Z932,(R u37 Z1875 37),(R u121 Z3029 121),(R Z4083 u107 107)⟩⟩,⟨⟨Z146,Z1182,(R u106 Z2262 106),Z3417⟩,⟨(R u106 Z501 106),(R u21 Z1461 21),Z2548,Z3870⟩,⟨Z777,Z1640,Z2797,(R Z4019 u20 20)⟩,⟨Z985,(R u37 Z1910 37),(R u121 Z3132 121),(R Z4101 u63 63)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4145,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1986 101),(R Z3207 u122 122)⟩,⟨Z292,Z1235,(R u106 Z2361 106),Z3524⟩,⟨(R u79 Z550 79),(R u78 Z1529 78),(R (R Z2620 u59 59) u179 179),Z3923⟩,⟨(R u78 Z819 78),(R u36 Z1728 36),(R u120 Z2899 120),Z4044⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4167 u63 63),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1105 85),Z2046,(R u120 Z3298 120)⟩,⟨Z405,(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R Z2408 u15 15) u63 63),Z3661⟩,⟨(R Z615 u92 92),Z1553,(R u120 Z2680 120),Z3983⟩,⟨(R Z904 u20 20),(R (R Z1815 u100 100) u107 107),(R u121 Z2936 121),(R Z4064 u63 63)⟩⟩,⟨⟨(R u1 Z103 1),(R u21 Z1144 21),(R (R u106 Z2166 106) u122 122),Z3321⟩,⟨(R (R Z484 u14 14) u42 42),(R (R (R Z1366 u28 28) u59 59) u155 155),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3813⟩,⟨(R u78 Z722 78),(R u79 Z1595 79),Z2753,Z4004⟩,⟨Z956,(R u101 Z1890 101),Z3052,Z4087⟩⟩,⟨⟨(R u36 Z159 36),Z1213,Z2276,Z3427⟩,⟨(R u106 Z505 106),(R u85 Z1481 85),(R (R Z2565 u58 58) u178 178),(R Z3900 u20 20)⟩,⟨Z797,(R Z1655 u92 92),(R u120 Z2837 120),(R Z4025 u20 20)⟩,⟨Z1019,(R u101 Z1933 101),(R u121 Z3144 121),(R Z4126 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4149,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1068 85),(R u101 Z1998 101),Z3259⟩,⟨(R u79 Z334 79),(R u57 Z1248 57),(R u106 Z2367 106),Z3598⟩,⟨Z567,(R u78 Z1536 78),Z2643,Z3927⟩,⟨(R u21 (R u1 Z836 1) 21),(R u106 Z1758 106),(R u120 Z2908 120),(R Z4049 u63 63)⟩⟩,⟨⟨(R u65 Z65 65),(R u85 Z1109 85),(R u120 Z2053 120),Z3302⟩,⟨(R u65 Z434 65),(R (R Z1336 u92 92) u122 122),(R u79 Z2417 79),Z3668⟩,⟨(R u79 (R u78 Z645 78) 79),(R (R Z1579 u15 15) u63 63),Z2688,Z3987⟩,⟨Z922,(R u36 Z1831 36),(R u121 Z2940 121),Z4070⟩⟩,⟨⟨(R u65 Z117 65),(R u85 Z1159 85),Z2181,Z3326⟩,⟨(R u78 Z491 78),(R Z1389 u92 92),Z2485,Z3821⟩,⟨(R u79 Z761 79),(R u79 Z1599 79),(R Z2776 u56 56),Z4011⟩,⟨Z968,(R u101 Z1895 101),(R (R Z3100 u92 92) u122 122),Z4091⟩⟩,⟨⟨Z175,(R u120 Z1217 120),(R u37 Z2290 37),Z3488⟩,⟨Z520,Z1496,Z2586,Z3904⟩,⟨(R u79 (R u78 Z807 78) 79),Z1659,(R u120 Z2841 120),(R Z4029 u20 20)⟩,⟨Z1031,(R u101 Z1938 101),Z3168,(R Z4131 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4156,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1077 21),Z2011,Z3263⟩,⟨(R u79 Z346 79),(R u121 Z1271 121),(R u106 Z2372 106),Z3609⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u78 Z1540 78),Z2647,Z3933⟩,⟨(R u85 (R u65 Z862 65) 85),(R u36 Z1771 36),(R u57 Z2923 57),(R Z4055 u107 107)⟩⟩,⟨⟨(R u65 Z70 65),Z1129,(R u57 Z2076 57),Z3306⟩,⟨(R u65 Z443 65),(R (R Z1340 u92 92) u122 122),Z2435,Z3742⟩,⟨(R u79 Z660 79),Z1584,(R u37 (R u21 Z2710 21) 37),Z3991⟩,⟨Z926,(R (R (R u36 Z1843 36) u44 44) u164 164),(R u121 Z2944 121),Z4074⟩⟩,⟨⟨(R u65 Z129 65),(R u85 Z1169 85),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3357⟩,⟨(R u78 Z497 78),Z1393,(R u57 Z2490 57),Z3825⟩,⟨(R u79 Z773 79),(R (R (R Z1628 u28 28) u64 64) u160 160),(R u120 Z2792 120),(R Z4015 u63 63)⟩,⟨Z972,Z1905,Z3105,Z4097⟩⟩,⟨⟨Z184,(R u120 Z1221 120),Z2325,Z3500⟩,⟨Z532,Z1507,(R Z2592 u122 122),Z3910⟩,⟨(R u79 Z811 79),(R u37 (R u1 Z1678 1) 37),Z2852,Z4034⟩,⟨(R Z1039 u92 92),Z1958,(R (R (R Z3181 u58 58) u64 64) u190 190),Z4135⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
