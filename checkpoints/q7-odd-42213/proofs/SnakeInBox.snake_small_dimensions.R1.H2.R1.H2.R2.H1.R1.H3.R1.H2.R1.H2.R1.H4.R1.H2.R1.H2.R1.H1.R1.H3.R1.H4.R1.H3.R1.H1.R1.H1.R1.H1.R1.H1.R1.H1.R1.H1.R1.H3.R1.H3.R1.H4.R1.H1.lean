import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1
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
private def s2753176 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3391859) (lf 286725) (lf 286725)) (lf 22542605918217) (lf 6376005711) (lf 7449927727)) (node (node (lf 84122371432581) (lf 117658213859356) (lf 84122371432581) (lf 84122371432581)) (lf 3288719401) (lf 1540282755446358038) (lf 9372081034554964132026)) (node (node (lf 99516071190661) (lf 138549740404776) (lf 99516071190661) (lf 99516071190661)) (lf 1116994424494424216) (lf 8265136760400524181660) (lf 3358995)) (node (node (lf 990878240020267148) (lf 16644882534) (lf 990878240020267148) (lf 990878240020267148)) (lf 56630687883271) (lf 130307766132933) (lf 3293511))) (node (node (node (lf 873787397950718084) (lf 3408255) (lf 873787397950718084) (lf 873787397950718084)) (lf 385069) (lf 16040714383) (lf 1657385143260282928)) (node (node (lf 25840603766799) (lf 14362001438) (lf 25840603766799) (lf 25840603766799)) (lf 1466419) (lf 8255152219) (lf 1720444884832075870)) (node (node (lf 47830433718279) (lf 14362001475) (lf 47830433718279) (lf 47830433718279)) (lf 434221) (lf 69825364418639) (lf 3408159)) (node (lf 1335331) (lf 13356277897) (lf 13208364209366475784230) (lf 3473749))) (node (node (node (lf 13221798021) (lf 126453501706256) (lf 13221798021) (lf 13221798021)) (lf 401453) (lf 1728595) (lf 2056371)) (node (node (lf 10403094675) (lf 1597603) (lf 10403094675) (lf 10403094675)) (lf 101716973740197) (lf 68725718605909) (lf 9445881518900173848766)) (node (node (lf 1261021641035644936) (lf 117661971955796) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 11732696719070832476190) (lf 1843297) (lf 3195179)) (node (lf 55528894275589) (lf 745539) (lf 15638257833) (lf 3408225))) (node (node (node (lf 11208351879) (lf 123155503644696) (lf 11208351879) (lf 11208351879)) (lf 3154436111) (lf 1531274456545771540) (lf 140754200477928)) (node (node (lf 46731190542357) (lf 2031779) (lf 46731190542357) (lf 46731190542357)) (lf 855785096216887446) (lf 139103322218715) (lf 3260675)) (node (node (lf 50029859676187) (lf 139652339056726) (lf 50029859676187) (lf 50029859676187)) (lf 55531042086981) (lf 1153045214564941984) (lf 3277119)) (node (lf 1368103) (lf 6241755205) (lf 8389501029) (lf 3506535)))) (node (node (node (node (lf 286739) (lf 3449251) (lf 286739) (lf 286739)) (lf 1333088032240467976) (lf 7449731143) (lf 69826438291503)) (node (node (lf 11342520453) (lf 10469859356) (lf 11342520453) (lf 11342520453)) (lf 26941055115281) (lf 122609976631495) (lf 8389501021)) (node (node (lf 117108525670533) (lf 116560312827956) (lf 117108525670533) (lf 117108525670533)) (lf 483355) (lf 53332690034775) (lf 3277079)) (node (node (lf 52231030431767) (lf 2031851) (lf 52231030431767) (lf 52231030431767)) (lf 15503843527) (lf 1062977070778040516) (lf 3244363))) (node (node (node (lf 4630585349) (lf 3539327) (lf 4630585349) (lf 4630585349)) (lf 10994736881380318609442) (lf 5436465169) (lf 1007699)) (node (node (lf 10035389090457605734408) (lf 876574) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 1482931) (lf 14967087323) (lf 141304358985967)) (node (node (lf 10256777027746147745798) (lf 15301640259) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 1024045) (lf 105785658223678075989245982) (lf 3309861)) (node (lf 811043) (lf 15637979273) (lf 127008828350631) (lf 3408215))) (node (node (node (lf 1543577607) (lf 138548129792016) (lf 1543577607) (lf 1543577607)) (lf 11879686285) (lf 6107619411) (lf 1126035161941164210)) (node (node (lf 12013723795) (lf 14362632278) (lf 12013723795) (lf 12013723795)) (lf 828761849185206420) (lf 53332555767837) (lf 141304358969569)) (node (node (lf 153933305790472) (lf 14227955796) (lf 153933305790472) (lf 153933305790472)) (lf 516145) (lf 1585320401457348688) (lf 3326251)) (node (lf 99517413531813) (lf 1794253) (lf 16712016041) (lf 3514795))) (node (node (node (lf 13356032135) (lf 15771828248) (lf 13356032135) (lf 13356032135)) (lf 7449468943) (lf 121510330785989) (lf 140754200363192)) (node (node (lf 46732801187861) (lf 17046986878) (lf 46732801187861) (lf 46732801187861)) (lf 1107989974287171734) (lf 139103053766813) (lf 3350935)) (node (node (lf 102814874558611) (lf 15772418144) (lf 102814874558611) (lf 102814874558611)) (lf 14295867589) (lf 1859683) (lf 3440961)) (node (lf 10846892702916925472774) (lf 14832771277) (lf 8389500973) (lf 3211631)))) (node (node (node (node (lf 1204357) (lf 3391869) (lf 1204357) (lf 1204357)) (lf 101716168319113) (lf 14027448519) (lf 131407143362735)) (node (node (lf 11342651529) (lf 139648446742556) (lf 11342651529) (lf 11342651529)) (lf 401449) (lf 999917328870719638) (lf 1153060609606910172)) (node (node (lf 7822122132367603810436) (lf 126455917625396) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 16845889723) (lf 69825498701911) (lf 3424537)) (node (node (lf 10551960982613777367054) (lf 17047576702) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 15503777927) (lf 1062977070777794724) (lf 3359055))) (node (node (node (lf 9463472261) (lf 10939924496) (lf 9463472261) (lf 9463472261)) (lf 1925293) (lf 15101206735) (lf 679987)) (node (node (lf 7674638256168252850312) (lf 17046683678) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1466515) (lf 16846151899) (lf 141304358887647)) (node (node (lf 10268893319) (lf 1925187) (lf 10268893319) (lf 10268893319)) (lf 11658900732827557789724) (lf 140202833862871) (lf 3326247)) (node (lf 1859747) (lf 1044949476048404616) (lf 9076843046387410583718) (lf 3539287))) (node (node (node (lf 2617434119) (lf 10200834072) (lf 2617434119) (lf 2617434119)) (lf 15906218125) (lf 14295916691) (lf 2040055)) (node (node (lf 1220629) (lf 15302156388) (lf 1220629) (lf 1220629)) (lf 12416606375) (lf 68725718556749) (lf 141304291852512)) (node (node (lf 6789122479188201341064) (lf 139652204838996) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 581699) (lf 123710025212065) (lf 3391797)) (node (lf 125905424130181) (lf 1925327) (lf 909419) (lf 3424613))) (node (node (node (lf 22541666230281) (lf 10469228572) (lf 22541666230281) (lf 22541666230281)) (lf 12819226791) (lf 120960574963908) (lf 8389615675)) (node (node (lf 99516071190675) (lf 116559507521576) (lf 99516071190675) (lf 99516071190675)) (lf 16711622837) (lf 139103322218701) (lf 3358983)) (node (node (lf 6241361947) (lf 126459138850916) (lf 6241361947) (lf 6241361947)) (lf 14295801989) (lf 1876069) (lf 3547567)) (node (lf 11342766215) (lf 15906480325) (lf 139104127590573) (lf 3375473)))) (node (node (node (node (lf 1335431) (lf 3506557) (lf 1335431) (lf 1335431)) (lf 8560081976655523119240) (lf 16040714439) (lf 7449976913)) (node (node (lf 112710479126669) (lf 12080021534) (lf 112710479126669) (lf 112710479126669)) (lf 97318390276241) (lf 9076798001593970114710) (lf 140754468831452)) (node (node (lf 17044108140563) (lf 138550545711156) (lf 17044108140563) (lf 17044108140563)) (lf 483381) (lf 69825498701855) (lf 3162395)) (node (lf 88521156264080) (lf 127008023044231) (lf 1612349146651181126) (lf 3293521))) (node (node (node (lf 11074117765) (lf 116557896908816) (lf 11074117765) (lf 11074117765)) (lf 1532067) (lf 14027432081) (lf 2023635)) (node (node (lf 1812111379) (lf 12080930868) (lf 1812111379) (lf 1812111379)) (lf 3557187605) (lf 1810525) (lf 9445881521099734106334)) (node (node (lf 14429642887) (lf 16912449603) (lf 14429642887) (lf 14429642887)) (lf 4228243487) (lf 1008928926708973774) (lf 3457321)) (node (lf 29139809902597) (lf 647245) (lf 15638257893) (lf 3342685))) (node (node (node (lf 9597689991) (lf 10201096216) (lf 9597689991) (lf 9597689991)) (lf 4228259887) (lf 8043744303020015894674) (lf 16577781975)) (node (node (lf 29139004465171) (lf 1925155) (lf 29139004465171) (lf 29139004465171)) (lf 12416508055) (lf 105181121531399715726917660) (lf 3195139)) (node (node (lf 828750302635278472) (lf 14362173526) (lf 828750302635278472) (lf 828750302635278472)) (lf 1630403) (lf 141302345474209) (lf 3178813)) (node (lf 6641602578041397330052) (lf 1679437) (lf 1958123) (lf 3359079))) (node (node (node (lf 92918464454791) (lf 98966515908636) (lf 92918464454791) (lf 92918464454791)) (lf 16040452239) (lf 120960574849172) (lf 16980599003)) (node (node (lf 117110136283283) (lf 126455112319016) (lf 117110136283283) (lf 117110136283283)) (lf 101716973658265) (lf 121510330736797) (lf 3227913)) (node (node (lf 88521223348365) (lf 138553766936676) (lf 88521223348365) (lf 88521223348365)) (lf 125908377182341) (lf 1603340847750594596) (lf 3342661)) (node (lf 15503515783) (lf 15906480269) (lf 1135037413930401964) (lf 3482023))))) (node (node (node (node (node (lf 548869) (lf 3424627) (lf 548869) (lf 548869)) (lf 10920688686960707141640) (lf 7449747535) (lf 8523735119)) (node (node (lf 9731907717) (lf 123155772080156) (lf 9731907717) (lf 9731907717)) (lf 3288719377) (lf 1540278906820018198) (lf 2072701)) (node (node (lf 117108257235077) (lf 139649252048936) (lf 117108257235077) (lf 117108257235077)) (lf 1531963) (lf 9298167940976811278492) (lf 3522835)) (node (node (lf 990879889489035404) (lf 138553901154406) (lf 990879889489035404) (lf 990879889489035404)) (lf 12027664488512300269574) (lf 130307766132901) (lf 3342663))) (node (node (node (lf 1089541) (lf 3441023) (lf 1089541) (lf 1089541)) (lf 368675) (lf 8781650092566125265038) (lf 202317522141232)) (node (node (lf 43432789811215) (lf 15033171998) (lf 43432789811215) (lf 43432789811215)) (lf 3959857203) (lf 6241869851) (lf 1720444884832075838)) (node (node (lf 47830836371475) (lf 14362894422) (lf 47830836371475) (lf 47830836371475)) (lf 434205) (lf 52232641437727) (lf 3522847)) (node (lf 303139) (lf 15638077639) (lf 128108608643271) (lf 3490133))) (node (node (node (lf 7231862348606289805445) (lf 9664552976) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 368677) (lf 5839167571) (lf 1859795)) (node (node (lf 12013707411) (lf 14227767331) (lf 12013707411) (lf 12013707411)) (lf 101716973625493) (lf 51133398294557) (lf 9408965512754617893054)) (node (node (lf 1261021641035644936) (lf 123159530176596) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 17114325179) (lf 53332690051153) (lf 3244331)) (node (lf 88253503491431971867082756) (lf 12175328519692063703106) (lf 16712016101) (lf 3440993))) (node (node (node (lf 13355835527) (lf 125354526933016) (lf 13355835527) (lf 13355835527)) (lf 7449468967) (lf 1531270608053633044) (lf 1153058410315186360)) (node (node (lf 29138736029701) (lf 16912449571) (lf 29138736029701) (lf 29138736029701)) (lf 1107989974287270054) (lf 123709890977949) (lf 3293443)) (node (node (lf 50029859659795) (lf 125359358771296) (lf 50029859659795) (lf 50029859659795)) (lf 55531042021381) (lf 9445746397716005126304) (lf 3350935)) (node (lf 25841275035655) (lf 7315497029) (lf 7315693645) (lf 3178861)))) (node (node (node (node (lf 548883) (lf 3187075) (lf 548883) (lf 548883)) (lf 1333091880732508168) (lf 7449862223) (lf 110621361574202983892762670)) (node (node (lf 92919001391241) (lf 15771861020) (lf 92919001391241) (lf 92919001391241)) (lf 3288703017) (lf 122609976631447) (lf 1711436586065690716)) (node (node (lf 117110136348821) (lf 117659824472116) (lf 117110136348821) (lf 117110136348821)) (lf 1007675) (lf 69825498701915) (lf 3293463)) (node (node (lf 10551960965571011592206) (lf 16912449643) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 13893165191) (lf 1062977070778040484) (lf 3260747))) (node (node (node (lf 2483200005) (lf 83572547584016) (lf 2483200005) (lf 2483200005)) (lf 1433773) (lf 6510223437) (lf 1007667)) (node (node (lf 7674566190327676371080) (lf 1925150) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12550840499) (lf 14832853203) (lf 141304358985951)) (node (node (lf 10256777031044682629126) (lf 15302418532) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 1024029) (lf 123710025195735) (lf 3211559)) (node (lf 1351843) (lf 15638077577) (lf 131407143297191) (lf 3424599))) (node (node (node (lf 2617319431) (lf 139647641436176) (lf 2617319431) (lf 2617319431)) (lf 15906250925) (lf 5839151123) (lf 17114800375)) (node (node (lf 14161207443) (lf 15033172003) (lf 14161207443) (lf 14161207443)) (lf 99517749035156) (lf 68725987057741) (lf 141304224751841)) (node (node (lf 153933305774088) (lf 15772319828) (lf 153933305774088) (lf 153933305774088)) (lf 21475344432) (lf 193520556818512) (lf 3227955)) (node (lf 125905692598437) (lf 1925325) (lf 1117020816129425576) (lf 3539297))) (node (node (node (lf 1122313) (lf 16644243480) (lf 1122313) (lf 1122313)) (lf 11879702695) (lf 121510330785941) (lf 2056315)) (node (node (lf 46732801122309) (lf 98967321215016) (lf 46732801122309) (lf 46732801122309)) (lf 1107989973884518550) (lf 123709890928845) (lf 3416479)) (node (node (lf 120409073885339) (lf 16644833376) (lf 120409073885339) (lf 120409073885339)) (lf 15369609413) (lf 6913040483) (lf 3473729)) (node (lf 10847144907794593103878) (lf 15906513101) (lf 68726792429645) (lf 3285391)))) (node (node (node (node (lf 1335429) (lf 3416479) (lf 1335429) (lf 1335429)) (lf 128105521160357) (lf 14966989007) (lf 1144045712696983758)) (node (node (lf 6198790635083801870468) (lf 286750) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 3288670225) (lf 1108007568553951382) (lf 140754468946156)) (node (node (lf 7822230220957885309074) (lf 12080472116) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 12550824091) (lf 53332690001951) (lf 3473689)) (node (node (lf 88521223381137) (lf 16913465468) (lf 88521223381137) (lf 88521223381137)) (lf 127008023109831) (lf 1892455) (lf 3457359))) (node (node (node (lf 10000343173) (lf 92368640737296) (lf 10000343173) (lf 10000343173)) (lf 1433763) (lf 14027448465) (lf 1666398938913718322)) (node (node (lf 7674638256168252833928) (lf 11274616867) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12550824083) (lf 14967070875) (lf 141304358887615)) (node (node (lf 118207768879239) (lf 1597547) (lf 118207768879239) (lf 118207768879239)) (lf 1564735) (lf 140202833862863) (lf 3375401)) (node (lf 1351717) (lf 127556637982856) (lf 9076870068535266164902) (lf 3178845))) (node (node (node (lf 4764917767) (lf 10939990040) (lf 4764917767) (lf 4764917767)) (lf 1062946280693858444) (lf 14698602707) (lf 17114783975)) (node (node (lf 15944596496403) (lf 15435874339) (lf 15944596496403) (lf 15944596496403)) (lf 12416606359) (lf 51132995575837) (lf 141304157634784)) (node (node (lf 720660063086346376) (lf 123159664394326) (lf 720660063086346376) (lf 720660063086346376)) (lf 680003) (lf 141302345490641) (lf 3473717)) (node (lf 125906229502117) (lf 1794243) (lf 876643) (lf 3457381))) (node (node (node (lf 9739988966106397196292) (lf 10469269532) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 16040452263) (lf 120960574963860) (lf 8523833435)) (node (node (lf 117108257235091) (lf 117659019165736) (lf 117108257235091) (lf 117108257235091)) (lf 12416524441) (lf 123709890863261) (lf 3383707)) (node (node (lf 1946329101) (lf 15301697636) (lf 1946329101) (lf 1946329101)) (lf 15369543813) (lf 55531981545509) (lf 3178821)) (node (lf 15503532199) (lf 13758931085) (lf 130307497500845) (lf 3408241)))) (node (node (node (node (lf 1597575) (lf 3539325) (lf 1597575) (lf 1597575)) (lf 8560118005452542083208) (lf 13893165199) (lf 7449747505)) (node (node (lf 112710479093893) (lf 548894) (lf 112710479093893) (lf 112710479093893)) (lf 97318457409704) (lf 1794139) (lf 2089087)) (node (node (lf 47830433718291) (lf 139650057355316) (lf 47830433718291) (lf 47830433718291)) (lf 483357) (lf 69825364451415) (lf 3244315)) (node (lf 123156108116120) (lf 8486466157489704943750) (lf 1612349146651181094) (lf 3375445))) (node (node (node (lf 13221601413) (lf 117657408552976) (lf 13221601413) (lf 13221601413)) (lf 1053944579064430754) (lf 123709085556881) (lf 2023603)) (node (node (lf 5570224147) (lf 548899) (lf 5570224147) (lf 5570224147)) (lf 29140480991253) (lf 53332555817045) (lf 9445881521099734106302)) (node (node (lf 963853893275631750) (lf 16913031292) (lf 963853893275631750) (lf 963853893275631750)) (lf 8523341871) (lf 1144037465621479638) (lf 3506473)) (node (lf 55528894308389) (lf 630851) (lf 128108608659625) (lf 3211615))) (node (node (node (lf 10134560903) (lf 13087473688) (lf 10134560903) (lf 10134560903)) (lf 3288719375) (lf 1744981) (lf 2023655)) (node (node (lf 46732801122323) (lf 1335403) (lf 46732801122323) (lf 46732801122323)) (lf 12819259559) (lf 105181121517887267174711324) (lf 3219847)) (node (node (lf 828750302635262088) (lf 15772336214) (lf 828750302635262088) (lf 828750302635262088)) (lf 1728707) (lf 141302345375905) (lf 3277117)) (node (lf 8412526040113757855906) (lf 5436448837) (lf 1925347) (lf 3408231))) (node (node (node (lf 9731907719) (lf 10469531676) (lf 9731907719) (lf 9731907719)) (lf 1450033) (lf 1761367) (lf 16980598971)) (node (node (lf 86321931657349) (lf 11275165736) (lf 86321931657349) (lf 86321931657349)) (lf 136901614280873) (lf 139103053717661) (lf 3211535)) (node (node (lf 121506840682645) (lf 139653278580836) (lf 121506840682645) (lf 121506840682645)) (lf 8412670172895966150788) (lf 1603336999258325028) (lf 3162439)) (node (lf 8486285992611741450374) (lf 8707854109071898083468) (lf 1957999) (lf 3506545))))) (node (node (node (node (node (lf 286727) (lf 3506547) (lf 286727) (lf 286727)) (lf 1333091880732508196) (lf 5436465167) (lf 8523735087)) (node (node (lf 92919001325701) (lf 125354795368476) (lf 92919001325701) (lf 92919001325701)) (lf 401455) (lf 1540282755446259734) (lf 8389615725)) (node (node (lf 117110136316053) (lf 12080144436) (lf 117110136316053) (lf 117110136316053)) (lf 516155) (lf 9298154428528259072156) (lf 3277077)) (node (node (lf 34636696838159) (lf 139653412798566) (lf 34636696838159) (lf 34636696838159)) (lf 12027736546106338197510) (lf 128108474179749) (lf 3162443))) (node (node (node (lf 1409359877) (lf 3473791) (lf 1409359877) (lf 1409359877)) (lf 483363) (lf 1712209) (lf 202317387923504)) (node (node (lf 9961593105863934074886) (lf 15301640222) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 3557187603) (lf 6376087635) (lf 1720444884831944766)) (node (node (lf 47830836371463) (lf 15033172035) (lf 47830836371463) (lf 47830836371463)) (lf 1024053) (lf 69825364418591) (lf 3178789)) (node (lf 319523) (lf 14027382921) (lf 131407277777095) (lf 3539285))) (node (node (node (lf 1105927) (lf 15771762704) (lf 1105927) (lf 1105927)) (lf 892973) (lf 6107603027) (lf 1859763)) (node (node (lf 14161191059) (lf 14228414548) (lf 14161191059) (lf 14161191059)) (lf 101167217918116) (lf 53332555767885) (lf 141304359002361)) (node (node (lf 153933305790484) (lf 125358553464916) (lf 153933305790484) (lf 153933305790484)) (lf 17114325167) (lf 1585320401457348688) (lf 3260715)) (node (lf 88255274378863047984037892) (lf 1695949) (lf 136904835899561) (lf 3473761))) (node (node (node (lf 11208417415) (lf 126454038577176) (lf 11208417415) (lf 11208417415)) (lf 4228243471) (lf 12544200348022960848916) (lf 140754200477880)) (node (node (lf 46730922074117) (lf 16912769148) (lf 46730922074117) (lf 46730922074117)) (lf 1107989974287270038) (lf 139103053766869) (lf 3318163)) (node (node (lf 10404369013426501156891) (lf 126458870415456) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 11953868503918561476612) (lf 1153045214564843680) (lf 3375425)) (node (lf 56628003282983) (lf 7315628109) (lf 7315693613) (lf 3309933)))) (node (node (node (node (lf 9518817198302440767492) (lf 3219847) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1333091880732491784) (lf 7449731087) (lf 140203773452495)) (node (node (lf 10268844169) (lf 16644276252) (lf 10268844169) (lf 10268844169)) (lf 401453) (lf 118211661586583) (lf 141304224768221)) (node (node (lf 117110136283269) (lf 123157382692916) (lf 117110136283269) (lf 117110136283269)) (lf 4228341811) (lf 53332690034719) (lf 3375385)) (node (node (lf 10551960982613777399830) (lf 16913358972) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 15503909063) (lf 1044961022799544484) (lf 3293515))) (node (node (node (lf 4630683653) (lf 85771570872336) (lf 4630683653) (lf 4630683653)) (lf 1417379) (lf 6510223377) (lf 811091)) (node (node (lf 7674638247921714299016) (lf 2031646) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12148170899) (lf 16846135515) (lf 141304358985919)) (node (node (lf 10268893331) (lf 15435874371) (lf 10268893331) (lf 10268893331)) (lf 8389042221) (lf 140202833862875) (lf 3227943)) (node (lf 1368227) (lf 127557309087940) (lf 9076870068535266394310) (lf 3473751))) (node (node (node (lf 4764803079) (lf 85772107743256) (lf 4764803079) (lf 4764803079)) (lf 11611185293) (lf 14430150867) (lf 16712130791)) (node (node (lf 14161240211) (lf 15033720928) (lf 14161240211) (lf 14161240211)) (lf 101167217803412) (lf 53332555702301) (lf 141304291885304)) (node (node (lf 88520954929301) (lf 16644735060) (lf 88520954929301) (lf 88520954929301)) (lf 1597507) (lf 193520556802128) (lf 3309875)) (node (lf 99517145063557) (lf 1695939) (lf 1925227) (lf 3375461))) (node (node (node (lf 22541666164743) (lf 138548666662936) (lf 22541666164743) (lf 22541666164743)) (lf 12819243183) (lf 117112149942421) (lf 8523849851)) (node (node (lf 83418980840616371454885892) (lf 11274838056) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 12416622761) (lf 139103322218709) (lf 3449251)) (node (node (lf 119859250946194) (lf 138553498501216) (lf 119859250946194) (lf 119859250946194)) (lf 13758931077) (lf 15504023779) (lf 3506497)) (node (lf 11745435815) (lf 14027432077) (lf 110016824868412175078228012) (lf 3309935)))) (node (node (node (node (lf 1597573) (lf 3441021) (lf 1597573) (lf 1597573)) (lf 6789194545579406164104) (lf 16040730831) (lf 1076488969238724782)) (node (node (lf 86321394720901) (lf 1335326) (lf 86321394720901) (lf 86321394720901)) (lf 401425) (lf 1108003719927611542) (lf 140754468946140)) (node (node (lf 7822230220957885309060) (lf 15772057652) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 16845856923) (lf 69825498701903) (lf 3490073)) (node (node (lf 123705863938201) (lf 17047683198) (lf 123705863938201) (lf 123705863938201)) (lf 118211393151111) (lf 61029808365639) (lf 3178833))) (node (node (node (lf 11074084997) (lf 98965710602256) (lf 11074084997) (lf 11074084997)) (lf 1532079) (lf 123709085573265) (lf 2056439)) (node (node (lf 1204243) (lf 11275624488) (lf 1204243) (lf 1204243)) (lf 1482805) (lf 14698569883) (lf 141304358756543)) (node (node (lf 14429659287) (lf 2031683) (lf 14429659287) (lf 14429659287)) (lf 4228341791) (lf 140202699612375) (lf 3408169)) (node (lf 29140078370853) (lf 127557309087880) (lf 9076870067985174806694) (lf 3277149))) (node (node (node (lf 4765048839) (lf 92369177608216) (lf 4765048839) (lf 4765048839)) (lf 1433647) (lf 14430134419) (lf 17114783959)) (node (node (lf 29138736029715) (lf 15436374118) (lf 29138736029715) (lf 29138736029715)) (lf 12819308711) (lf 68725718556701) (lf 3162371)) (node (node (lf 828750302635278484) (lf 125358687682646) (lf 828750302635278484) (lf 828750302635278484)) (lf 811075) (lf 141302345490593) (lf 3506485)) (node (lf 125905692565637) (lf 1925339) (lf 1007723) (lf 3506533))) (node (node (node (lf 9740061023700435124228) (lf 10940022812) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 12819226767) (lf 117112082825364) (lf 8523833403)) (node (node (lf 99516339626131) (lf 123156577386536) (lf 99516339626131) (lf 99516339626131)) (lf 16711622825) (lf 139103322218653) (lf 3178761)) (node (node (lf 6241361941) (lf 15772450916) (lf 6241361941) (lf 6241361941)) (lf 125908377247941) (lf 59930162274341) (lf 3227973)) (node (lf 127004935774343) (lf 15906611405) (lf 139104127393965) (lf 3441009)))) (node (node (node (node (lf 1335443) (lf 3359103) (lf 1335443) (lf 1335443)) (lf 8560118009301034123400) (lf 16040845519) (lf 202317522370640)) (node (node (lf 918828891648401540) (lf 1597470) (lf 918828891648401540) (lf 918828891648401540)) (lf 97318457376912) (lf 6376104027) (lf 69827243663423)) (node (node (lf 17044108140551) (lf 14227767363) (lf 17044108140551) (lf 17044108140551)) (lf 1024059) (lf 52232909938719) (lf 3277083)) (node (lf 123156108116112) (lf 14027382981) (lf 1612345298024710182) (lf 3391829))) (node (node (node (lf 11074183301) (lf 123154966773776) (lf 11074183301) (lf 11074183301)) (lf 1417261) (lf 15101206673) (lf 2056419)) (node (node (lf 82814444134824463330082835) (lf 1597475) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 3557072917) (lf 68725987057755) (lf 9445881521099733975230)) (node (node (lf 1253401) (lf 17046683715) (lf 1253401) (lf 1253401)) (lf 8523341855) (lf 1144037465621479630) (lf 3522857)) (node (lf 55528088969221) (lf 745549) (lf 16712016103) (lf 3318163))) (node (node (node (lf 11208302727) (lf 116558433779736) (lf 11208302727) (lf 11208302727)) (lf 7449485359) (lf 51132995510293) (lf 2023639)) (node (node (lf 15944596496389) (lf 1925283) (lf 15944596496389) (lf 15944596496389)) (lf 12013854871) (lf 105181121531399715324264476) (lf 3227907)) (node (node (lf 17044376608787) (lf 16644751446) (lf 17044376608787) (lf 17044376608787)) (lf 1859779) (lf 1153045214564942032) (lf 3326269)) (node (lf 8412490009117514285188) (lf 6241787981) (lf 2056427) (lf 3424615))) (node (node (node (lf 10268778631) (lf 13087506460) (lf 10268778631) (lf 10268778631)) (lf 3288719401) (lf 52232641372183) (lf 17114816731)) (node (node (lf 99516339658901) (lf 15771959336) (lf 99516339658901) (lf 99516339658901)) (lf 136901614280857) (lf 139103053652125) (lf 3457297)) (node (node (lf 121506840682637) (lf 15435915366) (lf 121506840682637) (lf 121506840682637)) (lf 1630279) (lf 1603340847750348836) (lf 3211591)) (node (lf 1384489) (lf 1695823) (lf 8523735143) (lf 3539313))))) (node (node (node (node (node (lf 548871) (lf 3252619) (lf 548871) (lf 548871)) (lf 10920688686960707141640) (lf 6375989319) (lf 69826438291535)) (node (node (lf 10268778629) (lf 126454307012636) (lf 10268778629) (lf 10268778629)) (lf 3288703017) (lf 12617996332616565440534) (lf 8389615709)) (node (node (lf 99516339626117) (lf 13087703092) (lf 99516339626117) (lf 99516339626117)) (lf 483379) (lf 1826911) (lf 3211543)) (node (node (lf 52228882882575) (lf 2031723) (lf 52228882882575) (lf 52228882882575)) (lf 14430101703) (lf 130307497435301) (lf 3195211))) (node (node (node (lf 2483101701) (lf 3506559) (lf 2483101701) (lf 2483101701)) (lf 876603) (lf 6510223439) (lf 1007715)) (node (node (lf 113809185431687) (lf 15435874334) (lf 113809185431687) (lf 113809185431687)) (lf 11289668610479358230546) (lf 8255168603) (lf 1720444884026638398)) (node (node (lf 10256524826167014998022) (lf 15033983072) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 368669) (lf 69825364353055) (lf 3227941)) (node (lf 417827) (lf 15637995657) (lf 128108608413863) (lf 3359063))) (node (node (node (lf 1006706695) (lf 16644177936) (lf 1006706695) (lf 1006706695)) (lf 11879686309) (lf 5704933395) (lf 1728691)) (node (node (lf 10403111059) (lf 14362001443) (lf 10403111059) (lf 10403111059)) (lf 101167217918100) (lf 68725987057749) (lf 141304359002337)) (node (node (lf 1261021641035644936) (lf 126458065109076) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 139650796044462) (lf 193520556818524) (lf 3309867)) (node (lf 88255274414894044026257412) (lf 1679555) (lf 15638241449) (lf 3490145))) (node (node (node (lf 13355901063) (lf 10201423896) (lf 13355901063) (lf 13355901063)) (lf 7449600047) (lf 1531274456545656852) (lf 136905708339384)) (node (node (lf 46732801155093) (lf 17046683683) (lf 46732801155093) (lf 46732801155093)) (lf 1107986675349635222) (lf 121510733455517) (lf 3326211)) (node (node (lf 10404369013426366930962) (lf 15033262176) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 11953940561512599404548) (lf 1153045214430625952) (lf 3408193)) (node (lf 56627600613383) (lf 14027432133) (lf 8389501005) (lf 3342701)))) (node (node (node (node (lf 1106053) (lf 3375485) (lf 1106053) (lf 1106053)) (lf 128104447402121) (lf 100949364644900102929432590) (lf 140203773452463)) (node (node (lf 11342585993) (lf 138548935098396) (lf 11342585993) (lf 11342585993)) (lf 3288670225) (lf 1108007568553951430) (lf 141304224653533)) (node (node (lf 6641530511650192507012) (lf 125356405981236) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 12819325083) (lf 53332690001999) (lf 3408153)) (node (node (lf 10551960982613777399822) (lf 17046683755) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 14430036103) (lf 1062975421309026468) (lf 3342667))) (node (node (node (lf 4630814725) (lf 9663922192) (lf 4630814725) (lf 4630814725)) (lf 1532077) (lf 12396644407632502292496) (lf 811059)) (node (node (lf 7674638256168252850316) (lf 16912449566) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1532083) (lf 14967070931) (lf 141304358953199)) (node (node (lf 118207768879251) (lf 15436636262) (lf 118207768879251) (lf 118207768879251)) (lf 8389042205) (lf 123710025162959) (lf 3309863)) (node (lf 1466531) (lf 114362498449544) (lf 9076870068535266394278) (lf 3490135))) (node (node (node (lf 1543626759) (lf 10200793112) (lf 1543626759) (lf 1543626759)) (lf 15906218149) (lf 14698586323) (lf 16712130775)) (node (node (lf 7748434236364146507923) (lf 15301640227) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12819308723) (lf 68725987057693) (lf 141304291885280)) (node (node (lf 101715631349911) (lf 138552693194836) (lf 101715631349911) (lf 101715631349911)) (lf 565315) (lf 141302345490653) (lf 3375413)) (node (lf 125906229469349) (lf 1794255) (lf 893035) (lf 3391845))) (node (node (node (lf 22541666164741) (lf 139648178307096) (lf 22541666164741) (lf 22541666164741)) (lf 16040468655) (lf 121510330671253) (lf 8389615707)) (node (node (lf 86321931657363) (lf 13087604776) (lf 86321931657363) (lf 86321931657363)) (lf 12416622745) (lf 123709890928797) (lf 3547567)) (node (node (lf 1286173) (lf 139653010145376) (lf 1286173) (lf 1286173)) (lf 15369674949) (lf 8634112179769926238370) (lf 3522881)) (node (lf 127005338443943) (lf 14832738501) (lf 139104127590605) (lf 3342703)))) (node (node (node (node (lf 1204359) (lf 3473789) (lf 1204359) (lf 1204359)) (lf 8560118009301034123428) (lf 14966972615) (lf 1144045712696787118)) (node (node (lf 95117487743109) (lf 11274616862) (lf 95117487743109) (lf 95117487743109)) (lf 97318524493969) (lf 1108007568553853078) (lf 139105000063196)) (node (node (lf 1237015) (lf 16644472884) (lf 1237015) (lf 1237015)) (lf 1126004372998078618) (lf 53332689936415) (lf 3522841)) (node (node (lf 123705863938193) (lf 139654889193596) (lf 123705863938193) (lf 123705863938193)) (lf 127007486173319) (lf 61029808136231) (lf 3211601))) (node (node (node (lf 13221568645) (lf 13087408144) (lf 13221568645) (lf 13221568645)) (lf 1925295) (lf 15101206733) (lf 2023651)) (node (node (lf 1543675923) (lf 12080021539) (lf 1543675923) (lf 1543675923)) (lf 3557187621) (lf 9224371956933029675162) (lf 140204578824383)) (node (node (lf 14429642899) (lf 2031811) (lf 14429642899) (lf 14429642899)) (lf 8523341883) (lf 140202699579599) (lf 3424553)) (node (lf 55528357437477) (lf 127557309071496) (lf 136904835916005) (lf 3293533))) (node (node (node (lf 79187223900077411688054791) (lf 98966247473176) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 3288719399) (lf 14698569875) (lf 2089207)) (node (node (lf 46730922074131) (lf 876579) (lf 46730922074131) (lf 46730922074131)) (lf 12819308695) (lf 105181121531399715726983196) (lf 3187075)) (node (node (lf 828746454143238280) (lf 126458199326806) (lf 828746454143238280) (lf 828746454143238280)) (lf 1614019) (lf 141302345474257) (lf 3522869)) (node (lf 125906229436549) (lf 1053962173398220994) (lf 1941739) (lf 3539301))) (node (node (node (lf 84122371432583) (lf 92369446043676) (lf 84122371432583) (lf 84122371432583)) (lf 16040583343) (lf 990909030104334484) (lf 17114833147)) (node (node (lf 117108525670547) (lf 125355600674856) (lf 117108525670547) (lf 117108525670547)) (lf 16711622809) (lf 139103053717709) (lf 3211529)) (node (node (lf 6241361933) (lf 16644866148) (lf 6241361933) (lf 6241361933)) (lf 125907840311429) (lf 1603340847750594628) (lf 3293509)) (node (lf 15503581351) (lf 14832738445) (lf 1067481769849749676) (lf 3457393)))) (node (node (node (node (lf 1597587) (lf 3383707) (lf 1597587) (lf 1597587)) (lf 8560118009301034107016) (lf 14966972559) (lf 202317522370608)) (node (node (lf 918828892453707908) (lf 14227767326) (lf 918828892453707908) (lf 918828892453707908)) (lf 97318323159184) (lf 6241869907) (lf 69826438225983)) (node (node (lf 47830836387863) (lf 14228676692) (lf 47830836387863) (lf 47830836387863)) (lf 8389091381) (lf 69825364451359) (lf 3359007)) (node (lf 123156108083344) (lf 15637995717) (lf 1612349146650951718) (lf 3424597))) (node (node (node (lf 13221666949) (lf 125353990062096) (lf 13221666949) (lf 13221666949)) (lf 3288703013) (lf 1008921229322190992) (lf 2056403)) (node (node (lf 10134659219) (lf 1335363) (lf 10134659219) (lf 10134659219)) (lf 1387137825643986964) (lf 53332555816989) (lf 9445881521099197104318)) (node (node (lf 13745439023113) (lf 17047249022) (lf 13745439023113) (lf 13745439023113)) (lf 69823216705567) (lf 1144037465621446862) (lf 3162411)) (node (lf 55528894341157) (lf 745551) (lf 136904835915945) (lf 3375457))) (node (node (node (lf 13355786375) (lf 117657945423896) (lf 13355786375) (lf 13355786375)) (lf 4228243495) (lf 1531274456545771588) (lf 141303956185273)) (node (node (lf 29139004497941) (lf 2031651) (lf 29139004497941) (lf 29139004497941)) (lf 12819161239) (lf 123709890978005) (lf 3252619)) (node (node (lf 32437673631771) (lf 138552827412566) (lf 32437673631771) (lf 32437673631771)) (lf 1613893) (lf 1013431976714698912) (lf 3211583)) (node (lf 8412526037914533249156) (lf 7315529805) (lf 1941613) (lf 3457383))) (node (node (node (lf 11342520455) (lf 116558702215196) (lf 11342520455) (lf 11342520455)) (lf 26941189333009) (lf 1540282755446358086) (lf 17114816699)) (node (node (lf 117108525703317) (lf 16644374568) (lf 117108525703317) (lf 117108525703317)) (lf 136901614182553) (lf 9298167940976811344076) (lf 3522833)) (node (node (lf 990879889489084556) (lf 15772467302) (lf 990879889489084556) (lf 990879889489084556)) (lf 56630687948871) (lf 130307497681061) (lf 3227975)) (node (lf 26940786663461) (lf 5436465223) (lf 7449927759) (lf 3359091))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x26661bf850f08fd 0xc8c34b84fb1119 0xb8431d82e89337 0xba640487c285c3) (w 0x5142a3899d8e22 0xb924cfc0e7098e 0x73416649a18552 0x269633686a49347)) (q (w 0x117a4d3c4430901 0x1a924d4c68b0c52 0x204c3e749ab8c52 0x12124d7c7f3135b) (w 0x26c638686f30f4e 0x26d628989b38292 0x121204ec3f30139 0x14dc24749b78a26))) (q (q (w 0x207c3d349b98caa 0x26f640988109377 0x26fe2a3868b0f82 0x324e0c5eb0996) (w 0x16ba4e1c06d00de 0x1a8a4e2c63b0c8a 0x29c05649c78bfa 0x1ae24e4c3d7013e)) (q (w 0x1c324e5c6390c7e 0x273e24089cd9376 0x824e8c6310901 0x11c4239803f01ee) (w 0x275633b869093a7 0x124a4ebc44308c1 0x207c40e49d98caa 0xb1a4eec80f13b7)))) (q (q (q (w 0x125a108c2cb0422 0xe1c248c4910c72 0xdc423a44978a5e 0x278631f89df821a) (w 0x187434589bd0fe5 0x26de08f89b693c7 0x16624f2c6c513a9 0x172433449e78ad6)) (q (w 0x1e9c40f879a93d3 0x1e1a4f6c47f13d7 0x19dc34a49ef901a 0x27ce40f87be93e3) (w 0x27de2a589f5903a 0x27e623f89eb08c5 0x1ffe37987ff0c65 0x27ee17c82fd11fd))) (q (q (w 0x19824fec6c713e1 0x19342de89ff8d8a 0x25bc4b6896b1403 0x20343a04a0392ca) (w 0x1f7c3fc87ac940b 0x2826409879c940f 0x171c2c44a0b8f82 0x27ce4f987a6941b)) (q (w 0x16c2507c6f30e9d 0x1f243e34a11871a 0xafa509c76d0f8f 0x125250ac6eb0ea2) (w 0x20243cf4a17871a 0x286631486a08f3f 0x245a50dc36908e1 0x27ee4fd88eb05fe))))) (q (q (q (q (w 0x124250ec6770d25 0xbec4f44a1f871e 0x288e40f87649443 0x49a512c81f101d) (w 0x41443f41278e0e 0xda423c4a2790f2 0x12e42ef86969453 0xa8c35083409457)) (q (w 0x207c3f84a2d8c56 0x199a518c7d9145f 0x28d62e48a338ca2 0x2462372c6e50e15) (w 0x243a385c94f020a 0x204c3f94a3786de 0x28ee3df854a9473 0xf0c3a387bd0f19))) (q (q (w 0x7c41734a3d8452 0x29063288664947f 0x3e4521c2ad058d 0x291e2e48666948b) (w 0x1d22524c38f0041 0x199a3a4c2290dd2 0x11342394a4b8c9e 0x293e32b82e4949b)) (q (w 0xb82528c9ab08fd 0xccc1a54a5383e2 0x3f407f890894ab 0x13ec2394a27944e) (w 0x139c27c83d694af 0x296e509834a94b3 0x6160c381850a96 0x61e1d983e70769)))) (q (q (q (w 0x8252ec8130ea1 0x1d5249bc8e1126e 0xafc52fc7a30f92 0x1e82531c46314c3) (w 0x118c532c7d30ff2 0x282c2a64a678af6 0x16ce32d85b294d3 0x2072535c3430475)) (q (w 0x29be1a58a6d9446 0x1e8a534ca6908cd 0x1b1433147a38f92 0xd645244a718c96) (w 0x29ce32384949493 0x228a53ac5550d29 0x6b410d4a77832a 0x177c34c4a798356))) (q (q (w 0x29f640f87d894f7 0x19cc3524a7f8f9a 0x18e432382e69503 0x2a1632b82e69507) (w 0x118a543c4e907ad 0x1d1c1144a898c62 0x2a2e32586648e8f 0x2072546c4ed13f9)) (q (w 0x2a3e3518a2f945e 0x271a548c4f50d29 0x22740104a9394da 0x1974173489d912a) (w 0x2a5e0d681af152b 0x8254cc2a9058d 0x2a6e49f8131025a 0x20524e9ca5913a5)))))) (q (q (q (q (q (w 0xc8c4854a599012 0x193433382f1153b 0xda40848478953f 0x11441eb802109f2) (w 0x22044e9c9d3089e 0x13e45144a9f953e 0x2a8e04681529543 0x2a96212806b076d)) (q (w 0x2a9e17b82f110ad 0x1cd2554c68d0c91 0x3ec0ad4aab9026 0x1cdc4048768955b) (w 0x2ac61b7858c955f 0x199a559c44f07ad 0xc8c42b4ab585e2 0xe244e9884d156a))) (q (q (w 0x1a40d6864d06b2 0x213a55bc8690b4e 0x20243d54ab98a26 0x11fc55ec8231577) (w 0x2b0619e834a957f 0x19dc35c4ac3909e 0x2b1e40386dc958b 0x17e2564c00d0e86)) (q (w 0x2b2e2c4858d049e 0x17e4125824f043d 0x2b3e4048736959b 0x2b4e1028ad18fea) (w 0xf0c0068ac70f11 0x192435682e4958f 0xde45654ad58562 0x2b66403878895af)))) (q (q (q (w 0x11fa56dc2a90591 0x17bc2c44add8a22 0x2a1e27e8a8695bf 0x1a92570c1bb0af5) (w 0x14642a58ae393ea 0x1ba43734ae5867a 0x1ba615680ce8dcf 0x1f3c22f862d0aed)) (q (w 0x82573c6eb0f3a 0xb1c0838ae981ea 0x215c553884d0552 0x1922575c3250656) (w 0x1f243d74aed855e 0x2bbe3df85468f5f 0x1e9c23f4af1898e 0x2bc62218af10de6))) (q (q (w 0x217c4368ab906fa 0x2ae655b885d071a 0x1a92521c0f51485 0x1d945614af38cd6) (w 0x21bc23f87a70de6 0x2b0e14884430d8a 0x8ea57ac1bb0409 0x41c54c4af7855e)) (q (w 0x7cc561885495f3 0x2ae4362886f0a22 0x2adc42e838d10be 0x1bcc5774ab786fa) (w 0x2b0e23f8ab98f4e 0x1182577c6790c91 0x8ea57dc4c901d2 0x19e433d83d70bea))))) (q (q (q (q (w 0x17d654386990d2a 0x169c543c64d0cc1 0x151a55bcab715fb 0x2ae44db4aff9416) (w 0x2c0e148834a9603 0x26d233fc67f0475 0x1bbc38b49b5823e 0x2c16216854a8e2f)) (q (w 0x2052583c0e110f1 0x1b740064b098f3e 0x27ac56e4b0b8dbe 0x2c3e2218461161b) (w 0x1182555caab0f39 0x1e7415f8b118c62 0x17843454b138ea2 0x2c5e2f08576962b))) (q (q (w 0x1e743e7845f0c5a 0x2ae456e47cf8dd6 0x14445784b198a22 0x2c6e178891a95e3) (w 0x51258ec0710291 0xf8c3454b1f822e 0x2c8e15482c49643 0x1cf2174c2e90e6d)) (q (w 0x7bc11d47378dde 0x1cf619986a283df 0x8a2377c6ef0ead 0x74c5914ac99592) (w 0x2c9e1788ada964b 0x1632594c0e71625 0x2ca423381b306be 0x23aa594c0e70f3a)))) (q (q (q (w 0x1d0c1144b2b864a 0x2cb619986c28e87 0x2c263458b0908c1 0x203c23086290d15) (w 0x18c45844b2f8f36 0x189c2bb4b318c56 0x2cd63c483c29667 0x1f143fbc7f90fed)) (q (w 0x2ce62a68625166f 0x25ea59dc5070d85 0x1c3a59ec9790d8a 0x2cfe0a587511026) (w 0xafa5a0c29115e9 0x1bac3a8879d1512 0x2a264d687348ea3 0x225a5a1c03d058d))) (q (q (w 0x39c15f4b458a32 0x2c1e0738b06968f 0xd2a5a4c2f11645 0xbc44d04b4b8ed2) (w 0x2d3e2f8858a969b 0x16345a8c35f08c5 0x2d5631586a496a7 0x325abca090e1d)) (q (w 0x11825acc6d70daa 0x2d6e38786eb0f3a 0xb1a5aec1b31691 0xf45744b5f81a2) (w 0xaa41788b49058e 0xa4439a820495d3 0x110c230879d0dd6 0x2d7c574888f0992))))))) (q (q (q (q (q (q (w 0x7cc17882a91202 0x1a40f081ad06b2 0x2d765ae838d12be 0x1c4c5afc7f90e71) (w 0x270c0a5820316c3 0xf0c3c486df0dba 0xa441c483d707b2 0x14244cb86c30cfa)) (q (w 0x2b7408d85070a1e 0xdf41ac848308fe 0x262c2d581e10c9a 0x2d8e49c88e3131a) (w 0x5145b2c11f115d 0x1e9c379870d16cf 0x7cc16a890116c6 0x22ba5b1c0e70886))) (q (q (w 0x1e6c37987a7136e 0x25e42c6835f08c6 0xdf40f989010376 0x39c22185a90b4e) (w 0x2d7448c8b630366 0x2d7655b838d12be 0x1b5c3b98b4106cd 0x1bc08d800d0daa)) (q (w 0x52c0a2846300da 0x110c38687330f36 0x199a5b1c4c501ce 0x2d762d3864d16ba) (w 0x12125b4c4c90a8d 0x144c44c4b6b822e 0x2dbe3778b4696db 0x8406280bf15a9)))) (q (q (q (w 0xbc45a482c7007a 0x144c5804ad58552 0x19fe2ee867e9603 0x2cea5b8c1ad15a9) (w 0x2dc444c4b3b8cd6 0x16a4034864d06b2 0x2dc61be84c71602 0x246c574832b1121)) (q (w 0x1a40d6835916e2 0x11845ab814496e3 0xdf45788b7096e7 0x68c0d38b4696e3) (w 0x2dc61928b7096eb 0x2ba45bbc32b1101 0x242c03481ad06b2 0x2d7457e8b71064a))) (q (q (w 0x2552574cab7071a 0x39c5948b130376 0x151c0c488a09627 0x1d9c3e081450696) (w 0xa4458986eb0e1e 0x16a42d381f311e6 0x39c1be8b0f01ce 0x258458088b08dd7)) (q (w 0x1bae362837d0dd6 0x1bcc3d389b71161 0x24f40f9890316c6 0x1bac36281e111ce) (w 0x2dd45b14b0186fa 0x1e6c231834f0e9e 0x1d2587c44301ce 0x1b5c37a8b0f085a))))) (q (q (q (q (w 0xa41a7800d0daa 0x118c2a5811b0242 0x1efc0a2814b16ea 0x1bcc386874f0f36) (w 0x2c042888add0f4e 0x39c0f0837d0886 0x2ec2314b018dd6 0x1dcc38383670256)) (q (w 0x1cfc3a086d70db6 0xcec19e83210452 0x5145a0834b066e 0x1c3439987650f36) (w 0x1bc036829101ce 0x2c3e40487108177 0xd2c0a28b138ed2 0x228419e81191653))) (q (q (w 0x5140c2812a96bb 0x152c3e186ed0e22 0x14543018427081e 0x1b7c38387890786) (w 0x270c36c86dd0db6 0x2ec379879116ba 0x231c4ac80e700da 0x2ee1be82911242)) (q (w 0x1da41a5833d1141 0x2ec0a587110dda 0x25840f988f30522 0x1bac26284bb1602) (w 0x2ee36281e101ce 0xd2c0c2c33d1131 0x1bcc47587650522 0x110c56e87a703e6)))) (q (q (q (w 0x1b6e1be890b1236 0x2c0a375c0d10289 0x169c55a4711867a 0x193455b80bb0db6) (w 0x2ee574838d0d8a 0x2bea3c8c6770d75 0x2b723e1c4c915fe 0xc8c4404aff8886)) (q (w 0x2242580c95b0bea 0x26442fa8b5d8646 0xd6436d8b0115fe 0xb543c881ad06fa) (w 0x198c2d581f705e2 0x193457480bb0712 0x1b6e3d3838d0b4e 0x17d4580cafb1121))) (q (q (w 0x25844c8891b0886 0x7dc17882d50f22 0x193433181ad0c9a 0x110c25c8b1896c7) (w 0x175c2ee895b0d22 0x2d1c31586a096e3 0xd9c1e181bb0806 0x1b7c41187730f12)) (q (w 0x1b5436e86ed0dae 0x1eac2a584c50976 0x46c03789c308c6 0x110c57f85111632) (w 0x21cc43d888910ee 0x1b56583888110f2 0x13242a385111539 0x2c1c0a2814b0daa)))))) (q (q (q (q (q (w 0x7dc1788b710bea 0xdf41ac8b6303e6 0xe2433185ab035a 0x169c3268ae90176) (w 0x1d3c3868ab7071a 0x1b6c37987bf0f36 0x16ae191887e8177 0x227a2faca230f4d)) (q (w 0x227a36ac37d136e 0x1bcc3b2834b067a 0xe344a086d50f4e 0x25440f988f10522) (w 0x2adc05d8afd0d8a 0x256c1c48a9e8dab 0x169c03481ad06b2 0x1b6e288838d0daf))) (q (q (w 0x19e43468a1b07ad 0x10941db468d8c92 0x11e43df80330a96 0x1e9c25c83690de6) (w 0x2b7458c83d70042 0x1a34220844f08a2 0x1b761be835911fa 0x3440a58aa50a95)) (q (w 0x1efc38684f708f2 0x1bb6559868c8dbf 0x24542c48b4112e9 0x1ccc36f86ed0bae) (w 0x25d45a089148dbf 0x1b7c1b4836f0dda 0x177434646df8e66 0x1e9c56e84410c92)))) (q (q (q (w 0x1b5c36e86df0de6 0x199c168838d0712 0x19341be835903e6 0x169c03481e1035a) (w 0x2bf436a86db0b52 0x274c5ae468d956e 0x1a3448d89910712 0x1b1403481ad06b2)) (q (w 0x2ad2346c6d515fa 0x1a3436ac5a70c9a 0x1b5e1bc858c8d1b 0x253a36dcb130291) (w 0x242434686dd864a 0x52a05dc0bb0daa 0xd644e946df81c6 0x1c62376c069035a))) (q (q (w 0x27cc2a546f39016 0xc8c4474719890a 0x263405d83890dda 0x144448147898d1a) (w 0xac432447ab91e6 0xcac43c49c388a2 0x1b5448a86ed13a7 0x2ee19280bb0712)) (q (w 0x1b5405d87891231 0x284c2a640bb8d1a 0x1b56264888e8d1b 0x199a376c0810155) (w 0x169c05d878985ee 0x207c39940bb8c9a 0x288e55c84849427 0x124a54ec33d0d49))))) (q (q (q (q (w 0x12e43454a9f889a 0xc541898648954b 0xf0c4f787ba8627 0x25437643158a52) (w 0x1bb608b84828a53 0x2c523ddc2fd0ccd 0x28bc30f49ef9032 0xa0455bc6a11567)) (q (w 0xbdc3314ab98c0a 0x2c4e192896c95d3 0x265a5b1c2f10cc5 0x25bc3658b71864a) (w 0x11e25bccafd0176 0x177c30f4b7b86be 0x2de455a891a96fb 0x8125bcc64d0b4e))) (q (q (w 0x1c4c0a44b7f8e6e 0x82c39cc7390ff2 0x2e0e08f88a29703 0x2e1636486c51625) (w 0x2e1e05d8afd16f2 0x6b45c38ad51219 0x16a403483590c9a 0x2ec57e8b790d92)) (q (w 0x2b5622684748b53 0x2a7257ec81f0f99 0x18bc2bc4a9d8a4a 0x1d5c3e88b79857e) (w 0x206c40a87711012 0x2a3e547861e8eaf 0x120c5c3c62d0b31 0x2e2e2fe86a09713)))) (q (q (q (w 0x20725c6c43d075d 0x28bc3114afd95fa 0x208a5c8c6a1171f 0x28143954b939012) (w 0xa6a502c1eb0452 0x2e561368347045e 0x2e5e115822f068d 0x19342db856d0b61)) (q (w 0x44007813a9733 0x296652c87d09737 0x2d0e1548b431691 0x2e76229852b091d) (w 0x4dc5cfc4550929 0x4dc49b4ba18cba 0x1e9e50987a69747 0x27ae4d389eb08c1))) (q (q (w 0x50a5d2c11f113d 0x2d6c0a14ba78e2e 0x289651287d896b7 0xb125d4c5c30ccd) (w 0x2eae11782ab03ba 0xb9a5d6c8130fb5 0xb325d7c06700d2 0x106430b4bb18366)) (q (w 0x181c3048a3c9767 0x187c51885988c13 0x2ede2b685ae976b 0x1fd25dcc5bd0ccd) (w 0x1fd63ee861f1012 0xb945ddc27103f5 0x166a5dec6471506 0x1740ac47f58fea)))))))) (q (q (q (q (q (q (q (w 0xb945d78bba977f 0x2eee09a849505ce 0x15ac2fe85e10fe9 0x2f0e4d7861e9783) (w 0x159a5e2c6270b31 0x1f425e3c4f1086e 0x283c40e47d19012 0x283e5c987dc903b)) (q (w 0x1f7a5c8c66d1721 0x2eb43ce47df8ff2 0x2eec09a8a968f3b 0x14ac27185609727) (w 0x1f6650987d8975b 0x16d2509c0871559 0x22ba556c5fb06fa 0x2eee4af89970a4a))) (q (q (w 0x4d424a85a705cd 0x1f4e3fc87d29793 0x2f2e0ac803302a9 0x2f3632685b70ccd) (w 0x269a5e7c35f075d 0xd7c2bd4bd1957a 0xcc01a82cc97a7 0x2f5e2fd85ac97ab)) (q (w 0x16c25ecc5fd128d 0x41423a4bdb80be 0x2f7e32282c497bb 0x325f0c3f9013d) (w 0x14ac24846e78dce 0x2f96125858e97c7 0x29aa5f3c1f905cd 0x75c1644a6b868a)))) (q (q (q (w 0x2fae2fd86ba97d3 0x1aec5f6c27305c5 0x2fbe32b8677068a 0xaa44d0827105cd) (w 0x2fce53686a697e3 0x18d433d8bf10475 0x2fde2b5859a97eb 0xed25fcc65b1341)) (q (w 0x14c44ec4bfb8722 0x78419982e093b3 0x187a5ffc6a717fb 0x28e430f4c018bfa) (w 0x17ec36148119022 0x1dbe3b8876e9473 0x60a601ca6b1341 0x2af42404c058072))) (q (q (w 0x19b4603c525153a 0x300e32b8c029813 0x442605c0c50c91 0xb8a606c017001e) (w 0x283c3534c0f80ca 0x1f7640487dc9823 0x2f5a609c4ed08e5 0xdf45c64bd786fa)) (q (w 0x27ae22189ea971b 0x2a72391c7710e45 0xdf41d74c158cda 0xf0c56c8774982f) (w 0xcf45374ad986ce 0x18f42c74c19982a 0x18d43604c1b8d22 0x14944d246bf8d7e))))) (q (q (q (q (w 0xe412681dc8d83 0xee01d809c983b 0x1a0204ec1ab1839 0x176430946818bba) (w 0xe6e1ac839a8c27 0x15ba30ac5d90c29 0xd6c22c456f86ba 0xdee1ab837a88b3)) (q (w 0x185a0fdc1ad03f5 0x175c2fb46178bb2 0x17e62eb85f88bef 0x7620eec1ab03b9) (w 0x6ac0ef41d98356 0x76e0d581da83bf 0x19825a6c6511699 0x19445b14c1d8c9e))) (q (q (w 0x2ece2ec8bb296c7 0x7a22f6c5cf0bd9 0x6940f541e9834a 0xa9e0d382a683d7) (w 0xe0a1b3c34f06cd 0xd441c2438386a2 0x70e0d181c2870b 0x182a1b2c34f06c9)) (q (w 0x68c0e2460b8ba2 0x71e0d181c6838b 0x2d0a54dc8e91535 0x64c2944b4385e2) (w 0x307e3268bb88a53 0x2b32610c2f51469 0x8e45d54acd8bae 0x2ef631c8bbc9757)))) (q (q (q (w 0x18225e4c6591791 0x216c57546098ba2 0x272600d89c895d7 0x32371c6e30019) (w 0x1b8400646d98db2 0x15e3788056801b 0x2f2370c7010179 0x1cfc11440bd8e06)) (q (w 0x1c063a082288de3 0xa9a114c7450451 0x1d3415347038e96 0x1cfe3c283c2854f) (w 0xf0a3a0c7870785 0x1e341e147458f16 0xf0e3c783c28e97 0x18ca207c793081d))) (q (q (w 0x200c319474d9002 0x18ce40286328f0b 0x15a38fc81f0e3d 0x207c3704057903e) (w 0x1d36409874c8dc3 0x103a37ec7f90df9 0x20243c2440f8ff2 0x1c563e487148f0b)) (q (w 0x2f237fc7710dfd 0x202c3bd40bd8ee2 0x1bc640586f08ee3 0x1b6239fc80b0e7d) (w 0x203438046d9901a 0x1d0640687408e03 0x1c9a37cc8070df1 0x201c3964727900e)))))) (q (q (q (q (q (w 0x1dd640387748e5b 0x1c0a3bdc8070efd 0x1fac0064703900e 0x8a63f58228801b) (w 0x1dda3a2c7eb0e89 0x1ef43c047778f7a 0x1e063de87988eff 0x1b8a3c3c7bd0f6d)) (q (w 0x1ef43a546e38f7a 0x1cc63b187308e97 0x823aec7630eb9 0xd6c01043cd879a) (w 0xd5e1ab802086b7 0x823b1c8bd0041 0xd34010478b9266 0xd661ac8020869b))) (q (q (w 0x821aec35d0041 0xf4c01043c7878e 0x1e36477802087a7 0x823c7c92b0041) (w 0x24ec0104793923e 0x1ede49f80208f33 0x823dec9230041 0x216c01047c9925e)) (q (w 0x1fe649380208fd7 0x82400c9070041 0x21f40104803906e 0x7e00f83d68043) (w 0xf5a402c8c107ad 0x6c1eb4015802a 0xf5e46e88048037 0x1d8a2b7c1b10add)))) (q (q (q (w 0x236c3c547638342 0xd3645f834c8f17 0x1e321aec1b106b9 0x23443c7478d916a) (w 0x1e4e46287928f1f 0x1eda3ccc8e50f31 0x23243de47b791d2 0x1f2646a87c88f7b)) (q (w 0x1fe23f5c8530fd5 0x22e440047f9919a 0x200e41888029003 0x2baa010c8750041) (w 0x19745c9480590a6 0x202600789c8900f 0x15f2405c1bb16f1 0xdc41ad480d8376))) (q (q (w 0x13b4239847908a2 0xc8c192888e9027 0x6c00f8936903f 0x15e2418c989002a) (w 0x4b41ab4837935a 0x4b449b485b8262 0x196c2d8487d8262 0x2fda460c1f3117b)) (q (w 0x1a52468c5fd17fe 0x23be23988d58c7e 0x1904163490789da 0x248e5358a4e923f) (w 0x1d2a493c35f08e9 0x2442495c5230a3a 0x734164492f8bfa 0x24ee19289d29267))))) (q (q (q (q (w 0x24fe54181f106b5 0x1b824e4c45106ad 0x1e32370c2a502ba 0x20024e9c131025a) (w 0x1892575c131025a 0x10b41068ad195a2 0x15e25bcc29300e2 0x2ffe3a98b938fa6)) (q (w 0xb12611c4b90a8d 0x2eac1558c25807a 0x309e3b983649757 0xcec025856b1409) (w 0xd2c102820d0af2 0x20543b787370fa2 0x2740c14a059036 0x28143454c29859a))) (q (q (w 0x20443454a058cda 0x1af435f866b0bf6 0x15e4313868a9023 0x62a615c9ad137a) (w 0x22b405281630232 0x10ac1e186fb1616 0x1d2438087430a0e 0x12c40886250806)) (q (w 0x187c199825f00de 0x1fcc1a58205041a 0x30ac3b387210e6a 0x2de450289950caa) (w 0xca414885e111be 0x2964c38935063a 0x58e2238445158d 0xd2c30f82670e91)))) (q (q (q (w 0x19bc3b787f70786 0x29a20c5c7a50f42 0x119a223c4c901c2 0x1cdc10646fb96ae) (w 0x20462158b388e43 0xc1451e4a058bc6 0xd2c22281b704be 0x1da4230820d0416)) (q (w 0x1c4c5878a0916be 0x17da534c14b0e1e 0x1b40b14b57849e 0xb141fa8b56985b) (w 0x18d431d86930d2a 0x11840c587fe985f 0x29a4037806d02c6 0x17841488b2f1662))) (q (q (w 0x2cbe32786648317 0x2b260f281e71591 0x187a598c6770d79 0x2eac1634c318bf6) (w 0x142c5404c338556 0x109c21583c29503 0x30de07a8792986b 0x187261cc6410d2d)) (q (w 0x18fc24a4c3b8bc6 0x30fe06e814a987b 0x28ae2a68a2b0c49 0x1922286c50d0a8d) (w 0x15a436182eb0916 0x8142bc85fb03c2 0x19742f281b70c3e 0x188c34f854a8917))))))) (q (q (q (q (q (q (w 0x173c2e8861e9883 0x6940d182049887 0x311e38b87fc988b 0x31063e587fd1881) (w 0x1c26095800d0e11 0x82c07280d700a2 0x311438b814b0292 0x1bc6164c498e6e)) (q (w 0x1f942f64c2d88c2 0x27d42a347e58e96 0x12ec2858a811897 0x35c08e86e6989b) (w 0x52c0a48c4901ca 0x12ec22f4c498e2e 0x31462858546989f 0x7ac1024c538976))) (q (q (w 0x315e32a8b3098ab 0x143262cc4b914f5 0x4640a24c5b8976 0x317e3738c5d81ae) (w 0x28244ed89ab08c1 0x31862a387c10f7e 0x2c2a631c5351061 0x3124037806d18ba)) (q (w 0x1c5c62d8b35186a 0xb2a632c42b084e 0x1a52633c0d10366 0xcf44564c698cf6) (w 0x308c579869498d7 0x308e28c88ac95e7 0x1db44ed87c715e6 0x2654635834b0eca)))) (q (q (q (w 0x29a2579c5410da2 0x29a626480e1185a 0x187c2bc856b0c15 0x1d243f485e5036e) (w 0x30d43a087d70ffa 0x10ac2138c5b18ca 0xcc4114875a8fd3 0x26b43fb848b0eb7)) (q (w 0x1f2c3e087c50e6e 0xcd419c87e9185b 0x109c2158a69115a 0x261c46f8683056a) (w 0x1a6c154895d126a 0x1fa61998af30cee 0x1bc03680d70dcd 0x62438b8c49028a))) (q (q (w 0x316c2a587fd0786 0x1a0c5348c2d1456 0xce419a83330cee 0x15d408e8c548313) (w 0xcc40708447028a 0x1bc42ff872d0eb2 0x122c31286230e86 0x1c5c39b89ad0fee)) (q (w 0x152c3e587c10f8a 0x131450244478a2e 0xce422381888917 0xccc3f488ad066a) (w 0x261c46f8683056a 0x19dc154895d126a 0x8320c4c48b15e6 0x2b3c587814b18ce))))) (q (q (q (q (w 0x316c62f8c34888f 0x111c037806d115a 0x2c3c3fb87c71456 0xd2c3b4876b0eda) (w 0x24d44c388df0312 0x62657986770552 0x1f045158c651159 0x1e943d08a090fee)) (q (w 0x25dc57986770312 0x253446f8987126a 0x3600687048313 0x11ca223c4bf18a1) (w 0xe2c1d747058216 0x1fa627d87048eb3 0x26e2502c3f50d29 0x13dc50d4a69870e))) (q (q (w 0x3040868a4895e7 0x14d425b8473091e 0x29a4579883109ca 0x195433b844d11c2) (w 0x1dbc635834a985b 0x3156086847298a3 0x4e42a3835d0972 0x2e8424784950a0e)) (q (w 0x11344c4856f071a 0x4e449b4c5f8cba 0xe1c632cba1092a 0x192433c89e11062) (w 0x2bcc62887cb18be 0x2786154865d089a 0x152c3e5876f1581 0x27844ca4c5f8a32)))) (q (q (q (w 0x2574616818912ba 0x34c37141898312 0x30b62fe859893c3 0xe344c08c678ad6) (w 0x109c2a64c6d86fa 0x5400d87b698df 0x10cc0594c719322 0x31ce04a8083002a)) (q (w 0x1a9263ac42b0a99 0x4740a4433f867e 0x15e44674c7780da 0x62263cc1a30352) (w 0x2c5c49c41898522 0x31ee1a783551252 0x30d263ec4c70a99 0x1534337830b0e92))) (q (q (w 0x131c6154c7f8d16 0x99c63f4c818bc2 0x17840db861f0696 0x131c62189bd1902) (w 0x320e2ea868a98ff 0x15da642c6550d85 0x24dc2b580f9124e 0x277c1c6838f1302)) (q (w 0x1ac0a04927889a 0xda423a83af01a2 0x125429a81171062 0x265432a8a69091e) (w 0x1ff43b58c7e990f 0x312439a8b5f0f96 0x1b9c03681e30416 0x62c0de874901ae)))))) (q (q (q (q (q (w 0x30d436980a50652 0x1a2c313866f0616 0x24d44c388df0a82 0x257459c84270916) (w 0x2652052c9930bc2 0xd2c199869f0d7e 0x151c2fd85070da6 0x1dbc3fb87c70c3e)) (q (w 0x29440d88171032 0x2964c985e10a82 0x29a427384f91061 0xc2e085844d08e6) (w 0x189c30081e50fe9 0x3126195888c8d3f 0x1a2c33689950616 0xc2e4a685e112ba))) (q (q (w 0x31925d1c1391745 0x321c2fe89810cb2 0x249c312861f084a 0x205c38b87d10fee) (w 0x277c185881b102a 0x2574052894d089a 0x6244c989770bc2 0x113438240a58522)) (q (w 0x133c4a6888d0617 0x264c05284b9098e 0x117a052c18912ba 0xb2a0c4c353069e) (w 0x1cfc3ca47058552 0x19641c6848e924f 0xd94373877898cb 0x15e263fc34f005a)))) (q (q (q (w 0x1c0c3a14c878ba6 0x173c641430d861a 0x17ac1b08ae68e07 0xf6c599868a9907) (w 0x340764b338bd6 0x3b6029859c801b 0x97612e825717ed 0x322603780e50295)) (q (w 0x1184233836102c5 0x15c3864c8b8312 0x3236205859880af 0x1440764c8f880e) (w 0x32461ed836481db 0x15f2649c56b0aed 0x136a64ac3e107ca 0x2c2c3da80d701a6))) (q (q (w 0x1a5264bcb350e8a 0x1a8264cc2cb0c82 0x1a9264dc5d50ba2 0x64264ec3370cea) (w 0x15da12dc25904b6 0xe342d64c9f87ca 0x328e2ef86909943 0x100c3504ca58cee)) (q (w 0x321a653c5150a96 0x1041ab4c878b9e 0x7c00d878e9953 0x1bc1064cab802a) (w 0x113450b4cad837a 0x32c638a8144995f 0x52c5b0cb610419 0x32d619986a49967))))) (q (q (q (q (w 0x1242654c1ab1951 0xf7c5734cb78a0e 0xce41a54cb987b6 0x32f633a86a29977) (w 0x229265fc01f06b1 0xf7c4d44cc1867a 0x1dec59a49a987b6 0x9f414387469987)) (q (w 0x5400d87bc998b 0x1a92663c95b003e 0xd02664c76513b6 0x2abc1054ccb8ec2) (w 0x2e8c2494ccd8696 0x4e424a4ccf8cba 0x28f2668c65d071e 0x276c3534cd3993a))) (q (q (w 0x2fce5f9834a99ab 0x335e27e84e91061 0x1a5a66cc7171911 0x19e44184cdb8cf6) (w 0x1a2c52c857699bb 0x31922f5c5eb07b6 0x17ec3504c65889a 0x33861be849099bf)) (q (w 0xb8a625cc4b1349 0x6b41198239068e 0x2eae5d5834699c7 0x33965a68bf11532) (w 0xbc45918b4303b9 0x31746448b0a99cf 0x2e5c6734c7798ee 0x1454285874a99d3)))) (q (q (q (w 0x14542858b3499d7 0x13240708c6099db 0x11162228c4e99df 0x313e4c8801f18e1) (w 0x1a9a638ccd50f7d 0x287266ac9db0bf6 0x34454c4cf18d8a 0x33d62f0862499e7)) (q (w 0x318267bc4c70a8d 0x133c2a34cf9898e 0x6bc0d582c499f7 0x33fe4ce854a99fb) (w 0x131c3e74d018296 0x42c08680208f9f 0xe1c1c78cbe9a07 0x341661a854c997f))) (q (q (w 0x1522683c0f906b1 0x342e3128d09966e 0x277a686c2f10149 0xdb41db49df889a) (w 0x19bc3454d0f8872 0x344e1c684909a23 0xeca68ac07b0769 0x340a0c3c18706f6)) (q (w 0x139c1eb4d0381f2 0x2d2a68bc02106b2 0x20c6874b4b961e 0x15be2ed856e9a1f) (w 0x34661da80370759 0x2ce268dc37b0759 0x1aac3244d1d898e 0x2e84247835d1a3f))))))))) (q (q (q (q (q (q (q (q (w 0x348e07c84749a43 0xd6a68fcd1f091d 0x349609c8b4319fa 0x349e24886b51699) (w 0xaa468f8ba11a49 0x193c33385bd0ade 0x347e68680a51a4e 0x6b4692cb4306b1)) (q (w 0x1ab424982e3026e 0xaa432786490d56 0x123454b8bbc8d57 0x12342b786aa891b) (w 0x16f468f838f03fa 0x2943278d0d0cce 0x14f45a183cc8d57 0x334424786490962))) (q (q (w 0x347e5d082a90c9e 0x1182693cb4306b5 0x34a62a38a0b9416 0x15bc5d08d271a3d) (w 0x338c33385410b7a 0x193c67281390552 0x4dc6924d1f83fa 0x338c67281391a3e)) (q (w 0x1aac32782a903fa 0xb1a355c0a51a1a 0x348c1ac4c25984a 0x277c226838f073e) (w 0x193c178866493bf 0x343613b861499c7 0x33c262bcc57158a 0x1aac6714a05940a)))) (q (q (q (w 0x17dc67846ab814a 0xdb421c83ae99c7 0x2a4c1a54d1f8106 0x12b43404a938cda) (w 0x2fdc0ff861e9a4b 0x1242693c7f70af2 0xd6a695c38f0272 0x27d43504d2d88aa)) (q (w 0xdec1d74d2f8a8e 0x34ce33686a09a63 0x28ca69ac10b058d 0x109c0c54d3785e2) (w 0x2504263848b1672 0xca416380d10216 0xcac2b58881063a 0x16f44ab82910bc2))) (q (q (w 0x256449088c71a6e 0x25544af82f10552 0x1ef20c5c0a50d56 0x2e5c05f82e300ca) (w 0xbc4154865119ca 0x1b146738b43058e 0xbc415481fd16c6 0x122e355818b014a)) (q (w 0x339c349824f1691 0x2fca69cc6c50cee 0x34f628c8d3b867a 0x35062fe8d3f9142) (w 0x16f44ab8d438522 0x7f40528d3912c2 0x2960c5848b0d56 0x185a0c5c9f51349))))) (q (q (q (q (w 0x277c247448b882a 0xa0c65d46ab889a 0x97612e834a8507 0xe0a4efcc8f0a95) (w 0xffc2cc49f580aa 0x277e4ef8c8f8806 0x123a6a2c5170a95 0x3942334d478a6a)) (q (w 0x16a42d74d4986c6 0x352e325869b0b5a 0x15926a6c36f03b9 0x1d344104d4f8862) (w 0x17f43368ab69aa3 0x355636586649aa7 0x2a2a6abc08d02b5 0x19b45474a8b8d92))) (q (q (w 0x1f43c64a8f8bc2 0x5540ac80ef1ab3 0x2e824e9ca1313a6 0x195c3c84d5b871a) (w 0x15462a88a749abb 0x11e253ac6511aa9 0x209c3534d5f89da 0x2f9e32d8be69ac3)) (q (w 0x2f6a6b1c7f70c45 0x1740ab4bdb80ba 0x18a42404d6585ce 0x35a627d88769acf) (w 0x27ce2a389f30901 0x124a6b5c44d19a1 0x2a0c24a4d6d826a 0x64c4194d6f826a)))) (q (q (q (w 0x17c3c649d393a6 0x10642d286149ae3 0x35d621686249ae7 0x27ca6bbc07d06b5) (w 0x10b459c4d798a26 0x17f43534d7b852a 0x35fe19e85191afb 0x36063118b370a99)) (q (w 0x360e0aa805b02b5 0xd9a6a6c3711a99 0x1a5a6c2cb590ee6 0x19d451e4d878be2) (w 0x1a9c35284090c0a 0x36264dd89db08fe 0x1e326c5c64d0cc5 0x16ba6c6c0ef01f6))) (q (q (w 0x358205dc5ad0176 0x144c2a54d618f5e 0x36464dd84809b1f 0x364e2db856d0b11) (w 0x12525f6c27717d9 0x353423c4d95889a 0x43407c878c9a9b 0x19446078b4c9b2f)) (q (w 0x18a46c84c0f8552 0x36462a58ae50f7e 0x2ea571cae30a8d 0x366632685b70ada) (w 0x16626cdc6030d41 0x367e2428d9d940e 0x140258bc56b162d 0xe341d64501878a)))))) (q (q (q (q (q (w 0x2e2c517861c9b43 0x11342384da38bfa 0x369e3258b309b4b 0x2e226d4c36f08e1) (w 0x1a625c4c9bb14fa 0x4e46ca4dab89da 0x36be2b585789b5b 0x12f4284844913e5)) (q (w 0x127425284609b63 0x36ce2b68648894b 0x11ca658ccb10ea9 0x5126dac471007e) (w 0x38426486fb8df6 0x36e626381889b6f 0xb3416382ad1951 0x36f62fd8d989b77))) (q (q (w 0x6225b4c51116d1 0xdc423c418989aa 0xe242d64dbf8212 0x157a6e0c6530c1a) (w 0x26c0c14dc3884a 0x14bc218855e9b8b 0x372632c8ca09b8f 0x372e00f80150699)) (q (w 0x12526e6c373075d 0xd3c5704dcf8cb2 0x93c0ec4dd186aa 0x375604881569ba7) (w 0x11da50bc659142d 0xdbc23a4dd78b0e 0x376e1c683b29bb3 0x346a6eec4fb0d2d)))) (q (q (q (w 0x19dc5484d1b9a32 0x378617f8a469bbf 0x1f4c6e885c31251 0xd3c1a9845f0f42) (w 0x2dfe5bf87d69bc7 0x3ec0c1803102a5 0x379630d86a68063 0x1efc413834b0a96)) (q (w 0x1ec44dd87af0ede 0x15926f3caff0a22 0x105c24a4de9886a 0x193c2494deb8926) (w 0x37be17e82c69bdb 0x124c24a84170a79 0x369e3628da69be3 0x8326f9c5bd150d))) (q (q (w 0xfbc23a4df58e6a 0x1f4c2bd4df788e6 0x14dc6f64df98ea6 0x37f6147834a9bf7) (w 0x11e2543c5b7150d 0x192c3304dff89d6 0xafa701c6c91c03 0x19c2494e058dde)) (q (w 0x12cc0b64e07891e 0x38261f885f68967 0x381a1cac3950921 0x1252705c64f089a) (w 0xc944824e0d80ca 0x38462de86609c1f 0xd3c1a980e708c5 0x3856283855c9c27))))) (q (q (q (q (w 0x343635c8d0d0d79 0x191c1634e178c96 0x386e0828bdd1c33 0x295a70ec44d15e5) (w 0x38862268e1f81fe 0x84e16382130595 0x388e31a863f1c0d 0x11e2712c4370abd)) (q (w 0x38a60828e2786de 0x3c41568455019d 0x11442394e2b825e 0x24c400d8dca9c5b) (w 0xe5609983949b97 0x3762717c2510bf1 0x15b42c64e3188a2 0x14ac2978dca9c67))) (q (q (w 0x38de04383ae9c6b 0xd3271cc7df18cd 0xa443114e3b81e6 0x38fe3fb86209c7b) (w 0x1a9a720c455142d 0x40c71d4e4393ee 0x391607f8a4c9c77 0xeb2723c0990165)) (q (w 0xe241da4e4986de 0x393620983ae9c97 0x2932727c5130a8d 0xdbc6d24e51820a) (w 0x394e19982ea9b4b 0x38d472ac4530925 0x374c2c44e359b96 0x395e3218dd38b1a)))) (q (q (q (w 0x241272cc2f71269 0x7cc10d4e5b8646 0x397e0798e309cbb 0x4c4730c07d02b1) (w 0x396451989349cc7 0x35960988d649ccb 0x2fca733c19502a9 0x3992734c2910bfa)) (q (w 0x832732c9350b86 0x1b143324e6b857a 0x31ec5328db89cdb 0x38e43d64a659272) (w 0x24f42de8add125a 0xd445328e6d0cce 0x2996328892906a6 0x45c44d8513090d))) (q (q (w 0x36e61a9835105ce 0x7846dc82a91c1d 0x24b44dd8a7d0b3a 0x24e463d85bd0f9a) (w 0x19441aa83511cda 0x386c6e889049b73 0x1f6c6f089ad11da 0x24f4494835118ce)) (q (w 0x247432886671b72 0x24b26dcce6514ca 0x199c6dc8e1b8b7a 0x328a6dcc9350ca2) (w 0x36e2651c5770972 0x132443d4db99cb2 0x23b40ab8de301f6 0x1a42e4834d074e))))))) (q (q (q (q (q (q (w 0xac44828667092a 0xb841728b4d0c8e 0x14f26f1c1350cba 0xe3c1d786b50826) (w 0x7ec229807d1a56 0xb6c2de8de1100e 0x1974333866504e2 0x24d448e8de30a82)) (q (w 0xb6e6dc89211cb2 0x23b46e88a7f18cd 0x24f42de8de1125a 0x199433389050d6a) (w 0xb9c54182a90926 0xd4448e8de305b6 0x24a472c81350cba 0x36e449089351cca))) (q (q (w 0x11d46b58e3a85b7 0xb6c6dc8921089a 0x21ec07e8a9885b7 0x24e4192832b120a) (w 0xbdc16d892514ea 0x5540ca887a85b7 0x36e60348e3a94ff 0x24d271cc4ed08e1)) (q (w 0x7cc17342db85b6 0x399608282c89c77 0x39be01b803f02ad 0x197402e805f1add) (w 0x38d632e8e349ce3 0x1e22739c3c90a79 0x39d63288ba1073e 0xb6a73bc6510f11)))) (q (q (q (w 0x167470d4e7986de 0x386e1aa835103c2 0xd4c1a8851308fd 0x1ad424989209cf7) (w 0x2a2c492889b1cf6 0xa843ff866d127a 0x386c54182e105ce 0x31ec3e689bb14fa)) (q (w 0x24d432886670cca 0x39e4341835506a6 0x226c1778e0e9137 0x383e32e8a9e9137) (w 0x372a73cc5070abd 0x11cc6fb841709ca 0x19742268493092a 0x386a6e5c89b1272))) (q (q (w 0xd4456e87ad0fbe 0xbdc328866706a6 0x12546dc8dca9c37 0x249470d8921089a) (w 0x1944736893d14ea 0x24d417b889b1272 0xaa472d887a9b73 0x36e454182e71c3e)) (q (w 0x24e449a865105ee 0xdc442d489b9136 0x226e16d88bf1136 0x19941e286b50a79) (w 0x34ac2e1845306f6 0x378c1a68a4b19a2 0x226c48e89251cea 0xb6c09a8e6f0ca2))))) (q (q (q (q (w 0x6240688a7e869b 0x31ec3ea87a308c6 0x125c49c8e3506d6 0xd4c09a834d14ea) (w 0x226c48e82db069e 0x24f4364855c8313 0x29f423f8c670a0e 0xfbc1f387cd1376)) (q (w 0xd44494837b18f6 0xd3644d82db06a6 0x1f3473789bb0dd9 0x29d45d48c7b069a) (w 0x194416d835306a2 0x247216dc1891242 0x624490889b14ca 0x1e220c4c2db124a))) (q (q (w 0x24b216dc6510b86 0x194416d81891772 0xd3625c86968313 0x5620c4c1891269) (w 0xd44616437b8122 0x1cb40f543e786aa 0x62672c81888ddb 0x2b6a126c24d03b1)) (q (w 0xeba3c4c2ed039e 0x7c3c9489b8106 0x29964a5801b002a 0x29fe07881010f25) (w 0x124424983991a59 0xaac1624adb8cb2 0xdfc57f4bb9839e 0x34b632d82e2985b)))) (q (q (q (w 0x32ba6dcc6530b59 0x196c5764caf8cb2 0x131c33689be95db 0x378e02081d89b97) (w 0x230270dc2f513d1 0x42c1644e358ada 0x34ba72cc2a905e2 0x8ea72dc4c70cda)) (q (w 0x3ac3734e6f99b6 0x7c3f54e7581b6 0x39ee43480150036 0x39f621884370035) (w 0x8526aeca6b1ab9 0x351a73fc03d0066 0xb1a6a3c65508a6 0x4d42484e818202))) (q (q (w 0x38d62dd8e349d07 0x185250dc4eb1435 0xe1213cc2790842 0x144c449442187fe) (w 0x3a1e19288b69d0b 0x3a2614a8a5b1609 0x3112745c32b10e5 0x3a36148834b155e)) (q (w 0xcf46f08e8f9166 0x238a748c6c511ce 0x224c3288e91064a 0x37be1548dee9d23) (w 0x3a460688e91116e 0x1a92749c4b913d5 0x224a3c2c7851046 0xa446224e95823e)))))) (q (q (q (q (q (w 0x18a454e88929d2f 0x3a664dd89db0902 0x2d0c16380bf0ec5 0xbc41548b4d181e) (w 0x5c60b881669d37 0x1c743918893031a 0x100c24087450f62 0x2435389ab1502)) (q (w 0xccc46b88bb044a 0x151c2a583dd1d36 0x3a662888e990f7e 0x128c3a2871d02e1) (w 0x152c2a383dd080a 0x235c45d82250012 0x1c8c3e38191031a 0x2628c8829104e))) (q (q (w 0x8720b8ce7f1345 0x3a62112c05b0b92 0x198c36588cb0012 0x2617886510b92) (w 0x8943b18137118e 0x3a3c08b82f102e2 0x9b41a2889311ce 0xbc43288bf104e2)) (q (w 0x2461941718666 0x224c08b8333068e 0x2fc3b18139118e 0x2d0c17882a9058e) (w 0x34e2004c69b02e2 0x23641628a6b0392 0x89617882a90342 0x1d8c2b783111815)))) (q (q (q (w 0x7240f881f30476 0x194415488d90342 0x241738bab0e3b 0x2d0c162865111ce) (w 0xbc41548171058e 0x73c7474009844a 0xaa419982c50012 0x2d0c3b1400985e2)) (q (w 0x245a68c0f017e 0xbc415482c705e2 0x5c654588ca8013 0x1c3c5048461098e) (w 0x110c60488e7028a 0x1d8c09c8893118e 0xbc408581071186 0x34408b800911c6))) (q (q (w 0x244718e8b017e 0x89617882a9058e 0x2b238ec1cf0e39 0x3a325d5c0b102f2) (w 0xb9c38e88b30666 0xaa41638b43058a 0x2d34178865117e2 0xbc45204225844a)) (q (w 0x2ebc49f848c8e3b 0x12442498adb01e2 0x2d3435a82c71d02 0x194415481a1026a) (w 0x1c74112885105e2 0x112433787fe8343 0x10b403986f70e82 0x1fcc10386250856))))) (q (q (q (q (w 0x1f344d685ff0e6e 0xa4463c87f50fae 0x233c45988d30bc2 0x231c16d8de10b7a) (w 0x69c0d286670342 0x6a40d180050002 0xbc432888d71176 0x894428800911c6)) (q (w 0x224a000c2f102e2 0x166c3ef8825182a 0x160d481a50bfa 0x17846228a8918f1) (w 0x16dc45988cf0522 0x1cf45a641718b7e 0x231c3ef8135104a 0x234c2fe80050b36))) (q (q (w 0x6a40d287bb02e2 0x19b411288510ca2 0x24471800111ce 0x31e452c868a8003) (w 0x1252002c8cf0bc2 0x2f244034009826a 0x686086893282e3 0x2a62112c139147d)) (q (w 0x14c4741448d85da 0x1cf619e88928def 0x224e17681011345 0x26aa499c2ed1645) (w 0x446f49a393b6 0x28fe0fb8bb68003 0x239a520c5df0af1 0x14646304a598cda)))) (q (q (q (w 0x286650c8480976f 0xb225e4c0710295 0x7c3b14c0b8c8e 0x2d3a3b1c0150036) (w 0x2d7c74b4c1583a6 0x39fe2268dd898f3 0x152a745c6431561 0x15b46504e8d884a)) (q (w 0x3046608859a9943 0x2e2a747c2fd165d 0xa441014e978a0e 0x20de41b87349d33) (w 0x3a6e33685111715 0x1a845c58dbd11a5 0x19b428886a091a7 0x275e26389d69b7b))) (q (q (w 0x1d8a743c0011d0d 0x1d8e46c84f909ce 0xeda46cc36f08ed 0xfac2c44e9d87d6) (w 0x3a8617b86649d3f 0xbd43334ea38ca2 0x17da753c6511d4b 0x542754c3f904a2)) (q (w 0x131463a4eab8122 0xbd42e486629d5b 0x39c74a81449d5f 0x22dc5ba87550e2a) (w 0x214274ac8510002 0x1cd452e8b751d42 0x386c4598291188a 0x237c00088b70ca2)))))))) (q (q (q (q (q (q (q (w 0xafc74888509d63 0x22dc0d181a716ea 0x2d7c6224e918002 0x3ace1488e910ea6) (w 0x3a5475ac6511bc1 0x237c7588eb31166 0x3ac617b8a749d2b 0x1b2c759c6510cc1)) (q (w 0x11da75bce8711c6 0x21cc27d8ddd0c7e 0xd7c2ef832301a2 0x69c2bd8579057e) (w 0x445b81a90346 0x1f044d687cb0dde 0x22cc09f8e989d73 0x18a475382bf0902))) (q (q (w 0x1bbc4dd89db11a6 0x6943e587bf0e6e 0x445b81a3034e 0x3acc36288e70a22) (w 0x3adc4658e8711c6 0x15ec0688b7a9d33 0x1cd452e89ad057e 0x3ae42a384b91682)) (q (w 0x6a40d181a7034a 0x187a0d4c001116e 0xf74339869d0fca 0x151c469834b084e) (w 0x276c3b587fd0a96 0x1ccc5af87371d32 0xa440d48c45119e 0x22ec1118ea71166)))) (q (q (q (w 0x144474a88c311ae 0x238c75986c511ce 0x88e75b88cb1d0e 0x88e1118e7710a1) (w 0x88a34eca150e69 0x3a140d448bb8b86 0x3a544618e8711c6 0x1a720d4c8bb119e)) (q (w 0x6944838b4101a2 0x22dc46781a3034e 0x6a446586cb0002 0x230c74388e31176) (w 0x172411141a59d2a 0x6a40d288b28353 0x6a60488152834b 0x136a111c4130acd))) (q (q (w 0x18a456e469d87ba 0x28fa45dcca707fe 0x69446f48cb8cb6 0x12145568a18834b) (w 0x234e12585f6919f 0x1246bca5f08c1 0x238c2e18a6914b2 0x21cc25c84fb0ec6)) (q (w 0x22dc06880df08e6 0x694463844d0002 0x68c0d38c1d057e 0x445b81a5118e) (w 0x239c39e834a800b 0x2d7c3b580050d8a 0x3a1c4718291188a 0x68e63c8752800b))))) (q (q (q (q (w 0x3a9c4594005800a 0x22cc2e48005034f 0xc8c45b4005800a 0x113470f88730002) (w 0x1442881a5118e 0x1474388e2800b 0x6960d181a6800b 0x6920d3c2f50cc5)) (q (w 0x68e0d188b30b92 0x68c0028e911185 0x45ba88b6834b 0x60d180051186) (w 0x442881a51d45 0x160978e408003 0x237a0d1ca0f1715 0x62442c40018002))) (q (q (w 0x6961fc8e2e8313 0x37b2331c2f1181d 0x384c0c4473d889a 0x21460828a7e8ec7) (w 0x2ea42cc64b1cd9 0x11346fd40bb8c9a 0x22ce3268db290e7 0x89245bc65d1b59)) (q (w 0x36437042258cba 0x1b862688c8281b3 0x2812461c65d1add 0x173c3f248c78cee) (w 0x17ae1ee85ea8fcb 0x315a34fc2810d3d 0x14446c848df8caa 0x239e1788ce491c7)))) (q (q (q (w 0xa7a502c6571a41 0x45214ec29d0456 0x14fa089c1130022 0x231a08ac53b079e) (w 0xf7465c429f8d8a 0x14fe1ee8b328a77 0x239a463c4d11351 0xfc0c348e78ca2)) (q (w 0x23c42349a98766 0x1fc49b4a1591fe 0x2fc5cf4a3f91fe 0x125454b893e94b3) (w 0xf0a49fcba10cba 0x2b8252fc4bb098a 0x3744f04a7f8ad6 0x18fc6eb49e18002))) (q (q (w 0x13ec34a86991932 0x382423b4a978216 0x326434c863f049e 0x2b8627d810b0d2a) (w 0xafa599cea90305 0x1b41044b758382 0x46c24b9f83ce 0x31163638ac4981f)) (q (w 0x19220d3c651034d 0xfc434c4c578ade 0x199431d82c698f3 0x159a64cc2fd020a) (w 0x37e415f4cb9887a 0x27364e689a699cb 0x18143a34d21828a 0xa9415186a10dc6)))))) (q (q (q (q (q (w 0x17942ba82bf0c56 0x9bc2454d6f8002 0x122e4ba8caa84df 0x32ae33b86570c91) (w 0x12026c2c04b03d1 0xdfc5634d918236 0x44d3847f0236 0x36b62f18576958f)) (q (w 0x11cc683c10d1a0d 0x195422984989b67 0x1344590845e9baf 0x182a590c9bd1412) (w 0x144c4b04ded84c6 0x14444584df98a32 0x19226fccdf91142 0x1582357c6af0d52))) (q (q (w 0x1b1456242238446 0x37ee27a8696958b 0x158a6cdc6291b35 0x202a2b1c4310a66) (w 0x38be3778e13935a 0x1242720c9f71715 0x1242736c06500d2 0x1a9a742c05b00be)) (q (w 0x179451e4b8f971e 0x42bd857907c6 0x19641c68b9c9d0f 0x226e1b8889a9d23) (w 0x34c6007807b1a61 0x3a56339851b0d41 0x3a6608f851d0901 0x28f275bc7830709)))) (q (q (q (w 0x3ae6000851b0a42 0x3aee21d84350029 0x52275ec64308ed 0xf742a34ebf823e) (w 0x43044ec18a96 0x2b260008ac88c13 0x1b625acc00116b1 0x40b146d98002)) (q (w 0x1b9e00086e682c7 0x1b8a585c0011615 0x43a346e38002 0x1d2600087488e8f) (w 0x1bc23a1c0010e85 0x438046f18002 0x8a600082288e03 0x1c22645c0011915))) (q (q (w 0x466947098002 0x28f60008a3c99a7 0x3312186c0010619 0x43ad4cc58002) (w 0x31de0008c768eb7 0x3264bc001192d 0x463f400d8002 0x36260008d8898ff)) (q (w 0x1e32000c0011ce9 0x17147534e7581ee 0x3bc07d89369d87 0x3b1e3a287b49d8b) (w 0x13c0c7469d8d3a 0x16e4650404f831a 0x3b2637187469943 0x2e605b80b90319))))) (q (q (q (q (w 0x307a765c1250901 0x16ec2d74ecd85ee 0x16ca767c56d03e6 0x32bc1c68ed185b2) (w 0x25540dd88f29da7 0x16f47698c1e9dab 0x19040f682e69da7 0x3b5e34b8e6f0c6a)) (q (w 0x19ec17381ed0475 0x304276cc6350c82 0x1bd276dc56b0bfa 0x1d603a86f596b2) (w 0x3b763a1872d03d1 0x318276fc64b1589 0x12ec6944ee18a22 0x14443534ee38a12))) (q (q (w 0x192c32689849dcb 0x5400d87f89dcf 0xf0a774c969003e 0x4dc2494eeb8dce) (w 0x31e2776c4550cba 0x6ec15f4c7987de 0x3bc61f483ae9ddf 0xda46fb8db50066)) (q (w 0x3bd632086909de7 0x16ba77bc0df10fd 0x3be6322863b0b82 0x7ba77dc2510305) (w 0xbbc5f841ef835a 0x383e09a8e0e9dfb 0x3482093c6d9024d 0x142459a46d9823e)))) (q (q (q (w 0x7b457b4eff8a1e 0x194417082e515ef 0x2bdc4914f0185ea 0xbbc5f44af785c2) (w 0x29ac3614be98202 0x38ee32d8e3a9e07 0x3c161b8810308f1 0x682783c033075d)) (q (w 0x177434941a185da 0x196c7674f098bae 0x3c360dd820c9e17 0x3c3e2d780690b59) (w 0x3c4659a877b0709 0x56a789cf091319 0x271a78ac159017e 0xaa43244f178cda))) (q (q (w 0x3c6e2fe8a8e9e33 0x2ea2493c927085d 0x33842cf4f1d8c9e 0x17a62f48a3c8b3f) (w 0x15e2670c1fb05c5 0xaa46704b7f96fe 0x354a670c6510cc6 0x40c0ad4f1f8a22)) (q (w 0x3c8e05289149e43 0x2daa75bc6e71d6d 0x16d45b5c2eb06fa 0x37744454f258cb6) (w 0x378c2c44f27931a 0x175c1188de38b16 0x3ec0a84f298bb6 0x2efe0328bbe82a3))))))) (q (q (q (q (q (q (w 0x1922795c33d1155 0x4d40ac4f2d8882 0xfc06083589e5f 0x3ec07783589e63) (w 0x3c4a799c19302a6 0x113471c4f13864a 0x3cde2268db49e6b 0x2a0c2494f3989da)) (q (w 0x26ec4ed8a509e77 0xc8c1928f2694a3 0x1d22793c5d70bba 0x297c79ec3190642) (w 0x3d0604683b49e7f 0x3d0e15182a51591 0x1ca7a2c3291479 0x7f414d46f58dea))) (q (q (w 0x19bc260868a9e8f 0x8127a5cc911e93 0x1a47064f4d9592 0x3d3e3008a3c9c1b) (w 0x3d4657a87d917ed 0x2d8e5b18f131229 0x2452789c25f1479 0x3c9e51982f11e4e)) (q (w 0x34bc3e5862b16dd 0x178c59c4b6f8a8e 0x2dbc2858ceb186a 0x1a5c3a387490972) (w 0x6ec18c832103ca 0x3ca414889751ea2 0xbc417a891511fa 0x21a45198f271296)))) (q (q (q (w 0x2ec4bf85fd1cee 0x1b2c36289691322 0x175c2e685d90bba 0x17665b189310bb6) (w 0x263469b83251229 0x1f4469345d98bb2 0x203c40a881714fa 0x391444545db8ad6)) (q (w 0x12e426384cf1296 0x12440348bbc9297 0x271a519cf3b0926 0x1fc4412861f0692) (w 0x17f42f08a7d0fbe 0x3cac3534b638cda 0x14644554d2793b6 0x17642e488fc9157))) (q (q (w 0xf4429c8e1691fb 0x17642de854107aa 0x3c7c4c843d18bba 0x3c244c685e107a2) (w 0x16f44bf88fd0522 0x256c2ec85c312ea 0x34de2838d0a87a3 0x339e1928ce71229)) (q (w 0x263447e81fd0462 0x17642e183d10d8a 0x28f40db8c2a9e3f 0x19c4337869f0f82) (w 0x26fc2a3842b084e 0x178449885cd1a16 0x27cc08b88d08b9b 0x1efc3148a7d13b6))))) (q (q (q (q (w 0x14442fe85471a5e 0x3c7c4c886cf069a 0x175c2ee895b07a2 0x25d42de897f0a82) (w 0x3c8a1e8c5d90b86 0x13fc6144671864a 0x222c35580fd0326 0x2114192832b122a)) (q (w 0x173459c8507085a 0x178433888691296 0xf2c46e86c5131a 0x23f414881fd07aa) (w 0x25d42de897f0a82 0x193c23d85d90b86 0x24521e5c3d1165e 0xd342a343d599c2))) (q (q (w 0x175c2ee8d270f7e 0x17f42a08b2f0d9e 0x16f44bf83cb1322 0x264445583d10bb2) (w 0x178c51e434d8796 0x2a2c4b443cb8bca 0x339c4c643d1869a 0xd3453a89688b9b)) (q (w 0xc9419983d48baf 0x25fc2eb898d1e36 0x23f414881fd046e 0x173211bc3d11322) (w 0x8c411b864d1aaa 0x23f40fe834d12d2 0x8c62ec85c312ea 0x319a11bcabf1715)))) (q (q (q (w 0xbc448a434d96c6 0x197c78443d1864a 0x8c21eac5d90462 0x8c61ea898d07a2) (w 0xf4628a86070d41 0x8321eac2a50e11 0x15ea2e6c1b7050e 0x32f22ebc1bd06c6)) (q (w 0x14ec31245d9866e 0x1c4217453b8bc6 0x181e21e855e8bbb 0x1892338c7491869) (w 0x1274345469f8522 0x274415f46ab8cde 0x152c25e8c34908b 0x48437348698a8e))) (q (q (w 0x1bc585488b8236 0x8c611889889157 0x2e2a468c4271479 0x30d42a548dd8cda) (w 0x24561ee862491fb 0x24c619d83370e8d 0x2c824a5cbc5138d 0xe842c8495b8886)) (q (w 0x189c2cd4969874e 0x25fe2fe8b8b12eb 0x5424c4c1e11681 0x99c2cd4151810a) (w 0x10941d7498d84be 0x29d614a834a9323 0x82a55fc0eb1615 0x30a61c2804d00aa)))))) (q (q (q (q (q (w 0x102e20584010c45 0x120a670c6c71661 0x339e44586e70702 0x117a183c307054d) (w 0x1ffa64fc361193e 0xdfc6464d278942 0x1ffc2ea83c3158e 0x110c67386e3060e)) (q (w 0x1362183ca7d1376 0x13623a2c7450f6a 0x1b40a447b5877e 0x1c41064c8d8242) (w 0x3c7e4458a5e9e13 0x16c2791c0550411 0xd3c6074f2783c2 0x3cae121820c9e53))) (q (q (w 0x2d027a9c029181d 0x195c4c24f559592 0x22627abc2e70cb6 0x1b8c1534f5981ce) (w 0x3d6e3638dde854f 0x1ffa0ffc1ff17ed 0x128474a83850b2a 0x2a621dfc9db077e)) (q (w 0x3d7e07e8f5d85de 0x28f27b0c2ef1509 0x1d0a7b1c37f03ca 0x3d7c4484f658dda) (w 0x25fc5fe8d7c9ecf 0x2fd61188bf497fb 0xb927b4c1f90b61 0x3dae31a866b196a)))) (q (q (q (w 0xae012802b0419 0x3d827b6c2ef10d9 0x174c3ff4f6f8552 0x3d9c4374f718baa) (w 0xffc204861c9ecf 0x9fe13f87429ee7 0xf0a19fc675067d 0x1a9c35284090ce6)) (q (w 0x18143534f758e92 0x3de62f8858e9eef 0x1d0a7bdc65705d5 0x17b2145c28b0502) (w 0x130459a4f7d87ca 0xa2413f4f7f89a2 0x258c27a888484ff 0xc8418c8f4c8513))) (q (q (w 0x95c37a82089f03 0x624585874304fe 0xcd419c874284af 0xee61dc87b484ff) (w 0x62456482570409 0x118c1f08c0e84af 0x18ac34547b588c2 0x3e1633c8c4e9f07)) (q (w 0x822791c04d1e45 0x3c8c24180510092 0x3e1e1f186249e47 0x24563a283e51229) (w 0x163c7c4c0390499 0x102c24e89149f17 0x30d47c383c2922b 0xade15b87fe9f0f))))) (q (q (q (q (w 0x3e360d781ad05c5 0x1e6212bc2a304ad 0x3db454c4f8f8262 0x149444c4f6d9232) (w 0x3e4e2f881d89f23 0x202211dc2310475 0x8c456b48098462 0x2b2e1188aca95af)) (q (w 0x300a535c23114d5 0x8c44914c038462 0x5611880149247 0x7a00dc2310035) (w 0x8c4639401f8462 0x32fe1188cbe98e7 0x39f26aec2311ab9 0x8c47374e7d8462))) (q (q (w 0x3aee1188eba9cdf 0x3b5a780c2311e01 0x8c47814ed78462 0x7be11881ee9e07) (w 0x3b6257bc23115ed 0x1c0c4c542318462 0x62405b81269db3 0x182c1408624816f)) (q (w 0x5440041278c3a 0x182e0f282048503 0x15f27cac25f1ec9 0x3bec2fb457d8bc2) (w 0x3bee0c1869707f2 0x1e627cbc0d11eb9 0x39f400a8f99803e 0x3bea7cdc4370862)))) (q (q (q (w 0x10c46274efb8cee 0x6c3e44f9d886e 0x2c2a7cfc015003e 0x3ab456c4fa18702) (w 0x6c1404fa3869e 0x1fdc30f4281803e 0x5400f878c9f4b 0x3d667ac884e9f4f)) (q (w 0x38ca7d4c04d0905 0x6c7cc4e338b76 0xc843a34f99802a 0xcac43b4fab8632) (w 0x2184073890c9f5b 0x3ec6068848c9f5f 0x1a4a7d9c56b0af5 0x3a442b4fb58be2))) (q (q (w 0x218a7dbcb07109a 0x3eee4878fb981ce 0x20ba53bca7710e1 0x28f2417c8710326) (w 0x1c9c7bf4fbd8642 0x3d860f88f609f7f 0x5127b6c13d1ed9 0x4c45294fc1823e)) (q (w 0x3f0e0e7893294a7 0x26427e2c47b1bf1 0x26460a5854b00d6 0x1ae27e3c0eb016d) (w 0x3f261cd84170832 0x2cc43c8841d0a71 0x2bde5358af68a73 0x23aa7e5c0ef02a9)))))))))) (q (q (q (q (q (q (w 0x827e6c8771ebe 0x3f3e00a801f0036 0x2a160d781ad1509 0x1faa7e8c3eb0761) (w 0x1fae42680f5020e 0x27f27e9c7af08fd 0x180430f4fd58972 0x3f6619188769faf)) (q (w 0x3baa7d3c01b1f4d 0x47c4584fdb86c6 0x3f7e1548e3a9fbb 0x170471d86451181) (w 0x222c1ff83c29fc3 0x3942a58c531d82 0x8ea7f1c3510a22 0x149444b4fe5862e))) (q (q (w 0x35c07286e69fcf 0x3fae30286a29fd3 0x26b4504856b193d 0x38d45d98ece993f) (w 0x181430f4ecf8cb6 0x3fbe127823a9fdb 0x6a20f4c25f03d1 0x90c0e24ff1832a)) (q (w 0x15cc60741c5857e 0x118c15f83e1005e 0x16c45d985ae8ae7 0x2234070886a981f) (w 0x3fd675889189fe7 0x188a7fbc35f0761 0x144c4564ff9966e 0x21f27fec96b1ff7)))) (q (q (q (w 0x3ac43cc48939126 0x1b8a7ffc131025a 0x28d448b50018242 0x2eca679ccf32007) (w 0x3be4170900584ee 0x3be60f98fe11c76 0x1f1c4d38fe308fd 0xeba7f0c4430f5e)) (q (w 0x30227f1c43706da 0x14944565007823e 0x402e1f08744a013 0x118c353840d0946) (w 0x28244138191031a 0x1ebc604833d0e46 0x269c45687b10f52 0x24d4221811713d6))) (q (q (w 0x1f7c4138bfc9813 0x47c4d387ad0f5e 0x30247ef8981115a 0x30260b785412012) (w 0x28242128bcf08c5 0x269c45687a911c6 0x110c08b805b00ce 0x26b46d74bcf8a22)) (q (w 0x177c3d489770366 0x3b5c4d38fc31266 0x2e5c4c984b9023e 0xccc67c8ee1115a) (w 0x2f3c7ef82e11302 0x7c4604896b0a22 0x3d4083886b126e 0x23846798a9901fa))))) (q (q (q (q (w 0x13245054bcf8d36 0x35f2505c44316d2 0x1a5c2ef857915fa 0x15646174c098ad6) (w 0x25dc0d9837b1812 0xcac4c98fc31266 0xb9c31a88ad0a4a 0x260452981f10666)) (q (w 0x4040788fdf126e 0x282c4b582a91126 0x24ce6c281429127 0x57420680471dd5) (w 0x64423186a70052 0x28244138143031a 0x1ea43d787170e46 0x269c26984c30f62))) (q (q (w 0x149419e811f13d6 0x2a64449886b115a 0x33cc2218bcf111a 0x17fc2074047926a) (w 0xb12051c37f0146 0xb8c53581438392 0x3d4083893703e2 0x195c47082a9091a)) (q (w 0x24da206c047132a 0x404078887d1ec2 0x442207c2a91532 0x11ec22d80bf1736) (w 0x224c0a18af69127 0x2654206840f091a 0x28d415488e1008e 0x50e1a38f8c808f)))) (q (q (q (w 0x2fc00781310221 0x11e02390028223 0x2a42206c6c513e1 0x4014460440f8d96) (w 0x191417085bf138a 0x2262246c65105ce 0x224e50487c11c9e 0x25da5e7c5bf1b15)) (q (w 0xbb448b4c099f86 0x11e02382ed85ea 0xb1c0d980d114cd 0x138c4184c2f858a) (w 0x10d421d883099e7 0x36161b0874499f3 0x3b5e4358ff316e5 0x8ea5e2c5fd1789))) (q (q (w 0x9ac5dc8bdf169e 0x17e210fc21b043e 0x9ae2c6858b07e2 0x1ff25dccb0b1dfd) (w 0xa7c6714f618ede 0x73c53c821e99c7 0x1f7c6338886843f 0x2b7458c87ad0992)) (q (w 0x2e9c3d84a798886 0x3e3611f861e974f 0x26926a8cd511979 0xdfc38c49a58676) (w 0x2dca7efc50f084e 0x179c2f45003898e 0x138c279801e8bd3 0x328e651845ea00b)))))) (q (q (q (q (w 0x6545098f151001 0x1894201861ea01b 0x2d2e5a58148a01f 0x22b2808c2850695) (w 0x194c6225013823e 0x13cc67950158c1a 0x14b4299883099e7 0x40661c5801aa02f)) (q (w 0x1d3423182bb0af5 0x21aa15dca09135a 0xa147f6501ba026 0x407e1be847ea03b) (w 0xecc1db84110735 0x408e0f9848ca043 0x118c53382b70f35 0x409644583c2856f))) (q (q (w 0x264a813c4371061 0x40ae0239029864a 0x40aa816c2f5148d 0xcec76e502b9842) (w 0xdcc72e9020a05f 0xbcc43e813103a2 0x2232818c0910b8e 0x3fc606880e91fe2)) (q (w 0x2712819c6370b19 0x7cc71d82e10d66 0x40de5d78358a06b 0x40d281cc0e91415) (w 0x144c36c50358b7e 0x40f62dd8e5ca077 0xeba81fc6031479 0x130451e50418836)))) (q (q (q (w 0xac449b504389a2 0x36f430c8b08a08b 0x151426384430cda 0x1e6c50489db0f82) (w 0x1444263844308c2 0x36f6216854c8a8b 0x20c2823cb0b04fd 0x6cc72e50498a5a)) (q (w 0x412e09682e69cbb 0x27a25e7c2f5179d 0xdfc775504d85fe 0x283c6be4eeb8702) (w 0x414634d86d0a09f 0x3c2c767827705c1 0x3974743505383e6 0x19cc30186050b82))) (q (w 0xcfc35389810c4e 0x26b44138d7d153a 0x149449a87a90f5e 0xc8c4464e5d867a) (w 0x45c1bd819520ab 0x149472e89a720af 0x39760488047115a 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,15089819494550180372486),(2,127008022667411),(4,1108003719927611545),(6,207993875794555023565875363844),(10,119860593524869),(13,119860593524871),(15,119860593524883),(16,702641815212294172),(21,1333091880732368901),(24,8117288054694513655941),(29,108313439240333),(35,761166616981053492),(39,10551960982613777399815),(43,84929621543246900267909127),(58,19948751844240868136501252),(78,125355601207437),(81,1052280166700808053376248176657),(82,8412530502476195242009),(91,1106912743459423043588),(92,10551960982613777358867),(93,9187550532977523703905),(94,130869245464505973024653331),(108,124824616379946375282081811),(118,1612345298024325127),(136,954848893044170887),(137,954862087519273109),(138,139653010940118),(147,911234490275600572310266429481),(161,9372053977219716202659),(168,55616823422432118175875205),(177,262468981064678267941168398340),(184,70427862038360933298143385),(194,98964569841716),(195,8560316187477793636484),(196,548888),(197,1589840495839526974),(208,959366238378991749),(209,1616862093402497118),(210,16913375373),(211,140754200363177),(212,761196308224721044),(225,10773132750418941878276),(226,762659319474213650280250245124),(227,10773348927599370608644),(236,810742502202318980),(237,1026919682631073957),(238,1026915284316102788),(239,1026919682362613892),(244,1324092927747874822),(245,1324114368627269638),(247,1040433780048076967),(253,1035923583082487942),(255,108202919603131817482592293),(264,815249400431542409),(265,1049438230926401684),(271,76473118411300978417803400),(273,1153045214430617760),(274,968375086901174407),(276,1806001728584532012),(280,76473819184907198273962134),(283,38387896242240905932324934),(285,102266259734690),(294,810740302977540228),(299,3300654586220992242578763881274199464782905348),(301,10551960975468025602070),(302,13209309965288424849455),(309,9298203974172413362340),(311,139654017458353),(316,16040902799),(319,1783483730783207455),(320,981897982156111924),(321,175925014814737),(324,9335079443514820132892),(325,1783483730447704105),(334,11879645328),(335,140204713124045),(339,19949416080169151068422148),(347,302087898578522745961986826260),(349,1032478868728189097843257540661),(365,16711983257),(368,104465954029718),(372,2892073),(374,12416524340),(387,37726159635387299315964970111592729404921029378052),(389,990910129817165981),(390,32038858743756181790359570),(393,1108009767241474203),(394,2555846082063747991168796903096350),(415,1720444882952609823),(422,572025879065829446),(427,887298196832829572),(428,896305396087570564),(429,950348591616016516),(430,124804368744580),(434,1459212463857246212),(435,1459221259950268420),(445,828755250907390102),(449,1468220762757849094),(450,1468229558850871302),(458,999917328669024391),(461,1035945575865442438),(476,12839492374438441771036),(479,68628007662391953244709155911043006470),(481,15053020595190753755202),(483,923326993851793540),(485,269902968825080357342314709038),(486,932334193106534532),(488,14093884496543895789647),(489,986377388634980484),(490,212945635988693620552458354692),(491,119860593524899),(499,196821105041475),(517,202316515500080),(518,140204713124060),(519,1139548161390157981),(528,1468229559052197894),(546,1531277205727518788),(547,1585336894333083677),(556,981902380739747986),(581,1026940575633997924),(582,76775977064510340285644950),(584,122060220711062),(587,123709488226454),(594,1531276106215890964),(601,122608030015634),(640,8265136760400524206236),(646,1585320401323122719),(660,7674552683927042113669),(668,633902378470275643323539177662),(669,15386241937667680477232),(671,14021128846212858519629),(674,4686035998007800537108),(680,1139548159779528865),(689,9445881507354093674656),(695,15436906723),(697,3791545928077335452654124609426299489769111558),(702,1603350193599184932),(719,108207052178234428816678950),(724,1121523314164293758),(725,116558702215221),(729,1071984270166769830),(742,1333121018059104264),(747,13134536697925339521029),(748,210015244632123),(749,14056914439506230026281),(750,831924723608170158328480210953),(756,309517956961044677848063229998),(757,4612235513113841639501),(758,13429788191944442740780),(762,2810177),(763,130307430383788),(764,138554371571884),(771,1013431976714305681),(772,314470321470415540720478142508),(773,10920936388789107236900),(777,139654017630414),(778,131407076245678),(779,139654017433774),(793,1927607717301207090),(817,136901949825159),(824,262472608100405034161413668908),(831,1148555905367113890),(832,1144052860663316666),(838,176478126571600),(846,20605184100368234344513846969725632540),(847,202317387923497),(853,1711436585126060123),(855,9482775003198496850098),(863,1153061708313116862),(864,14093884498192089202719),(874,9297861642867715055701),(875,8560320698775009263749),(876,3468379745756301697044),(877,176473294159880),(878,138552692867125),(879,1261037034399662085),(880,1878069770868924493),(881,1823994134176776196),(882,3318039),(883,1842008532686258180),(884,7748447747163028619411),(885,153941627314198),(886,1787985130246430726),(887,3547445),(888,1751958533056086060),(889,3186971),(890,19948161548430509430849540),(891,1148541614467629209),(892,3252489),(893,3394583752915957235732),(894,3481873),(895,3547409),(896,1769972931565568044),(897,208915598762076),(898,12148048020),(900,25994340227052891329839108),(901,9297848145814540156980),(904,175930383605791),(906,3514649),(907,3547417),(908,3579091736498750930966),(910,17181909173),(911,3383583),(912,1950085029682249736),(913,3547423),(915,3252517),(918,3252519),(920,3350823),(923,3547433),(924,163279154626568),(926,1121518367436087446),(927,14352044320389790793794),(928,14499618272979467206722),(929,1783483730447679532),(930,2515281263158786803703400460992540),(931,1819512527466643500),(932,1842030525603495980),(933,14942340130748496445506),(934,1878068121400131634),(936,15384967400829044949012),(939,14056905428455328612372),(940,936862535100989575),(941,37480611379034499618013212),(942,3350845),(945,186922681524277),(951,3547457),(952,3187015),(954,3252549),(955,3318085),(957,3252551),(959,3318087),(960,3318097),(962,38387896219722907459764274),(963,3318109),(964,125906229469332),(965,80273342496875),(966,756685010740740136),(967,1026900988382969956),(968,9445881522749001547966),(969,954843394345042004),(972,1134987379439861884),(974,2941269),(975,3449173),(977,3514709),(979,2810153),(981,9371909852130196578344),(983,3514711),(986,6896266878942124250284575321800708),(987,1143994578694602878),(989,1121531562716209305),(990,963850593599782998),(993,3579091735399373381661),(995,3514721),(996,1035908187637710950),(999,15385147562959034818628),(1000,3449189),(1001,3481957),(1004,2941225),(1006,3449191),(1007,3481959),(1010,307042076661112988414421516332),(1012,1139527817807437981),(1013,6678405983748827086872),(1018,4058770141607283261478),(1019,3481969),(1020,1008886589873487968),(1023,1860053722890649650),(1024,810728206269186100),(1025,657604719426961424),(1026,1121479879092576280),(1027,69521167673649961417113753),(1028,4422080338314117699579800034803847),(1029,107605761626495690282967060),(1030,13134568224770857803817),(1032,486442092244607024),(1033,9335065928322052685958),(1038,3137845),(1039,16912711733),(1047,725163654659670032),(1048,136354073264332),(1051,1337628469735735332),(1058,846844077627690162641904517140),(1064,815235655193903188),(1068,140204713124024),(1069,887298197302730884),(1076,123323420671528301392281666),(1081,9408960992110882447510),(1086,136349710737540),(1093,15089828501747556081668),(1097,12581490159535329566772),(1101,959381083127947397),(1102,80273342496798),(1109,119988322751631005075972102),(1113,9224493560170953719986),(1115,118211795796103),(1117,945892588104301574292467490895),(1118,1044962122311188646),(1120,1044962122311188649),(1121,968382783885197465),(1123,14021056788617746849869),(1125,1071984270167023791),(1127,63477573991950504935607605853692813334),(1128,2150175605558518084890695901233196),(1129,130307430383793),(1130,140754468700371),(1131,1391662868097286164),(1132,1031445275242807444),(1134,1720444885033345118),(1135,77380661434351023514378446),(1137,4685909891720205819926),(1139,9372067511108141121686),(1143,1153060607593455764),(1150,123323420585954960468557890),(1155,1153060607929000084),(1162,7464233775313633912863685140152348),(1167,138001058799764),(1169,9408668237791386419350),(1171,262472305868950137102397882384),(1173,122407650373614628820762655),(1175,1035926878865449012),(1176,1819524075560099884),(1177,727993369604457245891442688020),(1179,136349240836228),(1181,12080873597),(1183,7932991765587738935428),(1189,115465624213971494951764030),(1197,15385147574503235821645),(1204,1062975419496824969),(1210,1612356293946564646),(1215,14094924830806597419046),(1220,1333157305701015593),(1222,1612345298024652847),(1224,871594419770074149619782328340),(1228,12618036870511105556559),(1229,9335178537559157022773),(1230,2892057),(1231,37782510954692559136563222),(1232,1107989974287294614),(1233,1860056471401291838),(1234,1720444885033271343),(1235,1540282755446382614),(1236,8560316187477793742984),(1237,1720444882952806462),(1238,3416421),(1239,3023205),(1240,1265563178176659478),(1241,3468379737509561810952),(1242,3579060201952221798408),(1243,12618009843414641926169),(1244,1148536116574019782),(1245,3383639),(1246,3416445),(1247,4612235516962065334364),(1248,4612235513113774637133),(1249,1126035161941188755),(1250,1071984270166614182),(1251,1720444884832018494),(1252,7859263343234412232836),(1253,1153061708313116883),(1254,1265563178176782358),(1255,1265563178176757782),(1256,1540282755446104086),(1257,6789158510184444002320),(1258,1153061709319864540),(1259,12544348973408069525524),(1260,1148541614467727510),(1261,3383679),(1262,3137917),(1263,13209454080476299665487),(1264,14942159953224739758086),(1265,4612235518062315143248),(1266,1148557009912430812),(1267,1612349146651205702),(1268,140754199969961),(1269,3468402264857574031380),(1270,1535779155818987590),(1271,1927609368179417180),(1272,140754603188444),(1273,3579091739247999860758),(1274,1468220762757849127),(1275,210562987049040),(1276,28412966877263664068984852),(1277,101715093651496),(1278,140204712927452),(1279,1148557009912512744),(1280,140204713124071),(1281,1008875594085875808),(1282,636378257146731710388489994372),(1283,2941271),(1284,3416405),(1285,4685909891720541347860),(1286,1062975421309026473),(1287,3137895),(1288,9076843046387410722982),(1289,828750302903738501),(1290,136348636086288),(1291,127008023134358),(1292,115465033918161135642271766),(1293,123709354033357),(1294,140754603188460),(1295,122060220317831),(1296,140754199945385),(1297,3579091739247999762454),(1298,3121511),(1299,689132662241525788),(1300,120960574922900),(1301,111234163051921926785728560),(1302,7748667831708851914846762539794462),(1303,3137905),(1304,3023207),(1305,609136020754357680241185669270),(1306,16711614633),(1307,959375034605666356),(1308,9408965512753543889007),(1309,226505905651792),(1310,262470492037476332793191841836),(1311,1116972981131706408),(1312,1603411766250586148),(1313,101167217746067),(1314,117110337872019),(1315,136905707946153),(1316,968383332164452484),(1317,136904768676024),(1318,120960709206164),(1319,1148522370933604502),(1320,15237582613719651237950),(1321,855785095612801159),(1322,21476401200),(1323,1139527817807241364),(1324,1108003719121903763),(1325,23689936944),(1326,3416373),(1327,123314344747336099095494722),(1328,1535756613347213332),(1329,25692699239112873404039188),(1330,981901280825409620),(1331,30528992889958886600376340),(1332,140202162667727),(1333,140200551743650),(1334,3137857),(1335,25703202864),(1336,1148557009912398008),(1337,1108003719122149526),(1338,21475344401),(1339,725163659088871452),(1340,569499570864167808608154329158),(1341,140754468700269),(1342,3383655),(1343,13134545706772720951337),(1344,1720444883154198590),(1345,116010826121366),(1346,140200081907862),(1347,140754200355045),(1348,2924841),(1349,140204444491960),(1350,140204712927445),(1351,4686036005155565453360),(1352,1153060609606819997),(1353,572025879065509936),(1354,968375086901149846),(1355,9445872502353392214173),(1356,12349513876),(1357,1143998428126150782),(1358,1720444884831887391),(1359,1108007568553975958),(1360,117111746961556),(1361,720660063086346385),(1362,1711489362825265260),(1363,136901613223960),(1364,77682819070750989487849650),(1365,2793769),(1366,9076838540034976899143),(1367,2629929),(1368,1044961022799683748),(1369,210563859578928),(1370,136905708339381),(1371,4686022494357153366064),(1372,4686022493256701829161),(1373,3449175),(1374,3137879),(1375,119989023840511190087385094),(1376,175930383663135),(1377,3579091739247999860806),(1378,9408979025203304448222),(1379,31240779577655527425639675988981227375052806209540),(1380,2150190453584585897409895756611588),(1381,9298203974172413624516),(1382,76171071437359852419358856),(1383,3449129),(1384,163284725137456),(1385,1661854653530554404),(1386,118211795779732),(1387,76170886956420413016080517),(1388,262473514794756239832709087236),(1389,8523395679379461947524),(1390,12618144956902162448454),(1391,9335097462319832735940),(1392,9445872501803636400285),(1393,4686022487209388245054),(1394,572024229395562527),(1395,15385071001765033975876),(1396,1153058410315186329),(1397,810732055700734004),(1398,1126026915603955899),(1399,9335160511064878760114),(1400,4686035998007800537158),(1401,139102516822221),(1402,10920927384338698674214),(1403,9408668234492650209430),(1404,101167217746053),(1405,12544222866021097578525),(1406,3137893),(1407,12618144956902162473030),(1408,841875999259555773766445973557),(1409,21475344425),(1410,193520556818449),(1411,810733700538114069),(1412,37783433354950489835978772),(1413,1787965337157812228),(1414,12581251468754743345222),(1415,3449113),(1416,1531274456545517588),(1417,138553498271797),(1418,1711436586065633372),(1419,1603350193733673028),(1420,4685909894469455069254),(1421,1144051206965936180),(1422,1261030437330010129),(1423,153941761531924),(1424,15385147574503101579341),(1425,12349513892),(1426,125906430894253),(1427,136901345706132),(1428,279249566853939220),(1429,98967321813032),(1430,9408965512754617892927),(1431,140754200223928),(1432,9445881522749001416894),(1433,8744783632610385698964),(1434,14610298737421724516418),(1435,3023201),(1436,486442092244631600),(1437,9408947493954839863391),(1438,9482747975546707083364),(1439,169876224376840),(1440,1333121018595975206),(1441,16711590021),(1442,756674562896945192),(1443,11363577184513824161817),(1444,16711590052),(1445,279249566853939208),(1446,136901949825174),(1447,9335097462319832473764),(1448,1531332180906229780),(1449,841869352861222924863956205588),(1450,1720444882952634419),(1451,130307430383781),(1452,1751936540138848260),(1453,27808430166937916458303496),(1454,139648446742581),(1455,3481897),(1456,1265537886321934344),(1457,1616862093603823717),(1458,1134975281656963095),(1459,10331311656559005868052),(1460,12987079838376353505309),(1461,846825343151766330858523050071),(1462,810701265616691252),(1463,2576138395792324455420292122312729),(1464,139654889193525),(1465,3394583760612538630164),(1466,11363649242107861958661),(1467,117658214178902),(1468,3984933591627522580497),(1469,120960574455877),(1470,202326045212720),(1471,32644723813277031559643172),(1472,1771072099553237975048),(1473,1008859098927800343),(1474,1157565308677652533),(1475,1612349146651058246),(1476,15237506057473788264470),(1477,1720444884832018526),(1478,1013417678029783111),(1479,4685968442363652587568),(1480,4686036005155095838768),(1481,1914089222039158820),(1482,139650795970728),(1483,17047216301),(1484,1121523316177813670),(1485,117657945956485),(1486,1108009218089869510),(1487,10920936384940078211079),(1488,14430027923),(1489,136353871487108),(1490,954810955395702807),(1491,1544748417559986184),(1492,136905708314808),(1493,62870636581021727692275848),(1494,9445746396066401747101),(1495,1107994922089595015),(1496,101167217672229),(1497,139654017376430),(1498,4058770141607283441712),(1499,38386973855492675073204244),(1500,2150175607069896720337864199553028),(1501,1144052858179518559),(1502,69521019982594984262156422),(1503,828754151395762311),(1504,4686036001307274641446),(1505,196270208417840),(1506,1612358493842235462),(1507,1153060607928934560),(1508,1261030437329993745),(1509,828750302635278469),(1510,136904701681848),(1511,140754200354985),(1512,1724930340168572950),(1513,1603389776018030628),(1514,101167217582213),(1515,9076843046387409870919),(1516,1035944471051493460),(1517,9076843046387410083975),(1518,959382182505652377),(1519,124806919266468),(1520,1067447680156934276),(1521,1013430327111630998),(1522,8449626707038779580580),(1523,1040432680938946695),(1524,1031423832416788613),(1525,9445881521099733713007),(1526,1108016912322150575),(1527,9445881522744840306863),(1528,1107986675551035542),(1529,572017632124321840),(1530,76473819184912146277613718),(1531,1612349146651205670),(1532,1040435979876737174),(1533,1044962121102721159),(1534,115465624470698665555320926),(1535,1391671665264181284),(1536,1657394489109307440),(1537,9408668239440653861014),(1538,8117310574342186369157),(1539,4686022481711024300054),(1540,136351589933156),(1541,950360688592978068),(1542,954848893111279751),(1543,76775866388575340004229286),(1544,38387453520385336395939878),(1545,1139534415078768788),(1546,9335097462319832539309),(1547,114362363740231),(1548,572025877991653407),(1549,77380587570812985120686244),(1550,140754200363223),(1551,16711999672),(1552,2039977),(1553,136347965464671),(1554,101167217918085),(1555,1747442840008957956),(1556,98538375230493961503506473),(1557,15385147566807594008612),(1558,103367843513969610435764303),(1559,455616644917853310817772650564),(1560,202326179414064),(1561,1026923531727184040),(1562,15053020599039849799746),(1563,64079746868077093224218708),(1564,139104060407987),(1565,1657385142790520909),(1566,1130538760830238870),(1567,1261023840260128773),(1568,15938558890169411821616),(1569,24696938544),(1570,9408979023553500029150),(1571,3023129),(1572,16644276349),(1573,4686035998008270356542),(1574,572010485097603134),(1575,1144034165945630846),(1576,238060911452208),(1577,1585336894333083733),(1578,990909030104211589),(1579,9224480048822248685746),(1580,140754467790941),(1581,1585320401255964703),(1582,1261054626988498963),(1583,572010484359102495),(1584,38386973864503724162400276),(1585,9408956492909435797708),(1586,127008492937429),(1587,1612358492500041798),(1588,140754468700347),(1589,16644038719),(1590,13208985767694482530405),(1591,193520556802127),(1592,1589840494832894014),(1593,65893984233300869403254917),(1594,193520556802125),(1595,119996218156275477900419097),(1596,140754468577477),(1597,195729983045699),(1598,1585335794821406800),(1599,3099395315889445421062),(1600,15385147562959034818596),(1601,15385147562958699274317),(1602,9408965508355497582782),(1603,195720251220004),(1604,1261054627659587589),(1605,6896281739058667973788143892611076),(1606,1261055727171215367),(1607,1612345298024800335),(1608,1459212464192790532),(1609,1603340847884836932),(1610,1603336998922854436),(1611,168797668150216573936684183442075429158916),(1612,1153058408100176025),(1613,210015244607582),(1614,210015244501051),(1615,15385048483766427336781),(1616,1108016365720871127),(1617,59157542465595771808195836590479261764),(1618,1153061709319733357),(1619,14094897809210108289103),(1620,108312969494662),(1621,1148557008368713906),(1622,10920927381589449711621),(1623,127008023158934),(1624,169876224393236),(1625,1771072098453726330888),(1626,1720480069539807326),(1627,118210788769887),(1628,1153045214430232721),(1629,175925082054687),(1630,1720444884026376251),(1631,8043748802220791185540),(1632,125352849211455),(1633,12064648055249806393410),(1634,1819512527466668073),(1635,981902380337037398),(1636,1445725307562344510),(1637,14757962747159198941214),(1638,279249567927812104),(1639,1117014767808692356),(1640,14430126215),(1641,63473212927221098099327446318045315116),(1642,1860118046267129918),(1643,1139547059999326365),(1644,1950105370647273477),(1645,139104060407995),(1646,1139548711078707404),(1647,1720506457818873950),(1648,9408979023552627589310),(1649,1148557009912365228),(1650,30528992813381748808515604),(1651,8296352310013454361379438493581316),(1652,9372067511108812316840),(1653,122408425186410819356295234),(1654,119688342092277903713206338),(1655,38386973864499874327928857),(1656,140204713124076),(1657,1117016417478754461),(1658,1657393389127729200),(1659,1585335794821480533),(1660,1117016417277452433),(1661,1585335794821480477),(1662,12349513891),(1663,154487894032464),(1664,3579091732646768836616),(1665,959366236432547868),(1666,123323420585954960334340162),(1667,7859209291242790887558),(1668,1661881595122647120),(1669,3984933620768339263536),(1670,77380661420849021262217422),(1671,127557107327109),(1672,1711436585126035547),(1673,127008492937366),(1674,1044949476047986823),(1675,4482939947130961613721524744781852),(1676,127557309087877),(1677,8560316187478465282246),(1678,4612172460519162773552),(1679,112713230590085),(1680,3468379745755899019284),(1681,959382182505652371),(1682,1144052860663341242),(1683,15237452008780970213426),(1684,3579091739247865643028),(1685,14899929223),(1686,1040435979876712614),(1687,4686022494356415168604),(1688,68916594074382001775976583),(1689,1720444885033402462),(1690,959367887847833757),(1691,8227734298966704652336),(1692,9408979025202096021672),(1693,572017632124207135),(1694,572017632325533727),(1695,7895778481180013936688),(1696,7895778477331723239472),(1697,7895778477331723239465),(1698,1585320400517718047),(1699,140202431144134),(1700,12544240884268098854917),(1701,9408961004756541432034),(1702,8117526753722108256404),(1703,1153045214564835488),(1704,314473646274709930077927727154),(1705,4686036004056188305456),(1706,1139547611433017528),(1707,828750302635262097),(1708,6198795139782940852264),(1709,15503909011),(1710,9445881522748464136354),(1711,1139534415078654100),(1712,1544804498559189054),(1713,233653603532848),(1714,9076626844463339307143),(1715,1540298698834763798),(1716,9335047913923944972316),(1717,14430150791),(1718,1108007568553951385),(1719,34896786078917436165541591087193280535101471506436),(1720,7342560826347343609896),(1721,131407277514926),(1722,1657384043010195473),(1723,7785255666367503343748),(1724,3579082729299630088214),(1725,59380138213393),(1726,1720444883556876350),(1727,1720444883556900895),(1728,495449291499372592),(1729,828750302635262087),(1730,168797668312490710580357389383408701423644),(1731,1139548160047939757),(1732,562167573797991605099480959979389916266540),(1733,1153058409375654072),(1734,6198813158030546354216),(1735,1585320400987488287),(1736,12617996332616565071891),(1737,1121526065091354820),(1738,1108003720128938134),(1739,7859128219301800099880),(1740,1121527164602982497),(1741,1720444882952806479),(1742,1544795152240623686),(1743,33249260510085932839911446),(1744,1044962121573073092),(1745,4686022493257306194000),(1746,125908847091925),(1747,1148557009912316094),(1748,125908847075538),(1749,1153060608667295957),(1750,1603336999258398788),(1751,1603340847884836900),(1752,563003285842878486),(1753,66498779337645340180627590),(1754,120960574963845),(1755,3579051193653321211926),(1756,9408911461862038323398),(1757,887310293809660038),(1758,193520556802065),(1759,120960574529669),(1760,1148545463832297679),(1761,1013431976714305617),(1762,8117490718327281188997),(1763,1013430876867518624),(1764,1071984270166999255),(1765,4686036004055785652309),(1766,1031438677165801605),(1767,1040449725517054102),(1768,1603336997177827369),(1769,70126147164355531113824388),(1770,828755250437603476),(1771,9408839397120100843670),(1772,125908377288852),(1773,1044962121572974728),(1774,1139548160517644445),(1775,1153061709319774365),(1776,136905707823257),(1777,71335183677961894102401192),(1778,14093884481149256319025),(1779,4685909891720541683774),(1780,9445746397715132317841),(1781,1108003719927685270),(1782,13503584176538181550119),(1783,136901345616020),(1784,76775866352539395421782166),(1785,17181909223),(1786,1873523836016951304),(1787,117112082899092),(1788,139652338819167),(1789,1139548160517742749),(1790,175926021529617),(1791,1013427027905642644),(1792,140754603155688),(1793,140204444549345),(1794,1950087779065298964),(1795,1108007568553951367),(1796,130307430326444),(1797,1121518367436087431),(1798,1108003719927357575),(1799,122060220833945),(1800,140754200477927),(1801,126041880375618785197236244),(1802,1153045214430625887),(1803,77380661420850670529659086),(1804,116010826244244),(1805,17181909161),(1806,139102651064525),(1807,1139527817807241369),(1808,1139528917520195737),(1809,138003609215111),(1810,1013431976714674336),(1811,125908847075476),(1812,1031445275242569881),(1813,968373436022988947),(1814,120960574455955),(1815,130881605044285370578313236),(1816,125908376780947),(1817,1040457421158686884),(1818,127008962560169),(1819,936857587298803845),(1820,1139534415078768836),(1821,1040432680939102358),(1822,202317522141225),(1823,1914090322020401200),(1824,4686022490508124471376),(1825,4685968444013859700798),(1826,990910129816969369),(1827,62871706577752443885592712),(1828,1044961021927227590),(1829,1044962121103302792),(1830,1004416529646256264),(1831,1585320401323089951),(1832,990910129817165977),(1833,1107983376009314367),(1834,1108007568822427798),(1835,70126147096801536703266948),(1836,1121513417351659677),(1837,4686036005155297280085),(1838,41210631867106230904037768234432913493),(1839,125908376821907),(1840,828750302635278471),(1841,101165808427143),(1842,7859141737249454194841),(1843,8301863581822666064020),(1844,572013783833624617),(1845,10920711208807335895048),(1846,122060220457095),(1847,9335115471767049961634),(1848,968375085223190663),(1849,1144037465621381325),(1850,64381498707634834069553192),(1851,16712007833),(1852,1013430876397371487),(1853,981897982155882520),(1854,123709689569415),(1855,125908511531156),(1856,828761849185116293),(1857,122060220711065),(1858,122060220211335),(1859,59152795997940253360276976861945643044),(1860,53332622688273),(1861,1044961021927252132),(1862,193528073035870),(1863,1153058408234393753),(1864,127008694296791),(1865,8153884266779054882836),(1866,1720444884026613847),(1867,1720497661725851751),(1868,12617982821817683009561),(1869,14093884498193163231319),(1870,1067480668794552456),(1871,8560320698774741164228),(1872,140754200477849),(1873,17181909145),(1874,136905708339369),(1875,16712007849),(1876,15906668685),(1877,6789163015433339715732),(1878,193520556744781),(1879,140754200477865),(1880,139104932864153),(1881,17181909224),(1882,16711491737),(1883,30830486412040401280090116),(1884,2576128491667288936085707345477676),(1885,1013429776952729733),(1886,1022438075987951764),(1887,1261055726500126728),(1888,193520556818509),(1889,16711983273),(1890,1116979029519540358),(1891,12876304794493026664514),(1892,262463237744553761983627837444),(1893,12617996332616565121031),(1894,16711999641),(1895,1144041314314469545),(1896,8781695141206178603159),(1897,1121527164602867925),(1898,8412679160296561352741),(1899,74959156884855732812005398),(1900,208924121587804),(1901,4685936921015491215398),(1902,32038674249289998237229062),(1903,1148557009912447198),(1904,38386973855493776128589844),(1905,3579078225700204462100),(1906,14093884489946423287870),(1907,136905774579814),(1908,1008926177124515936),(1909,2150190460839210870385628521054212),(1910,14899929235),(1911,11363649242107862130708),(1912,995408230879887496),(1913,959382183109771397),(1914,1153060608667254963),(1915,7822122094977765023765),(1916,1144041311294529686),(1917,77078356079875578978869396),(1918,1107985025880760470),(1919,119687567288493311217205314),(1920,9187334327205899813014),(1921,77078245480485829779751074),(1922,120960574496901),(1923,936857587298771077),(1924,10920688686960572833809),(1925,130857387729065),(1926,10920927384338698674184),(1927,9076870068535266394247),(1928,262474119257666047147430658054),(1929,2150158270771006118244577152696359),(1930,828750302635253896),(1931,1720444885033345086),(1932,1126035161941164213),(1933,4686036001307274756144),(1934,136904567349432),(1935,17614238568164834107961725334996574212),(1936,7859141725702904152197),(1937,103374078441400680801665031),(1938,6937173413731375992848760355668055),(1939,9076843046387410583591),(1940,3689691126247949647876),(1941,1333091881000968200),(1942,1126035161940901971),(1943,968375085693083784),(1944,7342691439533838475398),(1945,492749102924242514252317917318),(1946,1139534415213011140),(1947,120960709206149),(1948,1139534415213011077),(1949,9076798001592225022102),(1950,224857241853998),(1951,262472608211103519599787155502),(1952,1044949476048052369),(1953,2150190453584401461496005454520324),(1954,309517049676330112222436474926),(1955,97318457409577),(1956,1711436585126027349),(1957,940932357460450251106844975108),(1958,402911936794586905668454704529741002719236),(1959,2251609940426824538008949281472556),(1960,33249260523574189116170278),(1961,30225949706249592599814150),(1962,402911936794673563889425295793762731180036),(1963,6789203551128319410278),(1964,810731501514899477),(1965,140204712927389),(1966,12147957908),(1967,12147990681),(1968,3023169),(1969,144296839210555928168030771995941166981159),(1970,32040297616812779986280454),(1971,1144013819610365976),(1972,9076843046387410583687),(1973,115461676867482286417764446),(1974,1134991228670017588),(1975,1148517421923115158),(1976,227056332455986),(1977,202317387915335),(1978,519972560299795231398191772130998684598316),(1979,1720444882952634415),(1980,9335083949869669654692),(1981,1148522370530853014),(1982,13429788191944442880044),(1983,119688268305299409180672066),(1984,49183586034495471698888844787342000132),(1985,1711436585126035507),(1986,9372085538152712339582),(1987,8276134274198908866357629110730800),(1988,98967322140813),(1989,71335072983970160288530573),(1990,1657385143259996197),(1991,9297848146915528573052),(1992,810717758291107892),(1993,76473302878739515617616004),(1994,32040297639337375192899590),(1995,12147957781),(1996,1135026966690889852),(1997,1135030815786934396),(1998,1144038015041675390),(1999,1035947774888738918),(2000,119989688017883334430572548),(2001,7139670654000441053934441030262788),(2002,233653603762224),(2003,981897982156013608),(2004,12617964804666367746055),(2005,222108462784558),(2006,92369446740008),(2007,8264952076524132671509),(2008,12148088853),(2009,1603338098971279396),(2010,1153060609606852781),(2011,810733705034899477),(2012,8412399899736201928725),(2013,8412526029114077519893),(2014,262470492037476332793191899182),(2015,88558428450222707931988034),(2016,1261055726500126740),(2017,15369412777),(2018,139644487065687),(2019,25691629156803867679301638),(2020,633902378359595182179548192902),(2021,6789122481387425939603),(2022,756688853527756828),(2023,981897982155915292),(2024,8744801638765108428936),(2025,1932095923027591238),(2026,140204712927325),(2027,1657384043412848687),(2028,92369446150184),(2029,17614319690375003757757909580850020358),(2030,1143983580423331863),(2031,463924093772226582),(2032,8701468188776658409987367395074069),(2033,1013422629388877957),(2034,75564874290398735776366746),(2035,756674562762661928),(2036,15089819494548301324294),(2037,1720444884831682607),(2038,1657394489108856879),(2039,1067455377946484898),(2040,614086267798590569366935740437),(2041,1116978479696093205),(2042,9187491957589830238260),(2043,1044949476047913029),(2044,194071184932912),(2045,136345952182359),(2046,136354475008087),(2047,9187491942746289111164),(2048,122406949266701350246432772),(2049,37782510914158511343714324),(2050,1013431426018943123),(2051,4686035992509906411545),(2052,136347965448279),(2053,2515281263158786803703399991230492),(2054,557128634907658412445345562676),(2055,202317387915312),(2056,21475344431),(2057,136345280520215),(2058,9408979015306290381007),(2059,1148554259522642124),(2060,119860459266183),(2061,136349643104279),(2062,202318663221295),(2063,1540340480276619346),(2064,8560325195776425787526),(2065,9372067512757609898134),(2066,2150158273491163044391430960373764),(2067,1117016417277452494),(2068,16913465397),(2069,1135000021944164437),(2070,16712122537),(2071,314468808837257363755238744070),(2072,9150616502533692268695),(2073,1112516666678870180),(2074,77682892871240829503873174),(2075,74356280539201229489848452),(2076,4685909891720541544477),(2077,3579060210198559006740),(2078,8523427187534893187208),(2079,2576140874392338474293128824471596),(2080,936862535101046920),(2081,2535563671855448907461402672087084),(2082,136351455428740),(2083,262463237929012188374643032068),(2084,9408956494009484296396),(2085,9076626844464211763347),(2086,140754199847065),(2087,1616862092127354942),(2088,141303889002623),(2089,9371986446864805601430),(2090,16644276277),(2091,74961702679695428566818839)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753176,get4 s2753176 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753176 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a9c202826919a5 0x1ebc39188270322 0x35e44d383dd0f62 0x3134288844311c6) (w 0x39748284269867a 0x416e2168622a0b3 0x27e2818c47b2061 0xedc292837d06be)) (q (w 0xdec2ad88ad076a 0x24422190311fe2 0x118a2add0510b8e 0xafc3da89f9805e) (w 0x25da7f8ca5d1412 0x156e02390590ab6 0x211c0c980950305 0x26ec3df8d8f085a))) (q (q (w 0x110c6bc89a70972 0x223404ac0fb0a26 0x21f445685130f86 0x40c602381170886) (w 0x363a828c96b06f6 0x41145274a5b94b6 0xa5452d833314a6 0x41440c98847085a)) (q (w 0x144c3e1888d132a 0x25ac2219031115a 0x1dbc1414a53808e 0x363c18c87cb0e8e) (w 0x64c3718847085a 0x2540a881250246 0x1f0c4468a530046 0x11c22188ad0a26)))) (q (q (q (w 0x238457b823d126a 0x2654363896b2062 0xbcc435855b2056 0x3614230455b90d6) (w 0x296e504832308c6 0x8ea6c2c3611fb5 0x187a7edc299052e 0x3b8c47e50318aea)) (q (w 0x411622183210e92 0x40ac36390091329 0x18bc31582b6a0a3 0x41661528d85056f) (w 0xf0c3a185e32039 0x1bbc5ba86e71616 0x118c3d283210632 0x3ea40a34d859b0a))) (q (q (w 0x3ea6090870f0f52 0x1182828d05112d5 0x24c282ec4632016 0x3ab45dc505f8dc6) (w 0x11841b18f1e9773 0x1892830c44308c6 0x3fec8285063850a 0x296c3f98d84a0a3)) (q (w 0x24c43c24a5ba0b2 0x1b8c23083210ae6 0x11fa2b9c46306c6 0x15cc3a789bb077e) (w 0x11841b1888b0f06 0x46c073844308c6 0x1a921dfc6730242 0x276c1908b7520be))))) (q (q (q (q (w 0xefc3d2879b0dde 0x19cc090811b01ce 0x15ce3028bf2877f 0x1e163a38931050a) (w 0x11c07386d91159 0x151a2adc55b20a2 0x1bbc3e08b751e3e 0x39c83087a51412)) (q (w 0x3c7e81d88ac9b0b 0xc642ba90630e8d 0x2dd45a384630dc6 0x1bbc50487f70642) (w 0x152c3e587c10f8a 0x39c2218d85084e 0x3d4a2bac1210236 0x41526c2c1210236))) (q (q (w 0x40244ca8f539eb6 0x41464b5902b008e 0x418e27084f11061 0x3972832cffb20a1) (w 0x11a72ec99505e6 0x21ac72e902b1ea6 0x2f1c4b54e5d92d6 0x22b41908268a0cf)) (q (w 0x9a64ca8047126a 0x1a6c2a0809514a5 0x11c074888d115a 0x1a5204ac2f304d2) (w 0x19dc4f590698972 0x35d614a8d74a0d7 0x40ac134855b20d5 0x1f0c4464095812a)))) (q (q (q (w 0x419404a886a84d3 0x1c7c0c740959cba 0x28414181670eca 0x1b8c58587470e36) (w 0x4941908319189a 0x64c42388ad067a 0x265481c888d126a 0x6a4050c0eb01b6)) (q (w 0x59e023811701a2 0x8c4172822b068d 0x1a5431a86410cf6 0x22b419e8c610972) (w 0x40ac4ca816705e6 0x59e08b855b11c2 0x3bac2ff8d9d1331 0x110c26284bb14be))) (q (q (w 0x34408b81a8831f 0x8f413f8e888353 0x4941798b0b15ee 0x6a40c98847115a) (w 0x36c07480eb111a 0x45c4708935008e 0x54452941a982ce 0x110c17987c3111a)) (q (w 0x45c34d8541008e 0x12e4652415182ce 0x28243fb84610c4a 0x10b42a587c10f8a) (w 0x22340c98847052a 0x59c0d481510f86 0x156c81580470886 0x21ac8328e5d012a)))))) (q (q (q (q (q (w 0xbcc068815a812b 0xcf46be415190d6 0x29ac80b8b3082cf 0x17c40b389950cae) (w 0x12e41af8c1b0bde 0x238422189eb08c6 0x1ebc41387a91412 0x65444641a9934e)) (q (w 0x26040d480e902a2 0x22b404281d1207a 0x21ac179896b10fa 0x1a9c2fd8f0a810b) (w 0x1ebc41381671302 0x3a4a0a8c33d134e 0x17c4446869101d2 0x265433b8af71eb6))) (q (q (w 0x238404288ad02a2 0x415c43582f312d6 0x41444b5886b05e6 0x2544bb855b008e) (w 0x9543a44085a056 0x17c4572823b186a 0x1a5434c866b0cf6 0x3aaa0a8c8e1126a)) (q (w 0x3b8408b80d10142 0xc640a884b913e6 0x22b419e8c4d0642 0x40ac02384430d36) (w 0x21404a89770ab6 0x28643582f320ca 0x17c42748a6b0a71 0x54633b8a1d0d2a)))) (q (q (q (w 0x265413488e10cae 0x11c221847b0142 0x2544bb855b2056 0x21683280850a82) (w 0x402a04ac5250db1 0x118c36c851d0a46 0x5145b9870f1412 0x110c0b788ad023e)) (q (w 0x39c49a902b0d06 0x11c82a8047010a 0x109c4fb86a08143 0x15d431590590c06) (w 0x348409084431dc6 0x2820d4c0e70a22 0x11c04280e71e3e 0x218404a88a2810b))) (q (q (w 0xad475a8faf0143 0x1b2c362896f008e 0x3f12118c0852056 0x40ac04282310d8a) (w 0x238c6f28ac084d3 0x3ad40424539867a 0x8c429c855b909e 0x1ebc41387b10ede)) (q (w 0x34f229cc269134e 0x1b8c3a38605050a 0x15d609283210632 0x3ad443282f52045) (w 0x1ebc3ef882712fe 0x14c028847f0f5a 0x1b1422185751f8e 0x9a4118902b010a))))) (q (q (q (q (w 0x11c07580db0312 0x40722bac539022e 0x1b9c3a483630fca 0x118c2a58c35084e) (w 0x36243cd87bf0fe2 0x31841908319098a 0xcf409281231dc6 0x40ac34180470886)) (q (w 0x2c1238dc2690462 0x1f0e21682951ff2 0x15d40c4871b0ab5 0x3ad443745398a72) (w 0x21481586c50a72 0x25fc0f48d7c8a73 0x30d421387311e22 0x1f0457f854b1d82))) (q (q (w 0x28244dd8a7d13b6 0xcec82241e98f36 0x276c3e5831916aa 0x1c3c38687171fe2) (w 0x118c3da80290296 0x3b8c0fe81a903d2 0x348408d81210886 0x8c4134853901ce)) (q (w 0x27b43b141e9808e 0x11c22181e906a2 0x3f7469041e984d2 0x21481586c503d2) (w 0x11c134853901ce 0x8c6758896483d3 0x9a60f48e1b0109 0x14e63b1879d07cd)))) (q (q (q (w 0x26b415d866b1945 0x316c77542bb9412 0x1f042adc47f1d5a 0x15d628984430f52) (w 0x152a38dc4e10d29 0x2ea398c61d166e 0x298423049ed99be 0x294e60f888693ef)) (q (w 0x117434c85df1019 0x16f45744a618972 0x19cc7754ae98c9a 0x367c3d48c9f0e9a) (w 0x2bde2b58443134e 0x276c240811717f9 0x8da57fc9bb14fa 0x306e31582a51dd6))) (q (q (w 0x1aec598c41d1661 0x6ec5b74c4d8cee 0x20a4717882096df 0x1a6433585df0d42) (w 0x14445b784b90d2a 0x18bc5334b6f81ce 0x2e9e5d389a698c3 0x202a5b0cb61028d)) (q (w 0x1e943d086ef0fa6 0x329613982e09947 0x202a6cec4a90501 0x26b441384631ade) (w 0x1bc03686ef1412 0x2e9c3d887a90f5e 0x367e07384430902 0x1dcc18486f302c9))))))) (q (q (q (q (q (q (w 0x1ed41b382a5017a 0x1bc0368a0908c6 0x131425d87b10f52 0x110c4f58481174e) (w 0x2f6073903b0a22 0x17945fb82a31591 0x1e6c6518a7d0ffe 0x29ec40541658ad6)) (q (w 0x37962e186608de7 0x314c0368427192d 0x5244f9854b1d5a 0x1ec438b80e50886) (w 0x14444d389bb0f7e 0x3ac46b8b749c5f 0xe4347818291af 0x3c4201cc58d0b12))) (q (q (w 0x181451e4e5d9ee6 0x318446b4e93884e 0xe246bc0eb06c6 0x163201cc37301f6) (w 0x24da755c5891f26 0x75c2c64ee180fa 0x183c2d74f1f86e6 0xdcc0e88e329ee7)) (q (w 0x29f44ed897e9c67 0x118462c880a92ff 0x202e52e8a09135a 0x63a62cc03d03bd) (w 0x6ec53383630dce 0x11620c7c4430ad6 0x7bc7b94f938956 0x2b7a0f7c6530476)))) (q (q (q (w 0x2544564adf86d6 0x3f1604a88989ee7 0x3ada805cfc11159 0x21c770502380a6) (w 0x40ae5aa82be9dc3 0x1182828c0e71a51 0x40ec45250579946 0x1eb43ef89dea0cb)) (q (w 0xc1c5638b350f7e 0x299a183c4431616 0x131418381bd06c6 0x3b8c69481210236) (w 0xc1e2b584431a42 0x39c7e0880b0e1d 0x281c56e506b8886 0x2de05b805301da))) (q (q (w 0x3b633c84e90d2d 0x225a836d03b112d 0x41c6481906f812a 0x1a9435083370c11) (w 0x3e161118f848c13 0xc60c180310499 0x122a126cca312f5 0x934562860d1946)) (q (w 0xe2479350738c9a 0x313c31e8b410b7a 0x177c678869312f6 0x1e9439b864d20e6) (w 0x12c08d8a5a989f 0x2d040dd820d10c2 0x24944b3829115d2 0x1444290851b12c6))))) (q (q (q (q (w 0x11fc2418507189e 0x1e9439b86830886 0x21ba839c79b1376 0x41d64b78ae920a2) (w 0x2ba483bd05110c5 0x33c42ef905712c6 0x1184627850720ea 0x110c82b4c4f8886)) (q (w 0x110c2888d28a0af 0x2d042de8f26a0eb 0x415c2ef86930c7a 0x11843d287370c9a) (w 0x41da793c37d0886 0x41de4b18ae90a22 0x11848398c4f1e4e 0x2ba44374c4f8886))) (q (q (w 0x41ce5748e7a9e4f 0x26ec23f9023134d 0x2b142838b030eca 0x3c9c626860d0666) (w 0x62432685930886 0x2ba47dd4ac587fa 0x2bd43d38480a047 0x2c6475b805500a6)) (q (w 0x41e628881890522 0x41e483dcae91f5d 0x41cc1fe8ac52046 0x110c07380eb01b6) (w 0x3d52562cc4f0b26 0x313e4c2893d131e 0x18bc6278a4119e1 0x1cdc0dd89f70632)))) (q (q (q (w 0x1e9419087a10fa6 0x46c4528a4188c2 0x1c5c81d81451912 0x313e22184610f4a) (w 0x27dc15288d71481 0x192c7504a418376 0x313c520897b10c6 0x592627d0750886)) (q (w 0x27dc2fe862b054a 0x25940dd8a4111ae 0x313c4b1892512ce 0x21920b2c44308c2) (w 0x1672627cee71d42 0x21ba3eccaf50fb2 0x3b9e0738ea19d46 0x1f5c0f386f50e41))) (q (q (w 0x177c6d78b7f1af6 0x15ac1488ee719e2 0x62406d80eb189e 0x3eba390c1bb01ce) (w 0x1c863908c4f9d46 0x832839cea310c9 0x2dc37a89a70f4e 0x2c6469e87c30702)) (q (w 0x41cc2b582910bfa 0x36c07584430a22 0x313c0dd80e70312 0x3a8c7dd40b78e42) (w 0x13f45628165016e 0x93205bc4b909d2 0x59634c829f0bbe 0x1a540b286791589)))))) (q (q (q (q (q (w 0x41da0b2c44308c2 0x29ec82b424d8886 0x30c20b2c165049a 0x16f440580bb0fe6) (w 0x18f433b896f0522 0x1c8634c86950bbe 0x41944314ac58886 0x2b16562896315d2)) (q (w 0x1744301876320c1 0x177c6908b6f1946 0x310c72e4b6f8a22 0x1ea43f98f2315ba) (w 0x624148880b0e6a 0x110c26284bb16de 0x2dbe2ef81bb0b26 0x7842fd83331e49))) (q (q (w 0x2d0430f89150d4a 0x1cd43d487f31042 0x24944b382911016 0x18f4320866b16de) (w 0x110c34c86950bbe 0x32243da46a58d06 0x20a441087171412 0x18f433589ec96df)) (q (w 0x46c5b7869513db 0x144443180bd0242 0x24a44b185bd15d2 0x110c0b28ac50d4a) (w 0x63a05ec0b702de 0x1f340f387ff054a 0xa442b58daf16fe 0x25bc4c2893d131e)))) (q (q (q (w 0x1a542ef866b0cee 0x29040dd84430d32 0x27c44bd41658886 0x39723ffc165031f) (w 0x3c8c56e8c431716 0x1ea43f988210ec6 0xa444058ca30e6a 0x110c28884c50976)) (q (w 0x1fcc30f4ac58376 0xa442fe880b1863 0x19ac82b8ac512ca 0x110c34c86950bbe) (w 0x177c3358ab6958b 0x229255bc6990d2a 0xa4472ec5fd1a7a 0x2b14830c96312e2))) (q (q (w 0x2f605b80bd0ffe 0x3c8a3ffc9f11e4d 0x1f3400087371376 0x41e45308a5f0fae) (w 0x144455b85d10c06 0x62406d80eb0886 0x298614881bb01ce 0x180c684cd090c45)) (q (w 0x14441489079084e 0x1ffc530907a9e4f 0x1ffe07385932046 0x3a8634a86771d41) (w 0x2dc05e89f11dcd 0x29842fe8ab69dcf 0x418462785110522 0x2dc05e87ff1dce))))) (q (q (q (q (w 0x2f616a85b2816f 0x224467885df1945 0xc8c44247ff8646 0x1c82627c7ff14c3) (w 0x110c62784610972 0x258c57d88848e43 0x110c627872115f7 0x3b9e19188828e43)) (q (w 0xc8c3525023a0ea 0x932352d0230972 0x1a944b188850992 0x592126c0b70e42) (w 0x313c2308afb0972 0x12e456241658886 0x2212352c1652046 0x59435289632072))) (q (q (w 0x3eda0b2c0b7049a 0x2de05b81651d46 0x13d4750906b1161 0x13d40c784f513fa) (w 0x1cbc3c0842e82cb 0x11841ee80710c06 0x2d04106861f03d6 0x3ea46518fed0d3e)) (q (w 0x202c2ef87350fe6 0x6ec14884430d32 0x202c2ef8c30831f 0x110c2fe824d8d32) (w 0x19e47cf46a58522 0x65434a8bc70446 0x1a940c7872190ca 0x63e0b284f50a82)))) (q (q (q (w 0x229404a8eb110c5 0x2dc0b28df3031e 0x63e30a879082cb 0x2b1a397c323110d) (w 0x3ea47ce84c31c2a 0x19e4448898f0f52 0x110c34a89fd1016 0xd8c3b1872f0972)) (q (w 0x29043ff846306c2 0x12e475084431be6 0x1ffe6f984431482 0x1c5c7588fc110c5) (w 0x110c23087a5114a 0x1ffe3ff897b1faa 0x37441918ac9110d 0x1f4c2e785e51682))) (q (q (w 0x328c15282a30e6e 0x27dc46b87a50f42 0x1cba405c1bb08c2 0x110c40584b90d4a) (w 0x5943ff8df314c2 0x2f1c7c24165816e 0x13d443781950d2a 0x13d40b280e713e2)) (q (w 0x13d439046a5816e 0x1ffe5e18dae8e43 0x24c433582a31aa1 0x177c2f286911592) (w 0x79c37187ff0b9e 0xa442b585fd1ea2 0x3eea348c1890376 0x37cc39086911d62)))))))) (q (q (q (q (q (q (q (w 0x3ac22184f50d4a 0x2dc0b280e701b6 0x1a447588fb68d23 0x215205bc0b702ca) (w 0x1a4683681659d46 0x254352ceb110a9 0x1c866ef8903112e 0x26ec1e1836319cd)) (q (w 0x148c06c8c9f0576 0x47c387870d0a3a 0x110c44b8fc10db2 0x1a942b588ed11f6) (w 0x1c8443b8df311f2 0x36634888f511ee 0x2dc06c80e702c9 0x22c46fc86d8816f))) (q (q (w 0x2a6c7e540d988f6 0x5965098e630f6e 0x363c51e80a30f89 0x212c744842d0672) (w 0xc8418c81650326 0x12ec17b88b11bf2 0x3b344c28a41098a 0x24f44c780d910de)) (q (w 0x110c23d8b3d12de 0x28e36286cb0d06 0xaee64d8afd190d 0x6a41a7835514cd) (w 0x144422181bb0576 0xd5604a88a50353 0xcf41908d890ec9 0x213a28ec5111582)))) (q (q (q (w 0x131425d851d1d9a 0x14440dd82bb20ea 0xd5422181890522 0x30b419b8e868d23) (w 0x1d4c4dd8d890fa6 0x179460d82bf0e9e 0x3d443ff836303ca 0x110c2b585fd14ce)) (q (w 0x131428882bb0522 0x1a960dd90750976 0x12ec28e8691114e 0x6ec83a82bb098a) (w 0xa440c485110886 0x39744b8469186aa 0x1a4443187219d9a 0x35ba1aac3550522))) (q (q (w 0x1e6c15b86ef13b6 0x415c4fb88d70f4a 0xade0dd844308c2 0x20a40f087371681) (w 0x1a463208f6b05ce 0x1e12405c0711965 0x1e1608d81210dc6 0xd8c6568aab08c5)) (q (w 0xa8c190878491af 0x1ee41dc8a5b077e 0x48408d888b056e 0x259c49286831b3e) (w 0xade221829111ae 0x27dc5048fa920b1 0x146c290844308c2 0x1fcc4d68c948773))))) (q (q (q (q (w 0x146c1dc89150e8a 0xadc1dcc6830a42 0x6ec1488967124a 0xefe3718faa856f) (w 0x1d3c15f82a504ad 0x176475c42578e66 0x179412b89db15fe 0xd8c1b081e703ca)) (q (w 0x17f45338f510ffe 0x3b3417b89650ad6 0xa440dd82b710c2 0xd544b1892512ce) (w 0x1b2c221816f0146 0x313c580896e8147 0x21347668886856f 0x21ec44281a90d4a))) (q (q (w 0x28c15b8ee72072 0x2dc36286cb0886 0x2b0c7d0827e8147 0x212c22e85e51d12) (w 0x64c4d6857b0af2 0x26140b285750ad6 0x3b3417b88b11bf2 0x22444c7886f0376)) (q (w 0x110c23d8b3d12de 0x3a436286cb0d06 0x39c0c480db01d6 0x180c6b187ac82cb) (w 0x3f1c52f8c350902 0x39c0c484430002 0x3c8a0d4c4bb0a22 0x3c8a15bc7350f52)))) (q (q (q (w 0x20a441187371576 0x15d6302903e86ab 0xc6431383550d42 0xadc4d6857b0642) (w 0x131425d851d0352 0xaec148844308ba 0x39c0c485110376 0x2bdc15187468353)) (q (w 0x1b8c7e381e50bca 0xe0469e8f510ffe 0x6a47938b190bfa 0x3ac22185110576) (w 0x6ec073818901b6 0x7941df41a98522 0x17f415bcf5103ce 0xa440c48ecd12ca))) (q (q (w 0x6a47d786cb12ce 0x36c07580e70d96 0x3eec14887208353 0x28c0b281a912c6) (w 0x274a051c0b70d96 0xbdc47c85fd0f86 0x1eac83888551d9a 0x23d481c887708f6)) (q (w 0x64c6ab41659206 0x23e42fe87c31066 0x39c42a8ecd05ee 0x40e443b816501a2) (w 0x28c47a89030f56 0x11ec05b86cb0d8a 0x1f046448bb88147 0x2824090811b0e2e)))))) (q (q (q (q (q (w 0x110c2308b730f4a 0x59616d886e816f 0x34a20d4d0691a51 0x38040b243558886) (w 0x19446f2451d8b86 0x3644b747218146 0x18823c2c6cb0d8a 0x177c31047ad84ce)) (q (w 0x1b143c281648f73 0x213a3c2c0a30e42 0x39c28e49d385b6 0x59228ec7850146) (w 0x1e14073851d0d8a 0x1b14700451d8146 0x1d8a4fbc5c30f0b 0x29062218351161a))) (q (q (w 0x17ec2fe8d9910c9 0x298616d885494b7 0xa441a58c8920bd 0x2e9a54dc7170ede) (w 0x3582555c12100da 0x3f1c37184811262 0x62406d80eb0886 0x80a562c51101ce)) (q (w 0x1440248add0f4e 0x34f4562405180a6 0x274e07389d28f4f 0x1ed46c281b91965) (w 0x326c54d87a508c6 0x131408d832116de 0x110c8288aab1a42 0x1ed61488a410a22)))) (q (q (q (w 0x30d43e28f7d1c7d 0x41147718d290fc6 0x110c19d86f10e92 0xc8452085110d06) (w 0x34f44274a9b8632 0x1ed414882db14b6 0x297c69447b58ae2 0x2aae54d87490c06)) (q (w 0x1e6c0a58d8508c5 0x2b1e69084430e1a 0x2a6a57bc3211b11 0x29041908349207e) (w 0x23f254dc33b066e 0x2a6c57b48fd8e92 0x414477184c5158e 0x298452085110886))) (q (q (w 0x1ed62b887b511f6 0x144422183211555 0x290619d83371482 0x1f92050c2db0141) (w 0x2a6e71e861f07be 0x28636587b50141 0x1a9c74a833b11f9 0x26ec3d787bf104e)) (q (w 0x34f456280510902 0x296c15e83210632 0x62422182db10ce 0x1ed6148851101ce) (w 0x1b8c7d586050f4d 0x39c0c480db01d6 0x17ec69e47a78642 0x39c3da8a609557))))) (q (q (q (q (w 0xb6c7d747b58142 0x1c8436580a10f6a 0x6a2050c0a30a3a 0x2db448d86770886) (w 0xa7c6ce86948147 0xd2c1998da7189a 0x28a0d4c64b0cee 0x3f0455340a38142)) (q (w 0x11843d287171132 0x243454586950972 0x246c33b84430146 0x222c24040a38142) (w 0x151c2a584bb186a 0x1d943b689bb0f8e 0x244c22181a901ca 0x3a8c42b41a9920a))) (q (q (w 0x2db414881a90a3b 0x28c050891b11d6 0x19dc5488fb68353 0x6a44868a8b05ee) (w 0x28e050891b0146 0x24c20d4cfc50a39 0x4fc1a586e31e56 0x38bc3b6873b0242)) (q (w 0x1a0c7f080d701ca 0x226228ec5110522 0x1ed649787219a7a 0x6a428e885715d2) (w 0x6a614889051226 0x24347588fc510ad 0x3edc27a8ab6958b 0x3e4475888eb0522)))) (q (q (q (w 0x24346f9892f158a 0x28447580a30352 0x1b147e2891a8147 0x1ed45538c1e8353) (w 0x243414881a90f6b 0x6a6362891b0d96 0x244c0d4851d0f69 0x1b2c4868291120a)) (q (w 0x5620d4c6c51236 0x14760c98a1315d6 0x28447581a90145 0x28e0ca85668143) (w 0x2a6a0c7cc4d031d 0xa443d087f70642 0x148428d905d0353 0x2a6e74a905c8f6b))) (q (q (w 0x2ade64d8a2f1885 0x3eaa562c9af0d3d 0x183c4654ac7850a 0xabc0b5831695d3) (w 0x17bc11d8a6b1062 0x238457486970be2 0xce4822416b8cee 0x1f1c3b58af78696)) (q (w 0xc64289873b16be 0xce4376827e95f7 0xa941b186f48ddb 0x297450482bf08c6) (w 0x1bb4744834b0ece 0x2bec5a0820d0096 0xa440dd83212076 0x5aa37ac4430a26))))))) (q (q (q (q (q (q (w 0x25dc2b685b91b82 0x144c69484b90dea 0x24d44c38593115a 0x245c47f8323111a) (w 0x3d3a37ac0a10886 0x2641fd4afb8bfe 0x17bc1b584fd0872 0x1dbc3e38af695fb)) (q (w 0x177c30f87fd0ff6 0xc8418c869715f6 0x34a477184b9098a 0x1bd44c088ad0a26) (w 0x245c49a89870886 0x19dc05088ff0522 0x419c2b190488deb 0x13844fe45638ac2))) (q (q (w 0x41547ad896a95ef 0x2844ca89170dea 0xc8402586ec8deb 0x1cdc1a58b41041a) (w 0x2c060dd82910ede 0x316c61a8ecb0001 0x2c043d887cb1b1e 0x261c22188ad0a26)) (q (w 0x5aa000c593126a 0x15b42dc8dc119ae 0x265447f800112ee 0x28448b80e9111a) (w 0x26ec3e3855a8003 0x144c22187330e76 0x156e15e8f8082d7 0x44c088ad02d6)))) (q (q (q (w 0x23fc1488935130e 0x245c37a80db01d6 0x13d42b140018142 0x44b586c7032a) (w 0x39c074886b111a 0x28448b89950dea 0xc642ba824c8003 0x12e426284bb0642)) (q (w 0x936148844320ea 0x14446f38bd717e5 0x16e432d88ad067a 0x261c12689770ada) (w 0x15043688291126a 0x2904734424d8d36 0x144412689810d4a 0x9361488935130e))) (q (q (w 0x181423f853b1ee9 0x1ec43fe88290ece 0x110c580834b17e6 0xc8419e85250522) (w 0x164c49a89870632 0x23fc000853b915a 0x54a2b1c0a1122e 0x1a961c883a11d8a)) (q (w 0x419c34a822319b9 0x25ac435819509ea 0x16b466a879a8deb 0x21f41af86a508c6) (w 0x196c2dc856d1d56 0x3ec602858c8d4b 0x13d40ca86a506e6 0x21ac82a85b90ada))))) (q (q (q (q (w 0x22b42928095067a 0x25ac221856312ee 0x245c47f8001049a 0x46c1df45638142) (w 0x3d440f281e71b3e 0x299c1b182910bfa 0x1a960dd84430ad6 0x21ac35283230771)) (q (w 0xa440dd8987126a 0xee605088ff122e 0x319c74a85d91ec5 0x4f412b8a7d13b6) (w 0x17942f183630772 0x3d443ff8a6703ce 0x261c22181bb0ad6 0x245c1268291126a))) (q (q (w 0x158c4c085fd11fe 0x1ed212bc0010142 0x6a21dcc6830886 0x276c23f8e9506fe) (w 0x6a62fe879b1376 0x13642f68ab31d29 0x24c437887870fc6 0x79410546a58676)) (q (w 0xebc3f1806b0de2 0x11fc30f837d0bda 0x109439b8abb0fee 0x2e3c4148823104a) (w 0xd7c1f086a51afa 0xee40d4846308c2 0x110c19183210632 0x95c2fe82910d06)))) (q (q (q (w 0x261c12685631302 0x448b88ff126a 0x31443d841a98142 0x110c3d380510902) (w 0xaf42888291130e 0x245c00088ff0352 0x2d3c01d40518142 0x60c0a98031011a)) (q (w 0x1bd401c8eab10fa 0x14ec4bb856d0b72 0x13d4068800111fe 0x21ac028896b032a) (w 0x6a4074888d01ce 0x38f2018c0a1122e 0x25fc3fe85071b86 0x156c56487330e6e))) (q (q (w 0x17f414883210632 0x13d40ca80311302 0x21ac446805112d6 0x39c07480eb01b6) (w 0x24d44c380010352 0x605088ff122e 0x1162018ce89108d 0xc5c01cc0cd096a)) (q (w 0x375a01dc2af15da 0xaa40d040518a6a 0x3a63278d54819b 0x2fa20d0c6591941) (w 0xd4c0b141a98552 0x9362248e9882c7 0x3cea12bc6571e05 0xd4475b42bd8cba)))))) (q (q (q (q (q (w 0x12d60738fc68773 0x2b6229dc2f52069 0xd447884563869e 0x17a62e785e88d4b) (w 0x3baa1e5c5cf0795 0x174457d46f586a2 0x1ed62248ee28f4f 0x24523f1c34f1f0d)) (q (w 0xac2ad49159886 0x161c1278e088057 0x190434b864708ee 0x42c16684fb058e) (w 0x18d427686948ab7 0x2b822c3c6cb0cca 0x47c6bc4a41952e 0x1f8e62187e2952f))) (q (q (w 0x284559c2f1183d 0x2b863658df295b3 0x1c54331876d14a9 0x2be452181450f6e) (w 0x132452f88911116 0x25bc183850f016e 0x263c49e82f1056a 0x2de221829111ae)) (q (w 0x3d9c2648df91a51 0x110c23d897b016e 0x19446aa896f1206 0x36443740b785e2) (w 0x25bc05b82db01b3 0x194417889851aaa 0xc1e1788858816f 0x2de56c80a1016e)))) (q (q (q (w 0x235e7af8a0b14a5 0x2d341998e69114d 0x144481d8d21022e 0xbc446b886494a7) (w 0x1ec5d783ae91af 0x20ac21287eb06be 0x1f0c71e8a9908c6 0x2bfc2fe879b0fe2)) (q (w 0x194417884431416 0x29e252fc5110552 0x2341af8425182e 0x1fc441684631c7a) (w 0x17f457f87c30f36 0x20b628884431416 0x221457f87bf16d1 0x235c52f8f5f105a))) (q (q (w 0x20b628882f10886 0x2eaa46bc2db10c9 0x198c03d80a7172a 0x2bf407687eb1cf6) (w 0x21342ef84251532 0x20ac5b4861f1c7a 0x2bfc3e187bf0fe2 0x1a6c221829114b6)) (q (w 0x235c16d82f10a22 0x2592053ca53105a 0x3554451482b9aaa 0x254053865105e2) (w 0x38f45188bf6905b 0xebc173842503c2 0x1fe45d7811100fa 0xb1c61780f106be))))) (q (q (q (q (w 0x15ac154845b1686 0x194433385c312c6 0x21842fe8f5f05e2 0x29c415882d1aaa) (w 0x110c178865115b2 0x23d2053c0b70142 0x21547e68eb11416 0x28415a80a720de)) (q (w 0x407c2d640a7816e 0x7a64c781e8816f 0x386c36280d912dd 0x413436281e881b3) (w 0x1b2c70d40d981b2 0x11a06cc0a701b2 0x23c7fb40479226 0xdf4504884308c6))) (q (q (w 0x8dc4108425085a 0x17544be8c9b1c82 0x3be413485110886 0x17242888d21022e) (w 0x25604a88a30d36 0xbd404a86cb034d 0x219c13440958b92 0x2543288de1034f)) (q (w 0xec204ac0d9014e 0x170c4bd40a78716 0x7a6292816681b3 0x265211bc6790e35) (w 0x1c6e04a886b1ee6 0x20ae31a864105d5 0x2544c380850001 0x210e2fe87fe905b)))) (q (q (q (w 0x235e30185fd0771 0x1a9c18d83270ae9 0x1ebc26984c3104e 0x130e221848113d6) (w 0x235a269c2450c3d 0x282423f846306c6 0x1d9c09281231376 0x2fcc1a584c30eca)) (q (w 0x261c22188ff0522 0x2144ca833d126a 0x22b47af888d130e 0x48e04a882d0e36) (w 0x15b42dc865b016d 0x17f43b289811376 0xa445f9834b0bf6 0x48c4bb8c0911fe))) (q (q (w 0x22b44ca833d0886 0x22b42928095105a 0x5205bc095132a 0x32aa091c4370862) (w 0x7e434b856f1f26 0xb1449b81d3049e 0x300c1638e8101e2 0x47c43582ef1ede)) (q (w 0x116c23d82a9115a 0x19dc416809511c2 0x37f2092c117016e 0x21aa261c6c30666) (w 0x13244468f5f2076 0x144c41684431a52 0x21aa38dc095115a 0x3fba36cc0950db2))))))))) (q (q (q (q (q (q (q (q (w 0x2fbc1628a1d1866 0x23842b886d905de 0x1b1c41682a9012a 0x74c60149eb816e) (w 0xbbc0d4887d058a 0x23844f589770db2 0x2dc41682a9012a 0x2c8c1778ed68db3)) (q (w 0x1a5425c8a1d049e 0x1b6428386bd14d6 0x1c6c4b586c71522 0x23842218657115a) (w 0x25405b8677105a 0x2544c38085024a 0x2de52e902a812b 0xd2c58087671052))) (q (q (w 0x4960dd833d0522 0x2da36cc2a91849 0x2de3b2876713b6 0x2a6238dc5331a9d) (w 0x27ae068882d85e2 0x282505c0711695 0xeca050c09513d6 0x1d6a4f5c3730b86)) (q (w 0xd2c13e8287193a 0x7846628202850f 0x4fc09082eb0dc6 0x31ac1434a1d822e) (w 0x3847f0876d104e 0x254341886b01ce 0x38628888ff130e 0x4143cf970129)))) (q (q (q (w 0x25ac4ca80e114a7 0xc1c00040e18142 0x110c6bc4a5b81c2 0x343c2d18d1e94bf) (w 0x93c65581dd0bee 0x60434b819f0072 0x22b452f84b91df6 0x11ec43586772026)) (q (w 0x3fcc382809d08b6 0xaa452d809501a2 0x22b20cfc0e10002 0xe40c084b9152e) (w 0x110c0cf856f0c92 0x116c23d886b0cee 0x3447f98705013a 0xaa432b8a5b012a))) (q (q (w 0x2ba204ec0e10002 0x15b401d823b0b72 0x2e7c64b419f94d6 0x5ac7ef84bb098a) (w 0x394221811f152e 0x67c4c088ad01ae 0x25422d868308f6 0x238449a89870cee)) (q (w 0x1c140d9809d03a6 0x404a80d110d6 0x27652d88ff01c2 0x386216868d14e9) (w 0x54a04eca530139 0x18346a5416b8102 0x25aa0cfc56d0b6e 0x2dfa04ec09d14b6))))) (q (q (q (q (w 0x47c603468d8bbe 0x265452dc8ad14a7 0x13d434a8f5b0cd6 0x254221886b1fe6) (w 0x414380a1013a 0x17d62fa89a6850f 0x47c292833d0696 0x1b1c4ca886b115a)) (q (w 0x27414388ff0522 0x25d44e3409d8142 0x3447ae809c8143 0x69c000c001012a) (w 0x2740738046813b 0x2023c001012a 0x252023c0471d6a 0x11e00080471f62))) (q (q (w 0x1d2204ac5f71cdd 0x204ec28d050a 0x60238987010a 0x45c023c0e70289) (w 0x69e1fe83b8810b 0x17ec17583330d4d 0x45c2d885b30c8a 0x276c56e848106fa)) (q (w 0xa1e288865b1376 0x1a521fecc690475 0xabc0f749758c7a 0x7cc5358d2d0c8a) (w 0x29e613b8ece83df 0x38121c2c77f0709 0x23c43e58a918376 0x13ec2a389451212)))) (q (q (q (w 0x47c4e74ad98972 0x26b43794afb9f82 0x1c3c80546f394ba 0x3132586c4ed0de6) (w 0x29943068389017a 0x19dc14f869509d2 0x69a05ecd8b0cb6 0x2b6458c8a65054a)) (q (w 0x242425c84e909fa 0x27b20d3c5110002 0x2d2e37986951042 0x2d2c56c8631034d) (w 0x21fc05e89510a22 0x32cc191806d00de 0x242447881bb0522 0x42c98945129a))) (q (q (w 0x265408b8690834f 0x1a543878677028a 0xc8c44684fb0de6 0x23fc4bb8ffb122e) (w 0x196c0d386610602 0x1a464e78144834f 0x25442888125113d 0x253448488f10d8a)) (q (w 0x42c989451292 0x297442249cf834e 0x47c580870f0f62 0x6ec6fc88b11f82) (w 0x164c23d897b131e 0x2de05b834a908b 0xa9408d8cb1057d 0x331449880b695b3)))))) (q (q (q (q (q (w 0x2d2e0dd83190642 0xf04561832309b5 0x1b8c1a883530776 0x2d2c036806f0f0e) (w 0x2b6414882bb1966 0x144400086830376 0x1b8c19d8faa8577 0x1b42888ad9016e)) (q (w 0x15cc3a343bb80de 0x46c34843c19262 0xc641e045738896 0x1bc1dd81b50dc6) (w 0x14442b9829100da 0x1db456088a48777 0xf02348c2910e2a 0x52a5a5c3190642))) (q (q (w 0x24a44b986910776 0x225a348c8450576 0x9c05b8845867a 0x5125a7c7ab1206) (w 0x48402689b19362 0x2d2c5a786e2809b 0x1eac48188fb11da 0x26ac40e8b74969f)) (q (w 0x2bec44b481d8c62 0xd247d586e3103a 0x23ec4768b4f050a 0x1eac02689030ae6) (w 0x127c23f404d88f6 0xd263bf874b0842 0x1202210cac71695 0x1d2c1a4849f0242)))) (q (q (q (w 0x152c21384210693 0x26ec3e585471d82 0x1340a5870d0e2e 0x23ec47b89030f56) (w 0x11ec362869111da 0x2974709404d8b26 0xd2c12f8af48d23 0x1a443b38735103b)) (q (w 0x1bc2ef86e31f56 0x2b64659899b00da 0x6ec1488b4b8cee 0x24d447f89770da2) (w 0x1362a0804d130e 0x2fcc3b288d714a1 0x61446bc5110696 0x246c148806d00de))) (q (q (w 0xf04213834894a3 0x327451585471d82 0x276c3fb87cb13da 0x1c4c38b81b71376) (w 0x29440a58cb30e1a 0xa4448289130b26 0x1b1448d85110ae6 0x13448b88eb121e)) (q (w 0x1a42026c1a7139e 0xd2c1e187670bc6 0x1084498851b0a42 0x24944b786e30dce) (w 0x69e190829112ce 0x10f40cb8e790841 0x211c44686e309da 0x261c49a894d132a))))) (q (q (q (q (w 0x1b403781a715c2 0x2b644058cb30646 0x69e14880010376 0x273e4bb8ae112c5) (w 0x250a4f6c6911861 0x29464a68a2b95c2 0x27fc4b586c71619 0x44e781a714a2)) (q (w 0x1b2c33049cf8cb6 0x2c364bb896313ff 0x2d3e47f89ff11e9 0x273c48b89ff1219) (w 0x13632d804d169e 0x6ec1488b4b1329 0x24d44a689770576 0xaee00085bd130e))) (q (q (w 0xaec4e7c5bd11fd 0x2d2e2de89168577 0x3d4c0d342bb8576 0xaec2de897712d6) (w 0x1360268b4b139e 0x28b2025c04b03d5 0x276c62082bf0c32 0x1ccc39b8a5d0d22)) (q (w 0x8320d3c1bb0e6a 0x69c0f5cb410096 0x8a438087610e56 0xc6419080b70676) (w 0x2de14881bb024a 0x12e380872b0095 0x21ba05bc511016d 0x13ec05b8125881a)))) (q (q (q (w 0x21744338323109a 0x12a05bc5930002 0xd2c18c832104be 0x1cd45a0820d0522) (w 0x13b4379804b8ece 0xa4405b88610d96 0x218c433885d0376 0x134435885710aa)) (q (w 0x3532026c0010b26 0x3aac127868f007a 0xdbc55886610b12 0xc8c05e887e816f) (w 0x2f62db80010d8a 0x1f2c1908e9511f9 0xcec386871713b6 0xeec5f9814b066e))) (q (q (w 0x2f44a881a78a22 0x2dc48e89490522 0x16dc326856d0002 0x69a05ecd990bf6) (w 0x2dc52841a78522 0xaee2db864d0ada 0x2f60268001017a 0xeee576844f1061)) (q (w 0x16b411d83890cf6 0x2b7c32d88e11196 0xdbc2c48ab1049e 0x8ea30cc5b90ada) (w 0x19dc5748dc10776 0x18642fd81a7132a 0xdbc5588589049e 0x261c2b685b915be))))))) (q (q (q (q (q (q (w 0x44a688e1126a 0x3aac01e8d5e834f 0x15b42dc836f1562 0x25340d3896b0777) (w 0x2f602680bd0002 0x69e27284f71f4d 0x186632685b7016d 0x405e88ff11e2)) (q (w 0x242205ec04d0ada 0x405e89170c32 0x217205ec04d0ada 0x15b405e886b0c32) (w 0x152a026c001009a 0x114452b40bd9ff2 0x26740a2461981ee 0x144c08f854b0d1f))) (q (q (w 0x23f601e84788e57 0x393a4e7c3790dae 0x1b9c61a4a518f8e 0x102620483b89697) (w 0x24c4563cac70695 0x120c20383b8969f 0x15b42dc8ab096d3 0x2a742928d6696db)) (q (w 0x18141a48faa96df 0x366c2a38ec10a96 0x276c14387cb1432 0x51438687171376) (w 0x254477c8511022e 0x250c2df82f514e2 0x164c48e8949129a 0x41521a4c1f30002)))) (q (q (q (w 0x14ec2464b75979e 0x22b4246c1f305ea 0x13ec08b811f16ea 0x2dd65e78ffa8a77) (w 0x196c2dfc5bf1d49 0x1f2c72788ad16ff 0x12e429d81450e2e 0x38ec17a88ac8a77)) (q (w 0x2e563208117023e 0x1c344dd89db119d 0x2e545e78995028a 0x25d434a8b750cee) (w 0x30d2467c1f30cb6 0x8a466549758946 0x8641b488d296eb 0x6cc04785c10762))) (q (q (w 0xdf415f88471c6a 0x26dc4e88425085a 0x1a5c45685131b1e 0x26ec3e586d10cee) (w 0x404c0a2870d0e2e 0x7cc29d88cf16fe 0x20c21a4c04d0692 0x402a29dc4e509ee)) (q (w 0x2c7c24648cf979e 0x1d5438a88cf2016 0x25aa1a4c04d0692 0x13432d83490b7e) (w 0xd245bf89168693 0x1b2c5e74349809a 0x19ac54e8994891b 0x2534276869513fa))))) (q (q (q (q (w 0x3f0438689db0002 0x1c322dfc48d115a 0x14947e08afb1346 0x1b1c4ca88ad067a) (w 0x1341a4848d0b7e 0x139427b8fce8693 0x27145b5448d89f6 0x1a8419985fb0b66)) (q (w 0x144414386291356 0xa1e4ed89bb0cb6 0x16fe27684f510fd 0x1d1a350ca791e15) (w 0x15ea467c31b064e 0x8847d548d38052 0x268e3718221969e 0xccc2da86451a59))) (q (q (w 0x28644d5837d0bf6 0x26ec4ed8481090a 0x2dfc43549c58cb6 0x2002026c04d0692) (w 0x3dc49b434981ee 0x2bee27d869494f3 0x295a58fc0d1120d 0x3c925a7c4fb11aa)) (q (w 0x18f4320866b19be 0x19ac4dd89db196a 0x25ac58f804c8c83 0x6c00f8356963f) (w 0x2dae1bc837507ae 0x354071806d1345 0x458f894c972b 0x7cc3208afa963f)))) (q (q (q (w 0x19cc52d46418a22 0x884213874b0892 0x1d943df8ec10a96 0x261c49a888d0c82) (w 0x2c7c02680df0a22 0x88480081488c83 0x38c3b2870d172a 0x47c5b74a5b81aa)) (q (w 0x296c4dd89db115a 0x19044c3893511fe 0x1906000894d009a 0x35407181211345) (w 0xe4432188c09347 0x22342e0881314ae 0x13406f80d111c2 0x2c7e320869b0da2))) (q (q (w 0x34b43088b970129 0x190c22785b51062 0x7e41c883690c8e 0xeec40984791826) (w 0x2c7c18088e10cb6 0x1a6c36885bf01a2 0x402680df0c82 0x254000894c812b)) (q (w 0x2a437f87ca812b 0x286403684088777 0x245a204c149090a 0x2dbc4514095812a) (w 0x18465bf80948b7f 0x39aa320c6cb120d 0x1bfe0a4871316be 0x26ec06886410b7d)))))) (q (q (q (q (q (w 0x6ec4b145bf93b6 0x2c3258fc5b7041a 0xaee58f82bb1e1a 0x4fc4d18769159e) (w 0x254326804d0002 0x23d41488967124a 0x1ccc5ca82ba961b 0xa4458685bf0eca)) (q (w 0x1904492896711ea 0x193402680d10002 0x1bfa15dc611012a 0x1c543b68b950522) (w 0x326c06a80e30812 0x1444242835113b6 0x295c43b85bf9376 0x3442c984810882))) (q (q (w 0x2c364dd851101be 0x2b761a8835315b9 0x24c456781b51439 0x268c46b8769066e) (w 0x48407186e30522 0xb5444b8add01aa 0x16f4333828705a2 0x276c64d8b0d023e)) (q (w 0x2876288864d1376 0x114422783d706b1 0xe241c8837106d2 0x16f41da83b708e6) (w 0x2f6c0d6835a961b 0xe8432184510b62 0x2c342398479006e 0x10941d0c64d0b7a)))) (q (q (q (w 0x2c362a3854b0972 0x14440688a1d0f7e 0xaec3088095009a 0x28760008a2a8577) (w 0x24c456781b50405 0x268c37188d70ed2 0x7842df8121027e 0x287452d85bd050e)) (q (w 0x35407185930522 0x44788949123a 0x184402680950576 0x2ec20a8280836b) (w 0xe84321844f06d2 0x243452b84790b7a 0x21e448484fb0c82 0xf02101c0d10002))) (q (q (w 0xa1e14883270636 0x11441ce8f6906b5 0x11cc1d083710c86 0xaee2de864d08f2) (w 0xf04204812113c1 0xc6c38b89bb13b6 0x151c3e587bf064e 0x23ac14882bb0972)) (q (w 0x80c06980dd1842 0x22e448289130b26 0x2424320890d0a22 0x13404a80d10002) (w 0x1b1c4834095836a 0x26520dac8911106 0x1b1c5a74203812a 0x102602680d10406))))) (q (q (q (q (w 0x2bea2dfc26716f9 0x10244b546118cee 0x34406f8095036a 0x6d6000894d009a) (w 0x22321dfc25f077d 0x2e6c7bd440981be 0x16bc1c883590d66 0x191c32184511182)) (q (w 0x194c0f985c114ae 0x1b8a359c8e10c22 0x52419c8fab00da 0x23063b787170696) (w 0x109c1dc806d0dfd 0x1ec43e589b71b1e 0xa44456811f1182 0x164c23d86b311fe))) (q (q (w 0x261c06a80e301a2 0x80c0268409126a 0x6d6000894d036a 0x6d2101c7371cd5) (w 0x13ec47480d10576 0x13406f80951122 0x1f2a204c1b51402 0x12e44a28e4f1602)) (q (w 0x28ac2a0869502a2 0x164c23d8bcf11e2 0x19dc46289490c9a 0x37c43f889f0d8a) (w 0x6d404a8951009a 0xa020a8c4090002 0x54448b41b589ee 0x6d627281b48813)))) (q (q (q (w 0x102404a8a011235 0x1124240409582a2 0x21aa359c51b0813 0xc8c42646ff812a) (w 0x214c15d84fb1183 0x442e86ff10ae 0x13604a804d01a2 0x20ca15dcaad08fd)) (q (w 0x1a9a37fc291052a 0x11c215dc9ab0576 0x11c246bc4e5089e 0x1c40a049a38c7e) (w 0x2876218855c93c3 0x1572515c0bf021d 0x18fc71c4a5b886e 0x2bee31a89fe955b))) (q (q (w 0x36ac34a85811559 0xf5c1ad458189da 0x1a542c08afa955b 0x1c46fa458189da) (w 0x2bee37981bb0526 0x1532580c5332029 0x9f41a54b1f899a 0x225a5a7c33b04fb)) (q (w 0x111c3a54b6f9c9e 0x2bfa143cec1050e 0x1a5257fcb8b0c52 0x33f445c49a39346) (w 0x2e561c583b296fb 0x136a58fc42b163d 0x1bc44544db9d8e 0x2eae0378c3e974f)))))))) (q (q (q (q (q (q (w 0x279a5d7c06f0dbd 0x152a5dcc5ff06fe 0x22ee4ed89bb1176 0x120a5e1cc9b131d) (w 0x2f3e44586e70896 0x11e25ebc5b9076d 0x10cc7d34be981fe 0x190c2c74bef8872)) (q (w 0x151c25f8c34980f 0x17f474a4c098a96 0x11e442d8156982f 0x2442e383b69837) (w 0x10cc7254c2d86de 0x38c06a86e6985f 0x171c1b783b09863 0x87e2e3821e987f))) (q (q (w 0x3b7257fc9db15fd 0x7044694c41850a 0x1d2c7d541c18dbe 0x234e2e38ab08dbf) (w 0x395a627c01506b5 0x17c1d64c518206 0xe042424c69876e 0x112c6c844858242)) (q (w 0x181e0cb8606992f 0x3c2264ec28d0c3d 0x2d5c1654c9f8526 0xfc434b4b578d2e) (w 0x2b165628dae9943 0x191c6ee83f116ad 0x42c3f484790c7e 0x31e42fb4b5789f6)))) (q (q (q (w 0x31e620c86148bef 0x123a658c135142d 0xc944c54cb58a62 0x1af266ac6c51997) (w 0x14c43348cdd85ae 0x7c68b46698cba 0x14d424a80150036 0x21cc22684731bee)) (q (w 0x39c06f89490e7a 0x2164665487381a2 0x1fcc148861e99bf 0x339e2e885cf0d22) (w 0x263c2de87851995 0x345c55989129a2f 0x37ca68bc97d130e 0x31966328ed30d62))) (q (q (w 0x347e1788f1d0149 0x263a6a5cc2111f5 0x29447d4cdf99be 0x244c4ac8f1d1842) (w 0x261c545896719be 0x339c4b94cdf931e 0xc944c587850b86 0x21cc5484ce781ce)) (q (w 0x321c15082d30fae 0x25cc2b781bb1956 0x244c17a88fb0cba 0x30742e18ccb05e2) (w 0x33546738949089a 0xbd417888fb1226 0x25644c78593130e 0xa864338cdf1a2e))))) (q (q (q (q (w 0x261a439c3251225 0x21644c34a9185ee 0x261a643c98f1522 0x289476c4ccb9516) (w 0xdf40f084c70b42 0x383c24882bd1292 0x262c09a85d30ba2 0x252472888728b43)) (q (w 0x173c4df84b9098e 0x262c2d085070baa 0x2a446438ccb12ce 0x25644c78d170542) (w 0x168628c88a88543 0x23ea512c33d1151 0x2a4662182910b92 0xaf419985070d4d))) (q (q (w 0x169c24842bd85c2 0x1a9c4e3850712fa 0xaf451285d10baa 0x39dc54887f113b6) (w 0x261c17b81350ba2 0x28962268a568b4f 0x39c06f89491112 0x244c14889ed01a2)) (q (w 0x379438e88fb12e6 0x173c4c386cb1842 0x169c433865d0ba2 0x21ca548c9590542) (w 0x34ac3c588739686 0x2a444c589871dda 0xa445f94a9192b2 0xbd447d8c87867a)))) (q (q (q (w 0x332e4c385d101d2 0xaa452182250f15 0xcac43989131112 0xa4447d82f5064a) (w 0x262c2e8833d17e6 0x141c45489871996 0x8964ac82a11522 0x21ce34d85a11785)) (q (w 0x21ca454c2911a79 0x347c6a54873941e 0x259c433898712b2 0x174443989e69523) (w 0x25f41be8f1d12e6 0xa445da4873871a 0x21cc17a88fb1787 0xdf42e985d10b9e))) (q (q (w 0x36d22e8c38d12fa 0x20844a489bd154a 0x45c2838c9b133e 0x334424a848f0f16) (w 0x17445d085d50b9e 0x131c58445d38cba 0x1104226894901ce 0x174e2ea85cf0ba6)) (q (w 0x25240738b511321 0x20a438b8441089a 0x209c3e388211412 0x11d42098f068bab) (w 0x38741b888d7002a 0x1e2c08b80471292 0x17546688495091e 0x262c64d88290e2e)))))) (q (q (q (w 0x168432e8ba10ba6 0x2a4448989870ba2 0x169c433822512ce 0x16b2112c9590542) (w 0x314423842a18b7a 0x4d417545a188f2 0x1004316847e8b4f 0x144c44f45d1991e)) (q (w 0x17562f0861e8ba7 0x237a433c6371595 0x19e434a48738d8e 0x267e03482ea9323) (w 0x2a4648480011215 0x2872552c387091d 0x26b46494b518a5e 0x168e2d1856e98a3))) (q (q (w 0x2a925ffcbff1ddd 0x34641ad4aa58a5e 0x2a946958eed1937 0x14bc32e8431070e) (w 0x337e2978d4e9997 0x339e46480011189 0x345e663800114c9 0x196424786430b69)) (q (w 0x352e321848e9a3f 0x31126a6c58d2066 0xd5c79a4c458caa 0x299400d801f07ae) (w 0x37a21ebc43b1d76 0x195465a4d4f8a5e 0x30f631a8c3c996b 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16979255381),(2,127008022667411),(4,1108003719927611545),(6,207993875794555023565875363844),(10,119860593524869),(13,119860593524871),(15,119860593524883),(16,702641815212294172),(21,6003855717101498010118267185831954),(24,1116971878935412798),(28,117661972979867),(29,75566387139607554990522555),(35,1261054628464893974),(37,1029998152983246860128593715236),(38,1139537711398584407),(39,10551960982613777399815),(40,1148538315932745878),(43,84929621543246900267909127),(58,19948751844240868136501252),(66,1261090914496323609),(74,9335092931777203462169),(78,224857241894961),(80,115465624213971494951698470),(81,9445746396615687774361),(82,8412530502476195242009),(83,8560226112736332939399),(91,5132066198220934963634023593050280),(92,10551960982613777358867),(93,9187550532977523703905),(94,495449291633590320),(102,117110136447109),(108,1144051210187161700),(112,53332488470545),(116,1139547610023649464),(118,139104060399773),(136,954848893044170887),(137,954862087519273109),(138,139653010940118),(145,123709689569413),(146,9335174018560729006104),(147,911234490275600572310266429481),(161,9372053977219716202659),(168,76473081297118850762317849),(177,32039670540121858879045636),(178,1144051209918726168),(179,1720444883556876319),(181,5903647236803349586053),(184,70427862038360933298143385),(194,98964569841716),(195,8560316187477793636484),(196,548888),(197,1589840495839526974),(199,77380661434359820144066734),(207,1148554809681158351),(208,130857387729111),(209,1616862093402497118),(210,16913375373),(211,9335047913926496157736),(212,125906229338245),(218,9335047913926496256052),(224,107604728577300715888910341),(225,10773132750418941878276),(226,762659319474213650280250245124),(227,10773348927599370608644),(236,810742502202318980),(237,1026919682631073957),(238,1026915284316102788),(239,1026919682362613892),(244,1720444883556818975),(245,6004321182255329130283131967184932),(247,77077581330115491655917730),(253,1035923583082487942),(255,108202919603131817482592293),(257,15975119085003753037832),(264,815249400431542409),(265,1049438230926401684),(271,9335083926778918805640),(272,1819630179841818677),(273,1153045214430617760),(274,876630),(276,1806001728584532012),(280,9335174024058354057312),(283,140754468741339),(285,102266259734690),(294,1540281106178498585),(299,9408965508355497230498),(301,10551960975468025602070),(302,13209309965288424849455),(308,92915846799445),(309,9298203974172413362340),(311,139654017458353),(316,16040902799),(318,175926021578793),(319,1783483730783207455),(320,981897982156111924),(321,175925014814737),(323,7139722649295479787338479968788509),(324,9335079443514820132892),(325,1783483730447704105),(334,11879645328),(335,140204713124045),(336,9187586565073077551302),(339,19949416080169151068422148),(347,18279035132506756234434826404314103812),(349,63477573991950504935607605853692813374),(350,115460348701902382260281454),(365,16711983257),(368,104465954029718),(372,2892073),(374,12416524340),(387,140204713124021),(389,990910129817165981),(390,32038858743756181790359570),(393,1108009767241474203),(394,2555846082063747991168796903096350),(415,1720444882952609823),(420,64381941429492603098791988),(422,572025879065829446),(426,3579091739247999885332),(427,887298196832829572),(428,896305396087570564),(429,950348591616016516),(430,124804368744580),(434,1459212463857246212),(435,1459221259950268420),(445,828755250907390102),(449,1468220762757849094),(450,1824013929413140486),(458,999917328669024391),(461,1035945575865442438),(464,9187519001181854236820),(476,3763487110841554223108),(477,13023761630398553096200),(479,262463237929052725169335877636),(480,122106193731505510311919660),(481,15053020595190753755202),(483,923326993851793540),(485,32946955232168386186657838),(486,932334193106534532),(488,14093884496543895789647),(489,986377388634980484),(490,212945635988693620552458354692),(491,626465669999504546960073957460),(499,196821105041475),(510,9445872497402972569762),(516,1540282755714834454),(517,202316515500080),(518,140204713124060),(519,1139548161390157981),(528,1819524075560353845),(546,1531277205727518788),(547,1585336894333083677),(556,981902380739747986),(578,12618036868861837647879),(581,1026940575633997924),(582,1139532216055480348),(584,122060220711062),(587,123709488226454),(594,1531276106215890964),(601,122608030015634),(602,3136185199805092503558),(609,792358703388123861765218181137),(617,202317521879085),(621,2515281262251981731506388558430236),(640,8265136760400524206236),(646,1585320401323122719),(654,55617229237288741343658036),(660,7674552683927042113669),(668,572013783229685813),(669,1139547059999383758),(671,14021128846212858519629),(674,4686035998007800537108),(680,1139548159779528865),(685,1139527816062607517),(689,32040223973969267557703684),(695,15436906723),(697,423386195406520339),(698,314470321581096005162735452204),(702,1603350193599184932),(704,9445872513349582594261),(707,1139547610023633080),(719,108207052178234428816678950),(720,574473397349116151990498689177),(721,128108407316679),(723,9076766462650535428249),(724,1121523314164293758),(725,116558702215221),(729,1071984270166769830),(735,1657454959228485679),(742,1333121018059104264),(744,108211478892374324280942662),(745,954816453692547156),(746,1657393389731881008),(747,13134536697925339521029),(748,210015244632123),(749,14056914439506230026281),(750,831924723608170158328480210953),(756,37782953658532082238308398),(757,4612235513113841639501),(758,13429788191944442740780),(762,1445707163271602198),(763,9445872506752445489324),(764,138554371571884),(771,1013431976714281105),(772,7748194942240954539450896461873196),(773,10920936388789107236900),(776,1153061709319676061),(777,139654017630414),(778,131407076245678),(779,139654017433774),(780,139102516387987),(793,1927607717301207090),(800,1139547610023633044),(817,136901949825159),(820,633902378359608694078680260759),(824,262472608100405034161413668908),(831,1148555905367113890),(832,1144052860663316666),(838,71632581495848822443917348),(839,194065480204308),(840,15385071001762416369684),(846,20605184100368234344513846969725632540),(847,202317387923497),(848,1144041314314608809),(850,32040297760945562395926534),(853,1711436585126060123),(855,9482775003198496850098),(857,1540300897656692758),(863,1153061708313116862),(864,14093884498192089202719),(874,9297861642867715055701),(875,8560320698775009263749),(876,12349513861),(877,176473294159880),(878,138552692867125),(879,32039854985043497655377966),(880,1878069770868924493),(881,1823994134176776196),(882,3318039),(883,1842008532686258180),(884,7748447747163028619411),(885,153941627314198),(886,32040297639329678275895302),(887,3547445),(888,1751958533056086060),(889,1032519373351505834276999733268),(890,262474421489161483201370275844),(891,1148541614467629209),(892,3252489),(893,3394583752915957235732),(894,3481873),(895,11275468849),(896,1769972931565568044),(897,208915598762076),(898,12148048020),(900,25994340227052891329839108),(901,9297848145814540156980),(904,175930383605791),(906,3514649),(907,3547417),(908,3579091736498750930966),(909,1153061707440578720),(910,17181909173),(911,3383583),(912,6641399884167764148272),(913,3547423),(915,3252517),(917,3579060207449779937300),(918,3252519),(919,126454307012661),(920,495455339148984400),(923,3547433),(924,163279154626568),(926,1121518367436087446),(927,14352044320389790793794),(928,14499618272979467206722),(929,1783483730447679532),(930,2515281263158786803703400460992540),(931,1819512527466643500),(932,1842030525603495980),(933,14942340130748496445506),(934,1878068121400131634),(936,15384967400829044949012),(939,14056905428455328612372),(940,936862535100989575),(941,37480611379034499618013212),(942,3350845),(945,186922681524277),(951,3547457),(952,3187015),(954,3252549),(955,3318085),(957,3252551),(959,3318087),(960,3318097),(962,140204713124072),(963,3318109),(964,125906229469332),(965,80273342496875),(966,756685010740740136),(967,1026900988382969956),(968,9445881522749001547966),(969,954843394345042004),(972,1134987379439861884),(974,2941269),(975,3449173),(977,3514709),(979,33551491928950896100589612),(981,9371909852130196578344),(982,13577290070994679365679),(983,3514711),(986,436899197473169428),(987,1143994578694602878),(988,1657454962382864432),(989,1121531562716209305),(990,963850593599782998),(993,60479649857553),(995,3514721),(996,1035908187637710950),(999,15385147562959034818628),(1000,3449189),(1001,3481957),(1004,255046177085610725577148669990),(1006,3449191),(1007,3481959),(1009,123324010841229073163264048),(1010,307042076661112988414421516332),(1012,1139527817807437981),(1013,6678405983748827086872),(1018,4058770141607283261478),(1019,3481969),(1020,1008886589873487968),(1023,4058770141607484588068),(1024,810728206269186100),(1025,657604719426961424),(1026,1121479879092576280),(1027,69521167673649961417113753),(1028,4422080338314117699579800034803847),(1029,1771072098453726330897),(1030,13134568224770857803817),(1032,486442092244607024),(1033,9335065928322052685958),(1038,96724986496554672675217449),(1039,16912711733),(1045,138001461330070),(1046,16711590036),(1047,725163654659670032),(1048,136354073264332),(1051,1337628469735735332),(1057,4685959440113609343012),(1058,92367500075048),(1064,815235655193903188),(1068,140204713124024),(1069,887298197302730884),(1075,9298271529816292950212),(1076,123323420671528301392281666),(1081,77078356088885531173904590),(1086,136349710737540),(1093,15089828501747556081668),(1097,12581490159535329566772),(1101,959381083127947397),(1102,80273342496798),(1108,572017632325476383),(1109,119988322751631005075972102),(1113,9224493560170953719986),(1115,118211795796103),(1117,124834577955048839111696463),(1118,1044962122311188646),(1120,85772107948056),(1121,968382783885197465),(1123,14021056788617746849869),(1125,1071984270167023791),(1127,222108462727197),(1128,2150175605558518084890695901233196),(1129,1031448573777354916),(1130,140754468700371),(1131,139102919499972),(1132,1031445275242807444),(1134,1720444885033345118),(1135,77380661434351023514378446),(1137,4685909891720205819926),(1139,9372067511108141121686),(1143,1153060607593455764),(1150,990909029164556421),(1155,1153060607929000084),(1162,911161349156650691078725697564),(1167,138001058799764),(1169,9408668237791386419350),(1171,262472305868950137102397882384),(1173,122407650373614628820762655),(1175,1035926878865449012),(1176,1819524075560099884),(1177,727993369604457245891442688020),(1179,136349240836228),(1181,12080873597),(1183,7932991765587738935428),(1189,115465624213971494951764030),(1197,15385147574503235821645),(1204,1062975419496824969),(1210,123314344747336098826960923),(1215,1860056472005361702),(1220,1333157305701015593),(1222,1612345298024652847),(1224,140754468700379),(1228,12618036870511105556559),(1229,9335178537559157022773),(1230,2892057),(1231,9076694405056497369223),(1232,1107989974287294614),(1233,1153060607593455812),(1234,1720444885033271343),(1235,1540282755446382614),(1236,8560316187477793742984),(1237,1720444882952806462),(1238,3416421),(1239,3023205),(1240,3468379737509561810964),(1241,3468379737509561810952),(1242,3579060201952221798408),(1243,12618009843414641926169),(1244,1148536116574019782),(1245,3383639),(1246,3416445),(1247,4612235516962065334364),(1248,4612235513113774637133),(1249,1126035161941188755),(1250,1022608294704956338390071697430),(1251,1720444884832018494),(1252,7859263343234412232836),(1253,1153061708313116883),(1254,1265563178176782358),(1255,8560320698775479427205),(1256,1540282755446104086),(1257,9187509919754825744405),(1258,1153061709319864540),(1259,12544348973408069525524),(1260,1148541614467727510),(1261,3383679),(1262,3137917),(1263,13209454080476299665487),(1264,10330361342607443001361),(1265,4612235518062315143248),(1266,1148557009912430812),(1267,1612349146651205702),(1268,140754199969961),(1269,1121522214585303173),(1270,33249444991014926211686420),(1271,1927609368179417180),(1272,140754603188444),(1273,3579091739247999860758),(1274,1468220762757849127),(1275,140204713124069),(1276,12544168821173281521669),(1277,101715093651496),(1278,140204712927452),(1279,1139547611433074913),(1280,140204713124071),(1281,1008875594085875808),(1282,636378257146731710388489994372),(1283,2941271),(1284,3416405),(1285,2287612460463764455441),(1286,1062975421309026473),(1287,3137895),(1288,9076843046387410722982),(1289,828750302903738501),(1290,136348636086288),(1291,127008023134358),(1292,115465033918161135642271766),(1293,123709354033357),(1294,1153045214564942031),(1295,122060220317831),(1296,140754199945385),(1297,3579091739247999762454),(1298,1139528917520195732),(1299,689132662241525788),(1300,120960574922900),(1301,6641530511650326749316),(1302,7748667831708851914846762539794462),(1303,3137905),(1304,3023207),(1305,609136020754357680241185669270),(1306,16711614633),(1307,959375034605666356),(1308,9408965512753543889007),(1309,226505905651792),(1310,262470492037476332793191841836),(1311,1116972981131706408),(1312,1153060607123431581),(1313,101167217746067),(1314,117110337872019),(1315,136905707946153),(1316,968383332164452484),(1317,136904768676024),(1318,120960709206164),(1319,1148522370933604502),(1320,1932097572630618143),(1321,4686022481711024300057),(1322,21476401200),(1323,1139527817807241364),(1324,1108003719121903763),(1325,1153045214564942029),(1326,3416373),(1327,3579082729299831414806),(1328,1121522212571250712),(1329,25692699239112873404039188),(1330,981901280825409620),(1331,30528992889958886600376340),(1332,140202162667727),(1333,140200551743650),(1334,3137857),(1335,25703202864),(1336,1148557009912398008),(1337,1108003719122149526),(1338,21475344401),(1339,725163659088871452),(1340,9150544413602230616196),(1341,140754468700269),(1342,3383655),(1343,13134545706772720951337),(1344,1720444883154198590),(1345,116010826121366),(1346,140200081907862),(1347,140754200355045),(1348,2924841),(1349,140204444491960),(1350,140204712927445),(1351,4686036005155565453360),(1352,1139528367697461300),(1353,572025879065509936),(1354,968375086901149846),(1355,3579082729299630088217),(1356,12349513876),(1357,285877394561786716480683792761437808426757749838413844),(1358,1720444884831887391),(1359,1108007568553975958),(1360,117111746961556),(1361,720660063086346385),(1362,1108009217821393103),(1363,136901613223960),(1364,77682819070750989487849650),(1365,1076430136439865375),(1366,65894242622850078675615876),(1367,2629929),(1368,1044961022799683748),(1369,16711999669),(1370,136905708339381),(1371,69826169782320),(1372,4686022493256701829161),(1373,3449175),(1374,3137879),(1375,119989023840511190087385094),(1376,175930383663135),(1377,3579091739247999860806),(1378,3984960646213588557860),(1379,1819630178432172085),(1380,2150190453584585897409895756611588),(1381,9298203974172413624516),(1382,76171071437359852419358856),(1383,3449129),(1384,163284725137456),(1385,1661854653530554404),(1386,118211795779732),(1387,76170886956420413016080517),(1388,3209972179398599802899),(1389,8523395679379461947524),(1390,1540300898059345987),(1391,1139538264443338957),(1392,139104932913377),(1393,4686022487209388245054),(1394,572024229395562527),(1395,15385071001765033975876),(1396,1148545463832322223),(1397,810732055700734004),(1398,1126026915603955899),(1399,9335160511064878760114),(1400,4686035998007800537158),(1401,139102516822221),(1402,10920927384338698674214),(1403,140204712927451),(1404,101167217746053),(1405,5192923322689352590770411141234705),(1406,1139536613564719249),(1407,15237839337041427152983),(1408,1148557008704381135),(1409,21475344425),(1410,193520556818449),(1411,810733700538114069),(1412,37783433354950489835978772),(1413,1787965337157812228),(1414,106394659645084696574697566),(1415,3449113),(1416,1531274456545517588),(1417,138553498271797),(1418,1711436586065633372),(1419,1603350193733673028),(1420,4685909894469455069254),(1421,1144051206965936180),(1422,1261030437330010129),(1423,193520556679197),(1424,15385147574503101579341),(1425,12349513892),(1426,125906430894253),(1427,136901345706132),(1428,279249566853939220),(1429,98967321813032),(1430,9408965512754617892927),(1431,140754200223928),(1432,77380661434359820748185790),(1433,8744783632610385698964),(1434,14610298737421724516418),(1435,3023201),(1436,486442092244631600),(1437,9408947493954839863391),(1438,9482747975546707083364),(1439,169876224376840),(1440,1333121018595975206),(1441,16711590021),(1442,756674562896945192),(1443,11363577184513824161817),(1444,16711590052),(1445,262472608100405034158728986628),(1446,136901949825174),(1447,175930383654953),(1448,1153045214430683343),(1449,841869352861222924863956205588),(1450,1720444882952634419),(1451,1139536064345972893),(1452,1751936540138848260),(1453,27808430166937916458303496),(1454,139648446742581),(1455,3481897),(1456,14508622630532926236950536),(1457,1616862093603823717),(1458,1134975281656963095),(1459,10331311656559005868052),(1460,6936836652932083821189573002706948),(1461,1031444175731146949),(1462,127008962683044),(1463,12987264485961411256360),(1464,139654889193525),(1465,3394583760612538630164),(1466,38085074311363110877102110),(1467,117658214178902),(1468,3984933591627522580497),(1469,120960574455877),(1470,12349366324),(1471,16711999657),(1472,1771072099553237975048),(1473,1008859098927800343),(1474,1157565308677652533),(1475,1612349146651058246),(1476,15237506057473788264470),(1477,1720444884832018526),(1478,1013417678029783111),(1479,4685968442363652587568),(1480,4686036005155095838768),(1481,1914089222039158820),(1482,1044948926157881479),(1483,17047216301),(1484,1121523316177813670),(1485,117657945956485),(1486,1108009218089869510),(1487,10920936384940078211079),(1488,14430027923),(1489,136353871487108),(1490,954810955395702807),(1491,123615875086324775648419849),(1492,136905708314808),(1493,1261030437598470149),(1494,9445746396066401747101),(1495,1261037035473543173),(1496,101167217672229),(1497,139654017376430),(1498,4058770141607283441712),(1499,38386973855492675073204244),(1500,1612345298226176079),(1501,1144052858179518559),(1502,69521019982594984262156422),(1503,828754151395762311),(1504,4686036001307274641446),(1505,4058770141607283441705),(1506,1612358493842235462),(1507,1153060607928934560),(1508,1261030437329993745),(1509,828750302635278469),(1510,136904701681848),(1511,1012738318503066872746860396548),(1512,1724930340168572950),(1513,1603389776018030628),(1514,101167217582213),(1515,1040457421964214408),(1516,1035944471051493460),(1517,9076843046387410083975),(1518,959382182505652377),(1519,124806919266468),(1520,1067447680156934276),(1521,1013430327111630998),(1522,8449626707038779580580),(1523,1040432680938946695),(1524,990909029164490905),(1525,9445881521099733713007),(1526,1108016912322150575),(1527,981899629007347752),(1528,1107986675551035542),(1529,572017632124321840),(1530,76473819184912146277613718),(1531,1612349146651205670),(1532,1040435979876737174),(1533,1044962121102721159),(1534,115465624470698665555320926),(1535,267425577478387965482737369108),(1536,1657394489109307440),(1537,9408668239440653861014),(1538,8117310574342186369157),(1539,1062975420302393508),(1540,123323420585954960468361245),(1541,950360688592978068),(1542,954848893111279751),(1543,76775866388575340004229286),(1544,38387453520385336395939878),(1545,1139534415078768788),(1546,9335097462319832539309),(1547,1720444883556851799),(1548,572025877991653407),(1549,544757999374593286346489528452),(1550,140754200363223),(1551,16711999672),(1552,2039977),(1553,136347965464671),(1554,101167217918085),(1555,1747442840008957956),(1556,98538375230493961503506473),(1557,15385147566807594008612),(1558,1031441426616230041),(1559,1044962121035686024),(1560,15089733919008555704326),(1561,1026923531727184040),(1562,15053020599039849799746),(1563,64079746868077093224218708),(1564,139104060407987),(1565,1657385142790520909),(1566,138003139313814),(1567,8449568166842102784136),(1568,32038674262800797119340550),(1569,24696938544),(1570,9408979019154581078231),(1571,3023129),(1572,16644276349),(1573,4686035998008270356542),(1574,9445881522749001294014),(1575,65894242622850079749456006),(1576,1878060425154437188),(1577,1585336894333083733),(1578,990909030104211589),(1579,9224480048822248685746),(1580,1026919682362613909),(1581,1585320401255964703),(1582,1261054626988498963),(1583,572010484359102495),(1584,30528513261094473547677716),(1585,9408956492909435797708),(1586,1148554809681043669),(1587,1612358492500041798),(1588,127557309071495),(1589,16644038719),(1590,13208985767694482530405),(1591,193520556802127),(1592,1589840494832894014),(1593,65893984233300869403254917),(1594,193520556802125),(1595,119996218156275477900419097),(1596,131407076188334),(1597,195729983045699),(1598,1585335794821406800),(1599,3099395315889445421062),(1600,15385147562959034818596),(1601,15385147562958699274317),(1602,9408965508355497582782),(1603,572017632124149791),(1604,1261054627659587589),(1605,6896281739058667973788143892611076),(1606,1261055727171215367),(1607,1612345298024800335),(1608,1459212464192790532),(1609,1603340847884836932),(1610,1603336998922854436),(1611,1540282755445891091),(1612,1153058408100176025),(1613,70125483000505182580785286),(1614,202317522370605),(1615,1333088032106160145),(1616,1139548159443837125),(1617,12581165902558564524052),(1618,1076464776895651990),(1619,14094897809210108289103),(1620,108312969494662),(1621,1148557008368713906),(1622,10920927381589449711621),(1623,127008023158934),(1624,127008023134361),(1625,1771072098453726330888),(1626,1148541614467727558),(1627,118210788769887),(1628,1153045214430232721),(1629,175925082054687),(1630,1720444884026376251),(1631,8043748802220791185540),(1632,125352849211455),(1633,12064648055249806393410),(1634,1819512527466668073),(1635,981902380337037398),(1636,1445725307562344510),(1637,1044958823038181538),(1638,279249567927812104),(1639,1117014767808692356),(1640,14430126215),(1641,63473212927221098099327446318045315116),(1642,1157565308677742645),(1643,1139547059999326365),(1644,1950105370647273477),(1645,139104060407995),(1646,77380661420849020725043351),(1647,1153045214095073440),(1648,9408979023552627589310),(1649,1148557009912365228),(1650,30528992813381748808515604),(1651,139102583947427),(1652,9372067511108812316840),(1653,122408425186410819356295234),(1654,119688342092277903713206338),(1655,38386973864499874327928857),(1656,140204713124076),(1657,1117016417478754461),(1658,1657393389127729200),(1659,1585335794821480533),(1660,1117016417277452433),(1661,1585335794821480477),(1662,12349513891),(1663,154487894032464),(1664,3579091732646768836616),(1665,959366236432547868),(1666,123323420585954960334340162),(1667,7859209291242790887558),(1668,4058720597063177470000),(1669,3984933620768339263536),(1670,77380661420849021262217422),(1671,127557107327109),(1672,1711436585126035547),(1673,127008492937366),(1674,1044949476047986823),(1675,9335034403677772824780),(1676,127557309087877),(1677,8560316187478465282246),(1678,4612172460519162773552),(1679,8781690632659889864870),(1680,3468379745755899019284),(1681,959382182505652371),(1682,1144052860663341242),(1683,15237452008780970213426),(1684,3579091739247865643028),(1685,14899929223),(1686,1040435979876712614),(1687,4686022494356415168604),(1688,68916594074382001775976583),(1689,1720444885033402462),(1690,959367887847833757),(1691,8227734298966704652336),(1692,9408979025202096021672),(1693,572017632124207135),(1694,572017632325533727),(1695,7895778481180013936688),(1696,7895778477331723239472),(1697,7895778477331723239465),(1698,1585320400517718047),(1699,140202431144134),(1700,12544240884268098854917),(1701,1108010317802823878),(1702,70126147146351579172995236),(1703,9445746393866841620625),(1705,4686036004056188305456),(1706,1139547611433017528),(1708,6198795139782940852264),(1709,15503909011),(1710,9445881522748464136354),(1711,1139534415078654100),(1714,9076626844463339307143),(1716,9335047913923944972316),(1717,14430150791),(1718,1108007568553951385),(1720,7342560826347343609896),(1721,131407277514926),(1722,202317388062737),(1723,7785255666367503343748),(1725,59380138213393),(1726,1720444883556876350),(1727,1720444883556900895),(1728,495449291499372592),(1729,828750302635262087),(1731,1139548160047939757),(1734,6198813158030546354216),(1735,1585320400987488287),(1737,1121526065091354820),(1738,1108003720128938134),(1739,7859128219301800099880),(1740,1121527164602982497),(1744,1044962121573073092),(1745,4686022493257306194000),(1746,125908847091925),(1747,1148557009912316094),(1748,125908847075538),(1749,1153060608667295957),(1750,1603336999258398788),(1751,1603340847884836900),(1752,563003285842878486),(1753,66498779337645340180627590),(1754,120960574963845),(1755,3579051193653321211926),(1756,9408911461862038323398),(1757,887310293809660038),(1758,193520556802065),(1759,120960574529669),(1760,1148545463832297679),(1762,8117490718327281188997),(1763,1013430876867518624),(1764,1071984270166999255),(1765,4686036004055785652309),(1766,1031438677165801605),(1767,1040449725517054102),(1768,1603336997177827369),(1769,70126147164355531113824388),(1770,828755250437603476),(1772,125908377288852),(1773,1044962121572974728),(1774,1139548160517644445),(1776,136905707823257),(1777,71335183677961894102401192),(1778,140754200477925),(1781,1108003719927685270),(1782,13503584176538181550119),(1783,136901345616020),(1784,76775866352539395421782166),(1785,17181909223),(1787,117112082899092),(1788,139652338819167),(1789,1139548160517742749),(1790,175926021529617),(1791,1013427027905642644),(1793,140204444549345),(1795,1108007568553951367),(1796,130307430326444),(1797,1121518367436087431),(1798,1108003719927357575),(1800,140754200477927),(1803,77380661420850670529659086),(1804,116010826244244),(1805,17181909161),(1806,139102651064525),(1807,1139527817807241369),(1808,1139528917520195737),(1809,138003609215111),(1810,1013431976714674336),(1811,125908847075476),(1812,1031445275242569881),(1813,968373436022988947),(1814,120960574455955),(1816,125908376780947),(1817,127008962322565),(1818,127008962560169),(1819,936857587298803845),(1820,1139534415078768836),(1822,202317522141225),(1824,4686022490508124471376),(1825,4685968444013859700798),(1826,990910129816969369),(1827,62871706577752443885592712),(1828,1044961021927227590),(1830,1004416529646256264),(1831,1585320401323089951),(1833,1107983376009314367),(1834,1108007568822427798),(1835,70126147096801536703266948),(1836,1121513417351659677),(1837,4686036005155297280085),(1839,125908376821907),(1840,828750302635278471),(1841,101165808427143),(1842,7859141737249454194841),(1843,8301863581822666064020),(1846,122060220457095),(1848,968375085223190663),(1849,1144037465621381325),(1850,64381498707634834069553192),(1851,16712007833),(1853,981897982155882520),(1854,123709689569415),(1855,125908511531156),(1857,122060220711065),(1858,122060220211335),(1861,1044961021927252132),(1862,193528073035870),(1863,1153058408234393753),(1864,127008694296791),(1865,21103746043024152918170034886351994924),(1867,1720497661725851751),(1869,14093884498193163231319),(1870,1067480668794552456),(1871,8560320698774741164228),(1873,17181909145),(1875,16712007849),(1876,15906668685),(1878,193520556744781),(1879,140754200477865),(1880,139104932864153),(1881,17181909224),(1882,16711491737),(1884,2576128491667288936085707345477676),(1886,1022438075987951764),(1887,1261055726500126728),(1888,193520556818509),(1889,16711983273),(1890,1116979029519540358),(1892,262463237744553761983627837444),(1894,16711999641),(1896,8781695141206178603159),(1898,8412679160296561352741),(1901,4685936921015491215398),(1902,32038674249289998237229062),(1903,1148557009912447198),(1904,136349710696585),(1906,14093884489946423287870),(1907,123155772080181),(1908,1008926177124515936),(1910,14899929235),(1911,11363649242107862130708),(1912,995408230879887496),(1913,959382183109771397),(1914,1153060608667254963),(1915,7822122094977765023765),(1918,1107985025880760470),(1919,119687567288493311217205314),(1920,9187334327205899813014),(1922,120960574496901),(1927,9076870068535266394247),(1929,2150158270771006118244577152696359),(1930,828750302635253896),(1931,1720444885033345086),(1932,1126035161941164213),(1933,4686036001307274756144),(1934,136904567349432),(1935,1044961022799421573),(1936,7859141725702904152197),(1940,3689691126247949647876),(1942,1126035161940901971),(1943,968375085693083784),(1944,7342691439533838475398),(1945,492749102924242514252317917318),(1946,1139534415213011140),(1947,120960709206149),(1948,1139534415213011077),(1950,224857241853998),(1951,262472608211103519599787155502),(1952,1044949476048052369),(1953,2150190453584401461496005454520324),(1954,309517049676330112222436474926),(1955,97318457409577),(1956,1711436585126027349),(1957,940932357460450251106844975108),(1958,402911936794586905668454704529741002719236),(1960,33249260523574189116170278),(1962,402911936794673563889425295793762731180036),(1963,6789203551128319410278),(1964,810731501514899477),(1965,140204712927389),(1966,12147957908),(1967,12147990681),(1968,3023169),(1970,32040297616812779986280454),(1972,9076843046387410583687),(1974,1134991228670017588),(1975,1148517421923115158),(1976,227056332455986),(1979,1720444882952634415),(1980,9335083949869669654692),(1981,1148522370530853014),(1983,119688268305299409180672066),(1985,1711436585126035507),(1988,98967322140813),(1989,71335072983970160288530573),(1990,1657385143259996197),(1991,9297848146915528573052),(1994,32040297639337375192899590),(1996,1135026966690889852),(1997,1135030815786934396),(1999,1035947774888738918),(2001,7139670654000441053934441030262788),(2002,233653603762224),(2003,981897982156013608),(2005,222108462784558),(2006,92369446740008),(2007,8264952076524132671509),(2009,1603338098971279396),(2010,1153060609606852781),(2012,8412399899736201928725),(2014,262470492037476332793191899182),(2015,88558428450222707931988034),(2016,1261055726500126740),(2017,15369412777),(2020,633902378359595182179548192902),(2024,8744801638765108428936),(2025,1932095923027591238),(2027,1657384043412848687),(2028,92369446150184),(2029,837766848812695697),(2030,1143983580423331863),(2031,463924093772226582),(2032,8701468188776658409987367395074069),(2033,1013422629388877957),(2034,75564874290398735776366746),(2035,756674562762661928),(2036,15089819494548301324294),(2037,1720444884831682607),(2040,69288037731723697135179020372218626054),(2041,1116978479696093205),(2042,9187491957589830238260),(2045,136345952182359),(2046,136354475008087),(2047,9187491942746289111164),(2049,37782510914158511343714324),(2050,1013431426018943123),(2051,4686035992509906411545),(2052,136347965448279),(2054,557128634907658412445345562676),(2055,202317387915312),(2056,21475344431),(2057,136345280520215),(2059,1148554259522642124),(2060,119860459266183),(2061,136349643104279),(2062,202318663221295),(2064,8560325195776425787526),(2066,2150158273491163044391430960373764),(2067,1117016417277452494),(2068,16913465397),(2070,16712122537),(2071,314468808837257363755238744070),(2072,13577299089739208851493),(2075,74356280539201229489848452),(2078,8523427187534893187208),(2080,936862535101046920),(2081,2535563671855448907461402672087084),(2083,262463237929012188374643032068),(2085,9076626844464211763347),(2087,1616862092127354942),(2089,9371986446864805601430),(2090,16644276277),(2093,1657385142521823249),(2097,1139547060267884750),(2105,1153058409240379416)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753176 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x124424a84af0a79 0x145430186a6895f 0x18341c98db89aa3 0x4e409b83569aaf) (w 0x52401281449ac3 0x19542988ce0804b 0x52c0248c8a99c3 0x1b42645cd49028a)) (q (w 0x352634c86970cee 0x26b43ee81ff0af1 0x17f46a988211046 0x7fe2f0856b11ba) (w 0x11c26b1c08d1069 0x58a6b3cb6b09d6 0x119c23080490052 0x123a024c1450296))) (q (q (w 0x123a233c63b0c8e 0x17b26b7c35906b6 0x30ea6bcc7490fce 0x289c1634c3b8856) (w 0x3ac44a782b50656 0x20226c2c2f70552 0x6741e284130536 0x1ad4229853d172e)) (q (w 0x383473881f1177e 0x2cbc07e88511cda 0x4d41738bf1169a 0x2a6432882f70552) (w 0xa6e6c282f71282 0x144476d85c31289 0x1b14195894e9013 0x7e44a3880912a2)))) (q (q (q (w 0x198c173833303c2 0x289c07e88510222 0x194438e87bb1bde 0x250c15482b505ee) (w 0x1632088c29b1b0a 0x64c41c429b8b6e 0x214642c86dc9013 0x289e088890905ee)) (q (w 0x141c2928a331281 0x25445ec8c87118a 0x194475a88f1144e 0x289e44f8ecd05ee) (w 0x10b443f88091425 0x2542404c8e30646 0xbdc08b880910a2 0x4d44a081111212))) (q (q (w 0x4b40988793113e 0x3ac436e4809944e 0x44448488091286 0x202605f813a8223) (w 0x21460d681b10b61 0x238e4648659071a 0x289e29b85350501 0x28ce2c380e919cd)) (q (w 0x8cc32882f70285 0xbf467e41438472 0x238434d8142990f 0x192c362818e8287) (w 0x339e17b8858831f 0x1edc673832511c9 0x238464388010286 0x214c00e80130032))))) (q (q (q (q (w 0x214e2988c448287 0x399244ac33d1129 0x13cc7124c4585de 0x2afe06d8abe990f) (w 0x34f25bec32516f9 0x36161488cfd8bfa 0x34407382cb1171 0xe0a0d7c1ab035e)) (q (w 0x236c45f8cc39986 0x166c4fa8598917f 0x27d63bc836491b7 0x2002688c4bd1a21) (w 0x4c49b4d89864a 0x2e4a6c5c019003a 0x30743de4b938c4e 0x364655888c50002))) (q (q (w 0x32ca6cdcab51b15 0x367e0378d9d8522 0x238e2de804d11c5 0x64009801d1b21) (w 0x36462e181b10356 0x6ac1928b491171 0x370e6c58db991ca 0xa5410c808f1005)) (q (w 0x64009801d04f6 0x22d42e481ad0356 0x238a0d5cd8b0522 0x362c2de864d1b36) (w 0x364467148e3827a 0x366e6c5822d0d8a 0x166c2158055117d 0x189c77286230b32)))) (q (q (q (w 0x2a046a889c70bfa 0x238c3e48d9b11d2 0x1d944ed8a7d1b86 0x6ac1a5876b0fee) (w 0x6ae00c8013003a 0xccc0c7889511d1 0x8cc6e188e30356 0x11e20c7c1431b16)) (q (w 0x14c454f41ab89de 0x22fe364871c912b 0x2394428865f16f9 0x8cc36486cb1766) (w 0x37cc326818f119a 0x8cc2de85ae8467 0x6c60d881ad0c9a 0x13b46d585f71345))) (q (q (w 0x36e4365822d1b22 0x21d2119c18f119a 0x177c191869909ea 0x338c47485fd13da) (w 0x6c43e4822d0522 0x6bc0c788cd0d96 0x36e411988c50286 0x4c00e878f1002)) (q (w 0xbd445a41438032 0x63c4668a330286 0x23343658d911b72 0x1b2c38e8db9031e) (w 0x24dc0c788cd1b72 0x4e00c801d0026 0xc2a00cc65d1549 0x193c247414389de)))))) (q (q (q (q (q (w 0x6be2da87c8831f 0x192424a82d310b1 0x4c1ad835906ba 0x6c649b86770caa) (w 0x2812116c3250f31 0xd6c1ac871d0552 0xf1c1e983cd1062 0x6c43cc8d890026)) (q (w 0x8ce62d8d048363 0x32aa169c5e70d15 0x14f46b7430b8552 0x4c1e683d30a82) (w 0x6ba29ec1b10c9e 0xa445f985fb0bfa 0x1b2c70d82d90f1a 0x227419e835d01d2))) (q (q (w 0x193c24a81b10f6e 0xd641ad818f0a0e 0x17ec15041af8026 0xa445498bf30f92) (w 0x179e009835906ba 0x1e642f3902d0f19 0x3ba40c78507035e 0xf4c44e833d0a7a)) (q (w 0xd6c1e383cd06b2 0x193c0d887b70026 0x39437141af926e 0x9cc30b41b181ae) (w 0x22aa29ec5b10b5a 0xa94151828b00da 0x6ec7778af50412 0x2cd43bd88da8413)))) (q (q (q (w 0x179e298818e8517 0x2b2a2fbc32f0041 0x13bc238468b8b86 0x2c245c987a08f93) (w 0x345c116487588c2 0xf1c1e681af045b 0x2ffa44ec01307a6 0x1d5c58a8f830c4e)) (q (w 0x1a2c3c785e10376 0x3441e3835d0d06 0xd6c23884b908ea 0x1d5e44e801306ae) (w 0x1e6427d83230041 0xd5c44e84710eae 0x8649b801306b6 0x4c1ad835708e1))) (q (q (w 0xecc047843e8eaf 0x172449b489d875a 0xf341ac8357113a 0x843c68013078e) (w 0x13bc2fb87988043 0xd6c1ab80211c72 0x6bc11680130eae 0x4c1e683c707a6)) (q (w 0x11c413487928043 0x28841d6889d0aae 0xd6c1ac83570f16 0xf4c2e481af198e) (w 0x200400983c7079a 0x4ea116c9370042 0x200c21283af011a 0x1ab46ba869f149e))))) (q (q (q (q (w 0x3ba43c681af0cca 0x1a2c61986811516 0xaa4324822d06ae 0x1944010880105e2) (w 0xd6c1e383cd07a6 0x1fdc1ae801306b2 0x19243358b15102e 0x1e3c2f086510552)) (q (w 0xd5c1ae88310d16 0xf1c1e683d306b6 0x1a0c01088010026 0x30cc54586808277) (w 0x1a2c010880105e2 0x8b41ab835d0d06 0x8b600983c707a6 0x3ba411686511e31))) (q (q (w 0xd742388793098e 0xf341e9835b06ae 0x844008013078e 0x4ee49b813b0972) (w 0x19441548aa90e39 0x1e6468b883108e2 0xd6c1ab835d0276 0xf1c1e683d3035e)) (q (w 0x8601088010026 0x120a09dc24717c9 0x3a7c565422d8c52 0xfbc65043d3875a) (w 0x40c23a45578c7a 0x15ac4c6825c8bef 0x1ab600a802084bb 0x1d5e21b8e7d003e)))) (q (q (q (w 0x158411185670a5a 0xe2468d42238d92 0x6ec56c478b8b7a 0xbec51a478f81aa) (w 0x83217dc9951236 0x132c2a647398e72 0x26542e18ce89007 0x2d0c33387b70cc6)) (q (w 0xbec58d8a450ca2 0xbee4a889951236 0x1616020858503bd 0x2dc23dbc36f03bd) (w 0x1eda44ecb5d09f6 0x11e23dbc4711b6a 0x16162c285c318b2 0x395a455c04111f9))) (q (q (w 0x1edc2c288c586de 0x22742c2c8ab03be 0x37623dbc995056a 0xf423a489d918a) (w 0x339201ec44d0082 0x30843db40418ad6 0xbee4a8899505f6 0x123a3dbce4d0921)) (q (w 0x231632c85ad083a 0x238e20c841d0921 0x348a474c2f91ba9 0x1ec1d848fd88a2) (w 0x102c614498d8722 0x102205c4810906 0x14ac72a40418376 0xa6e2b6829a9347))))))) (q (q (q (q (q (q (w 0x22422fbc3710bed 0x139c2394a0581fe 0x6ae07f81aa9443 0x11ca519c2f702a9) (w 0xe6a51ac45101f2 0x2a7e007808717ae 0x3fc22d881f0e15 0xdc4e44aa98b0e)) (q (w 0x6ac6c1815b08e6 0x2aa440f819509de 0x56a01bc58711ca 0x11cc5ee85590752) (w 0x326432886671c32 0x116c01b89190e16 0x1b246f940378b0e 0x1574279893a8357))) (q (q (w 0x1afc20c83a30502 0x27642f3891905ae 0x1b2431f867d0cee 0x18521d4ca8b0a62) (w 0x1ae41a282d711c6 0x2a2c0d583a90d7a 0x380c29886c90ca2 0x1d0c13f827c8753)) (q (w 0x1c5c18e832918ee 0x33dc44c87cb0ede 0x9f648989050a0e 0x297a2acc27f0695) (w 0x4bc24a470b823e 0xf141e785029393 0x2aa62e18e4894bf 0x2c6e1c6804d1215)))) (q (q (q (w 0x2dc665f83870029 0x105403280cb1935 0x2e6429e88e3118a 0xe343278d990ada) (w 0xf1420a878a80cb 0xa02150c2a10a7a 0x2316254841307d2 0x2a4a1bac3751bfd)) (q (w 0x37125bec1850522 0x3ec0a94b9389e6 0x3c806893a9733 0x2f5e17b8ff5010e) (w 0x20025f2caa702b5 0x65473380ef1cc6 0x2f5c575813d154e 0x180c8214aeb9276))) (q (q (w 0x2bae5758ff497af 0x297a614c0ef1ccd 0x20d41cd841b0a52 0x2434212842d075e) (w 0x14a2619c087001e 0x14a604384332082 0x6cc021817d17c9 0xa4c31287f31856)) (q (w 0x4f452f8529106a 0x12e42f08aeb0d06 0xe6c778417d810e 0x21c619817d0502) (w 0x5f63418aeb001e 0x10cc41a82931a15 0xebc21283e90502 0x2264033805b0a26))))) (q (q (q (q (w 0x12e4234817d0042 0x2bac4868ecd1216 0x5f622784510bc2 0x5f423c8f0510b5) (w 0x192c45c8de111d6 0x64c6b18be482fb 0x1fcc6ba88351276 0x11d41af8c93135a)) (q (w 0x3b34488813d02fa 0x5f62f08aeb121a 0x23ac4fd86cf13d1 0x5f448d851103fe) (w 0x242c575890d0d06 0x30720bececd1222 0x11a648c86c50b86 0xb5c32485a30929))) (q (q (w 0x307433b864b059e 0x113448c86c5165e 0x3874140446988d2 0x11a46d38c4d0a6a) (w 0x11a648c86c50c96 0x192c62681b513e1 0x2a5a0dac9190d8a 0x2542b78cab0882)) (q (w 0x246455382f7059e 0x12e4276890d1132 0x21640da84691216 0x246436289f11232) (w 0x2464362864b1bca 0x16f44718e16812b 0x3b7c597878505ae 0x25454886c50cee)))) (q (q (q (w 0xa7c51341b59232 0x25454881b508d3 0x11a46d341b59232 0x246404a8a91036a) (w 0x6d661088ea812b 0x25448d892f1152 0x34f42fd8ed088d3 0x168e14881b48a53)) (q (w 0xa8432184950a52 0x11a42de838d183e 0x116c548864f0ae2 0x11a604a891b1232) (w 0x19449785a317e5 0xcf4234890f0b86 0x246422d8a911172 0x19604a891b0a32))) (q (q (w 0x1d0467686731715 0xbaa234c77d0ef6 0x16640f0837d14e6 0x277c14545a38b36) (w 0x19444c428b9d5a 0x187c0f283ca80cb 0x276c3fb8bf7197a 0x1dac28f852714fa)) (q (w 0xcf41a58bf30eca 0x23ac44c851f8522 0x243c488892f0b92 0x1b2c6f28df30cc2) (w 0x2a443278065121a 0x246c48c890508b6 0x14a46574065812a 0x16f458d890b121a)))))) (q (q (q (q (q (w 0x246c48c804d15c2 0x14a60328909012a 0x243448786cb1bc9 0x24444978d7f0a3e) (w 0xd2c3b289db0a52 0x19441488899067a 0x25448d8919120a 0xa44390452991d6)) (q (w 0x14a617b85288e43 0x2434497872111d5 0x24642948587183e 0x19448480951236) (w 0x2a2410540659842 0x39465940958aee 0x2a941404529837a 0x1c86327844d1436))) (q (q (w 0x193c2b68ccb0a79 0x20023bdc38d0b7a 0x4e409b85531a32 0x190c3308a17091e) (w 0xe34390877b0542 0x193c45c85bd1d22 0x1dee19e8a928e43 0x23ac4888b7d00c9)) (q (w 0xd56263835490b7 0x277e58e842d19fd 0x20de0de88371959 0x18fc3308d73091d) (w 0x8ca4f4c64b0d7a 0x11a446d42338e92 0x27c653e89db08d3 0xa02067c2b3019d)))) (q (q (q (w 0x12c432442b39ace 0x30e05f80c30926 0x15324fdc0c90c91 0x7444694a1b8d1e) (w 0x2a2632e8d6c94e7 0x26e258dc4e31275 0x10c414049b99396 0x245c58d80649397)) (q (w 0x24341f489cb121a 0x105420889b89397 0x245c1e78e169373 0x192c70888c5095a) (w 0x139c49d4b1b922e 0xcf40c5854896fb 0x2b9444c418b8a32 0x246c33689cb084a))) (q (q (w 0x2b9648b80651636 0x2c6e327844d091d 0xfa457284330501 0x243c2f08d7495cb) (w 0x198457288350b86 0x12e42a687c50fee 0x245c03289cb084a 0x1a7a572c9170ca2)) (q (w 0x170c5f2c90f0bc2 0x307648b8065084a 0x17fc5ba824d0bd1 0xd2c194831d0c02) (w 0xa4471e869f0d36 0x1a0c48989050d9e 0x23ac3e287f70a82 0x1dbc3df89bb1842))))) (q (q (q (q (w 0x109425c854d0f96 0x2b9448b89cb00ca 0x16c416886ae9857 0x1a2c140839d0956) (w 0x2f346cc856d033e 0x1504367865107d2 0x245c03286831396 0x30ac4888be515ca)) (q (w 0x1fdc61088eb183a 0x109425c854d0f8a 0xb4648b80651396 0xeac487817d02ad) (w 0x13fc07f8e7705b6 0x1a0c1f483cf14be 0x11ec4e5854100ca 0x245c1688aa710ae))) (q (q (w 0x1476046851c82fb 0x15041f4843f1276 0x5f448b80651396 0x245c1688857154e) (w 0xdbc321868a82fb 0x2c6c27f42d19bb2 0x13fe1f483cf0822 0xd2c14882f511d5)) (q (w 0x31dc47546af922e 0x1abc13f8aa71d4e 0x245c48989050e2e 0x1abc3e58c7c8d5f) (w 0x31f2357c91700ca 0xca4357876d0f8e 0x1e9a357c91700ca 0x16646498a5f86c2)))) (q (q (q (w 0x1d943b38a7d135a 0x8744754ae58ad6 0xccc1a5827b0522 0x16640f085fb0d86) (w 0x297c30e4bcd8b3a 0x29f44d687f11926 0xca45728bcd0fb6 0x3c7448785e10ad6)) (q (w 0x246c327831d0d5e 0x245c48280650316 0x62c5be89088317 0xe941c689111132) (w 0x12ac247837d0746 0x13fc140849b095a 0x15040be890b0c9e 0x245c03286831396))) (q (q (w 0x109425c88c507d2 0x29f44ed894a82fb 0x3afc42b418b8bfa 0x12ae2168548874b) (w 0xeb2256c02d0ac5 0x231670e836f16e2 0x252e22f84ad08c1 0x824e5c5190a95)) (q (w 0xb7424c4a5f9c66 0x2dc424844998c8e 0x123c1be859895cb 0x16c25bec4410c5a) (w 0xe342b685b904e6 0x184e30986170cb2 0x245a5e6c07d075d 0x30763418be580ca)))))))) (q (q (q (q (q (q (q (w 0x21ca615cc771131 0x21c6bb48738a62 0xa2e629828a9867 0x39ca62cc371075d) (w 0x26c1fd4c99878a 0xe646e74c9b86da 0xac409b82e69943 0x14244a54cbd8cba)) (q (w 0x3dc23b494b8886 0x1c2a23bc36f08a2 0x31443f9470b898e 0x1876518861c98a3) (w 0x193c6f98eaf10b5 0x32fe5b189e69463 0x1a0c51887210d9d 0x243a671c69b00ca))) (q (q (w 0x216c1be8cbf1d86 0x24bc032844d031e 0x2c5a674cce31222 0x2084487835f135a) (w 0x153c46e82b308e2 0x33a4283852b0a5e 0x11343678ce31222 0x28c403286830d36)) (q (w 0xd2608483488567 0x382c39e80bf06b1 0xacc48b4a319636 0x11c479884b699c7) (w 0x33a633e8d0c896f 0x35ac1b4834908f1 0x10162028a3c99ff 0x307443c84cf1231)))) (q (q (q (w 0x243451384b919fe 0x33fe671891b0a62 0xc741a583391e89 0x36d45188a4c9a0b) (w 0x22e425c8917089a 0x9dc30b4a3199fe 0x3146628861e99ff 0x35846574d238bfa)) (q (w 0x3ec5c94caf86e2 0x283c6334b93832a 0x1dc43ca4a0f82ce 0xffc14a842f0706) (w 0x32fc6d18d5300aa 0x15ac2fe8b630b36 0x17423b8c5e10cda 0x144445d43ff87fe))) (q (q (w 0xfee7c583fa8ba3 0x242c42f80df1101 0x32fe01483649177 0x354608282b51ed9) (w 0x359e08c811d208d 0x35b608c811d1615 0x32e60cb84ef1971 0x118c23083e11e51)) (q (w 0x18c43168ce49ae7 0xef426b4ce588c6 0xe447b443bd89ba 0x2d244c944d78cb6) (w 0x33fc2d744dd83a6 0xec16382d514d6 0x1ba26bbc2a90cb6 0x1ba615482c705b2))))) (q (q (q (q (w 0x7dc465827705d5 0x10646bb42778cb6 0x8bc00e856d117a 0x31422a84510c7e) (w 0xaa416a82c69197 0x18fc2b6803a85ab 0x16ba6bbc45508a2 0x3146bb82d51196)) (q (w 0x303a16ac56d0cb6 0xaa416a86490cfe 0x8d400e865b0ada 0xb0c13548cb845e) (w 0x232c37480bf17f2 0x1924189867b0622 0x15b432d822f05aa 0x312426e426b8552))) (q (q (w 0x30541658b4901ea 0x15b40fb823b03a6 0xb56135801d0552 0xbac32486b719fd) (w 0x106415480bf018a 0x15b416a85af117a 0x74c16543118cb6 0x2b7c33c801e8627)) (q (w 0x2654578895c89bb 0x15744c9894d12d6 0x12c46d98acb073a 0x1b343408d250792) (w 0x4dc065864909ba 0x2ba45f6827705e2 0x106418883130476 0xb5445e85af06fa)))) (q (q (q (w 0x196c00b801d04d6 0x185a135c2a90ada 0x16bc033839704ee 0xaa432d81f9117a) (w 0x43de42d58ada 0x3c7c13582d50f26 0x3c7c1ac42d58ada 0x16b40d681f90623)) (q (w 0x9ac2b6865b0b5e 0x29ac01c8fe4835b 0xb5465586770c1e 0x6b4154856d182a) (w 0x162c26b8ca88073 0x11641e485f91596 0x15b432d867f0c92 0xb5601c826b0552))) (q (q (w 0x163401f84d706ad 0xaa42b681d30626 0x2ecc45e439784d6 0x6b60d6856d03f2) (w 0x6b41ac83cd0a79 0xb54135856d0cb6 0xddc2fc41ad872e 0x6b40eb858d0b16)) (q (w 0xe61cb80390ada 0x9dc45e80670621 0xaa42b6803903ee 0xd5a01cc01304d6) (w 0x75c0d6c58d0dae 0x16bc2d681f906b2 0xe4009826b0ada 0x75c01042d58cb6)))))) (q (q (q (q (q (w 0x11b42c641ad835a 0x29ac32481d30626 0x9dc1758bb30d6e 0x6b40fc88bd00ce) (w 0x4c13582a90ada 0xe616a865b0072 0x9de32d83991ed1 0xd5c01f8ca90595)) (q (w 0x16340eb81ae85ab 0xaa432d885105aa 0x15b401c827704d6 0x2bba01cc039071a) (w 0x412c81b426b88a6 0x6a615481a905de 0x1a8a16ac4f70d2d 0x14945f9431194de))) (q (q (w 0x4e45f34313867a 0x3d4083802086af 0xdde36d8ac081eb 0xe5e42e800110bd) (w 0xe76478800111e5 0x11662da8cff05d5 0xe2236c1d31ef1 0x44ae40398b72)) (q (w 0x2b40ce44b1929a 0xfcc1f683fa89bb 0xf321f6c3f707f2 0x2c2a1fcc0f30206) (w 0x22522d6cbab191a 0x13ac41845af8caa 0x193c3dd460f89be 0xd2608583488c93)))) (q (q (q (w 0x1602340c4eb14b5 0x19742d345818d96 0x1ade22a89c88b4f 0xf5a36bc5371371) (w 0x173c6bc43d7886a 0x13fe20984fe886b 0x202a2e7c3c50f15 0xa3c50546db851e)) (q (w 0x1ba606a8ad8851f 0x14a234ec3dd0d39 0x1934150452980de 0x168e32e85a28543) (w 0x1b023c5c0f71451 0x2462360c52517a2 0x34b23c9c86d01ce 0x1a8426b83590192))) (q (q (w 0x15b471a905303e6 0xac452f40c98026 0x118438184ac8f7b 0x4c53544ad88be) (w 0x12b64ad84ac8e07 0x222c1538f710785 0x89c19281210236 0x2512113c88b0786)) (q (w 0x34ba153c9550002 0x95a405c5110bfa 0x214611782350c2a 0x163244ac66d1629) (w 0x1fe245ec5b906e6 0x2842465c12f0266 0x26e632c856d0b72 0x2cd24e4c0f71c59))))) (q (q (q (q (w 0x10ec7cf4a0b98ee 0x65c5d68d4f0ace 0x465c89469423 0x13d43658a1112ae) (w 0x159c5d683d69423 0x26021ebc19709ea 0x1bcc47c4a119422 0x261454e8eaf1042)) (q (w 0x27f431a866b12e2 0x2444068840f0b02 0x13d436588a71482 0x255c00089471302) (w 0x44a389810c82 0x33245604a5b92ae 0xfac2ae82950a0e 0x3e7a52fc33d0d96))) (q (q (w 0x19ac4c28a5f16a2 0x229c207869913fa 0x210427a86cb046e 0x28464c08a5b1422) (w 0x19a2169c3e105a5 0x39545ce867d0746 0x157436b864f1f32 0x3372334c6c90a62)) (q (w 0x179c54586d78c7e 0x14c4364864f0922 0x380c2d28e168bcf 0x14c432786b9078a) (w 0x2a2a2d2c5e70d92 0x76a52dc86d05ee 0x1afc4f480430456 0x3bb416b81130f32)))) (q (q (q (w 0x157427983f70e3a 0x1a047cd839f074e 0x4f4364864f1bca 0x276454583c914b6) (w 0x388c70185c90c7e 0x44e2f385310b4a 0x14c424b86d71549 0x3e64364864f1516)) (q (w 0x268c28241db89c6 0x63a1cfc64f0e7a 0x1af431f867d16e2 0x1b243278a8b05ae) (w 0x23940ed839f0a62 0x44e08986690a62 0x24020c7c98b04d1 0x62c3b241db9842))) (q (q (w 0xe7e6b0849484d3 0x1e621e4c195103d 0x17d46fe43f79796 0x398c1fb45059092) (w 0xcf445743f785ee 0xbf436c8ffe8b4b 0x17d61e485e780ca 0x3ec0ad80810a09)) (q (w 0x257c5dd833d103e 0xbdc09a8fff115e 0x76c75186c9132e 0x14162fa85e7022e) (w 0xfda2f3c0871731 0x194417382b10792 0x1dac58143c985ee 0xf240f08b4116be))))))) (q (q (q (q (q (q (w 0x169416d897903b6 0x141475186c9132e 0x17f4189895e8793 0x15544c188af1cda) (w 0x4043cc8bbf03f2 0xaa454c82e701e2 0xa4436489970ca2 0xbf428281db1d46)) (q (w 0xda1e4c3c900ca 0xde1e4894f05ee 0xe84239844f1f35 0xfde56088ae8793) (w 0xfbe1d683ef1a35 0x1c3c0d98a0916a5 0x10d2282c14b1966 0x318453145a587c6))) (q (q (w 0xdc5b3886c8beb 0x3d0c0368b688cd3 0x83431882a513a2 0x3bbc1908209195a) (w 0x1c4c52e89bb16be 0x262c334870f0e1a 0xdc43682911272 0x21b45b281db0376)) (q (w 0x395a334c95f006e 0x207c27787c91b7e 0xad40ed81fd06de 0xa6c1cd46818b86) (w 0x10dc1db83ad006a 0x1b5e00785c3078a 0x2f242ef8fa50e25 0x20c01a88490b22)))) (q (q (q (w 0x15b44c190210bfa 0xa4400786d70d16 0x170c701899703b6 0xdc436866912f2) (w 0x28244ed8a9a8daf 0x2f0c3f987f106fe 0xa4449c898b0c3e 0xe6a36cc5fd0886)) (q (w 0xedc1d6841b00f6 0x212421e8197015e 0x3e240ec82470db6 0x1b642ef85910366) (w 0x7f42b4856d1306 0x265c2a082b503b6 0x21b44af85c31c06 0x25e4340894f006e))) (q (q (w 0x374c36b816f0cd2 0xad40ed81fd0dae 0x91e33489790b86 0x118c3d2876f07ed) (w 0x76c148824706be 0x110c2e18e03132e 0x25e4340894f12be 0x22ba123c81f0cd2)) (q (w 0x25e42fe83f78a3e 0x265c60f8ba91306 0x91c03288bf05e2 0x91e32881db1272) (w 0xdf42b485df1785 0xcf41348ac0887b 0x76c148837d115e 0xeb2134c113132e))))) (q (q (q (q (w 0x2e747cd8f9906d6 0x23942e18ccb04d2 0xfdc4bc42698ca2 0x265c49c85fd04d2) (w 0x9a612381db0226 0x190c68c839f0759 0x3a44665853d1f36 0x194447285bd071a)) (q (w 0x9a44c141138226 0x36fa089c2470226 0x1cdc015424789de 0xd7c53f82698fae) (w 0x389c23c829112f2 0x37c4a7888f09de 0x20b448c879301aa 0xdc43689391316))) (q (q (w 0x76e0ed811301a2 0x253c44784ef0791 0x2acc48c879301be 0x44c068803710da) (w 0xdc0ed8982806f 0x44e6438b70806f 0x76e22784df1b51 0x34ac1cfc6b5149d)) (q (w 0x16f4323865f177a 0x1c5c3e585d08793 0xdc4c943f78e1a 0x222c66c87a48cd3) (w 0x3ecc06d82688d03 0x9a60dd84430bea 0x1f8a36bc0db0055 0x1b7a36cc6e70f6a)))) (q (q (q (w 0x1d543d184610976 0x1b5c36c82a5057e 0x1fcc57a899903ca 0x6ec22187350f52) (w 0xa44134836306c2 0x12ec3d38f508daf 0x3bbc23082a31e86 0x36bc2f28a0914ba)) (q (w 0x2662151c1bb135a 0x12d236ccbb9140e 0x26ec3e389a71c9e 0x3bfc01587330e76) (w 0xa8c06d845d1616 0xd8c1b084430dae 0x1f62015c29104d2 0x15ac01581e70702))) (q (q (w 0x262c4bc85bd1306 0x19a44b689931272 0x264c2e189010522 0x3f436a8d2884d3) (w 0x47c54c886d01a2 0x264c03282f10886 0xa8e334896d0a26 0x12d60328a551699)) (q (w 0x64c0968a131f1d 0x212425a8c7710da 0x1c5c3df8d8f085a 0x26ec4478b350ede) (w 0x12ec26484c50f62 0x144c15189f3134e 0x170c4bc86d9115e 0x25b422189391316)))))) (q (q (q (q (q (w 0xbc448082910cd2 0x9a64c9826900ca 0x264c13485bd1305 0x194455a806484d3) (w 0x264a151c2691326 0x32ca25ac2691cee 0xa440dd802b00da 0x1b560368b808057)) (q (w 0x3e8a36bc1e70242 0x26ec3e584631332 0x1c3c38687171412 0x110c6ce814b0372) (w 0x3ab481246d98f6a 0x1f0402389990dbf 0x1e6c50487171376 0x158a3aac4430f4a))) (q (q (w 0x35cc262811b1fbe 0x1bc3aa846308c2 0x1ed401586d70db2 0x260c25a886d0f26) (w 0x25b422189391316 0xa8c15a82910cd2 0x1cac457402b9202 0x19a44b68427096b)) (q (w 0x1b9a36bc2a301ce 0x1b662b183c30f1e 0x1b6426283e31021 0x11a36cc0e70f6a) (w 0x282438b87c10dbe 0x1b5c36c84630f4a 0x24e44c5806d00de 0x1ed448082910886)))) (q (q (q (w 0xa8c334896d01ce 0x25e42b685048cd3 0x39c3348d9d0376 0xa8c13482910886) (w 0x21b2134c02b1202 0x264c01582691d9a 0xe347a0402b831e 0xdac7e88588831f)) (q (w 0xa8e77f8c0884d3 0x14160068b0b0dce 0x19a6099812f0f31 0xaa408080f1206d) (w 0x257c09a88e88daf 0x1b666a8894f0056 0x3c43cc838f127d 0x257c080866905f2))) (q (q (w 0x1b646a8894f0056 0x12441be818a85f3 0x4cc73046698a0e 0x1b7e1548a948db3) (w 0x4d415483c902e1 0xdc17c88e50d9e 0x257c3248e8f05fa 0x264c6a8894f0056)) (q (w 0xbe61c583b482e3 0x35ac17ec3491275 0x1cf451386499bee 0x1134671891b122e) (w 0x32323aac1171212 0x3fa4445806d00ae 0x1a04801405781ca 0x97c132805708c2))))) (q (q (q (q (w 0x1d2c51e8cc50696 0x142428784430786 0x33143d6834a80af 0x1fdc64681b10e8e) (w 0xca418e876f0e2e 0xf6c63e87cb0f8a 0x224c230845f07c6 0xac22189051226)) (q (w 0x996484890b1522 0x1f143fb85d506cd 0x3bfc1a5854704ce 0x2c2c3bc8747198a) (w 0xca46468fe90362 0x2414489876f0e2e 0x39406b845f04ca 0xac18e844308c2))) (q (q (w 0xf8e4858a911212 0x28f413385d51295 0x1c543b683290696 0x1d2c5858cc5191a) (w 0x33dc28785091dfe 0xc741f187cb0ffa 0x35c13289051226 0x2a44015846101ca)) (q (w 0xf8e484890b0886 0x11f41e18fe90289 0xc7402b850f0a12 0x1f041948c8d19ee) (w 0x1e94504876f0e2e 0x2a44015826507c6 0x242c48289131212 0x5145d3814a80af)))) (q (q (q (w 0xf0c61a880284cb 0xf8e434850f0a12 0x2c6c24d8df716e1 0x5142838c3501a2) (w 0x1da458785470a9a 0x245c226876d0f8e 0xf8c4858a311172 0x244c482876d0f8e)) (q (w 0xf8c48587551212 0x244c482876d0f8e 0x111458a836688fb 0x31f47568c35094e) (w 0x11f42638c8919ee 0x28243bc89051226 0x1da45878767137a 0x22621b3c76d0f8e))) (q (q (w 0xa44222c90b1832 0x2464701891b0566 0x245c61088eb183a 0xca475c8d328567) (w 0xcec19b8b2113b6 0x175454787f30fe2 0x309a23ec4430cda 0x28c422244a78e7e)) (q (w 0x246c5f282911212 0x17544d785768d03 0x16cc23885fb06be 0x135c0fc86430ad2) (w 0x16f44e488010722 0x12e448485e11b7e 0xa445f284cf10f2 0x1e3c0d5890c8f1f))))))))) (q (q (q (q (q (q (q (q (w 0x1a0648b89110d02 0x11120d5c1ab122d 0x2f940d5891b19c6 0x37ca0d5c9090522) (w 0x1e3e34184458d9e 0x2a841b4898d0691 0x1e6e1c88d148f33 0x784035835f0129)) (q (w 0x16cc1da83ad0ad2 0xa0430683891b82 0x1e6c1a483a109ce 0x10b441a85bd0f32) (w 0x245c5f285e1084a 0x1e3c49d8b391212 0x178434081ab121a 0x244448b829117ca))) (q (q (w 0x2ae45eb847c812b 0x246c39085071216 0x241448982230abe 0x12e41488be50bc2) (w 0x35b40f18b808357 0xf0c59a90431fd2 0x3d6441a842900e2 0x243423181ab032e)) (q (w 0x18b418e8329037a 0x15f43e78ae70c4e 0xa4448289130aee 0x3d245048857084a) (w 0x2f944de853f0bc2 0x37b42ea41e3935a 0x1c4c1bb8b810fee 0x22640388c771ada)))) (q (q (q (w 0x2f944828541085e 0x36821a4c0950522 0x131c02b43778b7a 0x20ac35e43a188b6) (w 0x2e6c36485070666 0x246c2d489b3051e 0x20d460c811f0126 0x19340fe81971132)) (q (w 0x1ac1be890b10ae 0xc741948f128127 0xf0c4458b81051e 0x2252214c2910852) (w 0x19b4194831d0356 0x200480282231236 0x24c21488350106 0xeb41db839100d6))) (q (q (w 0x242c1d0890d0b9e 0x78c1af836306ee 0xa442b889051226 0x215c21285bd08b6) (w 0x26f429f85e11e92 0xd22049c9ad17ca 0x1d2c39f87ed0f2a 0x13042688f7f121a)) (q (w 0x32b44828913098e 0x1fcc2ea84030e6a 0x215c19588790126 0x2f944888917012a) (w 0x4840d841ab8522 0x1e7c3c184610816 0x20543a487470886 0xc7444a901d1216))))) (q (q (q (q (w 0x244c48d87210652 0xa445f285e1120a 0x380c4888917012a 0x78e48889170b7a) (w 0x2ec1c685071a95 0x78c486805719ee 0x1fcc2ea85fb0356 0x24c39a87a90f82)) (q (w 0x2f9442b832b10f2 0x16f422d864d0522 0x15e4888917012a 0x1ea43d1822d13dd) (w 0x45c22187cf08be 0x3ccc485837d06be 0x1e6c0c783b5076e 0x10b449d88351ac6))) (q (q (w 0x15c575890d098e 0x16f45f288b9084a 0x15e4888917012a 0xa445758d1d1219) (w 0x1562049cbe50bc2 0x31dc13f418f98ee 0xd2c19488990357 0x215c14889051226)) (q (w 0x1ff43b787170126 0x245c04a80570c4a 0x15e5f285e10522 0x2422049c507067d) (w 0x25625c84c717d2 0x35d441a8aa70a39 0x2bac486893b027a 0x78e5f285e1122e)))) (q (q (q (w 0x2f9449d851d1069 0x243449d80951af6 0x324c1af891715d6 0x15c0f187f3135a) (w 0x245c5538be50bc2 0xf6c69b4095827a 0x78e2fd87a70d72 0x2dd41c185171a15)) (q (w 0xd2c1f1877f186a 0x1dbc3e387470e92 0x1ff43fd81e703ca 0x19ac0f185d50b36) (w 0xc74148856b162a 0x8b62f08d110652 0x1c5c5dc82270289 0x6f4485844101a2))) (q (q (w 0x11c423c87fd0fe2 0x24242ea87ff1462 0x12e41f084c70f4e 0xca418e829100ae) (w 0x3444482809510ae 0x279a0decbe50bc2 0x2c54116866b03c6 0x15c2f08d11037a)) (q (w 0xca418e891b0522 0x78e5f28913120a 0x141c3bb8cf71921 0x99c2fd86bf0e8e) (w 0x32b434f85d50666 0x1cdc3fb87c70696 0x206c40b88190ede 0x244c18e832903c6)))))) (q (q (q (q (q (w 0x2f9404a88570bc2 0x32420f1c91b0522 0x35b44958777134e 0xc745ba87470e86) (w 0x3d2a113c3db0696 0x28f44de822d8eee 0x89c18e87a90e8e 0x8b451e422787b6)) (q (w 0xc74116c3db0e8e 0x89c3b389bd067f 0x18040f2859a844f 0xe961d2890a8693) (w 0x80441a8b8d0b39 0x2dd41d2806b00e2 0x1dbc38b834b063a 0x89c3128ac50ffa))) (q (q (w 0x215c2f089051226 0x2ee41488be5012a 0x15c2b5890b0692 0x78c48683a90652) (w 0xa4441b86511236 0x15c2b5809510ae 0x1d2a0f1cbe50bc2 0x24c4355840705a6)) (q (w 0x24bc78d81ff0bb6 0x244c336832918ce 0x15c2c985e1120a 0x78c100c29117ca) (w 0x17fc300833e83c7 0x36bc34f85d5036e 0x29f44d689bd0fe2 0x89e14885e10fb6)))) (q (q (q (w 0x215c148883703c6 0x15c2f0856b012a 0x78e489890517ca 0x1a7c3f18c5b1921) (w 0x205c40c87f70f8e 0x2cec68542d38522 0xb4c0de822d162a 0x1d841a583410666)) (q (w 0x1d24114877706ce 0x17ec2ff86010e8e 0x20dc11382011236 0x15c2f0856b0522) (w 0x25442b8329063a 0x8a65f28913120a 0x236c116c4070a91 0x1d243bf83e3186a))) (q (q (w 0x34441a489e70e8e 0x1fec4de87c7037a 0xca411485d50fe6 0x78c364890d063a) (w 0x244c11382011236 0xa4441b8651120a 0x15c2b5809510ae 0x30d20f1cbe50bc2)) (q (w 0x10ba114c5e11a22 0xe9433580710bd6 0xd2c1998b750d76 0x8a448686c90752) (w 0x244c3a387490f02 0x15c2b58651120a 0x2f9404a88571236 0x1a7c18e83290522))))) (q (q (q (q (w 0x1dbc38b87f3102e 0x1f4c2fd85ff0c02 0x314469187d7135a 0x15c2f081e31926) (w 0x1e9a0f1c29117ca 0xc74688842b0652 0xda4484433f8bc2 0x141c29989a70502)) (q (w 0x1aec35f8d6d0cfa 0xca4199874316ea 0x1b241d4890b0696 0x1a7c18e833f121a) (w 0x1dbc4dd87f3102e 0x1f4c2fd86011236 0x348c3eb87cd135a 0x78c1af8c9318a2))) (q (q (w 0x244c1488651106e 0x15ac5f285e1120a 0xc0404a885700ae 0x8020f1c09503fa) (w 0x2f942f08d2316c6 0x245a100c29100ae 0x80448d81e31516 0x6f4116838283c7)) (q (w 0x1d243bf822907c6 0x1fd41a481e70e8e 0xd7c194831d13ce 0x1fec3e387f3137a) (w 0x15ac41b8c51044e 0x15c48989050bc2 0x25442b82910baa 0x6f60f1890d17ca)))) (q (q (q (w 0x89e2638a311211 0x344458a84cb0f4d 0xb4c5ba42298bc2 0x178440a87d11926) (w 0x8b63a387770e92 0x19ac3438d370d85 0xccc116833f0452 0x18043a483670696)) (q (w 0x192c0de85fb0bfe 0x243418e8329122e 0x20dc482891303c6 0x15ac04a88570522) (w 0x80448d85e100ae 0x6f6487805797ca 0x16dc15941e38b86 0xa44549890f1222))) (q (q (w 0x19461088eb00ae 0x15c6f2890e8403 0x1b24114ce1b11d6 0x80632882011236) (w 0x8b636486510451 0x246c3368a531131 0x24242218065045a 0x61457588570402)) (q (w 0x8063648de4830b 0x243c32881851236 0x61661088eb00ae 0x8a2116c85b1235) (w 0x8a60c2890b0c9e 0x308411486c90459 0x1b240c2890b0e42 0x190c1e941858452))))))) (q (q (q (q (q (q (w 0x14645714229891e 0x24341138064845b 0xcf41164227830a 0x3a8a140c899045b) (w 0x1940c286830d9e 0x2d3c61587428567 0xc743e5876f0e2e 0x215c6e58547048a)) (q (w 0x243448289130566 0x30844758227030a 0x246c67189090a0e 0xf24332424580ca) (w 0x4d417b8e77092a 0x9f403242b38c9e 0x37da13ec185121a 0x24243aa844d0dd6))) (q (q (w 0x3084475885704fa 0x289c2a387cb0e2e 0x9142838185121a 0x3a8a169c065044e) (w 0x1254323833f873e 0x914169813505ee 0xb6c48742458c9e 0x25661088eb012a)) (q (w 0x215c13e86491211 0x23ac0328a27012a 0x91612284891842 0x9f61c7808d1e65) (w 0x89c0c282811219 0x194122891b0cda 0xa0613e8490848b 0xb4e09e8aa71e39)))) (q (q (q (w 0xd061db84250d5d 0x308447582d30379 0xdcc776880085a7 0x23ac1c78057121e) (w 0x6f21b3c2451842 0xd9c2488d6106e6 0x91461088eb1172 0xd41a08908837b)) (q (w 0x8ac2fc8591007a 0xb5c44c86c30c2a 0x1a2c5b8863d1caa 0x1984367890d1172) (w 0xe3c4008387030a 0x8a41c68f1d1dda 0x30844758057121e 0x1a0c3278245037a))) (q (q (w 0xba464f434180ca 0x24240d98c7d05d3 0x5f41f58da50b22 0x10b402b890f00ca) (w 0x35ea1b3c185121a 0xedc01a89690bbe 0xd04687883506ce 0x8a41c78eed1002)) (q (w 0x1943418057121e 0x89c3278185121a 0xb4c42b824511d6 0x23ac0f181bd1842) (w 0x161474541bd9842 0xd4558422788e2 0x11d2114c6431cae 0xedc02f822905fa))))) (q (q (q (q (w 0x243c113817d1552 0xe8448481fd00ae 0x6144868065037a 0x28dc484417d83c6) (w 0x1941d0805702fa 0x6d40de8185121a 0x1965368b4e80af 0x1d943b687c70ba1)) (q (w 0x15c04a885682fb 0x14242248ac280af 0x61609b81ae812b 0x25a202bc057122d) (w 0x72c10b903d0496 0x7cc71a85bb03de 0x8ec33f8aec836b 0x78e33b86d2837b))) (q (q (w 0x34120b5c0fb02d5 0x9437a41ef850a 0x144c4db811f192e 0x8a62ee820a842f) (w 0x3722122c25117c1 0xf3c67442d39a96 0x14b42998cc685fb 0xd9e03483b28683)) (q (w 0xb4a1cfc4c9129d 0x318a169c659071a 0x6d435043a18a6e 0x820dac1f31a5a) (w 0x2f145c543a59942 0x102e48f80568753 0x253a214c2a91889 0xbf2217c95f0056)))) (q (q (q (w 0x3dc010445f8a6a 0x14c764447d8212 0x2b8c196831f04ce 0x396c4f980db01d6) (w 0x14442a28b190cda 0x82029c4c70886 0xc7e002838d179a 0x179c0a9807d0041)) (q (w 0x195429a8e54865b 0x14762758a288913 0x2b522accc6f1915 0x3bbc7f845779b76) (w 0x2cd4653862b0c52 0x14647608c5d18ee 0x15f60a2811d18b6 0xac40028455100d))) (q (q (w 0x1b641bd8bcb0042 0x1741d7437b826a 0x4e40c2458580d2 0x15c5838ef6830b) (w 0x2e844d18b708b3b 0x21b22d4c65d026e 0x133c43f417182e2 0x3b0426d44cf898e)) (q (w 0x173e19280568b77 0x21722e8cb4f1f55 0x15b426b45db8222 0xfd46c945dd8b6e) (w 0x15b44e78ad706f2 0xe42e743798b6e 0x270c1bc80208bd7 0xf4a1bcc56d0c9a)))))) (q (q (q (q (q (w 0x3bb40d7838d06e6 0x17ac2ee8379085e 0x15b405d86a90d62 0x150454386cf0b6e) (w 0x19f422b88b286f3 0x7640658f0087a7 0xa6c2f98a6b037a 0xf4c00f836b1b26)) (q (w 0x16dc2b6819f15d2 0x378a065c2b10072 0x311c310419f8bf2 0x6f6148842d1792) (w 0x1c5c1a581ab1141 0x188419087fd0ede 0x22821e9c2911242 0x115e490871718ee))) (q (q (w 0x58c5a3806d167d 0x115c3d284630c62 0x10ac2138563166a 0xe2400a849b07a6) (w 0x250407389210046 0xd0c01d41638bf6 0x10cc11d86170cf6 0x58c2d883b103ee)) (q (w 0x250407381bd1076 0x177c6ed839d072e 0x364c0d981d5006a 0x15c43268373117a) (w 0x13400980bb0bf6 0x15b41bc85b715be 0x34fa01dc03900ae 0x17ec1ce89610522)))) (q (q (q (w 0x32c6ad8039009a 0x4c05d803b0042 0x15b42db84d706f2 0x38cc53880c88077) (w 0xde42db803b05ea 0xde401c804d044a 0x3b0c05b403b85b6 0x15b401c864d0076)) (q (w 0x22ca01dc3790b6e 0x9dc65482b108aa 0x376a05bc5b70ada 0x364c12781d9006a) (w 0x2ee2db829b0072 0x612064c6cb046d 0x3722065c0bb06e6 0x2eca0b1c5b70ada))) (q (q (w 0x2dc1158c3d0d52 0x16dc2b6858b1bc6 0x228a05bca870072 0x25bc0dec5071a76) (w 0xa4477484891caa 0x8ac5d941f791ea 0x1b2c701819f0a7a 0x238c05b83f103ee)) (q (w 0x32c0b185fb150e 0x16dc2b6864d0176 0xda05bc03b0072 0x1b3a05dc6cb0b9e) (w 0x2a1c05d8953009a 0x2ee01c85b71cee 0x2ec3c286c91625 0x2a1c01c80570b6e))))) (q (q (q (q (w 0x32e01b896c8177 0x44a94163864a 0xec05b80ba833f 0x6d426b87bc8077) (w 0x16dc01d82f50026 0x34f444f403b8ada 0x2ee6758220816f 0x6d61498ad1193d)) (q (w 0x7de6df89c90041 0x159a11bcc970b59 0x13d434c42778876 0x19bc28489be8537) (w 0xf4e194874886f3 0x10ee1928ab300ad 0x115e43f80011101 0x10ee21d8ae1006d))) (q (q (w 0x5144d3832b0019 0x325c3e58717004a 0x14f62a387bf1376 0x36d41d2c1850749) (w 0x135a2b1c4fb0c32 0x13443644d78c86 0x24022c5c85f064a 0x23cc0a885b7864a)) (q (w 0x15c17b8b7f10aa 0x1b439c45cf85e2 0x49a2eec88b0dce 0x15342f18c95135e) (w 0x14242878c350786 0x49e3f78593161a 0xd2c64683bf1681 0x1f2c3b787170e6e)))) (q (q (q (w 0x1b3c34d85dd024e 0x5444c5842f1be6 0x35407180d10522 0x49e02b83250376) (w 0x13ec0fb84d708e5 0x49c4af88bb1282 0x3442de82f7064a 0x49e178805701ce)) (q (w 0x25540a8832512f1 0xbc402b82f7024e 0xc940a88938824f 0x12d226bc0571242) (w 0x3e6225ac79b084a 0x7dc27384f9185e 0x207c424806b096a 0x10bc0dd86db1b3a))) (q (q (w 0x15c0a885bd12f2 0xf8a25ac2f105ee 0xc9425a43e384ca 0xd9225ac2f100ae) (w 0x15ec38489610afa 0x178c31782a519e2 0x26b43488eef0bbe 0x1d943b389db14ba)) (q (w 0x3e545a04365844a 0xa9415f875316be 0xd941a58d670e12 0x257c1128291028a) (w 0x1bc1908319064a 0xefa1b2cd9d00da 0x3bbc104834b054a 0x1c5452e8b5f0eda)))))))) (q (q (q (q (q (q (w 0x1bc148870f0e26 0x1d9c40e420980da 0xafc3a98a5d16be 0xa445ac86f1054a) (w 0xf521dfc3210632 0x1bbc1a58eef1ace 0x1dcc1b287cb0ede 0x1b41048145077e)) (q (w 0x8941488d9d00de 0x177c4f642098642 0x3b54104895486cb 0x164c26b8127096a) (w 0xbdc21d8b7f0076 0x162c2e782f100ae 0x49e178805705ee 0x12e14881bb0095))) (q (q (w 0x8262de838d0541 0x158a1dfc5bd0f0a 0x2aac42743d5889a 0x1e1416c886f0b66) (w 0x190c2de838d142e 0x21b446083d5077e 0xec42a83250522 0xbc402b82f716fe)) (q (w 0x104c00a43bf824e 0xddc5d0848f06ba 0x190c326838d19a2 0x5420e85b2896b) (w 0x125424783a505b2 0x13f425a42d99742 0x824076863d0d2e 0x33c4317857b06be)))) (q (q (q (w 0x26b43488eef0bbe 0x164c0dd804b14ba 0x89417880570076 0x1ae220ec12708f6) (w 0x122c25ac5370c1a 0x19dc14f869509d2 0x2ca2245c64d0d8a 0x190c50b81171982)) (q (w 0x1074245897b0412 0xefc093803b0522 0x10943e589ca883b 0x11c68c88970e2e) (w 0xe3450b8117030a 0x12d47d3448b8b7a 0x135e14f869509d2 0x190c24589030d8a))) (q (q (w 0x135a2b1c64d0c7a 0x82432686c50cee 0xec20e88f10ac6 0x49c178805716fe) (w 0x326421f441d877e 0x123c1ae80830826 0x33446ed83771742 0x190c32685bd071a)) (q (w 0xd742b48bd286bb 0x39c4a281bb0412 0x13a425a8a6486ef 0x1b1433b829f0d2a) (w 0x251402589ad06ee 0x164c20e80e711e2 0x10ec5bf803b0c9a 0x11ec11282f100ae))))) (q (q (q (q (w 0x8221bbc3bf024e 0x23c4481848b0c86 0x21c419e8890883b 0xd7c08b8b291b6e) (w 0x824321835d142e 0x280420e85ab0522 0x2dfc01d83770b3a 0x49c17880570876)) (q (w 0xc8c02b4209877e 0xe4c2de82d886ef 0x235c23884f7091a 0x3bbc317857b06be) (w 0x6ec0258a5d135a 0x19342c98377110a 0x89417880570076 0x49c104844d08f6))) (q (q (w 0x3446578ad485b3 0x824093801305b2 0xbc402b8b7f1fb2 0x826093820907aa) (w 0x376a16ccc65024d 0x28240358ce506be 0x25e40dd804b1966 0xa4436e832501ce)) (q (w 0x164c2db82d90b7a 0xbc402b8b7f0076 0xefc093847b044a 0x82421d84450412) (w 0x29402b4127983e 0x82602a86ec814b 0x8216cc32512bd 0x56c6c1812d0102)))) (q (q (q (w 0x20607f81931466 0x2f4a1bbc4251a31 0x12c2b4835d135a 0x16f41c6869b0542) (w 0xc8c44183d51406 0xc944b6804d12a6 0xbdc17880570376 0x258c4b388f5183e)) (q (w 0x164c5bf843b024e 0x138c00a403b8076 0x13f4532412789e6 0xc9405242a189d2) (w 0x21fc0838c3686bb 0x4192802a8727 0xf5614885d4877f 0xaa20ec8c71479))) (q (q (w 0xb2a21dc00113ae 0xd6a21fc2ad01f2 0x1de0a9816b00ee 0x820b5c5090811) (w 0x102651286190212 0x15d2222c0011141 0x4cc010448b8642 0x67e0cf8942891b)) (q (w 0x13bc25ac32b1099 0x7c0d78d1689af 0x13c427680150036 0x12362468ada835f) (w 0x2b6a284c57700ad 0x2882246c48d025e 0x2f6c5fd4563889e 0x15de5d88c808aeb)))))) (q (q (q (w 0x22022bec4fd0305 0x2b04451458b89f6 0x48e0918d188b3b 0x10dc2188e7d189d) (w 0x173e00a8aac8b7b 0x22222eecfad1201 0x302a2f5c98b0656 0x17ce62a810d1156)) (q (w 0x2c40558249013d 0x2ae00d86ac813f 0x926279900509c6 0x9da055c01f0155) (w 0x353c0554277832e 0x9de0cb8277175a 0x151a2e7c01b0b9d 0x12a4055461598e2))) (q (w 0x19dc362829f0d2a 0x13a427e80aa853f 0x139427b80aa8c2f 0x189e3478c7c89ef) (w 0x19265e4899d1b79 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16979255381),(2,127008022667411),(4,1108003719927611545),(6,207993875794555023565875363844),(9,163),(10,119860593524869),(12,123709488251087),(13,119860593524871),(15,119860593524883),(16,9798992004),(18,153933305790469),(21,138546787311701),(24,1116971878935412798),(27,138555177050236),(28,15504023733),(29,2040039),(30,118211795525765),(32,31133566403653505653219348),(35,1261054628464893974),(36,6896712543703496560642099014475796),(37,15348168506968719663145),(38,1139537711398584407),(39,10551960982613777399815),(40,1148538315932745878),(41,314474552821496187610827604021),(43,1474612),(50,210564999929897),(58,19948751844240868136501252),(59,4279989567306056674019465418129553),(64,9187437916593593720977),(66,1261090914496323609),(73,1720497661725335583),(74,436899747497435206),(78,224857241894961),(79,515044717463179285298995593348),(80,115465624213971494951698470),(81,9445746396615687774361),(82,8412152194057900466201),(83,8560226112736332939399),(85,14631420108),(91,7821991504885175713840),(92,10551960982613777358867),(93,792320012448562785433919438901),(94,495449291633590320),(97,74357276821027540949966995),(100,139104932864219),(101,138555176222816),(102,117110136447109),(103,7748474768760792842387),(108,1144051210187161700),(112,53332488470545),(116,1139547610023649464),(118,139104060399773),(122,99516339626118),(136,136903425990740),(137,557140121105158535093331165341),(138,139653010940118),(145,1044958823239434373),(146,9335174018560729006104),(147,1013431426018943109),(157,1031448572636569773),(161,1013428127954018461),(168,76473081297118850762317849),(177,138555175993397),(178,1144051209918726168),(179,1720444883556876319),(181,1540284404982276118),(184,138550612819992),(190,1445725305884565583),(194,14429642884),(195,8560316187477793636484),(196,548888),(197,1860056472005165118),(199,53174799168554637821224831493932834841),(207,1139533865390080096),(208,130857387729111),(209,1616862093402497118),(210,16913375373),(211,9335047913926496157736),(212,74357387411401296009511065),(213,5679337158002905140103077129609241),(214,574473397570477072627467960454),(215,1139534415615705294),(216,14942245541958624911366),(218,3984857030433857282065),(222,8265145717565153869872),(224,107604728577300715888910341),(225,10773132750418941878276),(226,762659319474213650280250245124),(227,10773348927599370608644),(236,810742502202318980),(237,125909182669013),(238,1026915284316102788),(239,1026919682362613892),(241,1157565308813115616),(244,1720444883556818975),(245,6004321182255329130283131967184932),(247,6490680590218210865775342847909919),(251,120960574529670),(253,1035923583082487942),(255,4686036001307275018281),(256,1148554810687791329),(257,15975119085003753037832),(260,32040297675368920990933023),(264,815249400431542409),(265,1049438230926401684),(267,56830176156968597781785874137180528665),(271,9335083926778918805640),(272,1819630179841818677),(273,1148554809278431392),(274,876630),(275,616564265711256720180036141224),(276,55833579653918118725079969400975835161),(278,572024229395660831),(280,9335174024058354057312),(281,58488181990142461536291120857374621727),(283,8052963448264860111174443603304473),(285,102266259734690),(290,130302598029444),(291,123709353599109),(292,123709890871453),(294,1540281106178498585),(299,9408965508355497230498),(301,10551960975468025602070),(302,1612464595372122159),(306,123622995624126564679229460),(308,8560320698774472671368),(309,9335160511064878801074),(311,139654017458353),(315,9445746396616157536401),(316,16040902799),(318,64987105338097116107686033),(319,1783483730783207455),(320,67103315818233075869073553),(321,175925014814737),(323,7139722649295479787338479968788509),(324,9335079443514820132892),(325,487342838038736814490699823327676000280642),(327,279245718563242001),(333,1153060608667295901),(334,11879645328),(335,1148557009912324302),(336,9335047913376740253780),(337,8276203673190378826876190141726749),(339,1139536064413335652),(345,77078208447364100055646361),(347,18279035132506756234434826404314103812),(349,63477573991950504935607605853692813374),(350,115460348701902382260281454),(360,9298280535365206507668),(361,1071984270166966487),(362,1139548160517644493),(364,138552827101237),(365,16711983257),(368,104465954029718),(372,1589793210866278417),(374,12416524340),(380,1044949476651892871),(381,139649050722388),(382,9445881518899636977883),(387,140204713124021),(389,1148557008368713909),(390,32038858743756181790359570),(392,572024230267830320),(393,572017631654445087),(394,2555846082063747991168796903096350),(399,8523364150336061382788),(406,5903665252851260752018),(415,77078208483385201164230806),(416,9408852910117939150934),(420,1612345298024521769),(422,572025879065829446),(426,4612122919274128515092),(427,1040449723772059783),(428,896305396087570564),(429,950348591616016516),(430,8412278300897062494233),(434,71632913550755697346813972),(435,1044942876897771655),(442,1031448024021835924),(443,127556637466705),(444,4612172460519632625751),(445,118209849327769),(449,1468220762757849094),(450,1824013929413140486),(457,7822234720708013490204),(458,999917328669024391),(459,1139528367697231896),(461,1035945575865442438),(462,1139528367697362984),(463,9298113844446847803421),(464,1148554259388358860),(466,1040449725516628100),(468,14094924830806597419078),(476,3763487110841554223108),(477,13023761630398553096200),(478,12839492374438441811996),(479,5839167541),(480,122106193731505510311919660),(481,15053020595190753755202),(483,923326993851793540),(484,5213210692822744265033586547376278),(485,32946955232168386186657838),(486,932334193106534532),(488,14093884496543895789647),(489,1842040974185283630),(490,1657393389731881001),(491,77380587521265688409940052),(497,58491711198742370810111272034475646996),(499,196821105041475),(502,8449626711986783191181),(503,8560316192426536075462),(507,1265581320789745743),(508,7859245309593845407878),(509,4787215711312213236697871265726632),(510,9445872497402972569762),(511,13209409044479287631951),(514,2150158271677700482952799449350159),(516,1139528917520195718),(517,138001058529332),(518,140204713124060),(519,1139548161390157981),(526,4237604392511168465614293986215336967884095532),(528,1819524075560353845),(532,117110136406169),(535,138552828133500),(538,37480722248663321169739820),(541,1531277205459083284),(542,8744779117462530351145),(543,117110136406163),(546,139102582906910),(547,1585336894333083677),(555,1139528367697264668),(556,5152341175650657633694390588588182),(559,9445881518899636953303),(563,122060220711091),(564,4259929638372505564529364692962680494338179138),(566,9335083949869669720237),(571,1031445275242373267),(574,117108525670534),(578,12618036868861837647879),(580,140202431144086),(581,314470321581096005162735452213),(582,8523395679379461972100),(584,122060220711062),(587,123709488226454),(588,9076798001593164652711),(594,1531276106215890964),(595,262470492258846274375257702404),(597,1585320401457348625),(598,4650222659586080175621638772194707298239266894),(599,76775866352537745550262422),(600,139104865665236),(601,122608030015634),(602,85772108537880),(603,41542878107970445532528149560772698246),(609,792358703388123861765218181137),(615,954848891298914397),(617,202317521879085),(619,8302030245795137036312),(621,2515281262251981731506388558430236),(622,554660008236449403129098764424),(635,139103053717710),(639,76171514123198172359172303),(640,8265136760400524206236),(642,3925075450783618377343316166826187305271738372),(644,7933059319580740075572),(646,1585320401323122719),(654,123709353992340),(655,38387453520386983784161311),(660,3726625135248686653445),(668,572013783229685813),(669,1139547059999383758),(670,20771155060631400615686471342157381638),(671,14021128846212858519629),(674,4686035998007800537108),(680,1139548159779528865),(683,139103456305349),(684,58492928527080002236423596970835386388),(685,1139527816062607517),(689,120410818715796),(695,15436906723),(697,423386195406520339),(698,9076843046387410665607),(699,1032497610030097378361870131285),(702,9334975827192111595660),(704,1139547610292166869),(706,114362363994247),(707,1139547610023633080),(709,9335047914476721061916),(718,1441275034584481840),(719,108207052178234428816678950),(720,574473397349116151990498689177),(721,108206793811227406198693986),(722,37480722248659472879042604),(723,968378385436033177),(724,1013428127349883027),(725,116558702215221),(726,983009019209995691254937231378),(727,1148541614467752086),(729,1071984270166769830),(731,138549739823144),(733,479138177808791629520348145696749822427164),(734,8302016733900568805522),(735,1657454959228485679),(742,1333121018059104264),(743,981900731069595794),(744,14906410433264178602025),(745,954816453692547156),(746,1657393389731881008),(747,13134536697925339521029),(748,210015244632123),(749,136903425425432),(750,138549740666920),(755,720662262310944901),(756,37782953658532082238308398),(757,16912711787),(758,13429788191944442740780),(761,990909028359381125),(762,30528513261094473681895444),(763,117112082473093),(764,138554371571884),(771,1013431976714281105),(772,7748194942240954539450896461873196),(773,10920936388789107236900),(775,1117016417478811854),(776,1153061709319676061),(777,1144045712361316558),(778,4685968444013859799102),(779,139103053660317),(780,139102516387987),(782,197369720045648),(787,37782510914157411832086548),(793,1927607717301207090),(800,1139547610023633044),(804,3579082704007037354001),(817,136901949825159),(820,124829523650771927402537022),(824,262472608100405034161413668908),(838,71632581495848822443917348),(840,15385071001762416369684),(846,2515281262251981731508037960089628),(847,202317387923497),(850,32040297760945562395926534),(857,1540300897656692758),(859,1108003719121936531),(863,1153061708313116862),(864,38388006850642804671242262),(874,1771072099553237975047),(875,74356280539202878757347477),(876,968375085693083783),(879,968375087102476438),(880,1878069770868924493),(881,1823994134176776196),(882,3318039),(883,1842008532686258180),(884,391842307055493139),(887,3547445),(888,1751958533056086060),(889,1032519373351505834276999733268),(890,262474421489161483201370275844),(891,1148541614467629209),(892,3252489),(893,3394583752915957235732),(894,3481873),(895,11275468849),(896,1769972931565568044),(897,17114325164),(898,12148048020),(901,4612122915425703157785),(904,175930383605791),(906,3514649),(907,3547417),(908,3579091736498750930966),(909,1153061707440578720),(910,17181909173),(911,3383583),(913,3547423),(915,3252517),(917,3579060207449779937300),(918,3252519),(919,126454307012661),(920,495455339148984400),(923,3547433),(924,1771072098453726347272),(926,1121518367436087446),(928,14499618272979467206722),(929,1783483730447679532),(930,2515281263158786803703400460992540),(931,1819512527466643500),(932,1842030525603495980),(933,14942340130748496445506),(934,1878068121400131634),(936,15384967400829044949012),(939,123709689569486),(940,936862535100989575),(941,37480611379034499618013212),(942,3350845),(945,186922681524277),(951,3547457),(952,314474552710833742515486244940),(954,3252549),(957,572025879065395231),(959,3318087),(962,140204713124072),(963,3318109),(964,125906229469332),(965,990909029768470675),(966,756685010740740136),(968,9445881522749001547966),(969,9297969744653746610197),(974,2941269),(979,33551491928950896100589612),(981,9371909852130196578344),(983,3514711),(987,7933032305682778603656),(988,1657454962382864432),(989,1121531562716209305),(993,60479649857553),(995,3514721),(1000,3449189),(1006,3449191),(1007,3481959),(1009,123324010841229073163264048),(1010,307042076661112988414421516332),(1012,1139527817807437981),(1013,6678405983748827086872),(1019,3481969),(1020,1008886589873487968),(1023,4058770141607484588068),(1026,1121479879092576280),(1028,963853893275656326),(1029,4686022490508124454999),(1030,13134568224770857803817),(1033,9335065928322052685958),(1039,16912711733),(1045,138001461330070),(1046,16711590036),(1047,725163654659670032),(1048,136354073264332),(1057,4685959440113609343012),(1058,92367500075048),(1064,77078245408419438575181986),(1065,1148557009174143191),(1068,140204713124024),(1075,9298271529816292950212),(1081,9408979014756534509774),(1082,309517654545131344502293037076),(1086,136349710737540),(1093,15089828501747556081668),(1098,1711437685778587740),(1101,959381083127947397),(1102,70126147105799939059515524),(1108,572017632325476383),(1115,118211795796103),(1119,140204444491957),(1121,968382783885197465),(1122,626467786025530756280627101858),(1123,14021056788617746849869),(1125,8265109703064537825376),(1127,222108462727197),(1128,2150175605558518084890695901233196),(1129,1031448573777354916),(1130,140754468700371),(1131,139102919499972),(1132,1031445275242807444),(1133,108210888628097960200814670),(1134,1720444885033345118),(1135,77380661434351023514378446),(1137,131406069620886),(1139,9372067511108141121686),(1143,1153060607593455764),(1150,117111143178387),(1155,1153060607929000084),(1162,911161349156650691078725697564),(1169,9408668237791386419350),(1171,262472305868950137102397882384),(1173,122407650373614628820762655),(1176,1819524075560099884),(1177,727993369604457245891442688020),(1179,136349240836228),(1197,15385147574503235821645),(1210,123314344747336098826960923),(1215,1860056472005361702),(1220,1333157305701015593),(1224,140754468700379),(1228,12618036870511105556559),(1229,9335178537559157022773),(1230,2892057),(1231,9076694405056497369223),(1232,1107989974287294614),(1233,1108009218089869462),(1234,1720444885033271343),(1236,8560316187477793742984),(1237,1720444882952806462),(1238,3416421),(1240,3468379737509561810964),(1242,3579060201952221798408),(1243,12618009843414641926169),(1244,127008962699430),(1245,3383639),(1246,3416445),(1248,4612235513113774637133),(1249,1126035161941188755),(1250,1022608294704956338390071697430),(1251,1720444884832018494),(1253,1585336894332993567),(1254,1265563178176782358),(1255,8560320698775479427205),(1257,9187509919754825744405),(1258,1153061709319864540),(1261,3383679),(1262,3137917),(1263,3579091711206292111377),(1264,10330361342607443001361),(1265,4612235518062315143248),(1266,1148557009912430812),(1269,1121522214585303173),(1270,33249444991014926211686420),(1272,562167573879150958004445300478435702440002),(1273,3579091739247999860758),(1274,1837514832556367876),(1275,140204713124069),(1276,12544168821173281521669),(1277,9224480046622016987283),(1278,140204712927452),(1279,1139547611433074913),(1282,9371905340287721914396),(1284,3416405),(1285,46525130010744942251767831227258888217),(1286,1062975421309026473),(1287,4685936921015491280927),(1288,1139537164662710374),(1289,828750302903738501),(1290,136348636086288),(1292,115465033918161135642271766),(1293,3579082725447514112020),(1294,1153045214564942031),(1295,122060220317831),(1297,3579091739247999762454),(1301,6641530511650326749316),(1302,7748667831708851914846762539794462),(1303,3137905),(1306,120960574726291),(1308,9408965512753543889007),(1309,226505905651792),(1310,262470492037476332793191841836),(1311,1116972981131706408),(1312,1153060607123431581),(1313,101167217746067),(1314,117110337872019),(1315,136905707946153),(1316,968383332164452484),(1317,136904768676024),(1318,120960709206164),(1319,1148522370933604502),(1320,1932097572630618143),(1322,21476401200),(1323,1139527817807241364),(1324,1108003719121903763),(1326,3416373),(1328,1121522212571250712),(1331,30528992889958886600376340),(1332,140202162667727),(1333,140200551743650),(1337,1031448573777354885),(1338,21475344401),(1339,725163659088871452),(1340,9150544413602230616196),(1341,140754468700269),(1342,3383655),(1343,13134545706772720951337),(1344,1720444883154198590),(1345,116010826121366),(1346,140200081907862),(1348,122060220809369),(1349,140204444491960),(1350,140204712927445),(1353,572025879065509936),(1355,3579082729299630088217),(1356,12349513876),(1359,567041223198826934165619024005),(1360,117111746961556),(1361,720660063086346385),(1363,136901613223960),(1367,2629929),(1368,1044961022799683748),(1370,136905708339381),(1371,69826169782320),(1372,4686022493256701829161),(1373,3449175),(1374,3137879),(1375,14647097636781151133702),(1376,175930383663135),(1378,3984960646213588557860),(1379,1819630178432172085),(1380,2150190453584585897409895756611588),(1381,9298203974172413624516),(1382,76171071437359852419358856),(1383,3449129),(1385,1661854653530554404),(1386,118211795779732),(1390,1540300898059345987),(1391,1139538264443338957),(1393,4686022487209388245054),(1394,8191336271656999207062),(1400,4686035998007800537158),(1401,139102516822221),(1403,140204712927451),(1404,101167217746053),(1405,5192923322689352590770411141234705),(1406,1139536613564719249),(1407,15237839337041427152983),(1408,1148557008704381135),(1410,193520556818449),(1412,37783433354950489835978772),(1413,1787965337157812228),(1415,3449113),(1416,1531274456545517588),(1418,1711436586065633372),(1419,1603350193733673028),(1421,1121518367436087494),(1422,1261030437330010129),(1423,193520556679197),(1425,12349513892),(1426,125906430894253),(1427,136901345706132),(1428,279249566853939220),(1429,98967321813032),(1430,9408965512754617892927),(1431,140754200223928),(1432,77380661434359820748185790),(1433,8744783632610385698964),(1434,14610298737421724516418),(1435,3023201),(1436,486442092244631600),(1438,9482747975546707083364),(1440,1333121018595975206),(1441,16711590021),(1442,756674562896945192),(1443,11363577184513824161817),(1444,16711590052),(1445,262472608100405034158728986628),(1446,136901949825174),(1447,175930383654953),(1450,1720444882952634419),(1451,1139536064345972893),(1453,27808430166937916458303496),(1454,139648446742581),(1456,14508622630532926236950536),(1457,1616862093603823717),(1458,1134975281656963095),(1461,1031444175731146949),(1462,127008962683044),(1463,12987264485961411256360),(1464,981902929958592674),(1465,3394583760612538630164),(1466,38085074311363110877102110),(1467,117658214178902),(1468,3984933591627522580497),(1469,120960574455877),(1470,108207937653510898394652755),(1472,1771072099553237975048),(1473,1008859098927800343),(1474,1157565308677652533),(1475,1612349146651058246),(1476,15237506057473788264470),(1477,1720444884832018526),(1479,4685968442363652587568),(1480,4686036005155095838768),(1481,1013422626637553797),(1482,1044948926157881479),(1483,17047216301),(1486,1108009218089869510),(1487,10920936384940078211079),(1488,14430027923),(1489,136353871487108),(1490,954810955395702807),(1492,136905708314808),(1493,1261030437598470149),(1494,9445746396066401747101),(1495,1261037035473543173),(1498,4058770141607283441712),(1499,38386973855492675073204244),(1500,1612345298226176079),(1503,828754151395762311),(1504,4686036001307274641446),(1507,1153060607928934560),(1509,828750302635278469),(1511,1012738318503066872746860396548),(1514,101167217582213),(1515,21104030009140724628202379155176013868),(1516,1035944471051493460),(1518,959382182505652377),(1519,124806919266468),(1521,1013430327111630998),(1524,990909029164490905),(1525,9445881521099733713007),(1527,981899629007347752),(1528,1107986675551035542),(1529,572017632124321840),(1530,76473819184912146277613718),(1531,1612349146651205670),(1534,115465624470698665555320926),(1535,267425577478387965482737369108),(1536,1657394489109307440),(1537,9408668239440653861014),(1538,8117310574342186369157),(1539,1062975420302393508),(1540,123323420585954960468361245),(1542,954848893111279751),(1544,38387453520385336395939878),(1545,1139534415078768788),(1547,1720444883556851799),(1548,572025877991653407),(1549,544757999374593286346489528452),(1552,2039977),(1553,136347965464671),(1554,101167217918085),(1556,8301863581822666064019),(1558,1031441426616230041),(1560,15089733919008555704326),(1561,950348592085876873),(1562,15053020599039849799746),(1564,139104060407987),(1565,1657385142790660173),(1566,138003139313814),(1567,8449568166842102784136),(1568,32038674262800797119340550),(1569,24696938544),(1571,3023129),(1572,16644276349),(1573,4686035998008270356542),(1574,9445881522749001294014),(1576,4058770141607484751920),(1577,1585336894333083733),(1579,9224480048822248685746),(1580,959381083127873669),(1581,1585320401255964703),(1582,1261054626988498963),(1583,572010484359102495),(1587,1612358492500041798),(1588,127557309071495),(1589,16644038719),(1590,13208985767694482530405),(1593,65893984233300869403254917),(1594,193520556802125),(1595,119996218156275477900419097),(1596,131407076188334),(1597,195729983045699),(1599,3099395315889445421062),(1601,15385147562958699274317),(1602,9408965508355497582782),(1604,1261054627659587589),(1606,1261055727171215367),(1607,1612345298024800335),(1611,1540282755445891091),(1612,139653010940109),(1613,8707854109071897763973),(1614,202317522370605),(1615,1333088032106160145),(1617,12581165902558564524052),(1618,1076464776895651990),(1620,108312969494662),(1622,10920927381589449711621),(1623,1040449725718372514),(1624,127008023134361),(1626,1148541614467727558),(1627,118210788769887),(1628,1153045213960446097),(1629,175925082054687),(1630,118209849376915),(1631,1459212463857246217),(1633,262470492332633250670230126598),(1634,1819512527466668073),(1636,1445725307562344510),(1637,1044958823038181538),(1638,279249567927812104),(1639,1117014767808692356),(1640,14430126215),(1641,63473212927221098099327446318045315116),(1642,1157565308677742645),(1643,1139547059999326365),(1645,139104060407995),(1647,1153045214095073440),(1648,1148557008301646014),(1651,140204713123993),(1653,122408425186410819356295234),(1654,119688342092277903713206338),(1655,38386973864499874327928857),(1656,140204713124076),(1657,1117016417478754461),(1658,1657393389127729200),(1660,1117016417277452433),(1661,1585335794821480477),(1662,572013784034836511),(1663,139654017433791),(1664,3579091732646768836616),(1665,959366236432547868),(1666,6490680590218210865775342847918111),(1667,7859209291242790887558),(1668,4058720597063177470000),(1669,3984933620768339263536),(1670,77380661420849021262217422),(1673,127008492937366),(1676,127557309087877),(1679,8781690632659889864870),(1680,3468379745755899019284),(1683,15237452008780970213426),(1684,3579091739247865643028),(1685,14899929223),(1686,1040435979876712614),(1687,4686022494356415168604),(1688,68916594074382001775976583),(1689,1720444885033402462),(1690,959367887847833757),(1692,9408979025202096021672),(1694,572017632325533727),(1696,7895778477331723239472),(1697,7895778477331723239465),(1698,1585320400517718047),(1699,140202431144134),(1700,1139547061006106844),(1702,70126147146351579172995236),(1705,4686036004056188305456),(1706,1139547611433017528),(1707,9408884439714182652111),(1708,6198795139782940852264),(1710,9445881522748464136354),(1711,1139534415078654100),(1712,968382232652865668),(1714,9076626844463339307143),(1715,262463237929012188375112933380),(1716,9335047913923944972316),(1718,14647012049144898576388),(1719,74357129229031411410845828),(1720,7342560826347343609896),(1721,841829452995864751357164568580),(1722,202317388062737),(1726,1720444883556876350),(1727,1720444883556900895),(1728,495449291499372592),(1730,572013784034779167),(1731,1139548160047939757),(1734,6198813158030546354216),(1735,1585320400987488287),(1738,1108003720128938134),(1739,7859128219301800099880),(1742,184667377609375752),(1743,184667377609375749),(1746,125908847091925),(1747,1148557009912316094),(1748,125908847075538),(1749,1153060608667295957),(1750,1603336999258398788),(1751,1603340847884836900),(1752,563003285842878486),(1754,120960574963845),(1758,193520556802065),(1759,120960574529669),(1763,1013430876867518624),(1764,1071984270166999255),(1765,4686036004055785652309),(1766,1031438677165801605),(1768,1603336997177827369),(1772,125908377288852),(1774,1139548160517644445),(1778,140754200477925),(1781,1108003719927685270),(1784,76775866352539395421782166),(1787,117112082899092),(1788,139652338819167),(1789,1139548160517742749),(1790,175926021529617),(1793,140204444549345),(1795,1108007568553951367),(1796,130307430326444),(1798,1108003719927357575),(1806,139102651064525),(1807,1139527817807241369),(1808,1139528917520195737),(1811,125908847075476),(1812,1031445275242569881),(1813,968373436022988947),(1816,125908376780947),(1819,936857587298803845),(1820,1139534415078768836),(1822,202317522141225),(1824,4686022490508124471376),(1825,4685968444013859700798),(1826,990910129816969369),(1827,62871706577752443885592712),(1830,1004416529646256264),(1831,1585320401323089951),(1833,1107983376009314367),(1835,70126147096801536703266948),(1836,1121513417351659677),(1837,4686036005155297280085),(1839,125908376821907),(1841,101165808427143),(1843,8301863581822666064020),(1848,968375085223190663),(1850,64381498707634834069553192),(1851,16712007833),(1853,981897982155882520),(1854,123709689569415),(1855,125908511531156),(1857,122060220711065),(1858,122060220211335),(1862,193528073035870),(1864,127008694296791),(1865,21103746043024152918170034886351994924),(1867,1720497661725851751),(1869,14093884498193163231319),(1870,1067480668794552456),(1873,17181909145),(1876,15906668685),(1878,193520556744781),(1880,139104932864153),(1881,17181909224),(1882,16711491737),(1886,1022438075987951764),(1888,193520556818509),(1890,1116979029519540358),(1898,8412679160296561352741),(1901,4685936921015491215398),(1902,32038674249289998237229062),(1903,1148557009912447198),(1904,136349710696585),(1907,123155772080181),(1908,1008926177124515936),(1910,14899929235),(1911,11363649242107862130708),(1912,995408230879887496),(1913,959382183109771397),(1914,1153060608667254963),(1918,1107985025880760470),(1922,120960574496901),(1927,9076870068535266394247),(1930,828750302635253896),(1931,1720444885033345086),(1933,4686036001307274756144),(1934,136904567349432),(1936,7859141725702904152197),(1942,1126035161940901971),(1943,968375085693083784),(1946,1139534415213011140),(1947,120960709206149),(1948,1139534415213011077),(1950,224857241853998),(1951,262472608211103519599787155502),(1952,1044949476048052369),(1953,2150190453584401461496005454520324),(1955,97318457409577),(1956,1711436585126027349),(1958,402911936794586905668454704529741002719236),(1960,33249260523574189116170278),(1962,402911936794673563889425295793762731180036),(1963,6789203551128319410278),(1965,140204712927389),(1966,12147957908),(1967,12147990681),(1968,3023169),(1970,32040297616812779986280454),(1975,1148517421923115158),(1979,1720444882952634415),(1981,1148522370530853014),(1990,1657385143259996197),(2003,981897982156013608),(2005,222108462784558),(2007,8264952076524132671509),(2010,1153060609606852781),(2012,8412399899736201928725),(2014,262470492037476332793191899182),(2015,88558428450222707931988034),(2016,1261055726500126740),(2017,15369412777),(2020,633902378359595182179548192902),(2025,1932095923027591238),(2027,1657384043412848687),(2028,92369446150184),(2029,837766848812695697),(2030,1143983580423331863),(2031,463924093772226582),(2032,8701468188776658409987367395074069),(2033,1013422629388877957),(2035,756674562762661928),(2037,1720444884831682607),(2041,1116978479696093205),(2045,136345952182359),(2046,136354475008087),(2051,4686035992509906411545),(2052,136347965448279),(2055,202317387915312),(2056,21475344431),(2057,136345280520215),(2059,1148554259522642124),(2060,119860459266183),(2061,136349643104279),(2062,202318663221295),(2064,8560325195776425787526),(2067,1117016417277452494),(2068,16913465397),(2071,314468808837257363755238744070),(2072,13577299089739208851493),(2075,74356280539201229489848452),(2081,2535563671855448907461402672087084),(2087,1616862092127354942),(2090,16644276277),(2093,1657385142521823249),(2097,1139547060267884750),(2105,1153058409240379416)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2753176 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b24111871b0491 0x193602a8c408447 0x187c31283dd0f4d 0x1dfc11f89308ccb) (w 0x236c78b8daf0c3e 0x323c4ed87d10fee 0x278c4078815102e 0x17f45b1856b112a)) (q (w 0xbe211fc66d0bc2 0x27c217cc0ab1cfa 0x2c544f1880f0856 0x19b42b585fd0bc2) (w 0x150c30e84688cdf 0x23741e8866f0996 0xf462f0866d0ad6 0x11a633684c71015))) (q (q (w 0x1ffa1e8c5fd07a1 0x6fe14685e5037e 0x187647a8e031205 0x1eec810800f1139) (w 0xec23a86391866 0x19be72f836f0b86 0x3e9a33dc4fb1b7d 0x159c2b084370a56)) (q (w 0x12dc239443799be 0x185225bc67909ca 0xc243a48e4312ea 0xa141468723031a) (w 0x14646bf8d3d1052 0x225c33fc5fd067a 0x23d408b88fb11da 0x240c01d88f90d96)))) (q (q (q (w 0xbf2340c9010d8a 0x14b601d864b0a5a 0x2252343cde511ed 0xa2a1e8c3d113ba) (w 0x1c3438b8a7d0f96 0x13944c8468b8bfa 0x1a863148d2e8d1f 0x15a354c4f90f15)) (q (w 0x18fc23a46ab984a 0x48e74881228d5b 0x1abe2f28f8d0af1 0x35c2084c1091ce9) (w 0x190c1d683b7139e 0x1ac61b7847108a2 0x1e322d0c36f0b41 0x11346fb8ef314b2))) (q (q (w 0x11c402d8ef08d7b 0x3e9c6ca83690d7a 0x1b6e2268a690caa 0x1af40198e4d1f4d) (w 0x2b5452c8cd10f1a 0x358235ec44d091e 0x22d425486bd06e2 0x1af66ca844d091e)) (q (w 0x1af42388db51ac1 0x197422688b51b2a 0x1b6e6a386da8d7b 0x15a35ec37d0d79) (w 0x42c02b41438286 0x1a0c2ee83250217 0x17f401d88f88dbb 0x225a375c9030d9a))))) (q (q (q (q (w 0x1db40f7422d845a 0x129438a8315147a 0x7be26383290092 0x3d466881390791) (w 0xbc455a82a9058e 0x22d448185dd0e3a 0xc564808b2b0c9e 0x1a6c36783d10d0d)) (q (w 0x23e447d88ed062a 0x193c23d85410076 0xc5648088f1098e 0x15a116c66d0459) (w 0x1b746fb42c7858e 0xf264808315089a 0x240402b86dd1059 0x2caa1e8c901064a))) (q (q (w 0x2dba252c901105a 0x131c21d8a090f82 0x3f402b443b91e6 0x1294068843a8d0f) (w 0x24041e483d111e2 0x15c07e85dc8793 0x23c207ec901064a 0x14dc57243d18dba)) (q (w 0x129645a84891f4e 0xc742a3840103dd 0x1c5c1ed8a090f96 0x1bec0a286270e1e) (w 0x23b434d84a5022e 0x7be263847b11f6 0x131c0f7822d1205 0x215406883c91202)))) (q (q (q (w 0x3f648083d101fa 0xf420f7cb4d00ad 0x240407e80d10876 0x12244fd878c81fb) (w 0x15bc7d3838f0cfa 0x39fc53483710db6 0x193c18a8ad5089a 0xf2601d83c901fa)) (q (w 0x293425c822d1201 0xf2448180fd062a 0xaa61548056845b 0x3592156c2ad00ad) (w 0xe0429e431585ee 0x15a1e4c5131446 0x3f419283d1905a 0x2d0c02b40fd9202))) (q (q (w 0x23e43bd889687b7 0x864161821c8803 0x7260e480568433 0x15a162c2c500ad) (w 0x268402b42c98592 0xbc617880568877 0x15a082c10500ad 0xb3402b42cb8596)) (q (w 0x43e15a810e859b 0x15a083c10700ad 0x3e402b40f181e2 0x406080805681f3) (w 0x15a086c10d00ad 0x73402b42c38586 0x8461088056839b 0x15a177c2ef00ad)))))) (q (q (q (q (q (w 0xaac02b42c18582 0x73e0e780568557 0x15a0e9c1d300ad 0xad418041d783ae) (w 0x76615a81d88603 0x15a0efc2b503bd 0x2c8c02b44a59532 0x189e5a480568a7b)) (q (w 0x15a33ecaf900ad 0x2f5402b46ed964e 0x1c265ee80568df7 0x15a38dcc0300ad) (w 0x2f7c02b472197e2 0x1d4e3f480568e7f 0x15a382c70500ad 0x34d402b47559b2e))) (q (q (w 0x1dce68180568ec3 0x15a331c66300ad 0x34e402b477791ce 0x1e0671480568eff) (w 0x15a3c1cb2500ad 0xad472b478b9c56 0x1e263c480568f1f 0x15a3cace5900ad)) (q (w 0x341c02b47999482 0x33606680568f37 0x15a3cfcefd00ad 0x3d7c02b47a397ea) (w 0x1eb67b780568f4b 0x15a3dac2b51f5d 0x3f0c02b47bb8fd6 0x1f2652180568f7b)))) (q (q (q (w 0x15a2adc55b00ad 0xad40a847cf9eba 0x84e109805682a3 0x15a10fc21f00ad) (w 0x1c7402b4307860e 0x13615a804c8e3b 0x15a3e8c2b51455 0x23f402b47d3946a)) (q (w 0x1fa652280568fb3 0x15a185c30b00ad 0xad43c947eb917e 0x6b60d680568f27) (w 0xfea1f6c2b507d9 0x3d402b43fb856a 0x6a60d4805681eb 0x15a236c46d00ad))) (q (q (w 0x1b7c02b40398072 0x89e15a82268dbf 0x15a3f6cb5700ad 0x10a402b46d78dae) (w 0x1fbe55a80568853 0x15a0b8c17100ad 0xe4c02b443f887e 0x15de2bb80568727)) (q (w 0x16822f9c5f300ad 0x86402b42b5856a 0x118c3188b4680af 0x251a10cc029004e) (w 0x236a231c94d0076 0x2aa2d0c56b0bfa 0x2ea273c4e709f2 0x83c0fd47f58ede))))) (q (q (q (q (w 0x83e0ac82e7177e 0x194c36181e30d7d 0x14cc26b8a1c83c7 0x14743208e7b10da) (w 0x1faa26bc6c90a5a 0xb5c24b4533864a 0xe5c329cce110e6 0x135c29980371aaa)) (q (w 0x135e435803b0c96 0x19dc191840f08ad 0x1b2401d871d0ca6 0x227a35fc64b1aaa) (w 0x44ab4445888a 0x190435f480188c6 0x418c4fe4803806e 0x172a403c8530c1a))) (q (q (w 0xebc05683731fb6 0x29ac0cc8083012e 0x3d6c0c28ccb0686 0x10c466f8419092e) (w 0x214c403887304f2 0x1b1c00984b119c2 0x200c4c986c7120e 0x1ec44d893684f3)) (q (w 0xb442778c488687 0x147413c86831c4e 0x201e62482789007 0x17ec30687ff1301) (w 0x16d410985ca9017 0x108c02c806105f2 0xb2c1c581b31016 0x191c32185bd0036)))) (q (q (q (w 0x11cc0fb85630c72 0x211c14a83250fa6 0x4c40384ef0c0e 0x25dc2f0851d202e) (w 0x1c72030c2791006 0x14cc0304213864a 0x10c43ab406184f2 0x147629982788847)) (q (w 0x158e3a18c7716e9 0xf5418e832904ce 0x1d9c38787f30696 0xa4449a89870d36) (w 0x14744a6897711fe 0x1d5e26b827900c2 0x99c201853f1479 0x200e2f083d50d3e))) (q (q (w 0x3d248218c831479 0x22b2403c5e1137a 0x1ff438b85630672 0x24d44c3869b1006) (w 0xc744d684d711fe 0x25343ab89bd1e92 0xca44bb85e100c2 0x8a22b1c2790a3a)) (q (w 0x201c3a082630f2e 0xf5434f84030a7e 0x1da43b58acf0fee 0x150419485630696) (w 0xa4449a898709ae 0x3d2418e89ad11fe 0x1844a68757137a 0x9e428e89770bc2))))))) (q (q (q (q (q (q (w 0x2eb481385668453 0x301a13cccdf19e6 0x4340218475034a 0x6963ec893703ae) (w 0x35ba201c51112fd 0x3ce460980bf1c0e 0x16bc2988655089a 0xf4e18e83d289af)) (q (w 0xc7e1c68e37063d 0x183468f82df0d85 0x1964247863f0922 0xfa441842df871a) (w 0x36fc53c44a98952 0x159e2268a688ac7 0x8da2d7c2ef0875 0x1d943b489bb161e))) (q (q (w 0x111c7608cd2846f 0x1c5c1fb89db0f96 0xfde5a783270e1a 0x1d2234fc0d30ae5) (w 0xd2c18d86970b7e 0x151c25c82911812 0x33ec4c98677064e 0xfdc3fb87cb132a)) (q (w 0x8dc2d687130e2e 0x8de34f8935130e 0x91e49b82471119 0x16a470e86a9103d) (w 0x8200ec01d0fa6 0x742268cd11e6e 0x125c5f1801a803b 0x64055401b871e)))) (q (q (q (w 0x7427584df089a 0x13842788b708033 0xae000802a803b 0x3cd46f589a316d5) (w 0x33fc2da43f7889a 0x1166321845889bf 0x119c248814f0591 0x1f40998152829f)) (q (w 0x3ec07783c688cf 0xc8c2c5895e878f 0xdbc11384f1864a 0xb622c5c9410b86) (w 0x35044b045a98d96 0x255c14882d90f0a 0x23cc2d489530076 0x164216cc6610fde))) (q (q (w 0x25822d4c5c7039e 0x257a2dac8a10ef6 0xc8c19288810536 0x2584148877a8537) (w 0x257c17b8a8b1142 0x23cc01d89571d62 0xaa22dfc95d1842 0x2fdc0f082e7064a)) (q (w 0x2572354c5fd16c6 0x22a447947419d6a 0xec4ab85fd0e82 0x16fe2df895312ba) (w 0x257c2df8ce712c1 0x1d0619285bf92ba 0xaa4163868716ed 0x257417b85bf0e82))))) (q (q (q (q (w 0xab416345bf9142 0x56e343815a855b 0x10a3a0c0ff1bb1 0x10e0ea858f04a2) (w 0x389c81484fb20a9 0xedc2e1838b07f2 0x397c619836f075e 0x75c16541d58026)) (q (w 0xe2c1fc835903aa 0x4c61983af0c8e 0x6a20eac36f1cbe 0x7541cd85850c72) (w 0xebc1db85b9089a 0x397c0098c3306de 0x76409d84dc8353 0x13ac1fa81530b1e))) (q (q (w 0x19c54f846b09f2 0x16e4226839b00c6 0x30cc1b783af076e 0x173c0d483ed0026) (w 0x190c72f844f03aa 0x17bc40f4063985a 0x6a403183fb17d2 0xdbc61681d50b9e)) (q (w 0x18e72f844f0c86 0x223209dc3e90a05 0x170c0d4c993065e 0x18c2de813b056a) (w 0x4ee0098e5f089e 0x28340e583eb0bf1 0x18c321836f11a6 0x3fc33790288397)))) (q (q (q (w 0x72c22680130276 0x5620880148277 0xecc1f584110b9d 0x190c1b785c7141a) (w 0x397c0098c33089e 0x2b7c00a41cb80c6 0x5632183b30f1e 0x18fc2e783eb05a9)) (q (w 0x18fc4cd41d5889e 0x17f42888d0884a3 0xb5612b8994856b 0x260442382930569) (w 0xd662df88ff12d6 0xe6e4ed8d7f1159 0x1dbc1cd84c31329 0xa4c31287fd0fe2))) (q (q (w 0x23fc4b58981108e 0x10cc20982510bbe 0x170c2dc81d5082a 0x18e41b7813b002a) (w 0x16f42128c330c7e 0x397c227801300c6 0xd6416a40158396 0x265209dc4b908da)) (q (w 0x4ec36986b9056a 0x25ac2df84b9084a 0x23fc42382931302 0x104420983b30b72) (w 0x19bc2e784150866 0x543c0810507d2 0x30cc03185bd0396 0x18fc321844f089a)))))) (q (q (q (q (q (w 0x397c1b780130c72 0x39f43ac80aa802b 0x36a41b781db09d6 0x17dc72f802100fa) (w 0x10cc3ac4063802a 0x72e19789928277 0x6a20eacde50351 0x1b4c0ea425185ee)) (q (w 0x13dc43382511752 0x18c38483a30822 0x36a41f4836f0e82 0x13dc0e54063802a) (w 0x4152128c88d03ab 0x1c2403183b30b86 0x17dc72f802100fa 0x18e1b780150e82))) (q (q (w 0xebc2e1838b04a1 0x8403e8063076e 0x1d041b787091cbe 0x5600a8da90bee) (w 0x18e1c78e850765 0x946228844f0b9d 0x29e1e6807f014d 0xec402e805b05d5)) (q (w 0xd66033899e85ab 0x3e449b42d585aa 0x22b2066c789019a 0x29ac35d439b9c9e) (w 0xfa67fd895c879b 0x4ea07bc0f71c61 0x276c50c43eb80f6 0xc0417343ed9376)))) (q (q (q (w 0xfe602d807f00ba 0xfe2208c4fb2051 0x11c40fb86390c8e 0xfe600a836f0822) (w 0x36041998beb1329 0x211c21680e1056a 0x23fc4c083430522 0x8442dc83ab074e)) (q (w 0x190c4b58acb0da6 0x13bc27d86390c8e 0x37643568aa10972 0x39fc4ae80f708f2) (w 0x3861b783f90216 0x415207bc7e50c49 0x1fc066421181c2 0xeec6de40cd91fe))) (q (q (w 0x5ce216817502e6 0x1c4c0bb86fd0151 0x10b40b9814b0c92 0x2c7c28240a98522) (w 0x37439d81210f8e 0x6cc6ce820d0e72 0x261c49a845b087e 0x37605a829110d6)) (q (w 0x211c041807b126e 0x223403580cd0152 0x84400a886b01c2 0x33674d89948153) (w 0x2fc32e8deb03a9 0x384446836f0fb2 0x257473f844d1b4a 0x334401040bf8152))))) (q (q (q (q (w 0x39fc2268033017e 0x264a054c0a912ba 0x223427680bf8656 0x5ce054896b01c2) (w 0x1da458790130281 0x18e417583331bfa 0x211c15481731b52 0x8403d805b00ba)) (q (w 0x344019810f147e 0x384035801510d6 0x2a44b5801912ba 0xbac1998a9282e7) (w 0xb2a02dc05b00ba 0x16c010405d865e 0x211c149805d006a 0xe9c4c088ff0686))) (q (q (w 0x190c56585b90b8e 0x264c4ca86390c8e 0xdd46af80611bb2 0x223400a836f02e6) (w 0x25ac0ed842301c2 0x38e40e5405b8152 0x1f64070888d08a2 0x2a44b5836f00b6)) (q (w 0x183c1c581a480b7 0x76c21183af09da 0x40da02ec05b06de 0x36a42f986390c8e) (w 0x108c02e87d9075e 0x16c1b7801303b6 0x38605f888c8153 0x2364368810b0d2a)))) (q (q (q (w 0x40dc54186350cae 0x3c03380690552 0x1a60548013002e 0x4c034879b08f1) (w 0x352405f406986de 0xa8a0b9c53d0b06 0x5cc4464177963e 0x1a423c83b30216)) (q (w 0x1a6054805b06de 0x211c09d84f7017d 0x3e4324888d126e 0x1294068810b021a) (w 0x2a44b5805b06de 0x5443580690972 0x87c1fa8acc8153 0x2a447f85c70b52))) (q (q (w 0x1a602d836f00d2 0x15c0868367126d 0x17e412582cb087e 0x2e5449b405787ea) (w 0x14ec165843f021a 0x234c32280570153 0xdbc2e381cf0b52 0x42c624405780b6)) (q (w 0xdbc05489930596 0x6d442340a980b6 0xe2c1d884250866 0x211c03880dc82e7) (w 0x21ac02b88ff0866 0x69602e896b002a 0x2ce4036806f1695 0x211c056827b01ba)))))))) (q (q (q (q (q (q (q (w 0xdf420d809516f2 0x6b405a81a50762 0x2574446824502e6 0x17e473f853b09f6) (w 0x75c0e982c30afe 0xdbc00980a90366 0x261c00a886b126a 0x25ac25c806900b6)) (q (w 0x177c02b88ff00ba 0xb04558409587ea 0x95c36840a98c8a 0x211a06ec4170832) (w 0x1094219854d05d2 0x14ec34980dd0762 0x33206ec96b0972 0x10cc25486d31a1a))) (q (q (w 0x1cdc4ed8c9f108e 0x10942a687cb0f7e 0x264c4b589810972 0x5ce2738c48819b) (w 0x26540d2ccfd1159 0xa440b9838b1f92 0x264c06683b10da6 0x260473f895d01ba)) (q (w 0x15b40d981d30586 0x16242c886370c7a 0xdbc00980a9012a 0x1a402d801510d6) (w 0x15c47f805d12d6 0x22b408f83c8812b 0x264c25c896b126a 0x17400a886b1302)))) (q (q (q (w 0x1a41618e7f12ba 0x1d0a054c0950b72 0xc6c19387370c16 0x3ff42a382370f96) (w 0x2a427d888d0522 0x6cc1618e7f12ba 0x1a44c3801510d6 0x23fc02e896b0972)) (q (w 0x2542dc898100ae 0x3840858704812b 0x33604a87048153 0x192449b813b108d) (w 0x334068810d01f2 0x16c1b780a90a76 0x25402b88ff0972 0x1744b5801510d6))) (q (q (w 0x1e9c1268b7480af 0x177c30f8c010c02 0x2c7c4c9831b1a92 0x1f2c195834b064e) (w 0x1c5c4dd87f70eda 0x24d438687130e2a 0x1761488541130e 0xc9c0e3831b1e99)) (q (w 0x5da04ac2910e76 0x1b8c39480950f8e 0x514132811b0b5a 0xbb447f805d1756) (w 0x24dc5b680451302 0x43407c82c3111a 0x24d42b880d10216 0x544358069130e))))) (q (q (q (q (w 0x17602b8da512ba 0x1a5c4c98db11a09 0x109416a8583115a 0xd2c2a58ec10666) (w 0x1ec44dd876f0f7e 0xdbc7ef8ffb0902 0xa4431f8987126a 0x25744c086390882)) (q (w 0x75c49b88ff1b4a 0x236422886470596 0x2574809805700ba 0x5443580571b4a) (w 0x9a420a8250812b 0x6b41c88f0f0762 0x18e41b780130b72 0x73c46940a988a2))) (q (q (w 0x236475e80a9012a 0x15c02d836f00ba 0x9442f780be80bb 0x1e6c1c5888d0b1e) (w 0xebc321810b0586 0x76c2118da91c4e 0x1a402b805d12d6 0x15e02d836f0026)) (q (w 0x1761fd85ef2051 0x9441c58323048d 0x36a4321845100ba 0xedc2e383af00ae) (w 0x16c4b581db0846 0x13b40d4405d86de 0x15c4b5805d09de 0x9946468c3080bb)))) (q (q (q (w 0x256126821680d3 0x11fa054d02900ad 0xdfc4dd8a7d170e 0x406a05fc50f0bfe) (w 0x3a3461f40cd802a 0x26c438b837d0f96 0x38c02d80cd004a 0x17400a886b00ae)) (q (w 0x1bc0dc8d9c81bb 0x38c06e88ff01c3 0x37600a886b00ae 0x37208dc7491811) (w 0x1eda06ec05d1ff6 0x14ec27d83870fa2 0x3744ae8e7f1b4a 0x16c00a836f0046))) (q (q (w 0x502011c0a900ae 0xa4c08b8623188e 0x211c24885fd00e2 0x10cc209898111fe) (w 0xebc2dc85c7084a 0x159c1c389950766 0x39fc6d280d10a76 0x16c00a886b06de)) (q (w 0x1f2c1cd40dd8152 0x223406f81450e2e 0x3744ae84b909f6 0x21ac02b805d0152) (w 0x29cc053413b802a 0x29e1b780130b8e 0x1f9c30f83210bd9 0x29c47f80690522)))))) (q (q (q (q (q (w 0x211c2128afd0156 0x15c47608b050a96 0x257402e8683126a 0x21ac054805701ba) (w 0x1fc43df870d002a 0x17ec596818c80d3 0x1ec431c80690e46 0x3af424d84a30cee)) (q (w 0x1a744ca809511b2 0x19fc7ef8ec101a2 0x144c7e08e4f1b1e 0x13ec23b88ad023e) (w 0x24d41b7845b02de 0x260402e8683130e 0x3744ae80a902a2 0x21ac02b87bf0e1a))) (q (q (w 0x1a602b9055002a 0x25628885fd07d9 0x10ac46c80d10e55 0x325c24086f50882) (w 0x5ac4568513136e 0x17401189870276 0x257405481511302 0x15c03489bb01ba)) (q (w 0x2574809801510d6 0x1a600a886b01ba 0x29e06e80cd12b9 0x34444684fb11b1) (w 0x12040a283230882 0x152c3e58717014e 0x325c3738987186a 0x260424289350046)))) (q (q (q (w 0x1a428380a902a2 0x15c02e80dd12ba 0x22b2053c01510d6 0x25744dd80a7049a) (w 0x29e00a886b01ba 0x3f0413f80d51615 0xa441a58321115a 0x3364c38935191a)) (q (w 0x2bf426d849b0155 0x4ee341845b02de 0x37c0a2888b1811 0x30fc20b813b111a) (w 0x261c49a80cd11fe 0x2a402b802300b6 0x3b042a3870d0eca 0x109c2128b05108e))) (q (q (w 0x21ac05387bf0a96 0x141c06e895d002a 0x7ba011c05d00d2 0x25408b80578646) (w 0x151c30a87bf0666 0xc8c183405b8bfa 0x1f1c18d811a80bb 0xc4c4138241050a)) (q (w 0x17448185fd03d2 0xec47c88ed11f6 0x17644b851311fe 0xb2a034c4ef0bb9) (w 0x3f643aa40a783a6 0x1a3c5b840a98212 0x2bcc45a86db0d8a 0x23da066c44d11fe))))) (q (q (q (q (w 0x14640548a0f1bb2 0x23d435e80cd1206 0x113401d88f90032 0x69a054c89711fe) (w 0x1bfc6d2836f07d6 0x17f45078d3d11ee 0x33447a89030d7a 0x225c01d88f90032)) (q (w 0x193c0548e070a0e 0x23d2054c44d11fe 0x23fc054822d0032 0x336211855c8153) (w 0x37647f86cb0192 0x33206fc6070bb9 0x240c32586c905fa 0x240406f86ff1832))) (q (q (w 0x2a4479803b01ba 0x1a206ec89711fe 0x23ca034c0dd09da 0x23d407e80a900ba) (w 0xf0202ec8ff00d2 0xc9c18d88cf050a 0x1efc2a584270e96 0x45c199805681bb)) (q (w 0x3744ed83ed0d4e 0x17f402d84cd097e 0xec47c88ed11f6 0x15e47f80a911e6) (w 0xa1476d83191db9 0x6fc69e833d01bb 0x23dc3f688970bfa 0x7dc02287ab11f6)))) (q (q (q (w 0x240c054803b11f2 0x17443b84fb081a 0x23fc03488f501fa 0x1fbc3c7847081bf) (w 0x19ec06f85c306de 0x17443b84fb0ca2 0x23fc03488f501fa 0x89c02b8d6880bb)) (q (w 0x19444ff87ef11ea 0x240c1b7805d0a0e 0x15e47f85c30f0a 0x1b8a034c6c50229) (w 0x1c343e682210382 0x176481740df8eca 0x37c4ed84030d4e 0x37e2b585fd037e))) (q (q (w 0x15cc06f840d1205 0x7dc07f804510aa 0x23ec0688fd909f6 0x23e405488f311da) (w 0x23dc02e85070076 0x3f6206fc8ff00ae 0x37c03488ef09f6 0x150447f805d0152)) (q (w 0x1a43bf811480d3 0x15c02e80a90a82 0xe0406e406991fe 0x6fc507833d0626) (w 0x2a3448140dd8bfa 0x161c178889701ba 0x15c47b806911ea 0x23fc01d88f911f6))))))) (q (q (q (q (q (q (w 0x17428380a911e6 0x15c109890080af 0x170c358406991fe 0x23d4034854f0aa6) (w 0x17447f805701fa 0x2c5c36e8b7a8153 0x34cc41089ad0a9e 0x1a436489030dd6)) (q (w 0x17428380fd11ea 0xec47c80571202 0x2a447b405791fe 0x19443f7405780ae) (w 0xc94034c5c300bb 0x1bfc56040a991fe 0x225a06ec197112e 0x4264ed80df82ce))) (q (q (w 0x18fc4158e0d03f5 0x95480e85df0d2e 0x27e40e241158c9e 0x1d0c39380e7168e) (w 0x298408dc62d0c5e 0x23cc2b888fb0b46 0x7bc02b88f10056 0x164c0f781150632)) (q (w 0x1bbc47988ff0bfa 0x1f744108a091052 0x37c41287f71046 0x15c478802b1202) (w 0x24cc60841158152 0x1d0c08d80e70e5a 0xa140c6830907b6 0x225c42a833d1582)))) (q (q (q (w 0x23ec08b8185026a 0xac47988ff0bfa 0x1c5c3b7805711e2 0x282441486ef0e46) (w 0x3b7209dc0df1042 0x30442cc805580aa 0x46c1788f1c8283 0x20a437788f311fe)) (q (w 0x1f740a088211412 0x17f42b880df1046 0x15c478802b11f6 0x189a08dc8ff14c2) (w 0xbc4390823b03a6 0x193c45a83030632 0x46a0a0c8f311fe 0x45419981412022))) (q (q (w 0x37c414876f0276 0x2a402b88f10056 0xa3426940a98ae2 0x1fdc2fe80a9022b) (w 0x3f2054c0df104a 0x2a448188ff081a 0x4ee32582008237 0x240c08d88f511fe)) (q (w 0xcec7bb40a98152 0x23e401d88fe8237 0x1a52054c0a90283 0x1a8c480866b0d96) (w 0x1fc44ed85fd1e2e 0xa143114151908a 0x193c340849282e7 0x190c0c2849282ef))))) (q (q (q (q (w 0xc941ed41a78c9e 0x190c0bb81a70353 0x193c6f280a90a0e 0xc943f741a791fe) (w 0x170c054850702ee 0x6b647f864f1bca 0x225c17c851911e9 0x141c0318e8506d6)) (q (w 0x27ac01a8d4c80c7 0x3a720dac3730b86 0x6d42c68b71006a 0x18c1ad83730b12) (w 0x69c0d6845508a6 0x141c45a88ff0b86 0x3f430e40638152 0x23fc481840d0b86))) (q (q (w 0x4ec47a406380c6 0x18c1ce88ff01fa 0xa54200413b80ae 0x69e01d86071066) (w 0x23cc09d8fe71205 0x238a031c0a900c6 0x401c44b40a985ae 0x2d1430a413b9206)) (q (w 0x23e42fe80630972 0x6b642288ff0076 0x240c47f89f701f9 0x3a5c5be41ad835a) (w 0xf420dac5fd0c52 0x2824192846101a2 0x18c25c8b8b1042 0x19b401d88f90886)))) (q (q (q (w 0x6b447f85c30c3a 0x6e602b88f10056 0x110c50489bd0959 0x39c3f741c18056) (w 0xb6c3288b0910aa 0x271c2ec833b0bd2 0x15c447681c11042 0x19b422180630972)) (q (w 0xec47c85fd0056 0x18740dc85210a36 0x15c47888ff0b86 0xbc447f4063835a) (w 0x170c32789fe8373 0x6e478e88fe8383 0x16da0dcc06311e6 0x23cc0dc88ff0382))) (q (q (w 0x18e0d688f500c6 0x1e34509865f11fd 0xe5466f83ef025e 0x2dc421884970a5e) (w 0x22d427984e31f4e 0x4be0ca806300ae 0x2e841d38e7711fd 0x4d42f381530f1a)) (q (w 0x24020a9c1951b1a 0xebc1f883250d2e 0x30f400d86871cfa 0x4cc03e846717c6) (w 0x6540978153071e 0x1adc6ac81868037 0x3f2097c06300ae 0x197c34a415399ce)))))) (q (q (q (q (q (w 0x4cc36c812f187a 0x60c6c680fb071e 0x3f432780631d52 0x4be00d88f511fe) (w 0x1f74633837d0011 0x5dc2838b8b1046 0x1a5c34c863f0cd6 0x1a0c327806311ee)) (q (w 0x3f4097803b11f2 0x23d447f81531206 0x339c48140098036 0x3f447c86ff19fa) (w 0x64c44b88ff0076 0x2600d88f50012 0x33f41c382b31205 0xec07e88f90c2e))) (q (q (w 0x64c44b86ff11fe 0x2400d88f5116a 0xe1c45a82b2825f 0x6c47a80fd0c2e) (w 0x34c43c641538012 0x9ec37f8bef18e6 0x1adc0a9890319fa 0x185c27484fd070e)) (q (w 0xec07e864f11f2 0x6c47a806300ae 0x225c47f812f0012 0x88c0bd82288013) (w 0x2dc416f83ef0b96 0x22d427984e30492 0x14c4004806300ae 0x4be36488fe8037)))) (q (q (q (w 0x6e298801b0aba 0x108c748812f05f9 0x6e32a85310036 0x23d407e8537053d) (w 0x2a446f412f8036 0x2cbc0978da71dbe 0x23d401d80fd0d8a 0xcc200dc8ff0036)) (q (w 0x20943ae86af0bb2 0x1f7c0738c350fe2 0xa2c2ac854d14fa 0x15ac34585fd18a6) (w 0x28f2054c9ad1412 0x142c28a8c3b0d5e 0x37c3fb825d0bb2 0x1f143b78a7d13b6))) (q (q (w 0x23b447d87cb0f7e 0x17f403188f70ad6 0x150c0b98a3c81bf 0x23442a5412f8a2a) (w 0x1abc2ec812f0236 0x29f43ef87f1104a 0x314c756828b0152 0x23b447d89ad01be)) (q (w 0x23dc2b5805711e2 0xa2a054c5fd00c6 0x17f405487c10fb6 0x3f447c86830ad6) (w 0x23b447d88ff0076 0x11ec0b7806311ee 0x15c478801b1206 0x502004c00910aa))))) (q (q (q (q (w 0x18c47b85070ee2 0x54433240a988f6 0x23fc476803b11f2 0x134405486070dfe) (w 0x22541948f49063a 0x2447a805711e2 0x240c03188f70bc2 0x141c0d340a98036)) (q (w 0x23fc01d88f911ba 0x23d4054880f13b6 0x6c48189010012 0x12e411f81408153) (w 0x23dc47d89010152 0x6c481847b00c6 0x1d9428381088153 0x10dc21180dd0aba))) (q (q (w 0xec36580c911f2 0x2a427a801b1206 0x2647f800911ea 0x6e3e089ad01bd) (w 0x1b240bd852d0199 0x141c09d851d0446 0x23cc01588ff0886 0x4f402b88f10012)) (q (w 0xa3418e88068153 0x2ee406ec821050a 0x2d8c2fe8d331aa6 0x240a06fc02b0bc2) (w 0x2a406f81098a66 0x18c47b88ed11f6 0x23fc01d88f90056 0x24479805711e2)))) (q (q (q (w 0x240c7f380de8153 0x2a442a81950446 0x23ec47f803b11f2 0x23cc03188f711da) (w 0x2a602b88f10012 0x2a447a80fd11fd 0x2602b8009073a 0x15c47880010bb9)) (q (w 0x8fc08440a98012 0x18c47b88fb09aa 0x2443b805711e2 0x42601d88f90152) (w 0x2404074832305e1 0x21dc05488f30212 0x140420641098012 0xec362845f11be))) (q (q (w 0x141c28c89030c9e 0x2a4479800900ae 0x225c08488f501fa 0x6c3bf89028153) (w 0x23e403185470646 0x23c426480fd0076 0x2a4004887700ae 0x2647f810911ea)) (q (w 0x14c43638af70199 0x15e27081ae8037 0x1f3a031c52b1061 0x1b9c4fa40a9820a) (w 0x15ec2bc80290bc6 0x4260d18c6681fb 0x357432b8a6b1661 0x4be0998a1e8237))))))))) (q (q (q (q (q (q (q (q (w 0x4ee5d786e30ba1 0x2e720a0c32510d9 0x276c05041518cba 0x2b52050c5fd14fa) (w 0x104c1b883af0066 0x54e0f08eda8067 0x1662089c1130921 0x220b9c59b0c9a)) (q (w 0xe7c44741778f7a 0x44b04187899e 0xe3465a400192a2 0x1cdc5cf813a8347) (w 0x258209dc76f0e2e 0xec4ab8d4310b2 0x1fd43fe41a78012 0x6b61488e3d017a))) (q (q (w 0x109c2a1874b0841 0x17f426284bb035a 0x6e63508d28835f 0x1da45048b0f0091) (w 0x1260dc80bb0ece 0x2ee6c0842b084e 0x29ea024c0e70091 0x3b5432f87ff09e2)) (q (w 0x25042c582d912aa 0x360421584270092 0x24148892112b2 0x255c2fe85bf10be) (w 0xe0c08440498076 0x1c0451e877d0942 0x25547a881bf03ce 0xcec21584270b16)))) (q (q (q (w 0xa445f980bd066e 0x255c00481af0bfa 0x6e64ac89210076 0x26b453f858b12a9) (w 0x38f40d687f307c2 0x1240d781b90a86 0x17f4004892112b2 0x1032024c03b12ae)) (q (w 0x6b64b0894109e2 0x69c17886510092 0x103462686168373 0xd2c19183331102) (w 0x2414887fd0ede 0x3cb469441c58d8a 0x141c167856f0972 0x3b7c3c885f10d2a))) (q (q (w 0x177c30f85fb079a 0x6e407381c519e2 0x1244b086770d8a 0xec46481a705e2) (w 0x242df885f0522 0x1afc4a940498ca2 0x25520d3c45b0092 0x255c2fe89ed1bca)) (q (w 0x258414d85df0076 0x217c14880e7034e 0x1b2c32880090b7e 0x254a0d3c04912a6) (w 0x6b20dcc0490b02 0x6e44aa89ed0bfa 0x24148803b12ae 0x69c4a0864101a2))))) (q (q (q (q (w 0xa6a0d3c04912a6 0x254c36581a70bbe 0x1b2c38e41a78092 0x1260d3804912a6) (w 0x69e331880903dd 0x1220d6cf3d1869 0x191c16340499842 0x18fc33c8df08373)) (q (w 0x72e07882ac838b 0xc5a0e7c1350f3d 0x6e424a41d38556 0x17e099815700be) (w 0x25320dcc5d31285 0x58459a41d58bb6 0x7be10d800883b7 0x80609a82ef0e35))) (q (q (w 0x113470e84b716e1 0xec4ab4211871e 0x85e2c384568427 0x86e45780e91159) (w 0x86c10fc2f11159 0x11ec78e80a48437 0x89e61080088447 0x228c10f88ad0446)) (q (w 0x5d40a2421b8436 0x2bfc08b805b0e1a 0x37e45238ba90eee 0x156c45888a310e2) (w 0xbc41838587114e 0x1114456803b0ca2 0x16e457821b1142 0x5d629a85370155)))) (q (q (q (w 0x3cf451e8c351a89 0x13ec150421b8642 0x21638b8084843f 0xe4a00fc01f0b9d) (w 0x14c41a042238ee6 0x8b6578802a8453 0x1262118c03b0461 0x151401542418c76)) (q (w 0x91e29b82de848b 0xaa10bc0e9042d 0xd54015424992b6 0x976385802a8497) (w 0x202132c2ef0dad 0x4c246408185ee 0xa16328831484d3 0x30a145c32b0055))) (q (q (w 0x4c46240c3818a 0x8e611c8850818b 0x78a146c34f094d 0x14447f041e38076) (w 0x14e029802a8527 0x1da14dc4bd06f1 0x39410c40778326 0xa862fe851e8433)) (q (w 0xaa4151ca851245 0xab617f80088557 0x2214cc2990011 0x171400441c98392) (w 0xad62e480088567 0x22160c5c70011 0xbd400442c38b82 0xa5e14b8008859f)))))) (q (q (q (q (q (w 0x22045c08b0011 0x244004408f811e 0x1e603c80088123 0x2203fc07f0011) (w 0xbcc00441cd839a 0xb66176800885ab 0x220f6c1ed0011 0x7cc00441f583ea)) (q (w 0x7460e8800883e7 0x22044c0890011 0x85400441f183e2 0x2610e8008842b) (w 0x7720fdc1fd03f5 0x7f40ec41dd83fa 0x77e0fe81de83b3 0x172a10ec1fd0539))) (q (q (w 0x7f4180429d83fa 0xb7e25e850c83fb 0x762174c4230759 0x7662c4858d049e) (w 0x38c0a38027057d 0x18c43168bfe828f 0xbb60dd8ca308c2 0xbce41387e10751)) (q (w 0xf3c1e288e115c9 0x2bf41d0828085eb 0xe3c0f888c28503 0x24409a81571d8a) (w 0x14bc03142f985aa 0x295c668856280c7 0x272a17ec44d09f6 0xcf43538ac10c36)))) (q (q (q (w 0x152c12d840485ff 0x96e0c88c5b1652 0x96e12d83390ce1 0xf6462d854b0642) (w 0xc6417f89950742 0x1c7c4ed876d0f96 0x11c38687150e2e 0x39c2838935130e)) (q (w 0xce419a821a85ff 0xb64155430198b6 0x2bf411e8301014a 0x2c142138847147a) (w 0x24d44c3854b18b6 0xce419a811707b2 0xb642f780a48603 0x8f419082ab1a92))) (q (q (w 0xb6421d430392d6 0x52c01480270ea2 0xc0c6b380e51912 0xc043e587c10e2e) (w 0x335c49a89870666 0xa64b58117078a 0x1c3438f825b0a95 0x51438b87cb18b6)) (q (w 0x2dd4495874684b7 0x2cc02c80ae8603 0x564098802080b3 0x191415d40af9e2a) (w 0x45c17082e70666 0x26ec32d81f3138a 0x3bc01040b393b6 0x4d40ac81551ce2))))) (q (q (q (q (w 0x8215dcbcb02b3 0x184c20a85751a32 0x19640d085b90ada 0xa9415f4303871a) (w 0x4b401042a581aa 0xd140fd42bf8262 0x141588cbd149e 0x21c048807d0042)) (q (w 0x33a184c13502ae 0xbdc19f40cf82d2 0x191c4658a490922 0x55a0b4c8cd08aa) (w 0xc5607d813505ee 0x233422a8c3302d2 0xc56043831482d3 0xe3c1e382f70611))) (q (q (w 0x232c24484951dd2 0x23340b48a69062a 0x250a0b4c96b0c96 0xc5606880e71cfe) (w 0x184218bcd2b03f5 0x82198c0cb0d8a 0xa163238451050a 0xcfe1c881f50b65)) (q (w 0x55c0aa808b0339 0x141c0f0859e82ab 0x29f44ed8bfd057a 0x37f441e42bd8bfa) (w 0x19a46be4341867a 0x14181434393b6 0x2be79080ae86ab 0xd6e08081cd0599)))) (q (q (q (w 0xd9e81b88b70041 0xf6086803d0dd9 0xdf4283904f18cd 0xdae3278d950e7a) (w 0x7621bac2b50ccd 0x9c40fd41d98c86 0x4dc65e827185ca 0x10f46a643798562)) (q (w 0xe0e2e1858d0b22 0x4b4158827105cd 0xec03e80870ff2 0x8ea03ec2f70ca2) (w 0x29ac15782e103da 0xad473b42719246 0x21640d4896c855f 0x250c1be8c588353))) (q (q (w 0x2e3c06f8a0f084a 0x25bc2fe8525067a 0x4b43fc88a30352 0x25944b389250262) (w 0xa442e189630076 0x3b9a06fc2af1cee 0x25b40cf80a901fe 0x25944b786510d52)) (q (w 0xcac441412d8076 0x25b419286870263 0x37c0ab812d10b2 0x11ec73b85c312c6) (w 0x25ac17b82af00fa 0xdbc0ec847080fb 0x30c5b840df8b86 0x3874526802114b2))))))) (q (q (q (q (q (q (w 0x15bc466844d19a2 0x1444242412d8076 0x6a613287ce833f 0x8521c5c1c90a79) (w 0x1b7a03cc1f100f2 0xe4e16c81f10272 0x2b1a1c5c2d90715 0x1f44a943958666)) (q (w 0x27604e83c28737 0x3cba1cec49f1a4d 0x109c6a2439f85aa 0xea614a905a874f) (w 0x35b403a82830e85 0x1d8c10c8c5d023a 0x36b21d5c3210632 0x6a437b436186c2))) (q (q (w 0x19920d4c0130caa 0x18921d6c4c10d12 0xece7a4900f083a 0x21820adc19502b5) (w 0x329412b439b8736 0x902115c22b068a 0xb845278c8518f2 0xb8614e89a88483)) (q (w 0x7ea115c22b0481 0xd643618f7b04e6 0x9ce190818e8483 0x344a120c6470481) (w 0xa441394359826a 0x15b42dc8ade8777 0xe9c62d8a0a8783 0x301416543c39d5a)))) (q (q (q (w 0x122408943c7820e 0xdb405541138a62 0x91c18f82691a8e 0x8a42b24269871a) (w 0x1b1c57b8bc70846 0xf2657e829c8453 0x195454482410921 0x132c63a4241826a)) (q (w 0xa740418dcc879b 0x7468c8b010332 0x6c211805709ea 0x8423d8af70452) (w 0x762988eed1a56 0x10ac61a86a5179d 0x4d42d74057884e 0x4d413e8f408333))) (q (q (w 0x41402f85088453 0x5d4108848e80bf 0x4c22686551c3a 0xf341d38d0482eb) (w 0x135a108c2df0522 0x40c01042df8026 0xb3c16a886a8207 0xf4609a884e879f)) (q (w 0xf6e53a8f610751 0x11a1f6c2271159 0x1c5c3778a090756 0x34043e587c10ede) (w 0x52a1f7c0e70a96 0x29745048b0f0432 0x2ca43b387691ada 0x1d2c59a809d158e))))) (q (q (q (q (w 0xfba10cc0e70632 0xfb410c8517084e 0x89c49a847b044a 0xfbc28b8f3e87e3) (w 0xfc41f68339035a 0x11ec11284c50976 0xbe44358227126a 0x109c04e43ed844e)) (q (w 0xc642458e4317e6 0xfb417e894c813b 0xb3c52543ed844e 0xfb482a42b38566) (w 0x15bc06143ed844e 0x37ac70e8da50156 0x30e22687d1021e 0x43e11383ed2051))) (q (q (w 0xfb644380ff10c9 0x264a1f7ca0510dd 0x223417ec32505fa 0x31ac04e43f18646) (w 0x12ec49a8987132a 0x2761f8894d098a 0x35242ef86910095 0xfe607383f58a82)) (q (w 0x2ac02882dd04d5 0x16e41e089b91aae 0x1461c686590ada 0x261c02883f912ed) (w 0xfc44a6809d1302 0x43c25c83251326 0x86419c8faa813b 0x1ff2135c5170e96)))) (q (q (q (w 0x9ac4564085810a 0x24d44c3809d05bb 0xfc44a684c50976 0x2f42138218813b) (w 0xc6412d87a71ace 0xa4407385290642 0x8ac042861e84b7 0x95c53585df0bf6)) (q (w 0x19dc2a08d871a92 0xa401840858026 0x2141d082ff15fa 0x150423d825b12ee) (w 0x4f40fe8935130e 0x22b432a82910b26 0x223426284bb0972 0x265419289930992))) (q (q (w 0xfc404e894d035e 0xb744c38935021e 0x131425d8935130e 0x4152014c3f1129a) (w 0xc944a689931c42 0x3da018c02910d6 0xa443b587f70642 0x211c3f98d74810b)) (q (w 0x2ccc4068193135a 0x352404ec5710bbe 0x14418140f78a82 0x117407b405192ee) (w 0x1324446810f01a2 0x21ac00280510062 0x12e419289930052 0x1444c383f481ef)))))) (q (q (q (q (q (w 0x3dc0fec981000a 0xc944c9810f0972 0x3de4c0802910d6 0xc8418c87371ea9) (w 0x2a8a115ca7f0fae 0x1e9c05e42dd8326 0xbfe21683210632 0x2ac535836d0085)) (q (w 0x3bb43218c330042 0x2a2409782f50482 0xb7442382ff0a0e 0x19dc244822b12ee) (w 0x261c67e8995026a 0x4c1488593126a 0x36c075845d115a 0xc944c9810f01a2))) (q (q (w 0x132444684c50976 0xa443580f70062 0x1a5c3d383648087 0xc0e14883210632) (w 0xe52140c0130501 0x145c120874b010a 0x211c21682ff0a0e 0x261c18189770502)) (q (w 0x19dc09a8593126a 0x264c1488cfd132a 0x1fdc2ff8e3c8483 0x902042c76b010a) (w 0x131425d83250972 0x3dc01884c9111a 0x10c014886b021e 0xbdc15d4029915a)))) (q (q (q (w 0x113466884088063 0x3de01d872f0087 0x34f419083191d25 0x229c496897d18be) (w 0x12ec262840d130a 0x12e414880f708c6 0xec1928983021e 0x10344a842418052)) (q (w 0x17f414882b68577 0x2934668847c856f 0xd964a782ff889a 0xbfa15dc2ff0575) (w 0xa4405b42ff8972 0xd9415d82ff17b2 0x207c05bc03b0972 0x4cc1c78d948577))) (q (q (w 0x293407980210c9e 0x30c25c844d1b6a 0xec2268a4d1b6a 0xaec2d584b90c9e) (w 0xa4192810f016e 0x4ce4c5822a816f 0x1e4c09982db12f1 0x62422e80eb01b6)) (q (w 0x310c115413381ce 0x36c53f89ad0fe6 0x39c0c4845d01d6 0x2cf475140db8522) (w 0x4d401840eb9f72 0x59215dc1930063 0x12e406d80eb081a 0x2292075c13301ce))))) (q (q (q (q (w 0xa4406d8cfd13a6 0x9ac12d40db81d6 0x11ec11288af01d7 0x1f1c10d41339272) (w 0x38f41ed87fb0672 0xc8418c842d0f4e 0xc445781931092 0x12ec49c813310da)) (q (w 0x4ce23d8225098a 0x103449e80eb1161 0xc0a075c47b044a 0x3ac0c4886f0cee) (w 0x21640e2830281d7 0x624327813505ee 0x12e409980eb027a 0x36c26284bb0a82))) (q (q (w 0x86419c81ac81d7 0xcd47de4133884e 0x2f41a586010bfe 0xa441358133010a) (w 0x22bc4c58939010b 0x12ec4bc82db10da 0x22c20b2c0eb098a 0x11ec1128085081a)) (q (w 0x6b6206893c810b 0x2160d680850249 0xbdc73b885901b1 0x12e40758165010a) (w 0x3bba042c4c50976 0x1fc437789db145a 0x30d45c78e3d0ffa 0x299a075c29119d6)))) (q (q (q (w 0x1d7c0758353069e 0x7943a387490e02 0x15ac18c81bf1ea2 0xa4467e85fd0376) (w 0x11ec11281ae81d7 0x1e746b94165810a 0xc003800b07ce 0x894075816506a6)) (q (w 0x36c26284bb08f6 0x6bc4484003810a 0x61c43d8889081a 0x2dc22d84c90006) (w 0xa4192810f0972 0x18c42fa40038482 0x2592003c1bb0082 0x3694096400b9422))) (q (q (w 0x11346da864f0032 0x250c0e089448053 0x2abc11040418052 0x20e43298c9f12a2) (w 0x217407486cb07ae 0x6ec01489491286 0x442014c03b0082 0x258a014c0291c8a)) (q (w 0x6141b540418032 0x259c2fe81bf1262 0xacc00c804112de 0x2c2268db5081a) (w 0xb3c07440858076 0xa40428943016f 0x12e434183bd0f0e 0xc0b1816f0006)))))))) (q (q (q (q (q (q (w 0x30045178b8a8053 0x1ff43b7859c810b 0x17f414881bc81b7 0x38f2075c03b0016) (w 0xd41db842501b6 0x34ac01083730706 0xa442e180eb1dda 0x258c01d800b0bfa)) (q (w 0x1d3c1ce84d881b7 0x3d0c3788eef0f66 0x3d441f0836303ca 0x15ac0038319037e) (w 0x1a0c0b785fd01b6 0x24944b3803b0016 0x25ba003c2910f6a 0x89c25c8007081a))) (q (q (w 0x64c3b28340800f 0xbdc01882bd14ee 0x25ba018c16f026a 0xec005803102d2) (w 0x36c156837481b7 0xc014864f000e 0xcf40e088a4800f 0x2fca06dc5fd17e6)) (q (w 0x326c77a81851ca6 0x1ffc0f084230bbe 0x36c05581bb1ea2 0x17f406685070a5e) (w 0x1b2c148864f0192 0x27fc20680d881b7 0x1bcc39a40d98c9e 0x21bc42580e7193e)))) (q (q (q (w 0x36c06c81bb0036 0x28a06cc6cb04ee 0x1b2c06480d90846 0x1c07482cf0147) (w 0xec00184b90016 0x5c1bc40078052 0x58a00bc64f0076 0x21c2003c003000e)) (q (w 0x141c5f9833d0646 0x1b2c25c85fd019a 0xec39782910192 0x12e4065840d16ba) (w 0x32a014c3251dce 0xc940148ee7016e 0xe92003c0070006 0x25342268f390c32))) (q (q (w 0xa6001800712d6 0x141c1be8a0f12ed 0x333c45b88ad07ee 0x3ce4226865d030a) (w 0xa44c082df132a 0x253479c86190042 0x40a4003800312d6 0x24540b34029800e)) (q (w 0x24545aa40b78522 0xe345d080511dde 0x29743fb80b71302 0x1d943b3876b13b6) (w 0x24d4456833d1582 0x1a0c43580e702de 0x1c00180290522 0x211c0cb8e468053))))) (q (q (q (q (w 0x108c13d8295142a 0x141c295806317e6 0xf741f2862080a3 0x127429387f70e8a) (w 0xa545608bf30ed6 0x12e40288607108e 0x5bc49a898712d6 0x155c03140c9867a)) (q (w 0xb0c16982e91b92 0x17f44c0838d1d22 0x1a0c45680c90bf6 0xa4003800312d6) (w 0x2652014c0072052 0xc4b5802913fa 0x1c81480070972 0x8d47a380588053))) (q (q (w 0x3042598ec5045e 0xa40ca817f0306 0x2642958cf90972 0x1c001896b00c6) (w 0x164045839e80b3 0xa4001896b032a 0x18fc6fd4059800e 0x25dc05a85ef074a)) (q (w 0x3d943728b410252 0x13c19083190842 0x1a0c3a284a3031a 0x5bc49a898708f6) (w 0x18c5c983d9027a 0x2b3c38f86030c0a 0x2fcc2fe89810ed2 0x211c6fe8765052a)))) (q (q (q (w 0xa4456833d00b2 0x25ac29889950a0e 0x9e2027c0070006 0x14c40ca804f0d9a) (w 0x1c001896b0052 0x4f41e78158809f 0x18c5c9804f00b3 0xc4b58029032a)) (q (w 0x114c544404f800e 0xd644c0406399f2 0x1dac4ed87f7016e 0x18c4238dfd0eca) (w 0x1a6c19e86cd0d06 0x157c456816f126a 0xa40ca804f0ac2 0x12e4001800712d6))) (q (q (w 0x65409a8112809f 0xa402789950026 0x13e001800712d6 0xf3c09a8bcb00b1) (w 0x6540278059827a 0xc003896b0052 0xf0a001c00720aa 0x15417940078f8e)) (q (w 0x32bc061402992fe 0x113452684711b6a 0x1ee2027c0130cba 0x96401440638fee) (w 0x1efc3e386750bca 0x390439880bd1c86 0x2f5a014c5fd0a96 0x15a45da408b8c0a)))))) (q (q (q (q (w 0xd42c8858d0bbe 0xdcc68c83b706fa 0x2d619e8bb68133 0x3ab42a68c5b0265) (w 0x11c1d5814a816f 0x1dbc38b86ef1412 0x22b405b87cb0f82 0x223417e894d01ce)) (q (w 0x24d44c380030646 0x2e8a023c96b10d6 0x2dc46f5848f0066 0x197402784e509ee) (w 0x223419789931c3a 0x3bba019c013089a 0x13e52e8a091622 0xbb2019c2fd0065))) (q (q (w 0x1c5c1dd40c18bbe 0x30e05b87cb0ede 0xc019894d115a 0x25ac4358935130e) (w 0x268c0554033808e 0x4c11d4047892e 0x33600988128193 0x95a06cc01316e1)) (q (w 0x4c3d140db8026 0x4a600983fc821f 0x332a096c0131835 0x4c61941338026) (w 0x566009827c8297 0x1da0b2c01304c9 0x4c52440778026 0x46e009811a82cf)))) (q (q (q (w 0xd9a0b4c0130401 0x4c138417f8026 0x44e00981128307 0x8a200ec0130039) (w 0x109403140138026 0xd2c1db85910ed6 0xa54044837303a2 0x34ac77688470042)) (q (w 0x26042fe80510c0e 0xb0409986130342 0x6c4ca88ad067a 0x18e019905509ea) (w 0x1fdc5a3903108c9 0x1d9c3b58a5d1412 0xc441a5862b0c52 0x1443038847052a))) (q (w 0xc16189810bfa 0xcc00c894d01ce 0xdda044d05510d6 0x61e2fe862318da) (w 0x61c4c0838d0245 0x1d943b58a7d0fee 0x211c01082950696 0x48e3038d2b1dda)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1144053407936053374),(1,14429167669),(2,127008022667411),(3,8701846998428679695807542055919641),(4,8560118009300832550952),(5,1139537160098857056),(6,207993875794555023565875363844),(9,8560257638480863240337),(10,15369674905),(11,1121514517064474665),(12,15101255893),(13,1148557008301686999),(14,77078356169950323996295209),(15,119860929085644),(16,9798992004),(17,16644874453),(18,153933305790469),(20,314468810313190573576662155304),(21,8322211925),(24,5050874653432421556972052206583849),(25,1117015867319844917),(27,138555177050236),(28,15504023604),(29,2040039),(30,1121514519010517044),(32,1026938926835466336),(33,139102651064477),(35,1108009217821343894),(36,139104932773974),(37,15348168506968719663145),(38,1139537709519003701),(39,126034243351505879311917076),(40,5030594722128839936864862389911592),(41,38387305919405101037404213),(42,32039153918680209994088487),(43,465523892287833935297345225051994960478212),(44,968361891352223784),(45,68173210828825),(46,16712007732),(47,9076766475295321694260),(48,1148541614333034644),(49,76473708707128377606578216),(50,210564999929897),(52,16711983156),(58,19948751844240868136501252),(59,63776629951444050058035345),(60,6789194542829217570856),(62,123155570753623),(63,9195020328),(64,1121513415740956817),(66,4686022493257306193968),(68,41210794215528645555980616941873569832),(69,2576175538225186111841110736715820),(71,9731907624),(72,10268778536),(73,1720497661725335583),(74,15237582618668124790806),(76,70126147083256098506727472),(78,337599490827464956110978779953465680896041),(79,515044717463179285298995593348),(80,1860056472005099558),(81,42041886243828790277825462923308736553),(82,8412152194057900466201),(83,1031422182813761588),(84,14295441460),(85,14631420108),(87,959367886438342792),(89,124830114099704672834740264),(90,4685909894469320433684),(91,7139670653093562199254286878367769),(92,10551960982613777358867),(93,172881721430954388195775251529873500610580),(94,495449291633590320),(95,1860043277463117903),(96,71632581468847566450139156),(97,2150175606163128523607455924740121),(98,76473118411319672397537488),(100,12483674284),(101,138555176222816),(102,1139534415078260870),(103,7748474770410060284051),(108,119861197504711),(109,1148555359906676908),(110,948299852935628901657707298865),(111,75264081870705449968771113),(112,238713321916891141),(116,1139547610023649464),(117,626472923775819163824051453993),(118,139104060399773),(120,84122639949876),(122,86321663098932),(123,9335174015816043380789),(124,117107988783156),(126,7220787912409712248560916889673734),(128,84122639835188),(129,959350843269857414),(130,117108257234996),(131,86321663090740),(132,4686022490508392906822),(133,117108525670452),(134,117107988668468),(135,9335183005970116821044),(136,136903425990740),(137,9408852905716268376214),(138,24696963117),(141,1153061709319626924),(145,41210773945500560426501862927064932414),(146,9335174018560729006104),(147,1013431426018943109),(148,1153060607593136300),(150,66498779220526458886750340),(151,122060220342407),(152,123155772317792),(153,127558450077903),(157,71947041400352655986627024470765936658),(160,138548666081304),(161,1013428127953821748),(163,93097618525725993520513029),(165,116008745582729),(167,549710364511162460422177718324),(168,123709756727494),(169,6161784534403293888574),(170,67706635002884023475404840),(172,7932996254342885589137),(173,8301863581822665949236),(177,138555175993397),(178,1107994920008982580),(179,118210855846020),(180,1148536114023440436),(181,1540284404982276118),(184,138546787024920),(185,7261375016956275485885103673278504),(186,140204712845525),(187,15368355880),(190,1445725305884565583),(191,74356870965619276997869700),(193,1148519071593185320),(194,14429642884),(196,548888),(197,1860056472005165118),(199,53174799168554637821224831493932834841),(204,1108003718585065524),(207,103367843513969610435272711),(208,130857387729111),(209,1148544913673740498),(210,1116962533489254448),(211,9187442423491420397620),(212,1148541614467260468),(213,5679337158002905140103077129609241),(216,14942245541958624911366),(218,115465624749957576580194387),(220,1008922871139590228),(223,495452590638014509),(224,1139547610292166871),(225,10773132750418941878276),(227,10773348927599370608644),(228,95118829191208),(229,101165338615860),(230,90718635196456),(231,1108003717578432564),(233,1126004372997881908),(234,14227767320),(235,125905155432500),(236,70126147096801533481099305),(237,980480550526275350749570637851),(238,1026915284114505769),(239,1026911433608568873),(241,9408911461311812714686),(244,1720444883556818975),(245,6004321182255329130283131967184932),(246,11745419304),(247,8560118003803140194344),(248,11208286248),(249,15503515688),(250,127004801294376),(251,120960574529670),(253,1035923583015108649),(254,42041865949038272788382751520425582612),(255,4686036001307275018281),(257,15975119085003753037832),(260,32040297675368920990933023),(263,4990049712076641742895831391084694),(264,871606506334640337181592592415),(265,136903559790678),(266,6789194543930004275240),(267,9335174021311655804956),(270,11879448617),(271,1139532215585316948),(273,671110017394835484),(274,876630),(275,2039848),(277,2150190464163055853005164232458244),(278,572010484829167686),(280,1139547605190885472),(281,58488181990142461536291120857374621727),(283,982999348172499781774869766169),(284,9408965503957450997947),(287,38388006936221095813677142),(290,572010484829167636),(291,140203236450511),(292,1878068120661958733),(293,436900846740611092),(294,1540281106178498585),(296,117112150016204),(302,436896998315253785),(308,9408879931166014701721),(311,139654017458353),(313,53174799168554637821247351691092942873),(316,9445849982156366151837),(319,1783483730783207455),(320,5172640921552904753778657657536657),(321,175925014814737),(322,9187437931436732219524),(323,7139722649295479787338479968788509),(324,9335079443514820132892),(325,5839167517),(326,32039855012066195602448388),(327,279245718563242001),(329,1062190941012775680964485652501),(331,97318524297256),(332,97318390079528),(333,563009333559517271),(334,1117020816129425449),(335,1148557009912324302),(336,4685936921013611995167),(337,1148519071996018838),(338,1387137824704372755),(339,1139536064413335652),(340,1466420),(341,1148519071593185332),(343,16711360552),(346,16712015912),(347,2576128494085657039105885321969668),(349,1121514515252584593),(350,15237978979969111416935),(351,10268893316),(353,15638257704),(354,101167016476724),(355,101167016345652),(356,828760198978109492),(357,97867541938228),(358,101166076821556),(359,16711622696),(360,9298280535365206507668),(362,12416393256),(364,12415565864),(365,16711983257),(366,707149264204234897),(368,614087781132846627121720786985),(375,12416393268),(376,16711622708),(377,1927610466415919174),(378,1117014767808667798),(380,1117010915625213992),(381,139649050722388),(384,20937491104265316480301141441202470956),(387,140204713123892),(388,1148536114828746900),(389,1148557008368713780),(390,32038858743756181790359570),(392,572024230267830320),(393,572017631654445087),(394,69219268282609242130817045),(395,8486502191232848289833),(399,1040449725382819993),(406,5903665252851260752018),(408,9408960991007612043360),(415,1071984270166253608),(417,15237978961275870044222),(420,1612345298024521769),(422,572025879065829446),(426,1144041314314805401),(427,1040449723772059783),(429,828746453001601064),(430,8412278300897062494233),(432,1603336999258464333),(445,118209849327769),(450,1824013929413140486),(453,11610259496),(457,118206560108584),(459,1139528367697231896),(461,123159664394264),(466,1040449725516628100),(467,193520556695583),(468,202317522280465),(470,7464236250286907393397980582510636),(473,4237642539859651407796473772545810763698520108),(476,3763487110841554223108),(479,5839167541),(483,8117369121137342062644),(484,626472621876437205081214033961),(485,32946955232168386186657838),(486,193522435891277),(488,118207633670168),(489,224858517356590),(490,1657393389731881001),(497,58491711198742370810111272034475646996),(499,196821105041475),(500,136353803935839),(501,113812608000135),(502,8486461622547485261848),(503,9371905338087154352152),(511,13209409044479287631951),(516,1139528917520195718),(517,138001058529332),(518,140204713124060),(519,1139548161390157981),(528,1819524075560353845),(529,15101280465),(532,117108995465268),(535,138552828133500),(538,37480722248663321169739820),(547,1585336894333083677),(555,1139528367697264668),(556,5152341175650104231372179302039702),(561,14227914836),(564,4686036001307006525525),(574,117108525670534),(580,140202431144086),(584,122060220711062),(587,123709488226454),(594,12349243444),(597,1585320401457348625),(599,76775866352537745550262422),(600,139104865665236),(602,85772108537880),(621,2515281262251981731506388558430236),(623,628947897418293168175584895142),(627,121510330744989),(635,139103053717710),(639,76171514123198172359172303),(668,572013783229685813),(669,1139547059999383758),(670,12349374516),(671,14021128846212858519629),(680,1139548159779528865),(685,1139527816062410804),(691,140202162692303),(695,15436906723),(697,423386195406520339),(699,1032497608812508673511202136116),(702,9334975827192111595660),(704,1139547610292166869),(707,1139547610023633080),(720,108210888704659154067439694),(722,37480722248659472879042604),(723,968378385436033177),(726,983009019209995691254937231378),(729,1071984270166769830),(730,9371909828491099160624),(733,479138177808791629520348145696749822427164),(735,14362550358),(742,1333121018059104264),(746,1657393389731881008),(747,13134536697925339521029),(749,136903425425432),(757,16912711787),(771,1013431976714281105),(772,7748194942240954539450896461873196),(777,1144045712361316558),(779,139103053660317),(780,139102516387987),(787,16711450676),(793,1927607717301207090),(800,1139547610023633044),(809,9408979014756534509753),(817,136901949448244),(829,139102516387973),(830,101165606936628),(835,86321931657268),(838,71632581495848822443917348),(839,140754468692181),(847,423386195674996755),(853,101167016222772),(857,1540300897656692758),(864,38388006850642804671242262),(874,1771072099553237975047),(879,968375086095712308),(880,1878069770868924493),(881,1823994134176776196),(883,1842008532686258180),(884,391842307055493139),(887,3547445),(888,1751958533056086060),(889,1032519373351505834276999733268),(890,262474421489161483201370275844),(892,3252489),(893,101164264759348),(896,1769972931565568044),(897,17114325164),(904,175930383605791),(906,3514649),(907,3547417),(908,3579091736498750930966),(910,17181909044),(911,3383583),(912,1107986675148177460),(913,3547423),(915,3252517),(917,3579060207449779937300),(918,3252519),(919,126454307012661),(920,495455339148984400),(923,3547433),(924,1771072098453726347272),(927,124806919127092),(929,1783483730447679532),(931,1819512527466643500),(933,14942340130748496445506),(934,1878068121400131634),(937,1139527817807241268),(941,37480611379034499618013212),(944,959367887646335028),(951,3547457),(954,3252549),(961,125906430828596),(965,968358592548855860),(968,9445881522749001547966),(970,1121513416210751540),(972,1153060607123234868),(978,10537345076),(979,33551491928950896100589612),(982,1148509174713466932),(983,3514711),(989,5608481308422950846488),(993,60479649857553),(995,3514721),(996,101165607051316),(999,10268868660),(1006,3449191),(1009,123324010841229073163264048),(1012,117110337593396),(1013,140204444491828),(1014,1139536064345776180),(1019,3481969),(1023,4058770141607484588068),(1024,1139537163924963430),(1026,1121479879092576280),(1027,69288544843963013175657633678134460460),(1028,963853893275656326),(1039,16912711733),(1047,725163654659670032),(1048,136354073264332),(1057,4685959440113609343012),(1068,140204713124024),(1082,309517654545131344502293037076),(1086,136349710737540),(1098,1711437685778587740),(1101,959381083127947397),(1123,14021056788617746849869),(1127,222108462727197),(1130,140754468700371),(1131,139102919499972),(1135,77380661434351023514378446),(1143,1153060607593455764),(1171,262472305868950137102397882384),(1220,1333157305701015593),(1228,12618036870511105556559),(1229,9335178537559157022773),(1230,2892057),(1233,1108009218089869462),(1234,1720444885033271343),(1237,1720444882952806462),(1238,3416421),(1240,3468379737509561810964),(1242,3579060201952221798408),(1245,3383639),(1246,3416445),(1248,4612235513113774637133),(1249,1126035161941188755),(1254,1265563178176782358),(1258,1153061709319864540),(1261,3383679),(1263,3579091711206292111377),(1264,10330361342607443001361),(1266,1148557009912430812),(1273,3579091739247999860758),(1284,3416405),(1287,4685936921015491280927),(1288,1139537164662710374),(1289,828750302903738501),(1290,136348636086288),(1293,3579082725447514112020),(1297,3579091739247999762454),(1308,9408965512753543889007),(1309,226505905651792),(1310,262470492037476332793191841836),(1320,1932097572630618143),(1322,21476401200),(1326,3416373),(1342,3383655),(1343,13134545706772720951337),(1344,1720444883154198590),(1350,140204712927445),(1353,572025879065509936),(1355,3579082729299630088217),(1363,136901613223960),(1371,69826169782320),(1372,4686022493256701829161),(1373,3449175),(1374,3137879),(1375,14647097636781151133702),(1376,175930383663135),(1378,3984960646213588557860),(1380,2150190453584585897409895756611588),(1383,3449129),(1385,1661854653530554404),(1390,1540300898059345987),(1393,4686022487209388245054),(1401,139102516822221),(1405,5192923322689352590770411141234705),(1407,15237839337041427152983),(1410,193520556818449),(1413,1787965337157812228),(1415,3449113),(1419,1603350193733673028),(1421,1121518367436087494),(1422,1261030437330010129),(1428,279249566853939220),(1431,140754200223928),(1434,14610298737421724516418),(1435,3023201),(1440,1333121018595975206),(1447,175930383654953),(1453,27808430166937916458303496),(1454,139648446742581),(1456,14508622630532926236950536),(1457,1616862093603823717),(1458,1134975281656963095),(1465,3394583760612538630164),(1466,38085074311363110877102110),(1470,108207937653510898394652755),(1472,1771072099553237975048),(1473,1008859098927800343),(1474,1157565308677652533),(1476,15237506057473788264470),(1477,1720444884832018526),(1480,4686036005155095838768),(1481,1013422626637553797),(1483,17047216301),(1488,14430027923),(1489,136353871487108),(1490,954810955395702807),(1492,136905708314808),(1500,1612345298226176079),(1503,828754151395762311),(1504,4686036001307274641446),(1516,1035944471051493460),(1524,990909029164490905),(1529,572017632124321840),(1531,1612349146651205670),(1536,1657394489109307440),(1542,954848893111279751),(1547,1720444883556851799),(1548,572025877991653407),(1553,136347965464671),(1556,8301863581822666064019),(1560,15089733919008555704326),(1562,15053020599039849799746),(1564,139104060407987),(1566,138003139313814),(1568,32038674262800797119340550),(1572,16644276349),(1573,4686035998008270356542),(1574,9445881522749001294014),(1576,4058770141607484751920),(1579,9224480048822248685746),(1588,127557309071495),(1589,16644038719),(1590,13208985767694482530405),(1597,195729983045699),(1599,3099395315889445421062),(1606,1261055727171215367),(1607,1612345298024800335),(1611,1540282755445891091),(1612,139653010940109),(1613,8707854109071897763973),(1614,202317522370605),(1615,1333088032106160145),(1620,108312969494662),(1622,10920927381589449711621),(1624,127008023134361),(1627,118210788769887),(1628,1153045213960446097),(1629,175925082054687),(1630,118209849376915),(1631,1459212463857246217),(1633,262470492332633250670230126598),(1634,1819512527466668073),(1636,1445725307562344510),(1638,279249567927812104),(1640,14430126215),(1642,1157565308677742645),(1643,1139547059999326365),(1645,139104060407995),(1648,1148557008301646014),(1651,140204713123993),(1654,119688342092277903713206338),(1655,38386973864499874327928857),(1656,140204713124076),(1658,1657393389127729200),(1662,572013784034836511),(1669,3984933620768339263536),(1673,127008492937366),(1680,3468379745755899019284),(1684,3579091739247865643028),(1685,14899929223),(1686,1040435979876712614),(1688,68916594074382001775976583),(1694,572017632325533727),(1699,140202431144134),(1705,4686036004056188305456),(1706,1139547611433017528),(1718,14647012049144898576388),(1722,202317388062737),(1728,495449291499372592),(1730,572013784034779167),(1735,1585320400987488287),(1742,184667377609375752),(1743,184667377609375749),(1746,125908847091925),(1749,1153060608667295957),(1751,1603340847884836900),(1759,120960574529669),(1763,1013430876867518624),(1765,4686036004055785652309),(1768,1603336997177827369),(1772,125908377288852),(1774,1139548160517644445),(1778,140754200477925),(1781,1108003719927685270),(1790,175926021529617),(1796,130307430326444),(1807,1139527817807241369),(1808,1139528917520195737),(1822,202317522141225),(1831,1585320401323089951),(1837,4686036005155297280085),(1841,101165808427143),(1843,8301863581822666064020),(1851,16712007833),(1855,125908511531156),(1857,122060220711065),(1864,127008694296791),(1873,17181909145),(1881,17181909224),(1888,193520556818509),(1890,1116979029519540358),(1901,4685936921015491215398),(1904,136349710696585),(1907,123155772080181),(1910,14899929235),(1911,11363649242107862130708),(1922,120960574496901),(1933,4686036001307274756144),(1934,136904567349432),(1956,1711436585126027349),(1960,33249260523574189116170278),(1963,6789203551128319410278),(1965,140204712927389),(1970,32040297616812779986280454),(1981,1148522370530853014),(2010,1153060609606852781),(2015,88558428450222707931988034),(2016,1261055726500126740),(2025,1932095923027591238),(2027,1657384043412848687),(2030,1143983580423331863),(2031,463924093772226582),(2033,1013422629388877957),(2037,1720444884831682607),(2041,1116978479696093205),(2052,136347965448279),(2055,202317387915312),(2057,136345280520215),(2060,119860459266183),(2062,202318663221295),(2068,16913465397),(2081,2535563671855448907461402672087084),(2090,16644276277),(2105,1153058409240379416)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2753176 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26041c681f30b65 0x48c02885fb0bfa 0xcf403189770112 0x13d400d8995115a) (w 0x14681490550066 0x30040f285a508c9 0x18e4c080a1036a 0x29f42b882910b72)) (q (w 0x684031408993b6 0x197404481330c26 0x276c50487f70642 0x1d943b3876b14fa) (w 0x22b419e8ac10632 0xc3418f5b132a 0xcc00c894d01ce 0x144148905510d6))) (q (q (w 0x3fac7b240638ae2 0x2d04106862b00da 0x276c52e8acf1dde 0xc843b287670ed2) (w 0x22b419e82a11582 0x25dc4ca81bb0632 0x40a427a80630036 0x39c49a89870522)) (q (w 0x21ac0198019129a 0x1fc200dd05500a2 0x1fc41d44033857a 0xbd2028c5fd057a) (w 0xcc31140638a6e 0x388481440338bfa 0x22682a801b129a 0x6a091ca7f0869)))) (q (q (q (w 0x6920c3d05505f2 0x25ac4ca81870522 0x5b404d81808343 0x1244776823902ce) (w 0x26e33b81350912 0x30e421a898905d5 0xa0c35a83350642 0x1dbc39b89d51bfa)) (q (w 0x152468587cb0bbe 0x5b621682910a0e 0x20c40978ec50135 0x4d40318cd70912) (w 0xb740ac82e08137 0x5b4423808d0502 0xc4c98cd70136 0x22422d865520aa))) (q (q (w 0x20c41ec8187115a 0x25ac09a80630912 0xc9400d89810342 0x18c0ca805880c7) (w 0x4a02cd0550036 0x108c6fe88470792 0xd0c4d180470eca 0x1b3419e81350cba)) (q (w 0x22b40ca8279132a 0x2604031801b20aa 0x4d4089401380b2 0x415403181950026) (w 0x137c2d340138036 0xe640fc86470c86 0x19640778ec5074a 0x2b3c39681ea808f))))) (q (q (q (q (w 0xc8430287690e86 0xc644568d3d1582 0x26541aa89770376 0x4c00d8593130e) (w 0x1664b581870522 0x344c03b816d108d 0x7f406881351962 0x164c00186830c2e)) (q (w 0x25ac0c380050cb2 0x351c41883d9115a 0x4c02c8247071a 0x16814801b20aa) (w 0x2e4c1f980470af9 0x1b3427a8dc71062 0xc7c82a819504f2 0x4c0028e910846))) (q (q (w 0x14c413440478036 0x147488423008e 0x2ea002c0130036 0x1e42009c0e70522) (w 0x1f2c2fd876f14aa 0x28a00dc54d1b02 0xaec447404789ea 0x104c58d40599092)) (q (w 0x235c27b80c501b2 0x1134579836f1b4a 0x1de113800480c7 0x31a2044c4e703ed) (w 0x170c273847d09fe 0x2366d2836f1cfe 0x251c07380b5114d 0x4a04dc03b10ca)))) (q (q (q (w 0x227c009c5fd0a72 0x33f4427829119fa 0x170c36780630136 0x11ec112864f1bca) (w 0x13a04dc2910a82 0x260c07b894701ce 0x21944b883250096 0x12e23d82250076)) (q (w 0x3344457840910e1 0x4c191889f089a 0x213c1488cfd064a 0xa4404d804b19fa) (w 0x1dc001847b044a 0x1c5c1394013800a 0x22c405b87cb0ede 0x170c367806312a2))) (q (q (w 0x11ec112864f1bca 0xa44437893d0a82 0x2d040f28b748097 0x1c3c39a834b031e) (w 0x13c19083190ece 0x2244021895101ce 0x25ec1928323132e 0x261449e82910096)) (q (w 0xec001801310de 0x11ec0028077044a 0x29f45be84608027 0x38f43f987f11412) (w 0x3bb40108099084a 0xc8c44180eb1a56 0x259418a89430bfa 0xa4401d86cb00c6)))))) (q (q (q (q (q (w 0x58c2e1864f1bca 0x12e15088a28087 0x640208965124a 0x284439740418076) (w 0xa24051406392ca 0x258c4a28323110a 0x26e002803b00c6 0x1fcc2d08c8f1c79)) (q (w 0x28e2b585fd0fb6 0xb4037812b16c1 0x374453f82b70542 0x28c52e89ad054a) (w 0x79c38087070efa 0xc640df8f5103ca 0x18c2fe809b0376 0x11ec112803b0082))) (q (q (w 0x1dc00980430522 0x140b18003000a 0x7040a0402d8026 0x2afc02780a28083) (w 0x79c38087430efa 0xc640df8f5103ca 0x6442e804110c6 0x62443288610bfa)) (q (w 0xec0018291005a 0x11ec0028077044a 0x11c002402d8026 0x254419280cb16ba) (w 0xb44c2896f0032 0x1dc002803b0026 0x1504046881e8027 0xb63278de50d8a)))) (q (q (q (w 0x24e44a780c3115d 0x335401683250083 0xb63278de50d8a 0xc941918089111d) (w 0x159c226817519a2 0x313416b84908087 0x237a023c3870a6e 0x1b1442c8047053e)) (q (w 0x18e327803b009f 0x10c031835d0081 0xb623d802d044a 0xb43278b851bc9) (w 0x39c06089e48083 0x258c77389430c2e 0x1b1442c8653008e 0xb4327803b02ea))) (q (q (w 0xb601681630082 0x193c192804f10d9 0x1dc009802d0076 0xb6c009c0050006) (w 0x12ac420402d800a 0x221c3b681930f8e 0x229c19185191582 0x260c11882f706f6)) (q (w 0xec4c28291064a 0x1444174041855e 0x55a021c13519fa 0x30f40a5869702f6) (w 0x59a023c3871bd6 0x185c05583a31936 0x177c0768047095e 0x39dc425842d158a))))) (q (q (q (q (w 0x265c44881bb0326 0xc94191804312f6 0x4d417b837b002e 0x104148864f0a82) (w 0xc44414043855e 0xc8c0658d5512de 0x193c02182f7064a 0x4c0168041055e)) (q (w 0x260a001c003000a 0xc601d832519ce 0x177c32382530545 0x8410e8ac519a2) (w 0x5e40c9842d03be 0xc8c40f805901f6 0x216419289790376 0xbdc184837b002e))) (q (q (w 0xc61578031026a 0xc41928ce70195 0x14009802d0006 0x18a43d789988007) (w 0x14441bf810905e6 0xdfc2908108800b 0x18a47e940138cda 0x1484016c10905e6)) (q (w 0x310476d403186fe 0x22b419e82a10626 0x13ec80481f7008a 0x24d418c8323111a) (w 0x8c4bb81bf130e 0x26044ca85fd0962 0x264c001895d009a 0xbe017828c8083)))) (q (q (q (w 0x40a2020c3250081 0xc4ae8981009a 0x11e00183e88087 0x1c5c3a682b90289) (w 0x127c0b587b10f52 0x3f7c2b584db0942 0x1bbc0a3404d8646 0x112c3e586f50e2e)) (q (w 0x27cc2a386310892 0x1d2026c04d1446 0x5240128c971aea 0x1cdc4dd87f71682) (w 0x1f142cb83810e2e 0x1cc438c87cb0f7e 0x1342f1842b1d82 0x25744c38935008e))) (q (q (w 0x8c4bb845b0006 0x2fc2138a3a804b 0x25748098024808f 0x2532012c3250006) (w 0x10c012804f877e 0x96435800312ba 0x1040128a8d12d5 0xc4ae804f2052)) (q (w 0x10655e86b2804b 0x67c7608c7f14fd 0x4ec3d887cb0fae 0x10e06a80e70376) (w 0x19ac3428a390c41 0xa44664834a80b3 0x3cc08140638cda 0x3fc33d812c80eb))))))) (q (q (q (q (q (q (w 0x1b4446a407789f6 0x22344a684fb1c3e 0xc9419180531326 0xc4ae8987126a) (w 0x14e4ca8541004a 0x1e4173824f1871 0x60c03a829903e2 0x195c782887d025a)) (q (w 0xfaa03cc2d50122 0x2b203ac07508de 0x105c06d8299012e 0x21f444d84190836) (w 0x14ec219807502ae 0x19dc16a809100f2 0x1d403b819c80eb 0x40a404882d5015e))) (q (q (w 0x1d6012854100a6 0x2fa41af809d1335 0xc8c44680ff09f6 0x1d419289930cee) (w 0x14c012802312ee 0x13e001895d009e 0x14e1da826f0011 0x186407f887d0659)) (q (w 0xc4c984b10cf6 0xcf40314075804a 0xc9403a40638a4a 0x13c4b59055032a) (w 0x2543864025804a 0x18d434a404f828a 0x544bc40758cc2 0x384371401590da)))) (q (q (q (w 0x13c2b981210842 0x2640ec40778a22 0x22142e1836f1bb2 0x109403b80d10086) (w 0x21ec28885fd017a 0x21fc11382911112 0x10e01d88870056 0x1bc6788ac90d19)) (q (w 0xa446ce83210632 0x21c203cc1bb0ad6 0xd7c23a8441152e 0x38c477822b0972) (w 0x6ec374807901a2 0x22443628de5110a 0x223c43f82270086 0x221c444887b0056))) (q (q (w 0x10e19286510076 0xa442fe831310e1 0x223c42c82271122 0xc9417b803b110e) (w 0x22040128043109a 0x10e77383230006 0x32fa03cc5bf10bd 0xb3c10b40898eea)) (q (w 0x1d615a8074811b 0x2362a0808d0195 0x6ec44885df1085 0x37944428a8d1b56) (w 0x1b2c04682910ca2 0xc2a080cb08ae 0x10c012803b110e 0x257a021c3250646))))) (q (q (q (q (w 0xfac05540498092 0x10cc055408d91ae 0x286c2128c68812f 0xdbc16880d108fa) (w 0x26e11380248133 0x108437180e31b3d 0x1ba420689850a22 0x37c02289710376)) (q (w 0x24b44be867b03ee 0x48a04ec4fb0076 0x32346008c7f0642 0x354215833b066e) (w 0x2fcc38687cd0fe2 0x144404a804f017a 0x13e148802b0bfa 0xd7c65f83d90119))) (q (q (w 0x212c373822b0ef2 0x1ba439c807100de 0x24f44c7897b0376 0x37c20680450522) (w 0xac027867b03ee 0x305a046c09d09f6 0x30c41018c351052 0x2f40908077027e)) (q (w 0x1de14885110bfa 0xd4456e87af05e5 0xa442888ab700ee 0x274046840d1fba) (w 0xc024804309f6 0x1f8a03bc09b004a 0x26b44dd87f302d6 0x3f4373822b0f9a)))) (q (q (q (w 0x6ec374873900de 0x11406f89790ad6 0xa4401581f71b7e 0x260c7ef898b1272) (w 0x170c04c408d8076 0x1f5452888ae812b 0x1ba439c806d01fa 0x2544bc856b0376)) (q (w 0x10c04684b909f2 0x260c49c82910056 0x9400180490076 0x2566df80de811b) (w 0x12403b8b650119 0x1de04d8003004a 0x7941e58041182d 0xc640188f510ffe))) (q (q (w 0x25bc4b185fd0376 0x24941488331012a 0xc01d89650092 0x2e0c01280cb09f6) (w 0xc024804300ee 0xa12018c09b004a 0x21941f68e1f0cf6 0x10c0b780250076)) (q (w 0x1de1428e1e8083 0x33f433d884f01fe 0x1041cd82910086 0xc400180250136) (w 0x21bc1f780768083 0x10433d840d02de 0x94018804309f6 0x11cc6df82848083)))))) (q (q (q (q (q (w 0x22413f407781fe 0x26b46fe820d14fe 0x1f2c3e0876f0e6e 0x12e445785130a92) (w 0x2b142f185e500ee 0xac0408849085a 0x262c14880030092 0x6ec012803b1306)) (q (w 0xe6c020886d002a 0xc021809b0062 0xc62dd8546802b 0x6e42f8804d054d) (w 0x6c08d842b19e2 0x1b1420684b9043e 0x10c02780010c96 0x26c148891d1292))) (q (q (w 0x253c01d88011286 0x94024802b002a 0xac00a8ba50006 0x6e00180250092) (w 0x6c020c111072d 0x1240158015129e 0x1d200ac003004a 0x212a00dc6cb09ea)) (q (w 0x1034042897b15f6 0x103c6d5866b0bbe 0x32e4211855d0a0e 0x13d414885810d1e) (w 0x1b2c01d85410016 0xdc00d864101a2 0x1360128043002a 0x1b2c027c2b51d65)))) (q (q (q (w 0x1d60128015006e 0x103444f82a10001 0x1d43288de5054e 0x124015804d123a) (w 0x150400584f50006 0xdc36580430076 0x492000c015004a 0x1bcc410884f03d2)) (q (w 0x34407f858110c6 0x2c27a86410036 0xdc365803b0a82 0x5401b80010082) (w 0x9400180490056 0x30a2000c3250086 0x398c5098021057e 0xb8a001c19505ee))) (q (q (w 0x10e404b400b83da 0x143c1ff854a802b 0x19c2d8401b947a 0x7b41a3402583ea) (w 0x115465e80cf05ca 0x17a020c65d0562 0x10e00082f70c9e 0x42c3a986470595)) (q (w 0x40bb404d8002 0x19e00080a880bf 0x1d601d85b512ad 0x8e00080690045) (w 0x1a034ccdb0191 0xc3431940078e2a 0xa4c19485950676 0x8b46258e5b01ae))))) (q (q (q (q (w 0x110c3368511048a 0xac02440778002 0x1ec04180208103 0x8444ce818e80f7) (w 0xca414880070eda 0x22600082c4810b 0xb1a046c0010591 0x416540958002)) (q (w 0x26600082cc812f 0x3c204dc0010215 0x407c409d8002 0x2a600081008147) (w 0x70a055c0010219 0x415440ad8002 0x2d600081c6815f 0x14f205bc00103ad))) (q (q (w 0x431340bb8002 0x2fe0008aa6817b 0x1bea060c0010cf9 0x439040c38002) (w 0x33e000873e818b 0x1d6a06ac0010815 0x400640d98002 0x29600080a4801b)) (q (w 0x198a06dc0010ec1 0x435540df8002 0x38e000878281c3 0x1e52073c0010f15) (w 0x43cc40eb8002 0x3be000810e81db 0x1eb2078c0010f49 0x425240f38002)))) (q (q (q (w 0x3e600087ba81ef 0x1f3a07dc0010f91 0x418340fd8002 0x406000814281ff) (w 0x1fa2081c0010e39 0x418541098002 0x43600087ea8217 0x1b7a01cc0010071)) (q (w 0x43f6410f8002 0x44e00081648223 0x17208dc0010851 0x40b8405d8002) (w 0x48e00082228243 0x15da092c0010ab5 0x4177412b8002 0x4be00082f0825b))) (q (q (w 0x41209dc0010d0d 0x407a41058002 0x41e000810681eb 0x69a09fc001029d) (w 0x402d41418002 0x50e00081ca80b7 0x7320a3c00103a5 0x4155414b8002)) (q (w 0x5660008168829f 0x7220b1c00105b1 0x40e741658002 0x5a6000835a82cf) (w 0xe2a0adc00102b5 0x41c9416b8002 0xf6000803c82db 0xf1a053c001014d)))))))) (q (q (q (q (q (q (q (w 0x40d4416f8002 0x6000819882e3 0x12c2065c0cb1325 0x25720bbc42f0102) (w 0x8c4a641798426 0x6060978f1c82f7 0xf7c661417b82f6 0x1fdc0f38c010c46)) (q (w 0x19cc29380a10316 0xc445f987650ed6 0x17f4148833d1582 0x24d44c088ad030f) (w 0x17c23d82250072 0x4b407181588317 0xc9c3e5823281c7 0x51444687170992))) (q (q (w 0x2dc04b80d1020e 0x32ec0578117030a 0x1db4148834b060a 0x11ec1128935000e) (w 0x2654071886b02f6 0x9fa0a2c05f0316 0x1bc12180b50e4e 0x3dec0f0820b040a)) (q (w 0x1cec1a58333028a 0x2bc2b880070eda 0xa440bd847b044a 0x38c435805f126a) (w 0x25ac456818b132a 0x33847da8702800f 0x265433b80070d8e 0x29a05ac18b1326)))) (q (q (q (w 0x25a053c0af01a2 0x8405b80af01ea 0x1c2988d2b1dda 0xcac446818b132a) (w 0x252003c181016a 0x4ec62440b581a2 0x2534435802b01fa 0x2de00380790046)) (q (w 0x38e328812f1751 0x2a4c0bb40b7816e 0x8c19e894d1302 0x17c14880070072) (w 0x26f43fb83b281fb 0x1a2419481459412 0x1c3c3898339066a 0x47c7e08b2916e6))) (q (q (w 0x231c02c41598886 0x120c37a85070492 0x26f43fb824d0902 0x1d9c3b589bb1412) (w 0x166221811f0eca 0x1d0c56486d51615 0x16465d831d0652 0x39406b80a70e06)) (q (w 0x24d44c0898702b2 0x5dc08f89950cae 0xa4407e894d12ba 0x2dc00380390046) (w 0x6cc05e400780be 0x1e07180068047 0xe605780b50489 0x1da003c0071159))))) (q (q (q (q (w 0x11a40154059898e 0x1e071800680bf 0x1de08480e10041 0x28e05180ab0041) (w 0x236055814b0119 0x5b404681090041 0x552053c0af02c6 0x29443540b585aa)) (q (w 0x1c053806712d6 0x82053c95d129a 0x2440ab809d0152 0x5940644091826a) (w 0x2740738099061e 0x43a05bc1690042 0x4b40b38d13062e 0x2e5c0ee40d78cba))) (q (q (w 0x3dc05480bb01c7 0x1c32e812d0002 0x3ec060802081cb 0x3ee0b6816301cf) (w 0x4096816d016d 0x2de32e886b02ce 0x21ac05b869b01c9 0x31ac6118cee816f)) (q (w 0x2dc05280fb111a 0x257400380a712d6 0x2de0a58098814f 0x2ac05b40fb8042) (w 0x3d407d40b78042 0x2de08480b681f7 0x25207ec0d101ed 0x2b8c19980df01ea)))) (q (q (q (w 0x29a084c0af0cda 0xf40bf4155844e 0x7ea01ec64f015e 0x43c07b80c5181a) (w 0x4ec07b40c587a2 0xea437c807282af 0x1fc467682070bae 0x28476d87330f9a)) (q (w 0xccc3ff81e10bc6 0x11406f81b3021e 0x3040738089030a 0x2bc00b803d10ba) (w 0x2194148856b0bfa 0x89405f815710c6 0x554053803b0312 0x1c0aa80a5000e))) (q (q (w 0x109464c8d3080e7 0xcc0fd8113107e 0x3dc06b810f00a2 0x193c148813502ce) (w 0x10c0aa80bf0076 0xce00380a70d36 0x43c199850702a5 0xcc09a800101ae)) (q (w 0x29c0aa80bf0c9e 0xf46c280c48067 0x193c01d8033002e 0x29c0aa80bf00e6) (w 0xcc07288648067 0x29c0aa803b0d36 0xce0038155014a 0x24940aa81871145)))))) (q (q (q (q (q (w 0xec019896512ce 0x29442f4033814e 0xcc2df89530087 0x2da019c00702aa) (w 0x2512028c16303e2 0x1c4b9897100b2 0xc42d68b3480b3 0x1d0a018cec10056)) (q (w 0xc2039c33b066e 0x276c58787c71502 0x1d943b4876d02fa 0x1a7c18d8743169e) (w 0xc9c03983270a22 0x261c49a8511046e 0x19603289a48063 0x6a039c12f01ed))) (q (q (w 0x2aec3ee87c7063a 0x12f43048823104e 0x2474231887f0212 0x19409780391292) (w 0xcac02c89c10652 0x19b401d80330a22 0x3c415f80b48037 0x2bc046886b020a)) (q (w 0x1c4bb403982c6 0x4a412a88ce80b3 0x111c2a3874b0972 0x2bfc002842b0f7e) (w 0x5ac0b185110052 0x9d450a80b0800b 0x12e4212812904da 0x151c2a5819b108e)))) (q (q (q (w 0x2cc69687bf160a 0x261c44680051302 0x3b4028816b126a 0x58c01c813d1326) (w 0x2bc34d86d10a22 0x21aa002c03300b2 0xc4446403980ce 0x1401c899301da)) (q (w 0x2534019869b0da2 0x2232002c0330056 0x2bc0b1803181b6 0x2e4201cc0050656) (w 0xc7451e8603084e 0xa444e0829b0652 0x178455c8935130e 0xcc288803900b2))) (q (q (w 0x253201cc0050cda 0xe402c85e11b96 0x160198511000a 0x2f201cc10500e5) (w 0x2ac0a0805181c6 0x11ec34d803900e6 0x140198007044e 0x7b414b80088073)) (q (w 0xec425c8e0900d2 0x20e43df808f0a8e 0x1f0c57f842506fa 0xad40b58029005a) (w 0x25242178511059e 0x118c4a2803b17b2 0xcc23d80050102 0x362004c0070072))))) (q (q (q (q (w 0xcec19b8287022a 0x2bfc5f987bf0fe2 0x24148812f008e 0x252448e846317b2) (w 0xcc288847b0102 0x2601c80050076 0x1a0c367804f0009 0x41ca014c69b0012)) (q (w 0x6c01d85db00be 0x2434186cf0052 0xcc34d80050072 0x25940258226800b) (w 0x258c492896b0076 0x1242002c007000a 0x399a004c13f029a 0x4b4624801b8276))) (q (q (w 0x315a014c005026a 0x4dc65e80ef03e6 0x5ac070802108aa 0x2bc32e816302da) (w 0x28c066402d800e 0x2e8c02080208067 0xe60b680f502c6 0x3314666826317e5)) (q (w 0x4746b686e30e86 0x5b40484041867a 0xc61958030808f 0x6c2025c9cd0291) (w 0x13e0258d2100da 0x4bc05780df00ed 0x30f42a88bbe80b3 0x2a408980211d06)))) (q (q (q (w 0x4d407b8143021e 0x1e409680050cba 0xa4435405f90d6 0xa602f812100f2) (w 0x2e5c2aa81dd0011 0x83c0548113008e 0x4d4000816701ee 0x2bc327803b0d36)) (q (w 0x1402e8103025e 0x4e44024009800e 0x2d8c5fb81e105ce 0x2443188650bfa) (w 0x2bc0978d55006e 0xa401d80790c9e 0x22b2004c007000a 0x1504065802d0e22))) (q (q (w 0x125c22c4029800a 0x1a6c09c8cd103f2 0x11e002865d015e 0x65c0d98c9f108d) (w 0x13d407a816f012e 0x32dc020405d800a 0x1c44f081170232 0x10404984908083)) (q (w 0x327c4f081b7022e 0x25a020c291195a 0x20c1d78ca9007e 0x840a88423015e) (w 0xfe0028ba1008e 0x3fcc01f8041108d 0x2604023802100ba 0x894057813d030e))))))) (q (q (q (q (q (q (w 0x253456789db126a 0x25dc6368ba10032 0x2c3c016876514fa 0x150406580290ed2) (w 0x22b400380050012 0x66821889e8013 0x223401c801101f5 0x1a6c0b1816d0656)) (q (w 0x253480e83b28023 0x40450489bd0fee 0x1c4444687670ed6 0xca449a80050656) (w 0x17840088291063a 0x24456800712ee 0x1b2c0814009844a 0x2292008c005006e))) (q (q (w 0xec4948971030e 0x1c0048225044e 0x225404585d48053 0x24b44a389bd0fee) (w 0x1c4478d87670ed6 0xe6148831d067a 0x8fc1a484070031 0xd345b181ff07ce)) (q (w 0xca401c831d0ad6 0x4bc00b803d0052 0xec0088225044e 0xca401c88a70012) (w 0x89c00b803d0052 0xec008812f044a 0x1244ae40098012 0xca40b940178012)))) (q (q (q (w 0xb8c1998f1b063a 0x15ac5b18bf703c2 0x25740bc86510bfa 0x25644aa8163002e) (w 0x6600380af0012 0xa4400b807512b9 0x2634d80090032 0x5e37887250159)) (q (w 0x7d41c88053067d 0x6603f869b0586 0x9841e58c9d00a9 0x6340c8816102be) (w 0x20941bf87230fee 0x7a45078edb1052 0x24d44c389810bfa 0x1494092888d12ee))) (q (q (w 0x19c435811f067a 0xac4a68163115a 0x2400285410196 0x640194029800e) (w 0x25340148163000a 0x142a080cb0056 0xa8402d40198012 0x21ac4bb89351302)) (q (w 0xac4a6801900ce 0x121a014c0070012 0x26ac656815d0772 0x26ec4ed8acf031a) (w 0x180c3b287690e3e 0xcf408f83130e22 0x16c14880090a4a 0x223402280290b26))))) (q (q (q (q (w 0x21ac4bb81110066 0x25342a080cb00ce 0x6400280090056 0x2bc0188005800e) (w 0x3746a9401982c6 0x24d44c385251716 0x2400985e10cda 0x22b40038977000a)) (q (w 0x22009c019129a 0x644a680050d82 0xb8c19982e7022e 0x196c057816303e6) (w 0x4e45680131302 0x4c00280630011 0x460088005915a 0x2292009c2270009))) (q (q (w 0xccc17181e11782 0x194409780af1526 0x4c1488c19000a 0x229c00380110012) (w 0xa4460c80050076 0x1600880090026 0x2623c836904a1 0x4601080d51385)) (q (w 0x58c05783450015 0x28c008400b8cae 0x59405d40118cae 0x440f882e30e06) (w 0x195c0b180af011a 0x52c5d181828023 0x144ca816302ca 0x6607a80988027)))) (q (q (q (w 0x58c0b680131892 0x4e4ae802d1326 0x594010809d0131 0x21f4079814f03e2) (w 0x5a4002899502c6 0x62014c86b02c6 0x53c173816503e2 0xb632b8163015e)) (q (w 0xdfc1b18fbf0159 0x1fc45c48c510ffe 0x178418e83ad0f4e 0xc601584d10982) (w 0xc7400b87f71fad 0x2d6c43a87a1004e 0x9ec2f0803108c2 0x59404c821501a2))) (q (q (w 0x1fc1718703047a 0x261c0b180af03e2 0x110c0158657126a 0x25344bb80130052) (w 0x164c2b789950022 0x32200bc007000a 0x31c0b28703028e 0x2024010801901aa)) (q (w 0x11ec005802d002e 0x2654456811f027a 0x14009802902c6 0x444a6802b1892) (w 0x4c2c9856f132a 0x2232005c007000a 0x3c0a580190516 0x444a681630016)))))) (q (q (q (q (q (w 0x4c2c9856f132a 0xafa005c007000a 0x30c0f7400f82d2 0x460f981630296) (w 0x42007c163001d 0x7cc7ab81850586 0x140b180af1302 0x202416180248023)) (q (w 0x4432b8099019e 0x26543818165001e 0x26040f98f571a5a 0x140058163015e) (w 0x3e12e88a48017 0x3a005c2270015 0x8c43a400f800e 0x110c057809501a2))) (q (q (w 0xbc6d740118bc2 0x4e2f08b171772 0x21ba00bc0af01b5 0x144a882fb0236) (w 0x41409680948033 0x8e05780ff10d6 0x21ac09780170969 0x64011812100ce)) (q (w 0x2f44ca401983aa 0x25b2011c00505f6 0x1c052895302ea 0x34459440258016) (w 0xccc4578095023e 0x264c057812f00b2 0x6401180250522 0x406401040278016)))) (q (q (q (w 0xed41db837106d2 0x270c227807b002a 0x19dc2b7829d0216 0x1c00580ff0cae) (w 0x377412781dc802b 0x1c005804d0cf6 0xe9c76081da8053 0x2c3c3e385ad031a)) (q (w 0x1da43b680d30e3e 0xa441a58b290eca 0xb6005811f0a26 0x2627b800908e5) (w 0xc9c5c082091369 0x27a017c00b023e 0x10cc44d81e3083e 0xc61e283890c1a))) (q (q (w 0x26c446784270709 0xc400480d10e56 0xce4017806b00da 0x164c0cd802d0666) (w 0x47c4ef8847002a 0x25ac09e82910a26 0xa44468935130e 0x22b400580ff0cee)) (q (w 0x8c012802701fe 0x6cc04b40098032 0x5600582910e72 0x1d94006871f0171) (w 0x144c148834b1652 0x2c00380a5023e 0x8e1e98c34801b 0x8c67a8b371b1d))))) (q (q (q (q (w 0x1b4037800d0672 0x2bc148811f002a 0x1784052829b0656 0x15a006c0070016) (w 0x323467a83cd0026 0x2c3c3fb87c7195a 0x26ec53e89ad159e 0x1d9c3b4876b0eda)) (q (w 0x1784052829b0eca 0x1752009c0070016 0x6cc133825f15a6 0xc14194809716ea) (w 0x26c00680130696 0x25dc49a832b111a 0x2bc0048291130e 0x1c002800b0032))) (q (q (w 0x1f1c63d83e2801b 0x1da43b689ad161e 0x2541a580d10ece 0x5c2f580590666) (w 0xa44052800d025e 0x2bc00486830032 0x4c2006c0070016 0x344b5812f002e)) (q (w 0x2a3406540098012 0x240028541132a 0xdc0978586801b 0x3122006c009001a) (w 0x265200ac0610136 0x4f400a8017800a 0x5600680090032 0xbec19580eb1121)))) (q (q (q (w 0x340048015021a 0x3fc4a64009800a 0x36002800912a2 0x4bc06f81230129) (w 0x4c1a58333015e 0x250c006894f0656 0x25144a480190522 0x2c004894d123a)) (q (w 0x25344a8810d000e 0x25aa004c0050012 0x360058007014a 0x403c312853f124d) (w 0x116c00440138bc2 0x3b841ab82e0802b 0x2a4089809d0042 0x34435812d0612))) (q (q (w 0x5c32b80af12ba 0x3600a80070016 0x92c3e080d10255 0x4b445685131c9e) (w 0x2401584c712ee 0x2144564019800e 0x24d44c3801910d6 0x2c4b5800d0056)) (q (w 0x3f8c00f400d8012 0x68c1c68e91048e 0x17343d383d48033 0x1fdc1b0831d1e92) (w 0x1dac4d689bd159e 0x15ac2f087670ed2 0x1c4a00fc0090016 0xca40d5870f028a))))))))) (q (q (q (q (q (w 0x7c1a5831d1976 0x49c303884700e2 0x261c4c0829d0266 0x34ac7768021126a) (w 0x223445682910a62 0x21ac4bb85e10656 0x1c005800902e2 0x6401a8096803f)) (q (w 0xcac44680f5003e 0x3bb4010801d0196 0x14c405781711a56 0x2c00b800d0a82) (w 0x6c04382be802f 0xc0200cc12d02b6 0xcd419c83290dc2 0x2c74147804b0e1e))) (q (q (w 0x14004811f00e2 0x934009401b8016 0x26ec4d689bd0fee 0x4e3b287670ed6) (w 0x1c3c0278523100d 0x32ec19481ab0e8e 0x6c009834b063a 0x2c004811f0522)) (q (w 0x6443588ad0027 0x150449a8977130e 0x54003817712ba 0x5c0bb8c490012) (w 0x3600a8009001a 0x407b80a900a1 0x25bc052886f05ee 0x2c006864f08f6)))) (q (q (q (w 0x37a00ac005000e 0x1cc07a810700a2 0x3a401b832b1122 0x2c0068015025e) (w 0x35a00ac005000e 0x3a8c09a80010d6a 0x37a000c00b0c9e 0x5e5978d2b0d6a)) (q (w 0x48404a832b01f2 0x4bc057847b014a 0x1c005800101fe 0x220c00b80f48003) (w 0x4065832b00e6 0x54006812f01fe 0x60068015021a 0x229428980fd1a51))) (q (q (w 0x131c2df844305ee 0x2400680010102 0xbdc0084015800e 0x404084c70b7e) (w 0x1f400a8009001a 0x218a00ac0010b7e 0x44b18955001e 0x3e0048007002a)) (q (w 0x2e00580070085 0x204263812f0021 0x2c004800d0002 0x4c451400b8002) (w 0x259c492839b12a6 0x20400a800f0016 0x2e004800d0002 0x34000810d12c1))))) (q (q (w 0x25ea007c0050016 0x14005800d021a 0xcac0404007800e 0x46004800d0002) (w 0xc43780131161 0x263c49e80111122 0x3c2a080010102 0x14006800b000e)) (w 0x2c006810d0012 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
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
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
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
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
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
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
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
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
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
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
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
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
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
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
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
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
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
  intro h16 h27 h28 h30 h32 h36 h44 h52 h56 h58 h59 h64 h79 h91 h100 h108 h122 h188
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u94 := (R u30 Z1500 30)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2753176 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3835,(R u1 Z6 1),(R u1 Z6 1)⟩,Z992,(R u37 Z1960 37),(R u56 Z2813 56)⟩,⟨⟨Z178,Z3951,Z178,Z178⟩,(R u56 Z1189 56),(R (R Z2193 u44 44) u59 59),Z3155⟩,⟨⟨Z499,Z4032,Z499,Z499⟩,(R Z1446 u96 96),Z2377,Z3401⟩,⟨⟨(R Z722 u94 94),(R Z4151 u60 60),(R Z722 u94 94),(R Z722 u94 94)⟩,Z1785,Z2579,Z3649⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3882,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1044 21),(R u101 Z2000 101),(R (R u56 Z2883 56) u64 64)⟩,⟨⟨Z308,(R Z3971 u79 79),Z308,Z308⟩,Z1235,(R u37 Z2284 37),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z521,Z4083,Z521,Z521⟩,(R u32 (R u30 Z1511 30) 32),Z2399,Z3462⟩,⟨Z830,(R u100 Z1848 100),(R Z2620 u59 59),Z3712⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3911,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u30 (R u21 Z1078 21) 30),Z2064,(R u121 Z2941 121)⟩,⟨⟨(R u65 Z437 65),Z3992,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1316,Z2335,Z3262⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z4114,(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,(R Z1579 u27 27),Z2435,Z3519⟩,⟨Z903,(R u37 Z1882 37),(R u100 Z2683 100),Z3759⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3931,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1141 21),(R (R Z2140 u44 44) u58 58),(R (R Z3099 u108 108) u122 122)⟩,⟨⟨Z472,(R Z4012 u60 60),Z472,Z472⟩,(R u91 Z1388 91),Z2358,Z3323⟩,⟨⟨Z622,Z4132,Z622,Z622⟩,Z1729,(R Z2484 u108 108),Z3610⟩,⟨Z936,(R u37 Z1910 37),(R u56 Z2764 56),Z3791⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3861,(R u1 Z15 1),(R u1 Z15 1)⟩,(R (R Z1013 u28 28) u52 52),(R u37 Z1970 37),Z2824⟩,⟨⟨(R u100 Z183 100),Z3955,(R u100 Z183 100),(R u100 Z183 100)⟩,Z1194,Z2207,(R u30 Z3178 30)⟩,⟨⟨Z503,Z4039,Z503,Z503⟩,(R u30 (R u21 Z1455 21) 30),Z2383,Z3427⟩,⟨⟨Z743,(R Z4157 u60 60),Z743,Z743⟩,(R u100 Z1797 100),(R Z2588 u122 122),Z3665⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3886,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 (R Z1059 u5 5) 21),(R u56 Z2021 56),(R u57 Z2924 57)⟩,⟨⟨(R Z379 u16 16),(R Z3975 u79 79),(R Z379 u16 16),(R Z379 u16 16)⟩,(R u121 (R u91 Z1265 91) 121),(R u101 Z2304 101),Z3239⟩,⟨⟨(R Z536 u27 27),Z4087,(R Z536 u27 27),(R Z536 u27 27)⟩,(R u32 (R u30 Z1515 30) 32),Z2408,Z3495⟩,⟨(R u21 (R u1 Z849 1) 21),(R u100 Z1860 100),Z2636,Z3718⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3916,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1105 85),(R u57 Z2076 57),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R u65 Z446 65),Z3998,(R u65 Z446 65),(R u65 Z446 65)⟩,(R Z1338 u122 122),Z2342,Z3296⟩,⟨⟨(R (R (R Z590 u16 16) u28 28) u44 44),Z4118,(R (R (R Z590 u16 16) u28 28) u44 44),(R (R (R Z590 u16 16) u28 28) u44 44)⟩,(R u32 (R u30 Z1608 30) 32),(R (R Z2459 u16 16) u64 64),Z3525⟩,⟨Z920,(R u101 Z1891 101),(R u100 Z2693 100),Z3763⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3935,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1145 21),Z2148,(R (R Z3104 u108 108) u122 122)⟩,⟨⟨Z478,Z4016,Z478,Z478⟩,(R u91 Z1392 91),Z2365,Z3328⟩,⟨⟨Z650,Z4136,Z650,Z650⟩,(R u100 Z1749 100),Z2488,Z3616⟩,⟨(R Z957 u27 27),(R u101 Z1933 101),(R u56 Z2768 56),Z3820⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3874,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1029,(R u101 Z1985 101),Z2851⟩,⟨⟨(R u100 Z187 100),Z3960,(R u100 Z187 100),(R u100 Z187 100)⟩,(R u56 (R u32 Z1200 32) 56),(R Z2218 u108 108),(R Z3205 u122 122)⟩,⟨⟨Z507,Z4043,Z507,Z507⟩,(R u85 Z1488 85),Z2388,Z3434⟩,⟨⟨(R Z749 u16 16),Z4161,(R Z749 u16 16),(R Z749 u16 16)⟩,(R u100 Z1801 100),(R Z2593 u122 122),Z3680⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3899,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1064 85),(R u100 Z2042 100),(R u57 Z2928 57)⟩,⟨⟨Z404,(R Z3980 u79 79),Z404,Z404⟩,(R u121 (R u91 Z1277 91) 121),(R u101 Z2316 101),Z3245⟩,⟨⟨(R u91 Z546 91),Z4092,(R u91 Z546 91),(R u91 Z546 91)⟩,(R u30 Z1525 30),Z2414,Z3506⟩,⟨(R u85 (R u65 Z875 65) 85),(R u100 Z1867 100),Z2644,Z3724⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3920,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1112 85),(R u121 Z2100 121),(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨Z459,Z4002,Z459,Z459⟩,(R u91 Z1369 91),Z2346,(R (R Z3315 u96 96) u120 120)⟩,⟨⟨Z612,Z4123,Z612,Z612⟩,(R u37 (R u1 Z1672 1) 37),Z2465,Z3564⟩,⟨Z925,(R u101 Z1896 101),(R u37 (R u21 Z2716 21) 37),Z3778⟩⟩,⟨⟨⟨Z158,(R Z3940 u79 79),Z158,Z158⟩,(R u85 Z1166 85),(R (R Z2164 u108 108) u122 122),(R u57 Z3112 57)⟩,⟨⟨Z488,Z4023,Z488,Z488⟩,(R u91 Z1424 91),Z2369,Z3340⟩,⟨⟨(R u30 Z681 30),Z4141,(R u30 Z681 30),(R u30 Z681 30)⟩,(R u100 Z1753 100),Z2541,Z3620⟩,⟨(R u91 Z970 91),(R u101 Z1937 101),Z2797,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3878,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1038,(R u101 Z1996 101),(R u56 Z2862 56)⟩,⟨⟨Z288,(R Z3964 u79 79),Z288,Z288⟩,Z1220,Z2222,(R (R Z3210 u94 94) u122 122)⟩,⟨⟨Z513,Z4048,Z513,Z513⟩,(R u32 (R u30 Z1501 30) 32),Z2392,Z3441⟩,⟨(R (R Z824 u79 79) u96 96),Z1811,(R (R Z2615 u52 52) u59 59),Z3694⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3907,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1069 85),(R u100 Z2050 100),(R u121 Z2937 121)⟩,⟨⟨(R u1 Z411 1),Z3984,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u30 Z1294 30),Z2329,Z3258⟩,⟨⟨(R u91 Z558 91),Z4099,(R u91 Z558 91),(R u91 Z558 91)⟩,(R u32 Z1561 32),(R Z2430 u79 79),Z3512⟩,⟨Z897,(R u37 Z1873 37),(R u100 Z2676 100),Z3749⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3926,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u21 Z1131 21),Z2112,(R u121 Z3039 121)⟩,⟨⟨Z465,Z4006,Z465,Z465⟩,(R u91 Z1375 91),Z2353,Z3319⟩,⟨⟨(R Z616 u108 108),Z4127,(R Z616 u108 108),(R Z616 u108 108)⟩,(R u101 (R u65 Z1698 65) 101),Z2477,Z3598⟩,⟨Z930,Z1905,(R u101 (R u85 Z2742 85) 101),Z3784⟩⟩,⟨⟨⟨Z173,Z3944,Z173,Z173⟩,(R u85 Z1171 85),(R (R Z2169 u108 108) u122 122),(R u121 Z3137 121)⟩,⟨⟨Z495,Z4027,Z495,Z495⟩,Z1434,Z2373,Z3353⟩,⟨⟨Z708,Z4146,Z708,Z708⟩,Z1758,(R (R Z2563 u52 52) u58 58),Z3641⟩,⟨(R u91 Z982 91),(R u101 Z1941 101),(R Z2803 u120 120),Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3837,(R u1 Z7 1),(R u1 Z7 1)⟩,(R Z1010 u28 28),(R u37 Z1961 37),(R u56 Z2814 56)⟩,⟨⟨(R u100 Z180 100),Z3952,(R u100 Z180 100),(R u100 Z180 100)⟩,(R u32 Z1190 32),(R (R Z2194 u44 44) u59 59),Z3158⟩,⟨⟨Z500,Z4033,Z500,Z500⟩,Z1447,Z2379,Z3410⟩,⟨⟨(R Z723 u94 94),Z4152,(R Z723 u94 94),(R Z723 u94 94)⟩,(R Z1787 u36 36),Z2580,Z3651⟩⟩,⟨⟨⟨Z35,Z3883,Z35,Z35⟩,(R u21 Z1045 21),Z2009,(R (R u56 (R Z2884 u52 52) 56) u64 64)⟩,⟨⟨Z309,(R Z3972 u79 79),Z309,Z309⟩,(R u57 Z1242 57),(R u37 Z2285 37),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z525,Z4084,Z525,Z525⟩,(R u32 (R u30 Z1512 30) 32),Z2400,Z3467⟩,⟨(R u21 (R u1 Z836 1) 21),(R u100 Z1850 100),Z2623,Z3713⟩⟩,⟨⟨⟨Z87,Z3912,Z87,Z87⟩,(R u30 (R u21 Z1081 21) 30),(R u57 Z2067 57),(R u121 Z2942 121)⟩,⟨⟨(R u65 Z440 65),Z3995,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1328,Z2336,Z3263⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z4115,(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,(R u91 Z1592 91),Z2437,Z3521⟩,⟨Z904,(R u37 (R Z1888 u5 5) 37),(R u100 Z2687 100),Z3760⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3932,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1142 21),(R (R Z2141 u44 44) u58 58),(R Z3100 u122 122)⟩,⟨⟨Z473,Z4013,Z473,Z473⟩,(R u91 Z1389 91),Z2359,Z3325⟩,⟨⟨Z631,Z4133,Z631,Z631⟩,Z1732,Z2485,Z3613⟩,⟨Z942,(R u37 Z1911 37),(R u56 Z2765 56),Z3810⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3866,(R u1 Z16 1),(R u1 Z16 1)⟩,(R (R Z1014 u28 28) u52 52),(R u37 Z1972 37),Z2832⟩,⟨⟨Z184,Z3956,Z184,Z184⟩,(R u56 Z1195 56),Z2209,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z504,Z4040,Z504,Z504⟩,(R u30 (R u21 Z1456 21) 30),Z2385,Z3428⟩,⟨⟨(R Z746 u16 16),Z4158,(R Z746 u16 16),(R Z746 u16 16)⟩,(R u100 Z1798 100),(R Z2589 u122 122),Z3666⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3895,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1060 85),(R u56 Z2025 56),(R u57 Z2925 57)⟩,⟨⟨Z401,(R Z3976 u79 79),Z401,Z401⟩,(R u121 Z1268 121),(R u101 Z2307 101),Z3240⟩,⟨⟨(R Z538 u27 27),Z4088,(R Z538 u27 27),(R Z538 u27 27)⟩,(R u32 (R u30 Z1516 30) 32),Z2409,Z3500⟩,⟨(R u85 (R u65 Z862 65) 85),(R u100 Z1863 100),Z2639,Z3719⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3917,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1106 85),(R u57 Z2080 57),(R u121 Z3026 121)⟩,⟨⟨(R u65 Z447 65),Z3999,(R u65 Z447 65),(R u65 Z447 65)⟩,(R (R Z1339 u94 94) u122 122),Z2343,Z3302⟩,⟨⟨(R (R (R Z591 u16 16) u28 28) u44 44),Z4119,(R (R (R Z591 u16 16) u28 28) u44 44),(R (R (R Z591 u16 16) u28 28) u44 44)⟩,(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3557⟩,⟨Z922,(R u101 Z1892 101),(R Z2695 u120 120),Z3764⟩⟩,⟨⟨⟨Z141,(R Z3937 u60 60),Z141,Z141⟩,(R u85 Z1156 85),Z2150,Z3105⟩,⟨⟨Z479,Z4017,Z479,Z479⟩,(R u91 Z1393 91),Z2366,Z3331⟩,⟨⟨Z654,(R Z4138 u60 60),Z654,Z654⟩,(R u100 Z1750 100),(R u57 Z2490 57),Z3617⟩,⟨(R Z962 u27 27),(R u101 Z1934 101),Z2770,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3875,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1030,(R u101 Z1986 101),(R Z2853 u120 120)⟩,⟨⟨Z188,(R Z3961 u79 79),Z188,Z188⟩,(R u56 Z1201 56),(R Z2219 u108 108),(R (R Z3206 u94 94) u122 122)⟩,⟨⟨Z508,Z4044,Z508,Z508⟩,(R u85 Z1490 85),Z2389,Z3436⟩,⟨⟨Z814,(R Z4165 u60 60),Z814,Z814⟩,Z1808,Z2594,Z3684⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3900,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1065 85),(R u100 Z2044 100),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z405,Z3981,Z405,Z405⟩,(R u121 Z1280 121),(R u101 Z2317 101),Z3246⟩,⟨⟨Z547,Z4093,Z547,Z547⟩,Z1553,Z2416,Z3508⟩,⟨Z883,(R (R u100 Z1868 100) u108 108),Z2645,Z3742⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3921,(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z1128 u94 94),(R u121 Z2102 121),(R u121 Z3036 121)⟩,⟨⟨Z460,Z4003,Z460,Z460⟩,(R u91 Z1370 91),Z2347,(R (R Z3316 u96 96) u120 120)⟩,⟨⟨(R Z613 u108 108),Z4124,(R Z613 u108 108),(R Z613 u108 108)⟩,(R u37 (R u1 Z1677 1) 37),Z2469,Z3568⟩,⟨Z927,(R u101 Z1898 101),(R u37 (R u21 Z2719 21) 37),Z3780⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3941,(R Z163 u36 36),(R Z163 u36 36)⟩,(R u85 Z1168 85),(R (R Z2166 u108 108) u122 122),(R u57 Z3117 57)⟩,⟨⟨Z489,Z4024,Z489,Z489⟩,(R u91 Z1428 91),Z2370,Z3341⟩,⟨⟨(R u30 Z688 30),Z4142,(R u30 Z688 30),(R u30 Z688 30)⟩,(R u100 Z1754 100),Z2551,Z3632⟩,⟨(R u91 Z971 91),(R u101 Z1938 101),Z2798,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3879,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1039,(R u101 Z1997 101),(R u56 Z2869 56)⟩,⟨⟨Z291,(R Z3967 u79 79),Z291,Z291⟩,(R (R Z1230 u96 96) u120 120),Z2276,Z3211⟩,⟨⟨Z516,Z4049,Z516,Z516⟩,(R u32 (R u30 Z1503 30) 32),Z2394,Z3445⟩,⟨(R (R Z826 u79 79) u96 96),Z1817,(R (R Z2616 u52 52) u59 59),Z3707⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3908,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 (R Z1075 u69 69) 85),Z2052,(R u121 Z2938 121)⟩,⟨⟨(R u1 Z421 1),Z3989,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1296,Z2330,Z3259⟩,⟨⟨(R Z560 u79 79),Z4100,(R Z560 u79 79),(R Z560 u79 79)⟩,(R u32 Z1562 32),(R Z2431 u79 79),Z3514⟩,⟨Z898,(R u37 Z1874 37),Z2677,Z3752⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3927,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1132 21),Z2117,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z469,Z4007,Z469,Z469⟩,(R u91 Z1378 91),Z2354,Z3320⟩,⟨⟨(R Z617 u108 108),Z4128,(R Z617 u108 108),(R Z617 u108 108)⟩,(R u101 (R u65 Z1703 65) 101),Z2481,Z3602⟩,⟨Z931,(R u37 Z1906 37),(R u101 (R u85 Z2745 85) 101),Z3786⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3947,(R u100 Z174 100),(R u100 Z174 100)⟩,Z1182,Z2170,(R u121 Z3138 121)⟩,⟨⟨Z496,Z4028,Z496,Z496⟩,Z1435,Z2374,Z3384⟩,⟨⟨Z710,Z4147,Z710,Z710⟩,Z1763,(R (R Z2565 u52 52) u58 58),Z3642⟩,⟨Z985,Z1957,Z2806,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3840,(R u1 Z10 1),(R u1 Z10 1)⟩,(R (R Z1011 u28 28) u52 52),(R u37 Z1962 37),(R u56 Z2815 56)⟩,⟨⟨Z181,Z3953,Z181,Z181⟩,(R u56 (R u32 Z1191 32) 56),(R (R Z2195 u44 44) u59 59),(R u30 Z3167 30)⟩,⟨⟨Z501,Z4036,Z501,Z501⟩,(R u30 (R u21 Z1449 21) 30),Z2380,Z3417⟩,⟨⟨Z741,Z4153,Z741,Z741⟩,(R Z1788 u36 36),Z2583,Z3661⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3884,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1053 21),Z2011,(R (R u56 (R Z2885 u52 52) 56) u64 64)⟩,⟨⟨(R Z323 u5 5),(R Z3973 u79 79),(R Z323 u5 5),(R Z323 u5 5)⟩,(R u57 Z1245 57),(R u37 Z2287 37),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z530,Z4085,Z530,Z530⟩,(R u32 (R u30 Z1513 30) 32),Z2401,Z3488⟩,⟨(R u21 (R u1 Z842 1) 21),(R u100 Z1851 100),Z2626,Z3715⟩⟩,⟨⟨⟨Z88,Z3913,Z88,Z88⟩,(R u30 (R u21 Z1085 21) 30),(R u57 Z2070 57),(R u121 Z2943 121)⟩,⟨⟨(R u65 Z441 65),Z3996,(R u65 Z441 65),(R u65 Z441 65)⟩,(R (R Z1336 u94 94) u122 122),Z2340,Z3291⟩,⟨⟨(R (R (R Z588 u16 16) u28 28) u44 44),Z4116,(R (R (R Z588 u16 16) u28 28) u44 44),(R (R (R Z588 u16 16) u28 28) u44 44)⟩,(R u91 Z1597 91),(R (R Z2456 u44 44) u64 64),Z3522⟩,⟨Z906,(R u101 Z1889 101),Z2688,Z3761⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3933,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1143 21),(R Z2142 u58 58),(R (R Z3101 u108 108) u122 122)⟩,⟨⟨Z474,Z4014,Z474,Z474⟩,(R u91 Z1390 91),Z2361,Z3326⟩,⟨⟨(R Z642 u5 5),Z4134,(R Z642 u5 5),(R Z642 u5 5)⟩,(R Z1734 u36 36),(R Z2486 u108 108),Z3614⟩,⟨Z943,(R u37 Z1913 37),(R u56 Z2766 56),Z3816⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3868,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R (R Z1015 u28 28) u52 52),(R u37 Z1974 37),Z2849⟩,⟨⟨(R u100 Z185 100),(R Z3958 u60 60),(R u100 Z185 100),(R u100 Z185 100)⟩,(R u56 (R u32 Z1197 32) 56),Z2211,Z3187⟩,⟨⟨Z505,Z4041,Z505,Z505⟩,(R u21 Z1458 21),Z2386,Z3432⟩,⟨⟨(R Z747 u16 16),Z4159,(R Z747 u16 16),(R Z747 u16 16)⟩,(R u100 Z1799 100),(R Z2591 u122 122),Z3668⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3896,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1061 85),(R u56 Z2031 56),(R u57 Z2926 57)⟩,⟨⟨Z402,(R (R Z3978 u60 60) u79 79),Z402,Z402⟩,(R u121 Z1271 121),(R u101 Z2310 101),Z3241⟩,⟨⟨(R u91 Z541 91),Z4089,(R u91 Z541 91),(R u91 Z541 91)⟩,(R u30 Z1518 30),Z2411,Z3501⟩,⟨(R u85 (R u65 Z868 65) 85),(R (R u100 Z1865 100) u108 108),Z2641,Z3721⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3918,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1108 85),(R u121 Z2093 121),(R u121 Z3027 121)⟩,⟨⟨(R u65 Z450 65),Z4000,(R u65 Z450 65),(R u65 Z450 65)⟩,(R (R Z1340 u94 94) u122 122),Z2344,(R (R Z3312 u96 96) u120 120)⟩,⟨⟨Z592,(R Z4121 u60 60),Z592,Z592⟩,Z1659,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3560⟩,⟨Z923,(R u101 Z1894 101),Z2700,Z3775⟩⟩,⟨⟨⟨Z149,Z3938,Z149,Z149⟩,(R u85 Z1157 85),Z2152,(R u57 Z3106 57)⟩,⟨⟨Z484,Z4020,Z484,Z484⟩,(R u91 Z1422 91),Z2367,Z3333⟩,⟨⟨(R (R Z670 u69 69) u79 79),Z4139,(R (R Z670 u69 69) u79 79),(R (R Z670 u69 69) u79 79)⟩,(R u100 Z1751 100),(R u121 Z2516 121),Z3618⟩,⟨(R u91 Z967 91),(R u101 Z1935 101),Z2778,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3876,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1036,(R u101 Z1987 101),(R Z2855 u120 120)⟩,⟨⟨Z284,(R Z3962 u79 79),Z284,Z284⟩,(R u56 (R u32 Z1202 32) 56),(R Z2220 u108 108),(R (R Z3207 u94 94) u122 122)⟩,⟨⟨Z511,Z4045,Z511,Z511⟩,(R u85 Z1493 85),Z2390,Z3437⟩,⟨⟨Z816,(R Z4166 u60 60),Z816,Z816⟩,Z1809,Z2606,Z3689⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3901,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1066 85),Z2046,(R u121 Z2935 121)⟩,⟨⟨Z406,Z3982,Z406,Z406⟩,Z1288,(R u101 Z2320 101),Z3247⟩,⟨⟨(R u91 Z548 91),(R Z4097 u60 60),(R u91 Z548 91),(R u91 Z548 91)⟩,(R u32 Z1556 32),Z2420,Z3509⟩,⟨Z894,(R (R u100 Z1869 100) u108 108),Z2646,Z3746⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3922,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1129,(R u121 Z2106 121),(R u121 Z3037 121)⟩,⟨⟨Z462,Z4004,Z462,Z462⟩,(R u91 Z1372 91),Z2348,Z3317⟩,⟨⟨(R Z614 u108 108),Z4125,(R Z614 u108 108),(R Z614 u108 108)⟩,(R u37 (R u1 Z1678 1) 37),Z2471,Z3569⟩,⟨Z928,(R u101 Z1901 101),(R u37 (R u21 Z2720 21) 37),Z3782⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3942,(R Z164 u36 36),(R Z164 u36 36)⟩,(R u85 Z1169 85),(R (R Z2167 u108 108) u122 122),(R u57 Z3118 57)⟩,⟨⟨Z491,Z4025,Z491,Z491⟩,(R u91 Z1429 91),Z2371,Z3351⟩,⟨⟨(R u30 Z690 30),Z4143,(R u30 Z690 30),(R u30 Z690 30)⟩,Z1755,Z2560,Z3635⟩,⟨Z972,(R u101 Z1939 101),Z2799,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3880,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1040,(R u101 Z1998 101),(R (R u56 (R Z2880 u52 52) 56) u64 64)⟩,⟨⟨(R Z296 u69 69),(R Z3968 u79 79),(R Z296 u69 69),(R Z296 u69 69)⟩,(R (R Z1233 u96 96) u120 120),(R u37 Z2278 37),Z3226⟩,⟨⟨Z517,Z4081,Z517,Z517⟩,(R u32 (R u30 Z1504 30) 32),Z2395,Z3446⟩,⟨(R (R Z827 u79 79) u96 96),(R u100 Z1845 100),(R (R Z2618 u52 52) u59 59),Z3708⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3909,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1076,(R u100 Z2055 100),(R u121 Z2939 121)⟩,⟨⟨Z429,Z3990,Z429,Z429⟩,(R u30 Z1305 30),Z2332,Z3260⟩,⟨⟨Z565,Z4101,Z565,Z565⟩,(R u32 Z1563 32),(R Z2432 u79 79),Z3515⟩,⟨Z899,(R u37 Z1875 37),(R u100 Z2681 100),Z3756⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3929,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1133 21),Z2135,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z470,Z4008,Z470,Z470⟩,(R u91 Z1381 91),Z2355,Z3321⟩,⟨⟨Z619,(R Z4130 u60 60),Z619,Z619⟩,(R u101 (R u65 Z1704 65) 101),(R Z2482 u108 108),Z3604⟩,⟨Z932,(R u37 Z1907 37),(R u101 (R u85 Z2746 85) 101),Z3787⟩⟩,⟨⟨⟨(R u100 Z176 100),Z3948,(R u100 Z176 100),(R u100 Z176 100)⟩,(R u32 Z1187 32),Z2188,(R u121 Z3143 121)⟩,⟨⟨Z497,Z4029,Z497,Z497⟩,Z1436,Z2375,Z3395⟩,⟨⟨Z712,Z4148,Z712,Z712⟩,Z1765,(R (R Z2567 u52 52) u58 58),Z3644⟩,⟨Z989,Z1958,(R u56 Z2811 56),Z3832⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3854,(R u1 Z11 1),(R u1 Z11 1)⟩,(R Z1012 u52 52),(R u37 Z1969 37),Z2823⟩,⟨⟨(R u100 Z182 100),Z3954,(R u100 Z182 100),(R u100 Z182 100)⟩,(R u32 Z1193 32),(R Z2196 u59 59),(R u30 Z3168 30)⟩,⟨⟨Z502,Z4037,Z502,Z502⟩,(R u30 (R u21 Z1452 21) 30),Z2382,Z3424⟩,⟨⟨Z742,(R Z4156 u60 60),Z742,Z742⟩,(R u100 Z1796 100),Z2586,Z3663⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3885,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1057 21),(R u56 Z2019 56),(R u57 Z2923 57)⟩,⟨⟨Z333,(R Z3974 u79 79),Z333,Z333⟩,(R Z1256 u27 27),(R u37 Z2290 37),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R Z533 u27 27),Z4086,(R Z533 u27 27),(R Z533 u27 27)⟩,(R u32 (R u30 Z1514 30) 32),Z2402,Z3491⟩,⟨(R u21 (R u1 Z847 1) 21),(R u100 Z1854 100),Z2630,Z3716⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z3915 u60 60),(R u1 Z89 1),(R u1 Z89 1)⟩,(R u85 Z1103 85),(R u57 Z2074 57),(R u121 Z2944 121)⟩,⟨⟨(R u65 Z443 65),Z3997,(R u65 Z443 65),(R u65 Z443 65)⟩,(R (R Z1337 u94 94) u122 122),Z2341,Z3293⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4117,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,(R (R Z1603 u79 79) u96 96),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3524⟩,⟨Z908,(R u101 Z1890 101),(R u100 Z2689 100),Z3762⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3934,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1144 21),(R (R Z2143 u44 44) u58 58),(R (R Z3102 u108 108) u122 122)⟩,⟨⟨Z475,Z4015,Z475,Z475⟩,(R u91 Z1391 91),Z2362,Z3327⟩,⟨⟨(R Z643 u5 5),Z4135,(R Z643 u5 5),(R Z643 u5 5)⟩,(R Z1735 u36 36),(R Z2487 u108 108),Z3615⟩,⟨Z946,(R u101 Z1932 101),(R u56 Z2767 56),Z3817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3873,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1025,Z1983,Z2850⟩,⟨⟨(R u100 Z186 100),Z3959,(R u100 Z186 100),(R u100 Z186 100)⟩,(R u32 Z1199 32),(R Z2217 u108 108),Z3198⟩,⟨⟨Z506,Z4042,Z506,Z506⟩,(R u85 Z1487 85),Z2387,Z3433⟩,⟨⟨(R Z748 u16 16),Z4160,(R Z748 u16 16),(R Z748 u16 16)⟩,(R u100 Z1800 100),(R Z2592 u122 122),Z3670⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3897 u79 79),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1062 85),(R Z2033 u36 36),(R u57 Z2927 57)⟩,⟨⟨Z403,(R Z3979 u79 79),Z403,Z403⟩,(R u121 (R u91 Z1274 91) 121),(R u101 Z2313 101),Z3242⟩,⟨⟨Z542,Z4090,Z542,Z542⟩,(R u30 Z1519 30),Z2413,Z3505⟩,⟨(R u85 (R u65 Z873 65) 85),(R (R u100 Z1866 100) u108 108),Z2642,Z3722⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z3919 u79 79),(R u1 Z99 1),(R u1 Z99 1)⟩,(R u85 Z1109 85),(R u121 Z2096 121),(R u121 Z3028 121)⟩,⟨⟨Z455,Z4001,Z455,Z455⟩,(R u91 Z1368 91),Z2345,(R (R Z3314 u96 96) u120 120)⟩,⟨⟨Z597,Z4122,Z597,Z597⟩,(R u37 (R u1 Z1666 1) 37),Z2464,Z3563⟩,⟨Z924,(R u101 Z1895 101),(R u37 (R u21 Z2710 21) 37),Z3776⟩⟩,⟨⟨⟨Z155,Z3939,Z155,Z155⟩,(R u85 Z1159 85),Z2161,(R u57 Z3111 57)⟩,⟨⟨Z486,Z4021,Z486,Z486⟩,(R u91 Z1423 91),Z2368,Z3339⟩,⟨⟨Z671,Z4140,Z671,Z671⟩,(R u100 Z1752 100),Z2537,Z3619⟩,⟨Z969,(R u101 Z1936 101),Z2796,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3877,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1037,(R u101 Z1995 101),(R Z2856 u120 120)⟩,⟨⟨Z285,(R Z3963 u79 79),Z285,Z285⟩,Z1214,(R Z2221 u108 108),(R (R Z3209 u94 94) u122 122)⟩,⟨⟨Z512,(R Z4047 u60 60),Z512,Z512⟩,(R Z1496 u94 94),Z2391,Z3439⟩,⟨⟨Z818,Z4167,Z818,Z818⟩,Z1810,Z2613,Z3690⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3905,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1068 85),(R u100 Z2048 100),(R u121 Z2936 121)⟩,⟨⟨(R u1 Z408 1),Z3983,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u30 Z1293 30),Z2325,Z3252⟩,⟨⟨(R u91 Z554 91),(R Z4098 u60 60),(R u91 Z554 91),(R u91 Z554 91)⟩,(R u32 Z1557 32),Z2425,Z3510⟩,⟨Z896,(R (R u100 Z1870 100) u108 108),Z2675,Z3747⟩⟩,⟨⟨⟨Z113,Z3923,Z113,Z113⟩,(R u21 Z1130 21),(R u121 Z2109 121),(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z463,Z4005,Z463,Z463⟩,(R u91 Z1373 91),Z2352,Z3318⟩,⟨⟨(R Z615 u108 108),Z4126,(R Z615 u108 108),(R Z615 u108 108)⟩,(R u101 (R u65 Z1692 65) 101),Z2475,Z3570⟩,⟨Z929,(R u101 (R Z1904 u69 69) 101),(R u101 (R u85 Z2736 85) 101),Z3783⟩⟩,⟨⟨⟨Z172,Z3943,Z172,Z172⟩,(R u85 Z1170 85),(R Z2168 u122 122),(R u121 Z3132 121)⟩,⟨⟨Z492,Z4026,Z492,Z492⟩,(R u91 Z1430 91),Z2372,Z3352⟩,⟨⟨(R u30 Z691 30),(R Z4145 u60 60),(R u30 Z691 30),(R u30 Z691 30)⟩,Z1757,(R (R Z2562 u52 52) u58 58),Z3639⟩,⟨(R u91 Z980 91),(R u101 Z1940 101),(R Z2802 u120 120),Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3881,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1041,(R u101 Z1999 101),(R (R u56 (R Z2881 u52 52) 56) u64 64)⟩,⟨⟨(R Z298 u69 69),(R Z3970 u79 79),(R Z298 u69 69),(R Z298 u69 69)⟩,(R (R Z1234 u96 96) u120 120),(R u37 Z2281 37),Z3231⟩,⟨⟨Z519,Z4082,Z519,Z519⟩,(R u30 Z1507 30),Z2398,Z3460⟩,⟨(R (R Z828 u79 79) u96 96),(R u100 Z1847 100),(R (R Z2619 u52 52) u59 59),Z3710⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3910,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1077 21),(R Z2061 u120 120),(R u121 Z2940 121)⟩,⟨⟨(R u65 Z434 65),Z3991,(R u65 Z434 65),(R u65 Z434 65)⟩,(R (R Z1312 u28 28) u58 58),Z2333,Z3261⟩,⟨⟨Z567,Z4102,Z567,Z567⟩,Z1569,(R Z2433 u79 79),Z3517⟩,⟨Z901,(R u37 Z1879 37),Z2682,Z3758⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3930,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1140 21),(R (R Z2138 u44 44) u58 58),Z3096⟩,⟨⟨Z471,(R Z4011 u60 60),Z471,Z471⟩,(R u91 Z1384 91),Z2356,Z3322⟩,⟨⟨Z621,Z4131,Z621,Z621⟩,Z1712,(R Z2483 u108 108),Z3608⟩,⟨Z933,(R u37 Z1908 37),Z2753,Z3789⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3950,(R u100 Z177 100),(R u100 Z177 100)⟩,Z1188,(R (R Z2191 u44 44) u59 59),(R u121 Z3144 121)⟩,⟨⟨Z498,(R Z4031 u60 60),Z498,Z498⟩,Z1440,Z2376,Z3399⟩,⟨⟨(R Z721 u94 94),Z4149,(R Z721 u94 94),(R Z721 u94 94)⟩,Z1782,Z2574,Z3645⟩,⟨Z990,(R u37 Z1959 37),(R u56 Z2812 56),Z3833⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
