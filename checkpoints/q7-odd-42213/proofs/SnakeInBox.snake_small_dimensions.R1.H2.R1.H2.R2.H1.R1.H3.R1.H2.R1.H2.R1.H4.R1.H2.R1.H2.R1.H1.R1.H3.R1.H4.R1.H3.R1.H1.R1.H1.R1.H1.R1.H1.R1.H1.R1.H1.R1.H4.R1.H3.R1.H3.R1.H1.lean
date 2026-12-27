import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1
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
private def s2751906 : Store4 := (node (node (node (node (node (lf 57349) (lf 11363464594523139899412) (lf 1044961022799544484) (lf 3490145)) (node (lf 7674638256168252850312) (lf 175926021685296) (lf 202317522370640) (lf 138548129792016)) (node (lf 88521223381137) (lf 5436448837) (lf 141304358985967) (lf 11275165736)) (node (lf 1053944579064430754) (lf 136354475966664) (lf 3424565) (lf 16912449643))) (node (node (lf 2483134469) (lf 101716906541208) (lf 9076843046387410583718) (lf 3309933)) (node (lf 46731190509573) (lf 55531042086981) (lf 2056419) (lf 136349643374616)) (node (lf 55528894341157) (lf 7449731143) (lf 3195139) (lf 15033983072)) (node (lf 1433647) (lf 139103053652125) (lf 3473729) (lf 1433647))) (node (node (lf 4765048839) (lf 4094074909) (lf 1007723) (lf 3252619)) (node (lf 204819) (lf 56630687948871) (lf 17249018041) (lf 12080021534)) (node (lf 56628003282983) (lf 44535388905489) (lf 3293461) (lf 126458065109076)) (node (lf 16040452263) (lf 52232641437727) (lf 3490121) (lf 16040452263))) (node (node (lf 79791760605864921497911300) (lf 1135011022429913260) (lf 1067481769849749676) (lf 3473789)) (node (lf 1253401) (lf 1477224663142137864) (lf 1711436586065690684) (lf 14228414548)) (node (lf 1333091880732508196) (lf 186922681647124) (lf 3309863) (lf 15033262176)) (node (lf 97318457409680) (lf 6913040483) (lf 3359063) (lf 97318457409680)))) (node (node (node (lf 1335429) (lf 846777897163571348) (lf 56631493189671) (lf 3342691)) (node (lf 1220629) (lf 21475344432) (lf 202317522141232) (lf 10939990040)) (node (lf 319523) (lf 14027432133) (lf 9445881521099733975230) (lf 109963242962996)) (node (lf 7315267629) (lf 6376087635) (lf 3359031) (lf 139654889193596))) (node (node (lf 10000343173) (lf 8254890043) (lf 136904835915977) (lf 3375473)) (node (lf 83418980732527781374738436) (lf 11953940565911115702276) (lf 1859763) (lf 92369446043676)) (node (lf 88255274414894044026257412) (lf 100949364644900102929432590) (lf 3293443) (lf 116561655005256)) (node (lf 4228243495) (lf 53332690034775) (lf 3178821) (lf 4228243495))) (node (node (lf 13356032135) (lf 8389107741) (lf 1941613) (lf 3449251)) (node (lf 5838725145) (lf 12027736546106405347334) (lf 8389615707) (lf 704542)) (node (lf 6912598055) (lf 5436416017) (lf 3408153) (lf 138552693194836)) (node (lf 26941189333009) (lf 140202833862875) (lf 3244363) (lf 26941189333009))) (node (node (lf 84122371432581) (lf 4228341791) (lf 7449927759) (lf 3383707)) (node (lf 12416458905) (lf 745551) (lf 141304224653501) (lf 15302156388)) (node (lf 101716168335525) (lf 6376054867) (lf 3457321) (lf 139653010145376)) (node (lf 3557187603) (lf 59930162520133) (lf 3490135) (lf 3557187603)))) (node (node (node (lf 1597575) (lf 516147) (lf 1612345298024710182) (lf 3457381)) (node (lf 46732801122323) (lf 1728707) (lf 1007667) (lf 109961363914776)) (node (lf 1466531) (lf 13758931085) (lf 141304359002337) (lf 125356405981236)) (node (lf 11879686309) (lf 14967087323) (lf 3506487) (lf 11879686309))) (node (node (lf 13221601413) (lf 12685107355) (lf 136904835899561) (lf 3482023)) (node (lf 86321931657349) (lf 125908377182341) (lf 17114783975) (lf 10469687324)) (node (lf 125905424130181) (lf 13893165199) (lf 3449251) (lf 126457259802696)) (node (lf 7449600047) (lf 69825498701911) (lf 3211591) (lf 7449600047))) (node (node (lf 40133315338245) (lf 95509714816837451367415836) (lf 8389501005) (lf 3187075)) (node (lf 253971) (lf 1646665) (lf 8255135803) (lf 876574)) (node (lf 127005338443943) (lf 5839167571) (lf 3244315) (lf 15435874390)) (node (lf 26941055115281) (lf 193520556818512) (lf 3211601) (lf 26941055115281))) (node (node (lf 110512261243017) (lf 1040447) (lf 69826438291503) (lf 3506559)) (node (lf 1286173) (lf 1695949) (lf 1139548160517701820) (lf 98967321215016)) (node (lf 8560081976655523119240) (lf 15101239449) (lf 3195179) (lf 136354743648356)) (node (lf 12148170899) (lf 1603340847750594596) (lf 3211615) (lf 12148170899)))) (node (node (node (lf 872488965) (lf 101716973658265) (lf 131407143297191) (lf 3408231)) (node (lf 29138736029701) (lf 55530505183301) (lf 1666398938913718322) (lf 125354526933016)) (node (lf 55528357437477) (lf 5436465223) (lf 141304291852512) (lf 139650057355316)) (node (lf 11611185293) (lf 139103322218709) (lf 3350935) (lf 11611185293))) (node (node (lf 2617319431) (lf 4094124061) (lf 1049465172316979368) (lf 3391859)) (node (lf 117110136316053) (lf 56630151028807) (lf 3080313) (lf 139648446742556)) (node (lf 8412490009117514285188) (lf 5436465225) (lf 3383707) (lf 139651399532616)) (node (lf 11879702671) (lf 69825498701855) (lf 3375433) (lf 11879702671))) (node (node (lf 40134926016521) (lf 103915996946589) (lf 110016824868412175078228012) (lf 3375485)) (node (lf 5838725127) (lf 44535120437257) (lf 16846119099) (lf 17046683678)) (node (lf 1384489) (lf 12470404365078758055954) (lf 3178789) (lf 16912449622)) (node (lf 401449) (lf 193520556818512) (lf 3424597) (lf 401449))) (node (node (lf 97316510998665) (lf 8523341871) (lf 1076488969238724782) (lf 109960827043856)) (node (lf 1279055281468375052) (lf 1794255) (lf 1720444884832075870) (lf 11274993704)) (node (lf 385069) (lf 16711950537) (lf 3326251) (lf 136354877866086)) (node (lf 33538661720085) (lf 130307766132901) (lf 3375457) (lf 33538661720085))))) (node (node (node (node (lf 1161947396767268868) (lf 1387141674136010772) (lf 1062975421309026468) (lf 3514795)) (node (lf 7674638256168252833928) (lf 175926021685296) (lf 202317522370608) (lf 139647641436176)) (node (lf 123705863938201) (lf 7315529805) (lf 141304358953199) (lf 136350717116456)) (node (lf 1417261) (lf 123159531028632) (lf 3473717) (lf 17046683755))) (node (node (lf 2483200005) (lf 1531963) (lf 9076870068535266164902) (lf 3211631)) (node (lf 46732801187861) (lf 46734412128261) (lf 2056403) (lf 138548666662936)) (node (lf 55528894275589) (lf 5302181903) (lf 3227907) (lf 15302418532)) (node (lf 3288719399) (lf 9298167940976811344076) (lf 3506497) (lf 3288719399))) (node (node (lf 11208302727) (lf 8389107765) (lf 1941739) (lf 3375481)) (node (lf 5838675987) (lf 56630151012359) (lf 1153058410315186360) (lf 1597470)) (node (lf 2751782919) (lf 6510223437) (lf 3326229) (lf 14227955796)) (node (lf 16040583343) (lf 69825364418591) (lf 3539273) (lf 16040583343))) (node (node (lf 84122371432583) (lf 1135011022429847708) (lf 1135037413930401964) (lf 3506557)) (node (lf 153933305774088) (lf 13490495625) (lf 208915598884924) (lf 704547)) (node (lf 1333088032240467976) (lf 1531270608053633044) (lf 3375401) (lf 15772418144)) (node (lf 1466419) (lf 13060772241828668530722) (lf 3408215) (lf 1466419)))) (node (node (node (lf 1597573) (lf 828761849185206420) (lf 61029808136231) (lf 3375461)) (node (lf 15944596496403) (lf 21475328048) (lf 202317387923504) (lf 92369177608216)) (node (lf 811043) (lf 15906513101) (lf 9445881518900173848766) (lf 116560312827956)) (node (lf 4094009381) (lf 8255168603) (lf 3408183) (lf 4094009381))) (node (node (lf 11074084997) (lf 8254906427) (lf 136904835915945) (lf 3408241)) (node (lf 86321931657363) (lf 125907840344261) (lf 1126035161941164210) (lf 98966515908636)) (node (lf 99517413531813) (lf 14027448519) (lf 3326211) (lf 13422477384)) (node (lf 3154436111) (lf 69825498701915) (lf 3227973) (lf 3154436111))) (node (node (lf 1122313) (lf 68723570810925) (lf 8389501029) (lf 3473785)) (node (lf 204807) (lf 12027736550504854511622) (lf 8389615675) (lf 15033171998)) (node (lf 6912532487) (lf 6510223377) (lf 3424537) (lf 139652204838996)) (node (lf 3288719377) (lf 140202833862863) (lf 3293515) (lf 3288719377))) (node (node (lf 92919001325701) (lf 8523341883) (lf 7449927727) (lf 3408255)) (node (lf 12416393353) (lf 876623) (lf 1153060609606910172) (lf 1925283)) (node (lf 101716705222823) (lf 6376054855) (lf 3506473) (lf 126459138850916)) (node (lf 483379) (lf 55531981545509) (lf 3539287) (lf 483379)))) (node (node (node (lf 1335443) (lf 417831) (lf 1612349146650951718) (lf 3506533)) (node (lf 15944596496389) (lf 1859779) (lf 811091) (lf 116558433779736)) (node (lf 1859747) (lf 15906611405) (lf 141304358969569) (lf 12080472116)) (node (lf 12685025453) (lf 14832853203) (lf 3522871) (lf 12685025453))) (node (node (lf 13221666949) (lf 16845873339) (lf 128108474212521) (lf 3506545)) (node (lf 99516339658901) (lf 7822338331541218279556) (lf 2039929) (lf 123155772080156)) (node (lf 125906229502117) (lf 16040845519) (lf 3482023) (lf 13422649416)) (node (lf 91277957943850287122137102) (lf 53332690001951) (lf 3227975) (lf 91277957943850287122137102))) (node (node (lf 22541666164741) (lf 103916399665309) (lf 8389500973) (lf 3219847)) (node (lf 5838725139) (lf 44535120453701) (lf 114248139091603012690067514) (lf 1925150)) (node (lf 127004935774343) (lf 6107603027) (lf 3277083) (lf 876630)) (node (lf 3288703017) (lf 193520556818512) (lf 3227987) (lf 3288703017))) (node (node (lf 86321394720901) (lf 4228243487) (lf 110621361574202983892762670) (lf 3539327)) (node (lf 33537051025429) (lf 1679555) (lf 1153060608667254972) (lf 13087604776)) (node (lf 8560118005452542083208) (lf 16711852233) (lf 3244331) (lf 138553766936676)) (node (lf 1482805) (lf 1603336999258325028) (lf 3244383) (lf 1482805)))) (node (node (node (lf 1409359877) (lf 136901614280873) (lf 9076870068535266394310) (lf 3424615)) (node (lf 46730922074117) (lf 55531042054213) (lf 2056439) (lf 126454038577176)) (node (lf 29139809902597) (lf 6376005711) (lf 141304157634784) (lf 13423370312)) (node (lf 15906218149) (lf 139103322218701) (lf 3375425) (lf 15906218149))) (node (node (lf 4764803079) (lf 8389107771) (lf 893035) (lf 3424627)) (node (lf 99516339626117) (lf 56630687899719) (lf 3080313) (lf 286750)) (node (lf 1368103) (lf 6510223439) (lf 3178761) (lf 14227783764)) (node (lf 16040468655) (lf 69825364451415) (lf 3408201) (lf 16040468655))) (node (node (lf 40134926082057) (lf 139100905971885) (lf 139104127590605) (lf 3391869)) (node (lf 712735) (lf 1477224663142154308) (lf 2072701) (lf 11275624488)) (node (lf 26940786663461) (lf 981901281160872082) (lf 3227941) (lf 17046683734)) (node (lf 401425) (lf 23623114832) (lf 3473749) (lf 401425))) (node (node (lf 7674566190327676371080) (lf 8523341855) (lf 7449976913) (lf 116557896908816)) (node (lf 8117288054694580748428) (lf 1925327) (lf 1720444884832075838) (lf 123156577386536)) (node (lf 10994736881380318609442) (lf 15101141145) (lf 3457327) (lf 138553901154406)) (node (lf 1387141674136125476) (lf 130307497435301) (lf 3408225) (lf 1387141674136125476))))) (node (node (node (node (lf 1106053) (lf 103915996881045) (lf 1062977070777794724) (lf 3539297)) (node (lf 172051) (lf 21475344444) (lf 1657385143260282928) (lf 85772107743256)) (node (lf 123705863905425) (lf 7315497029) (lf 9445881521099734106334) (lf 138549740404776)) (node (lf 3288703013) (lf 136353670561944) (lf 3506485) (lf 17047576702))) (node (node (lf 4630683653) (lf 4228358203) (lf 136904835916005) (lf 3285391)) (node (lf 46732801122309) (lf 55531042021381) (lf 2056371) (lf 139648178307096)) (node (lf 88253503491431971867082756) (lf 7449862223) (lf 3252619) (lf 16913031292)) (node (lf 4228259887) (lf 8265136760400524181660) (lf 3522881) (lf 4228259887))) (node (node (lf 13355786375) (lf 4094009373) (lf 1958123) (lf 3408249)) (node (lf 2080579591) (lf 56630687883271) (lf 2056315) (lf 13422362654)) (node (lf 6912548903) (lf 6510223433) (lf 3211543) (lf 15772319828)) (node (lf 1450033) (lf 105784551419033653416149022) (lf 3162443) (lf 1450033))) (node (node (lf 92919001325703) (lf 1564735) (lf 1957999) (lf 3539325)) (node (lf 10805780629) (lf 647245) (lf 1711436586065690684) (lf 1335382)) (node (lf 1333091880732508168) (lf 186922681532436) (lf 3408169) (lf 136354475212896)) (node (lf 434227) (lf 15504023779) (lf 3424599) (lf 434227)))) (node (node (node (lf 1204359) (lf 846776247694688404) (lf 1612349146651181126) (lf 3391845)) (node (lf 46730922074131) (lf 1614019) (lf 1007715) (lf 98966247473176)) (node (lf 1351843) (lf 14832738501) (lf 9408965512754617893054) (lf 12080300084)) (node (lf 7315234853) (lf 6376087579) (lf 3424567) (lf 7315234853))) (node (node (lf 13221568645) (lf 94905178124558541550665754) (lf 128108608430249) (lf 3441009)) (node (lf 99516071190675) (lf 125907571875973) (lf 17114800375) (lf 109961632350236)) (node (lf 99517145063557) (lf 14966972615) (lf 3350935) (lf 123158724870216)) (node (lf 7449468967) (lf 53332690034719) (lf 3293509) (lf 7449468967))) (node (node (lf 40133852209159) (lf 68723570810909) (lf 7315693645) (lf 3506553)) (node (lf 5838675975) (lf 127007486189767) (lf 8523833435) (lf 15301640222)) (node (lf 88859811084653856798556166) (lf 101553310987325458780586000) (lf 3473689) (lf 15033172054)) (node (lf 401455) (lf 123160269373646) (lf 3342667) (lf 401455))) (node (node (lf 110512261111941) (lf 516143) (lf 8523735119) (lf 3441023)) (node (lf 828750302635262088) (lf 876635) (lf 1153060609606910140) (lf 16912769148)) (node (lf 6789194545579406164104) (lf 1540282755446358086) (lf 3522857) (lf 15301697636)) (node (lf 417811) (lf 59930162274341) (lf 3359067) (lf 417811)))) (node (node (node (lf 1597587) (lf 516135) (lf 128108608413863) (lf 3539301)) (node (lf 29139004497941) (lf 1613893) (lf 811059) (lf 10201251864)) (node (lf 1351717) (lf 15906480269) (lf 141304224751841) (lf 136351522422836)) (node (lf 15906250925) (lf 139103322218715) (lf 3391803) (lf 15906250925))) (node (node (lf 13221798021) (lf 1548349) (lf 136904835670185) (lf 3539313)) (node (lf 117108525703317) (lf 1630279) (lf 3080313) (lf 125354795368476)) (node (lf 125906229436549) (lf 1712209) (lf 3514795) (lf 136352864600136)) (node (lf 11879702695) (lf 69825498701903) (lf 3293511) (lf 11879702695))) (node (node (lf 40133852209157) (lf 139100906021045) (lf 68726792429645) (lf 3309947)) (node (lf 712723) (lf 40136939708425) (lf 17114833147) (lf 16643981342)) (node (lf 783718705347707014) (lf 5704933395) (lf 3391773) (lf 1925206)) (node (lf 401453) (lf 23623114846) (lf 3375445) (lf 401453))) (node (node (lf 95118293082253) (lf 8523341871) (lf 140203773452495) (lf 9663922192)) (node (lf 1279055281468424212) (lf 1794253) (lf 2089087) (lf 109962437656616)) (node (lf 8560118009301034123400) (lf 14295834777) (lf 3260715) (lf 139653278580836)) (node (lf 33538661834789) (lf 1603340847750348836) (lf 3318163) (lf 33538661834789)))) (node (node (node (lf 2483101701) (lf 136901614280857) (lf 9076870068535266394278) (lf 3457383)) (node (lf 46732801155093) (lf 46734143692805) (lf 2023651) (lf 10201423896)) (node (lf 55528894308389) (lf 7449747535) (lf 3162371) (lf 14228676692)) (node (lf 15906349229) (lf 139103322218653) (lf 3408193) (lf 15906349229))) (node (node (lf 319495) (lf 68723570860061) (lf 909419) (lf 3506547)) (node (lf 117110136348821) (lf 47833655336967) (lf 3080313) (lf 1335326)) (node (lf 3154452519) (lf 53331750395977) (lf 3211529) (lf 123159530176596)) (node (lf 12819226791) (lf 52232909938719) (lf 3424585) (lf 12819226791))) (node (node (lf 79790579942186610048679940) (lf 139100905971869) (lf 139104127590573) (lf 3416479)) (node (lf 712711) (lf 1477220814650114056) (lf 68727732019261) (lf 1597603)) (node (lf 22542605918217) (lf 1744981) (lf 3309861) (lf 125359358771296)) (node (lf 97318524493969) (lf 15101321437) (lf 3490133) (lf 97318524493969))) (node (node (lf 7674638247921714299016) (lf 12819316910) (lf 7449976881) (lf 9664380944)) (node (lf 8117414157133615890572) (lf 1794243) (lf 1720444884831944766) (lf 125355600674856)) (node (lf 1433773) (lf 16711950489) (lf 3375413) (lf 139653412798566)) (node (lf 1387141674136125460) (lf 1062977070778040516) (lf 3440993) (lf 1387141674136125460))))) (node (node (node (node (lf 1204357) (lf 846777897163571364) (lf 1892455) (lf 3309923)) (node (lf 679955) (lf 175926021685296) (lf 1657385143260282928) (lf 10200793112)) (node (lf 303139) (lf 5167947789) (lf 9445881521099734106302) (lf 139649252048936)) (node (lf 4094042157) (lf 1117015867118911640) (lf 3522869) (lf 139654620758136))) (node (node (lf 4630814725) (lf 4094124083) (lf 128108608659625) (lf 3342703)) (node (lf 83417800140907063963435012) (lf 11953940561512800755716) (lf 1859795) (lf 10469228572)) (node (lf 88255274378863047984037892) (lf 7449731087) (lf 3260675) (lf 17047249022)) (node (lf 7449485359) (lf 1826911) (lf 3547567) (lf 7449485359))) (node (node (lf 11208351879) (lf 8389107757) (lf 2056427) (lf 3424633)) (node (lf 253977) (lf 12027664488512367419398) (lf 8523849851) (lf 14227767326)) (node (lf 56627600613383) (lf 53331750363153) (lf 3277079) (lf 136353669906516)) (node (lf 3288719401) (lf 105785658228184424664121374) (lf 3195211) (lf 3288719401))) (node (node (lf 110512261111943) (lf 516155) (lf 8523735143) (lf 3359103)) (node (lf 10268876937) (lf 745549) (lf 208915598770236) (lf 15033720928)) (node (lf 1333091880732491784) (lf 990909030104334484) (lf 3424553) (lf 138553498501216)) (node (lf 3959857203) (lf 1876069) (lf 3473751) (lf 3959857203)))) (node (node (node (lf 1335431) (lf 846777897163456660) (lf 1612349146651181094) (lf 3424613)) (node (lf 46731190509587) (lf 1630403) (lf 1007699) (lf 13087473688)) (node (lf 1368227) (lf 15906480325) (lf 141304359002361) (lf 123157382692916)) (node (lf 7315365933) (lf 12765696389844703002650) (lf 3473719) (lf 7315365933))) (node (node (lf 11074117765) (lf 12819341499) (lf 136904835899593) (lf 3457393)) (node (lf 99516339626131) (lf 125908377247941) (lf 16712130791) (lf 116558702215196)) (node (lf 125906229469349) (lf 16040714439) (lf 3416479) (lf 125357748158536)) (node (lf 4228243471) (lf 53332690001999) (lf 3342661) (lf 4228243471))) (node (node (lf 40134925950983) (lf 68723570745373) (lf 7315693613) (lf 3539321)) (node (lf 712729) (lf 927851487757353094) (lf 8523833403) (lf 15435874334)) (node (lf 96218610196615) (lf 1008921229322191048) (lf 3522841) (lf 15301640278)) (node (lf 3288703017) (lf 1843297) (lf 3359055) (lf 3288703017))) (node (node (lf 92919001391241) (lf 516127) (lf 8523735087) (lf 3473791)) (node (lf 10404369013426501148690) (lf 1486246157188972620) (lf 1153060609606779068) (lf 17046986878)) (node (lf 8560118009301034123428) (lf 16711950549) (lf 3162411) (lf 15772450916)) (node (lf 12550840499) (lf 1603340847750594628) (lf 3490139) (lf 12550840499)))) (node (node (node (lf 873787397950718084) (lf 170428463464486) (lf 127008828350631) (lf 3359079)) (node (lf 46731190542357) (lf 46734412161093) (lf 679987) (lf 123155503644696)) (node (lf 29140078370853) (lf 1695823) (lf 141304291885280) (lf 138550545711156)) (node (lf 12684992677) (lf 139103053766813) (lf 3277117) (lf 12684992677))) (node (node (lf 73735) (lf 4094124085) (lf 1117020816129425608) (lf 3359091)) (node (lf 99516071190661) (lf 47834058006599) (lf 3080313) (lf 126454307012636)) (node (lf 6641602578041397330052) (lf 53331750412361) (lf 3547567) (lf 138551887888456)) (node (lf 12819243183) (lf 53332689936415) (lf 3342663) (lf 12819243183))) (node (node (lf 40134925950981) (lf 139100906021021) (lf 68726792429613) (lf 3342715)) (node (lf 253959) (lf 44535120453641) (lf 16980599003) (lf 16912449566)) (node (lf 1035923583015338118) (lf 6107619411) (lf 3522845) (lf 16643981398)) (node (lf 3288670225) (lf 193520556818512) (lf 3391829) (lf 3288670225))) (node (node (lf 918828892453707908) (lf 8523341855) (lf 140203773452463) (lf 92368640737296)) (node (lf 1279055281468424204) (lf 1695939) (lf 69826438225983) (lf 116559507521576)) (node (lf 8560118009301034107016) (lf 16711852185) (lf 3309867) (lf 15435915366)) (node (lf 33538661834773) (lf 130307766132933) (lf 3342687) (lf 33538661834773)))) (node (node (node (lf 4630585349) (lf 136901614182553) (lf 8781695141208057757862) (lf 3539303)) (node (lf 29139004465157) (lf 55530236715013) (lf 2023603) (lf 15771828248)) (node (lf 55528088969221) (lf 6375989319) (lf 3187075) (lf 1597526)) (node (lf 15906218125) (lf 139103053717661) (lf 3440961) (lf 15906218125))) (node (node (lf 581639) (lf 4094074925) (lf 876643) (lf 3539315)) (node (lf 2080579603) (lf 56629748359175) (lf 17249018089) (lf 11274616862)) (node (lf 25841275035655) (lf 5436448841) (lf 3178773) (lf 125358553464916)) (node (lf 11745419407) (lf 69825364418639) (lf 3457353) (lf 11745419407))) (node (node (lf 79791760533807327459983364) (lf 139100905906333) (lf 130307497500845) (lf 3441021)) (node (lf 10256777031044749737990) (lf 1477224663142154248) (lf 208915598884972) (lf 13423108168)) (node (lf 26940786647049) (lf 186922681647172) (lf 3211559) (lf 126458870415456)) (node (lf 97318457409704) (lf 1859683) (lf 3539285) (lf 97318457409704))) (node (node (lf 7674638256168252850316) (lf 4228358193) (lf 7315529777) (lf 123154966773776)) (node (lf 6375858207) (lf 1053962173398220994) (lf 1720444884026638398) (lf 126455112319016)) (node (lf 1532079) (lf 16711753881) (lf 3391797) (lf 16643981419)) (node (lf 1387137825643986964) (lf 1062977070778040484) (lf 3473761) (lf 1387137825643986964))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa12269c44109a5 0xaec1b6478b84de 0xb041d7836c8f1b 0x1e4626384fc8f1f) (w 0x123c1af427b84f6 0x197c2ed879389be 0x183c30885310a66 0x14ce225829b07ea)) (q (w 0x18323cac48f09f9 0x2740fe47978cba 0x17823cdc1e50f33 0x19a42c4479d8cd2) (w 0x1e8632e865a8f3f 0x1e9626f87a38bf6 0x5ec13c813d042d 0x14942ac8573024e))) (q (q (w 0xc28e85230a3e 0x127c254841c8f4f 0x1eae23384fa8f53 0xd823d6c4d509d5) (w 0x2dc00b47af86a2 0x19a433347b1815a 0x18aa3dac6590f67 0x120426f87b78f42)) (q (w 0x1eee28787ac8f73 0x1ca23dec3e10819 0x1d1a3dfc37706fe 0x1efe3df873506ea) (w 0x1a8434883730d25 0xdf439647c18f7e 0xdec39a47c386fe 0x1a5a3e2c7c30eca)))) (q (q (q (w 0x1a843e3c69106f2 0x19742aa47c58f8a 0x19a432145558bf6 0x17523e4c4b90cce) (w 0x16723e5c5e10cd2 0x194c2e347cd8cba 0x1f4626a84ee8f9f 0x199c3e9c6690bf1)) (q (w 0x12623ebc3d90fab 0x1c0a31bc5390c6e 0x1602381c219043a 0xdec39547d98c92) (w 0x18c42f347db8e9a 0x124c1f945e78c3a 0x1f7e32e85d68fbb 0x191c25c47e18bf6))) (q (q (w 0x1f4c2f047e38a62 0x18023f2c3d30fa7 0x1fa62d187e78c06 0x1fb614387eb87b2) (w 0xa043f7c7cd0afd 0x1fce3f383d68fe3 0x17623fac5fb07ad 0x123c27c47f78c92)) (q (w 0x1f841e947f986da 0x1b141bd86ca87a7 0x1bc410f87148ff7 0x135427646f18e06) (w 0x1c5613884fc8e07 0x1f423fec6690b35 0x1e7c2cd47ff8a22 0x200e14482171003))))) (q (q (q (q (w 0x1aba402c12b0301 0x822403c6ab0172 0x6ac10b4809893e 0x7940ff41ab835e) (w 0x202e3348628835f 0x1294276480d8c2e 0x12e429a864c901f 0x17d42e548118c02)) (q (w 0x204e0bd82ef0aee 0x1fe240ac1f10411 0x15e2191c323064e 0x1912193c17b0a5a) (w 0x6bc25c857f0cba 0x1fe63ca836c8af3 0x13ba40bc49507e5 0x864386481984ba))) (q (q (w 0x2d4385481b8df2 0xa22403c8070166 0x19742bf481d8fd2 0x17743018584903f) (w 0xd8c411c1ff1043 0x1d5a413c1e5104b 0x20ae395882986fe 0x20b630886310bb5)) (q (w 0xf6a417c3f306c6 0x1ff433348318fc2 0x20ce3f7828a8ffb 0x177241ac83106c9) (w 0x143c26148378c06 0x86c2614839895a 0x20f608186ca9077 0x20fe086810f02e5)))) (q (q (q (w 0x191a420c44909e5 0x21162cf88438c92 0x21261448847896e 0x185a425c7df0c89) (w 0x133427e484d8cd2 0x214624b8362909f 0x1ffa2bbc57702f5 0x202c33348538732)) (q (w 0x5d242ac4fb1017 0x206242bc42d02a6 0x212c25a4859873a 0x1af4361801690b7) (w 0x2176166872a8d87 0x197a400c8010509 0x20cc101485f8c92 0x139a419c11d03b2))) (q (q (w 0x143428b48618896 0x21960ec828a90c7 0x1d6c13881d91005 0x9c410b48038a1e) (w 0x2c4055801690cf 0x2c640082168157 0x1f3432d480184e2 0x1592435c28510d3)) (q (w 0x7ec0b0857f0cba 0xa2a436c11d03b2 0x19242cf486f83b6 0x9bc36348718ace) (w 0x21d6187846290e7 0x1fe243bc5370cc9 0x14c429a866d0bd2 0xec410b858d0b22)))))) (q (q (q (q (q (w 0x19242f247f984e2 0xdb443cc66d0bcb 0x124424b871510f7 0xa2a3fcc3b10ff2) (w 0x9dc144487d8482 0x16f632485bc90ff 0x21dc27048818bfa 0x135428248778b26)) (q (w 0x19b4324858c9107 0x221606d86868b1b 0x15cc443c6410a45 0x66c23148898006) (w 0x5da445c3fd0802 0x223623181950336 0x1fe2447c25b0301 0x159a448c13b056a))) (q (q (w 0x58431685678c92 0x100422481150916 0x954447489387fa 0xc44385c8911f) (w 0x1e941e8488785de 0x14bc32d84e28f4b 0x225e3d184e2912b 0x2014105489987b6)) (q (w 0x226e4428694900b 0x172244ec1e503f5 0xec41b6489f8c82 0x175c32e85ba9143) (w 0x22962cd82889147 0xa22453c45b07f9 0x116c1ff48a984e2 0x22b624a82169157)))) (q (q (q (w 0xd7a457c1e5042d 0x602458c52f0bae 0x14aa12bc25704be 0x65443a425f8a5a) (w 0x4bc1ff81770802 0x124c1f7452b8436 0x175c306835f0a5b 0xa541fe48758a5e)) (q (w 0x180c2f448b386be 0x16461b685910bd3 0xdb245ac5f907a9 0x22d445bc5390bc2) (w 0x205245dc3511173 0x4740b04815815e 0x178429c88b4917b 0x22d608e85328bc3))) (q (q (w 0x22ba45fc4c709bd 0xe9c45c48c184e2 0x231605183609187 0xa12463c7a307b5) (w 0xdb2464c3d50fd2 0x21ac27148cb86a2 0x23363f7828490d7 0x162445748cf83fa)) (q (w 0xd141ed45398a72 0x234e44b83d491a3 0x90c14285390b35 0x23560ec82888a73) (w 0x235e0da816b02a9 0x5920b5c16b03bd 0x170429a856b03b2 0x138246cc34505be))))) (q (q (q (q (w 0x180c2e048db88a6 0xb7c2b5c56b0b83 0x11f427048dd82ca 0x153e29b854e91bf) (w 0xd7a470c34b07b1 0x25c35548e38536 0x17ec19a83da8d57 0x239e3fb865e91cb)) (q (w 0x112414a84df06ca 0xd82474c3ff0802 0x1774475c4e3091e 0x161429885350cbe) (w 0x90c3cd85358b02 0x148c0014581813a 0x17641b045238a4a 0x7f432f84970a62))) (q (q (w 0x2282292c53509c6 0x1e6e1a883610f96 0x197c3e5c44b09bd 0xfba298c5d90a62) (w 0xd7c24985d98896 0x183629785d70c1a 0x17861d885e11141 0x1cba476c3b11175)) (q (w 0x33c3ad48ef8896 0x1c2414d871091e3 0x23d60e2828891e7 0x164a2b6c5370ad9) (w 0x7c400b45938a6e 0x23e60a8818091ef 0x23ee26d83cf0a2d 0x161a47ec34505bd)))) (q (q (q (w 0x22240bd45878a6e 0xb418782b29113 0x4bc29583ff0802 0x240644083da91ff) (w 0x454481c2950801 0x14d629a81fc920b 0x15cc0bd49078922 0x137c47383608ae7)) (q (w 0xd8424784de9213 0x24362ea86591217 0xbba487c48d07dd 0x94c0c045c98b92) (w 0x4b447b425384b2 0x139a47bc20f0412 0x8cc402486990d2 0x138a119c447094a))) (q (q (w 0x175c32d835f091e 0x18c431744478a5e 0x122c402c5ff0c5f 0x240447e491187b6) (w 0xf6c44082da9227 0xb6a440c3450536 0x143c3ba49158536 0x22043b949178ee6)) (q (w 0x246e252820c9233 0xffa48ec0c70dad 0x1e5c2dd491f88be 0x248e0ec88bc9243) (w 0x169424585370c69 0x24960cb82088a6f 0x16fa493c09d03fd 0x27435545bf8c62))))))) (q (q (q (q (q (q (w 0x24a645183628d57 0x24ae1a2834b0cf1 0xd8a496c45d07fd 0x1b12497c401052a) (w 0x124427e4931818e 0x1474001493390ce 0x175c1b0451d8a3e 0x1674145451f8a5e)) (q (w 0x24de067889a926b 0x153449cc6310ad1 0x24ee1d986c08a9b 0x22ca461c8c30a19) (w 0x138c3a78449091e 0x196c2eb886109ce 0x152e324854a9167 0x1c6249ec2770d91))) (q (q (w 0x31c364493f8ff2 0x250e26a85069283 0x226c4a2c0cf1281 0x235e08788d6928f) (w 0x175a4a4c3511141 0x15407147cd8f9a 0x1afa4a6c0991297 0xd14395494f8192)) (q (w 0x86c44788f692a3 0x5524a9c10f02a2 0x12944314955821e 0x255e261820910c7) (w 0x21ae263827110d5 0x137a439c8730511 0x13824acc52f0cb6 0x264071495b8486)))) (q (q (q (w 0x257608e81628133 0x257e0fe849109c5 0x14be297857f0cb6 0xd1442e457f8bf6) (w 0x198c2c2895e90bb 0x25861bb894692bf 0xa244b1c7e907b5 0x1c643fc870c92cb)) (q (w 0x8744b3c7170a1e 0x25a64a382b50276 0x259e15a813b12cd 0x1fe44b5c0db0db1) (w 0x200c0f1820a92db 0x1f40808077005e 0x12c02c867d0102 0x25b441586f911b2))) (q (q (w 0x5f40da850f0966 0xad409d895312aa 0xcc419582f105f6 0x43c3d8837f059e) (w 0x200e14789470092 0x1a044a9c1010101 0x255c025805904c6 0x5fc0da81bd11b2)) (q (w 0x4ec0aa870502fa 0x1a0608787b1079e 0x12bc34088ff1231 0x1054024828f056a) (w 0x1d244a38419082e 0xcc44b388030e6e 0xb3c17d832d0656 0x124147896906fe))))) (q (q (q (q (w 0x24fa340c961128e 0x1c5c386832d1106 0x130c1bf821d059e 0xad4257813b0d02) (w 0x106420a8049051e 0x184c1fa4681928e 0x1a403d47058c06 0x200e02c88d880d3)) (q (w 0x246637c882b0cfa 0x15a4318858f1181 0x19a42b145699246 0x1be24b3c589127f) (w 0x1bc04049698ff2 0xa240e281db0cfa 0x1ac4080867c92db 0x2004144824103b6))) (q (q (w 0x1624334859b12da 0x22440f282711182 0xa3c16783310656 0x1a044a3813b0092) (w 0x224c01882b28b13 0x15a433e874f00fa 0x23641bb804b00b2 0x7643fc872b10ba)) (q (w 0xcac178828f056a 0x5544b481b50662 0xad4087813b0b12 0x1a044a38417082a) (w 0x166024828f059e 0x143c03ec96b0eb5 0x20440186828ad3 0x1ce407480eb0e0e)))) (q (q (q (w 0x130c441821f11ae 0xcac19880590ad2 0x12bc09d82cf065a 0x1054024828f056a) (w 0x251c1bf89470832 0x15a606d86d680b3 0x16602c85898eb2 0x1a061a888311189)) (q (w 0x14d612680a30a69 0x7ea341c26f115d 0x13f2400c243119a 0x934469483184ee) (w 0x224e1bf82ce90bb 0x2c2466c8fb00b1 0x2c612181e504de 0x28c2ee860312bd))) (q (q (w 0xecc45c48d7918a 0x1a0a47dc2b506a2 0x90c459865d0b16 0x105c20a813b11f6) (w 0x1f3c2f848fb80b2 0xd1441547cf85de 0x1a24afc4b307b6 0x17ec4af406980e6)) (q (w 0x1ce12188b30cba 0x3ec0c9823104c1 0x3b203fc07f01fa 0x1e60da807902d6) (w 0x1bc36688b50d7d 0x118c1fe80790102 0x1a4159807f00ea 0x7cc26d810f0156)))))) (q (q (q (q (q (w 0x5a034c2d106ba 0xdfc4a3407980d6 0x1a9c1a2868080ff 0x235a055c1010d8a) (w 0x1b1207dc24306a2 0xbec024828f00d2 0x1a9c198832b05e2 0xbe41d180ab01f6)) (q (w 0xa3c03f82cf05e2 0xd7426d83cf0092 0x105c4a388fb00e6 0xa2a034c059082a) (w 0xf6c30086030b46 0xf6c1a5867480ff 0x76c33a40ab8c02 0xe9c2868265050e))) (q (q (w 0x198c27184c51172 0x1a405586030b46 0xd4420c82b50486 0x16446688fb00e6) (w 0x12bc20a8417128e 0x1ce1bb86c680d3 0x4ec0588069128e 0x76435f406980b2)) (q (w 0x2c61a286c48157 0x1f2a0b5c93b1175 0xad40b542318cc6 0x1c344a383770e16) (w 0x7c403c406980d2 0x254a03cc20b02ee 0x200c46c867b0096 0x6d40a882630dee)))) (q (q (q (w 0x5ae09d817d02fe 0x23fc33188610e7d 0xf6c30081550c06 0x5ac11a8417068a) (w 0x136c19583310e52 0xb3c17d82b500b2 0x1a4024828f06fe 0x10544a38377021e)) (q (w 0x5540de895682d7 0x218a0bfc10f11ee 0x14cc3a7426189b6 0x2c41ed43319056) (w 0x17ec19888cb0766 0x138c32d865d0bc6 0xd6c2558135098a 0xdfc1bb84b3002e))) (q (q (w 0x2c63d8820b022a 0x1c159888b0271 0x544130820b0162 0x105c15a817d037a) (w 0x5ac11a82f906ee 0xbec178832d02fe 0x43c3d8837f059e 0x136c2608069128e)) (q (w 0x12420a8419079e 0x1e02c84af051e 0x6040cb819300f1 0x8cc28b850d045e) (w 0xcb40bf800702aa 0x1ec41bf82cf05f6 0x12bc08784c100d2 0x106420a8049051e))))) (q (q (q (q (w 0x16426d8947079e 0x55410f84c2800f 0x124257810f00b3 0x1a60038947082a) (w 0xec403cc4c70e29 0xddc448873a8163 0x142c196889282d7 0x5ac3a5417d851e)) (q (w 0x23b448c416b86ee 0x12cc07480eb0102 0xdfc167832b0986 0x4ec14782b5095e) (w 0x6f40be816b037e 0x1a40da81510092 0x105420c8947000e 0x6f40be807d095e))) (q (q (w 0x12bc4a3800700d2 0x1da2003c4190092 0x6f402c406986fa 0x124087806902fa) (w 0x1a6067874c80b3 0xb3c1bc80818d2e 0x5540de850b065a 0x3a6024828f021e)) (q (w 0x3ae34c80cf0e9d 0x1a341218877115d 0x14e43864155819e 0x5ae225815582aa) (w 0x3ac1ff844902a9 0xcb4285826502d6 0xa3c0408379059e 0x3ac48e86a281d7)))) (q (q (q (w 0x12409d84c509aa 0x5563e6828881d7 0xde4167416b86c6 0x5a40758505065a) (w 0x105c00380e91076 0xa3c20c84af082a 0x130c00380810092 0x1a92040c415095e)) (q (w 0x1c02c808111e2 0x16625784150832 0x23c4040c37d0d49 0xd7a074c0070ed2) (w 0x3ae14d84e711ce 0x1b2a0b4c56d02c1 0x33c3e2417d8192 0x65e06d86ca82ff))) (q (q (w 0x3a428981bf8e9a 0x182a02cc00700b2 0xf0c41840e98cd2 0x7fc24a83f08467) (w 0xbee02d816484c3 0x81a195c8550905 0x65427684a50322 0xcc623384f8865b)) (q (w 0x1222074c0e90ccd 0x192433643a39016 0x10941f28420882b 0x217c3074417895e) (w 0x130632e86188833 0x1042285c115041d 0x1924316450d8926 0x122229cc61b0906)))))))) (q (q (q (q (q (q (q (w 0x14e420746018c52 0x9ee1e1827a8a73 0xfba307c6490c1d 0x105430d465b905a) (w 0x1876318861c882b 0x185a260c4c10bad 0x112c27045d7927e 0x177638285dc8c2f)) (q (w 0x83a308c6310c21 0x129410446678166 0x191e42f86468cf7 0x131c382c4b509c6) (w 0x1ec63e487908e17 0xa6014802b041d 0xd82015c0890a15 0x1d423e6c4b51096))) (q (q (w 0x1082401c74106a2 0x12a41034045808a 0x20c6254820a905b 0x13fa12fc25f0005) (w 0xf8420747fd8ffa 0x2156492820a9097 0x142a42fc92905b9 0x169c2d2450b846a)) (q (w 0x218e33982870b4b 0xaec43bc3e10821 0x224e26384e29123 0xd7a30dc6490c35) (w 0x9dc42445dd8bba 0x1cdc12486ac9167 0xbbc44f85aa916b 0x1694144489f854e)))) (q (q (q (w 0x233606d86ce9177 0x236639b829b0ee5 0x43401781990271 0x4e62228478805f) (w 0xd6a0ccc28f059d 0xa34159428f8522 0x55e08781568523 0x118a159c44308c1)) (q (w 0x43409b42cf8886 0xd6e21d8458826f 0x492084c1090299 0x10f42394125820e) (w 0xf8e21f83e2829b 0x4a2093c107024d 0x19c42b4129820e 0x96e12d832c88b3))) (q (q (w 0xc8a196c4431119 0x41c3d34323877e 0x110e2948002820f 0xa230c5210005) (w 0x15bc0bd40038a4e 0x11ce2b8817a88c7 0x6ca0bdc57502f5 0x165411641b38af6)) (q (w 0x11e62e282ee845b 0xbba290c5c705dd 0x173417745278b96 0xca62e7832885df) (w 0xe3a1acc5d306b1 0x17bc1c745298bda 0x15be30483e2871f 0x12621f1c60707c5))))) (q (q (q (q (w 0x18ec24c45718c72 0x15ee31f84988aeb 0x134a24cc63d0931 0x195426945958cae) (w 0xca6334832889a7 0x8b2294c6690a51 0x19742b8422d8cba 0x6ce31881b28ae3)) (q (w 0xe3a2bac6490ae9 0x169c2ab438f8c06 0x118e32884628aaf 0x118223cc65108f1) (w 0x194c23944618ca6 0x1486329852088e7 0x16aa2adc6410ab5 0x19042d945a78c82))) (q (q (w 0xd6632083588b57 0x5ea001c6250005 0x17d42a0417b8c4a 0x16b62fa85ac8a83) (w 0x110a2d9c5f50b69 0x17d429344438bea 0x150e2cc85428a4f 0x5a17bc2f7002d)) (q (w 0xa4c00b428d851a 0xbce17980168527 0x5a17ec2fd002d 0x1c8c00b45998de6) (w 0x171638d80168b6b 0x5a2e3c71d002d 0x1c9c00b45cb8e4a 0x173e38f80168b9b)))) (q (q (q (w 0x5a2e9c68f002d 0x5417f40178e42 0x17b636e82fe802b 0xbfa005c00b05fd) (w 0x1bac2f640118022 0xa4e089829285ff 0xf8a2b7c10b0add 0x1b6c2cc410b8216)) (q (w 0x166637485b487c7 0x171a2dac6df0b89 0x1bb42e545c58dc2 0x172e37785cc8b8f) (w 0x174a2e6c6e50b9d 0x1b9c00b45cf8d12 0x14ae218852a802f 0xa2a130c11d04c1))) (q (q (w 0x205c0fd45d3908e 0x79c44445ed823a 0x7f408d85ef83d2 0x1e5c2f645f58406) (w 0x67427745ed903e 0x7c410546038566 0x21141424607825e 0x9f2312c4b90c13)) (q (w 0x135444185090386 0x18c60ed884884fb 0x13aa31cc8470f15 0x9bc36246038c06) (w 0x18f612486388c77 0x1c5231fc0c70da9 0x21a41454641899e 0x19462d288a88c93)))))) (q (q (q (q (q (w 0x1e841f8848d09bd 0xd4c44346538f2e 0x25c1b2465586aa 0x19761a282e08caf) (w 0x19a627387a311a1 0x59a347c90105c1 0x4541f946dd8ada 0xd7c0448493041e)) (q (w 0x1b7e3ef879706ca 0x207c3ef885103f9 0x149648385248dc3 0x5060a081471111) (w 0x120a373c4d50a11 0x76443946eb88ca 0x1bce06085228ddf 0x12f432785a50ddd))) (q (q (w 0x1c6e1d5884e8ddf 0x1c7619d834305dd 0xf5238fc1451095 0x8540b24721875a) (w 0x10ec21e84828e47 0x47c22688868e4b 0x149c310835a8e4f 0x1c6c3ea83d486b7)) (q (w 0xc4c15946218756 0x205e13786d48f4f 0x2592422c7e707b5 0x5ec2cb4817902e) (w 0xc4403b417b84a2 0xf840a2841084a3 0x211e13786c88b2f 0x2114319484f8512)))) (q (q (q (w 0xc4e18984ee908b 0x21fa42bc60507b5 0xee41ec86050b4a 0x22e045844290d3) (w 0x21ce1f084670819 0x85a43fc5a50515 0x442e548878922 0xf6a2e5c7850016)) (q (w 0x10f4240488d8686 0x32c37948f78876 0x110427087808de7 0x112c32948fb8876) (w 0x240622084de91ff 0x13ea483c4cb09c5 0x221c48cc1a5034e 0xfc248ec1a50346))) (q (q (w 0x7044474925887e 0x2402222c10f088a 0x61c27349018876 0x115415088749277) (w 0x241e11d8906927f 0x212a4a3c03f0821 0x38a0d3c1a70346 0x192a029c0530136)) (q (w 0x12ec1f889538c22 0xc94206495787c2 0xf44a3495f863e 0x25962a7864e928f) (w 0x13ba4b4c3e107dd 0x13e24b6c20d094a 0x13e24b7c441087a 0x25c61da83d9063a))))) (q (q (q (q (w 0x1382492c43b1249 0x9a4142490f921e 0x21c1b049738476 0x540088598810f) (w 0x62449d49758016 0x38c2a681669277 0x25de1f684e68a9b 0xfba4bcc2730511)) (q (w 0x13ea4bdc43b087e 0x54361497d899e 0xc04181879292ff 0x260e12388889303) (w 0x73e0e381cf0aed 0x5400580110b99 0x1ecc27e49858eaa 0x21c40b249878b36))) (q (q (w 0x169414248718512 0x261e4c382849313 0xa221a9c35306bd 0x10641f747fd8ffa) (w 0x115418084df0833 0x263613c85769317 0x149a4c7c5930c3d 0x172a1d5c3b50756)) (q (w 0x24ca2e5c785002a 0x119427f47858f66 0x26463cb897a9267 0x21d2381c50f0e05) (w 0x111a4c9c7030892 0xfba4cac6df046a 0x20141eb49978f2e 0x266626484de87af)))) (q (q (q (w 0x192612384530c91 0x108420d81c112a9 0x266e3f0836092ab 0x70c09c499d87aa) (w 0xc4e18987028273 0x13e24cfc2b30e05 0x13e24d0c3d50faa 0x9dc3fe49a3898e)) (q (w 0xc7c1ec49a58772 0x25e24d3c33705b6 0x20441ea41cb8396 0x204640883da92f3) (w 0x26a614c845507dd 0xd7a4afc95f07b1 0x85a4d5c613106e 0x15ca4d6c26d0292))) (q (q (w 0xc6420649af8de6 0x257e4af89b1863a 0x26ce09d81c502e9 0x4924dac3b707b1) (w 0x191425c49b7831a 0x26ee24787049373 0x13d420d80590839 0x1f9c3264059895a)) (q (w 0x26fe1a383d8937b 0x8224e0c2710509 0x15c433549c38166 0x112c263832a938b) (w 0x271e1a887cc8657 0x13fa4e4c28f0955 0xa6c16e49cb8ce2 0x10e0218044939b))))))) (q (q (q (q (q (q (w 0x90c225841909cd 0x12d44de83d8808b 0x273e263885c8833 0x2314126848f11a5) (w 0x27461ea85fb0fbe 0x244220cc3450831 0x10324e9c1db0696 0x13fa4eac4690572)) (q (w 0x211424449d788ce 0x27664188400908b 0x276e28e85a9054d 0x104a463c8c709cd) (w 0x14343c649dd901a 0x277e25784c28a1b 0x10722eec29b0bb9 0x272a003c41b000e))) (q (q (w 0x272e3c684670bd2 0x12d24f0c3b307b1 0xf941fe49e38c86 0xa6c32b49e5884a) (w 0x10941f280068caf 0x109426149e7895e 0x33412f49e9895e 0xca24f5c2ef0186)) (q (w 0x1e7423682b70646 0x179c20643238f66 0x17661f085d88653 0x1b9a2f3c80b0901) (w 0xa6c41749ed895a 0x16e416f49ef87c2 0x27c620a84fa8b73 0xd924f9c65b06c5)))) (q (q (q (w 0xf841f849f58536 0x19a6228866893ef 0x24ee123893b0515 0x27e626387c909f5) (w 0x190a4fdc9530969 0x12aa4fec4b90f3e 0x7940fe49ff87ca 0x98e0ce82629403)) (q (w 0x13ea501c26f0511 0x279a46fc28311be 0xec41ea4a0588ca 0x282641081fc940f) (w 0xfba4f1c63713c5 0x106a4a9c4b712a6 0x282e2588475059a 0x283610c812f041d))) (q (q (w 0x18c2507c2430509 0x22c4322463184de 0x28c0fe4a118972 0x28560cd81369427) (w 0x18521fdc3fb06cd 0x145442c4a1782d2 0x286e10e82089433 0xfca4f6c50f13d9)) (q (w 0x218250ec5830c22 0x23442fd88618f42 0x1f7c2fd88d0943f 0x288e13884fa9443) (w 0xaca328c1d90ca1 0xa442004a25861e 0x117c09b48ab9156 0x141409c8508944f))))) (q (q (q (q (w 0x164c4334139895a 0x5143fc45058c3e 0x28a613884fe8ff3 0x15c24f1c1e513c5) (w 0x4bc1054a2b83ca 0x9bc0eb8848945b 0x131c3e4871483af 0x28c61f28400945f)) (q (w 0xa0a504ca0906c5 0x91c46d4a3384e2 0x76c1a4848891b7 0x28d60ec82828693) (w 0x139a51bc1d90911 0x1f5c27f4a398486 0x12e411a86089477 0x28f608a84048c13))) (q (q (w 0x5ca51fc2650509 0x4ec0b24a4182a6 0x100450a83fc9487 0x76443f44a7894e) (w 0x76423387fc90ff 0x29161328282942b 0x174a523c1f90ba5 0x14443d64a498486)) (q (w 0x99445d47ad8732 0x4bc056820a9177 0x2c00a85c49497 0x22222e2c7450022) (w 0x85c4d68267010a 0x4bc0f782068e8b 0xd601a8136949b 0x137a4a9c44b12a5)))) (q (q (q (w 0x131c4d04a4f88a2 0x244052825e9343 0x4400a85ce94a3 0x60234fc69f0016) (w 0x13bc275819d045e 0x17be2f781fc845f 0x294e263824d09c5 0x29562bb80dd0885)) (q (w 0x92c0fd818d09cd 0xb22125c7a1103e 0x36c35d4a578632 0x207447046bb8dc6) (w 0x92446946e383b6 0x296e14d83f294b3 0x38a52ec2651091 0xfc24b2c4b912ca))) (q (q (w 0x4cc4964a5f8892 0x298e1a583da94c3 0xb4532c30f0521 0x12b428984c294cf) (w 0xd1e1a383da94d3 0x10740ccc32f0331 0x210611a8840865f 0x67e18a819f0565)) (q (w 0x2282159c4cd0ae1 0x25c64b88319091e 0x7ea535c82106c1 0x1492536c9390b06) (w 0x27f44574a6f8486 0x105620a833093fb 0x27fa003c4af000d 0x86452549ff895e)))))) (q (q (q (q (q (w 0xc4e26a83129497 0x235a1adc43b06b5 0x75432448d7849a 0xc8e1df83228c93) (w 0x107e20f849d0845 0xc4a211c1f11495 0xce419143138a1e 0x1aec049808a8647)) (q (w 0x25b425183fa8117 0x9741cf84ef09e6 0x28941b34093817a 0x25b427984a30336) (w 0xe7c05e825d1032 0xfee3ef88e2817b 0x13cc0cfc19f01f9 0x2144a388889033))) (q (q (w 0x7fc0fd81a5044a 0x15b42c388af02c2 0x1aec0a281e50b26 0x5840c381fa9113) (w 0x7942b685871112 0x6c0ff4889828a 0x22260f285871112 0x222430a847d07e1)) (q (w 0x58c0b0871f087a 0x15ca444c3e1028a 0x25b635d843d089e 0x1aec29f80dd0a39) (w 0x63c112898c944b 0x19c448084df0f22 0x1aec2f185e90f42 0x137c0c78572931b)))) (q (q (q (w 0x18dc335865912de 0x84411282790ae2 0x3cc1c74a4b8d76 0x24040fb82ef014e) (w 0x19ac33887a10ae2 0xaec2b78a4b09fa 0x97c4c6836d056e 0x37406785230886)) (q (w 0xd4406a86bb144a 0xe3e14b829d0536 0x84412f856f0c6d 0x1e4415e82bb01aa) (w 0x1aec3ce87b306da 0x138c1c78360931b 0xa744c686590baa 0x15ba1c7c3510536))) (q (q (w 0x63c24c83270896 0xaec108822504f2 0x1e444b784df09c6 0x1e743d9866306da) (w 0xe3c1af85d5106e 0x7fa1c7c6bb06a2 0x1aec4ed44998246 0x263628888828f23)) (q (w 0x7fa260c4c11121 0x89c10b49db943a 0x22b42074227844a 0x287615d840c915b) (w 0x1dbc4ba4a2587c2 0x25d61ca839b0edf 0xf1a4e1c2191385 0xfba525c5210be2))))) (q (q (q (q (w 0x124c14c8a71889a 0x138c012898294e7 0x1e843ef836106be 0x6b40a649838d76) (w 0x147429f80a694eb 0xc6c16f4a778d76 0x4a253cc2b71196 0x15640944a7b830a)) (q (w 0xee41d9875a94fb 0x1b241d886d894ff 0x11dc20f4a7f94fe 0x140c28084aa9503) (w 0x140628788828957 0x33c06a80dd14ed 0x13c61ce84f08a07 0x2a0e0d181ad0911))) (q (q (w 0xcc2542c79704c1 0xf406f47d78fae 0xe8c27f40df842e 0xc1422788128747) (w 0x2a1e35d83f307e2 0x13e626683bb09f1 0x204a544c5b70591 0x2a2e35d83bb077e)) (q (w 0x19123ccc1e70f31 0x1aec2fa487590ea 0x50635d81408beb 0x1472393c6bb0e4d) (w 0x1aec001451d8d76 0x118635d84608007 0x97a32ac6bb0ca9 0x1aec291425f8d76)))) (q (q (q (w 0x110e35d84428a47 0xc9a2bbc6bb0aed 0x1aec2b943278d76 0x118e35d84628ae7) (w 0x204a239c6bb08e5 0x1aec0e748138d76 0x5ee35d817a839f 0x26ba379c6bb0de5)) (q (w 0x1aec4f549af8d76 0x1d1635d874493d7 0x29422f7c6bb0bdd 0x1aec52a4a518d76) (w 0x1d5c1bb86948d77 0x10ac218876a94ab 0x204c14c83ee951b 0x110c2b08108951f))) (q (q (w 0x2a4e3f383d49523 0x1cea54ac4430aed 0x232254bc4b314aa 0x5b213bc3b904ee) (w 0x147429d4a998276 0x1572030c0611537 0xe8a54ec1270886 0xd142444a9f868a)) (q (w 0x2a8e1d4899c9543 0x2a9625684af0ef9 0x540058011002d 0xec44d047638ec6) (w 0x2a9e12f82ee9343 0xa84042803f0632 0xd7c1b683d1004a 0x1f7c2f287e706c2))))))))) (q (q (q (q (q (q (q (q (w 0xd44335866d0ce2 0x99c0e743198762 0x173a554c2850516 0xa6103802903e2) (w 0x7fa555c345113d 0x1b42e74aad823a 0x10b422c817500db 0x43e08788f8955f)) (q (w 0x7ec0fe80231539 0xaf4528856e91f3 0x21453b4a9d8576 0xebc1d485c89563) (w 0x284e1208a129567 0x59a55ac297154d 0x12420d4ab7823a 0x5a43274049883a))) (q (q (w 0x36c3694169896e 0x131c1d8838e8da7 0x2ae60a288ae871f 0xcaa55dc4c70f55) (w 0x1b4c3aa432b88ce 0x1d5622988128da7 0xb6a50bca1707e1 0x29b40b34abd8576)) (q (w 0x2a22536c11d03ca 0xd41fe4a8984be 0x94281403587fe 0x164c3c24abf86be) (w 0xd923c2c64f0c86 0xdac43b4ac183f2 0x62c0c783f090ef 0x8dc11f83269587)))) (q (q (q (w 0xb1c12f85b6958b 0x91c40942c78642 0x143615d850c958f 0x289202fca9b00bd) (w 0x238a48ac91508f6 0x21342864ac986a2 0x11ac409450d8f3a 0x2b3655983d09597)) (q (w 0x17e4246884d1439 0x119c1a283d90fae 0x21447c47d78762 0x52c0f28ab903fa) (w 0x90c46088db0c2e 0x19cc2c38593098e 0x9c455d866b0f42 0x2b4630883ee959f))) (q (q (w 0x2b4e1a283b107a1 0xf4256ac35106bd 0x9fc3d54ad7868a 0x18a433786170906) (w 0x1864426861d0f42 0x9fe26384670896 0x287256cc09d0dc1 0x248416d4adb901a)) (q (w 0xf3409c492187de 0x113c226881295bb 0x239e47388e295bf 0x21ca43dc87b0661) (w 0x186c50e4ae184fe 0xcc443d866d0926 0x7ea43dc2bb08ce 0x218c55d4ae3823a))))) (q (q (q (q (w 0x2b9614d836290c7 0x26de1f989b707dd 0x1b82573c3a907a9 0xfca574c09d0536) (w 0xf6a575c11f054a 0x9ac4be4aed867a 0x15cc0a1852295df 0x2bce0ec848a95e3)) (q (w 0x254a198c4c70661 0xa0a4a9c3e10536 0x7344094af583aa 0x2be601d852295ef) (w 0x293a239c4730abd 0x42257dc6450f42 0x1144240447388e6 0x9ac2bb4afd8e3a))) (q (q (w 0x12342074aff84ea 0x193c2d288d49603 0xea44094b03897a 0x2c1e06e8522960b) (w 0x151e06f80030a8d 0x1932584c1430885 0xa741b24a939526 0x1b7e14d86de9617)) (q (w 0x23123eec29b0fb9 0xa22462ca13092e 0x2942914b0d83b6 0xc9418d8488961f) (w 0xdb401f8ab09623 0x12ec321879d06a2 0x2c5606e825e9627 0xd7a58bc79106bd)))) (q (q (q (w 0x295c1b64b198542 0x1c1626487049637 0x1c7c06a843d154d 0x2c7e09d8420963b) (w 0x592270c4cb09c1 0x248a53dc16314f6 0x11044ad4b218282 0x9041014b238876)) (q (w 0x2c9e04e86c0964b 0x2ca611f81210405 0x2a9a270c23b09c1 0x1c92595c29d056e) (w 0x192c3178b2d83b2 0x4640b44b2f8976 0x8a431b4b318ae6 0x6c01181668453))) (q (q (w 0x15b458981d91667 0x18da59ac4bb0c9e 0xbba59bc441087e 0x7242b94b39852e) (w 0x45c11f82028393 0x2cf606d86c09677 0x13f419084cd05dd 0x133431b4b3f89fe)) (q (w 0xa6c14b8b2b153a 0x13fa5a0c09106a2 0x45c0834b4388de 0x13f25a2c11d03ca) (w 0x42a112c4cf044a 0x7440e44b478a4e 0x68c02f81628393 0x72629185730392)))))) (q (q (q (q (q (w 0x74613482730ae5 0x8f6265823d09c9 0x18da5a4c2390509 0x15ca268c57309a2) (w 0x1d125a5c161027a 0xb9458b4b4d828a 0x29408d81ae962f 0xa0c16a8722969f)) (q (w 0xd440fc81d906be 0x1f7c3d7856d0b4a 0x1c8e25d864f0c8a 0x8fc11b81cf1695) (w 0x1c8c5a5c1e503f6 0xd440f28b370ada 0x161c5a784430a46 0x190c06a80dd0c9e))) (q (q (w 0x57445747238976 0x2ce659c835e82bb 0x79459b81171699 0x2d461a88b171512) (w 0x7ec0c382270391 0x2a240a28b5102c2 0xd440f28b37162e 0x2d4408e8b4a96a3)) (q (w 0xd440f28b370fbe 0x2aa25a8c5230886 0x2d4e0f28b370486 0x2d3c3d7872316a1) (w 0x164c06e80d5019e 0x1f7c32785870ada 0x1c8e25d86430c8a 0x2d460b382d506bd)))) (q (q (q (w 0x1e4417380ef01ed 0x155c06d835106be 0x12ec32287df0c9e 0x37406a85230aa2) (w 0x14a4079828081ef 0x3ce5a684910422 0xa0610b822b0c6d 0x56e0f5815b07d6)) (q (w 0x29ec294c2150505 0x4a40c5835f05aa 0x764221855d16a2 0x1f7c3ce836d0e46) (w 0x193c2d2856d0c8a 0x12ec32180d501ba 0x62c07b42d586a2 0x58459b8573060e))) (q (q (w 0x84413682670f22 0xd44424835f042a 0x1f7c327856d0c86 0x35429184bb0c8a) (w 0xb540ec8b1301ba 0x1e741b68723138e 0x33c1a884bb0c86 0x10f408c80f281ef)) (q (w 0x51438f8b1d02d2 0x193c2c985a51512 0x1f7c5898ac9109a 0x33c06a80dd0c8a) (w 0x1e741b68723138e 0xa841a884bb0c86 0x99c59840f381ee 0xbac424821504da))))) (q (q (q (q (w 0x37407b852301e6 0x1f7c1a8835f01aa 0x255a079c4bb0c8a 0x10f423e857302b6) (w 0x2a2438f81a703a6 0x2d220adc523109a 0xbac22181cf04ce 0x193c2c985a502b6)) (q (w 0x271c58980f71592 0x190c3ce836d0e46 0x12ec32287df06a2 0x3cc06780d501ba) (w 0x19143ef835106be 0x33c59a40f38976 0x1c8c4e380f30142 0x12ec321879d06da))) (q (q (w 0xaf459540f386a2 0xdc0b140f7852e 0x2bfc142415b807a 0x122a0d3c11703f2) (w 0x8d452241d3860a 0x1c740e982ee85ab 0x2944523815a83a7 0x2c44596856d03a6)) (q (w 0x192c317836103b2 0x12ec32786450fbe 0x1f7c1af83a906a2 0x74e1a884bb0c8a) (w 0xb7a0fac1f50c6d 0xc6c58b826702ba 0x17dc1e38595063e 0x15bc31b81a70716)))) (q (q (q (w 0x36c5a58117169a 0x1f7c2b685930b4a 0x2cdc32685c10c8a 0x148c2218a510c86) (w 0x79406e89c70122 0x193c2c38b4f06a2 0x8ac2ca415d8976 0x22bc209856f0c6e)) (q (w 0x3ca0d3c1e5109a 0x57607981d302ba 0x24422185231695 0x3740ae811d035e) (w 0xd440f28b4f166e 0x193c2c3856d0c86 0xc9451b415d8976 0x16945a941d38636))) (q (q (w 0x271c04884430c86 0x161c5a7835101ba 0x5760ae84bb0c9e 0x29ec15385ad0ab9) (w 0xc6c01b803d05be 0x29ea115c001063e 0x227c2ae804f007a 0x6000822b0a4e)) (q (w 0x8ae0ec8a5d0dcd 0x2632182c30107b5 0x1eba183c4b108ee 0x6c17045518fbe) (w 0x16b61378b028b2b 0x4da391c0dd08c1 0x844581413788ba 0x58222ec56f0c6e))))))) (q (q (q (q (q (q (w 0x7645a6848b031a 0x104453d849505b2 0x164c22e8025028a 0x18bc426864f0ada) (w 0x15640ae825f0c96 0x190c06e80850a3a 0x1e4401283510976 0xe2c1b5808501ba)) (q (w 0x9407982ed05ce 0x17c406a872285db 0x3cc176845d878e 0x2c4bf42ed804a) (w 0x1b4c1cd83950022 0x18bc0e982ec8be3 0x16b44e384bb0c96 0xd4450841d381e6))) (q (q (w 0x9c458141d383a6 0x6020e9c1d305db 0x1b4c29541818da6 0x95e36982568a57) (w 0x222a129c6d304a5 0x1b4c44747238da6 0x2e369800a9117 0x52008c6d30021)) (q (w 0x1b4c11740158da6 0x43e369810e845f 0xa02369c1eb0c6d 0xc14177428183d6) (w 0x2447c02504be 0x15b40ae888f060a 0x19343f385c10c9e 0x3cc1d483af0976)))) (q (q (q (w 0x8a2000c0d503a6 0x41af41d383d6 0x2cb432287df06a2 0xd8425d864b0c5e) (w 0x12ec32287df06a2 0x8a648087808003 0x1b4a094c18d0251 0x9b42bb418d8996)) (q (w 0x1e0601b81648da7 0x142e329850b09cd 0x139c1f6815b1561 0x193c2b680cf02ba) (w 0x1f7c1af82a50f42 0x41a884b50c8a 0x73c09f87808ca7 0x29dc29f854108c6))) (q (q (w 0xa941238085014e 0x271c1af89070ca6 0x15b40ae80cf06a2 0x19143d087df0c9e) (w 0xfd209fc4bb0002 0x4f40b4415d8896 0x6340b4c1c90ae6 0x15b432183e908ae)) (q (w 0x72629184b70c9e 0x12dc327856d02d1 0x93c27241698a46 0x8f41f88169091a) (w 0x193c2b6815b0392 0x12dc32287a10f2e 0x23c050824912ee 0xd84471835f027e))))) (q (q (q (q (w 0x1e843ef80cf06a2 0x2cb400084b70c8a 0x4fe25b864b0c5e 0x2acc0b4c0d5160d) (w 0xd441af82a50542 0x19143ef800101e6 0xf0c34341c98976 0x8f606d8a4a839f)) (q (w 0x15a2127c3bd0dad 0xf0436b413f827e 0x7260e4819687eb 0x8aa22bc14510ed) (w 0x144422b86cf0962 0x213407986d9074e 0x724000813f0c86 0x9f2000c0db0976))) (q (q (w 0x1ffc12a86cf0962 0xbb400040f38a22 0x1e842854001965e 0x1a9404e87cc827f) (w 0x4fc32241c98e32 0xb6a115c44b096a 0x294222bc31f0636 0x223455544e581ba)) (q (w 0x12d432687e71022 0x444086820a8a17 0x194e12588f88a83 0x42c0a4846b0825) (w 0xb9c1e34719953a 0x541f143c785ca 0xa8455943e38016 0x127c0f7827c8f03)))) (q (q (q (w 0x1a1a43bc2090f9b 0x1bcc346489f964e 0x24ec2bb46f389ca 0x2acc37982ee92af) (w 0x941d483af0602 0xd441af89c71022 0x1bce25a86450fbe 0xa124abc90712ad)) (q (w 0x255e4ab85d3034a 0x1f7c1af802502d1 0x271c1a884b50c8a 0x10cc4ec49779566) (w 0xc144bb497f825e 0x1f7c1af864d0fce 0xc161a884b50c8a 0x140a4bbc49103f5))) (q (q (w 0x35405349d98492 0x292c177863d0a86 0x150e0378678814f 0x374124844312ad) (w 0x16940f980850a06 0xd7c01287a10c9e 0xd4425a86450fbe 0x2764382463d938e)) (q (w 0x93c11e40a7814e 0x93e182863d07ea 0xb9401280db08b9 0xd443ef835f05ce) (w 0x1914182824f05cf 0x28c2127c9c7096a 0x33c35143f5884e 0x7ec1f688f888bb)))))) (q (q (q (q (q (w 0x79451c82430496 0x193c2c3809101ba 0x1f7c1af83610f42 0x1a32125c3510c8a) (w 0xf04360463d819e 0x92c31e80e1014e 0xd7c01283050002 0x19141a887df06c2)) (q (w 0xc14173824f096a 0x12d432287df06c2 0x61414140a786a2 0x42a173c1fb11f2) (w 0x134c2b985710292 0x8541738237047e 0xdec46c83e7034e 0xd4411e831f064a))) (q (q (w 0x110c29187670002 0x17dc0f280db078e 0x23e40c285d2834f 0x15da269c1e503f6) (w 0x134c382c237047e 0x23641f3810b135a 0x69c1c5857106f6 0x3740f286a30886)) (q (w 0x1d9c04e809109ca 0xc1400080a70e2e 0x193c2c385930b4a 0xd841af80250c86) (w 0x93c25a86450fbe 0x27438740a786a2 0x25dc271410b8d2e 0x8bc1cd869e834f)))) (q (q (q (w 0x2634373847708ea 0x144426a86890962 0x23c06e888e849f 0x1f9c0f98503060b) (w 0xebc4e380250c9a 0x19143ef835f0752 0x8f238bc351096a 0x3ca3b3c3c1077a)) (q (w 0xc5c1d386cb0be2 0xc941e087bd0db2 0x12ec321884d063e 0x8f41de87fa81e7) (w 0xa8438b80a701e6 0xfca079c9370536 0x3cc508423d87c2 0x1f3410540f386a2))) (q (q (w 0x1afa1e0c12f077b 0x1f3600085f181b6 0xf0441884e90805 0xf0610c812f141a) (w 0x21dc11a86390d99 0x8641e0875d0a22 0x2241d387cd12d6 0x1f7c1b0835f052a)) (q (w 0x1c5c07984bb0c8a 0x3ce49b80a706a2 0x1aac34280a30d19 0x1c4404e86988783) (w 0x8d43c5889e8807 0xe7432785a50ffe 0x724379810b0782 0x12ec32287df06c2))))) (q (q (q (q (w 0x29e053835101e6 0xebc17784e50a05 0xa8436641c98752 0xd7c01280f10392) (w 0x12ec32287df06c2 0x722355c3b306a2 0x19343f382a1060a 0x1f7c1b0835f004a)) (q (w 0xebc1a884bb0c8a 0x231435a41c98752 0x161c35581c90e22 0x12ec32287df0c9e) (w 0x9428541c981e6 0xebc1d481c907ce 0x19143ef836106be 0x23ca0e4c3510976))) (q (q (w 0x15ca182c70f06f6 0x7541f481090502 0x2c4424087bd039a 0x213418f831b064a) (w 0x22bc0d684828503 0x8fc2b9826d039a 0xfa41f581fb046e 0xa04525838b0ae2)) (q (w 0x190c2c3800103ca 0xf1c291864b0c5e 0x110c2b084e50bee 0x2441af802501ba) (w 0xd4432287df06c2 0x12ec327859301b6 0xc1406d86cd0392 0x12ec32287df06be)))) (q (q (q (w 0x724053835101e6 0xc163b386c08503 0x2c4453c81db00b9 0xa5c182431f8002) (w 0xd7c387837b0e12 0x3cc25d86450fbe 0x3ce0e480a706a2 0x15ca182c83d0d4d)) (q (w 0x1c642698237047e 0xc7c525838b0ae2 0x1e742c386450002 0x19342e08643109a) (w 0xf1c291864b0c5e 0x79406d84e50bee 0x110c28e853b0c9e 0x2441a884bb01ba))) (q (q (w 0x17dc06d83c70f22 0x3cc27280dd0122 0x940e4828107ce 0x19143ef836106be) (w 0x29c07083510976 0x1a9c0808674814f 0x72612b87d081e7 0xa0600980090d85)) (q (w 0xfd218fc26f0c11 0x14440e4438b825e 0xf1e2ac81268393 0x25e21fac0cf0d49) (w 0x222c27744d3814e 0x2bc05d85ce8a17 0x109c20040af8d0a 0x238c36640bb9062)))))))) (q (q (q (q (q (q (q (w 0x2ec46645cf8d8a 0x1b142e782bb025e 0x1afc10c837b06a2 0xd7c1b68089052a) (w 0x190c3ef879d06c2 0x65c06d84bb0c8a 0x134c49b800106a2 0x7ea05dcb3d014e)) (q (w 0x15da090c23f0242 0x65a2fbc8f9046e 0x614145460989a6 0x12ec000824a8d57) (w 0x10840a882568497 0xe7421383e50ffe 0x9b445746c18962 0x2062379c14d14ea))) (q (q (w 0x99c457471184ae 0x1c4238bc1090aee 0x1b3409087170342 0x14440f286cf0d82) (w 0x3c14046c1873a 0x15a436282bb0d82 0xad432785870b26 0x294230855f0886)) (q (w 0x1afc1bd8091007e 0xc1404480010496 0x190c3ce836d01b6 0x29c30483510976) (w 0x24dc26980bb0146 0x2ec05180db0d4e 0x2ee00883e2814f 0x19143ef80a706c1)))) (q (q (q (w 0x2a9a053c3510976 0x29c4b5424b854a 0x9b40e68848814f 0x23c12f8b388503) (w 0x1940b643e38142 0x6b408444d3829e 0xd8c00d82dc8c13 0xa7455a46c1853a)) (q (w 0xd8c19f85948e23 0x11842d982a30592 0x4242af85610a42 0x1334190840b035a) (w 0x1c5406a84ff0f0a 0x19143ef800104e2 0xfc32685c10f66 0x190c3ce835106da))) (q (q (w 0x1b2a084c0a7096a 0x73c05341ad8786 0x11bc27d41cf819e 0x54c21381728547) (w 0x19143ef86c08593 0x140a2b0c64d0b82 0x1c442b0836307c6 0x35432287df06a2)) (q (w 0xdac3fd80dd096a 0xf0c1dd83bf039e 0xaca0e7c0a70762 0x1f7c58c42b38ade) (w 0x16560978a308ac3 0xa0a0e7c1cf0211 0xa0a2d9c4fb08fa 0x11bc24146c19232))))) (q (q (q (q (w 0x2440528a948e2f 0x7f40c581268e33 0x2474424418b83fe 0x8fc2fb476784e2) (w 0x182427f45f785ce 0x97c1594609915e 0xace14e829b0e22 0x79413887670bed)) (q (w 0xeec1df82ef0542 0x1ecc2c385a50002 0x29c32785930c86 0x29422184e506be) (w 0xd441b0809101ba 0x73c25b86450fbe 0xe2c3b640a78212 0x10f450e87770536))) (q (q (w 0x40538701087e 0x2245164109852a 0x73e4bd83630eda 0x3243b0837b0d39) (w 0x42439986d10766 0x11042b881e3039e 0x19143ef8797087e 0x21341a880010e02)) (q (w 0x29c38984b50c86 0x17de067869c89cb 0x438087130432 0x1db2272c0a709ca) (w 0x2a2421682a50b2a 0xa5408487770e66 0x84c1b681cf081e 0x15c43ce884d03c6)))) (q (q (q (w 0x35406e87df0f2e 0xd4425a86450c86 0x10fc21e82eb0882 0x1394067869d0432) (w 0x405387010e26 0x11041a889e28003 0x600080a7087e 0x29e215832f0841)) (q (w 0x1222084c43114d1 0x266c50341cf900a 0x1c441b1421386a2 0xcbe28787d085d7) (w 0x108624683df11d1 0x224a272c42b13bd 0x1e2e124876791ce 0x43c8c0db0da9))) (q (q (w 0x1f4651088e28f9b 0x17ec2b0c561167d 0x18841d883190bc2 0x1fee1a88271140e) (w 0x2842fd825f0ac1 0x18841d883190bc2 0xd441388213140e 0x201606e83e28ac3)) (q (w 0x16e619182b70b71 0x602333c25d0ccd 0x10b4520483d925a 0x2934416883c90ef) (w 0x5cc0bb81b51116 0x231606a8710907b 0x2b42298c53111c5 0x238c29885db091a)))))) (q (q (q (q (q (w 0xfec30c45318896 0xdf43e643fb90e6 0x36c1c786ca91b3 0x2364473c0db0d8a) (w 0x10ac23b805891d3 0xd4422580ea91e7 0x2cc47cc20f046a 0xfc401185029233)) (q (w 0x197c3fb860f06c2 0x23bc39884e707c2 0x94c48c873911e6 0xd441078831046a) (w 0x2cc2a080f107ce 0xecc36249198f9a 0xd7c1528502925b 0x242432f87f70a07))) (q (q (w 0x255e07883510f96 0x184c41b850306c1 0x23bc4ab848d07e2 0x23a448c81150a66) (w 0x140e1f3835101e2 0xd441c7878b0d65 0x158606e85608f17 0x1ab439688e981aa)) (q (w 0xa6c298478b8f16 0xa6c1a885309233 0xd2c2a181768a63 0x11940c087b90326) (w 0x1cc4215800711e6 0x139c32c863707c2 0x2c541774957846a 0xcec57b49798f1e)))) (q (q (q (w 0x60424084830306 0x10ac00388f308ca 0x132426589790e62 0x28404782a112ae) (w 0x1fdc317836106be 0x196432f86610f3a 0x8d40f181ef09ce 0x150410788310416)) (q (w 0x255e1f388ef06a2 0x198c45ac8b509cd 0x266e0448361106e 0xcec0ea81cd1609) (w 0x1ee4241822307aa 0x1c47984650302 0x1cc41ef842b0447 0xd7c4fb83f10542))) (q (q (w 0x1f2c32f87f70c1e 0x23fc31585fb06a2 0x184433088b4938f 0x4ac4e3848d07e2) (w 0x266c2a08957022a 0x1ce4356872d11de 0xd44281878b0a62 0x140e46c83e70f9a)) (q (w 0x1e2e03580650b8d 0x83c41888f304a5 0x6040f789c2916b 0x140c2b448ef84a6) (w 0xb3e18782ce8a07 0x10c44abc40107fe 0x230a4e3c75d1337 0x5da0dbc1bb036e))))) (q (q (q (q (w 0x7040de8507097e 0x134c2cc806b02da 0x22d43b582bb036e 0x7c425283510eea) (w 0x83c129820b093e 0x271c4cd80b30a82 0x2cc107883104b2 0x5d40258912837b)) (q (w 0x2a0425082b5036e 0x2a343b588f302a2 0x1b320dbc4ad068a 0x6dc15d88b90766) (w 0x4bc47787750eba 0x15041a881bd0256 0x9644ab41b78166 0x10c40978a0d1062))) (q (q (w 0xdf447381b70e5e 0x6de28187cd0166 0x82c1ff81ef04c5 0x4bc2188a0d1062) (w 0x1f7c4028360837b 0x22e42fd83a9075e 0xf8a0e0c35107b6 0x1e841b084e30992)) (q (w 0x17ec15b82bd0fbe 0x1d741a283db0382 0x8d439786b506fa 0x9661a8820f037a) (w 0xd82131ca6507fd 0xd44397875d1442 0x944184807a897f 0x78422484050522)))) (q (q (q (w 0x11c11a819309ce 0x5cc4168293029e 0x39c072852b02ee 0x198c21880b7015a) (w 0xdf425f8361106e 0xd441ae82590112 0x9663e68503036e 0x2962269c0db0d99)) (q (w 0x1f7c1f183a90992 0x7042fd82b7057a 0x12fc3ae834507b6 0x4bc39786b506fa) (w 0x1f341a881b704b2 0x94c10741b78a06 0xf7c29541c18166 0xd842ea884d0822))) (q (q (w 0x171c164877b0576 0x7040de8089016e 0x5dc0b9813b036a 0x10c409784230f16) (w 0x6dc37687370ee6 0x6de3e683510a06 0x6da0dec5231565 0x1f420dbc7cd06fe)) (q (w 0x22dc305425386a2 0x112409c83ef074e 0x143c30184eb05e2 0xb2606d86c484b3) (w 0x94e1be819704a6 0x5440b98065014d 0x12fe15d887287c7 0x2312281c92d07a9))))))) (q (q (q (q (q (q (w 0x1e343c782db0752 0x171e1a880dd0576 0x171c54683e30ed5 0x17e42fe879d0b7a) (w 0xdf43ae834507b6 0x20c4105888b093e 0xf8e374872f041e 0x1daa376c5a50c69)) (q (w 0x171a3c5ca8d1482 0x17e42fe879d0b7a 0x1d741a2880587b6 0x1664032878b06fa) (w 0x1cbc1f180ad016e 0x1940ba425384a6 0x107405383e38376 0x23bc4e181510952))) (q (q (w 0x20dc47140a784ba 0xd441f083f30c26 0x45446685998536 0x22d6189899e8f17) (w 0xb2245bc9ab07e5 0x1f340db82530f16 0x4ac08680a68f17 0x119420e40a78856)) (q (w 0xf7c3d988c389f6 0x238c45b85d5091a 0x4541a88255021e 0x1da4138829b0256) (w 0xdf421584c30a1e 0x5c1f187a891cf 0x7bc0f88181021e 0x4ac08688e70412)))) (q (q (q (w 0x436215837d025a 0xf8e50387e111c5 0x4323d4c7e115a5 0x1582086c3510fa2) (w 0x23a439c4561811e 0x29c08686ad0e5a 0x1e2c21584c30a1e 0x1f340db825306fa)) (q (w 0xdf41f1875e814f 0x4541a88599154a 0x97a086c7cd095e 0x22e4050808f058a) (w 0x1f0c1d882130ff6 0x43439887390d5a 0x12b4257880904ba 0x6dc1298351014e))) (q (q (w 0x2b4c3af40a78f9a 0x54c461410d8efa 0x1f443b4801704e2 0x1ecc2fd810d0856) (w 0x12341ef85d50fbe 0xa6c4f7882f06c6 0x84c396401786a2 0x22d400b810d8e72)) (q (w 0x84c3af401786fa 0x12bc1a889ef154a 0xdf400b84ad021a 0x29c04480ad040a) (w 0x94c096812b022a 0x228200bc7cd036e 0x134a053cad30fa6 0x13a41ff4017802e))))) (q (q (q (q (w 0x20f2086c20f1062 0x22aa0a9c12f107e 0x54c03580650526 0x5c218812f0846) (w 0xdfc0db87cd06ba 0x33c34d40178f9a 0x8160678690836f 0x5ba129c0cf0d31)) (q (w 0x1d9a0eec15103ba 0x8d4102845d06a2 0x131c3e54293841e 0xd8c41b866308ba) (w 0x81400b83510536 0x94c00b82930112 0x17640db4293802e 0x2241b185db0c22))) (q (q (w 0x117414d835111f2 0x29a41fa43e3840a 0xa4c12983e30856 0xd741c180170f9a) (w 0x14cc22e4293802e 0x8141498115002e 0xa4e00b8253002e 0x176c42685bf1229)) (q (w 0xf8e4f983630baa 0x6de28a84e5036d 0xfee15d835107f5 0x1a9412c83dd0779) (w 0x22410584a507f6 0x1454272829b06a2 0xf8c0db82bb07c2 0xa6c1a88599022a)))) (q (q (q (w 0x5c0db82bb07c2 0xd741c180cf0f9a 0x19ea0dbc293002e 0x25c3568a1904ba) (w 0x6dc10242598112 0x6de00b8253002e 0x16542958a6707fd 0xa4e097843107ca)) (q (w 0x10041ff819d059d 0x4bc2188831041e 0xffc0198a64833b 0x19bc55d40338802) (w 0x119c50e82710c3a 0x33c35186a50d36 0x67401983df040a 0xa4c09784310212))) (q (q (w 0xcc105410986ba 0x4220cec49d093e 0x67441d83830a2a 0xd740db8431025e) (w 0xde4084c0170f9a 0xa944ca41b78f9a 0x1e4190866b1512 0x37406a83b111da)) (q (w 0x241c4c142939342 0x131c03c866b0f42 0x35406e829308e2 0xb441a883b11342) (w 0x1a5c35186990212 0x88a149c1b7002e 0xfc4150848d07be 0x197c3fb860f06be)))))) (q (q (q (q (q (w 0x23fc27385fb0c56 0x82442a8115046a 0x112c34483510416 0x116403681768447) (w 0x604095820f0326 0x12a40f781f111e6 0x1b634484350446 0x924057806710ed)) (q (w 0x198c1f884e7022a 0x12342ed88370c22 0x1b4044890906c2 0x223a036c44b06a2) (w 0x374264835f01aa 0x18dc3fb87e70f1e 0x196432f86630f3a 0x83c0f1823509ce))) (q (q (w 0xf8422583510416 0x6840c042238112 0x91c104881303de 0x1f2c27384c9046a) (w 0xa843c7818d0cc2 0x22dc2f1860b0c22 0x45409588ff13ee 0x1a241a880890446)) (q (w 0x1b434d83e10896 0x88e00b87cd0212 0xa8415280d512f1 0x24344f984c90f3a) (w 0x1a6c1f082231212 0xa4c352844b00da 0x1f3408483510d46 0x5c34c81b70d2e)))) (q (q (q (w 0x11140dd816e80db 0x20c410780071116 0x43c0dd8aae8447 0x7bc0f880070302) (w 0x1a1412e82090952 0x224111812b0ac2 0x1a641098689086a 0x15c42668318800f)) (q (w 0x8240f189d70cd6 0x2242b0868504ba 0x9c41f083b106a2 0x275c28f866a821f) (w 0xd44138810f0377 0x1c34d83b10d32 0x12b4287883a800f 0x1b400386a5021f))) (q (q (w 0x42421a80170d2e 0x1e06781b70f9a 0x20c4036c2e30a55 0x16520dbc12f12fe) (w 0x88e21a83e500da 0xa4e2358149081d 0x14aa167c4510ea9 0x92441680af00ce)) (q (w 0x2be351812f046a 0x139c27184c9059d 0x1a6c14980af0f1e 0x21340c686630446) (w 0xd842ea88370f3a 0x1a5c0db80890842 0x4bc21a83510d46 0x42400b80cf06f2))))) (q (q (q (q (w 0x2322057c0070f9a 0x8d413886970762 0x33c09786a50052 0x54c087806706f2) (w 0x42421a8007015e 0x5e59e80170f9a 0x8c2014c65b06bd 0xd7c0148837091a)) (q (w 0xa22084c44b015f 0x86c3c8410f8dda 0x120a0dbc001002e 0x2ba111c48b063a) (w 0xa22057c4550542 0xa443914231839a 0x5c378863c8527 0x5e0db800102b2))) (q (q (w 0x10c4097819d1075 0x11d4258898c85c7 0xc860f78180863b 0xa2171c21b05c5) (w 0x48c41340298536 0x1e443c88ca877b 0x1b0203cc3bf056e 0x2ca409185ef04ea)) (q (w 0x19ac2ef85870406 0xf7e1b186e10b3a 0x112c121835101d5 0xf8e0e6871681d7) (w 0x274352827b0d0d 0x90c30b86590f66 0x112c1a88909002e 0x9ec26383f484f7)))) (q (q (q (w 0x1f342b4851306fa 0xfee232841e84f7 0xd8c41781f50ba9 0x9ee13d84d283eb) (w 0xb9a20fc81f0ca5 0x224a173c5a50b0e 0x37406a82e70cca 0x10860f2824304e2)) (q (w 0x194a222c7d90c59 0x11562f585e30b0e 0x15ea22cc09d0101 0x3741738a510ade) (w 0x2440f28271159e 0x1176263824306a2 0x1994339859d11bd 0x3540fe82e7103e))) (q (q (w 0x90c0f2827101ba 0x9c37042e7898e 0x56422e82e6893b 0xfd2173c01707ce) (w 0x9ec173845d86fa 0x9ee2b487cd0a26 0x111c0fd83ed1471 0x794121881f0f42)) (w 0x5cf 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,8120885333),(1,220453289377796),(3,564556275180318199595875868724),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,761166616981053492),(20,3984951637365402255433),(21,846777897162416149),(23,125355601207437),(25,70126147164364328548991125),(26,71335183677961894102401192),(33,9076843046387410083975),(34,563005485335740469),(36,9076870068535266394247),(41,1261054627659587589),(44,9408961004756541432034),(47,21761550277852453192908804),(48,21762140573662811898560516),(52,15033171993),(54,623997043881729379004184961193),(57,136899466002462),(60,4686035992510108131401),(62,2080894),(63,53331683147824),(64,1144051209650290712),(67,186922681139219),(69,1823973793681547270),(73,9445872502353392214173),(76,1261037034399662085),(83,4685909891720340381766),(85,11274690590),(87,563005484463439949),(88,1720444885033295959),(93,981897982156013608),(94,9445872501803636400285),(111,767606847874518218509843103762),(116,3137893),(117,4612140929824212983861),(121,725163654659670032),(123,262470492369558262365773406226),(125,562997787881807901),(131,421971238626579803760270259144082759663620),(132,563005484463439940),(133,8264952076524132671509),(134,636377653311096762276567613588),(135,24763678768),(144,1387164214124494893),(146,10773132750418941878276),(147,10773348923201055662084),(148,10773389486384832880644),(155,76473302878739515617616004),(156,77380661420850670529659086),(159,126037305911877121382121573),(160,262474420308376188456381071364),(166,13503584176538181550126),(169,76473118411300978417803400),(170,22884630576),(171,126455515504774),(173,162730472669191),(174,1603350193599184932),(180,26642931716),(181,3136315825087624642580),(189,307041168527758110209454997532),(190,123151745474585),(191,65977140830280),(192,102266259734690),(197,762659319474213650280250245124),(198,1860055372158091323),(203,15033172055),(204,131405062922374),(206,611612505554079163135789801636),(207,71637267518359673010102420),(211,14020912673427993042980),(213,170427658133519),(214,1008876141962584151),(215,169328347742228),(217,128452426897000134244352014),(219,6678482521299838738484),(221,38387195225428760184995860),(222,262472608284899501991146864644),(223,1835104),(224,55617266207344130883035289),(228,77078356066364781036322973),(229,175925014814737),(231,194071184932912),(232,1783483730783207455),(233,1860040527677202491),(235,66523205197841),(238,70126220762169095992148113),(250,2474704065155258334920596617863188),(258,109961364037704),(265,572010484829167636),(273,202317387915312),(274,1720444882952626235),(275,170428396429350),(276,25503432811),(277,6789217052029919109221),(278,126035017979635242799349786),(279,77380587633858430155210914),(280,21475344431),(281,1720444884831887391),(286,1603338098971279396),(293,2150185509078979950898182321487878),(295,631425893117043759524246388760),(296,887303695062114436),(297,125354526933079),(299,1139514621251829917),(300,42041886243822744505137333702022602773),(301,9445872477612233072813),(303,224851335888900),(304,107605761626495690282967060),(305,574473397570472579475550011524),(315,69825498415135),(317,77682782082655906094047317),(318,9445881522749001416890),(319,1616862093603823717),(320,991279),(326,887298196832829572),(327,119860996235410),(328,954875284611965060),(329,623991905946996022877976330372),(337,1720444884831682607),(345,4649878254950370722153936976344067719521517574),(355,33550864658584844682444804),(356,13422485576),(359,37782953730596274151309358),(362,175934679785520),(369,77380439965325850861543593),(371,1878069770868924469),(373,56494339979131811446129347815173931014),(374,8523817001),(375,1837526928123871308),(377,923326993851793540),(379,932334193106534532),(381,10920801280799883444249),(382,986377388634980484),(383,119860593524899),(386,725163659088871452),(387,9408979015306290380975),(393,1148557009912176828),(396,948300457398538715570169897045),(398,9408979015306290381007),(399,12684566559),(400,815249950523097250),(401,1860056470931497033),(403,1842030525603495980),(404,1544795152240623686),(405,4686036001307274756144),(406,76171071437359852419358856),(407,1148557009912299708),(408,1720444885033345118),(419,193520556646417),(420,202317522083857),(425,186923084324932),(428,14647120165776485146642),(429,37480722248671019093557292),(453,1040457421158785193),(455,4686035998007800537161),(465,4685968442363652587568),(469,14942434715138039472204),(478,30528513261094473681764357),(480,810733705034899477),(483,14315123785353289572356),(489,187473242865744),(491,202866405654608),(495,172883715272957966974168034503667682017286),(497,202318663221295),(506,139648178307159),(509,1044962120431878255),(513,8412526029114077519893),(522,1616862093402497118),(523,1121523316177813670),(524,66526963810377),(527,8458074319957927250227573807005702),(528,4686035999657067716648),(529,1031423831812808851),(545,222652312633348),(546,3023157),(547,1878069769795043388),(554,6957176009287703638855477211840518),(555,1477232909882040388),(556,76775977037456851046146069),(558,1144051209650290775),(560,216055242866692),(561,1751958533056086060),(569,262474118076930293647676858374),(572,1751958535203831884),(588,11363649242107861958661),(590,126033652911562739270451205),(595,70126147096801536703266948),(597,9482775003198496850098),(607,13208440770560342548553),(608,12581143384562709635110),(616,8377615646859404097766704512614444),(617,15301640279),(624,208915598770235),(626,1153058409308160169),(632,9335178530961348853917),(636,1720444884026613847),(640,9408979025203304448222),(641,1585377026507464776),(642,197370860421158),(645,77380587633858429484122274),(646,15237474527328594370598),(654,213856219611140),(655,229253879316500),(656,1769972933713313868),(657,218254266122244),(658,562996686692458516),(659,1824016129241759820),(660,175925887369255),(661,76171514145718916993065096),(662,1603340847750471748),(663,1878069768117198868),(664,563005484597682249),(665,563005484463366180),(666,562996686222671901),(667,176478864670768),(668,4058770141607283261478),(672,101167217795220),(673,7379458821942680289296),(675,6287759921558969930386237879795716),(677,3449113),(678,1771072098453726330888),(679,3547417),(680,229254013558804),(682,2892061),(683,3547421),(685,3252517),(691,3449129),(692,16912449623),(693,2695465),(694,3547433),(695,224307217989731),(696,1878068121400131634),(697,1783483730447679532),(698,1896082519909613618),(699,1819512527466643500),(700,66524010545172),(701,1945622115810689074),(703,1589839391965487124),(704,68725181423641),(707,3547445),(708,2064508),(710,3137847),(712,1400671166997872710),(713,3547447),(715,1612345298226036777),(722,3547457),(723,3252549),(725,3252551),(726,8120508447),(729,115464222261428490498195516),(730,900800198816596040),(732,4685864851875574652936),(734,3449161),(735,3481929),(736,3514697),(738,981901280825409620),(739,6937396205154977180414149378310217),(740,1783483732595425356),(741,1144034165945630846),(742,80273342496854),(743,12544812900794403274782),(745,8120664112),(747,2941225),(748,1603350193733673028),(750,3984951630218375274532),(752,572010484829143110),(754,3449175),(755,210563859578960),(756,3514711),(758,15385039458423552778281),(759,6247244619348885847475056300572676),(760,11275001896),(762,6247244619348885847475057709973510),(763,10201423959),(768,226506777952304),(769,9445872513899271258316),(771,8449437547607555735699),(772,63476925073653995207123740383405998086),(774,1878069770868924484),(775,3449189),(776,3481957),(781,3449191),(782,3481959),(784,69825498669118),(786,8120680508),(791,3481969),(792,8120426513),(795,1860053722890649650),(796,8120664095),(797,13422362687),(799,16643981337),(800,210015244501051),(803,3121529),(804,1024045),(808,29059178537),(810,32039670540121858879045636),(811,12544240880419002884121),(814,1477234008990973960),(819,9334881263145278742681),(820,563003284903239740),(832,3579060210201847570461),(833,170427859386399),(839,436893149219553288),(847,981897982155882520),(853,175925887344677),(861,32039744214490568699559940),(865,80273342496798),(873,1819512527802286124),(878,1950085029682249736),(879,126037453499358650271703113),(880,15384967400829514850324),(881,53332622688273),(883,9445881522749001416894),(885,202326179414064),(887,116556353404969),(889,110628150043578852197384245),(897,1148557009912430780),(898,1819512527668027438),(901,69827377963068),(904,262470492295739760873408970758),(906,210015244730462),(908,262468980142228457770855866374),(909,1720444883154198590),(910,1837526928593731665),(911,1612349146651205673),(912,193520556793887),(914,24696938544),(915,2211045120615058287334496791576582),(930,6287809451552031059705274451410948),(945,1008926177124515936),(951,1026940575633997924),(960,980480551374920169679061950533),(962,1697926884815781926),(966,12618036868861838114889),(968,16643981399),(969,14021056788619290386500),(970,1720444882952806462),(971,3416421),(972,11363577188362718978073),(973,4685909891720541683732),(974,3383639),(975,3383607),(976,3416445),(977,3121505),(978,4612235516962065334352),(979,130307430523052),(980,1535797298431975497),(981,1720444884832018494),(982,1148557009039925461),(983,186922815889428),(984,572025880273731646),(985,3383679),(986,3137917),(987,3121521),(988,563017031013466192),(989,1148557009912430812),(990,1612349146651205702),(991,84120693276744),(992,65976335400984),(994,65977140707352),(995,1121479876542005272),(996,3137657),(998,16643711061),(999,1580821749363753036),(1000,454916894383292489),(1002,3137889),(1003,572013784035156041),(1005,84119082680392),(1006,13134536690778379984932),(1007,3416405),(1009,3448953),(1010,188572754493520),(1011,3514721),(1012,2892097),(1013,176478126587984),(1014,3579091732649252192304),(1015,2629941),(1016,169878707732528),(1017,235851754487888),(1018,228704928907344),(1019,3449173),(1020,4685936918815998263337),(1022,572017632124321840),(1023,1148557008301686972),(1024,562984041838952484),(1025,126458065109075),(1026,32040334685963855613001801),(1027,689132662241525788),(1029,3137905),(1030,3023207),(1031,1153060608666992819),(1032,8120967248),(1033,32039854985043497118449708),(1034,846777897163399315),(1035,1116958684795764784),(1036,633901773084911518938060529812),(1037,833250049474854952),(1038,23689936944),(1039,3416373),(1040,2793781),(1041,1535756613347213332),(1042,25692699239112873404039188),(1043,3136315825087020564500),(1044,110511187230806),(1045,84120693293128),(1046,1022420481855627428),(1047,30528992889958886600376340),(1048,1022418282630906004),(1049,454896551270359060),(1050,436895898468384788),(1051,3514709),(1052,1148557009912398008),(1056,1153060607592603709),(1057,3449209),(1058,60479649742896),(1059,704575),(1060,8120680496),(1061,1612349146651205670),(1062,3383655),(1063,21475541040),(1064,1531270607113969684),(1065,1148557008301629628),(1067,28991823952),(1068,9445872513899069612189),(1069,2793593),(1070,4612235510914549719069),(1071,25692699261640218597556232),(1072,229256563826748),(1073,4686036001304657494064),(1074,21475328041),(1075,170432825540646),(1076,572010484359102495),(1077,8523849788),(1078,3726512548007385571366),(1079,21475328017),(1080,279249567927812104),(1081,1612358492500041798),(1082,1697916439925268548),(1085,4686022490507923087433),(1086,175925417607197),(1087,29058629673),(1088,454916894383218758),(1089,9445881522749001547998),(1090,10201260056),(1091,170432557203494),(1092,108209781791927237704228900),(1093,1139514621721690274),(1094,23623114829),(1096,13208332683068834390054),(1097,208915733127228),(1098,229256563998780),(1099,194072191909948),(1100,563017030140821564),(1101,1245208),(1102,169328817643556),(1103,810731501514899477),(1104,12618144956902162448454),(1105,2793801),(1106,27649359920),(1107,9335097462319832735940),(1108,21475876912),(1110,13209264933140576059430),(1111,170428463489062),(1112,229253879316548),(1113,69827108929567),(1115,3726683702387559399460),(1116,436900846740586566),(1117,29059702832),(1118,10920927384338698674214),(1119,208915733127276),(1120,170432825565222),(1121,7748489605220487460358430080843838),(1122,262470492369558265114686693382),(1123,563009333559427132),(1124,53332622688316),(1125,1540282755446382662),(1126,15435874391),(1127,279256165802983444),(1128,23623114825),(1129,563017030140936252),(1130,21475344425),(1131,562996688168853533),(1132,123705326493781),(1133,208915598884909),(1134,24181209932205710035435528),(1136,193520556818449),(1137,1531279404348096585),(1138,27918999649),(1141,14021056788617746677780),(1144,17046683673),(1146,21476286526),(1147,24696938576),(1149,208924121587772),(1150,1477234008990990344),(1151,229256563826724),(1152,25502392427),(1153,1044961022799282245),(1154,1044961022798503973),(1155,25502392379),(1157,14021056788619290386452),(1159,114861087508179586625601596),(1160,59380138115120),(1163,9482747975546707083364),(1164,563005484463439945),(1165,1130506872711053460),(1166,1720545490481061935),(1167,8560320698774472466596),(1168,32644723813294625893433412),(1169,1333121018595975206),(1170,195720251220004),(1171,11363577184513824161817),(1172,1481731012152557588),(1173,109960827248721),(1174,900773258164101192),(1175,841869352861222924863956205588),(1176,13422362649),(1177,1720506457818644542),(1178,27917778992),(1179,1245271),(1180,3481897),(1181,208928685137965),(1182,8523530303),(1183,1878069770868924493),(1184,704537),(1185,9445881522749001547966),(1186,25),(1187,196819494387719),(1188,12618144956902162473030),(1189,1261048029516038149),(1190,1261048031395127301),(1191,92364815532057),(1192,109957673042001),(1193,4612231010613927256137),(1194,74357498236005667501834374),(1196,229256563998828),(1197,1711436586065690677),(1198,10920927384338228887560),(1199,13209454080476299665487),(1200,2040021),(1201,21542740048),(1202,66522131365896),(1203,2548009),(1204,1603340847884836932),(1205,17046683735),(1206,14610321265866765189166),(1207,210015244607582),(1208,945892588104301574292467490895),(1209,175930249535519),(1210,9335079445721964462180),(1211,1387176309222187044),(1212,56826647010268108508422473142704947204),(1213,195720251220036),(1214,1720444884026376251),(1215,69218419646861845674139796),(1216,14021056788617746849869),(1218,119860593524822),(1219,572024229194088508),(1220,29058646076),(1221,4612235513113841639501),(1223,2941239),(1224,229255355867204),(1225,1032519071120181582840877195332),(1227,1878060425020194884),(1228,208915598770267),(1230,436900846606368788),(1233,1720444885033402462),(1234,572017632325533727),(1235,12987985061900918005828),(1236,13134644785966536564809),(1238,170431214927919),(1239,3910970977696532865028),(1240,1612345298024800335),(1241,8560118005450527875111),(1242,1585320400517718047),(1243,881501563282706316697627066372),(1244,3407993),(1245,68727597588540),(1246,3088737),(1247,1585320401457192977),(1248,21475876924),(1250,1724945734069534770),(1252,75566940541931965300228242),(1253,38387195225429859696713790),(1254,12101519022649973981192),(1255,4686035998008270037021),(1256,4612122919273994035229),(1257,7248551953),(1258,1612345298024783945),(1259,1720444883556876350),(1261,30528992813381748808515604),(1262,1661888742552027174),(1263,1153058409375654072),(1264,1585320400987488287),(1266,1121526065091354820),(1267,1121527164602982497),(1268,1153058409308528824),(1269,32039855025576994484199428),(1270,1148557009912316094),(1272,1616862093402554430),(1273,32644723813297375276466196),(1274,1531279404348022804),(1275,1603340847884836900),(1276,572025880273862718),(1277,2924665),(1278,66524614664230),(1279,9224493560170953719986),(1280,169328817643540),(1281,21475229727),(1282,1121523316177100897),(1283,193522570109015),(1284,25692699239116721896177684),(1285,9408884439714182586569),(1286,8449455562006065258644),(1287,175930249560117),(1288,66526158405700),(1289,1387155418031472669),(1290,572013783833624617),(1291,32644723813277031559643172),(1293,9187325324955051303060),(1294,13208364209366475923529),(1295,563005485268672572),(1297,210015244730478),(1298,13208364209366677250121),(1299,71637304344289428509073540),(1300,210015244632158),(1301,1878068121400131637),(1303,69827377963102),(1305,175930383761456),(1306,175926021685289),(1307,202317522141225),(1308,208915598770229),(1309,4685968444013859700798),(1310,1062977070777794597),(1311,21476401212),(1313,1333157302144147464),(1316,68727597342768),(1319,208915598884941),(1320,1842018980395655174),(1321,1711437685778194461),(1322,117106042126360),(1323,12027736547755672788998),(1325,13134536697925339783204),(1327,1603411766250586148),(1328,9335097462319832539309),(1329,23623114769),(1333,169880251416596),(1334,3726512548007251353608),(1335,68725181423636),(1336,1603336999258398788),(1337,1603336998251765833),(1342,14315123789751604518916),(1343,17046446175),(1345,202315508604967),(1346,126041880375618785197236244),(1347,7220800292717316084018185115123748),(1348,30830486416546749686530052),(1349,314468810017979606455237853228),(1351,484580037223544979833145699944679478771756),(1352,30829305680793252013326340),(1353,25300836446),(1355,136894969708568),(1356,6789194545579271716903),(1357,145686498689028),(1359,38387453493361538199175216),(1360,1657385142522028080),(1361,3579078225700204462100),(1362,136905774579814),(1363,32039854985043494433767428),(1364,1819630178432155689),(1366,11363649242107862130708),(1369,14610298741271156154444),(1371,10920927384338698674184),(1372,1396172513494868009),(1373,1720444885033345086),(1374,12101528030949210136644),(1375,102761904783563357105127445),(1376,12544168813478311010341),(1377,1603336999258267693),(1378,1842030525804879918),(1379,309517049676330112222100930606),(1380,1531279404482338889),(1381,274854729056008854737420501036),(1382,119696643127111072474595404),(1385,1585336894333050953),(1386,186922815889476),(1387,193520556818505),(1388,15384967400829514850329),(1389,13614192578988086059081),(1390,633902378359608692979101548750),(1391,32947139749155317058322478),(1392,572025879065829446),(1393,11363649245956354228265),(1394,12544240880419607224340),(1395,193520556793943),(1396,126034243319974085320417305),(1397,13134536697925339521029),(1398,193520556679241),(1399,210015244632123),(1400,262460819450183666109136388100),(1401,202317387923497),(1402,175926021685293),(1403,32039854985043497118474284),(1404,1787968085936906244),(1405,207266331443277),(1406,1010270297844456322868783562829),(1407,1819524075560099884),(1408,1612356293946564646),(1412,1823980391690813444),(1413,1531270607449260037),(1414,21475344401),(1415,14647097629632178044934),(1416,202316515500080),(1418,224855966498820),(1421,6937391252185562132846348513902598),(1423,9076843046387410583591),(1424,49183586034506049984300433177456033796),(1425,208915598762037),(1426,1387137824704405524),(1428,1387164214124453908),(1433,1333091880732368901),(1435,227056332455986),(1437,1387137825308483604),(1438,12080308276),(1439,1010274529158593929368744550462),(1440,4605276764553005239724090423375838645560975366),(1441,1720444882952634415),(1442,51510160965145973545590935028532035588),(1443,32040297805993104481304652)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2751906,get4 s2751906 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2751906 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2441a88ae712f1 0x295c1e843ed814a 0x146a24fcab31196 0x10d439844e984f6) (w 0x3ac3e245138856 0x3ae00b80010eba 0x197c3fb837f0b9d 0x5c1a8844b1472)) (q (w 0x146e27484d301b6 0x9ec34b827b02f9 0x1c7456645618a36 0x132406e8a510a46) (w 0x161c0fd83eb0c6e 0x42451c86650cb2 0x17ec04880a50896 0x90c0f282e70a4a))) (q (q (w 0x1a641a880af002e 0x5c28d85610b02 0x146e05182128213 0x15a22b0c8211425) (w 0x9ec0cb41098212 0x55e0da815684f7 0x107c22a85bb0b8d 0x1b14367834501ba)) (q (w 0x24406d81e502b2 0x165600b82430a4a 0xf4424084511565 0x107c29185fb0c56) (w 0x1194362834501ba 0x244052859513ce 0xdfc0f280db0a4a 0x5c12183e702b2)))) (q (q (q (w 0x5c13d8581110a 0x4262b4810909d2 0x9ee1a287e50f19 0x13a6076837f0a85) (w 0xca22a1c46d1511 0x21ec15d878d091a 0x166623383b10653 0x2c22e3c52303a1)) (q (w 0x127a30bc8930f6a 0x37423085230b62 0x2bc2f185fb07da 0x294048835105ce) (w 0xf42057c2430a4a 0xf4c1b043ed9636 0x18f646c8884893f 0x18f2329c37d0d45))) (q (q (w 0x14c4057463d819e 0x2bc1f380ea815f 0x10843b440af802e 0x10c410f84c3095a) (w 0x3ae0ac875d0d2e 0x3aa210c4310985 0x4243e680af0b2a 0xdfc3434595802e)) (q (w 0x1f3406d85950cb7 0x19ee10f84e48b2b 0x16541ae82d10706 0x2aca360c1090f9a) (w 0x18ac1f683a915fa 0x148c20f85b70bf6 0x119406e845504be 0x1b0433d869913ce))))) (q (q (q (q (w 0x7942928091014a 0x2bc2ca840701d6 0x1f34084815906a2 0x18f406780170486) (w 0xad41fd40af8ad2 0x426494865c81d7 0x16fc083801d05b9 0x176c11f82370b26)) (q (w 0x209c1b18a090bbe 0x157c30443fb83ca 0x15f4230879f0f66 0x79441381ff053a) (w 0xcfc177441f84e2 0x19ac304445594a2 0x1c441af45958b16 0xeec1df835101ba))) (q (q (w 0xd8400b80910fbe 0xfea2dbc3510fbe 0xdac38882db08aa 0x16dc2dd80d501ba) (w 0x5c1a883bf0776 0x19bc3178a8288ab 0x9c446086091522 0xd7a2dbc4610abe)) (q (w 0x18f63ef81e50566 0xce415b85910b6d 0x3740ac83510c7a 0x165400b80a501aa) (w 0x56405284610abe 0x272c06a80dd002e 0x92a15bc35104e2 0xa941de424b8542)))) (q (q (q (w 0xd44458858a877b 0xf840a484d08b23 0x17ec10b812107da 0x1f7c2c985870f3a) (w 0xfb60f285df0baa 0x252427f840b0c11 0x23042af879d0f66 0x1754091859308c2)) (q (w 0xd441b188270bbe 0x102e06a80dd04e2 0xf7a1f6c3ed06c1 0x92c24a849103ea) (w 0x11341f141f583d2 0x97c29182ef0ae6 0x8fc11b85870932 0x92c1b18a090bbe))) (q (q (w 0xcfc02a89ea8497 0x176c2df82db05ba 0x30c1a8871106c6 0x6f644681bc87bf) (w 0x7d428f862b0495 0x92e13386d283eb 0x65a0e4c39d0391 0x134605787cd0a2a)) (q (w 0x1f34268850f14fd 0x7344d2455f815e 0x8dc221857708de 0x165613b80d9047e) (w 0xd2c0ed81cf11c1 0x18264f086d8839f 0x16dc2c582b30b21 0xd441a285990b72)))))) (q (q (q (q (q (w 0x147429d805d03ca 0x157c37180dd01aa 0x2940ac827109a2 0x87c04484e9002e) (w 0x157c37180f30f9a 0x5c268851b04e2 0x164c08342b381b6 0x177c11f8237003a)) (q (w 0xd8c2058a090212 0x13442cc841f03ca 0x374159855f01aa 0x41e1a88159002e) (w 0xa742db851f0b15 0xd142cc81070213 0x157c268815906a2 0xacc00b80d501ba))) (q (q (w 0x9c41a881ba820f 0xdfc08386c48377 0x41e44280db0f9a 0x147c4f3866b1265) (w 0xf4c1b142b38d32 0x25aa1e9c34506a2 0x1f34057850f020e 0x1f7c19182ea820f)) (q (w 0xd141ec85fb0bf2 0x41a175c3511546 0xdf43af4107819e 0xd7a20fc21f09ca) (w 0x18cc1f144d18baa 0x12fc16d8a910b82 0x213419f844d1182 0x294426882ef0f3e)))) (q (q (q (w 0x115406e836b0536 0x294048815906a2 0x1f141dd83bf002e 0x5c04e80010762) (w 0xca6233832887c7 0x43e283e3056d 0x233215bc017013a 0x139415b83510b32)) (q (w 0x11563e68107043e 0x73c33c810109d1 0x1154356873108ce 0x1f3410f837f09ca) (w 0x5c0518089020e 0x27444282b707c6 0xd0402e41cf802e 0x14ec17782dd05b6))) (q (q (w 0x147c28e825f0b76 0xdac38883fb077a 0xefc1dd80dd01aa 0x73c00b815906a2) (w 0xd0612f856e856f 0xf8e34d837f0e61 0xa842d883ed05dd 0x102c230825f0a46)) (q (w 0x9c41d88351077a 0x1b3a1f6c0d501ba 0x107c34343fb93c2 0x1f341a882b70652) (w 0xade06780db020e 0xf4c06e80d50211 0xadc1d883450b32 0x5c0e7815906a2))))) (q (q (q (q (w 0x424000817e8213 0xc6618c8b3e856f 0x97c15082e90f36 0xacc1de840b07da) (w 0x6ec1f184e5043e 0xec406780dd01aa 0x73c1388109056e 0x1f3400b815906a2)) (q (w 0xecc3674109820e 0xbc417a8adc8377 0x2043b441cf8c06 0xc1c1ca822e8103) (w 0x1a2426a86e7049e 0x97e20f8884849f 0x28941d384650a01 0x22c42f186191196))) (q (q (w 0xaec25683510536 0xdf4210875c8567 0x36c34384ad043e 0x97c04087c50566) (w 0x139436740818002 0xd741688383043e 0x87c343425f879e 0x97a15bc5130986)) (q (w 0x41c084808101b6 0x2a9415b80af0f9a 0x1f34083810901b6 0xade084896a84bf) (w 0x12b410f84210d99 0xadc159838301b6 0x2041e782d104be 0x41c3e680af0212)))) (q (q (q (w 0xdfc362408186ba 0x41e1eb8480815f 0x36c04080af0d0d 0x24ba040c0cf0f9a) (w 0x21344444109822a 0xade08d8b4484bf 0xc1e345837d0df5 0xf4e08e829b1049)) (q (w 0x17542c981d3056d 0x208c1b041d38bbe 0x46c1a081d2856f 0x177c2c381fd03fe) (w 0x9c455c41d383ca 0xfc2a143418b26 0xd443d4836087c7 0x102e24a840c87db))) (q (q (w 0x1854305856d04bd 0x97e1f0811d07e2 0xccc373441f8892 0x203a199c4d50a0e) (w 0xfe61078a1b07f2 0xe9417c83910271 0xc4c27783f90166 0xe4621284d5043a)) (q (w 0x20ba0ccc19912a9 0xf4e1e98455892a 0x58c15a813b082d 0x160c3ce893906da) (w 0xdac1ef41638afa 0x47414d83d287bf 0x13a61ca80ba87a7 0x176c2c3861104c1))))))) (q (q (q (q (q (q (w 0x116c27542618bbe 0x144e2c382028a0f 0x113c42581e70281 0x1754130884d0c6e) (w 0xbc48d451b87c2 0x1db414d89f2805f 0x1a2c1bf86f48a77 0x29453584988a87)) (q (w 0x29415284550abf 0xb9417483188b17 0xb960528a511512 0x4de1fe81370801) (w 0x163c49c861d1111 0xaac45342e9823a 0xc6611089de8557 0xe5c277458f86fe))) (q (q (w 0x16661ee87fe8b23 0x48409e82250aed 0x161c33888c103f6 0x22842f585e90b26) (w 0x157c22182b705ca 0xec406e8271023a 0x89606a835103ca 0x2672172c03f1511)) (q (w 0xba455c455f813a 0x9841b045b184e2 0x8963bb82248b6f 0x16e611088390d49) (w 0x26b406a82670d75 0x45c08d85931572 0xd441b082b70bbe 0x6441ff45bb83ca)))) (q (q (q (w 0x4ec0754191806a 0x177608e85dc81d7 0x1ffa305c2bb0ff1 0x11242ee461d873a) (w 0x9843ba45dd8e06 0x11d4130876e8c7b 0x1b06257863d0a02 0x248c21482cd163d)) (q (w 0x1dd439c85cb0942 0x1b04224870309da 0xb362ef856d095e 0x1a5c01c80c303e9) (w 0xdfc491811d02ce 0x1cb43ae876103b2 0xb341d883bf0776 0x15b41a8836d074e))) (q (q (w 0x7d62ea879d0bbe 0x1da41bf855f0d49 0x157c34c45cb8e72 0x1cbc3ae837f0d83) (w 0x172c38184490b6e 0xd441b082cd074e 0x16de1a885b6859b 0x1cb44918429163d)) (q (w 0x112427684a10426 0x177c2b684af0b6e 0x172e15a835106c2 0x1d741bf83b10d81) (w 0xb342e586c18e5e 0x7d61a8836103ea 0xb3639c837f0d49 0x4434f837f0b69))))) (q (q (q (q (w 0xdb2005c00b002a 0x23542cd879d05ca 0x11d41328501074e 0x101c1a882cd0666) (w 0x1782199c317095e 0xdfc08542e585ca 0xccc172810b8e5a 0x294048800b062e)) (q (w 0x2e2038351013a 0x7d42ef823510fd 0x2e1a8800b06c2 0x7d63be87831641) (w 0x12540fa8a5f0e05 0x47410182b7046e 0x2cec2ed86110ada 0x162c1b085df0b0e))) (q (q (w 0x7d608e82b703d2 0x7d43b685bb0ed5 0x146a2dac21306a2 0xadc233849103d2) (w 0x1d7c08e81f50b16 0xd842da875d0ec2 0xb142fa42b786a2 0x50412b84110342)) (q (w 0x79c3b686e90ed6 0x46c08e849503d2 0xadc11a820303fa 0x17542c3884d1676) (w 0x79e1a883610bbe 0x51c45e85d70821 0xf8445c8ab30a46 0x1d120f4c78303b2)))) (q (q (q (w 0xba40a2825f089e 0x1e0c0f482c503ca 0x22dc1508091014a 0x7a61a8811d07c2) (w 0x18540a3805f0db9 0x11244fb8a1713a6 0xf840ec81e90e06 0x27404880a5119a)) (q (w 0x107c381405f823a 0x17e02f875f0ed2 0x1d7a0a3c5b10449 0x17c0a3c1470b62) (w 0xd0433989d680bf 0x17e02f84d2844b 0x97e0f2814510d9 0x79c02f8235119a))) (q (q (w 0x134c1cb83a10016 0xc4c224863c80bf 0x8d450041e789e6 0x79c26b800a856f) (w 0x177c2c382b709de 0x1b02005c35106c2 0x210410141e786a2 0x2c0f3811d0b6e)) (q (w 0xd441b085df0b0e 0xba631586ea8017 0x2a1cbc2351065 0x8d4289400b80be) (w 0x4741b081f50bbe 0x13540e741f586a2 0x16da0e7c1f50eea 0x7d61cb84f30892)))))) (q (q (q (q (q (w 0x76423389a50d99 0x7d41cbc75d0ed6 0x2e02f800b039e 0x27220e7c3cd0a01) (w 0x44e00981110226 0xbd40e7847704ae 0xb3426a84ef0c06 0x7d6257835d0666)) (q (w 0xcec23683d70911 0x42c1d881d905ca 0x2741a8840703ea 0xba2085c091014a) (w 0xbd44fb81cf0f2e 0x13ac301844905e2 0x23340f484d5095a 0x24d20e7c1d9023a))) (q (q (w 0x107c27541e98bda 0x73c3af876909aa 0x134c02f800b0216 0x73c0a38396839f) (w 0x2e02f800b0216 0x1ae4381844904c1 0x47410182350482 0x21f202fc5df0b0e)) (q (w 0x169402f86b503b2 0x17e1a883610bbe 0x177c35985871649 0x4741a883610426) (w 0x17e005805f03ce 0x28c1e0837f0d59 0xb22005c00b00be 0x2e005805f86f2)))) (q (q (q (w 0x17c2085c3b30d7d 0x6e40ef400b8016 0x25aa0a3c08300f6 0x3a449241b98a1e) (w 0x110c38240e992de 0x56c141813d039f 0x24e42ce88c101aa 0x15f42c1881f0f3e)) (q (w 0x7941de827103fe 0x1d840ec811d06a2 0x14540dc82130eba 0x259c457415b8016) (w 0x77e136813d1246 0x21b440f859d0a51 0x374221870503f6 0x77c0f2811d03b2))) (q (q (w 0x7d604880a503cf 0x136c48b82618f06 0x3a40f342cd8a1e 0x29404883b1023a) (w 0x14543b081e681d3 0x134c04880a501d2 0x17c4005815b059a 0x56e1a8855e8017)) (q (w 0x153c2fd80530379 0x177c3ef80cd0186 0x14e3c1835106c2 0x10bc02982211071) (w 0xecc362815b01c2 0xd444ce405382b6 0x1b141d9865a82b7 0x5fc029815b0766))))) (q (q (q (q (w 0xdfc2dc40538016 0xe84275417f885e 0x5fc36241bd88b6 0x14c005809d01b6) (w 0x5fe4a7854280a7 0x279c34d405380a6 0x5f20f3c46508ce 0x324362821306f2)) (q (w 0x5f602982130f8a 0x1a6c27f83410ce5 0x163c138837f03ce 0x79e21783b1013a) (w 0x4f427f858d1181 0x84e221870508de 0x244052827101ba 0x1b12166c7330762))) (q (q (w 0x79c16682e584ee 0x5f404e87c50be2 0x1a1a0bec0530016 0x74c1b041e7934a) (w 0x147c335896f03a7 0x9c406e822501aa 0x17c41d883e706a2 0x89406a81d2859b)) (q (w 0xf9c1a8827101ba 0xd6a0e9c7610df6 0x89651b84830606 0x145416681ad03a5) (w 0x244052821283a7 0x27144b742138762 0x3741098441087e 0x7de1d8835103ee)))) (q (q (q (w 0x228427f89d707c5 0xa0c2cd879d0f66 0x244052835103ee 0x17c413881d90762) (w 0x5f428a819703a6 0x1a32005c00b00a6 0x2c38480cf06fe 0x14e1388a148017)) (q (w 0x16120bec5510c55 0x112438182b70fe6 0xf4c3ba817d0916 0x74e1a281d906a2) (w 0xa5409b80050331 0x28dc31587df06c6 0x10941f289e708ca 0xb441a884af03a6))) (q (q (w 0x1e341fd41d3868a 0x18a4319879d0fce 0xd4413d41f786a2 0x8d413287ec8427) (w 0x2a943be87031286 0x122422484650426 0x7640e981f70916 0x9843ba41d3868a)) (q (w 0x8d42f687f483ef 0xd141a8829b0bba 0xade4f086cc84c3 0x119438182d51285) (w 0x122c24482cd8892 0x18142ff85a50c5e 0xd140fb8261056e 0x28da130c4af03b2)))))))) (q (q (q (q (q (q (q (w 0x9844f3846507ae 0x84c4664261868a 0x74e0e98261056f 0x1194132810f146d) (w 0x29fc256850113da 0x74c0ec8345074e 0x9864f086be83a7 0xb562fd87df1591)) (q (w 0x11dc05d82570b21 0x1bf44f381bd08ea 0x135436d826105aa 0x2ee1a286810d52) (w 0xd4405d827b0dfd 0x2ee0e987070216 0x152408a890315b1 0x76412080e30a9a))) (q (q (w 0xdf418c410b80b6 0xd441e98775084a 0x74e05d876908b2 0x9861a883d309a5) (w 0x244ff8291094d 0x1d8a088c4250222 0x4440e482570b22 0x11dc23a84d5037a)) (q (w 0x44621283e500b2 0xdb422482d30909 0xa543ce862f13ca 0x284c504857d0b06) (w 0xd44359824103ca 0xb56482854c85a7 0xba635380c90d09 0xf241ee85070d3d)))) (q (q (q (w 0xdf4174810b049e 0x119423a811105a6 0x98421283e500b2 0x76425782d106ba) (w 0xdf4442426189aa 0x274199c19705a7 0xf041be86b28683 0x2ec1a08260872f)) (q (w 0x25d4117426183a6 0xf4a1d0c75d0dd2 0x13541a883a10682 0x7942b087ae8683) (w 0xba21dec6b30743 0xef41be824f0216 0xb4408883e5095e 0xe5a085c42506ba))) (q (q (w 0xd04088810b0146 0x14044f6847508ee 0x12bc0e98261074e 0x42e05d82d106ba) (w 0x30c2fa82370281 0x15b40ec80cd05f6 0xa742f585871676 0xdb42f187df06c6)) (q (w 0x73a088c3510576 0x11743b4414181aa 0x15442f141cf8176 0x1d842dd875e83a7) (w 0x1a2406486bc84c3 0x1b4408886ce853b 0x74c1b641118192 0x684088869b0576))))) (q (q (q (q (w 0x4461a8829d0392 0x70c17c81130391 0xe9c28089ed0272 0xd74130837d0222) (w 0x1ada088c4ad09aa 0x1e3446641138742 0xd443d785d50f3a 0x164c55c81128393)) (q (w 0x27b413287af0bbe 0x44608881c9074e 0x65c1be80db113d 0x36c35341118222) (w 0x42c08881ce8227 0xdf4345410b8176 0x42c05d86fb129e 0x76413883a28177))) (q (q (w 0xec44f38465068a 0x18bc59d82248217 0x7642ef85db0b0e 0x1d7c0d683288223) (w 0x2ec1f681968393 0xd441e98252839f 0x896148813683a7 0x74c129c4250631)) (q (w 0xbea0e9c1cf06fa 0xad42b684170276 0x16c1b1885f0bbe 0xeec088836084c3) (w 0xca43674265877e 0x1dda148c0c906a2 0x10f421f872515b6 0xeec06683de853b)))) (q (q (q (w 0x76414e8291077e 0x119c13283288523 0xf4c26d82910d36 0x284a132c37d06a2) (w 0x74c132429183ca 0x2d020e7c0bb039e 0xaf43ef835f03ca 0x2b4c05385fb0bf2)) (q (w 0x3a43b680a786a2 0x74e08080ec81d3 0x1d74132c76103e9 0x42c0cb40e981d2) (w 0x3a605d81cf01d2 0x7240ec829d014d 0x73c05d835101d2 0x42e1e1889e81d3))) (q (q (w 0x27434e81f50805 0x3a41be81cf04a6 0x1a6c085832883eb 0x7d41be809d06a2) (w 0x17c405d81cf01d2 0x18cc3f386088177 0x1da44f38465146e 0x84a074c50f0a2a)) (q (w 0x3a4085c77d14fe 0xd141a883d30eea 0x3a628785150ed2 0x1c4407b804f11f9) (w 0xd7c1e883af0752 0x18cc3ef85bd0fce 0xd141a8862b0c5a 0x279c0fb41cf8122)))))) (q (q (q (q (q (w 0x73c55084650216 0x1da43c181d901d2 0x982074c50f0a2a 0x10940ec805b05aa) (w 0xf4c28a875d07ca 0x12c36e85de80b7 0xa5408a808306c6 0xd40c8810100ea)) (q (w 0x112433f89e507fe 0x28dc2418349066a 0x10940ec835102fa 0x13e4409404b87ca) (w 0x1ecc1918b3b052e 0x9ac13a85870dc2 0xe8c31a862b0c52 0x80a03ac1d90912))) (q (q (w 0xb64200811502c6 0x42e1f28425052a 0x1b84088866b09f1 0x1d419c810b06c6) (w 0x1d61a883d309b6 0x45424184450405 0xa544f284010892 0xefc1dd811106c6)) (q (w 0x12c359824100ea 0x10943b081d909b6 0xf4c1f6875d07ca 0x4240b0404b86a2) (w 0x17ac2f1856d0fbe 0x1d40d6836c80eb 0x106c20e82b50276 0x16c34b804b08ca)))) (q (q (q (w 0x764257842507ca 0x145407483ed0eba 0xfb40e4835107a6 0x12e074851506a2) (w 0x29c4b7880b0e49 0x1b2a02dc1d90762 0x16c13240758466 0x11b430040a78a2a)) (q (w 0xd2084c3390646 0xcfc224835b0306 0xd60ec8a370906 0xd431487b31451) (w 0xd60ec810909b6 0x13440b2804f0e21 0xdb42f5879d0ada 0x106c20e82b50276))) (q (q (w 0x2441a8803508ca 0xd61f281d90212 0xad416b8a43082d 0x1794317836d146e) (w 0x19cc336866f0ada 0x1d2085c1d909f2 0xad41b685e90ce2 0x133408584650836)) (q (w 0x12bc21283e5006a 0x1d841a883290ebe 0x29c0d6805b0eba 0x1454074804b00b6) (w 0x73438240358176 0x34c06c82ea8097 0x1c1c1d887010d7e 0x2ec28a86fb0a1e))))) (q (q (q (q (w 0x165435f405b806a 0x1bec02d80a50122 0x143c01a87010e0e 0x2bca01ac0bb0a2a) (w 0x16943178a37059a 0x143c0ec85df0bb6 0xd459e405b895a 0x15ac32e400b8016)) (q (w 0x1d60058790806b 0xa2a053c4691595 0x13c0b240bb8fd6 0xc6018825081a7) (w 0x2b7a074c43b059d 0x10f4053410b8876 0x446258824e814f 0x2a1a0b1c43b0e4d))) (q (q (w 0x97440a417d924a 0x24e04980bc8307 0xfd205ec5110221 0x24da088c73906fe) (w 0x22ec37341ad843a 0x26741b083a70bbe 0x6b44ef84290e5a 0x76428784af06a2)) (q (w 0x17e0bf811100be 0xd1402d8ae509a5 0x24dc1be819706a2 0x2f444585988223) (w 0x11dc1c180cf0d12 0xf9441c8059043a 0xd744b58111084a 0xc1a05ec05f05a2)))) (q (q (q (w 0x4461a880cf0fa2 0x222c3ff831309d1 0x87423a84770706 0x10941f2883900b2) (w 0x1c1c36d81110dfa 0xd7402f82d1017a 0xdfc164405f8016 0x130457240bd926e)) (q (w 0xd1403f411186a2 0x1b341c8823503b2 0x36c343821d1072 0x444287835d079e) (w 0x33c19988cd028a 0x17c05e85f112d6 0x2074503400b8016 0x2a9a02fc1d904e2))) (q (q (w 0x2b92088c33f00ae 0x76402f875d02aa 0x2a7a0aac27106a2 0x76436583b1140a) (w 0x55606d827102aa 0x5fe06d860b0d9d 0xeec06a871102d5 0x5fc3af80dd1396)) (q (w 0x5540ec8109053a 0xb4a084c27106a2 0x17c40848155819e 0x202005c00b017a) (w 0x1c4c00b40bd8e66 0x2c10f89368213 0x2f621a80bc82d7 0x5ae0b5883912d5))))))) (q (q (q (q (q (q (w 0x2bc0bfc69d0101 0x2be00580cf01b6 0x20200bc733002d 0x10fc29d41ad8f06) (w 0x2020e4c0810876 0x2b942ed861112f6 0x2020e7c3510536 0x73c05741f58eda)) (q (w 0x10c40fa41f78016 0x5ae00581f702d6 0x7220fbc5150705 0x25ba0e4c3510862) (w 0x1d8451583b10cd6 0x204220843f0e26 0x5ae005816b06a2 0x33c0b5837d02fd))) (q (q (w 0x39c0fb416b8016 0x54c09782e3021a 0x73c0fa40e78436 0x7241ae82d101ce) (w 0x2e00580af02d6 0x1f32057c30d09d5 0x44416e400b8016 0x7435d410d85b6)) (q (w 0x5940b08267048a 0x15b4144828b135a 0xf5430285a50b26 0x71454c4111828a) (w 0x248c584870482d7 0x17c2f841c983be 0x173a02fc19712d6 0x36c362834500b6)))) (q (q (q (w 0x9f202dc37f06a2 0x23220e7c50f095a 0x1cc40ec81110422 0x1ab404787330d5a) (w 0x9740e783a7056e 0xfe4212823504aa 0x874261837f00b6 0x1d40058089126e)) (q (w 0x17c402f850f095a 0xd601a816680b7 0x17e1a589631619 0x16e0cb805b0f21) (w 0xf94212847500b1 0x16e0aa805a80eb 0x67c07e802f09e1 0x1e42017c25d073a))) (q (q (w 0x2c043d5405b80b6 0x4460bf805a81fb 0x2c088809d0211 0x5fe1bf811180b6) (w 0x67e05e88390e71 0x2043bb82b30ed9 0x13940d684ad0842 0x4440dc821f033e)) (q (w 0x19d20bfc17f00b6 0x1b8c07980ed00de 0x1b2c138821f0762 0x22402d80db0146) (w 0x424088817f0016 0x3ce088837d00b6 0x54c15680670519 0x1a033c97f0c0e))))) (q (q (q (q (w 0x15040f980670bee 0x2f400580890436 0x1e102805b01e6 0xd7400382d10705) (w 0x7cc1bf8016800f 0x1e00380f300b6 0x39c1a887d109a5 0x3cc003835d05a2)) (q (w 0x1d840db401780b6 0x16c07981f3002e 0xaec14d8920802f 0x1d843bb876d068a) (w 0x10c4040843b087e 0x16c00380170856 0x9641be87c6800f 0x86c1bc83cf0016))) (q (q (w 0x2e02d800701e6 0x289414d89910c31 0x20421e87770eda 0xde417184e50016) (w 0x86c1ae80070a2a 0xc9a003c05b01e6 0x1f32005c1d5039a 0x3ac27f4007800e)) (q (w 0x1e741d888a10f0a 0x1a00bc6430f66 0x207c54240078002 0x19e00386c680b7) (w 0x12e142804b0511 0x76445940bd95fe 0x3ae0ea8afe81cf 0x3ce11c82450aed)))) (q (q (q (w 0x3ae14280eb0515 0x2f407581790e09 0x8fc3558202817b 0x1ecc3ca801681d7) (w 0x230a00bc3b10c86 0x42624d84a1098a 0xbfc00880150519 0x1aea008c2b1055e)) (q (w 0x26f44684015822e 0x7345484111896a 0x28cc46080dd03b2 0x2a20bcc5930b4a) (w 0x22ba054c51d0a7e 0x2ea0bfc279027a 0x19da05dc34503b2 0x110a0cfc1d903b6))) (q (q (w 0xdc449b41ad809e 0x280412086b2836f 0x5e205ac089016a 0x161c1208a01013e) (w 0x8c0bc41b981aa 0x161c0f28a0103f6 0xfdc1b3417981aa 0x13cc40c84a30212)) (q (w 0xe7c0bc823509de 0x2d40dc86b3060a 0x230413885190276 0x164c06d8587080e) (w 0x193c32187b30ed2 0x6dc38787650972 0x9044e040b5926e 0x24dc1bb80b48213)))))) (q (q (q (q (q (w 0x5e606d86c6816b 0x2b8a05ac007016a 0x79457141b78fe2 0x73e01081268373) (w 0x7d644885d712b9 0xfca0fbc1451121 0xc72102c11f053e 0x3cc55442118796)) (q (w 0x9b40e382888427 0x75412541c78426 0x2c52109c28b050a 0xb043de423381aa) (w 0x25c41ec424f88d2 0x1b12128c7b30f3a 0x36c20c825386ea 0x3cc136823084ab))) (q (q (w 0x84a118c5270426 0x7c154425981e6 0x1182130c2df05b6 0x7c02e853d01aa) (w 0xaec06e82db05be 0xecc088825284cb 0x94e067888504aa 0xff212ac43302a5)) (q (w 0x9ae1a7830b0612 0x1032129c253032d 0x13ec27f848d06d6 0x22141b8825284fb) (w 0x119c13e4253819e 0x190c3d9884d04e2 0x252c221427d896e 0x214054408b8116)))) (q (q (q (w 0x169422181c6851b 0xab61b786a08553 0x1e42157c36f0ef1 0x3cc14242b184a6) (w 0xa2c3f78ae281e7 0xddc49b42b38482 0x15c0b342b58562 0xade12082e482cf)) (q (w 0x20ba15ec29b0c19 0x47414d89db092e 0xb3e32384b6859b 0xb5647b83450e65) (w 0x2bc216bc29b12f5 0x76415942d9827a 0xb7629b828a8567 0x1b1a16fc9fb12d1))) (q (q (w 0x18e436442e38c72 0xba614d896885cb 0xbae4c280070b89 0xbee1da846d09fd) (w 0xbfe49d89070ae5 0xd8401b801f0ca9 0x2472182c0e306ca 0x27ec48743078f92)) (q (w 0x19ea184c7e30cbe 0x90413b430b8a1e 0xc662128400861b 0xc7626584c901d1) (w 0x2a82141c2430505 0xb4196432993ba 0x2ae44c781f6805b 0xcb606d86c283ef))))) (q (q (q (q (w 0x4c00780090dca 0x112c23f82608013 0x4e3e783c4801f 0xb6a0b4c1690b91) (w 0x151a199c9b10572 0xcd60f28091014a 0x2a821a0c091161d 0xaf43fa410f821e)) (q (w 0x11443c942bd868a 0x1e844854349852e 0xd2e25c86450fbe 0xc221a7c267135d) (w 0x110a184c44b0536 0x2612046c08d0136 0xbf417982f7065a 0x228c55e42f38012))) (q (q (w 0xa217bc35106be 0xa626f848f091a 0xbf605680b70b99 0xdc43ed829b0e75) (w 0x1ac2e6432d879e 0x1e840d3436780ca 0x1f741af41a7903e 0x285a1c1c7df0f2e)) (q (w 0x22721c8c14507c2 0x7640b04397822a 0xe860ec810e82c3 0x6242e943a384de) (w 0xf9418c43bd831e 0x79404a88ce8633 0xf0e124886a8783 0x9c41e6c1e5119d)))) (q (q (q (w 0xc418a840487a7 0x2604408403180ee 0xf5e138886280ef 0xba21eec9f10e3d) (w 0x265a174c65f0c1e 0x12043dc862b091a 0x221c1ee43df8896 0x1c7c30f8593028a)) (q (w 0x204c14b835e87bb 0x1ecc3d5897d091e 0x7342fd85f90fbe 0x188442283db03aa) (w 0xd142338a3b076a 0x164c30d88ac852f 0x1004187802c87c7 0xf42016c13107fe))) (q (q (w 0xf8c3364131912e 0x22fa187c4fb0ce6 0x13429142cf859e 0x1fa4437404d80aa) (w 0xfb654d805c87c7 0xa241458273158d 0x70c44143f392e6 0x70e26a8509045e)) (q (w 0x243a117c3371369 0x2b9219bc7970f42 0x1f7c14d844b0a5a 0xec412843f78f2e) (w 0x1a5404a86b084a3 0x2fc06285c687f3 0x2fc062852287f7 0x1d2c00087868807))))))))) (q (q (q (q (q (q (q (q (w 0x39e07386c8880b 0x103634980070d29 0x105e37b80070df1 0x1ac21fec01107f9) (w 0x1cec38687590a6a 0x1d1c00387568833 0xff451383188837 0x4621283e50022)) (q (w 0xc4618a831113c9 0xc5614d88750979 0x1ecc32785a50b65 0x90c263895b0c86) (w 0x204a18cc6450f42 0xa1427381a50606 0x69649d89070516 0xc0e1ce85110385))) (q (q (w 0xe0a0c7c18f050d 0x240417f43838536 0x69648081a485ff 0x28f21fec2a30aed) (w 0xa5451c81a70892 0x15c220ec2430f42 0x98a20fcb37168e 0x98e1f2838b025e)) (q (w 0x138a210c0e9117d 0x1c39f44298992 0xc3a21ac74f085f 0x94c3a0443d84e2) (w 0x1c3a8443f800e 0x1d4412982ae888b 0x104a157c4450e82 0x194a0d4c1a90362)))) (q (q (q (w 0xf720d8c6d70192 0x6c43ac43dd88ce 0xeec1df87108363 0x115622a88248827) (w 0x1cda22cc1df0e09 0xaa222ec77b0fae 0xf6c3478605009e 0x26a457586548553)) (q (w 0x266438e44758926 0xba4014447f8896 0x168c3f3825085d3 0x92450f42518b36) (w 0x1fe124807e890b 0x12262fd848f1129 0x126e1d483571171 0xf6a250c46b1089))) (q (q (w 0x128e12481a5834a 0x28ba253c26d08c5 0x2cf438644c18762 0x135e32a88e289a3) (w 0x137e1ca839b1309 0xf261e483cb1309 0x159c59980850391 0x7642ce859f00b6)) (q (w 0x7640f281b70512 0x42a02dc75304e2 0x166c23687b30e36 0x11341d582890ffa) (w 0x6dc11b870500b6 0x7643a981e503be 0x29fc320405b84e2 0x13d4433813d0216))))) (q (q (q (q (w 0x1ecc17d871b0f3e 0x9c40ec82890b36 0x12440f583fc8393 0x1c6c17d85270392) (w 0x1ecc227844d0ea6 0x9c40ec82890b36 0x110c02788708393 0xde4395820505b2)) (q (w 0x12dc15187570aee 0x124424a81ed03d6 0x166c3d9844f0ea6 0x167c421859d0f2e) (w 0x81613881d90512 0xe242bd83e905b5 0xc9423d88130596 0x169422684fd09f6))) (q (q (w 0x167c2de859b0f66 0x113c3a985730b56 0x42c18b84de8547 0xa8c26284cd09d6) (w 0xde439585150892 0x167c42184b70eae 0x148a151c44b0eb2 0x4c068816302ce)) (q (w 0x4e22687530b92 0x8e4279839d0d61 0x4c1c6822d046a 0x133c577864108da) (w 0x14541bc872b0546 0x8144338143027a 0x1d6422483dd079e 0x1ecc3cf859d0896)))) (q (q (q (w 0x12dc3ab85670b36 0x764144859f1086 0x7243a6401384e2 0x35c05440138026) (w 0x2004467802301a2 0xf3209ec26f03ca 0x94c217416384de 0x52448e81b282cf)) (q (w 0x52613c81ab08e2 0x26da0d5c31b07b5 0x434a41b38aba 0x43a541c98d26) (w 0x1aba116c75b040b 0x1d02151c6b10002 0x1d42165c7510002 0x59c3a74317887e))) (q (q (w 0xe2c0368262871b 0x1e62036c42507ca 0xe4c4ff4263846e 0x1c358438b89b2) (w 0x124c22a43938d5e 0x13c23a42cd859a 0xa6c2df861105c2 0xa6c08e82cc873b)) (q (w 0x1c2c08568859b 0xd5402b82a88757 0xaa61a287d10d1e 0x10ac1f2802d00d9) (w 0x1b622888c6805b 0x4f2098c4c90261 0xf2e343813d8486 0x92c06e80230885)))))) (q (q (q (q (q (w 0x3540fd81fd0242 0x7942c98587115e 0xf360bc8a968497 0x2041f4c89b06ee) (w 0x1a521fec74d0ec2 0xfa41be869d0102 0x240404043fd87fa 0x196459b8080885f)) (q (w 0xfa41a881e5085e 0x1b1448c86cc8103 0x87c1ae802d06a2 0x13441f480db09b6) (w 0xd1a040c37f0102 0x74a1f1c24307c6 0x2241f1867d00de 0x79412184190a4a))) (q (q (w 0x136c10f835d09a2 0x19f40ee81c087c7 0x12144e981150d62 0xb43a7844b0a66) (w 0x20ac26d821f06ba 0x20ac1f1842b0966 0x241f484b30102 0x108c1b3402d87fa)) (q (w 0x1f7c26b408182a6 0x113423680510076 0x2444422868f0bf6 0xa6c1a283471102) (w 0x2043a7875303b6 0xec1f64051800e 0x1a3c41a83550036 0xa6c02887d11102)))) (q (q (q (w 0xd140ac80810e9e 0x26cc4604051800e 0x18142d285930512 0xcd2040c27107b6) (w 0x23040ff8153807a 0x79413885930b0e 0x19f4037808083bb 0x144268834500be)) (q (w 0x9c421584b31056 0x1c10f830b00fa 0xfa4016858907fa 0x14600386c8805b) (w 0x90c3ef8abf0f5d 0xd4405886170cd6 0xb6016889a80bf 0x2060f28153042d))) (q (q (w 0x2c600382b50d8d 0x54e225829b066d 0x77c55681430e31 0x79411b823f117a) (w 0x2b0c547414383b2 0xe6c1cc82ea83bf 0x226c1be81be83ff 0x20c22f819085d7)) (q (w 0x4cc48f4083828e 0x28e05182cc8267 0xa4192839d0cc1 0xa6c15e87d107be) (w 0x1f02014c3450896 0xddc149414785a2 0x64621283e509b6 0xa4e23b83210955))))) (q (q (q (q (w 0x166257819900b1 0x169414580db0155 0xaf61bf889a8157 0x16741ff881f072d) (w 0x24ac243828b0892 0x2ae0558635033e 0x5e41a888d70225 0x90c05580830202)) (q (w 0x119401684d10022 0x9ac18882f513ce 0x109417583cf05e2 0x4cc149401187ca) (w 0x27a41bb8517051e 0x64417a8011043a 0x66400680050086 0xf3c01684af057a))) (q (q (w 0xf9444d84db0012 0x134c17589e7084a 0xb41d186f8801b 0x20ac3a789e708ca) (w 0xbac006889b0966 0x122a006c00d0d92 0x1684317837f12a2 0x226c0ec844b0512)) (q (w 0x9bc01686f9001a 0x4fa008c6c905d6 0x36c00840438896 0x1b1401480728023) (w 0xdfc00886d10d7e 0x3444d802d05d6 0x4dc22d80ae801b 0x143c41c821d044a)))) (q (q (q (w 0x1642c4800509aa 0xf94212837f06ee 0x1cfa008c00d005a 0x1d3c014c007056a) (w 0x4600680110ee6 0xc4c0f7838b0d3d 0x2984445850b0302 0x143c41c84770442)) (q (w 0x10944f3807509aa 0x4434c86a307ca 0x3400482eb005a 0x1a2c0ec81e68023) (w 0x279c232802d00fa 0x166008869905d6 0x4403e88690d99 0xd1401686fd03b2))) (q (q (w 0x1cea039c72f05d6 0x1641bb807582f2 0x1c1d0872a8107 0x340168589082e) (w 0x1194008807d04e2 0xd74175807313ce 0x4602c837f0106 0x1bd408789a70299)) (q (w 0x95c13b81b90342 0x16f42ce881f046a 0xa242d187e70b3e 0x6b422c405984de) (w 0x6dc01a8091014a 0x9c40f2811d059a 0x1ce28781c2806b 0xbec0bf871b1025))))))) (q (q (q (q (q (q (w 0x1134381807d04e2 0x18d44928af30892 0x8dc3cb879f0f66 0x158c2b68235047e) (w 0x47455b8a6d0aca 0x44175834503b2 0xd614d80348107 0x2bca055c0db0161)) (q (w 0x1c0c4c984490c56 0x97436f862a815f 0x13445798393043a 0x16c00983450552) (w 0x2a5c14d84170ea6 0xddc2c480110e56 0x2ac175802d001a 0x1622009c00d0b12))) (q (q (w 0x7a202dc00d0156 0x7641a280af046a 0x105c009807d05d6 0xb400683770b12) (w 0x1cac0088a970536 0x9741c940ab80b6 0x13441a282a9015e 0x2a5c3a9829b0156)) (q (w 0x4c03e805b0e56 0xb41bb8589082e 0x4e008800d05d6 0x2bc03e88690d0d) (w 0x1a1412e834503b2 0x44349829b0552 0xb4345869105d6 0x3400986a30d3a)))) (q (q (q (w 0x164343405b89a2 0x1f452880af0c4e 0xd140418035009e 0x28c166868503b2) (w 0x101c349829b00b6 0x1a8c34e800905d6 0x4c3458691001a 0x2952008c011005a)) (q (w 0x462598011056a 0xdfc351401386e6 0x1032006c011001a 0x44009800d06fe) (w 0x460ec88a4801b 0x28ea009c2490d61 0x2514006402d88da 0x57411a802a801b))) (q (q (w 0xa6c3cb815307ee 0xea426487a48057 0x1662d28a3e806b 0x11ca02dc2410781) (w 0x20e142807d846e 0x134202dc27100b5 0x5140b040a38436 0x2be13384a68157)) (q (w 0x2c619d83af07a1 0x2bbc1df82790841 0x1e8427c89a313f2 0x12e432187b30c8a) (w 0x4761dc8a928203 0x134204cc04d0131 0xd0c03640b38166 0x4ce0f884d080db))))) (q (q (q (q (w 0x1d0a09bc4c911a5 0x6144bb413f84a6 0x8fc1de828b12b6 0x30400c8442829b) (w 0x84c07180f90196 0x662d2854f0aae 0x54e2ef866511d5 0x134200cc2490031)) (q (w 0x874268412b8256 0x58610384d082bb 0x13420bfc20b09a1 0x2e426841918412) (w 0x66610684d08173 0x13420cfc20f09a1 0x2dc26840ad815a 0x68610c84d0816f))) (q (q (w 0x1342096c12d09a1 0x4bc26841ad83de 0x4d609a84d0825f 0x13420dbc25d09a1) (w 0x96c26841e78a56 0x7be44584d083d3 0x13420f8c82d09a1 0x216426842079062)) (q (w 0x82e50684d08413 0x1342106c42309a1 0x8ac26840938126 0x7060e084d0841f) (w 0x13420cec19d09a1 0xbc26842198cce 0x60e0c184d0805f 0x134205ac1f30169)))) (q (q (q (w 0xbf426841f384aa 0x87636f84d08437 0x1342021c04309a1 0xc1c079402b8056) (w 0x1262079c2711152 0x249a110c2a510a2 0x7c00e8363092e 0x1d1c0068740803f)) (q (w 0x29424e8202844b 0x8ae32785870c8a 0x1b1a033c25300cd 0x1114112405180a2) (w 0x266449f881284ab 0x110a12bc44b0f42 0x502069c2d901a6 0x97c01b805704da))) (q (q (w 0xde0a281f503ee 0xe241ac85f30789 0x5063d9863709fa 0xf720fac0070ad1) (w 0x1a0c36441f784e2 0x12442828b0084b7 0x10f212fc30f04bb 0x1d5a135c467028a)) (q (w 0x112c174427786fa 0x1694423828684f3 0x71411a808902a6 0x79c0bb81f1040e) (w 0x10c4106812f06ce 0x343a882790e9e 0x87c1bf872b09b6 0x1d5c0708a970eae)))))) (q (q (q (q (q (w 0x1d5c0708a9682a7 0x11414d882a83cf 0x1d5c006875107c2 0x9e612188c6808b) (w 0x2274143c0af078d 0x215c05285871312 0xd14537827908a6 0x1d4c022837f0e56)) (q (w 0x79c0a9824302b2 0x11613b874d0eae 0x19520a9c271052d 0x275453982bf0046) (w 0x1f44440838313ea 0x20e4218874f07c2 0x1e5c42681530eb6 0xf6c2fd85f90fbe))) (q (q (w 0x343a883450ea6 0x1d343ab821f1056 0x2a5c022875904ee 0x25b2022c75701c2) (w 0x2ac579812903d6 0x18bc2ae8ab9042e 0x148c221879f0ace 0x11ac2cd859f0b42)) (q (w 0xa2402b804f01a2 0x5141378871021e 0x343a8834503b2 0x1be413b874d0eae) (w 0x43e364882b008a 0x4a6121841d088d 0x54e0db80b30321 0x43a0f3c9511021)))) (q (q (q (w 0xc7c105421f8c72 0x2e6364810f0172 0x1b2405c85ad0df1 0x4141c040b9821e) (w 0x75c33e806301da 0x1be409a81330b9a 0xb44105819f0322 0x18e08784b30172)) (q (w 0x9bc10b816b1091 0x4bc032816103c6 0x43c25c864f0b26 0x43a031c0630436) (w 0x18c05cc6f90b5a 0x47425c4063846a 0x2cc009875881db 0x82c106836703e6))) (q (q (w 0x18c39580b9046a 0x4e364821f0d92 0x1b22031c24d0a5d 0x3d205cc4bd023a) (w 0x28ea07ac3d50aaa 0x12b40394105868a 0x7540c7848280e7 0x1360268964823b)) (q (w 0x26e209ac2751685 0x61444e416b8252 0x63e19c8480830b 0x202079c08b01e5) (w 0x9041e94081813a 0xf601e88ae83af 0x7ce1b283010609 0x66202fc05f03e9))))) (q (q (q (q (w 0x26fc02e41998112 0x11842e4853d08ae 0x27d202ec0910682 0x27402e420b8fbe) (w 0x11343ef83530416 0xee1a282db0076 0xe0a02ec0a50441 0x1be2105c7df1582)) (q (w 0xe540ff420d8be2 0x191414d820a83ff 0x1ccc16b876c8417 0x87e06985768437) (w 0xdbc110c0c700a1 0xa3e1be840c84f3 0x14213cc36f04f2 0x87403a429381b6))) (q (q (w 0x10340d084bb0c8a 0xa5e13c84350836 0xdc434a82530d41 0x3ca14bc279052e) (w 0x16942c9854f0182 0x1ac425a864f0196 0x33c3a987570eb6 0xa5c13c88530126)) (q (w 0x9e414b80e1070a 0x884206409385a2 0x3cc0d0821c81e7 0x12d432282930e76) (w 0x24c28a84350836 0x8864a08694843b 0x145410e83710562 0x18e402840938126)))) (q (q (q (w 0x9e611a8253043b 0x103214bc36f0da9 0x24c13c80cf055a 0x15404581b2854b) (w 0x153c06580e30182 0x1d441f086570bbe 0x25e04b829b001a 0x25c30988370cad)) (q (w 0x25e0ac836f0e76 0x1d5a045c0c10115 0x1ac434a809705ca 0x6dc11a82a50e9e) (w 0xb9402240978126 0x25e0498097046a 0x25c06d829700a1 0x146049809704f2))) (q (q (w 0x1d5a049c36f0f21 0x882049c09306de 0x33c1474045808a 0x116049841b008a) (w 0x25e322820b15d1 0x3040a084cf135d 0x48c3d6875b04e2 0xb7c11e83330892)) (q (w 0x21343228797079e 0x48432685c10c86 0x26b41f087530b0e 0x193c2c981e5018e) (w 0x25e25d80970e76 0x30422187050c49 0x25c14f834f0ea6 0x26b43a985870242)))))))) (q (q (q (q (q (q (q (w 0xf843278593128e 0x12ec321884d03ca 0x38e1b8873a812f 0x99c312412393ea) (w 0xdc439d83410ae6 0xcb411e812303f2 0x26b44a380970d2a 0x1e5c3ef859307c2)) (q (w 0x484321884d0c8a 0x79425d864f0b0e 0x1143a9838d00a2 0xe402089cc812f) (w 0x9b40d188488073 0x24412d80391522 0x19143ef859300ba 0x193c2c3864d0b82))) (q (q (w 0xf454840398976 0x56401c80e28083 0xd9439d40398d2a 0x1a54196803906e2) (w 0x14425d86450fbe 0x250404b8045071a 0x14612982928073 0x3ca01cc0450072)) (q (w 0x20e43a540458126 0xdc0fb843902ba 0x1d0c112841b080e 0x9dc00382b50052) (w 0xe410682d1008a 0xe4377820c8053 0xba01bc0070052 0x6e2017c0b30206)))) (q (q (q (w 0x161c2b6820d0286 0xfc4e640458ea6 0xe0c069844302be 0x16941228239038e) (w 0x1704322864f0ada 0x28404784bb0c9a 0x8341c6875305ca 0x87a01fc0290072)) (q (w 0xa24047c26d04ce 0x2bac52d811903b2 0xfc572849306aa 0x1cec022802f0d62) (w 0x1f7c3cb80370ea6 0x193c32285a50ada 0xe4106838d0976 0x764427402f8052))) (q (q (w 0xde25b864f0b4a 0xe4106802f04a6 0xbe11080298052 0xbc15a80cf0819) (w 0x105443940298052 0x13b43d384ee805f 0xfe1c781f48073 0x2bec57782751515)) (q (w 0x1ecc2338abb0662 0x19143d088db0c86 0x1ecc07e4045898e 0x218204bc467109a) (w 0x1e8448340a18486 0x102c0fd40d38c8a 0x2941a081270586 0x9c418c40e38ab6))))) (q (q (q (q (w 0x304065851c81e7 0x1c3ad40fd8ab2 0x256432241038e96 0x48650884b9091e) (w 0x48e3ef87a10f25 0x49e17882f90749 0x12cc0a0c10f0441 0x5662f384fa8287)) (q (w 0x1e8432785a50349 0x57632687e70c8a 0x6420afc1770419 0x4bc10641778952) (w 0x5fa0d2c75d025f 0x1ce2056c0ad0266 0x26ec3ba874b11c6 0x642099c70b10b6))) (q (q (w 0xfc3974191894a 0x89201fc75d0eea 0x19410641b38fae 0x6e60a288dc80cb) (w 0x1e1a0b9c1730419 0x8c1464105820a 0x7de0068750838f 0x7e635882530545)) (q (w 0x2b14409871d1369 0x7d409f420b847e 0x87e18b8254827f 0x7d209cc00d0271) (w 0x46c00a407980f2 0x3e228800e802b 0x7a08dc18915ed 0x4ac106401f8136)))) (q (q (q (w 0x626218820c8257 0x83211cc4270419 0x10b4106423d8866 0x1be037820c848b) (w 0x832038c0710419 0x4b4106406b80d6 0x53e0a7820c825b 0x8320a8c1510419)) (q (w 0x28c10641a18342 0x5be0b7820c8147 0x8320b6c16d0419 0x5c4106417582ea) (w 0x66608a819882e3 0x17e02f82490c2d 0x19143d0842902b9 0x19343f383db0636))) (q (q (w 0x114422582a682bb 0x63e234818e841b 0x1a4a12ac7910ead 0x94c394425b84a6) (w 0x11602284ba84eb 0x5213bc23f15e9 0x3544d680ab04ce 0x160c3cf8939042e)) (q (w 0x560a281e50afa 0x2de05b812d033d 0x4b60af815702e5 0x6ba0abc33f06b5) (w 0x1892012c027004a 0x190c3ce878d01fe 0x66452d40ff8972 0x66c0af419995ca)))))) (q (q (q (q (q (w 0x110c0254195832a 0x156c24a818a8337 0x204c2b989d501c6 0x40f340a7814e) (w 0x2e00582ee81c7 0x223439082370415 0x1cc43628625135a 0x164c0f281110c76)) (q (w 0xb5432687e70c9e 0x62e25b864b0c5e 0xa1a0d7c1110e51 0x941b242378046) (w 0x1f7c3278587014a 0x66a13cc4b70c8a 0x1a0c137814b01a2 0x193c13c85930b4a))) (q (q (w 0x1d7c365814b896e 0x62e0c587610e7a 0x5b40ba812f086d 0x12544af881282db) (w 0x5b409d8217044e 0xa040e281d50c4a 0x280c137888d0e42 0x193c2c985a50966)) (q (w 0x19343f38643109a 0x12f4325862f05aa 0x5d4037867882eb 0x1b1439881a10c62) (w 0x5820bac18b0222 0x125424b8199034a 0x5b409d821703c6 0x18941448235038a)))) (q (q (q (w 0x193c2c985a50966 0x12ec32287970fbe 0x1bc13781a10e5a 0x1cf436586310cfe) (w 0xd4a037c18b02ea 0xe1a0b6c09b054e 0xf22037c4b300de 0x13542888303037a)) (q (w 0x1d4c0a586c882eb 0xabc3bd414b8002 0x29a0a5c06f0296 0x29240a681cd01a6) (w 0x193c2c385a50456 0x21842148643109a 0x1e843ef83490486 0x2c8c16584bd0c8a))) (q (q (w 0x52c25e86450f42 0x29c000872a814f 0x964065808a814f 0x4e0d080128117) (w 0x4c34a82810115 0x16942a781f90052 0x144426a864f0412 0x43a985890976)) (q (w 0xfea045c0a700de 0x174c4b281d500aa 0x7541fd40558c4a 0x15431285d30136) (w 0x12f432287a111f6 0x234026405589b6 0xa0406585770ae6 0x136123823b0182))))) (q (q (q (q (w 0x4c34a80550d91 0x13400089530e9e 0x254c3a780130d2a 0x404582cb0ea6) (w 0x136000872b014e 0x14439d405585c6 0x256c4ea80e88117 0x9a4247849306ae)) (q (w 0x6a432287a101fe 0x12d4321884d0576 0x256c23e8a1c811b 0x23424784930506) (w 0x1e8432785a501fe 0x12d4321884d0c8a 0x1cec04587490d8e 0x1aba046c7290e82))) (q (q (w 0x90c12087490c3a 0x77a046c08d046a 0xf84225846b1332 0x67a04dca25049e) (w 0x33c34981a1100e 0x8d404d873f025e 0x213402a82490476 0x191432187970f42)) (q (w 0x23404587490976 0x1ca43a187410e76 0x5ba026c06f009a 0x6c2bc40558276) (w 0x6e012865d003a 0xa2a037c33b1369 0x9cc134820b0016 0x223403785270096)))) (q (q (q (w 0x1f9c390864f0b4a 0x72c2b9404b8c9a 0x2fc062840300c2 0x3ac131801f00c3) (w 0x19142d287df013a 0x27425c89650c9e 0x7e25c864f0b0e 0x12e3a9804b0d91)) (q (w 0x43a680010972 0x1a5400f86c880df 0x43a982d106f6 0x7e03a806f009a) (w 0x74a045c2a114e1 0x1c8411886b10166 0x193c2d280010ea6 0x1b2425a864d0fce))) (q (q (w 0x190c42681a112be 0x4c3a783e10116 0x298c33e86450f2e 0x1d3425a864d0fce) (w 0x2241a5408b8002 0x22e038808a811b 0x22c34a80011281 0x43a8801f009a)) (q (w 0x172422884e6803f 0x4110408b8852 0x7e026801f06f6 0x1363ef87a111d5) (w 0x1d204dc9410391 0x43a6401f803e 0xb8401d8314814f 0xee00d83450536))))))) (q (q (q (w 0xa1401e818700f9 0x1a0c1378a030346 0x5ac0fa804a80fb 0x12e00f82390972) (w 0x4395803b0e9d 0x193c2c3804b0436 0x1f9c2e086450f2e 0xee0df84b90c9a)) (q (w 0x8e40ba816b0b11 0x400f84b10012 0x193c2c382910546 0x1622025c03b0972) (w 0x12c3a780290142 0x439584b90c8a 0x1844b2403b8076 0x1860b186c88097))) (q (w 0x286037837b0075 0x7fc15583c90385 0x16042c440c18a22 0x12c41f28a0b0182) (w 0x2400f82450002 0x183 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,8120885333),(1,220453289377796),(3,16979255381),(4,163),(5,3911115110478942519345),(6,2040039),(7,812186593374775202268135866417),(8,27649359913),(9,1031408433079156776),(10,11400565275743691907113),(11,113949818828330340369227838),(12,15975443376061955645460),(13,99143280947737883534860293),(15,1148544363044741160),(18,169329421623301),(20,139103523577929),(21,126037305659649701041479732),(22,4685909895568496910398),(23,4686022490508392906822),(24,70126146921143557438939268),(25,70126147164364328548991125),(26,4612172460519565484112),(27,8120877097),(28,9445872513899270996140),(29,77076843320706314369671208),(30,170428463489031),(31,76775202269742838554746965),(32,6287799535640337815085868449415172),(33,15385413301177452109876),(34,4686036011203215286359),(36,9076870068535266394247),(37,435581536382351178969479205344082837798916),(38,1878069769794977812),(40,16979533911),(41,69825901346857),(42,8560118009300697546791),(44,29059702844),(45,69822545371161),(46,12545173134338767101957),(47,572025878663061589),(48,47283026960404),(49,1878069767647240212),(50,84121834545192),(51,139096341798942),(52,15033171993),(53,84121834528808),(54,68725986926652),(55,123153423179829),(56,110511187370024),(57,9408979025201693687970),(58,1736788),(59,114860497212376374477234253),(60,572004987136761929),(62,96725503027933673049882655),(63,563003285104361501),(64,93694924242954495826575381),(65,53171270019373130313200885239491387398),(67,186922681139219),(69,14611532742962956582972),(70,671105072075997269),(71,6003855708034443660023908958093316),(73,15101239416),(75,1860056472005099558),(76,119996218102225134472544261),(77,116558434082902),(80,77076843109037131883257896),(81,136901613223976),(83,123153423269973),(84,25388475337673277540712452),(85,162734633459748),(86,828752501658509364),(87,213862125658156),(88,193520556761167),(89,86321931657268),(90,9372085527150213128245),(91,6936804518167793008680),(92,69827109331030),(93,436900845800882217),(94,1819630179841818677),(96,42373787594580527844332732936798666777),(111,767606847874518218509843103762),(113,109959283744853),(115,69827109240873),(116,4612176960270029504558),(118,69827109330975),(121,207266465685557),(122,3579091721651921043476),(123,262470492369558262365773406226),(125,562997787881807901),(126,19663101956),(128,572025880273862743),(129,139654957006974),(130,628948497785503313639512809534),(131,495455339148984400),(132,175930383704093),(133,4021845121114304888878),(134,54500497985452321684511886752537001990),(135,10268639318),(136,8120967241),(137,10469695516),(141,32947139699609123953262641),(142,1657500592115269677),(144,563016481123246148),(145,1878069771338686532),(146,10773132750418941878276),(147,1008927826794635420),(148,15385629518489786687541),(149,95118829191208),(150,70126183868674899044253736),(151,125905154768936),(152,4612122919274396909628),(153,76775202215699644704301116),(154,210015244501039),(155,563003286044237884),(156,9445881521099935301838),(158,4612064349935225765912),(159,68177841971287),(160,983126),(161,2039894),(163,110508972343320),(164,128462463042712374295805999),(167,96218475716648),(168,127005338427432),(169,9334881261495541506100),(170,16711950423),(171,307042076661112990063823233068),(172,4686022494357153251390),(173,436900846740611092),(174,1697925785505751100),(175,8560118009300698333224),(176,846777896962129972),(179,1139536058171293783),(180,3911115115426879209476),(182,6896821480613528051195099176181781),(184,8560081975006121230376),(185,8560118003803140194344),(187,1022420481855356980),(188,14227791956),(189,307041168527758110209454997532),(190,881443836964103230413219414052),(191,828760198978109492),(192,102266259734690),(193,1139511871331786804),(194,1387141674136117293),(196,136904835899432),(198,1860055372158091323),(199,1657384043413102665),(200,1130506872912248884),(202,8744801627218558124072),(203,15033172055),(206,611612505554079163135789662260),(207,846777896022474804),(208,101715093651496),(211,1878069768117198884),(213,193520556826703),(214,12550823988),(215,954873080286290004),(216,138555177050236),(217,64077754453055355923103817),(219,139100905775156),(220,31132791662929753703522312),(221,1035883995898568791),(223,1835104),(224,55617007907890002828402740),(227,3099219652964190953478),(231,10773348923201055662093),(232,1783483730783207455),(235,69822545371156),(238,1072094460589134898324782170136),(243,109959283744854),(244,9445872477611964604468),(247,1139514621251829812),(248,1022420481855488052),(249,841883855432524205103840960532),(250,8322211925),(251,16710942806),(258,1144030862041358423),(259,1022418281489924148),(262,11954053169645426876420),(263,6789068420597563564084),(264,1148557008704381135),(265,222122824515644),(268,9334881253798960111668),(270,139102448984124),(271,139103657689190),(272,1245270),(273,202317387915312),(274,116556286443604),(276,25503432811),(278,139652204839033),(279,1585320400450560031),(280,11806393638217872670749),(281,27448238084),(283,32040223852353383504846869),(284,128108608659496),(286,128108474212392),(290,128108608430120),(293,130870131137938629734080550),(295,1612345298226176079),(296,1445725305884565583),(297,14295179351),(298,2031736),(299,8458074321772828756794144199131180),(301,684613669652955160),(302,572024780023980070),(303,572017632728301606),(304,812186592452325406393152118854),(305,1387155418434150425),(306,812119798821158333965584760848),(309,69827176489001),(314,900786451766739016),(315,175926021627949),(317,3800466180030908219465),(318,69827109380183),(319,1616862093603823717),(320,991279),(327,1139547610023624728),(334,1035886744006369328),(344,16644743255),(345,454892702778335261),(347,7379269639967642918941),(350,16711753752),(355,33550864658584844682444804),(356,13422485576),(359,69827377963116),(361,136904297865240),(362,202323562160225),(366,59378997100592),(371,1878069770868924469),(374,8523817001),(377,9798992004),(379,3800421139086362353732),(381,1720444883154100286),(383,1783634381123854382),(388,4612231009513341788220),(390,572010482547023901),(395,139103656943718),(396,1697926886896156725),(398,563017580701925422),(401,1860056470931497033),(403,1842030525603495980),(404,33249260505570787199418406),(405,4686036001307274756144),(407,1148557009912299708),(416,1787975784867209222),(429,37480722248671019093557292),(449,1878056575655551012),(456,3984960646211441074212),(457,139102449270812),(469,47834460495897),(481,8523849757),(485,5608373194544170369048),(486,136903425425432),(491,572025879065493552),(505,792319407985621443576091508767),(506,139648178307159),(507,15385147562958229413908),(508,702645110525304853),(513,218255138693124),(514,1144050659022061655),(521,2576128491667288976621953020477446),(525,139104865648760),(527,69294386217543248898783177144820924466),(528,114852638899383930502725678),(545,222652312633348),(547,1878069769795043388),(558,76170813038785297184989271),(560,216055242866692),(561,1751958533056086060),(572,1751958535203831884),(575,123324453689196429395632209),(578,563005485268672541),(580,194072191590460),(588,11363649242107861958661),(589,53332421566534),(591,3579091735399373602836),(592,463924093302210607),(593,940940827135494306750597283869),(607,13208440770560342548553),(608,572025880273756247),(617,15301640279),(623,1139534415615606870),(624,208915598770235),(641,1585377026507464776),(646,15237474527328594370598),(654,213856219611140),(656,1769972933713313868),(659,1824016129241759820),(663,1878069768117198868),(664,563005484597682249),(667,176478864670768),(668,4058770141607283261478),(677,3449113),(679,3547417),(683,3547421),(685,3252517),(691,3449129),(694,3547433),(695,224307217989731),(697,1783483730447679532),(698,1896082519909613618),(703,1589839391965487124),(707,3547445),(708,2064508),(713,3547447),(715,1612345298226036777),(722,3547457),(723,3252549),(734,3449161),(735,3481929),(736,3514697),(740,1783483732595425356),(748,1603350193733673028),(759,6247244619348885847475056300572676),(774,1878069770868924484),(791,3481969),(796,8120664095),(799,16643981337),(800,210015244501051),(804,1024045),(808,29059178537),(820,563003284903239740),(881,53332622688273),(887,116556353404969),(889,110628150043578852197384245),(898,1819512527668027438),(906,210015244730462),(909,1720444883154198590),(910,1837526928593731665),(912,193520556793887),(960,980480551374920169679061950533),(968,16643981399),(971,3416421),(974,3383639),(975,3383607),(976,3416445),(977,3121505),(981,1720444884832018494),(984,572025880273731646),(985,3383679),(987,3121521),(989,1148557009912430812),(991,84120693276744),(992,65976335400984),(994,65977140707352),(998,16643711061),(1002,3137889),(1003,572013784035156041),(1007,3416405),(1011,3514721),(1013,176478126587984),(1023,1148557008301686972),(1025,126458065109075),(1026,32040334685963855613001801),(1030,3023207),(1033,32039854985043497118449708),(1035,1116958684795764784),(1037,833250049474854952),(1044,110511187230806),(1051,3514709),(1062,3383655),(1065,1148557008301629628),(1070,4612235510914549719069),(1074,21475328041),(1075,170432825540646),(1080,279249567927812104),(1094,23623114829),(1100,563017030140821564),(1101,1245208),(1122,262470492369558265114686693382),(1123,563009333559427132),(1125,1540282755446382662),(1126,15435874391),(1137,1531279404348096585),(1138,27918999649),(1144,17046683673),(1146,21476286526),(1151,229256563826724),(1155,25502392379),(1160,59380138115120),(1168,32644723813294625893433412),(1174,900773258164101192),(1176,13422362649),(1179,1245271),(1181,208928685137965),(1182,8523530303),(1183,1878069770868924493),(1184,704537),(1185,9445881522749001547966),(1186,25),(1190,1261048031395127301),(1200,2040021),(1205,17046683735),(1219,572024229194088508),(1221,4612235513113841639501),(1228,208915598770267),(1255,4686035998008270037021),(1256,4612122919273994035229),(1278,66524614664230),(1281,21475229727),(1287,175930249560117),(1297,210015244730478),(1305,175930383761456),(1306,175926021685289),(1307,202317522141225),(1308,208915598770229),(1319,208915598884941),(1320,1842018980395655174),(1321,1711437685778194461),(1335,68725181423636),(1342,14315123789751604518916),(1348,30830486416546749686530052),(1355,136894969708568),(1360,1657385142522028080),(1362,136905774579814),(1363,32039854985043494433767428),(1369,14610298741271156154444),(1377,1603336999258267693),(1386,186922815889476),(1387,193520556818505),(1392,572025879065829446),(1395,193520556793943),(1398,193520556679241),(1399,210015244632123),(1404,1787968085936906244),(1413,1531270607449260037),(1416,202316515500080),(1425,208915598762037),(1428,1387164214124453908),(1433,1333091880732368901),(1437,1387137825308483604)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2751906 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x16943a9804b0d91 0x17400084bd0c9e 0x161c3ef82631652 0x1d3c25e864f0c8a) (w 0x28434a809d0182 0x1bc000803b05a2 0x60423b80488077 0x5dc0d6812b05e6)) (q (w 0x54c0c18219016e 0x68425881b70166 0x112414a81208093 0xf9409783ff0802) (w 0x1760d681608097 0x22341ea81ab0461 0x12e11c804a80df 0x11e423181cd0445))) (q (q (w 0x139c56181250ab2 0x112c1f580271332 0x1a6449f88ff0c1a 0x1e8411489070f2e) (w 0x11fc0b6409d89b6 0xc9c0f988130b4e 0x1dc49d833b05fe 0x169404e83db0502)) (q (w 0x1f9c3ef864f0a9e 0x241c325862f0c9a 0x12e432287a10452 0xa54091407789b6) (w 0x7d40f3409d8892 0x1bc39086c88143 0x16943a980490d62 0x12e432687e70c9e)))) (q (q (q (w 0x16240508221048a 0xec00f800903ea 0x1be000874e8093 0x684225808d041d) (w 0xb44025806f00ee 0xec00f804901c6 0x8d410e4049814e 0x7c10884df0ffe)) (q (w 0x882025c0490002 0x1be000803b0026 0x8c09280fd0d29 0xfdc12383831036) (w 0x12dc32283090056 0x1cac1bd809a8047 0x1bc3a7803b0046 0x124000804b0b12))) (q (q (w 0x223405882308047 0x8c03a402b95ce 0xee04880868047 0xda019c1f10065) (w 0x2ccc58540498002 0x8a037c08f0097 0x1bbc01140778092 0x2bc53e402380ee)) (q (w 0x21e38285ee80ef 0x1f9c124815d07a9 0x94230408d8c9a 0x37c040854506ca) (w 0x9601d81e5007a 0x250a016c3b50059 0xf64232860500b2 0x264201403b820e))))) (q (q (q (q (w 0x1f9c11785c9017e 0x283c2cf85a30a96 0x63c2d3800e80b3 0x75400581d10572) (w 0x16942de862f0516 0x9a430285fd0bfe 0xd14121805907b2 0x3a429b83f2801f)) (q (w 0xedc13982690016 0x3e1a2800f00b2 0x1b1a02cc1890985 0xc343674081827a) (w 0x2662338158811f 0x7ba04dc0090301 0x240e040a18012 0x260048072814f))) (q (q (w 0xa12039c24d1131 0x169429781a7046e 0x19241ed86050bf6 0x23c35b40af8486) (w 0xb041df802e811f 0x1694109402f898e 0x294c3d18ad6817f 0xf44244827a8183)) (q (w 0x2c404540c5868a 0x111c41b85fb0cc6 0x1fac084408b95aa 0x27c2668aa68197) (w 0x75c4c38251067a 0xec412081090196 0x32e06e80d504e2 0x2be1a28485015d)))) (q (q (q (w 0x156c10181cf01f1 0x110c2b9809f0932 0x374136826703aa 0x84c142828b01aa) (w 0x18142d285870aae 0x794120834507b2 0x45c05586f2813f 0x2bb4290835b0c46)) (q (w 0x159c31787e71542 0x168c03f82dd0f3e 0x7642cd859f0b42 0x9041a288650566) (w 0x13242ba407f83ca 0x92c544871d0812 0x199432f80dd0466 0x28e446580b107a2))) (q (q (w 0xb9c22585e30bf6 0x244121835103ca 0x2c60fa8a6f014a 0x147451c85a90419) (w 0x29406c87a1088e 0xf540ad85fb0122 0x6e2048c1f50486 0x1f5c35640d38576)) (q (w 0x1caa06cc6b70d72 0x3063ad86b10182 0x16c34e80cb0d21 0x50c0df80d907ea) (w 0x1ce202dc255001a 0x9344e7877d018a 0x95400680c101b2 0x1cac1a280728197)))))) (q (q (q (q (q (w 0x3041d884c70d62 0x1172060c75b0eb2 0x95400683b10196 0x1f5c04740c18182) (w 0x46c250408f801a 0xebc265831d08a2 0x32c24d8073118e 0x1e2415d83450482)) (q (w 0x3043be87830e72 0x30612a800d01b2 0x23e087808f04a9 0x95404783770205) (w 0x23c15b8738811f 0x954006810f01b2 0x16c08781970182 0x95449b814280b7))) (q (q (w 0x4e41bb8126811f 0x30626a850f0012 0x2ec04f83770e85 0x16c12080c1074e) (w 0x9540a1808f000e 0xb2412a81430226 0x1e0df82550286 0xd141ed824d0afd)) (q (w 0x23e08783f90eb2 0xd140398441015d 0xebc03f40738b12 0x76405d829d0752) (w 0x954006824100e6 0x1c047805b09ea 0x16c08986b080b7 0x17ec33284a280b7)))) (q (q (q (w 0xebc03180190b3a 0x6604a87330752 0x80407c80210005 0x3bc2c385570aa6) (w 0x132c06180cd0192 0x217407a86050922 0x25400c83d5026e 0xe126872b0d22)) (q (w 0xc49689d10f7d 0x16c39587370d5a 0x51a001c1bf000e 0x50400180cf03ea) (w 0x33c07d8146800f 0x1e0a080070006 0x661d583730d5d 0x6412a837f0d09))) (q (q (w 0x1c358800304aa 0x1e08786948007 0x33c04a824100c1 0x861b7828e8033) (w 0x1c00182d304a9 0xdf434240198032 0xc12a86b1019e 0x253422140038032)) (q (w 0x16942a780bd0186 0xec406683d90c0a 0x112401d4019868a 0x243dd8235074e) (w 0x2a943be850f065e 0x343bb83450032 0x641b987308033 0xddc34d4019801a))))) (q (q (q (q (w 0x1dec1cf80190077 0x50a00cc00d0ebe 0x18612a805b819e 0x261cf80090db1) (w 0x16f410a86e304c9 0xd142fc85fd0a1a 0x36c00483a707b2 0x7d43e083450fae)) (q (w 0x95400181430032 0x1a8a004c061037e 0x954030800906ee 0x954006803a8013) (w 0x18e0fa87c08033 0x1ce12a814300c2 0x2a42218b3b010d 0x54194805708d6))) (q (q (w 0x51406e80d301aa 0xa741a282bb03b2 0x3c4006801900e6 0x9540a181f50006) (w 0x1840df800903b2 0x50c0fa81788013 0x82004c00904aa 0x95400481b100c2)) (q (w 0x1b241d6800e8013 0x343a8875306ba 0x90c395866904aa 0x3c36440158012) (w 0x1cac3348015026e 0x95400687530ea2 0x3e004824306ba 0x5659187b705a9)))) (q (q (q (w 0x9541b980cf001d 0x93c406818e801f 0x3e00780688033 0xaec13080bf0b85) (w 0x2acc2d385270486 0x90c1d783a900da 0xd741e54021868a 0xddc00180f10012)) (q (w 0x6ea007c00f04aa 0x24c0074057801a 0x1e7407b836c801f 0x17ec2fc8085088e) (w 0x15c56b8131093e 0x1d044018731068a 0x3c12a800d0eee 0x1c0df80090486))) (q (q (w 0x84062405780c2 0xd1400a88050486 0x1c0df80090592 0x5a2010c05700c2) (w 0x248401a829f0532 0x112c15d83450032 0x56004801507c2 0x28e433187e70a05)) (q (w 0x15c010844b002a 0x18400381bf0012 0xc0788080802b 0x29bc001c009001e) (w 0x2c2007c00900c2 0x1b415340198f02 0xd042d7808b0032 0x90c16880dd14a2))))))) (q (q (q (q (q (q (w 0xc00780a50012 0x5403081bf000e 0x3e1d980908013 0xc00786d10011) (w 0xb4403081bf000e 0xdf43494003802a 0x50403082d28013 0x444001c2550006)) (q (w 0x5618b877a801f 0xf404182810005 0x794433827104ee 0x12d432785930b4a) (w 0x412d40198006 0x8fc0c28a328043 0x164c02089fc806b 0x10600184bd0c9e))) (q (q (w 0x15e39581f50e51 0x40a030c13f0ea5 0x9d439540698046 0x1ce011874a80db) (w 0x251400180210441 0x1d6c1b8802280ff 0x20e49e83188103 0x1fa00cc7530031)) (q (w 0x64040408586e2 0x663a6807f0006 0x20600c8085032d 0x12e405a83190b11) (w 0x204011874b04e2 0x233400c80030002 0x94c00140198032 0x164c03e86c88103)))) (q (q (q (w 0x1d4c25c864f0b4a 0x21600184070102 0x3840fd81c703f9 0x21e0f280dd00fe) (w 0xd4409488e3007d 0xf3c260874b0e72 0x12e432287df0046 0x20c3ad403f8006)) (q (w 0x6425c8023007e 0xfe0018085080e 0xfc12182390265 0xfe00180850046) (w 0x35400d81350081 0x193c2c380190762 0x19342e086430f66 0x6e13880030972))) (q (q (w 0x9c400d80250e75 0x162402b810301da 0x8c03f80e1007e 0x1f7c32785870b26) (w 0x101c00c84b90c8a 0x8b200dc003010a 0x12e407980030046 0x23d40b840258006)) (q (w 0x4ec39d81dd022a 0x1f41388867002e 0x942c480610206 0x164c00d8071048a) (w 0x38425c864f0b4a 0x8c203801900fe 0x5e00181e5010a 0x3e040800f0e55))))) (q (q (q (q (w 0x3c03f83710e99 0xdd403f400f8102 0x90c043400f801e 0x7c20280010786) (w 0x12e432785870966 0x660018017001e 0x5c007801f0409 0x9f4001401b8006)) (q (w 0xc00b8019002a 0xd041b040158036 0x1eac577848f0ae6 0x19143ef875308ce) (w 0x1ecc0a485a5006a 0x192c3a881e50c86 0x1d6c1388593007a 0x193c2c38017003e))) (q (q (w 0x5439d80030972 0x19441164015801e 0x12dc327800f0046 0x1b2001c003002a) (w 0x6fa007c35d0222 0x3e1ba800f06e2 0x3c1bb8791021d 0x3c1298694801f)) (q (w 0x561298940801f 0x3e4b08255001e 0x5e00180a300b1 0x4e00180130d29) (w 0x1b5200cc1f107fd 0x107a00dc0db0982 0x131c21081eb06d2 0x1ec452783bb0f42)))) (q (q (q (w 0x11432287a1098e 0x11bc25b86430646 0x9ac34d401f8202 0xbcc035812c804b) (w 0x28402e809a806b 0x57c0b981e9029e 0x28201ec00300ca 0x1ac05b817302a2)) (q (w 0x2b401e82f3006a 0xdc009403d8006 0x9ac0a2825c806f 0xb1c207403f88ce) (w 0x2ac24a801d0822 0x1e7c4268567042e 0x166c2cf80d701a2 0x7641378a0310e2))) (q (q (w 0x20a4350401d828a 0xd1440b4041806e 0xdc0ec80410e6a 0x8f40d740378026) (w 0x3c2c481f5007a 0x130400181a1025e 0xf60078023040a 0x146401e82ed0409)) (q (w 0x3c0118037079e 0x7d201ec0370042 0x65400c404180be 0xc097815f0326) (w 0xea402788c48033 0x9ec06982f7075e 0x1e42022c34506a2 0xde4a28037007a)))))) (q (q (q (q (q (w 0xf6200809d07fd 0xda019c033033d 0xca027c00f079a 0x25a019c003001e) (w 0x1a02bc271028a 0x13c01b84b303ea 0x17615e803680b3 0x39402688e500f5)) (q (w 0xc40d6817f0112 0x11c053809b03c2 0x57c00c8173036a 0x2b401a800500ca) (w 0x624051812f001a 0x81a002c003006e 0x17ec01e804d0112 0x14348834507b6))) (q (q (w 0x28c0c48033046a 0x160018037025e 0x1b1436786d10089 0x74362401981b6) (w 0x15bc2ba401d8e62 0xc9c0f683550156 0x1374136806f00ee 0x2194144804b120e)) (q (w 0x16942b687df0f42 0x18142fd85fd0876 0x7641a283db1222 0x72018c0030c92) (w 0xf9c01881d90032 0x16402e8005001a 0xca002c04f006e 0xc09780a30312)))) (q (q (q (w 0xdc02d80048033 0x760fa8142800b 0x5ea018c003036d 0xc0ce40338006) (w 0xde0018218806b 0x2ca01ec0030085 0xc05140438006 0x11e001812e808b)) (q (w 0x642025c0030341 0xc095404d8006 0x47458881568007 0x18a451b8483099a) (w 0x119c029826b0b36 0x13e0ec827100ae 0x1d2029c005037d 0x25040094057801e))) (q (q (w 0x1f12009c0570002 0x106a02cc013000a 0x95202dc589003a 0x71402a40138026) (w 0x4c1bc893080ab 0x39c02cc05300b2 0x89202ec0570002 0x1d5a01fc00f007e)) (q (w 0x18fc3e2405f83ee 0x14c1bc805d000a 0x1cd4006873080c3 0x16c263826b00c2) (w 0x3c02e8059007e 0x9c402a825e807f 0x1a6c02ac46707ae 0x12cc02a805e80b3))))) (q (q (q (q (w 0x162402c80cf008a 0x8d400b837d0a2a 0x6240228019006a 0x3c0238013001a) (w 0x4e01f82d100a6 0x5e00982ed0ead 0x40400f84f70e29 0x1d0c2c487b3098e)) (q (w 0x12f400080510c86 0x6601f800f07ce 0x1ecc38a841306bd 0x35406e84c706a2) (w 0x104c2df810c803f 0x1c542ed83bb06d6 0x1dfc00887b3003e 0xfc03c8271098e))) (q (q (w 0x1d1c20d85890026 0x35406e800f0032 0x13c10f4011802e 0x4400683e70b12) (w 0x5e007803f0026 0x14c006837d0049 0x5c0098011098e 0x460088143019e)) (q (w 0x1d6a009c0730e8d 0x663ab80178046 0x1d5c008800f002d 0x4400780130f9a) (w 0x6fc0aa80068023 0x251400884b3000a 0x1624034805a800b 0x5e01186d48023)))) (q (q (q (w 0xe200fc0b90e99 0x12c01b804d0006 0xe00280310086 0x961ec87d50c81) (w 0x7e0a1801f0ead 0x1dc40b384c10b11 0x1043494031800a 0xde067801e806b)) (q (w 0xe600f825300c5 0x122c1f782990015 0x1c5438d848d0216 0x17fc3cb87b30c5e) (w 0x9423785fb0bf2 0xd14082802d07b2 0xc4129877f0072 0x7c13883b109ea))) (q (q (w 0xcc51a400b806e 0xe4c0be80030232 0x1c5438d802b091a 0x1f9c09a82fb0c82) (w 0x19342d287970f66 0x12e432786450c86 0x1d0c13880370042 0x2c3a385890e7e)) (q (w 0x7d427a85190762 0x7a001c005003e 0x1f02001c0030036 0xd74259801f0fae) (w 0xdc001800d0076 0x6cc02087288017 0xdc01a837f0082 0x2c00184b3003e)))))))) (q (q (q (q (q (w 0xc0cb801e8007 0x1434c83710007 0x6e00280288017 0x7e001837b0d29) (w 0x1624001801b0e55 0x112c167401b803e 0x6c3a78007003f 0x12cc003401b800a)) (q (w 0x1b24063801a8043 0x6c03385888037 0x1cfa012c01b01b6 0x1400d80010016) (w 0x2e00f80248003 0x6c00580cf0001 0x174401384608003 0xd3406a85d907e2))) (q (q (w 0x19ac0ed898b0f2e 0x9c4511832b0132 0x112c2638003079e 0x12fc1f08467005e) (w 0x6c57082c504fe 0x1b5406d801a8017 0xdbc001401f8002 0x243a34025803e)) (q (w 0x400d800303ea 0x14269801a8003 0xe1be80028013 0x24001800b0d35) (w 0x7c012800d0002 0x4067801a8003 0x1406d874e8003 0x1a52001c0050d9a)))) (q (q (q (w 0x43ad40098096 0x79c1ba86948017 0x214c3ad401b837e 0x1b2431c82350036) (w 0x162415887570002 0x6c00880128037 0x8c47840118002 0x4e0088001002a)) (q (w 0x46009863f0021 0x23435880430079 0x191434a80090022 0x62004c003096e) (w 0x1a54004874d06e2 0x44b540098002 0x94c004400b8016 0x2504004c00b0046))) (q (q (w 0x1d5c004c009019e 0x84004c0090f22 0x4654b80088017 0x24008837702f1) (w 0x1600284d28023 0x7d400285310591 0x241bf80110016 0x15a002c9451136)) (q (w 0x43c380050092 0x3c06d80188013 0x2be42cb40018002 0x159430c80d502ca) (w 0x46408f82570ae6 0x14e423584690722 0x1422583e1028a 0x63432c400b80ae))))) (q (q (w 0xd441f0800b09c2 0x15c002844b03b2 0x40078016800b 0x233402f40018012) (w 0x36c36880048013 0x400e84b3021e 0x12005c0570006 0x12cc4a280070d3a)) (w 0x2c02b8001003a 0x12cc00680090006 0x2 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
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
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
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
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h11 h16 h27 h28 h32 h33 h44 h46 h52 h56 h58 h59 h64 h79 h107 h108 h122
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u75 := (R u11 Z512 11)
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2751906 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z1313 u58 58),(R Z2591 u122 122),Z3762⟩,⟨Z404,(R u32 (R (R Z1627 u16 16) u28 28) 32),(R (R u56 (R Z2880 u52 52) 56) u64 64),Z3916⟩,⟨Z814,(R u37 Z1906 37),Z3239,Z4028⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u108 (R Z2270 u107 107) 108),Z3566,Z4158⟩⟩,⟨⟨(R u1 Z41 1),(R (R Z1441 u91 91) u96 96),Z2644,Z3816⟩,⟨Z477,Z1729,(R u121 Z2939 121),Z3937⟩,⟨Z901,(R u37 Z1970 37),Z3319,Z4086⟩,⟨Z1129,Z2375,Z3617,Z1129⟩⟩,⟨⟨(R u1 Z104 1),(R u32 Z1512 32),(R u37 (R u21 Z2720 21) 37),Z3854⟩,⟨(R u27 (R u11 Z515 11) 27),Z1782,(R u108 Z3097 108),(R Z3964 u79 79)⟩,⟨Z943,Z2024,Z3418,Z4117⟩,⟨(R u85 Z1168 85),Z2400,Z3658,(R u85 Z1168 85)⟩⟩,⟨⟨Z164,(R Z1548 u96 96),(R Z2802 u120 120),Z3877⟩,⟨Z565,(R (R Z1844 u44 44) u52 52),(R (R Z3180 u58 58) u64 64),Z3996⟩,⟨(R (R Z1011 u28 28) u52 52),(R (R (R Z2140 u44 44) u46 46) u58 58),Z3505,Z4135⟩,⟨(R (R Z1232 u96 96) u120 120),(R u57 Z2490 57),Z3716,(R (R Z1232 u96 96) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R Z1337 u122 122),Z2610,Z3774⟩,⟨Z459,(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),(R (R u56 (R Z2884 u52 52) 56) u64 64),Z3921⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1932 101),Z3260,Z4038⟩,⟨(R u21 Z1080 21),(R u37 Z2287 37),Z3572,Z4167⟩⟩,⟨⟨(R u65 Z63 65),(R u21 Z1456 21),Z2681,Z3826⟩,⟨Z481,(R Z1737 u33 33),(R u121 Z2943 121),Z3943⟩,⟨Z908,Z1983,Z3325,Z4103⟩,⟨(R u21 Z1140 21),Z2383,Z3632,(R u21 Z1140 21)⟩⟩,⟨⟨(R u65 Z130 65),(R u32 Z1516 32),Z2753,Z3861⟩,⟨(R u11 Z519 11),(R Z1788 u33 33),(R u57 Z3111 57),(R (R Z3971 u79 79) u107 107)⟩,⟨(R u27 Z954 27),(R u56 Z2030 56),Z3433,Z4122⟩,⟨Z1188,Z2411,Z3665,Z1188⟩⟩,⟨⟨Z178,(R u32 Z1556 32),(R u56 Z2812 56),Z3881⟩,⟨(R u108 Z610 108),(R u37 Z1879 37),Z3199,Z4002⟩,⟨Z1017,(R u11 Z2183 11),Z3512,Z4140⟩,⟨(R u57 Z1245 57),Z2547,Z3722,(R u57 Z1245 57)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u27 (R u11 Z1353 11) 27),(R (R Z2618 u52 52) u59 59),Z3780⟩,⟨Z469,(R u101 (R u65 Z1703 65) 101),(R u57 Z2925 57),Z3928⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1938 101),Z3293,Z4042⟩,⟨(R u85 Z1103 85),(R u101 Z2304 101),Z3578,(R u85 Z1103 85)⟩⟩,⟨⟨(R u65 Z68 65),(R u85 Z1481 85),Z2688,Z3830⟩,⟨Z496,Z1758,(R u121 Z3036 121),(R Z3951 u107 107)⟩,⟨Z925,(R u101 Z1997 101),Z3333,Z4107⟩,⟨(R u21 Z1144 21),Z2388,Z3644,(R u21 Z1144 21)⟩⟩,⟨⟨Z154,Z1525,(R u56 Z2767 56),Z3866⟩,⟨(R u27 (R u11 Z524 11) 27),Z1818,(R u57 Z3124 57),(R Z3975 u79 79)⟩,⟨Z969,(R u57 Z2067 57),Z3445,(R Z4126 u107 107)⟩,⟨Z1194,(R (R (R Z2456 u44 44) u46 46) u64 64),Z3690,Z1194⟩⟩,⟨⟨Z187,(R u32 (R u27 Z1560 27) 32),Z2824,Z3885⟩,⟨Z671,(R u101 Z1889 101),(R Z3209 u122 122),Z4017⟩,⟨Z1038,(R u108 Z2262 108),Z3519,Z4145⟩,⟨(R u121 Z1271 121),(R (R Z2563 u52 52) u58 58),Z3752,(R u121 Z1271 121)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z1434,Z2639,Z3786⟩,⟨Z473,Z1724,(R (R (R u57 Z2929 57) u58 58) u59 59),Z3932⟩,⟨Z896,(R u37 Z1959 37),(R (R Z3315 u96 96) u120 120),Z4049⟩,⟨(R u85 Z1108 85),Z2367,Z3613,(R u85 Z1108 85)⟩⟩,⟨⟨(R u1 Z91 1),(R u32 Z1503 32),(R Z2696 u120 120),Z3835⟩,⟨Z501,Z1771,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z3960⟩,⟨Z932,(R u56 Z2017 56),Z3341,Z4113⟩,⟨(R u85 Z1158 85),Z2392,Z3652,(R u85 Z1158 85)⟩⟩,⟨⟨Z160,Z1543,Z2778,Z3873⟩,⟨(R u11 Z530 11),Z1831,(R u121 Z3150 121),(R Z3980 u79 79)⟩,⟨Z989,(R Z2086 u33 33),Z3488,(R Z4131 u107 107)⟩,⟨(R u56 (R u32 Z1200 32) 56),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3710,(R u56 (R u32 Z1200 32) 56)⟩⟩,⟨⟨Z391,(R u27 Z1571 27),(R Z2855 u120 120),Z3906⟩,⟨(R (R Z697 u16 16) u46 46),(R u101 Z1895 101),(R (R Z3232 u59 59) u64 64),(R Z4024 u107 107)⟩,⟨(R u21 Z1044 21),(R u108 Z2266 108),Z3525,Z4151⟩,⟨Z1305,Z2580,Z3758,Z1305⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),(R (R Z1314 u28 28) u58 58),(R Z2592 u122 122),Z3763⟩,⟨Z405,(R (R u32 (R Z1628 u28 28) 32) u64 64),(R (R u56 (R Z2881 u52 52) 56) u64 64),Z3917⟩,⟨Z816,(R u37 Z1908 37),Z3242,Z4031⟩,⟨Z1076,(R u108 (R Z2271 u107 107) 108),Z3568,Z4160⟩⟩,⟨⟨(R u1 Z43 1),Z1447,Z2645,Z3820⟩,⟨Z478,Z1730,(R u121 Z2940 121),Z3938⟩,⟨Z903,(R u37 Z1971 37),Z3321,Z4088⟩,⟨(R u21 Z1130 21),Z2376,Z3618,(R u21 Z1130 21)⟩⟩,⟨⟨(R u65 Z117 65),(R u32 Z1513 32),(R u101 (R u85 Z2736 85) 101),Z3858⟩,⟨(R u11 Z516 11),Z1784,(R Z3100 u122 122),(R Z3968 u79 79)⟩,⟨(R u27 Z944 27),(R u56 Z2025 56),Z3420,Z4118⟩,⟨(R u85 Z1170 85),Z2401,Z3660,(R u85 Z1170 85)⟩⟩,⟨⟨Z172,(R Z1550 u96 96),(R Z2803 u120 120),Z3878⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),(R u108 Z1859 108),(R (R (R Z3181 u46 46) u58 58) u64 64),(R Z3997 u107 107)⟩,⟨(R (R Z1013 u28 28) u52 52),(R (R Z2141 u44 44) u58 58),Z3508,Z4136⟩,⟨Z1235,(R Z2511 u33 33),Z3718,Z1235⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z1338 u122 122),Z2613,Z3775⟩,⟨Z460,(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),(R (R u56 (R Z2885 u52 52) 56) u64 64),Z3922⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1934 101),Z3262,Z4039⟩,⟨(R u21 Z1081 21),(R u37 Z2290 37),Z3574,(R u21 Z1081 21)⟩⟩,⟨⟨(R u65 Z64 65),(R u21 Z1462 21),Z2682,Z3827⟩,⟨Z486,Z1750,(R (R u121 Z2945 121) u122 122),Z3944⟩,⟨Z920,(R u101 Z1985 101),Z3327,(R Z4104 u107 107)⟩,⟨(R u21 Z1141 21),Z2385,Z3635,(R u21 Z1141 21)⟩⟩,⟨⟨Z141,Z1518,(R u56 Z2764 56),Z3862⟩,⟨(R u27 (R u11 Z520 11) 27),(R Z1791 u33 33),(R u57 Z3112 57),(R Z3972 u79 79)⟩,⟨(R u27 Z956 27),(R u56 Z2031 56),Z3434,Z4123⟩,⟨(R u32 Z1190 32),Z2416,Z3668,(R u32 Z1190 32)⟩⟩,⟨⟨Z181,(R u32 Z1557 32),(R u56 Z2813 56),Z3882⟩,⟨(R u108 Z611 108),(R u37 Z1880 37),(R Z3205 u122 122),Z4008⟩,⟨Z1020,(R u11 Z2188 11),Z3514,Z4141⟩,⟨(R u57 (R u27 Z1248 27) 57),Z2551,Z3724,(R u57 (R u27 Z1248 27) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u27 (R u11 Z1355 11) 27),(R (R Z2619 u52 52) u59 59),Z3782⟩,⟨Z470,(R u101 (R u65 Z1704 65) 101),(R u57 Z2926 57),Z3929⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1939 101),Z3296,Z4044⟩,⟨(R u85 Z1104 85),(R u101 Z2307 101),Z3579,(R u85 Z1104 85)⟩⟩,⟨⟨(R u65 Z70 65),(R u85 Z1482 85),Z2689,Z3831⟩,⟨Z497,Z1760,Z3052,Z3952⟩,⟨Z927,(R u101 Z1998 101),Z3335,Z4108⟩,⟨Z1154,Z2389,Z3645,Z1154⟩⟩,⟨⟨Z155,Z1532,(R u56 Z2768 56),Z3868⟩,⟨(R u11 Z525 11),Z1819,Z3129,(R Z3976 u79 79)⟩,⟨Z972,(R u57 Z2070 57),Z3446,(R Z4127 u107 107)⟩,⟨(R u56 Z1195 56),(R (R (R Z2457 u16 16) u44 44) u46 46),Z3701,(R u56 Z1195 56)⟩⟩,⟨⟨Z284,(R u32 Z1561 32),Z2832,Z3886⟩,⟨Z677,(R u101 Z1890 101),(R Z3210 u122 122),Z4021⟩,⟨Z1039,(R u108 Z2263 108),Z3521,Z4146⟩,⟨Z1288,(R (R Z2565 u52 52) u58 58),Z3753,Z1288⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1435,Z2641,Z3787⟩,⟨Z474,Z1726,(R u121 Z2935 121),Z3933⟩,⟨Z897,(R u37 Z1960 37),(R (R Z3316 u96 96) u120 120),Z4080⟩,⟨(R u85 Z1109 85),Z2369,Z3614,(R u85 Z1109 85)⟩⟩,⟨⟨(R u1 Z92 1),(R u32 Z1504 32),(R u37 (R u21 Z2710 21) 37),Z3837⟩,⟨Z502,Z1773,(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),(R Z3961 u79 79)⟩,⟨Z936,(R u56 Z2019 56),Z3351,(R Z4114 u107 107)⟩,⟨(R u85 Z1159 85),Z2394,Z3653,(R u85 Z1159 85)⟩⟩,⟨⟨Z161,Z1544,Z2796,Z3874⟩,⟨(R u27 (R u11 Z531 11) 27),(R (R Z1839 u44 44) u52 52),Z3158,Z3982⟩,⟨Z990,(R Z2112 u107 107),Z3491,(R Z4132 u107 107)⟩,⟨(R u56 (R u32 Z1202 32) 56),(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),Z3712,(R u56 (R u32 Z1202 32) 56)⟩⟩,⟨⟨Z401,(R u27 Z1572 27),(R u56 Z2862 56),Z3907⟩,⟨Z719,(R u101 Z1896 101),(R (R Z3233 u59 59) u64 64),Z4025⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u108 Z2267 108),Z3540,Z4152⟩,⟨(R (R Z1310 u28 28) u58 58),Z2586,Z3759,(R (R Z1310 u28 28) u58 58)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1331,(R Z2593 u122 122),Z3764⟩,⟨(R u11 (R u1 Z408 1) 11),(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),(R u56 (R Z2882 u52 52) 56),Z3918⟩,⟨Z821,(R u37 Z1911 37),Z3258,Z4032⟩,⟨(R u21 Z1077 21),(R u108 (R Z2273 u107 107) 108),Z3569,Z4161⟩⟩,⟨⟨(R u1 Z44 1),(R u21 Z1449 21),Z2675,Z3823⟩,⟨Z479,Z1732,(R u121 Z2941 121),Z3939⟩,⟨Z904,(R u37 Z1972 37),Z3322,Z4100⟩,⟨(R u21 Z1131 21),Z2377,Z3619,(R u21 Z1131 21)⟩⟩,⟨⟨(R u65 Z118 65),(R u32 Z1514 32),(R u101 (R u85 Z2742 85) 101),Z3859⟩,⟨(R u11 Z517 11),Z1785,Z3105,(R Z3969 u79 79)⟩,⟨(R u27 Z945 27),(R u56 Z2028 56),Z3424,Z4119⟩,⟨Z1182,Z2404,Z3661,Z1182⟩⟩,⟨⟨Z175,Z1553,Z2806,Z3879⟩,⟨(R u108 Z604 108),(R u37 Z1873 37),(R (R Z3183 u46 46) u58 58),(R Z3998 u107 107)⟩,⟨(R (R Z1014 u28 28) u52 52),(R (R (R Z2143 u44 44) u46 46) u58 58),Z3509,Z4138⟩,⟨(R u57 (R u27 Z1239 27) 57),(R u121 Z2516 121),Z3719,(R u57 (R u27 Z1239 27) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z1339 u122 122),(R (R Z2615 u52 52) u59 59),Z3776⟩,⟨Z463,(R u101 (R u65 Z1692 65) 101),(R u57 Z2923 57),Z3923⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1936 101),Z3263,(R Z4040 u107 107)⟩,⟨(R u21 Z1083 21),(R u37 Z2291 37),Z3575,(R u21 Z1083 21)⟩⟩,⟨⟨(R u65 Z65 65),Z1470,Z2683,Z3828⟩,⟨Z488,Z1754,(R u121 Z3026 121),Z3949⟩,⟨Z923,(R u101 Z1995 101),Z3328,Z4105⟩,⟨(R u21 Z1142 21),Z2386,Z3639,(R u21 Z1142 21)⟩⟩,⟨⟨Z150,Z1519,(R u56 Z2765 56),Z3863⟩,⟨(R u11 Z521 11),Z1797,(R u57 Z3117 57),(R Z3973 u79 79)⟩,⟨Z959,Z2033,Z3436,(R Z4124 u107 107)⟩,⟨(R u56 (R u32 Z1191 32) 56),(R (R Z2430 u79 79) u107 107),Z3670,(R u56 (R u32 Z1191 32) 56)⟩⟩,⟨⟨Z183,(R u32 (R u27 Z1558 27) 32),(R u56 Z2814 56),Z3883⟩,⟨(R Z612 u75 75),(R u37 Z1885 37),(R Z3206 u122 122),Z4014⟩,⟨Z1036,(R (R Z2191 u44 44) u59 59),Z3515,Z4142⟩,⟨(R u57 (R u27 Z1251 27) 57),Z2560,Z3733,(R u57 (R u27 Z1251 27) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u27 (R u11 Z1358 11) 27),Z2630,Z3783⟩,⟨Z471,Z1712,(R u57 Z2927 57),(R Z3930 u107 107)⟩,⟨Z883,(R u101 Z1941 101),Z3302,Z4047⟩,⟨(R u85 Z1106 85),Z2358,Z3591,(R u85 Z1106 85)⟩⟩,⟨⟨(R u65 Z71 65),Z1500,Z2693,Z3832⟩,⟨Z498,Z1765,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z3953⟩,⟨Z929,Z2011,Z3337,Z4111⟩,⟨(R u85 Z1156 85),Z2390,Z3649,(R u85 Z1156 85)⟩⟩,⟨⟨Z156,Z1533,Z2770,Z3871⟩,⟨(R u27 (R u11 Z528 11) 27),Z1822,(R u121 Z3132 121),(R Z3978 u79 79)⟩,⟨(R Z983 u91 91),(R u57 Z2074 57),Z3452,(R Z4128 u107 107)⟩,⟨(R u56 (R u32 Z1197 32) 56),(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),Z3707,(R u56 (R u32 Z1197 32) 56)⟩⟩,⟨⟨Z287,(R u32 Z1562 32),Z2849,(R Z3897 u79 79)⟩,⟨(R (R Z694 u16 16) u46 46),(R u101 Z1891 101),Z3211,Z4022⟩,⟨Z1040,(R u108 Z2264 108),Z3522,Z4147⟩,⟨Z1293,(R (R Z2567 u52 52) u58 58),Z3756,Z1293⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1436,Z2642,Z3789⟩,⟨Z475,Z1727,(R u121 Z2936 121),Z3934⟩,⟨Z898,(R u37 Z1961 37),Z3317,Z4082⟩,⟨(R u85 Z1111 85),Z2371,Z3615,(R u85 Z1111 85)⟩⟩,⟨⟨(R u11 (R u1 Z102 1) 11),Z1510,(R u37 (R u21 Z2716 21) 37),Z3840⟩,⟨Z504,Z1774,(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),(R Z3962 u79 79)⟩,⟨(R u27 Z941 27),Z2022,Z3352,Z4115⟩,⟨(R u85 Z1166 85),Z2395,Z3654,(R u85 Z1166 85)⟩⟩,⟨⟨Z162,Z1545,Z2797,Z3875⟩,⟨(R u27 (R u11 Z532 11) 27),(R (R Z1842 u44 44) u52 52),Z3167,Z3992⟩,⟨Z992,Z2117,Z3495,Z4133⟩,⟨Z1214,(R u108 Z2462 108),Z3713,Z1214⟩⟩,⟨⟨Z402,(R (R (R Z1600 u79 79) u91 91) u96 96),(R u56 Z2863 56),(R Z3908 u107 107)⟩,⟨Z723,(R u101 Z1898 101),(R (R Z3234 u59 59) u64 64),Z4026⟩,⟨(R u85 Z1060 85),(R u108 Z2268 108),Z3563,Z4153⟩,⟨(R (R Z1311 u28 28) u58 58),(R Z2588 u122 122),Z3760,(R (R Z1311 u28 28) u58 58)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z1336 u122 122),Z2594,Z3773⟩,⟨(R u11 (R u1 Z421 1) 11),(R (R u32 (R Z1630 u16 16) 32) u64 64),(R (R u56 Z2883 56) u64 64),(R Z3919 u79 79)⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1912 37),Z3259,Z4033⟩,⟨(R u21 Z1078 21),(R u108 Z2275 108),Z3570,Z4166⟩⟩,⟨⟨(R u1 Z45 1),(R u21 Z1452 21),Z2677,Z3825⟩,⟨Z480,(R Z1735 u33 33),(R u121 Z2942 121),(R Z3940 u79 79)⟩,⟨Z906,(R u37 Z1974 37),Z3323,Z4102⟩,⟨(R u21 Z1133 21),Z2382,Z3620,(R u21 Z1133 21)⟩⟩,⟨⟨(R u65 Z126 65),(R u32 Z1515 32),(R u101 (R u85 Z2746 85) 101),Z3860⟩,⟨(R u27 (R u11 Z518 11) 27),(R Z1787 u33 33),(R u57 Z3106 57),(R Z3970 u79 79)⟩,⟨Z946,Z2029,Z3427,Z4121⟩,⟨(R u32 Z1187 32),Z2406,Z3663,(R u32 Z1187 32)⟩⟩,⟨⟨Z177,(R u32 (R u27 Z1554 27) 32),(R u56 Z2811 56),Z3880⟩,⟨(R u108 Z606 108),(R u37 Z1875 37),(R (R (R Z3184 u46 46) u58 58) u64 64),Z4000⟩,⟨(R (R Z1015 u28 28) u52 52),(R Z2168 u122 122),Z3510,Z4139⟩,⟨(R u57 Z1242 57),Z2541,Z3721,(R u57 Z1242 57)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z1340 u122 122),(R (R Z2616 u52 52) u59 59),Z3778⟩,⟨Z466,(R u101 (R u65 Z1698 65) 101),(R u57 Z2924 57),Z3927⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1937 101),Z3291,Z4041⟩,⟨(R u21 Z1085 21),(R Z2299 u46 46),Z3577,(R u21 Z1085 21)⟩⟩,⟨⟨(R u65 Z67 65),(R u85 Z1475 85),Z2687,Z3829⟩,⟨Z491,Z1755,(R u121 Z3027 121),Z3950⟩,⟨Z924,(R u101 Z1996 101),Z3331,Z4106⟩,⟨(R u21 Z1143 21),Z2387,Z3641,(R u21 Z1143 21)⟩⟩,⟨⟨Z151,Z1520,(R u56 Z2766 56),Z3864⟩,⟨(R u27 (R u11 Z522 11) 27),(R Z1813 u107 107),(R u57 Z3118 57),(R Z3974 u79 79)⟩,⟨Z968,(R Z2058 u120 120),Z3439,(R Z4125 u107 107)⟩,⟨(R u32 Z1193 32),Z2435,Z3680,(R u32 Z1193 32)⟩⟩,⟨⟨Z184,(R u32 (R u27 Z1559 27) 32),(R u56 Z2815 56),Z3884⟩,⟨(R Z644 u5 5),(R u37 (R (R Z1888 u5 5) u33 33) 37),(R Z3207 u122 122),Z4016⟩,⟨Z1037,(R u108 Z2261 108),Z3517,Z4143⟩,⟨(R u121 Z1268 121),(R (R Z2562 u52 52) u58 58),Z3739,(R u121 Z1268 121)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R (R u27 Z1363 27) u28 28) u59 59),Z2636,Z3784⟩,⟨Z472,Z1723,(R u57 Z2928 57),Z3931⟩,⟨Z894,Z1958,(R (R Z3314 u96 96) u120 120),Z4048⟩,⟨(R u85 Z1107 85),Z2365,Z3602,(R u85 Z1107 85)⟩⟩,⟨⟨(R u11 (R u1 Z90 1) 11),(R u32 Z1501 32),(R Z2694 u120 120),Z3833⟩,⟨Z499,Z1770,(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z3954⟩,⟨Z930,Z2016,Z3339,Z4112⟩,⟨(R u85 Z1157 85),Z2391,Z3651,(R u85 Z1157 85)⟩⟩,⟨⟨Z157,Z1536,Z2771,Z3872⟩,⟨(R u27 (R u11 Z529 11) 27),Z1825,(R u121 Z3137 121),(R Z3979 u79 79)⟩,⟨(R Z988 u91 91),(R u57 Z2076 57),Z3458,(R Z4130 u107 107)⟩,⟨(R u32 Z1199 32),(R (R (R Z2459 u16 16) u46 46) u64 64),Z3708,(R u32 Z1199 32)⟩⟩,⟨⟨(R Z298 u69 69),(R u32 Z1563 32),Z2850,Z3900⟩,⟨(R (R Z695 u16 16) u46 46),(R u101 Z1894 101),Z3231,Z4023⟩,⟨Z1041,(R u108 Z2265 108),Z3524,Z4148⟩,⟨Z1294,Z2579,Z3757,Z1294⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1440,Z2643,Z3792⟩,⟨Z476,Z1728,(R u121 Z2938 121),Z3935⟩,⟨Z899,(R u37 Z1969 37),Z3318,(R Z4084 u107 107)⟩,⟨(R u85 Z1112 85),Z2374,Z3616,(R u85 Z1112 85)⟩⟩,⟨⟨(R u11 (R u1 Z103 1) 11),(R u32 Z1511 32),(R u37 (R u21 Z2719 21) 37),Z3841⟩,⟨(R u11 Z513 11),Z1775,(R u108 Z3095 108),(R Z3963 u79 79)⟩,⟨Z942,(R u56 Z2023 56),Z3412,Z4116⟩,⟨(R u85 Z1167 85),Z2399,Z3656,(R u85 Z1167 85)⟩⟩,⟨⟨Z163,Z1546,Z2798,Z3876⟩,⟨(R u11 Z534 11),(R (R Z1843 u44 44) u52 52),(R (R (R Z3179 u46 46) u58 58) u64 64),Z3994⟩,⟨Z1001,(R (R (R Z2138 u44 44) u46 46) u58 58),Z3500,Z4134⟩,⟨(R (R Z1230 u96 96) u120 120),Z2488,Z3715,(R (R Z1230 u96 96) u120 120)⟩⟩,⟨⟨Z403,(R u32 Z1608 32),(R u56 Z2875 56),Z3909⟩,⟨(R u11 Z743 11),(R u101 (R Z1904 u69 69) 101),(R (R Z3236 u59 59) u64 64),Z4027⟩,⟨(R u85 Z1066 85),(R u108 Z2269 108),Z3564,Z4156⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z2589 u122 122),Z3761,(R (R Z1312 u28 28) u58 58)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
