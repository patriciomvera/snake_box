import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H4_R1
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
private def s2692197 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 138554572243056) (lf 57349) (lf 57349)) (lf 12684992653) (lf 12839492374438441861204) (lf 3408169)) (node (lf 11611021453) (lf 136351858458776) (lf 59930162274341) (lf 3277149)) (node (lf 118207768879251) (lf 118211393151111) (lf 7584211023) (lf 15771762704)) (node (lf 303139) (lf 132506252353741) (lf 68727732019293) (lf 13087703092))) (node (node (lf 2483101701) (lf 62125695688745) (lf 139103053717709) (lf 3522869)) (node (lf 7674638256168252833928) (lf 11658900734477227950124) (lf 16175128805) (lf 3457381)) (node (lf 1261025489527668744) (lf 1794253) (lf 1007715) (lf 16644243480)) (node (lf 88253503491431971867082756) (lf 14295916691) (lf 25636487262) (lf 15435874371))) (node (node (lf 1105927) (lf 1466419) (lf 123710025162911) (lf 3522881)) (node (lf 46730922074117) (lf 1597507) (lf 1974441) (lf 3457393)) (node (lf 14698373275) (lf 15906513101) (lf 2056403) (lf 2031774)) (node (lf 56627600613383) (lf 1761367) (lf 3350935) (lf 16644735060))) (node (node (lf 22541666230281) (lf 6936804533563976614036) (lf 12986944728738600452128) (lf 3211601)) (node (lf 117108257235077) (lf 13758931077) (lf 68727060930605) (lf 3539325)) (node (lf 1318945) (lf 8781650092566125265038) (lf 16577781975) (lf 2031651)) (node (lf 385069) (lf 6376087635) (lf 3375385) (lf 15301697636)))) (node (node (node (lf 1106053) (lf 3288719399) (lf 123709890978005) (lf 3162411)) (node (lf 87420906365063) (lf 11585104750433446281242) (lf 1603340847750348836) (lf 3375457)) (node (lf 118208171532435) (lf 14027382921) (lf 110620845065368920025317422) (lf 10939990040)) (node (lf 1351843) (lf 16174948497) (lf 14020088513050138345532) (lf 126455917625396))) (node (node (lf 4630814725) (lf 3288670225) (lf 1826911) (lf 3473719)) (node (lf 10134659219) (lf 16980091061) (lf 16712081639) (lf 3424615)) (node (lf 720660063086346376) (lf 1794243) (lf 811059) (lf 11275583528)) (node (lf 125906229469349) (lf 1744981) (lf 141303956250849) (lf 1925315))) (node (node (lf 2617434119) (lf 483379) (lf 1008928926708973774) (lf 3260741)) (node (lf 10182981044251920580612) (lf 811075) (lf 909419) (lf 3391859)) (node (lf 14832607381) (lf 15906480269) (lf 9224480056518695862450) (lf 1597475)) (node (lf 127004935774343) (lf 1540278906820018198) (lf 3514795) (lf 126458199326806))) (node (node (lf 9731907719) (lf 9002857884217955877012) (lf 123710025113761) (lf 3424597)) (node (lf 14295670933) (lf 125908377182341) (lf 110016824881924623630434348) (lf 3441023)) (node (lf 6509830161) (lf 62128917192781) (lf 17249018041) (lf 11274838056)) (node (lf 1532079) (lf 16846151899) (lf 3490073) (lf 138553766936676)))) (node (node (node (lf 1204359) (lf 12819243183) (lf 14832853205) (lf 3326251)) (node (lf 113810124955783) (lf 1548349) (lf 1892455) (lf 3490145)) (node (lf 1253401) (lf 1712265) (lf 62129856946257) (lf 116558433779736)) (node (lf 1351717) (lf 5839167571) (lf 9445872513900345131196) (lf 16644472884))) (node (node (lf 11074084997) (lf 91882494582086001678942224) (lf 6510338135) (lf 3178813)) (node (lf 10403111059) (lf 12819316894) (lf 16711999657) (lf 3178861)) (node (lf 828750302635262088) (lf 6241787981) (lf 2056437) (lf 14228373588)) (node (lf 125906229436549) (lf 1531270608053633044) (lf 3162371) (lf 2031811))) (node (node (lf 10134560903) (lf 1482805) (lf 1004422578034032798) (lf 3342663)) (node (lf 117108257235091) (lf 1859779) (lf 1958123) (lf 3187075)) (node (lf 990895282450497676) (lf 6376005711) (lf 16980549861) (lf 14362632278)) (node (lf 26940786647049) (lf 1108007568553951430) (lf 3211529) (lf 138552827412566))) (node (node (lf 84122371432581) (lf 170427658059798) (lf 9445746397716005126304) (lf 3359063)) (node (lf 47830433718291) (lf 56630687883271) (lf 139104127590605) (lf 10604380176)) (node (lf 88521357598865) (lf 15101206735) (lf 8389615707) (lf 123156577386536)) (node (lf 3288703013) (lf 53332555817045) (lf 3277083) (lf 16644882534)))) (node (node (node (lf 1597587) (lf 16040583343) (lf 15101305045) (lf 3391797)) (node (lf 7674566190327676371080) (lf 4094074925) (lf 1612345298024710182) (lf 3309923)) (node (lf 10330320810210796666888) (lf 745551) (lf 1657386792661942320) (lf 126454038577176)) (node (lf 55528894308389) (lf 5839151123) (lf 9445872510601273245884) (lf 15033172035))) (node (node (lf 11074183301) (lf 132503030833297) (lf 12913153249393756520526) (lf 3408193)) (node (lf 29138736029715) (lf 21475328032) (lf 16175112361) (lf 3285391)) (node (lf 10671579283) (lf 7315497029) (lf 2056439) (lf 15436333158)) (node (lf 3154452519) (lf 1098999269653364884) (lf 3252619) (lf 126458065109076))) (node (node (lf 1122313) (lf 1387141674136125460) (lf 53332689952801) (lf 3260747)) (node (lf 10268876933) (lf 11953868503918561476612) (lf 68727060930661) (lf 3416479)) (node (lf 7010483411371519295630) (lf 7449862223) (lf 16443547829) (lf 1335403)) (node (lf 1333091880732508168) (lf 1108007568553853078) (lf 3522835) (lf 15772418144))) (node (node (lf 10268844169) (lf 136901614280857) (lf 106993846205060452603936802) (lf 3490135)) (node (lf 5838659603) (lf 13893165191) (lf 1957999) (lf 13087408144)) (node (lf 15100813465) (lf 123709085573265) (lf 8255135803) (lf 15771959336)) (node (lf 15906250925) (lf 68725987057749) (lf 3326245) (lf 2031723))))) (node (node (node (node (node (lf 155653) (lf 16913465468) (lf 155653) (lf 155653)) (lf 15906349229) (lf 12839492374438441861196) (lf 3424553)) (node (lf 13758505101) (lf 136351858360472) (lf 1603340847750594628) (lf 3293533)) (node (lf 87421443301511) (lf 8486466157489704943750) (lf 7584210991) (lf 131951059927056)) (node (lf 319523) (lf 123709085556881) (lf 1711436586065690716) (lf 116560312827956))) (node (node (lf 4630585349) (lf 7583703087) (lf 14832804045) (lf 3359031)) (node (lf 1204243) (lf 12685107381) (lf 16711999717) (lf 3539301)) (node (lf 84122774184073) (lf 1695939) (lf 1007699) (lf 138548666662936)) (node (lf 88255274378863047984037892) (lf 14698602707) (lf 210014909087838) (lf 15436636262))) (node (node (lf 1543577607) (lf 434227) (lf 123710025097375) (lf 3547567)) (node (lf 46732801155093) (lf 565315) (lf 2039977) (lf 3482023)) (node (lf 981886983952621714) (lf 14832738501) (lf 2056371) (lf 11274616867)) (node (lf 6912598055) (lf 52232641372183) (lf 3416479) (lf 138552693194836))) (node (node (lf 9739988966106397196292) (lf 9002857885867424759972) (lf 1585320401457250336) (lf 3342673)) (node (lf 117110136316053) (lf 15369674949) (lf 68726792429645) (lf 3359103)) (node (lf 2214797329) (lf 1712209) (lf 17249018103) (lf 2031779)) (node (lf 10994736881380318609442) (lf 104576584825608357357961242) (lf 3408153) (lf 15772450916)))) (node (node (node (lf 1204357) (lf 7449485359) (lf 139103322218715) (lf 3195179)) (node (lf 113809185431687) (lf 12819341499) (lf 15906676933) (lf 3408225)) (node (lf 118208171532423) (lf 1630345) (lf 1080995317913796814) (lf 92369177608216)) (node (lf 1368227) (lf 132506252353681) (lf 1711436585126035516) (lf 12080472116))) (node (node (lf 78582687194285503361908741) (lf 7583703081) (lf 53332690034775) (lf 3506487)) (node (lf 10403094675) (lf 16980091053) (lf 1974503) (lf 3457383)) (node (lf 828750302635278484) (lf 1053962173398220994) (lf 679987) (lf 12080889908)) (node (lf 99517413499013) (lf 51132995510293) (lf 141304157634800) (lf 16107044931))) (node (node (lf 4764917767) (lf 417811) (lf 1008928926708973726) (lf 3293509)) (node (lf 10182981059645083369476) (lf 1614019) (lf 876643) (lf 3539315)) (node (lf 990879889287708812) (lf 8707854109071898083468) (lf 16980582645) (lf 1335363)) (node (lf 1035920284480454790) (lf 1540282755446259734) (lf 3547567) (lf 15772336214))) (node (node (lf 92919001325703) (lf 9002857885867424645268) (lf 1153045214564942032) (lf 3473749)) (node (lf 117110136283269) (lf 1630279) (lf 110016824868412175078228012) (lf 3473791)) (node (lf 10805829785) (lf 62128917192721) (lf 1153058410315284664) (lf 13087604776)) (node (lf 1925295) (lf 14967070875) (lf 3522841) (lf 15435915366)))) (node (node (node (lf 1335431) (lf 11879702671) (lf 16980353243) (lf 3211569)) (node (lf 927828394321764486) (lf 4094124085) (lf 61029808136231) (lf 3514795)) (node (lf 18143619768341) (lf 114362498449544) (lf 62129856946225) (lf 117657945423896)) (node (lf 29140078370853) (lf 6107603027) (lf 9445872513900345000124) (lf 14227767363))) (node (node (lf 13221568645) (lf 97318524493969) (lf 6510338127) (lf 3326269)) (node (lf 12013723795) (lf 12819218590) (lf 1892521) (lf 3309933)) (node (lf 155035032051730) (lf 7315529805) (lf 2007267) (lf 14362591318)) (node (lf 6641602578041397330052) (lf 1531274456545656852) (lf 3187075) (lf 16913031292))) (node (node (lf 13355786375) (lf 33538661834789) (lf 1843297) (lf 3162443)) (node (lf 12147925139) (lf 1613893) (lf 1925347) (lf 3219847)) (node (lf 990895282853150860) (lf 7449747535) (lf 16980549845) (lf 15033720928)) (node (lf 10920688686960707141640) (lf 999917328870719638) (lf 3227913) (lf 125359358771296))) (node (node (lf 9731907717) (lf 20804059158) (lf 1153045214564843680) (lf 3408215)) (node (lf 1677910023) (lf 12027664488512300269574) (lf 139104127590573) (lf 10939924496)) (node (lf 123705863954585) (lf 16174948559) (lf 8389615675) (lf 125355600674856)) (node (lf 7315267629) (lf 68725987057755) (lf 3178789) (lf 138553901154406)))) (node (node (node (lf 873787397950718084) (lf 8781505959783715618958) (lf 139103322218701) (lf 3424565)) (node (lf 7674638247921714299016) (lf 8389107765) (lf 1612349146650951718) (lf 3375461)) (node (lf 1261025489527685140) (lf 12175328519692063703106) (lf 1657386792527724592) (lf 10201423896)) (node (lf 55528088969221) (lf 6107586579) (lf 210014909087838) (lf 15033983072))) (node (node (lf 13221666949) (lf 1080961229026328744) (lf 123710025195735) (lf 3440961)) (node (lf 46730922074131) (lf 175925887369248) (lf 2040037) (lf 3375473)) (node (lf 12550660251) (lf 7315628109) (lf 2023635) (lf 1294443)) (node (lf 56628003282983) (lf 1098995421161226388) (lf 3260675) (lf 14227955796))) (node (node (lf 13745036271623) (lf 1387137825643986964) (lf 53332555735073) (lf 3293515)) (node (lf 12147957909) (lf 11953940561512599404548) (lf 62129722662989) (lf 3441021)) (node (lf 8191075032088930599054) (lf 14966989007) (lf 16443416757) (lf 1925283)) (node (lf 1333091880732491784) (lf 9076798001593970114710) (lf 3178773) (lf 131956428636256))) (node (node (lf 11342585993) (lf 136901614182553) (lf 8634112179769926238370) (lf 3539287)) (node (lf 5838659591) (lf 15503909063) (lf 7584211047) (lf 116557896908816)) (node (lf 15100813457) (lf 15101206733) (lf 16980599003) (lf 131952670539816)) (node (lf 12684992677) (lf 68725987057741) (lf 3211559) (lf 2031851))))) (node (node (node (node (lf 155655) (lf 15906218125) (lf 12839492372788973043788) (lf 3457321)) (node (lf 13758472325) (lf 1531963) (lf 1603340847750594596) (lf 3211615)) (node (lf 118208171548823) (lf 14027382981) (lf 7449927759) (lf 16644177936)) (node (lf 417827) (lf 16175079633) (lf 1711436586065690684) (lf 123157382692916))) (node (node (lf 2483200005) (lf 3288703017) (lf 16980353237) (lf 3408183)) (node (lf 1543675923) (lf 16980091067) (lf 1892581) (lf 3359079)) (node (lf 101715631349909) (lf 1794255) (lf 1007667) (lf 1294371)) (node (lf 99517413531813) (lf 14430134419) (lf 141304224751841) (lf 1925187))) (node (node (lf 2617319431) (lf 3959857203) (lf 122610245099679) (lf 3178821)) (node (lf 46732801122309) (lf 581699) (lf 1117024664420122792) (lf 3539313)) (node (lf 10805797013) (lf 15906480325) (lf 1859795) (lf 11275624488)) (node (lf 6912532487) (lf 1540282755446358086) (lf 3449251) (lf 123159664394326))) (node (node (lf 9740061023700435124228) (lf 9002857885867424759956) (lf 1585320401323032608) (lf 3375445)) (node (lf 12147925125) (lf 14295801989) (lf 68726792429613) (lf 3383707)) (node (lf 53328528744465) (lf 62128917192783) (lf 17249018101) (lf 16912769148)) (node (lf 1433773) (lf 14967087323) (lf 3424537) (lf 131956697071716)))) (node (node (node (lf 1335429) (lf 7449468967) (lf 15101305051) (lf 3244331)) (node (lf 96217938927759) (lf 12685107355) (lf 15369543845) (lf 3440993)) (node (lf 711652314142883974) (lf 1712325) (lf 1080995317913796782) (lf 98966247473176)) (node (lf 1466531) (lf 8855446076609906966672) (lf 139104127525053) (lf 15772057652))) (node (node (lf 9463472261) (lf 62125695639569) (lf 6510338139) (lf 3522871)) (node (lf 12013707411) (lf 1135011022429913260) (lf 16175128745) (lf 3506535)) (node (lf 828746454143238280) (lf 1679437) (lf 1666398938913718322) (lf 1294403)) (node (lf 125906229502117) (lf 1531274456545771588) (lf 141304157569248) (lf 16107724912))) (node (node (lf 4765048839) (lf 12550840499) (lf 1008928926708908190) (lf 3211591)) (node (lf 10268876947) (lf 1630403) (lf 1007723) (lf 3252619)) (node (lf 990895282853200020) (lf 1695823) (lf 16712114389) (lf 1597603)) (node (lf 1384489) (lf 118211661586583) (lf 3383707) (lf 131955757547606))) (node (node (lf 10268778631) (lf 20804157478) (lf 1013431976714698912) (lf 3490133)) (node (lf 1237015) (lf 56630687948871) (lf 139104396091597) (lf 3506559)) (node (lf 10805829777) (lf 12396644407632502292496) (lf 2056315) (lf 116559507521576)) (node (lf 1925307) (lf 9224371956933029675162) (lf 3195163) (lf 15772467302)))) (node (node (node (lf 1597575) (lf 16040468655) (lf 123709890928845) (lf 3309873)) (node (lf 927837190414786694) (lf 8389107771) (lf 1612349146651181126) (lf 3539297)) (node (lf 18143619768329) (lf 647245) (lf 1657386792662171728) (lf 123155503644696)) (node (lf 55528357437477) (lf 5704933395) (lf 9445872513899808129212) (lf 14228676692))) (node (node (lf 11074117765) (lf 132503030849681) (lf 6376087639) (lf 3350935)) (node (lf 7748434236364146507923) (lf 175925887369248) (lf 16712081637) (lf 3342701)) (node (lf 155037179535378) (lf 5436448781) (lf 2007251) (lf 15033679968)) (node (lf 8412490009117514285188) (lf 1098999269653364932) (lf 3195139) (lf 123159530176596))) (node (node (lf 13355901063) (lf 33538661720085) (lf 53332690051153) (lf 3195211)) (node (lf 14295408787) (lf 55531042086981) (lf 2056427) (lf 3375485)) (node (lf 87421577519247) (lf 6375989319) (lf 16980549813) (lf 15302156388)) (node (lf 1333091880732508196) (lf 1108007568553951382) (lf 3326217) (lf 126458870415456))) (node (node (lf 92919001325701) (lf 101716973658265) (lf 1153045214430625952) (lf 3424599)) (node (lf 47830433718279) (lf 12027736546106338197510) (lf 8855504637150434525356) (lf 92368640737296)) (node (lf 123705863954577) (lf 14027448465) (lf 1007707) (lf 126455112319016)) (node (lf 7315234853) (lf 68725718605909) (lf 3195173) (lf 16107044971)))) (node (node (node (lf 1089541) (lf 1450033) (lf 15101305037) (lf 3473717)) (node (lf 7674638256168252850316) (lf 8389107757) (lf 13208364209366475784230) (lf 3391845)) (node (lf 1261021641035644936) (lf 1695949) (lf 141303419347121) (lf 15771828248)) (node (lf 55528894341157) (lf 14430150867) (lf 25636585582) (lf 15301640259))) (node (node (lf 13221798021) (lf 1080961229026295952) (lf 123710025195679) (lf 3473729)) (node (lf 46732801122323) (lf 21475229728) (lf 1876137) (lf 3408241)) (node (lf 14698143899) (lf 14027432133) (lf 2023603) (lf 1925278)) (node (lf 2751782919) (lf 9003002017000365523092) (lf 3293443) (lf 15772319828))) (node (node (lf 22541666164743) (lf 1387141674136010772) (lf 1585320401457348688) (lf 3342667)) (node (lf 14295441557) (lf 14295867589) (lf 62129722662957) (lf 3473789)) (node (lf 8191210140627843104918) (lf 14966972615) (lf 16712130791) (lf 16107044899)) (node (lf 11342749833) (lf 1794139) (lf 3277077) (lf 16644833376))) (node (node (lf 11342651529) (lf 101716906541208) (lf 1876069) (lf 3391835)) (node (lf 10256777027746147745798) (lf 14430036103) (lf 62129856897103) (lf 125353990062096)) (node (lf 123705863905425) (lf 16174948557) (lf 16980598971) (lf 16644374568)) (node (lf 11611185293) (lf 68725718556749) (lf 3309863) (lf 16913358972))))) (node (node (node (node (lf 9518817198302440767492) (lf 1433647) (lf 12839492374438441812044) (lf 3522857)) (node (lf 918828891648401540) (lf 4094124059) (lf 1603336999258325028) (lf 3318163)) (node (lf 118207768879239) (lf 1630405) (lf 7449927727) (lf 10604445720)) (node (lf 811043) (lf 15101206673) (lf 1711436586065559612) (lf 125356405981236))) (node (node (lf 4630683653) (lf 7583703085) (lf 16980353229) (lf 3424567)) (node (lf 82814444134824463330082835) (lf 12685058221) (lf 15504023721) (lf 3408231)) (node (lf 6789122479188201341064) (lf 1925327) (lf 811091) (lf 1335454)) (node (lf 99517145063557) (lf 14698569875) (lf 141304224686305) (lf 1597547))) (node (node (lf 4764803079) (lf 3557187603) (lf 122609976598687) (lf 3227973)) (node (lf 10182836929063844724740) (lf 680003) (lf 893035) (lf 3359091)) (node (lf 12684894363) (lf 15906611405) (lf 1728691) (lf 12080930868)) (node (lf 88859811084653856798556166) (lf 1540282755446358038) (lf 3457285) (lf 125358687682646))) (node (node (lf 84122371432583) (lf 9002839869819446395028) (lf 141302345490653) (lf 3391829)) (node (lf 14295408773) (lf 125908377247941) (lf 110016382146554406048989228) (lf 3408255)) (node (lf 6509830169) (lf 53331750412305) (lf 16712114361) (lf 98967321215016)) (node (lf 1417379) (lf 16846135515) (lf 3473689) (lf 16644866148)))) (node (node (node (lf 1597573) (lf 11879702695) (lf 139103053766869) (lf 3309867)) (node (lf 113810124972175) (lf 12819325083) (lf 9003074083391570215076) (lf 3473761)) (node (lf 963857191810515078) (lf 1613961) (lf 1974385) (lf 13087473688)) (node (lf 1859747) (lf 1728595) (lf 9445872513900345131228) (lf 131953475846196))) (node (node (lf 10000343173) (lf 7583703057) (lf 53332690001999) (lf 3391803)) (node (lf 14161191059) (lf 12819316910) (lf 2040039) (lf 3539303)) (node (lf 828750302635278472) (lf 5436448837) (lf 2023669) (lf 1597598)) (node (lf 125905692565637) (lf 1531274456545771540) (lf 141303889133792) (lf 2031683))) (node (node (lf 9597689991) (lf 12148170899) (lf 1008928926440472734) (lf 3227975)) (node (lf 99516071190675) (lf 1728707) (lf 1941739) (lf 3449251)) (node (lf 990895282853200012) (lf 5436465223) (lf 16712114357) (lf 14228414548)) (node (lf 26940786663461) (lf 122609976533143) (lf 3178761) (lf 16644751446))) (node (node (lf 11342520455) (lf 20804157462) (lf 1153045214564941984) (lf 3539285)) (node (lf 1677910035) (lf 56630151012359) (lf 139104396091565) (lf 3539327)) (node (lf 15100813471) (lf 12396716465226540220432) (lf 1024123) (lf 117659019165736)) (node (lf 1053944579064430754) (lf 1810525) (lf 3244315) (lf 131956831289446)))) (node (node (node (lf 1335443) (lf 12819226767) (lf 139103322218709) (lf 3375413)) (node (lf 6493974569610265067656) (lf 68723570860085) (lf 1612349146651181094) (lf 3228003)) (node (lf 18143619751945) (lf 745549) (lf 1657386792662171696) (lf 125354526933016)) (node (lf 29139809902597) (lf 6107619411) (lf 9335178535360133824700) (lf 14362894422))) (node (node (lf 13221601413) (lf 97318390276241) (lf 6376054863) (lf 3375425)) (node (lf 1220629) (lf 21475328048) (lf 1974501) (lf 3244399)) (node (lf 155037179789339) (lf 6241755205) (lf 2007219) (lf 15302115428)) (node (lf 1368103) (lf 990909030104334484) (lf 3227907) (lf 125358553464916))) (node (node (lf 7305658333200028598407) (lf 1387141674136125476) (lf 53332690051105) (lf 3244363)) (node (lf 117110136283283) (lf 55531042021381) (lf 1941613) (lf 3391869)) (node (lf 122606218076311) (lf 7449731143) (lf 16443547861) (lf 15436374118)) (node (lf 1333088032240467976) (lf 1108003719927611542) (lf 3358995) (lf 15033262176))) (node (node (lf 10268778629) (lf 136901614280873) (lf 6913040483) (lf 3473751)) (node (lf 5838675991) (lf 14430101703) (lf 9298240007368015970476) (lf 98965710602256)) (node (lf 10805780625) (lf 132506252353743) (lf 1007675) (lf 11275165736)) (node (lf 12685025453) (lf 53332555767885) (lf 3309861) (lf 16108052592)))) (node (node (node (lf 1409359877) (lf 3288719401) (lf 16980386013) (lf 3506485)) (node (lf 7674638256168252850312) (lf 68723570810925) (lf 9076870067985174806694) (lf 3424613)) (node (lf 1261025489527685128) (lf 1679555) (lf 17248952497) (lf 131951596797976)) (node (lf 55528894275589) (lf 14698586323) (lf 25636585566) (lf 15302418532))) (node (node (lf 7231862348606289805445) (lf 1080961228892078224) (lf 123710025162959) (lf 3506497)) (node (lf 29138736029701) (lf 175925887369248) (lf 2040049) (lf 3441009)) (node (lf 14698111123) (lf 14832771277) (lf 2056419) (lf 16107421808)) (node (lf 6912548903) (lf 1098999269653250196) (lf 3326211) (lf 131955623329876))) (node (node (lf 22541666164741) (lf 103916265447573) (lf 1585320401457348640) (lf 3178833)) (node (lf 99516071190661) (lf 15369609413) (lf 68727060930637) (lf 3506557)) (node (lf 8191210140627843072142) (lf 14966972559) (lf 16712130775) (lf 16107462768)) (node (lf 6789194545579406164104) (lf 6376104027) (lf 3277079) (lf 126459138850916))) (node (node (lf 9731940485) (lf 136351858458792) (lf 59930162520101) (lf 3178845)) (node (lf 87421443301523) (lf 127008023109831) (lf 62129856897071) (lf 126453501706256)) (node (lf 1335331) (lf 14027432081) (lf 2072701) (lf 138549740404776)) (node (lf 15906218149) (lf 105181121531399715726983244) (lf 3375401) (lf 16644964464))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x2016176842f0789 0x1a32403c4250b2d 0x9aa404c5e50d9e 0x69c130c2610a6e) (w 0x15bc2cf426b81ca 0x20361c883c69017 0xd82407c5230b3d 0x50c221815f00aa)) (q (w 0x8560f48211042a 0x1af4408c6d90d39 0x166429885949027 0x166606182588b2b) (w 0x1b9433848158486 0x20663728622902f 0x46c137881b8bc2 0x1b5a40ec0c30486))) (q (q (w 0x2086345881f8db2 0x68c0f181b904d9 0x16cc2dc85f30c1a 0x17ce00385b10b6e) (w 0x1672411c0f70235 0xa340a1482589f6 0x1782413c14b02a6 0x14941374829902e)) (q (w 0x1ba4315882b8b3e 0x19d433c85c50b92 0x20be29583c6905b 0xede1df8535076d) (w 0x163c1dfc5410771 0x90c13748318aa6 0x20d61c883ae9067 0x1b5441bc6e50dc5)))) (q (q (q (w 0x3fc081801a9073 0xf4c29d83d89077 0xf6621f82f707a7 0x3ac41ec2e50775) (w 0x210640f86bc907f 0x168a421c5150b06 0x1b8c2d045a38a42 0x155440148458b9a)) (q (w 0x14e42c748478a9e 0x212e23b84949093 0x1992426c0e30771 0x2146338884f8dca) (w 0x18e22d1c5a30929 0x1b4c32a48538db2 0x215e372868890ab 0x216e23188598dc6))) (q (q (w 0x1b1e2e686c70a59 0x217613a82790ef9 0x18dc2e686e30b3d 0x2186367861a90bf) (w 0x218e35586c30ced 0x199a432c8190c2d 0x21a634588678db2 0xf1442bc8570ce1)) (q (w 0x21b62e6861690d7 0x18fc348c6930d21 0xaec438c46310df 0x21ce42986188577) (w 0x166a43ac2fb07ad 0x152c2b548778ade 0x21ee367866890f3 0x19b42e4861f04b5))))) (q (q (q (q (w 0x21fe22083d490fb 0xed2440c5230b35 0x15bc2ce488385ba 0x1d9c13d8790910b) (w 0x156c426485d90ba 0x221e17e83d2909b 0x17b2444c6e50c6d 0x18dc15e45ed8da6)) (q (w 0x18da445c6e30b9a 0xaf4136888d9032 0x18ec430825c911f 0x99215ac2b51123) (w 0xb741db48938a7a 0x225e0b5815a912b 0x9b244cc3490b2d 0xe1423a489b8c46))) (q (q (w 0x227e121825a913b 0x1a94450c6e50d75 0x1e4407187c09147 0x229e292859c914b) (w 0x22a62a585530f81 0xc6c30786870cb5 0x157c2b548ab83c6 0x22be1278264915b)) (q (w 0xbf400d48b181ae 0x78c2e086109167 0x22d629a83d68c23 0x121a45bc39d0771) (w 0x15542c948b98a52 0x5ac39448bb8552 0x22fe0b58128917b 0xee2460c4fb0b41)))) (q (q (q (w 0x1b6430c48c38aa6 0x1d8c3d8801a918b 0x231e29a85928f63 0x232621384ed0b29) (w 0x232e33686930c3d 0x2336121887d0761 0x233e35086c30cd5 0xf5a468c4870762)) (q (w 0x222437148d385fa 0x235e44585a091ab 0x22ca46cc6930cd9 0x5ac39a48b3859a) (w 0x135c2ca48db82f2 0x237e0bc812891bb 0x1a92470c44107a5 0x15d42cf48e38dca))) (q (q (w 0x239e292859e91cb 0x1ca2474c57b07d9 0x14ac1d848eb8882 0x183e30781e291db) (w 0x1464450c8a10dc5 0x22842ce48ef8b42 0x23ce20f88ba91e3 0x4fe1d3813f07d9)) (q (w 0xf1a445c88b1049 0x1cbc00d480f901e 0x41c080872f8e4e 0x20ec39948f5820a) (w 0x23de47a87510f2e 0x1e543a7883b0e61 0x23e644682b89077 0x1b6a430c8610db5)))))) (q (q (q (q (q (w 0x21842c348fb8d9e 0x66411582b490c3 0x23f631c82b8856b 0x23fe12c86190b86) (w 0xf9c2a449018486 0x240e211889487cf 0x161a482c0790251 0x20e42c249078ade)) (q (w 0x242e40c86d49213 0x24362b7858704da 0x9b244dc5cd1135 0x214c36b48f991f2) (w 0x243e36c860090a7 0x36409849118c32 0x180c367863a9227 0xd741f58448922b))) (q (q (w 0xf121f5c15f02b2 0x173433884498862 0x24662958258922f 0x1ba448dc6cf0ce9) (w 0x189a48fc3c5123b 0x9b4313c6e90d9e 0x1b342db49218b3e 0x2496003860d1247)) (q (w 0x195a301c6cf0c05 0x248e18d80071246 0x95a410c8210b0d 0x1b3432b49278486) (w 0x24ae29084849253 0xfb2496c9170cc9 0x4f41f6492f8826 0x24be09e892e9263)))) (q (q (q (w 0x9b2499c52904d9 0xaac0f749358486 0x66424342a5854a 0x56c14782ae8557) (w 0x17042df415b82be 0x16fe12780b4851f 0x1a741d685270905 0x11722e0c5c30cce)) (q (w 0x24de376869d8d22 0x18ac49cc6930cf1 0x22be06988ae9277 0x202a49ec19903a9) (w 0x19d633a85c50dd2 0x122249fc56f0b05 0x21bc15c49418332 0x21ac22f494388be))) (q (q (w 0x59c14d88fe90d7 0x24d24a2c0c30486 0x117a4a3c5cd0c46 0x214c2c248219042) (w 0x252e14d82bf1293 0x16124a6c93b04e1 0x144c2c2494f89c2 0x17ae2e585ea92a3)) (q (w 0xaf24a9c36b08c5 0x21ec36d495582ce 0x161c29183ae92af 0x17142e486db0cda) (w 0x1a2e4c61b0c3e 0xeba2dbc5b90b6e 0x1b6c29585c50cd2 0x16e62e4858704b2))))) (q (q (q (q (w 0x17161c8892d075d 0xeba30dc90f0ccd 0xa6c2dc46698a56 0xce42c1466d8186) (w 0x181e2e58606921f 0x9b4316c5cb0c59 0x227e061889e925b 0x78a2e5c5cb0c41)) (q (w 0x172412c4621924a 0xa6c06185c98a4a 0x18340f1466d8cda 0x160c4ab83ae8c1b) (w 0x25662908482924b 0x7ba32bc6570635 0x161a4adc2a70546 0x199c36b83ad0a46))) (q (q (w 0x1b0c360495d8b86 0x146c4afc68f0d83 0x150c134496188ca 0x178a4b2c8bb12c7) (w 0x24f24b3c6190db2 0x204430049698456 0x25b60fd826492d7 0x9b24b7c0c304b5)) (q (w 0x173431186e311ce 0x25ce31d82bc92e3 0x25d6139881b023d 0xeb24bbc8670bc5) (w 0x16c4003497987ee 0x199c1d745b18b66 0x1b0c30245b38b86 0x208c41483c88c0b)))) (q (q (q (w 0x1122333c39101ee 0x25341e4497b8722 0xebc4bb811a92fb 0x170c36b890692ff) (w 0x47a4c0c2b90c72 0x1b3c2f2498381e6 0x46c4c2c63b0bcb 0x21ae218886a930f)) (q (w 0x9c2444c8890ce1 0xfbc1dc49898486 0x14ac1e4498b816e 0x263e05f8120931b) (w 0x17362e6862304e1 0x161a4c8c1390299 0x1b5c12c89938a4a 0x118a2e1c5c30c32))) (q (q (w 0xeda30cc3cb10ae 0x10c43b746d785d2 0x265609c80b490af 0x11922c4c56f0b11) (w 0x1b942ff486f90de 0x188e4b48623132f 0x5324ccc4250771 0x5c4097499b827a)) (q (w 0x13642c1499d80f2 0x26860b5815e933f 0x1a124d1c39d07a9 0xab2342c31b10aa) (w 0x1f4098428d851a 0x215611482be855b 0x145a4d2c6df133d 0x9624d3c59b1142))))))) (q (q (q (q (q (q (w 0x110423649a990ca 0x26b616983b69357 0x1a6a4abc9570759 0x58415c49af8dca) (w 0x26ce29484849363 0x23c428b49b584b6 0x26de293849491e3 0x13ec2cd49b98792)) (q (w 0x26be4d786e29377 0x131618983850989 0x15aa4dec6cf0dd1 0x23ec34f49bf8a9a) (w 0x270621f83d091f7 0x270e1d1843b07a1 0x160a4e2c3a507ad 0x265c33849c78a42))) (q (q (w 0x203442883ae8ce3 0x126c34986ac90a3 0x22aa24dc4fb0cf2 0x12624e4c5050a0e) (w 0x1b3c35f49cb8a4e 0x167235fc6a90a2e 0x273635486cf0dd2 0x13ec26c86bf092d)) (q (w 0xc413346bf88ee 0x145a4e7c0df0262 0x1ab424c49d19026 0x19e633c85290d26) (w 0x12524e9c4fb0929 0x19e44be49d58a42 0xdec23a46798792 0x1b3c34f441b8836)))) (q (q (q (w 0x275e25f87f68d3f 0x1b8a467c8cf0905 0x26f4354486d90da 0x1b8e42786e2937b) (w 0x11ca355c6c30d55 0x107423a484f8882 0x10ec206846e93b3 0x1a964cb86a493b7)) (q (w 0x244a4cbc4bf0f7d 0x13642c2491380ee 0x1a8636186a093bb 0x277e097802f0255) (w 0xf224f0c0db04c1 0x107c2c949cb9396 0x27962c887fc93c7 0x279e3df84fb0f71))) (q (q (w 0x1a4f4c0e30775 0x10ec1e9428f851e 0x27b635e851493d7 0x125a4f7c089013d) (w 0x25b413349f188ee 0x2c004810e92db 0x8ac1148702821f 0x1906321864093e7)) (q (w 0xd824fac03502a5 0xb8c0da49f7811e 0x16824fcc2670776 0x1b3c35449fb937a) (w 0x1b3e214846e8d53 0xeea428c39110a1 0x242440549fd8066 0xc6c49486469213))))) (q (q (q (q (w 0x136426f892985b6 0x163c29f848e93ff 0xd40fe81b48a7f 0x62c0e54a018312) (w 0x72e268850a8317 0x1432181c2cd0605 0xb4423d44d189a2 0x13d626784f488f7)) (q (w 0x6d227bc4cf09ed 0x6240d941b58312 0x13ae26384ea8367 0x139a274c4c709d1) (w 0x60c0e344e7898e 0xb6e16182da838f 0xbd2179c2c505e5 0x6040d042f5858a))) (q (q (w 0xb6616182d88343 0x11e2284c4c90a11 0x6040d144798996 0x142e2ad89e88347) (w 0x27fa286c5510a7d 0x13244e4453f898e 0x84e10982149393 0x1a10ac1810be5)) (q (w 0x16d400345bd8b7a 0x1e2dd80068b6b 0x29a015c5c70055 0x176405345bb8bae) (w 0x171e30481e2814f 0xa220f1c60b03c5 0x194c18d42898c5e 0x176632a831a8baf)))) (q (q (q (w 0xc6a2f9c6590635 0x197418d46098cb6 0xf8e33e83e28637 0x11e2305c69708f1) (w 0x1b2429644798d32 0x14b6365852c8c5f 0xa222ddc6e50b75 0x1b641f142898db2)) (q (w 0x18be36c862e87c7 0x17a2015c6c30055 0x190c05345e98d26 0x171e36885c6814f) (w 0x17d22ebc6d10bad 0x1b4c2da45f58da6 0x78e36981e28b6b 0x174a2ecc6d30bb1))) (q (q (w 0x1b3432345d38d9a 0x191e366864e8c87 0x1922305c6cd0c15 0x1ae400346498d72) (w 0x17ce35c85f2800f 0x1a0a325c6870c95 0x1a1c2de464f8d0e 0x182634386088b7b)) (q (w 0x17522fcc6350bf1 0x18d431945d58c6a 0x18d63d4801a8c67 0x6a191c3230035) (w 0xb2c00d42cf859e 0x194e3a4801a8597 0x6a32ac7a70035 0xb3400d42c18582)))))) (q (q (q (q (q (w 0xb46168801a859b 0x6a18fc31f0035 0x1dac00d43298652 0x196e3cf801a8cb3) (w 0x6a32ec7950035 0x1eb400d467d8f66 0x1a1e3cb801a8d07 0x6a349c7a30035)) (q (w 0x1e6c00d46978e1e 0x1ae63c0801a8d33 0xcaa00dc6f90035 0x1d3419540198032) (w 0x3e007832a8d87 0x1b0a00ac0150655 0x1d6c31a432b8eb6 0x11ee0c7847a8c6b))) (q (q (w 0x19520bfc17f0ca5 0x1d2c16046538eb2 0x63e0c782d08583 0x182a168c18708f1) (w 0x1d1432c4187830e 0x182e3aa865a88f3 0x19f232ac74f0cb9 0x1d7c34146598eca)) (q (w 0x19763a886868cb7 0x1a5a33ec7570d25 0x1d4c34c46838e12 0x1a4e3a386b88d0f) (w 0x14fa00dc6f30035 0x44109453f8586 0x84e0cc89b48023 0x1a5e0cc88b904ad)))) (q (q (q (w 0x1a6612382450c41 0x1ae612e8259032e 0x1a5e46288110d2d 0x3c00a80190f61) (w 0x170c31c46c38ff6 0x1a7c4d982568d93 0x161437086db0b96 0x9ba365c19909b2)) (q (w 0x1b4637786cd8c5a 0x1b4e27a82030b25 0xee41db83450a82 0x1b6620b88310aa6) (w 0x131c0f983391155 0x1e22372c485090e 0x163a379c78f09f6 0xe8416546d38da6))) (q (q (w 0x1c3e1db884d0df3 0x12123a4c82d1019 0x14843a6c61d0d42 0x13640cc86cb04ae) (w 0x9ba365c6cb0a4a 0xa4415f476b8482 0x1e5601c82628f03 0xaf23cbc64505b1)) (q (w 0x15bc2c186e10c82 0x207c4e384848f37 0x13643cd479f9022 0x248a3cdc1670456) (w 0x13d23d1c3950726 0x98c1a387a783fe 0x14e429e85910b26 0x219c47682588f53))))) (q (q (q (q (w 0x17242dc47ad918a 0x6ec0e086208b73 0x188607785b68b93 0x11dc27d81bf092d) (w 0x239245cc7b90f67 0xda418d48ed885a 0x150c2cb492386ca 0x204041826909ea)) (q (w 0x14524d9c1531402 0x15041eb49b589b6 0x27a60df89f0938f 0x18c62e386310541) (w 0x145a4ffc22b057d 0x752501c4c70992 0x24ba0c0c1830302 0x24be2bd84450746))) (q (q (w 0x2d2502c5eb0d89 0x93c05ac3a50212 0x13aa503c0d30272 0xa3a504c6090d66) (w 0x47c06080bb01e6 0x2ec08d4a0b8242 0x1741474a0d81de 0x28345058a0f80be)) (q (w 0xfdc219831a9417 0x2836491846508c6 0x216422f4a119416 0xfc421688ed1427) (w 0x136c280831a942b 0x1a3c360851b0a32 0x285e5058a111246 0xa3c12480ef04dd)))) (q (q (q (w 0x6540de81b90c22 0x28660ed81d90336 0x3bc50dc24b04dd 0x28745078a18943b) (w 0x1a345068605141f 0x17842f385e51032 0xeb2346ca15142e 0x10b422f4a0d87e2)) (q (w 0xfbc46e4a1787e2 0xd1e1a384f49433 0x1ebc3fc87610d19 0x287e3e081670fce) (w 0xee22eec0070bb9 0x15542128a2181d2 0x1012512c39d1447 0x1262202c5d70cfe))) (q (q (w 0x1084441467f837e 0x28a607583b8944f 0x28ae22384450d85 0x287e50f8a250f9d) (w 0x1fc44e9c47713a5 0x9b2516c2eb05f6 0x6f41384a2f8a4a 0x1fc03980a09463)) (q (w 0x27be03489ee9467 0x1cc00783750141 0xda42324a3580fe 0x28e60e88120946f) (w 0x188250fc22b143d 0x42c443462181e6 0x20ae41b882a910f 0x119251dc4d90905)))))))) (q (q (q (q (q (q (q (w 0x15bc4ee4a3d87f2 0xe742ad8a20947f 0x234e08588d29483 0x161a521c44707a5) (w 0x27bc3d84a458ae6 0x156c41f49ef9466 0x24fe26c893e907f 0x200a523c28304c1)) (q (w 0x42c3d8479b8f36 0x1e6c3f34a498212 0x29043e0479b943e 0x1e6c520c3ef07f2) (w 0x1e6e50f87cf1006 0xeb250fc20b0b39 0xc6a525c2c70586 0x1672526c7f51416))) (q (q (w 0x13a2527c4cd0992 0x294626385d70d62 0x197a529c0270911 0xf4232fc36f0bae) (w 0x13a252ac56105f6 0x9241364a5783e6 0x296e265848494b3 0x60e0c1818504d9)) (q (w 0x61627182d50b81 0x32a522c2951489 0x12c24c40cb8bba 0x82c10489f08bbb) (w 0x17c060812094bb 0xecc16a87a294bf 0x1252525ca4b075e 0x1772530c35506b2)))) (q (q (q (w 0x11dc24145dd8092 0x294e0cd8a5294c7 0x299618c831706dd 0x299e19b833b0911) (w 0x29a626684c90b35 0x120a535c5770b3d 0x15544b24a6d8676 0x296e2638a5a92cb)) (q (w 0xb2a537c9590b09 0x1744c14a71807a 0x6400a860a9307 0x17c0ed4a73801e) (w 0xe7443a4a758336 0x29e62f4811a94ef 0xf4a538c18914e1 0xccc2e04a7b8852))) (q (q (w 0xbac53d45c1865e 0x29f62bb859c94f7 0x139a53fc0190599 0xae2540c6090d66) (w 0x8943074a83852a 0x5432e4a85843e 0x2a1e3e58019001e 0x281c4f7c16d13dd)) (q (w 0x2a0a545c7411513 0x762541ca4510a6 0xaa546c2bd122a 0xcd40cd805f14a6) (w 0x260c23285b7065e 0x17ac34f8691143a 0x1b6c36e86df0c5a 0x22ac27185830dc2))))) (q (q (q (q (w 0xae10f82250c1a 0x160c50784e30635 0x18ec40c881f0c06 0xac15e86370c72) (w 0x2a0c2b78433085a 0xac509859e8057 0x1fe43b0856f1482 0xcd63e787e70f5e)) (q (w 0x93c06b896d13f1 0x1d0234fc83f0ab6 0x1ec417e83d30216 0x1d8c21482830d3e) (w 0xae234fc39d107e 0x1bbc2cf485f90be 0x283e53588aa93f3 0x29062f2863b0571))) (q (q (w 0x8942cf85770c61 0x482529c2b9043e 0x104c3614985930a 0xe245454a83884e) (w 0x2a2e10e82290e0a 0x283a547c57d0b2d 0x87c112865f10b6 0xe245444a0f8452)) (q (w 0x2a2610e82290e0a 0x282c2f2863b057a 0x1fe43b083f70636 0x170418d4a918f5e) (w 0x17943488a0b08ca 0xaf431c863b0c7e 0x1a7c3e08a911512 0x444219842d0e82)))) (q (q (q (w 0x1ebc3fc8761039a 0x2a2654587fe8d3f 0x282c23183530635 0x18ec31f85e50d22) (w 0xfdc54482bd11ae 0x28543d787f90ec2 0x2a264018a250f82 0x190441b8a530579)) (q (w 0x2a2422f86950d12 0x1fe43b082510d3e 0x1e6c3ff83350fce 0x27ec4f443358f9e) (w 0x292451583d28d3f 0x20ae40c882a8f37 0x762529c2bd0c6e 0x25ac0eb4a898d4a))) (q (q (w 0x25ae23b81bf090e 0xcbc2c188fb0905 0xd5c24c48fb89c6 0x2a2e0df847713d2) (w 0xbca52ac39d14a9 0x282c54584990ca2 0x1a5434485eb11c6 0x1262548c1bf08ee)) (q (w 0x197c17985c10d4e 0x198c532865108ee 0x178c4338a4a8cbf 0x197c1478a0b0176) (w 0x2a442f589828cbf 0xdf43614a918d2a 0x1fc04e437d86e6 0x2a5646486c29527)))))) (q (q (q (q (q (w 0x202a19ac1670669 0xfe40158a139426 0x197e0df865e8057 0x287254bc35108bd) (w 0xc6c2db8a0b1036 0x3a41dd481b8cae 0x2a6631686ae9417 0x252415c4a9b84da)) (q (w 0x10cc21686089293 0x10cc2168656953b 0xb5c16a881a953f 0x28361c98a0c9543) (w 0x168244dc89b0bfd 0x2a2424c4aa38dde 0x206a544c477037e 0x2a9650b845f07ee))) (q (q (w 0x98a553c3f908bd 0x99a554c18d0312 0xbf453f4aab8a86 0x5432d4a7f85ee) (w 0x9ba556c7f70032 0xb32557c6371032 0x257c2304ab181ae 0x2ace491851888c3)) (q (w 0x197a55ac39d107d 0x1abc1a885eb1306 0x6fc24c845f08ca 0xbec3f784771522) (w 0x1d743fa87ab05d6 0xbdc22383d08cbf 0xb7419582ca956f 0x111408480e90776)))) (q (q (q (w 0x2adc55a83d107ae 0x10441954ab9873a 0xeec45b82dd059a 0x2adc55a8ab901d2) (w 0x153c2af8a07073a 0x2ae62af839d11a6 0x1a324b9c5e512e5 0x194c32d8abb8456)) (q (w 0x1954305817f0582 0xb06154826882ff 0x2a3223dc4d308f5 0x6fc3f944d3837e) (w 0x18dc41b89711016 0x35c1dd4abd857a 0x117c43483ae957f 0x1e563ca826490d3))) (q (q (w 0x1c9439f8abb0e61 0x1c9639b872d0e76 0xcb41a985e11499 0x2ab423189710d3e) (w 0xf4c1d18429088e 0x5fc17e810b11a6 0x1d743d587e50e4a 0x5fe3df8a15037e)) (q (w 0x294c1fb8505141d 0x10a4076845f0d3e 0x1cb650a83d107ae 0x60450187a10d19) (w 0x238c30186c10f66 0xaf431b863b0c7a 0x2afc166468d8456 0x2ad41ce82fd060e))))) (q (q (q (q (w 0x283e0288312860f 0x1cc170837f0625 0xc1c00b810c949b 0xe744d183d100aa) (w 0x1cfc1158abc860f 0x44455c83070852 0x12fc257855f0a9e 0x1efc0158800860f)) (q (w 0x1f943d587f50eba 0x2ae60df86be8057 0x8ac34687b90f86 0x12fc25783070056) (w 0x15bc4454abb866a 0x8ac55d87e90fbe 0xc1c25f84af0056 0x2a64139402b866a))) (q (q (w 0xbac0768499060f 0x11dc0df872d07aa 0x204455084868e5b 0x25d4312805d03a2) (w 0xfdc32f41d184e6 0x3b407983d31036 0x1d743fa87ab03a2 0x10cc282869e83a3)) (q (w 0x74611481d08cbf 0x2a8440d886712f1 0x2a3415e805d0c72 0x1fd4396838f03a2) (w 0x1eac5488477037e 0x74632f8a150eba 0x25c455285e11305 0x7432f81d10852)))) (q (q (q (w 0x2a443928a0702fe 0x1d743df87ef037e 0x28943f287ab0fea 0x157c25f84af0056) (w 0x22e43db417f866a 0x1a343ce8a1083a3 0x23b40c08a0303a2 0x179430186c10d22)) (q (w 0x18f431f88e3106e 0x8ac15e86370c76 0x12bc0158a2502fe 0x21642cd402b866a) (w 0x5fe2b784fb08be 0xaa0e8c62d0ed5 0x1aa431d402b82ce 0x197e1158ab88c07))) (q (q (w 0x8ac3d986030579 0x12fc25787cd0f92 0xac3e3833502ce 0xcd652e82bc8057) (w 0xbca301ca6108c5 0x192c35942f3809a 0x1192273c4e705b6 0x70c136468d952e)) (q (w 0xd4c1a784948d67 0x3041d943538c06 0xa6c2c2460385ae 0x1cb606d82648e4b) (w 0x110c3b5c37108e5 0x13ec2b788429037 0x222e31786e690b3 0x22e627d856f134d))))))) (q (q (q (q (q (q (w 0xaca43cc5a510f1 0xeea0f4c2b103d2 0x15bc47842b18a9a 0x37c09842b389b2) (w 0x40c23c48f180ee 0x169c2c7497581fe 0x260e20b83b692f3 0x21fa508c6c10a31)) (q (w 0x205c1e3487f820a 0x148c1e34a258d12 0x2896512845e94c3 0xb3a546c0710261) (w 0xdac4b04a9180da 0x40c0974a97845e 0x2a9603381711543 0x2ae647880ff08f1))) (q (q (w 0x2aee01e848d0369 0x2af609580510261 0x19162d8864505b5 0x2b06133896d0369) (w 0x2b0e06680d908f1 0x11e2562c39d07ad 0x35c23c4ac781a6 0x218c24a40d781d6)) (q (w 0x11dc51d4ac98796 0x218e43184989477 0xed2450c8a10a29 0x25b455d4acb873a) (w 0x2aee17183b492db 0x26e640b88e31371 0xec2566c4170b29 0x7dc04b4acf919e)))) (q (q (q (w 0x2b4623b848483ef 0x2892563c0e5158d 0x2b4e1f9842b072e 0xeba239c38508e5) (w 0xf221f0c3df07c2 0x90c12c4ad581ee 0x29e653c861e95af 0xee2365c29b0d95)) (q (w 0x153456cc3b50076 0x18a4355849895b7 0x2b7e43383ac95bb 0x984132824f14e1) (w 0x2b860b3811a94e3 0x11ba571c4311059 0x25442ce4ae582f2 0x1b9c36a8951856e))) (q (q (w 0xa6c31786c70c72 0x15bc16482c70486 0x2ba6465825895cf 0xeda575c38508d5) (w 0x11b2576c0e705ca 0xe2c2384aef82f6 0x6a4130438b8b4e 0x1c40944af184ea)) (q (w 0xd8c236407181b2 0x209e042882695e7 0x10fc57ac37108d9 0x2be603b812895ef) (w 0x2bee2ab82e30775 0x201a43ac56110e9 0xe1423648078aa6 0x96257ec44102de))))) (q (q (q (q (w 0xb40944aff8b96 0xae2016c0d902a6 0x169447948899112 0x2c062e586a291e7) (w 0x2c0e1ea835d07ad 0x2412582c55f07a9 0x9e4132490582e2 0x1b1c30b8258960f)) (q (w 0x2c2e37089069613 0xae2586c29b1301 0x8a415e4b0f955e 0x2c1e2a78b069623) (w 0x13ec41289bd0929 0xf52589c2c9058a 0x4ba02ac3d100aa 0xd1427a4b1580da))) (q (q (w 0x2c6618083d2962f 0x2c6e2af839d00a9 0x14521edc10b07b5 0x11ba409c4831026) (w 0x122c4c14b1d82de 0x149454d48319062 0xb1427d8b13093a 0x1eac3b481bf0592)) (q (w 0x12bc3d084bf0986 0x260e07b811e893b 0x289a589c4311015 0x2c7e1ce8a278aa6) (w 0xe742a980dd1331 0x231e2a088c69333 0x4a2590c447110d 0x150402a4b2380da)))) (q (q (q (w 0x11044434b258a72 0x2ca61c0846c964f 0x11c2595c37b08d9 0xb8c1db4b2d870a) (w 0x11d2598c0e3165f 0xe841dc4b3382f2 0x2c660838b18966b 0x2bea59bc20509ed)) (q (w 0x110c2364b398742 0x23a621d88e89677 0x962574cae90761 0x15042c74b3d918a) (w 0x154c19e8341076a 0x2cfe0bc846c867b 0x53a228c17308a1 0xa744a74b418106))) (q (q (w 0x10740b7846c929f 0x2d1607b88329687 0x14625a3c40d07d9 0x18b45514b498456) (w 0x2d2e1d288749547 0x22da42dc85b0b41 0x4725a6c54d01ba 0xb8c5654b4f92ee)) (q (w 0x127624e87ae96a3 0x2ce25a9c3a307a9 0x154c1da4b5581a2 0x156c1334b57882e) (w 0xc842264b5981c6 0x6a40678266889b 0x7f40d94b5b8ab2 0x2d7e14d82b896bb)))))) (q (q (q (q (q (w 0x9c2039c0730625 0x6432a4b61905e 0x2d8e3de8015001e 0x2d9620e80830295) (w 0x23e448684571241 0xbb44bd490d8ade 0xcec1ef831a96cf 0x29de2b08a7696d3)) (q (w 0x22b24fbc37513ed 0xa945474b6b8a9e 0x3141474a8f83de 0xfe44ae4b6d817a) (w 0x5400c868296df 0x23a2341c71d001e 0x52474c40b0746 0x7ba5b8c37106f6))) (q (q (w 0x3c556428b8516 0x1a6412c4aad8fee 0x2d462ab8b508d33 0x49a45fc103117d) (w 0x10544414b7380f2 0x95c0fa858a9107 0x2dd640f88c5053e 0x203a5bbc34f05e9)) (q (w 0x18dc15b4b798862 0x1d7625f875c96f7 0xf1a35bc6470d6d 0x18409048819102) (w 0x2dfe2a3826696fb 0x1d724a6c94d078d 0x18a430281810456 0x6060c184c30e86)))) (q (q (q (w 0x1d820c1c39d15f5 0x27ec24b41818302 0x153c13c88ac8e87 0x1d86313859c8ebb) (w 0x27ee2b784310b35 0xef241ac3f91069 0x22725c0c55705c6 0xa4446e4b8382f2)) (q (w 0xd2410284f491bb 0x2e1e03e8126970b 0x17fa51bc3f7146d 0x15041de4947928e) (w 0x2e2e05b89ac9713 0x11d25c6c07d0251 0x15d43174b8f86b6 0xcec198851a9723))) (q (q (w 0x2e5646583ae9727 0x2d2a486c29b1219 0xe744614b4b8202 0x26f64de89ba9187) (w 0x2e5e0bd83871465 0x61a168c2c905a1 0xd2459b41878592 0x22de2a688b68593)) (q (w 0x2aea582c39d1609 0xcfc19e4abb8aae 0x28a62ad8a28867b 0x2da259bc17b16c9) (w 0x9d45ad4b65898e 0x6161fe818496b7 0x1ea2008c3250021 0x38c38747a98a5e))))) (q (q (q (q (w 0x28262638a088e1f 0x8fa47dc33111f5 0x113a11ec23d03ca 0x2d6a11fc44b064a) (w 0xcc42e04325849e 0x1df403d87048897 0x1df403787b080f7 0x113e05489c480df)) (q (w 0x17061f883f70635 0x22ea155c4770555 0x154c21280e9077e 0x2d6e5c28152938b) (w 0x18b449a4b698b2a 0x226c0ea4b99837e 0x16f244dc1bf14ba 0x9c401385dd014a))) (q (q (w 0x204440c825b090e 0x90c30085ff118a 0x6fc0cc8477093a 0xe5429645dd8302) (w 0x295c2de82d90ae2 0x1b9401183390a26 0x2e643518487090a 0x17740eb81d5008e)) (q (w 0x183c2e3864b0d62 0x6fc24c8a8b093a 0x664121889b08ee 0xe560c089e90992) (w 0xe6e2bc839b0a59 0x15cc16c87a30a59 0xce432b8a510c86 0xe4c3cb42d98302)))) (q (q (q (w 0x15e41cd852d0b62 0x144c0f9839505b2 0x1a8c24384850672 0x1324545849d1732) (w 0x75c02381d513d2 0x60423b81bf0932 0xe4e0cf825a85b3 0x7060e0805d03ad)) (q (w 0x9721cac1810c89 0xa441d7839b9196 0x14b62c7859107de 0x54c005816f0285) (w 0x50e50081b502a2 0x5462bd84131175 0x2d622eec3450b29 0x14ec29e850b12da))) (q (q (w 0x142e13c80e30ad6 0x121a321c38708e9 0x2032322c25b1602 0x125a325c11b1052) (w 0x1f8c53946e59266 0x1cb613a872c9137 0x120a465c0f1078d 0x3ac558448389b6)) (q (w 0xfd41d649338772 0x60414783950636 0x3e4125827092db 0xff448783ac94a3) (w 0x31a487c81f10ce 0x31e0c085b10bb6 0x2a3252bc275170d 0x33c0954a5d81be))))))))) (q (q (q (q (q (q (q (q (w 0x24ac4ee4a738202 0x2436121890c9257 0x31a545cb8f08dd 0x2a3607b80f901f6) (w 0x1462558c41f0b2d 0x84a5acc209041a 0xa742c34b8f9022 0x90c55782b69737)) (q (w 0x85c100828a955f 0x57444b814b029a 0x9b402480fc82bb 0x137445540fd84de) (w 0x60424384850672 0x158417d89c28403 0x1ce1728072842f 0xa2e2ba84350b35))) (q (q (w 0x22aa328c65105e9 0x225e0c08435086e 0x2e763708641056d 0x3a2ccc2450b31) (w 0xef25cfc38306f2 0x117a1dec5330a8a 0x2722299c4630662 0x60435c49c98302)) (q (w 0x17260c085c88d73 0x1a2d8c1810b61 0x6042da40078302 0x1e8e0c087a28b6b) (w 0x16da147c181051d 0x6042de45b78302 0x183e0c0860e8b7b 0x1832308c1810c21)))) (q (q (q (w 0x6042e3460d8302 0x78e0c081e28b8f 0x22aa525c1811495 0x60454248ab8302) (w 0x18c60c08630950b 0x1882065c1810195 0x60434c46218302 0x6060c08b6c8d33)) (q (w 0x2db606680d90f61 0x2e862de85fd038d 0x183a5d1c5f30d01 0x30c47f4ba58b7a) (w 0x11dc27d8742974f 0x173e2d885ce9753 0x17de0d185bd0bed 0x16825d5c4370b41))) (q (q (w 0x3dc3254bad8862 0x3c00a86868c97 0xc6a5d7c7d90032 0x12c1a78bb1851e) (w 0x117401382d5014a 0xebc1d683c5101a 0x1bb4433891b0d22 0x10c41c886e70dd2)) (q (w 0xd0e1a185dc9767 0x54a2eec19904b5 0x17da5dac2050406 0x17de12b8259004a) (w 0x31a5dbc2550911 0x10ac32b4bb9814a 0x3841db4bbb885e 0xbc1894bbd85ca))))) (q (q (q (q (w 0xbd2017c2e5076e 0x4aa17ac6570c8e 0x2a40984bbf819a 0x152c2c84bc1825e) (w 0x2f160df89349787 0x20925e3c9c90b39 0x2f2e41b8bc98ade 0x2f0a5e6c4fb0565)) (q (w 0x99a5e1c4cf09aa 0x20645e24bcf81b6 0x6fc0ea8bd18bfe 0x2f563c68bd38332) (w 0x2b52328c28f0ca1 0x18d25ebc2710a56 0x3e41e3463581b2 0xeb40138a8c97b3))) (q (q (w 0xec05582cc97b7 0x59c07b8a528077 0x2b8c1e54a538862 0x3341664bdd8862) (w 0x2f7e0bb812901b2 0x18425f0c39d16ad 0xada5f1c2930532 0x6045b2487390e6)) (q (w 0x161448381c50a0a 0x24d42ce859f04b2 0x206441b88c5103e 0x90c15b86370c72) (w 0x17225f2c29b0ade 0x1f8a5f3c245048e 0x18a5f4c2570332 0x3ec4e540638b9e)))) (q (q (q (w 0xfd42c145cf85e2 0xa4415b49cb8ae2 0xa4414d89e497d7 0x7524f2c4cf09aa) (w 0x13fc4554bed8b92 0x4c45e0863497df 0x24f435289f08c6b 0x2f0636587fc8d4b)) (q (w 0x16825f8c41f0b1d 0x3dc571882f0da2 0x6fc4864bf38862 0x9bc05285f6921b) (w 0x7141218bc504b2 0xa6c49a894f13ba 0x1bbc2e5862d0ade 0x2fd65e486e7103e))) (q (q (w 0x2f7441784931241 0x3dc5f9843115c6 0x2fce261877897bb 0x20925fbc4bb0fc5) (w 0x2fe62b786ab0dd6 0x2fcc27d84310d3d 0x1f8c25787ed13ae 0x18d234fc7cb0976)) (q (w 0x1c0439e8079154a 0x1e3231ac16102d2 0x22b45b5854b1782 0x12ec3f189d717e6) (w 0x1f8c0158bd48e03 0x1e042cb47cb8782 0x18dc344845f07de 0x159426784d5108a)))))) (q (q (q (q (q (w 0x114c28787010b5a 0x13ec3e5871d0c6a 0x8ac25d84af0fda 0x159634f8bf313ae) (w 0xabc0b880951341 0xf541d282cf13be 0x10a439e8105110e 0x157c3e5871d0aca)) (q (w 0x7b40f5875b0d3e 0x275c5f9822b064e 0x25625787ed0976 0x7ae26e84db1155) (w 0x7b626784d517e1 0x20bc36842af8fb2 0x3dc193c80b105a 0x18d648f89ba8acb))) (q (q (w 0x1fb234fcbf913a5 0x2fcc11584af179a 0x21e43fe89d70fc6 0x2faa04ac0950fb2) (w 0x1abc3fe87a90c82 0x2f4c3d98bcd0f1a 0x143c2ae85630fda 0x1f8c5f989d70456)) (q (w 0x95a04ac4bb012a 0x128c5f4455d8332 0x20644628bc50fda 0x2e9a2b1c6370c72) (w 0x10943ec87bd02ce 0x9dc3c6824303da 0x1354267858f0e3a 0x15a45e182910ace)))) (q (q (q (w 0x1ecc3f641ed812a 0xafc31b88e3095e 0x2f0c148871d02ce 0x1de411580950ad2) (w 0x159c15789d703da 0x7b65fb80950ad2 0x9dc3f68bf50f19 0x275c04a87a50962)) (q (w 0x2772157c1ed0ffa 0x197c4eb44cf973a 0xabc3bc81ed0ffa 0xada0f6c4af0fda) (w 0x2fda157cbc911aa 0x158c15b41ed83da 0x90c25f87f70456 0x9e43bc878d13ca))) (q (q (w 0x159c2b481ed04f6 0x6442474095812a 0x1356310860c83db 0x166a2b1c24504ad) (w 0x26aa2b3c4330a0a 0xb5c24346d18832 0x112c28d44878336 0xff42c1444b89b6)) (q (w 0xd4428085188e03 0x1c761c3846c86a3 0x16da39ec6111245 0x248a3adc60d037a) (w 0x1de622f846307e6 0x1e0607880f5051d 0x1e362b982970b09 0x26ea3d2c3651155))))) (q (q (q (q (w 0x89c15b47a98ade 0x59c5af47bd853a 0x17cc34084028f97 0xd543f1c3370fb3) (w 0x11c0228bd68fdb 0xe1c23847f781ee 0x25604a87fa8ffb 0x243a3fdc9d51049)) (q (w 0xcc1db482d8722 0x1b5e07386d6908b 0x295a456c067117d 0x148424b48bf81b6) (w 0x247e27d89bb121f 0x173a4d0c0fb0b6d 0x38409645cf838a 0x24d40e7825693af))) (q (q (w 0x190431685cb056e 0x3f400385de839f 0x3f60b48b10800f 0x183a2efc0c50b6d) (w 0x277e3048195832a 0x1e0414782f10791 0x169c15489e293cb 0xb5453683ac93c7)) (q (w 0x29b60b1806494af 0x192552cb770789 0x1ca25afc31b0baa 0x13942c24b6b82de) (w 0x2f0e24e86509783 0x75a5e9c06103b5 0x3c41ca4bd5809a 0x166a5ebc2c501ea)))) (q (q (q (w 0x16125f4c5970ada 0xb0c1ca4bf18ae6 0x2fde11581d897e7 0x24a21cac3370729) (w 0xf2408e83550046 0xec419b880d07c2 0xc6a1aac391075e 0x10d421b856f105a)) (q (w 0xa640ce825c87c3 0x29b60238a6c97f7 0x2fc25e0c29d1781 0xa3c2e04bfd852a) (w 0x7c01281da97ff 0x133426586c69803 0xd3c1ab85148997 0x64c14c825c9807))) (q (q (w 0x301e14c82b6980b 0x167c1ab85750635 0x12745dc4c098b42 0x302e28185a09773) (w 0x66412181930429 0x1a0432482da842b 0x195a16dc3370806 0x2fb2201c3fd07ea)) (q (w 0x158a324c2990526 0x15e43634563852e 0xe541d845798c1a 0x107c5c14395875e) (w 0x2e0e0238bd48d03 0xf24024804303ad 0xce428d4b839706 0x2e4e5c987d897ab))))))) (q (q (q (q (q (q (w 0xd6247803516b9 0xd461a883df1725 0x2d764918bd50635 0x24d2129c2530d8d) (w 0x12744944b938372 0x286e07c8a1a97ab 0xa920f7c09503dd 0x2544ad42a5812a)) (q (w 0x3e04a800e92b7 0x6200ac0950029 0x25451a4019812a 0x29fe04a8a7e946b) (w 0x2a3a5b8c09516e1 0x2545cf4a8f812a 0x25604a815c973f 0x31a0aec2490d8d))) (q (q (w 0x15cc0ae40c7893a 0x2fb6115851a82bb 0x6525dacbb509e9 0x5433e41958b7a) (w 0x4aa606c00f0032 0x6423c4c0f81da 0x14bc4494c11801e 0x162e14d858a9127)) (q (w 0x95a609c0470791 0x7c415b4c158a4a 0x183a2fbc2570bee 0xab260bc2930532) (w 0x30c3c242ad82f2 0x30542c34c198e2a 0x1c7c061878e982b 0x1e1c06187169837)))) (q (q (q (w 0x307e04184f4983b 0x30860a985970102 0x308e0b581770de1 0x12225c3c16b170d) (w 0x8cc04b4c2589b2 0x52c0a98155054a 0x364343409780fe 0x6a46104155819a)) (q (w 0xaa413282610a86 0xd2404346878aaa 0x6944f18c210b2e 0x2bc40a982610a86) (w 0xaa406d826b0e5a 0x201213ac55504ea 0x5ac45f472d902e 0x25609c8094917f))) (q (q (w 0x95a1f1c57107c5 0x3042578c299033a 0xb5c5d84c11802a 0x309e27f85189843) (w 0x14cc3c0834f0635 0x44c0608463142e 0x2262089c2c50862 0x1a1c0d280870a86)) (q (w 0x1554130815304ca 0x40c09341a584d6 0x3fc04a434f80d6 0x4ac55e8ab8812b) (w 0x71e10681c68d0f 0x226605d80c1051d 0xa742c281f3056d 0x2ae6281859c83e7))))) (q (q (q (q (w 0x295a04ac0170129 0x30a6408886708ee 0xbb44dd85750fb1 0x30b60fa82569857) (w 0x145a50fca1f056d 0x300c3284c2f8a06 0x2dc46d8b8c9863 0x71c2d048db88a6)) (q (w 0x10f434141c7926a 0xab606d82ac9867 0xf124afc95f0a31 0x24e4348880d0226) (w 0xb8418941138722 0x1bb448f42e186f6 0x30d633b89390d56 0x225a420c84113b9))) (q (q (w 0x89c0c2862f0492 0x2f3437389f10412 0x2fe40c2cbc909f6 0x12cc3ff87f108ee) (w 0x15942b783910982 0x30de24e82ad0e42 0x30e607f81030f61 0x19d621886751019)) (q (w 0x3b433a8c370fb9 0x30f620686c29877 0x3dc39080db170d 0x1d0461b87dd0cea) (w 0x25dc4114b879876 0x27ba4bbc3910762 0x2b5261bc387046e 0x110c54a486390c6)))) (q (q (q (w 0xe2c2d38a958af6 0x200c154884713c6 0x26460f8a8e8717 0x30dc4f780890466) (w 0xe2c0d280d30f62 0x58c382807b070e 0xaa413a826b0e42 0x211c23e8763039a)) (q (w 0x1f7403dc1611006 0x110c361438b87de 0x169c54a8b2c983f 0x200c154884713c6) (w 0xb543ec49e382de 0x25dc21a8437152b 0x278c0d280b70c96 0xaa40b782750e42))) (q (q (w 0xe2c1f787dd1006 0x9d60b982748717 0x9d21c5c49d0715 0x9d63ee8803083e) (w 0x278c0d280b712fd 0x107c154816f00f6 0xe2c13a872101ee 0x1ee40183910fba)) (q (w 0xaa445f826b1871 0x10c4571880c834b 0x1c8413ac0f704d7 0x1d04401807b034a) (w 0x10a458e407b970e 0x15fc2d585650e82 0xe2e3ee81a58e42 0x219c2f4893906a9)))))) (q (q (q (q (q (w 0x9bc5c3c6250c56 0x98c05b8241186f 0xab41c54c3b84c2 0x1f743f383ef0972) (w 0x1b840e882668717 0x15640d289070292 0x12e461d81a90522 0x12741c582ad0e42)) (q (w 0x1f743f381a90ab2 0x49c03a87b08293 0x5cc19280db069e 0x3b407b87410e42) (w 0x49e3f387dd0292 0x3dc3a088bf0e41 0x1ec093867501da 0x90461b8720824f))) (q (q (w 0x98413180b701b6 0x6a43f385590552 0x13ec4ea41498fce 0x12740a48802834b) (w 0x74615489e08293 0x742156c4f303dd 0x8440af41a98352 0x3dc0d48720864b)) (q (w 0x1f9c09388030292 0x25644cf407b80f6 0x52641c880a824f 0x201418d85cf051d) (w 0xd3e5e586d48353 0x11aa03dc4c300f5 0xc841a0847508a2 0xe2e369858f063a)))) (q (q (q (w 0x224a228c6410d89 0x1b3225cc0db0552 0x1942279c66f0a52 0x205c1398ad5009a) (w 0x3dc351869b0c5a 0x1e7c312826e8ceb 0x309424283ab0a52 0xe4405d80c10cea)) (q (w 0x29b456a46cd81ee 0x17a449c811b023a 0x4dc053479f81ee 0x7c60f88516814f) (w 0x19e617881c50cf1 0x9ba402c88b14f9 0x18b441b888b914e 0x1e7c3158a1c914f))) (q (q (w 0xbb430c48bf851e 0x25fa30cc42f06ca 0xcec567495987f2 0x59c32549d585aa) (w 0x13fc0e184968c97 0x103420e801893c3 0x233e46783ac94db 0x233c46c85211349)) (q (w 0xaf24d2c4d9075a 0x58c117851b08a2 0x2f2e2618790959f 0x845a7407b80f6) (w 0x22fc16b88d10762 0x100c18d85d31132 0x3dc33c847707fa 0x5745e345d38722))))) (q (q (q (q (w 0x199427284e3106e 0x15bc23b83ad119e 0x175444c88be82bb 0x57416a82d70636) (w 0x1d2421a84370ba6 0xe4439080f70cf2 0x834271889682bb 0x16742c18a451736)) (q (w 0x18b441b86df04e6 0x15bc337866511b2 0x19e620f89e28ba7 0xd8c1c38acf0e09) (w 0x13642d5816f08e2 0x233e3ff87210afe 0x9a42a18bb51561 0x19d40c88a6693c7))) (q (q (w 0x2dc05d80c113c6 0x19d619683ef0722 0x19d41d884f313a9 0x3dc1c887d902de) (w 0x200c42387dd0fce 0xcec19889ec89e7 0x13cc3ec84fb1852 0x233c40182a9152a)) (q (w 0x1d0424e839107de 0x1d2421a84370852 0x73442e872101ee 0x1f9c3ee84c10ffe) (w 0x682279c07b04ee 0xc6c32085f90f7a 0x180c16a86e10d9a 0x13644d2899f075e)))) (q (q (q (w 0xe442b7815d0ba6 0x3dc3a48435086e 0x120c17a415d8e42 0x9bc56a8529009a) (w 0x18b440b86a104e6 0xeb433786650cd6 0x278a0d0c0f70722 0x4e43d881a7010a)) (q (w 0x22640a9814d0082 0x120e20f816f016e 0x17ac40b87f70239 0x22fc33786650c56) (w 0x175424183af0f3e 0xe4416a82d70636 0x120e3f380f7039a 0x19bc33284fb114d))) (q (q (w 0xaa424183ad0342 0x13cc0ae88471006 0x10dc21a84c10ffe 0x12741c887490e82) (w 0x73442e872101ee 0x1ec13b87dd0fce 0x217439080f704d6 0x1ee03d8277039a)) (q (w 0x47a0aec16f0e81 0x12f403d41a192e6 0x120e214856480f7 0x1d2203dc07b1795) (w 0x107c58e44f381ee 0x168a2eac5a50ba7 0x19dc49c86ab0dda 0xbb421b8505078a)))))))) (q (q (q (q (q (q (q (w 0x200c33c87dc8b47 0x19d620e8c3c8bf3 0x1a6233cc19f1199 0x9745fd819f143e) (w 0x18e4373866f0b96 0x1d0234cc3b10f5a 0x31461846cd9872 0xf2423b804d017a)) (q (w 0x1b1c360827104b2 0x1b7431685cb102e 0xe444ee86e10daa 0x962363c24309b2) (w 0x277437085cb11b6 0x1e7e03d82430536 0x30ba3dec4c10b55 0x94c33247f78446))) (q (q (w 0x2b22129c3b111a2 0x1ef2453c43705da 0x91c57f47bd8986 0x144c39248bf8cde) (w 0x18e4370859d056e 0x185c46285cb106e 0x4e43d8451384b2 0x26961bd86c2919f)) (q (w 0x17de32085cb0bed 0x96416885cf0301 0x20b435589390c12 0x10d446283e10c5e) (w 0x1894314862b086e 0xe442b7826f0e92 0xd52168c2430536 0x187c40b85e911b2)))) (q (q (q (w 0x18e44a843558c2e 0x17dc46286e10dde 0x90c07d80f904b2 0x162a1f0c56f0536) (w 0x207c5b782570902 0x90c1fc829b118a 0x95c23f85848bef 0x11fe462881f0c5e)) (q (w 0x5262188149120d 0x5a454b482d8536 0x27564e689f092a3 0xd524f1c5011155) (w 0x1b1e06188150d8e 0x27b61fe83f51155 0x15bc4fd85111249 0x1a2c22e83f90722))) (q (q (w 0xebc3328867106e 0x27c621883f90722 0x299e0b2836b08c9 0xb44137847f0c49) (w 0x90c2b7829b0722 0x1ffc3cf83e085a3 0xb4407688db0982 0x200c3d781cd0ade)) (q (w 0x1b0a168c7dd00f6 0xb4439043e186ee 0x11fe1fc882c85a3 0xb423cfcaa508b9) (w 0xb4603d880308fe 0xfbc0b784831659 0x11fe03d87410cda 0x11fc3ff80f70d8d))))) (q (q (q (q (w 0x1ec14d87af0ade 0xb4440187bd0fba 0x200c03d82d1128a 0x11fe4c282b885a3) (w 0x2ec2168c4c305a1 0x71a363c2f105da 0x67410047bd8bf6 0x18242bb89e10c1e)) (q (w 0xfc4408862f0d56 0x229c339867707ee 0x10c41c8880d10a2 0x80627d84770486) (w 0x1aa41c985750351 0x172c614862f1236 0x230437786e70dd2 0x11dc12184310722))) (q (q (w 0x14620d4c20101f2 0x18be35d820186d6 0x96c1ca80290761 0x1c121cac8c510ce) (w 0x19de10e822f1466 0xdfc04b84131469 0x87411786770e0a 0x8bc15e40978ec6)) (q (w 0x2d62453c1690cef 0x71c5d086eb0d82 0x26162da85fb126a 0xdec148899b001d) (w 0x25c2368aaf06e2 0x236c0768c39083e 0x25e0b9807d016e 0x219c1d88a95075d)))) (q (q (q (w 0x28d616a8c209337 0x274c54ac4b30fe1 0x1894353826f0786 0x90c3d783911336) (w 0x1f9a54bc435086e 0x25c54b8aa5897a 0x1ec168857f0852 0x1ef204bc7dd0e82)) (q (w 0x18b441b85b51182 0x23343378665033e 0x2e4437347bd8762 0x11dc2d188c10636) (w 0xb5c1478a95152f 0x7341c887bd05aa 0x3ec03d82430f5e 0x236c552874901f2))) (q (q (w 0x1ffc04b874901da 0x1c8416887dd0b4e 0x19e616b8678812f 0x71c3328493122d) (w 0xe445d983ad0b42 0x13a45db82b68f7b 0x78410486411022 0x71c5d086ef0dce)) (q (w 0x1ef41fb85c10b46 0x15fc0e68391126a 0x17ec0c086b505a2 0x31413580fb0b6a) (w 0x30220f0c07b017a 0x1bbc1d6897b07ee 0x18ac31688671272 0x2832104c3910c4a)))))) (q (q (q (q (q (w 0x8240f088ed0dc6 0x1ec13580fb0302 0x71c49d844883c3 0xc6c5d985a31812) (w 0x13a603d81cd0722 0x229a35ac4c10ffd 0x15e2371c16910e2 0x2bc43cf84770386)) (q (w 0x172c40b868b04da 0x19bc33288670c5a 0xdac37145798486 0x1ad428785ae8dc7) (w 0x71a04bc09708a6 0x20dc4bd85a10926 0x16d449a85fb102e 0x19bc332819f0c5a))) (q (q (w 0x3ec1c883b1119a 0xeba0e3c26b01f2 0x29c2da45fb8af2 0xe4c03285d10bda) (w 0x2ba433782930b96 0xb5c5af40a78762 0x4740b180a705aa 0x30c4cd85e30236)) (q (w 0x14941298698814f 0x94e1238a350a52 0xc6c30684db0fed 0x172c1c9828f0b6e) (w 0x2ba433782990526 0x1af40788a350762 0xe44129899b014e 0x30c168857f039a)))) (q (q (q (w 0x304c08e40a780f6 0x94e07a85e30ce6 0x15fc1c880a71336 0x1ec04b80c30f5e) (w 0x10d421b85a70ffe 0x1742053c2d10fba 0x8403281a30bea 0x19608d811d02c6)) (q (w 0xec41d7800305b5 0x1942f18867072a 0xe4412c896f0532 0xeba001c0c306aa) (w 0xa032c3b10fc6 0x1ebc2bf81cd0486 0xb4421a807b012e 0x219c0324003814e))) (q (q (w 0x25c07b8002814f 0xc05382528007 0x15fc1c88437086a 0x25c16880c30f5e) (w 0x2eaa001c43100f6 0xec447287e30a02 0x19cc49c88670dda 0x15fc1c8880d10a2)) (q (w 0x3dc03d80c305a2 0xb443ee85a70ffe 0x192c00180970f5e 0x1ec04b80c30006) (w 0xb4420f8ae48007 0x1f7421487210006 0x714178897c812f 0x25e21880968347))))) (q (q (q (q (w 0x1b0a16dc41b0fb9 0xb6c2e9881b087a 0xb6e3ee872102e6 0xd5600182d10e82) (w 0x203433d862d1065 0x17d604b807b0ba3 0x5a43768a650d39 0xeac2748a1511da)) (q (w 0x60433181e105aa 0x2f406285bd0bfa 0x30a437341e180f6 0x192e1c888c1152e) (w 0x3ec0c081e1152a 0x78603d87af0486 0x14045d586271309 0x7341f885c11246))) (q (q (w 0x13a2331c28f00f6 0x6a433183af0af2 0x17f432684c10ffe 0x16f42db85b5051e) (w 0x3ec07c82d505ae 0x1ec0e68391038e 0xd542fa81e10f5e 0x17ba04bcaa5012e)) (q (w 0xf743f641e18b6e 0x1b0c4bb866712fe 0x1c141bd837102c6 0xe4421487fd08e2) (w 0x5bc07b87af0afe 0x3dc2e843558fba 0x1f7420f835487bb 0xd561ee87410186)))) (q (q (q (w 0x3dc1aa81671039 0x1ec04b800305a2 0x25e0b489528007 0xb461b5822f12be) (w 0xc6a1aac4290ba5 0xb5432685c10bf6 0x71c2da828f0b6e 0x3ec21883910cf2)) (q (w 0x30220e3c26b01f2 0x238c16c43dd9766 0x96c322861705ae 0x90c0cc847717a2) (w 0x8560cb821489d3 0xf120d1c0fb0345 0x21f41d745799272 0x165426b89408ba3))) (q (q (w 0x2f122f7c3ef0756 0x90c24e83950c4a 0x29622fac0f909d2 0xa2c36345fb9032) (w 0x3e440645fd8892 0x13ec1c884310bfa 0x30a449c86eb090e 0x1a9c35686ab1022)) (q (w 0x17f623b83910f66 0x227a0b2c16516f9 0x18945c388c50332 0x198e06180f7168a) (w 0x19ac2e586a10425 0x1a661d786678cde 0x1a7612e88dd0425 0x47235aca0112c5))))))) (q (q (q (q (q (q (w 0x7ec0d9479f92ce 0x3145ca83928f7b 0x3ec0de894c8fc7 0x1fde60182f48fdb) (w 0xf72438c5031155 0x60432883150632 0x2dcc3824319818a 0x21f603687b087bb)) (q (w 0x1814355848705b1 0x11dc31286291022 0x247a44fc2430332 0x20dc48f48cd8dde) (w 0x286410948db91c6 0x23144338811075e 0x1b0c1ba89ee8427 0x54c09e81390106))) (q (q (w 0x302422448dd829a 0x6e4535860e91cb 0x172c376893515e2 0x112433d89390c5a) (w 0x1f8c2de85d10632 0x90c21887ed0332 0xc6613580f90722 0x185c40b883711c9)) (q (w 0xe4433c825b051e 0x10c43a480f90486 0x1f8e03b887c8c1f 0x14d4298814107d9) (w 0x21f644f8bc48283 0x227e24e87eb0631 0x2b42432c8651789 0x14b430e84d70d42)))) (q (q (q (w 0x239a296c19904ba 0x21f43f848e591aa 0x12ac25f87910fce 0x15ec2098596922f) (w 0x245e25b89169277 0x245c4a0c4bf0ef9 0x254e2bd8c10922f 0x257e2e58c050d71)) (q (w 0x239a34cc3910d31 0xebc33288370862 0x11403149638722 0x5a4303896903b6) (w 0x12741e2886b0cf6 0x21ae11584310332 0x12c49e8671078d 0x8ac4358651009a))) (q (q (w 0x1742026c431093a 0x227a2e8c39112c6 0x21f43ea465190fa 0x2302328c6510ce3) (w 0x1f7c2188b990dde 0x21ae32887e50fa6 0x21aa44fc3750131 0x21ae48b83ef095e)) (q (w 0x1fda49ec4e90fdd 0x2e0c2248a031376 0x19cc35e86e7093a 0x24f411582130c02) (w 0xe4421883f707e2 0x1af428b47f78332 0x8ac27d8213127b 0x1a643fb87db0faa))))) (q (q (q (q (w 0x16542c984d70ada 0x12c30746998722 0x10c4224880d14d2 0x127430b8837102e) (w 0x187c46c83b105aa 0x1fde1c8819904ba 0x8ac4e983511855 0x1fdc3ed87d70faa)) (q (w 0x12741d783b105aa 0x238c41b86c111b2 0x97430b861d0c3e 0xe440cc86990522) (w 0x269a1a8c54b0afe 0x16542c984d70ada 0x12c2e586b88d33 0x1714428866f0326))) (q (q (w 0x10c41c883af0ba2 0xa45b389288d73 0x181c3d6881703b6 0x1b1435e86bb00b2) (w 0xd241a085170132 0x1f842c786d309ae 0xb4437e822b0f3a 0xd263f2843109f6)) (q (w 0x18d437782f112bd 0xfc41a4856d0b36 0x81c04686b907ee 0x5b434c8291054a) (w 0x13ec16887370dfa 0x1f4c3ef822b0862 0x1f843aa879d0fca 0x245c1c884af06a2)))) (q (q (q (w 0x2e0a046c86b0a96 0x1a6c0c08607102e 0x1342f785c10d46 0x10c434c84c90a02) (w 0x127405e80c50722 0x13611581990186 0x1fba1a4c639056d 0x13ec34c435190fa)) (q (w 0x136218822b009a 0x2e0c0ed809700c5 0x1a5c30086730d16 0xe44218804d0522) (w 0x30c24e80bd018a 0xd44338822b0332 0x1362a586510756 0x1bf413580ed1209))) (q (q (w 0x10c427d82d10e6e 0x1f943e98c1d0fbe 0x23405b84af009a 0x198a026c91710d6) (w 0x24f2031c7eb0f42 0x2362ca821309ae 0x274c1458a5b0d8d 0x238c41b86a1048e)) (q (w 0x15b430b861d1612 0x234148852d04ba 0x234416182d705aa 0x6641c8847709f6) (w 0x15ec60642138456 0x5e41c5841b1516 0x84c031838b8e32 0x107c2a583c106a2)))))) (q (q (q (q (q (w 0x106c21e889a80c7 0x1cdc0b785d31036 0x245c25780630427 0x107c1c54063809a) (w 0x14b64e88ad08717 0x17242b682451009 0x131c26b84dd0b1e 0x11dc27d86a50a5a)) (q (w 0x152c0cc83510456 0x12bc1c58213093a 0x245c1c883c1083e 0x30c05e80c50a96) (w 0x1dd2026c04d00c6 0x1da43bb84af0352 0x3042031c77b0ee6 0x174c20d8a8b087a))) (q (q (w 0x1dc4394841f02de 0x215c325406380c6 0x90c3b487770782 0x1b4a109c77b0ee6) (w 0x107c20d8a8b12a6 0x604109877102f2 0x12bc3ba82430346 0x1da403180c30e16)) (q (w 0x152c48b8391009a 0x29a44d78a5a809b 0x90c3f6860e80c7 0x17441fb84310722) (w 0x140417a42138332 0x1b042248b830a32 0x185c30e88170c0a 0x8ac15a825d08b6)))) (q (q (q (w 0x18c10942b58332 0x84e24e84310332 0x90c13581a30be9 0xe4410984af0fbe) (w 0x29d430d83b08427 0x16f460b438b85ae 0x2e0c15b84498372 0x181431c89351436)) (q (w 0x18744628819102e 0x90c33c825b0c2e 0x166e11581990722 0x1f6c3e987990fae) (w 0x13448b85a50426 0x6e44a389688427 0x305c43982568bdf 0x8ac1c887ed0b7a))) (q (q (w 0x17d62f782430332 0x5a41b38c170575 0x24d438189f30372 0x16f410489050b82) (w 0x1fb41d580ed0302 0x1244121831904d6 0x2f406280b70722 0x1fd424e873f0862)) (q (w 0x16943ed8c1b06a2 0xc6628189e28413 0x31421880630be9 0x18e0cc849d017a) (w 0x16943eb849d0be9 0xb5434b834886a3 0x6042de831b182e 0x60624e80bd018a))))) (q (q (q (q (w 0x3ec0de86231065 0x10d411585ef0302 0x1f5c1a88181886e 0x3142d2820900c6) (w 0x241437e4063817a 0x9ac39b86e301da 0x1f943e98c1d0862 0x245c10980b700c6)) (q (w 0x2612031c04d0b4a 0x2eac37781a90c5a 0x3ec07c83650a02 0xe4433c826b038e) (w 0x1dcc3bd87690eee 0x6a61e0877110ae 0x1b8c07689050de9 0x30c385826b0e52))) (q (q (w 0x1dc442b81a9016e 0x1342d280630ef6 0xab2026c9170782 0x128c38c40638afa) (w 0x132c10a41a989f6 0x19bc332804b0c5a 0x17442e2885112c6 0xa4c2c983ef075e)) (q (w 0x127421883910522 0x1b9c15b859f0ada 0x3ec07c83950c72 0x10c41c8824304d6) (w 0x12ec02641c7893a 0x82631388c0809b 0x235c373845b0b65 0x8ac27d88c111de)))) (q (q (q (w 0x145c1998a088427 0x6540ea42159692 0x7562e789e1090e 0x1e22156c05d023d) (w 0x1e3c1c884af0426 0x18fc15e43338862 0x10c411581670226 0x3b448286f68693)) (q (w 0x9ac39582d106a3 0xd2438684af0de6 0x1e3c3c58333016e 0x14a449642d18862) (w 0x16841b3c7430dde 0x1d9c2578789037e 0x10a42e9872a872b 0x12bc3798785072a))) (q (q (w 0x1343b3891705a2 0x1694199878485a3 0x1b8c1a8872a8667 0xd24386843104d6) (w 0x1e3c3c58333016e 0x1d9c16885a50f0a 0x1b4a026c917009a 0x18c2ca42d18682)) (q (w 0x163a031c2a50b26 0x301410a42d185a2 0x19bc33585cb0d82 0x10d403282158456) (w 0x88c60b4333886e 0xd463038c008693 0x2fba1aac3550e91 0x20c1a5439589fa)))))))))) (q (q (q (q (q (w 0x13c416f842706fe 0xaee0b482ba8757 0x23222dc2550c91 0xa4414c82930632) (w 0xfbc1fb83f1056a 0x8ac1c881990ba2 0x1f9c2a881c6811b 0x1ebc3fc8491011a)) (q (w 0x114c2d787ff0456 0x23410987f0811b 0x2363ff83910862 0x1df43fc87af0b35) (w 0x1343c889170ffe 0xad625287e6838f 0x239a251c04d038e 0x239447f44cb906e))) (q (q (w 0x15fc1c883328b37 0xa2c17682148667 0x199440b8837078a 0x6ec0ec421589f6) (w 0xc4c35880590b8e 0xf1428b82eb09d6 0xd8c303891b0d82 0x23bc37786e90dd6)) (q (w 0xebc16983371182 0xa4c19982150762 0x8ac2bf83910532 0x30ac1e241d989f6) (w 0xcdc5bd8817106e 0xccc10a83b1075e 0x13ec115857f0722 0x128c3f881c703b2)))) (q (q (q (w 0x1df43d787f9011a 0x245c02687ff0f22 0x1b8c07683dc811b 0x1d040b5827f04d6) (w 0x10c40618721016e 0x1e4448b87ff011a 0x6042fa41c7809a 0x2f406287af0ff2)) (q (w 0x245c3ff877d056a 0x6060268791011a 0x1e4413f8c0f155d 0x10a45798b4883b3) (w 0x17fc30388db0d8a 0xa64149845b0b92 0x1fc40ec84fb0456 0x1f7420f81790302))) (q (q (w 0x31405e8721038e 0x1fe404680b70186 0x1ffc11587910f5e 0x236026877d122e) (w 0x606121887304b1 0x1a020e3c55f10f1 0x5bc36841d98b4e 0x5f60be871c842b)) (q (w 0x142a15ac2c70f45 0x154403142c78a9a 0xcce2ad893280c7 0x7aa17ac2c505e9) (w 0xb1436341eb898e 0xe562648394858b 0x237216cc19905b1 0xb0c5ae43dd82da))))) (q (w 0x116e15a896c8587 0x128e2aa82a9115d 0x164c10184bf09e9 0x14ec1da83450916) (w 0x26fc29c84170b1e 0x101c5a50a96 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1116985623434682453),(3,767548818697252895871090081796),(7,119860593524869),(8,557135889458790364289495687303),(10,119860593524871),(12,119860593524883),(13,657604719426961424),(21,8412530502476195242009),(22,8117414157133347471493),(23,990909029970133125),(26,604186074244249544311061151885),(29,7342691439533838475398),(38,9335173996571569872981),(42,1108007568553951367),(49,9445872502353861918882),(50,56494705102122083274512523221138948116),(55,1116972981131706408),(56,720660063086321797),(57,959381083127947397),(61,761166616981053492),(70,1139509673046237269),(74,67103500276667713221460115),(75,1585329197751713809),(83,69288524561551898551211666176337264660),(90,7932901679850289528979),(99,1918569481602930360324),(101,25389877416323669033009156),(107,7859128219301800099880),(126,175928370339857),(135,117658348609669),(137,1062184593820167800035664404501),(147,940942028867029695485570678852),(159,1126021967399051411),(160,1103503969262198971),(161,37887561966790434683153743409923268756),(164,563003285909987388),(168,140754468692149),(170,1008890439170834528),(173,8191138083033805144206),(174,16644841633),(178,10330613552982870097937),(190,1013431976714248337),(191,37783101291041914310328352),(192,32988905996308),(193,125908511531156),(194,32702493097930433511802690385413236061495611768898),(195,218259904036963),(197,126455112851590),(199,124804368744580),(202,17614319630945720442027993338986151940),(208,216190375977730056),(209,463918595878305799),(210,1612356294147891270),(212,9187509956592492470296),(217,810742502202318980),(218,1026915284316102788),(224,10920936384940078211079),(227,1139547610023649464),(229,131957436235982),(231,1950091627557437481),(232,1139511872942538905),(234,147290537162665725763399270758581149220324151538345240312412422162),(236,139104395993241),(240,1274554979637575684),(241,1769972931565568044),(244,1564830),(245,279807395833728110513388732462),(246,9003074083391570214949),(247,102266259734690),(248,13577312605488510509093),(249,1711543788650840109),(251,57128128270896396512624776),(256,13577312605487772336145),(257,1139547610023633080),(260,170981642264670),(265,279805582297442754227824042004),(266,1013428127954239647),(267,127008694296791),(286,131953274978448),(287,123160269340830),(297,15348082927575582801927),(304,846777897163456660),(309,53332153114646),(314,53332153114649),(324,15385134029617613914138),(325,210014103625815),(326,1135011022027194523),(327,1842008532686258180),(338,139100905914530),(341,13134545706772720951337),(342,10330361346455935041543),(343,563012082740985904),(344,1121513419298078868),(345,563012083211083824),(346,32039670540121858879045636),(349,3579091732649117876241),(352,9335151479123860553876),(353,8276134276314861123608352003760176),(354,262474421489161483201370275844),(355,9445854479156642119833),(356,138554573168781),(357,887298196832829572),(358,896305396087570564),(359,950348591616016516),(360,633901773896676373164203933905),(364,886454532439467931273647169540),(365,9445872512795128102936),(368,1013422629388877957),(377,1468220762757849127),(378,32040297760945562395926534),(385,1035945575865442438),(387,24092393494),(396,279808000481105357465559973932),(397,15053020595190753755202),(399,923326993851793540),(401,932334193106534532),(402,67101913924231918769062030),(403,68725785681942),(404,986377388634980484),(405,119860593524899),(409,66498779337645340180627590),(410,13209309965288424726560),(414,1153060607123661005),(417,1153060606586691772),(419,1080994217999442092),(420,14905478176593420918833),(423,209465354625127),(424,1950085029682126853),(425,108211847827261846859669536),(426,77380587521234897386250262),(435,1724939137335410726),(446,136355616866513),(453,250089580634795849811732103173),(457,11363649242107861958661),(458,279808000370424893023302664236),(461,1535760461839237140),(469,139103590523025),(475,120960574849172),(478,1022438075987951764),(479,1130537661654278292),(489,122060220711062),(492,123709488226454),(493,74357129229057803179778183),(494,74961518230272938674913425),(496,9150670551779823460556),(497,126035128804232467466305562),(499,74357940935342691024781490),(501,554661822473859659052858130574),(513,119688268305299409180672066),(514,307041169708493863709275947074),(525,1153060607928934560),(548,2150098844510337023798629854396420),(549,126044094007425630628061232),(550,1008928925903593630),(551,1108003719121903763),(552,3023169),(557,462804790350093481308189430282135533568004),(560,13614134027244725207072),(569,1153054010859307168),(572,756685010740740136),(573,15436906723),(575,270233571506159624),(577,122603935817753),(579,13134536697925339521029),(589,1544796801507835942),(590,67),(593,139100570427539),(604,1139546507760279705),(610,614087781132905173920030982280),(613,27716730931),(615,4612235519711112560688),(616,131957436235950),(617,463897152649953288),(618,262463237744553761984097738756),(627,33853944789819434383802372),(628,3800484189479333339156),(633,51682885672985),(634,1080994217999302828),(635,1135039063399170220),(644,13503521126143398363182),(646,77380587570812985120686244),(649,37783433377450893639041044),(662,34156213174254881670037540),(665,1585320401457225760),(671,37783101318059662709923844),(686,11363649245956354228265),(689,1387177408666705956),(690,68725785681945),(691,1720442134777831503),(700,1932095923027591238),(708,1711436585126035516),(709,1711436585126035509),(714,1153060608667254972),(716,11363577188362718978073),(717,11843233066675410829332),(721,56630687973455),(728,1751936540138848260),(730,1769950938648330244),(731,1787965337157812228),(732,4612100396326377136148),(733,124824616366432827151122451),(734,1823994134176776196),(735,7748447747163028619411),(736,123314344747336099095494722),(737,15385147558008749203476),(738,3579082729299831734292),(740,2150190453584585897409895756611588),(741,3547445),(742,227052506890262),(745,1153060607929073823),(746,1139547610023706783),(747,14352044320389790793794),(748,14499618272979467206722),(750,11363649242107862130708),(751,119989023840511190087385094),(754,3449113),(756,3514649),(757,3547417),(758,3219739),(759,508962286787223593),(761,14794766178158820032578),(763,15385147562959034818613),(764,9150670527586607530080),(765,27716444198),(766,2292174759634533792800906903306281),(769,12544240884268098854917),(770,3481897),(771,3547433),(772,14942340130748496445506),(773,1026900988382969956),(774,1783483730447679532),(776,1842030525603495980),(780,34155954870289456265691158),(784,1787965337627713540),(787,3137847),(790,3547447),(791,15200626083974212878353),(792,37480611392548597437677612),(793,3350845),(794,36876406926329292692013126),(800,3547457),(801,1153045214430232721),(802,30528992813381748808515604),(803,3252551),(807,3318109),(809,80273342496875),(810,954843394345042004),(811,14610298737421724516418),(812,1134987379439861884),(813,1080944183911415920),(814,963850593599782998),(815,563012082741321769),(819,12581165902558564524052),(820,1531274456545517588),(822,563000536660877337),(826,136354543149262),(827,175929444007953),(830,1035908187637710950),(831,1612345298024710185),(833,981897982155882520),(834,12950091770787864870978),(835,455616644549184175261265068072),(838,1585320401323024416),(840,3514721),(841,810728206269186100),(843,15385039458423552778281),(846,59156893428488453847937601113900220436),(847,563012082741321798),(848,3481957),(850,33249260523574189116170278),(852,3449191),(853,3481959),(857,170431214927919),(858,621519652608819464237596442765),(859,3006791),(863,4612194981816907989030),(864,3481969),(865,136354073264332),(868,11843372695856515293204),(869,563012082606710825),(870,136349710737540),(871,1153045214430232671),(873,633901773896676373164203933900),(875,125908847075461),(876,77380587588826834210037908),(881,62128917299217),(882,1612459098283761702),(889,1080990366486618164),(892,7859263343234412232836),(896,14020088513050138288205),(903,66498779207020608142491780),(910,1013431976714305681),(914,1711436586065690677),(918,15237474528977861886031),(919,86871217586308),(926,2292174757820739162940200808988716),(932,51682885672982),(934,1391671665264181284),(941,2150098843603384418182525842767876),(942,1153058408234393753),(944,20871856238),(949,1153045214564835488),(956,8276094665860639745236720700375072),(960,15089828501747556081668),(966,1711436585125765173),(970,9002857885867424759941),(971,1747442840008957956),(973,9150553446643297149060),(975,1391626030229389320),(978,18777495616067495222851165422361100332),(979,1080994217999302821),(980,1720443784716410974),(982,15384967400829514850324),(984,136349240836228),(985,1612350795918647337),(990,851279296895164548),(997,1441220606745288729),(1004,307041169819187842248950251586),(1009,136349710696585),(1014,3468379744108309454855),(1021,14094924823110485860422),(1022,9445746397716004733073),(1027,1139548160517644476),(1028,2892057),(1029,25636610142),(1030,1540282755446382614),(1031,1720563080452825110),(1032,3416421),(1033,34156213174253781957345348),(1034,1387155418501259289),(1035,3383639),(1036,3383607),(1037,1153045213557817503),(1038,382835107532316694),(1039,3416445),(1040,37783433305411993916112928),(1041,1261055726567235604),(1042,210014909112423),(1043,544759511306622051278283489413),(1044,2810137),(1045,27716730902),(1046,563003285909987381),(1047,1540282755446104086),(1048,77380587539285588705976468),(1049,20804182038),(1050,12544348973408069525524),(1051,3383679),(1052,3137917),(1053,954847243776589908),(1054,1098995421160833157),(1055,117112082702469),(1056,13614260143428863828028),(1057,37783433377478385121067088),(1058,990909025943101573),(1059,16443154556),(1060,9445872512251077689564),(1061,1612349146651205702),(1062,990909030104211609),(1063,9445746393866908729503),(1065,3121473),(1066,1441184868859117585),(1067,963862685744357416),(1068,4612194984565821636688),(1069,495449291633590304),(1070,101715093651496),(1071,67076518019104),(1072,1391681012522254396),(1073,31133455808773400576704537),(1074,169881459138601),(1075,3416405),(1076,29319919527918515347783700),(1078,3137845),(1079,1445708812874547232),(1080,2292187139941215097370564656316460),(1081,20737130544),(1082,127008023134358),(1083,210015110414430),(1084,1139547611433017528),(1085,3449173),(1086,463926292661051433),(1087,9076811512392851906713),(1088,14094852763866106617878),(1089,1099002018432434381),(1090,25636610158),(1091,122060220391559),(1092,23018831904),(1093,210027525554198),(1094,2629943),(1095,27491012231200),(1096,1445688469291827220),(1097,1112492474403037332),(1098,120960574922900),(1099,262472003526792244406432153644),(1100,15089819494548301324294),(1102,1153054010859290784),(1103,7637672702180257267848),(1104,1724940787072729168),(1105,3023207),(1106,1116976830227316788),(1107,175929444540433),(1108,16980549716),(1109,262470492037476332793191841836),(1110,716156463324733575),(1112,9002970478057333629075),(1113,968383332164452484),(1114,1108020212937572502),(1115,1121517267924459668),(1116,4612194984565821653040),(1117,1153060609606779061),(1118,92369782513704),(1119,1535760461839106067),(1120,210014305050718),(1121,1139531666433941652),(1122,3416373),(1123,1153060607593439420),(1124,1153060609002676412),(1125,12617996332616565071891),(1126,15939599230480971186214),(1127,1116980129165262980),(1128,30528992889958886600376340),(1129,1108003719927292039),(1130,3137857),(1131,60479448154144),(1132,3514709),(1133,1860048775423967270),(1135,1013394038865428616),(1136,1013428126947205270),(1137,3383655),(1139,25636356147),(1140,1139534415481462938),(1141,1013432526134640680),(1142,25636380763),(1144,828761847977156741),(1145,1139548161390158005),(1146,118207768879236),(1147,84122774044758),(1148,32988704587808),(1149,4612235513113841639501),(1150,27917778976),(1151,270245118056071188),(1152,32988905865236),(1153,14295867540),(1154,716156463458975889),(1155,208915598639164),(1156,563017030879133756),(1157,3121463),(1158,563006584780136489),(1159,1612356293946564646),(1160,2531625),(1161,101165808427141),(1162,2629929),(1164,1387154318989631508),(1165,3449175),(1166,3137879),(1167,14094924823110016024614),(1168,67076517937190),(1169,123314603042287727034376258),(1170,37783433354950489835978772),(1171,169328817643556),(1173,940942028867029695485570416676),(1175,139102919516319),(1176,9224371956933029675167),(1178,20804182054),(1179,1724931989905834064),(1180,3514711),(1181,1139544861982810300),(1182,1873559574775955504),(1183,1711436585461653596),(1184,16174612520),(1185,436900847075950624),(1186,563003285439946777),(1188,563017030878855200),(1189,4612235516959112167456),(1190,3468379744108309430294),(1191,1711436586065731629),(1192,508966138031079441),(1194,175928370397209),(1195,1715922041267961924),(1196,309514329408786528776199782420),(1197,103915996954786),(1198,15385147558010427047996),(1200,34156139337732942207516704),(1202,77380587498732848476881044),(1204,10920981453922841731110),(1205,3800484180132679155720),(1207,11363577184513824161817),(1208,27716730918),(1209,18857984032),(1210,6198822165229935296552),(1212,76473782561672966145056988),(1213,1540284404713824326),(1214,3210102802481169088534),(1215,27808430166941764950343700),(1216,68725651243040),(1217,1261055726567235592),(1219,1445673074249875476),(1220,170427859386390),(1221,1098995421160382485),(1222,1540278906014556182),(1223,10330415389651463372805),(1224,8117414157133750108307),(1225,1711436584052031539),(1226,7748434239112925577363),(1227,136903425654868),(1228,139102651064473),(1230,828749752879464593),(1231,14020088513050473963612),(1232,14647106643978392584196),(1233,1108007568553975958),(1234,1117016417277452494),(1236,1400652473018236948),(1237,8302025743298779676831),(1238,120960574455877),(1239,3137893),(1240,21476155452),(1241,344406301646204036991230573809203959464081),(1242,13577312605488041033805),(1243,1612349146651058246),(1244,15237506057473788264470),(1245,1720442135448969310),(1246,1616859344019447902),(1248,9076811512392852299974),(1249,1108009218089869510),(1250,140754468642997),(1251,1130538760830238870),(1252,33551491928950896100589612),(1253,1711436585126027349),(1254,24093081710),(1255,73751264213560904599675013),(1257,1612350795918647366),(1258,549499634591768614),(1259,7859141721854412128389),(1260,1153045213625295008),(1261,1153045214363574432),(1262,14020088513050473963580),(1263,17614319690372888063741565640026431525),(1266,8296352310013454361379438493581316),(1267,1080990368634101844),(1268,1612349146651205673),(1269,1013430327111630998),(1270,2535563671855448907461402672087084),(1271,9150521906050125414545),(1272,4612194978517433884692),(1273,131951059410985),(1274,8117414159882596286597),(1275,8781650092015765151889),(1276,28992028766),(1277,1720443784515035223),(1278,9002970490149545255045),(1279,1441214007192395808),(1280,125355601207437),(1281,202317723689008),(1282,3023129),(1283,118209647992979),(1285,1098995421161226421),(1287,936857587298787463),(1288,1914091971422060592),(1289,563003286044246048),(1290,53332421550112),(1291,1585320401255964704),(1293,20804460563),(1294,20803952659),(1295,1720550987703746607),(1296,1098999269653364917),(1297,139102516822197),(1298,29319919527919614859411478),(1299,139102516822221),(1300,990909030104211589),(1301,1117015317564457119),(1302,13208985767694482415717),(1303,20804755494),(1304,1396143375027191815),(1305,936845490254913669),(1307,12987016787981436035104),(1308,84626615338611193600483348),(1309,13134644792563942072388),(1310,12987070831176964505632),(1311,1711436585461653564),(1312,18858082336),(1313,968387732626989206),(1314,208915598639163),(1315,74960337607122626161082516),(1316,1117010915759415428),(1317,6896281739058667973788143892611076),(1318,112713230590085),(1319,3129451),(1320,170430141087763),(1321,53332152811545),(1322,127008492937429),(1323,107606942186589563183054925),(1324,20804231206),(1326,6789217058628868120709),(1327,10330559509787811454981),(1328,1540298698834763798),(1329,1603340847884836932),(1331,12987016787981905371153),(1333,25636356155),(1334,123709890871443),(1335,114861087508179586625601596),(1336,73751743860435318383739014),(1337,7932928713543084351635),(1338,10920927381589449711621),(1339,127008023158934),(1340,1391629878721429524),(1341,118207567093831),(1342,25636487227),(1343,8043748802220791185540),(1344,2271899778577775274351287710793772),(1345,139104865722574),(1346,1819512527466668073),(1347,981902380337037398),(1348,3800484181232660586504),(1349,1153045214430617760),(1350,3210030734989714432004),(1351,76473561164703735578198178),(1352,7785255666367503343748),(1353,7674638256168252850309),(1356,2941239),(1357,24092491814),(1358,14942340134597927993410),(1359,14610298741271156064322),(1360,6789122482486937452679),(1361,20871757918),(1363,12987070831177568526368),(1364,1098981675520925859),(1365,9261364504478491115668),(1366,1080983771162443888),(1367,32988905996310),(1368,9335178535360133865660),(1369,8276134276315008738097187422486576),(1370,118211795656837),(1371,1108003719927685279),(1372,210014909112367),(1373,125908847075538),(1374,828750302635262087),(1375,9002970490152766840979),(1376,604183654732200676539210301572),(1377,756688860038086696),(1378,1108003720128938134),(1379,815243901531111464),(1381,1098999269787607236),(1382,9445872506202488479932),(1384,1603340847884836900),(1385,4612122917624860639254),(1386,1540278906820018201),(1387,169328817643540),(1388,1098999269653364869),(1389,1121517267790217349),(1390,1400676115538296870),(1391,1878051627853299780),(1392,1261061223655587860),(1393,188572754436118),(1395,68727060586549),(1397,1153054010859307228),(1398,14765695109),(1399,1013431976714698897),(1402,1013431976714690720),(1403,1013430876867518624),(1404,720660063086346373),(1405,125908377288852),(1406,1085491220020125855),(1408,2924853),(1409,1108003719927685270),(1410,1121518367436087446),(1411,9187325324955051303060),(1412,36875853429412795251048468),(1413,237502900961340),(1414,68725651185696),(1415,32988704538646),(1416,175924612169745),(1417,210015110307927),(1418,828750302635278471),(1419,1080994217999245484),(1420,999917328669024391),(1421,1121518367436087431),(1422,1153045214564941983),(1423,139102651064525),(1424,118211392823431),(1425,720660063086346375),(1426,138003609215111),(1427,123709487833223),(1428,8892344075504718553248),(1429,1013431976714674336),(1431,125908847075476),(1432,1031445275242569881),(1433,1153045214430625945),(1434,1098999269652856979),(1435,1013422626436186257),(1436,125908376780947),(1437,8302025739450421870751),(1438,1878034033519509524),(1439,1013431976714698905),(1440,8117490733720645353617),(1441,1013431975909367967),(1442,170430141210649),(1443,9224385468831423414426),(1445,127008022667411),(1446,1121517267924459673),(1448,125908847091925),(1449,1108007568822427798),(1450,125908376821907),(1451,1139534415078768836),(1453,72544293960510362747142292),(1456,12618969113984703447062),(1457,981901280825409620),(1458,15053034108739421585474),(1460,633901773527669423098173849748),(1461,123706333732904),(1462,136349710721158),(1463,15385147560759206117436),(1464,123709689569415),(1466,15385147558008279416877),(1467,1468229559052197894),(1468,1720563080654151702),(1471,9002961468658854166676),(1472,1031445275242807444),(1474,131957302001805),(1475,6308091860250353609142682482032660),(1476,9261364524271848161428),(1477,120960573808661),(1478,761196308224721044),(1479,126041880375618785197236244),(1481,170427859460137),(1483,123706870472837),(1486,25568968752),(1487,1013429776952729733),(1489,12876304794493026664514),(1490,262463237744553761983627837444),(1491,3136216737648679845913),(1492,508963389520461862),(1494,210014103674967),(1495,1008926177124515936),(1500,1918569482702643314692),(1501,119687567288493311217205314),(1502,120960574496901),(1503,828750302635278483),(1504,1711436586065633325),(1505,3763487110841554223108),(1506,170431214952489),(1508,210015110439015),(1510,563012082741321776),(1511,9002839869819446395033),(1512,163284389371945),(1513,10920688686960572833809),(1514,32040223973969267557703684),(1515,247614304797877565876598923268),(1516,1540282755446358035),(1517,6896247072506069346554818867683349),(1518,549495785898303513),(1519,60150036960040899428024454),(1520,1139534415213011140),(1521,1842030525804879918),(1522,4612149935922680864816),(1523,2150190453584401461496005454520324),(1524,945862663575195233759448121438),(1525,21476384816),(1526,1657386792527724585),(1528,1711436585125773371),(1529,3689691126247949647876),(1530,563012082741035061),(1531,1333127614860410888),(1532,197370726719591),(1533,1387164214124453908),(1534,208915598770235),(1535,2150175606465360032561454028734468),(1536,1333091880732368901),(1539,175925417607213),(1541,210014304976943),(1542,1035947774888738918),(1544,981897982156013608),(1546,114859316620739711664037924),(1547,1819512527668027438),(1548,8264952076524132671509),(1551,9150598493086273863839),(1553,10805780496),(1554,13134644792563807584292),(1555,13577312601638340788271),(1556,15385048483766427336781),(1558,11363685274753373192237),(1561,68010305529033449633153048),(1562,1544796801508032550),(1564,1116980129031184516)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2692197,get4 s2692197 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2692197 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb0a04ac0cd0129 0x29440ea42c39406 0x205c47185fb0d42 0x1994335862d0c0e) (w 0x75623b81bf0cde 0x94c50d8bc315a9 0x1f62129c62d102e 0x24e41d7880d07be)) (q (w 0x189431588671852 0x1f4c0df82730b46 0x9ac1c887d50fae 0xd5439c448b81ee) (w 0x20340b086ce86ab 0x18ac2f489391046 0x107c1aa81bf04e6 0x15fc24585a501ee))) (q (q (w 0x6fc5c3827286ab 0x12bc25d83548917 0x17f438a4355893a 0x1c6438d87170e3e) (w 0x75421a806489d7 0x8ac2298ba90b46 0x1c5c38f84eb037e 0x142e1c887190e36)) (q (w 0x1dc036816b0e5d 0x18922d1c12d0256 0x1f5c21a8437014e 0x3b4135874904de) (w 0x21e458382410b46 0x9e406d84a30972 0xe442bf82a90a16 0x13ec1b388c0814f)))) (q (q (q (w 0x3b44ce86fe8483 0x10c413586e304f2 0x1f5438c87ef0e72 0x12fc25d80a686cf) (w 0x1341aa849d095e 0x1dc421485d4814f 0x1ca407b826b0e92 0x152c25c856a86ab)) (q (w 0x267437a44b984f2 0x10c413586e301da 0x1ca425c85a50ee2 0x1c2c13c84bf0ef6) (w 0x29e02680a706aa 0x121c46881b90329 0x1494290857704da 0x29e26180a6832b))) (q (q (w 0xd563c484a90f1d 0x174c545841b1865 0xb62243c41f02de 0x1262254c8e30c0a) (w 0x10f460f44b9858a 0x1fe4001808c8a17 0xc3be4577814e 0x140427d8bc28b67)) (q (w 0x29c27987208b8f 0x15fc2fc87fe89e7 0x3dc13587410aee 0x94a2e7c0a70e42) (w 0x19bc332886703aa 0xe44115838b00ca 0x1fe42bf85cf0b66 0x1c8407b826b0f5e))))) (q (q (q (q (w 0x29c2798435086e 0x129424587f080cb 0x1f9c3d787f90efa 0x29c39080f700ca) (w 0x19605387f90006 0x21c1a6801d17fd 0x13bc27683dd0d86 0x25942a185970a3a)) (q (w 0x534500813d04d2 0x1ebc3fc83ef02a6 0x1422043c2a90aaa 0x8342498b770d6e) (w 0x168422e826d06ae 0x18b441b868b11ce 0xebc337866510ce 0x36c0b580870b8a))) (q (q (w 0x9ac07c80fb0e82 0x1942bb83910862 0x21e05387ff08fa 0x19404381d90fb9) (w 0x1ffc26080a70ffe 0x6542cf4087814e 0xb5c31688370d42 0x2f0c33786650cd6)) (q (w 0x2a0c2e283af069a 0x36c1548b6907de 0x84c07c80fb02d6 0x1f742d7843104d6) (w 0x15dc3d787f90722 0x1d04287847d00ca 0x5320cac0a7010e 0xaa40168b23119e)))) (q (q (q (w 0xb60b980db083e 0x1d04032857701da 0x756053877d032a 0x1ecc22581bd05e9) (w 0x238c36082730792 0x18e431e8819102e 0x10d421b83910c6e 0xdc400741d98e92)) (q (w 0x11b461c893b06f6 0x36c20f802d16b6 0xadc14881730aaa 0x7543a4842903b2) (w 0x1df41158741032a 0x11f403285770ff2 0xc05380870a1e 0x1f9a043c0a70ff2))) (q (q (w 0x29c0438195896e 0x84c25287f083ab 0x7543ff84310722 0x21c3f384bd0efa) (w 0x3a043c0a70fba 0x55c09e808515ea 0xb40a9814d1872 0x5cc06d841f0552)) (q (w 0x1943a08087005b 0x1782032c0a70aee 0x166c15c40858b9a 0x218c294897c810f) (w 0xd4406340a781ee 0x9440d485a10dde 0x294218871f0456 0x13aa063c26b01f6)))))) (q (q (q (q (q (w 0x1c2c25f80c7095e 0x1eca063c49d04ea 0x1f520abc1bf060e 0x1f6c3e98157095e) (w 0x6820d4c0f70ee2 0x6a20eac06102c6 0x31c38a84bf0976 0x134a063c065009a)) (q (w 0x16403c816113e6 0x3b41b3812d0256 0x6a613c811104d6 0x1ca437a81710255) (w 0x1dec13586e301da 0x9e405b84310352 0x134a0d4c4bf095e 0x4b4095805902c2))) (q (q (w 0x83625d87d283b3 0x8ac0ec80ed02ae 0x6a43b887d50fb6 0x13413c84bf095e) (w 0x31e0638065016e 0x9020abc2a91365 0x29ac31841a9837e 0x255415c821f044a)) (q (w 0x44c31f86ed02ce 0x1942bf87210186 0x44e218877d0ff2 0x25ac0ecc4ab0fe1) (w 0x2ee416b819b003e 0x23412881110efa 0x10c43a480fb00ca 0x31c3ee81130fce)))) (q (q (q (w 0xfbc56f86008337 0x2ee40ab82d71802 0x8ac371870502e2 0xe443f3819b0ffe) (w 0x9440888065016e 0x10c43a480fb0aaa 0x1df4089808d0e82 0x233a0abc0c70fba)) (q (w 0x83c1f5815900ae 0x27c040823b0422 0x1b0c04783750132 0x1c140b580790756) (w 0x1ffc2d786e302a2 0x55c5dc801d096e 0x1d2407680fb0e82 0x44c088808d04a2))) (q (q (w 0xf0406387dd0862 0x21bc45340c780ca 0x227a089c16906d6 0x7fc0a14157811e) (w 0x5442ca89650afa 0x107c47982a90287 0x31c03280b70b4a 0x5bc238404d809a)) (q (w 0x13625d804c82a3 0xaa420f81431175 0x54c35a8ab08287 0xaa420f855516b6) (w 0x2dc0ae81430b4e 0x23402680c700ca 0x566192815a8287 0x56e0b7850b08e1))))) (q (q (q (q (w 0x22ec2a1828304c9 0x30c20f87910552 0x31c03280b70e42 0x5760a18551009a) (w 0x134063845305b5 0x1343a0815d0222 0xf7400886c282bb 0x3dc0ea87050756)) (q (w 0x4ec3d881ef16e2 0x5bc0a6813d0272 0xaa420f822b0ec6 0x291c0d681b10e82) (w 0x19405b87210552 0x169c3ff877d0286 0x23402680c702ba 0x31c01687408023))) (q (q (w 0x46008808d009a 0x1aca016c90f1049 0x42026c5071546 0x88c30840658986) (w 0xc008408d844e 0x2cea001c0650ff2 0x204434e401186e2 0x96a032c199118a)) (q (w 0x31e12380f114f2 0x2e3a0a1c3a11329 0x1b4a0aec93d118a 0xde4236419b8af6) (w 0xe601c83b6835b 0x83e15c83490579 0x1fe03f80e702a5 0x84620784210d85)))) (q (q (q (w 0x54c2cb80371711 0x105c0b780e716b6 0x289c2a089788427 0x16f4107424189da) (w 0x9d6122825884a7 0x13d216dc62d1689 0x7bc547813b1682 0x2642183c2370466)) (q (w 0x7243d8832581aa 0x644109830703be 0x1d0412c825b0522 0x129c3b182810e0a) (w 0x72620b84b1095a 0x3dc57084b10fb9 0x22a40e487c083bf 0x189446281df095e))) (q (q (w 0x16412180031066 0x46c0b18161023a 0x206441941c981ee 0x72607b81c90bc2) (w 0x1e420efc62d13f1 0x1f9a0e4c1c90962 0x189446284a50bba 0x3dc419877d0486)) (q (w 0x1e12109c1c9095e 0xd54101822b14a6 0x1e0c3c8849104fa 0x72410987670006) (w 0xa6411381808393 0x12bc0e487208303 0x84e1d083b48393 0xcac00a80190595))))))) (q (q (q (q (q (q (w 0x94a140c2e905ce 0x2e405f811700ba 0x94e07a82ac822f 0x10942bd839f1261) (w 0x74c0de8448855b 0x181431b8255022e 0x8ac3148819155e 0x1fe43ff877d1066)) (q (w 0x2fc24e80f70966 0x3dc5bc41178172 0x15ec1f0815a837b 0xa442c988c90e82) (w 0x12843f3819904ae 0x1f742d384ad0efa 0x231449c86ef037a 0x20cc312862b0c5a))) (q (q (w 0x45c45487c1084a 0x1e4407b80030486 0x203a08bc4af0392 0x10c44198ae30c4e) (w 0x4fe09f8018837b 0x72601b80330131 0x74e21a8397078d 0x12742d885db0191)) (q (w 0xb9e08b87208193 0x322183c39917b1 0x12bc17340a5814a 0x8ac11786f485cf) (w 0x26604480988693 0x22721a8c0fb1461 0x9721aac5a7082e 0x15721abc6971716)))) (q (q (q (w 0x20bc12c436790e6 0x178c2f088c5102e 0x185c2ee438b8236 0x9c42938adc87bb) (w 0x29c295827192fa 0xf862a083b4814f 0x29a1f5cb0104b9 0x2d12053c1bf01ee)) (q (w 0x15045ab44499352 0x117620b88308897 0x112a238c32b059d 0x106c23a86d3061a) (w 0xaf2186c4170aa6 0xe84548421f843e 0x106e5de83b90252 0xedc08180ff0595))) (q (q (w 0x1094225cbbd0836 0x37420d447d81ba 0x8d40f7441b82d6 0x128618380c88917) (w 0xf862a983e10b25 0x1d1a253c1bf11b5 0x17c3c044b19552 0x13ae02f898e89a7)) (q (w 0x13b627e82ed1095 0xf141e3804b05e9 0x13ce06e83b685eb 0x129a284c545091d) (w 0x5ac23e44a78862 0x14762a9873f0ebe 0x11f22bbc4fb0515 0x3e44d0447d8aa6))))) (q (q (q (q (w 0x11f60b5847c81f3 0x166e05f80b9051d 0x9022d8c00f059d 0x1ca2120c4170aa6) (w 0x232a2d9c74508fa 0x5ec38e45c58732 0x3d417889b88b9b 0x1d5c23e87388b9f)) (q (w 0x176e1168bd28ba3 0x105c03280b70db1 0x165c3d382688beb 0x6c4174848e8bf3) (w 0x17ee07b81bc85d3 0x3dc5ee8ae314c1 0x3dc0d045fd8862 0x201c1a285f88343))) (q (q (w 0x288c1db85410a8e 0x154c21280e90552 0x181e1a184f48bf3 0xeba307c07713ad) (w 0x30c08d461b9232 0x6e60dc875a8c47 0x144e2b782430a25 0x18ae21e840908d9)) (q (w 0x27520d6c4430359 0x51401f44438386 0xc24166820503fe 0xf4402a84f5060a) (w 0x164c2ca852f0aa2 0xb42058c0b1028e 0x102c2bd83851576 0x12ec1684145873e)))) (q (q (q (w 0x5120ffc54b070a 0x102c58e41458aa6 0x14bc0a3859285a3 0xe8c47480b107aa) (w 0xe140ff87630f9e 0x11ac237857b0642 0x1cc2058c0030816 0xb44205846b028a)) (q (w 0x5d43fe40b18162 0x1d44001874e828b 0x5d617b83d0828f 0x5d20ffc74d0bb9) (w 0x10fc3b54175887e 0xc16220872e85a3 0x102e55684ab1819 0x13d6543800316c5))) (q (q (w 0x6419582cb17c1 0xe0c5cf8b63002a 0x18c629788488aa3 0x4ba324c43b0161) (w 0x21fc397464b91ea 0x174e22085d28ca3 0x163a331c539138d 0x163e3318631116a)) (q (w 0x18c621985010b41 0x30409080230765 0x1a2c43386950bd6 0xa7414a88968cd7) (w 0x4840218a4a8cdf 0x6a301c6030236 0x1e403b86f101fe 0x19c6098812b157a)))))) (q (q (q (q (q (w 0xebc02180230569 0x10e08d81210766 0xad616682cf07a1 0x133a33cc86d0b39) (w 0xda44da44cf8ade 0x1a5e14d82b68d03 0x215234cc22b055d 0x90c224469d82c6)) (q (w 0x80c0e381468893 0x6342a78bce828f 0x12ec3aa46a38312 0x1a8e13c86a28d63) (w 0x1d8a359c4bf0ec5 0x1bbc01646b58986 0x2f14314862d0d56 0x13ec35a8479037e))) (q (q (w 0x3400986a30d26 0x1d8c359875f002e 0x12bc3ab46a38e12 0x10e2351c7630d46) (w 0xfbc2c444398d0a 0x12061698481076e 0x1a342c41d1655 0x1e12180bd018a)) (q (w 0x1ace0958b8d04fd 0x12c22efc0bd0bbd 0x2162258c2910536 0xb043a346b589ae) (w 0x6240c680b70186 0x125c17984948583 0xb042aa874685e7 0x343d842c18186)))) (q (q (q (w 0x1d1235bc013002e 0x1af601586b98986 0x1af402f822b0341 0x1ae435b81670976) (w 0x136430541a18d6e 0x3400b87650976 0x75a363c6b70026 0x90c0df83931222)) (q (w 0x11e402f84af0cfa 0x12ec305819f0986 0x5c0d08693017e 0x67e35b8013001a) (w 0x90c30b84a90c39 0x1d942b789488343 0x25621c9c1670d8e 0x3a407b874f0722))) (q (q (w 0x153c13486bd016e 0xe4c148829b0e8e 0x6240c687650976 0x25520c4c1670d6e) (w 0x1ae20c6c26f111a 0x12a635b83938456 0x63450e82430195 0x2b8408f80450582)) (q (w 0x18ec40c85e504e6 0x59c3a589550c6e 0x12bc35b40cb8952 0x23b427d8ab2831b) (w 0x1b0414787590e96 0x18f407780f3106e 0x1d2c4aa80cb0c6e 0x63433e84a9033e))))) (q (q (q (q (w 0x4c00680170312 0x10641db40cb8d46 0x9dc32f84788313 0x3400b84af0cfa) (w 0x210428b418d8026 0xe4c26c84fb0ade 0x19f42a7818d0962 0x4c0068017095e)) (q (w 0x1d2c5fa418d8eca 0x3400b84af0cfa 0x1d940c686930026 0x1ac4009800d002e) (w 0x18042ed801a831b 0x1a4c2fa819902f6 0x3423c860b0d46 0x143c18680170026))) (q (q (w 0x1d4c0c685a50976 0x181c1f0401b8196 0x6a0cfc417159a 0x1b640cf825f0986) (w 0x51c0f3850f0976 0x32c3a9818d0b4a 0x19742e987268037 0x169400d874f0006)) (q (w 0x4c0c680cb0ea6 0xafa00dc017001a 0x1942065c22f02c6 0x6c3d84147873a) (w 0x6e0098017001a 0x19f20c6c55f07a1 0x23820cfc1b7093e 0x6343d841e7820a)))) (q (q (q (w 0xc1400d82cd059e 0xb3c16683d6831b 0x157c3d842c18036 0x59c34188f70582) (w 0xc8c194818d175e 0x6361e0801b063e 0x2c3a160c3f50b0d 0x67a186c2430536)) (q (w 0x235c4b888c109f2 0x20dc00d82cd031e 0xad20c7c2bd0c6e 0x6c115818f0852) (w 0x11e20c6c55f031a 0x6363d8818d0986 0x63e32b864705e5 0x18a431686ab1199))) (q (q (w 0x12ec365860a833f 0x63427a8659056b 0x6c194831f0646 0xad421286588727) (w 0xb2c1c9854d076a 0xad63d8801b059e 0xad423c84c30d85 0x6c18f83230652)) (q (w 0x19542ad8a0a856b 0xb3c165865300f6 0xc8c194818d150e 0xad4349801b063e) (w 0x6fc257867c80f7 0x12ec35f860a8727 0x12bc1c9867d0456 0x1ee3d8807b08f2)))))))) (q (q (q (q (q (q (q (w 0x13d436180e90561 0xb3c165807b0cb2 0xc7c1918329031a 0x1ee15a86930036) (w 0x1520c6c43f00a9 0x148c1e440558876 0x33c06f865c856b 0x26603480988653)) (q (w 0xe4e2c4885313fd 0x231440f89930ab9 0x12a60b48854893f 0x12c6462881f1829) (w 0x1b6227ac47706a5 0xfec232445d88ba 0x174e0df89888abb 0x2d4a01cc03d0071))) (q (q (w 0xe74158403d888a 0x108c208800e8563 0x158417f89c08bcb 0x17d623b86448ac3) (w 0x181e1d0855b157d 0x54a04ac16b0129 0x17d20a5c14b051a 0x10ec5a9428d8332)) (q (w 0xddc2d4846a8beb 0x182e222828086ef 0x62231dc4110771 0x1064236418981ba) (w 0xee401986f88ca3 0x10640c48abd0262 0xf5a019c0dd02f2 0xd6c1c641898202)))) (q (q (q (w 0x29fc17b800e871b 0xc8420e88268ca7 0x196606c8af88cab 0x27b232ec9cd13d1) (w 0x15d44dd465f8a02 0x193432385d9153e 0x28dc1a9818e8aeb 0x6fc517865c831f)) (q (w 0xd4e4f486af0c5a 0x6fc61a819f16c1 0x12ec1a98786833f 0x12bc3c484bf0de6) (w 0x1aa437246478ece 0x9240dc464d8c5a 0x1bbc32686e88cbb 0x15d4179464d8b3a))) (q (q (w 0x15d6471883705e7 0x1522341c4310ac9 0x2a405683d507d2 0xfa621183b4815b) (w 0x2d4a2a4c39d07a1 0x1522349c55f020a 0x20dc3fd45498abe 0x2412354c4fb11c6)) (q (w 0x1dc54846b1820a 0x63e50b818e8d6f 0x113209bc1370b75 0x190407e444d863a) (w 0x155c17182128b77 0xfa616e83e88427 0x211235cc0e113f9 0x228c28a46bd81c2))))) (q (q (q (q (w 0x1afe06e88de8a2b 0xfa62a6839d07d1 0x2c6c58280a90599 0xec1f646c78a92) (w 0x15341da403b876a 0x2b6c36388b68d9f 0x207c53746c7873a 0x36432a46d19022)) (q (w 0x19e2005c1790016 0xdfc04c46558ade 0xd601a834a8133 0xd2e0bd84190c85) (w 0xc5e20383170801 0x1d7a1d3c3a707cd 0x196a00dc01b096e 0x10842cb43e780f6))) (q (q (w 0x1dbc5fb87cc8803 0x1c440018712880f 0x1f0400187ce8c87 0x34407083228cb7) (w 0xe6e1cd83b08cf3 0x1b6620484150d85 0x1a4a372c55b1161 0x15641744693888a)) (q (w 0x1561d1805485d3 0x62222ec5a508b9 0x154c2004189874a 0x15665738bf48803) (w 0xb622a8c3790aa1 0x8a40ea42d98486 0x31e05c80c683ab 0x542003c49d000d)))) (q (q (q (w 0xf9a0a8c40d087a 0x3cc44c46f3801e 0x250a37bc121023e 0xeb40138a8d0536) (w 0x21a4512868b10ce 0x1be61fc8391154e 0x191204cc0830131 0x75c0d08023003e)) (q (w 0x90c0df8bd1124e 0x2cd200fc19908ee 0x30408e41a181aa 0x7cc0dc41d780be) (w 0x6e612582490a4a 0x107c23a89db0aa1 0x110439c455182f6 0xd8410c84d08dfb))) (q (q (w 0x1346085830102be 0x11bc606843d0e71 0x1fc42d2841f1516 0x2c41b88c0c8e13) (w 0x169419e870908d2 0x1f2400187b90fe2 0x11a60b78738867b 0x107c2d2833d08ea)) (q (w 0x1bf4237433d8fe2 0xcf42d2841f08d2 0x6e4139433d8fe2 0x15aa0dcc49d04de) (w 0x6fc4b4446984f2 0x130c3bf456b97a2 0x18b4375888a8dfb 0x1b1a384c6af0d56)))))) (q (q (q (q (q (w 0x58c33b470d8832 0xd4c25d87e88cef 0x12bc40087f309f6 0xd4a37ec6fd097e) (w 0x2fc16c471589f6 0x181431288c50bba 0x2bb238ec6290d56 0x1a1432947278832)) (q (w 0x4f609e8b468e57 0x10261cf84091575 0x67a3a1c6fd1005 0xc0a0cfc0f70862) (w 0x151c4e747478956 0x4e42df46b98d72 0x14c455545bf8742 0x1d2e29a8b7e8e93))) (q (q (w 0x4823a6c1071629 0x1572269c11b09a6 0x10bc215831b1246 0x374098455d8ef2) (w 0xa545ce8bf08e9f 0x175e2eb87968ea3 0x125a3aac1671479 0x193224bc4ff0376)) (q (w 0x263413744ff837e 0x122a3acc819102e 0x5bc4ec448b8472 0xbf403c8bde8eb7) (w 0x16ee2dd86ee8ebf 0x2c4a323c4c30c8d 0x14dc2cb45bb8b76 0x191e32387908a6f)))) (q (q (q (w 0x1c3a195c32b0ca5 0x63400a46b98d72 0x9c2eb405580aa 0x9261248288831b) (w 0xd644558ab91501 0x262144c80b0b3a 0x6944dd409982da 0x92e125865c834b)) (q (w 0xf9a2ebc06d1541 0x20f232ec5d701fe 0x15bc484470f81ce 0x90c38e8bc48ec7) (w 0x1d963108a9e8e3b 0x4f23b3cb2707cd 0x14f405a413d887a 0x42406a81391346))) (q (q (w 0x14bc55b85e4816b 0x2d41f3870f15da 0x128205ac39d110e 0x10f64938259004a) (w 0xf9a19cc33909cd 0x128632c812900da 0xf9a20ac4151129 0x139e4788a730e9a)) (q (w 0xb822f2c68d0c05 0xc7400480770e8e 0x1de21d8aea8013 0x1662170c5330809) (w 0x12c434545998526 0x1694324460388be 0x18e42928b3c8c93 0x8ac4ff868d9296))))) (q (q (q (q (w 0x1dae29287248e8f 0x83a3bcc98712a9 0x68403d4783953a 0xe0c23a407b95da) (w 0x1e1e14e86108f0b 0xd5a3b5c76b04b1 0x127a1abc199118a 0x191a24fc35707de)) (q (w 0x12c2e3402b8056 0x10c44bd89fb101a 0x171e0b587328097 0x1e26122829306cd) (w 0x28fa3c5c6cb0fa1 0x207c495478f8dba 0x1a723c8c4d91022 0x1bc43cbc0c31122))) (q (q (w 0x1f2c46a880a8f3b 0xc41a87428f47 0x90c0cc86448f4f 0x1c403382ce8c8b) (w 0x23c0fb42cf8252 0x1d2c1dc414b8296 0x49a0fbc54d04f2 0x49e26c8811103e)) (q (w 0xaea3d9c54d1595 0x9c02542bb845e 0x20dc43d8307075a 0xfe436a86db102e) (w 0x12e21889f10722 0x1a183c5df1775 0x24d412d80078092 0x90c31685cb1066)))) (q (q (q (w 0xc6614c831884b7 0x219c1358bdb1069 0x2c4c0a486e70536 0x5261fc8391093a) (w 0x90c137800704d9 0x9bc1258272800f 0x153c234424b893a 0x90c0e7426b8c8e)) (q (w 0x11a60828a42839f 0x12e1fc804b127d 0x1e4231dc39f0c75 0x207c26c86d10902) (w 0x1b4658386468903 0x191a36dc0dd0ed9 0xda44ef479181b6 0x7ac290851b090a))) (q (q (w 0x1b04476859f14d6 0x140c28088371022 0x18dc31c863d0992 0x8ac24e82bd11ae) (w 0x18b40eb81b88993 0x19ec31b86d50bc2 0xe4407b8ad50eb2 0x75e0eb824a8373)) (q (w 0xdec1b88b710b61 0x11c600784708b63 0x28a4075803916fd 0x1bce00a86f28073) (w 0x1bca3e8c6210495 0x1f6620e8a6d081a 0x1e12379c0190de5 0xe0c577478582f6))))))) (q (q (q (q (q (q (w 0xd661ac84388fc3 0xff416a8957133d 0x1fde4ad86468873 0x1bca238c01508e1) (w 0x23fa209c413084e 0x108437947fb8526 0x2ac1654421881e 0x2ae1da8ad907da)) (q (w 0xfb62b787611065 0x1bca3b0c0c30a25 0x202453347fd86f6 0xa6c289416582ca) (w 0xa7c61685848a27 0x9de13b86468b0b 0x1ea4402c839147d 0x1cdc22087c69013))) (q (q (w 0x146c1988394901f 0x289c36943958a2e 0x8261048b448a2f 0x2c21a7c34f127d) (w 0x10640d040b18b4a 0xe9408483d48da7 0xe9614d87608213 0x15d23b0c5590f7d)) (q (w 0x267c42186d506d2 0x15bc23b84fb09b2 0x207c4f6893e8aeb 0x115428a82f2904b) (w 0x1ea42b3857507f6 0x13ec26c856f08ee 0x13439e885a8a2b 0x674296404d89f6)))) (q (q (q (w 0xbca0cec22709ba 0x20dc36086310d02 0x13ec30b861d11c6 0x1bbc53e42f388ee) (w 0x177c003860d0c5a 0x159e20e8784800f 0x30422bac42515d9 0x11d4237837b0876)) (q (w 0xec1dc45df85a2 0xee2bd840f0aa6 0x66a2bdc1050e51 0x24dc3d4419b8642) (w 0x1cf625d87728643 0x24fa163c2c70c8d 0x63a28ac5151072 0x17842f588e30d2a))) (q (q (w 0x103c0cd478589f6 0x103e06e89028337 0x11a23cac7950c8d 0x2c9c39447a985ee) (w 0x20be2228728904f 0x7c626e81f10909 0x1fe03f832508f1 0x12bc28885cf0ee9)) (q (w 0xf2c22a877d0b06 0x178440f8817056a 0x49c3b942b58bc6 0x1db40c686a715f6) (w 0xe3c29383910932 0xda41e589e508aa 0x1da43bb89230f02 0x114002849b016e))))) (q (q (q (q (w 0x1e0402382b50236 0x59c3b487771246 0x1dd4257877c800b 0xad408f8005008b) (w 0xd940b382f115a6 0x602280f50002 0x191a002c1e70e51 0x3a614d804781d2)) (q (w 0x16ac27d84af0ee9 0x10fc1bb40f58ef6 0x1da428a873c831b 0xf0425787750eee) (w 0x12fc3b683f90ef6 0xc961f482b58efe 0x1f2a1bbc0471205 0x208c1e5c5e90c7e))) (q (q (w 0xfa60b38903016e 0x1dbc1f4840f0e15 0xdde192877f06ee 0xc0c52689751209) (w 0x1ca418e84af115a 0xc0e19281690dea 0x191c42e816b0d0d 0x68c18343e98e52)) (q (w 0x16e41c882430df2 0x1ddc3b483e90536 0xfe42578775065a 0x1dbc1bb876d0efe) (w 0xdba0d1c303064a 0x47c3aa805b0002 0x205c33085eb0d12 0x16dc1e485d90cf6)))) (q (q (q (w 0x2ec162842f1776 0x25fc5698a250182 0x68c385816701ee 0x1dd419687770ed2) (w 0x1dfc1fc8391095e 0xc943b783770eda 0x59c42b8aa68003 0x1dbc3d388670d16)) (q (w 0x2ee14d85b880b7 0x1c2c06dc0db0c8e 0xfe400080b700b6 0x1dfc19283770eda) (w 0x1dfc1fc80da8003 0x2b1a06dc6db016e 0xc04563411f8216 0xf4608844707a6))) (q (q (w 0x25143238729023e 0x36c38580010efe 0x20bc608403d8abe 0xe742af8b051606) (w 0x35c1868646823f 0x47c07687290216 0x1dfc01e876d02ce 0xf606d870b0002)) (q (w 0x16c3b683cb008d 0x2dc3b78823016e 0x36c385803d02ce 0x111c394403d8efe) (w 0x304202dc3e51822 0x2cc1d340d7888e 0x2c6c2a484790ca6 0x15342af8745160a)))))) (q (q (q (q (q (w 0x60c172847b00b6 0x12bc15a82b1116e 0x1c2a02dc03d0002 0x114c11f89750aca) (w 0x2892059c4290ede 0x1cc1c786f502d2 0x1dbc07680b30e1e 0xd741f7854d0852)) (q (w 0x13644a840db86b6 0x1cc37a84bf0ef6 0x1bd2085c4bb0ee6 0x1dec03484d912a2) (w 0xc4c1d084bf08f2 0x12ec3b9854d0776 0x1a542f58982823f 0x1b4385816708be))) (q (q (w 0x247a0d1c42900b2 0x1dec09386a70dce 0x68c02b84bf036e 0x12ec3b9835f0852) (w 0x15e257877506ba 0x191a093c24f0c8d 0x11e411f85bf105a 0x42c08f82d300ae)) (q (w 0x1dbc01e877f01b6 0xd7422983ef00b6 0x41f28c1106b6 0x2af435c813080af) (w 0x5840b3870b10ba 0x36e323854d0e8a 0xedc2a3848d1581 0x21740fb8039109a)))) (q (q (q (w 0x1dd201cc6470a9a 0xe438584af0bfa 0x10457684788073 0x2fc1fd831b051e) (w 0x2b4c1c58a250172 0x1ddc3b4816701ee 0x42e1a6829b0852 0x47e14d8889078d)) (q (w 0x114c3a2841b047d 0xfcc41041a38a9a 0x3b40d141b78ae2 0x42c3858429023e) (w 0x15341dc838f0742 0x2cc167411f8ede 0x5840b486f50392 0xd6c085870b023e))) (q (q (w 0xe7c1d08c1106be 0xe41db83b9071e 0x1dfc3a2854d00ae 0x16c3b7803d0002) (w 0x15c0a4876c80af 0x15e02d876f0efe 0x1b741138bfd1155 0x1a9c35082bf066a)) (q (w 0x13642408a630c72 0x42e25f877a8167 0x30443b9834d0166 0xedc31d82d305c6) (w 0x1dd400087770ed2 0xfcc1f7803d095e 0xfe43b6854d07f6 0xa6c01c40b38efe))))) (q (q (q (q (w 0x2cc1fc876d07de 0x1dfc01e805b0ede 0x1af401b814a8073 0x18ec23c807f1822) (w 0x94404a88ad076e 0x59c06d86f50e16 0x153401c816102d2 0x41f783f90eda)) (q (w 0x1dfc01e80570e52 0x16c3b7882d0003 0x29744ba40378efe 0xdc323885d0256) (w 0x1bd40b0803d0e52 0xde0b3870b02d2 0x401b88571425 0x191a000c77f00b6))) (q (q (w 0x6ac3234037854e 0xf613c86468073 0x191a02bc2630c8d 0x994323407f84ce) (w 0x36e07186468167 0x191a071c2690c8d 0x394323411f84c2 0x34e069864681cb)) (q (w 0x191a067c0cf0c8d 0x97c32340df81be 0x3ae07586468297 0x191a0d1c54f0c8d) (w 0x156c32341ab8aaa 0x69e0d386468393 0x191a0fbc24d0c8d 0x6c4323424d8546)))) (q (q (q (w 0x93e128827c8363 0x6ca12fc25104fd 0xaa432341b384a2 0x98e423864684c3) (w 0x191a132c8bb0c8d 0x281c32342679446 0x9e641f864684d3 0x191a13ec8f10c8d)) (q (w 0x29c4323427f9662 0xa9e3ae86468547 0x191a154cab50c8d 0x271432342b18666) (w 0xafe1288c18856b 0x191a162c8930c8d 0x128c32341d183a2 0x45e1288116859f))) (q (q (w 0xb9a174c2e90c8d 0x17e432342e784a2 0xc0e12886b28603 0x191a183c2510f79) (w 0x1b9432343258c0e 0xd612880348667 0x191a128c7490c8d 0x139c323434d8e96)) (q (w 0xca6194864686bb 0x25ba1b7ca210c8d 0x8c01083b10a56 0x1f0425787b886ef) (w 0x4bc03683288717 0xd6440543298256 0x123a1acc56f0b3a 0x88c44743a7877a))))))))) (q (q (q (q (q (q (q (q (w 0x19ac51b41c38386 0x1342198a9d0b82 0x305c1498be30b7a 0x2e9c07780f30302) (w 0x13640e8a150186 0x1f22077c4bb0f8d 0x1ec2079c38b0006 0x27fa039c06900e6)) (q (w 0xdc43fe43b18d92 0x8bc34680ca877b 0x1d9a065c29b02c6 0x269423a43c984d2) (w 0xf2e168867513b6 0xfc1dd82c90a11 0xc943d881b101d6 0xc9614a87868593))) (q (q (w 0x15140708307091d 0x1daa070c3b5076e 0x1ec2183c8c5103e 0x270c1de43bb8e4e) (w 0x143c37943e5805e 0x58418643e98816 0x102e21d838508da 0x1fcc20580b50e71)) (q (w 0x2d4c158803b01da 0x1d5c1ce80551386 0x1ce2158c2170876 0xee4055840b964e) (w 0x1d5c158852f0a72 0x2ae1ce82170876 0xee4054840b0cf9 0x5d417b802f0a5e)))) (q (q (q (w 0xe741ec83710ac2 0xbc05583e8805f 0xb7436787f0805f 0xf9a055c39d005e) (w 0xf94054831300a2 0x2ac2558a7705f6 0xb7420a88830a5e 0xbe1ce802f06f6)) (q (w 0x14617e8a0f1589 0x2ef406886a30599 0x35418240a98222 0x14bc028841515da) (w 0xdec16e839d1106 0x344351831e8157 0x268a158c111177a 0x85406a80ab021a))) (q (q (w 0x220c29780510562 0x10541bd82dd073a 0x17d419583d680a3 0x2ae0ba8055021a) (w 0xbf41ec89eb0029 0x12fc09184c4821b 0xf9c1658ac50982 0x2d441ce80550152)) (q (w 0x3445de80510922 0xbe01781110d46 0xed416581070219 0x344351802f0a5e) (w 0x1441ce8111177a 0x157c5938740805f 0xe1410a872e8153 0x35457680a907ce))))) (q (q (q (q (w 0xf9c1c282148153 0x35405480550156 0x1441ce802f15da 0x4fc21d8018805f) (w 0x8540a380aa8153 0x14c40ba80a9070a 0xe741dc852f00aa 0xbc1db82e500a2)) (q (w 0xedc17280a907ce 0x14bc02a81750a62 0x1441ce802f0772 0x14a433f402f8832) (w 0x1d0a028c8e304da 0x16a415340038006 0x14bc29e807e80ab 0x2314433861a8153))) (q (q (w 0x1b408381288157 0x364066831e80db 0xf4054826a81a3 0x3664028bc88153) (w 0x4362928a9b121d 0x18a432686ab121d 0x13fa091c93509f6 0x130c3e7414789f6)) (q (w 0xaac01382d882eb 0x1f1a013c2430bba 0x18143558027096a 0x18a43e688c51022) (w 0x6fc49a81230c4a 0x1dbc3e784af0f92 0x9f447b417582ea 0x5d401e85c70652)))) (q (q (q (w 0x49c0a141758f9e 0x8562c684f68287 0x2bea13ec7910261 0x81401f42b181ba) (w 0x43a01fc1af091e 0x97c307813102d6 0x12ec17c8679059a 0x1adc25e82e30626)) (q (w 0x43e00d839d16aa 0x6c4174821501c5 0xb34597803f021e 0x155c18e82f90cf2) (w 0x12dc18985450a8e 0xb8c5aa801b0d6e 0xfc2118470807f 0x200a01fcb55073e))) (q (q (w 0x43e3be87ff0e8e 0xfe171803f09e5 0x6be25484b10c71 0x123a0d8c29b0efa) (w 0x1fc40d881910d6a 0xdd43ff8705094a 0x11c41be88030fba 0x13cc48184bb07de)) (q (w 0x1514171855701ba 0x6c01f85b106c6 0x6c625e8b55073e 0x12c2102c0ed0ba5) (w 0x88461342158536 0xd0407084008597 0x15042ab84710842 0x3842cb42cd873e)))))) (q (q (q (q (q (w 0x118428c40e18aae 0x38216cc4fb0862 0x1aea070c541084a 0x1c14116851b094e) (w 0x1df43ee87ff0fe2 0xdd407084d702ea 0x12ec25b84a5059a 0xd8c1ce82e30362)) (q (w 0xe7c00d803f0b62 0xb62070c4bd16aa 0x5d41f7836302d2 0x1c1411687f10fba) (w 0xdd4252877d0ffe 0xcfc25d847106e6 0x16c425e80e104fe 0x6c1cf839d007e))) (q (q (w 0x11c200dc2b116aa 0x1fc201fc3a1073e 0xeac2d540e18bfa 0x10641a581ad0de6) (w 0x1f7438287410812 0x1c8425b816702c6 0x2ce20d6c1610036 0x20dc44040d581aa)) (q (w 0xa6c1d841b1902e 0x1bc1f784251006 0x2bec38783b5016e 0xb8c2ab854501aa) (w 0x9fe0d684b70ffe 0x1c1426b81ed035d 0xc2c3be80730726 0x200c14d8311097a)))) (q (q (q (w 0xfbc20c84250fba 0x12dc3ff82e30aae 0x6be06a827f035a 0x90c0df80850231) (w 0x1bc25287f101ee 0xedc36b87cf016e 0xb8c06a81af16a2 0x6c3908059035a)) (q (w 0x1c141b582d880df 0x1df43f880730456 0x12f425283110616 0xedc1f784190fba) (w 0x11c0c187cf01aa 0x12dc3ff82e300de 0x11c0c1406f835a 0xbe416440738f9e))) (q (q (w 0xc4c2ab84170db2 0xb8c25b8409077a 0x11c1db408580de 0x10c40bf40d585c6) (w 0x12dc0cf87fe82ff 0x2143ee801b0e42 0x12943f884bd0efa 0x43a039c0d500e6)) (q (w 0x13c426b88030536 0xeea01ac0b7006a 0xe8401a803f05f2 0x155c55d8b2f0a8a) (w 0x12f41898073035a 0x12dc3ee8409077a 0x1f7420c82e300de 0x134c129859a806b))))) (q (q (q (q (w 0x1f3c51580b4810b 0x12943f8817f0e82 0x6b425b87ff0846 0x2d61f78803006a) (w 0x356042882913c9 0x157418d872d0d11 0x39c5c0838f01aa 0x1fe43d783fb07e6)) (q (w 0x12dc3ff8803035a 0xd405a8b510f9e 0x1df425287f10e42 0x35600e80730036) (w 0x158c14f82cb1749 0x172c25886c104a6 0x1a54345868f0bd6 0x39e063855d1246))) (q (q (w 0xa3c2f386050381 0x854345410f810a 0x7406a810f0aba 0x1ffc3be87f90f5e) (w 0x31c25287f1096e 0x200c00d8721006a 0x1cc05a8b510f9e 0xfcc0bf401d835a)) (q (w 0x1f3c01a8803035a 0x12dc3ff80b516a2 0x39a06ac4a50fe2 0x178a073c08509d6) (w 0x1fe43d780e7042a 0x2d443e78803035a 0x6c3908035016a 0x12dc3ff877d00e6)))) (q (q (q (w 0x39e06a84a50fe2 0x158c14f82210c21 0x2314302825d03b6 0x178c2f380bf00be) (w 0x31e0638085051e 0x205c47189b70789 0x43e21784fd05da 0x31c2ae831b0d12)) (q (w 0xfec10983e70082 0x1ebc00e80d501ce 0xd440181ad0ff2 0x2d45a887cf0e42) (w 0x1ffc3be80730036 0x7625287f1096e 0x16244b082551471 0x248c18d83fb09be))) (q (q (w 0xa1c0f081328083 0x10ac1f185870b8a 0x1041cb83f30ae2 0x205c1298085021e) (w 0x1a2c34485eb103e 0x1fc2020c1970d2a 0xe9a063c7ff02fe 0x1e3412c84d7016e)) (q (w 0xf1a06ac557048a 0x125c165852708aa 0x184414b80d481cf 0x238c36080c701ce) (w 0x179c462881f102e 0x2143c085e30bc2 0x64c0cb80410aba 0xb8c3be801d0322))))))) (q (q (q (q (q (q (w 0x1cc0d687f90f5e 0xd425b87ff1006 0x12943f8801b0e42 0x12f405a8b510f9e) (w 0x14645028118803b 0x13ec030822d01da 0x1fc43be870507a6 0x12f41b1837506b6)) (q (w 0x84417b8313094a 0xb8c0c18b51016e 0x6c39084b70ffe 0x10600e806f035a) (w 0x20dc21884fb1101 0xa2c2024061902e 0x1a2449c85330dda 0x13ec0d883c7144a))) (q (q (w 0xd2037c6190862 0x1f3c08b87f10bfa 0x6c39080730082 0xe143284035803a) (w 0x35a020c72902de 0xec1e84073888a 0x2adc46980730de6 0xe743a284bf144e)) (q (w 0x1ce394877d0abe 0x16c3b887450e19 0x1dc447580730efa 0x16e3be807300b6) (w 0x1cf2039c8eb0ee1 0x1df4257877501b2 0x1df42d48aea816b 0x2d4020877a818f)))) (q (q (q (w 0xdbc2d8846c8083 0x18ec20c81a102de 0x1d1402080e90536 0x11aa020c77d0a9a) (w 0x105c05880c7077a 0x1df402086fd0b4a 0x16cc00040418e52 0x2c63be80410ee2)) (q (w 0x1dd405885fd0e15 0x1dc402d876f095e 0x1df2020c77d0082 0xc3c04d40b18976) (w 0x13ec46b835f0692 0x2c5c5c281f91822 0x52c2ca83e10686 0x11d40b08125049e))) (q (q (w 0x105c22e819b077a 0x1dd42a682030b4a 0x143c0208429095e 0x1c2a04dc0b10efa) (w 0x1d142fe823f08fa 0x16c3b784af0eea 0x26c3b8877d0082 0x10f204dc77d0216)) (q (w 0x1ba40e285cb1236 0x15bc40589210dde 0x10a402d876f0752 0xa6c25787750082) (w 0x90c04d877f0efa 0x2d63be8111058e 0x16c3b784830081 0x26c3bf80b50e16))))) (q (q (q (q (w 0x28ec07489ac80b7 0x20443bd84671012 0x16a407a88770dce 0x10a4000877100b6) (w 0x1dd404d877f0082 0x1dca020c77d095e 0x26c2020c0410162 0x16942c9846f0522)) (q (w 0x2f242ce877f0ada 0x20dc362864109f6 0x88c28c405b8d76 0xecc19780428137) (w 0x2d60a480028087 0x11e448985690ef9 0x10fc58c82d10202 0x10742068c1107b2))) (q (q (w 0x26ac39440c782f2 0x15ec09480050612 0x209c06381791586 0x7140038258800b) (w 0x81c121812305e6 0x1d143bb8291054a 0x67400081110ed2 0x1db4257877509f6)) (q (w 0x1e05887730082 0x1d3433185690b25 0x54c56182fd020e 0xf040588b85000e) (w 0x425f877b0a96 0x1e00287710efa 0x62423c85690e99 0x238c31740c78abe)))) (q (q (q (w 0x1d7c4e986f50692 0x143b8874505d6 0x35627d80b10ee6 0x196406a80c70b1d) (w 0x1dd40038729020a 0x425f877b095e 0x1e00287710efa 0x12fc003885d06b9)) (q (w 0x1df2003c8bd0efa 0x1ca43d484130002 0x250400380050ee2 0x7c453e82a0800b) (w 0x1aec37586330572 0x1aac06189230c82 0x179423286af11c6 0x1e1427d8a17031e))) (q (q (w 0x1e408886708ee 0x10cc34081f11155 0x1b0419a8a7d085a 0x190447188371182) (w 0x1ddc34a86890d1e 0x2c43b984770ed2 0x26c45540c789f6 0x118a04dc43308aa)) (q (w 0x29f404d8c0b0f4a 0x1aac35d86eb03e2 0x28dc0c7800711c6 0x1ddc40880c7142e) (w 0x11dc020876d0ed2 0x1e27d80b10ee6 0x1c34586a7031d 0x1dd42bf847709f6)))))) (q (q (q (q (q (w 0x1ddc3be84af0002 0xf0405887730ed2 0x1043b689410ef6 0x1c2c0b380050e16) (w 0x16c1ca4001800a 0x1da425781a30eea 0x1cc2e683490efa 0x253c4e5872517fa)) (q (w 0x1dc4020876d127e 0x2c43b984d90002 0x162b789410ef6 0x2dac2ef80f50b39) (w 0x250400286d5106e 0x1dfc2b780010ee2 0xfbc1a78044800b 0x2c43b9877f000a))) (q (q (w 0x177a002c9410ef6 0x1420f85a516d6 0x63be80010ee2 0x88c11382951049) (w 0x22e440484ed0dce 0x13645fc84fb10ee 0x15bc5fc81850006 0x1dd423b89410ef6)) (q (w 0x1da43bb877d095e 0xe4400180b10ee6 0x1043b680010ede 0x16049821a8003) (w 0x274a003c17306a9 0xd1c2c94041937a 0x20dc01640458b22 0x161a016c4fb11c6)))) (q (q (q (w 0x15c4160405b9316 0x101c08a870880e7 0x18dc2ff890f057a 0x8ac27d802d09fe) (w 0x1c4c25787c90f9a 0x2016c1cd02ea 0x6fc01640938986 0x12fc25787c90002)) (q (w 0x22842ce402d8986 0x90c0e1804c8137 0xd04189404d82ce 0x151c05940b1868a) (w 0x49c03f40c78a6a 0x2a6433f407f819e 0x40408387b081ab 0x11341c6831281af))) (q (q (w 0x31c1eb40d9879e 0x14e083812d00a6 0x2efa035c06b0001 0x244c3a683e70202) (w 0x207c02d8ad6818f 0xec329405b918a 0xee17e839d163e 0x39e10f8be30571)) (q (w 0x20ca012c0250149 0x20dc1ac40a583be 0x4e4069814c81d3 0xf9c25f87b081eb) (w 0x41e26080008203 0x1c2085c3850779 0x7241b7407182ee 0x45620e87e0821f))))) (q (q (q (q (w 0x110a025c04b0005 0x2bc05641178a0e 0x2be14d8306815b 0xaea08cc56f143d) (w 0x154c28b412586d6 0x24604884d0824f 0xdda099c1670ef1 0x9ec00040c18182)) (q (w 0x52e11b80008293 0x20a6c4bd0001 0x12cc000417f895a 0x61611980008307) (w 0x203ec07d0001 0x69c000407580ea 0x63e0ee80008313 0x62a000c2770001))) (q (q (w 0x7340da418b839a 0x66e0e681b28327 0xa0a0d3c1cd0479 0x73411d41ad839a) (w 0x6c60e6824e835f 0x8fa0d9c1cd04bd 0x131c14440d981b2 0x1be001806e836b)) (q (w 0x38a0e0c1630571 0x25cc37b41c38392 0x1fe425787ea838b 0x76e08283d2839b) (w 0xebc295852703fd 0x6920eec1990cce 0x162a0d2c6ed0d5a 0xa6c56b41df87f2)))) (q (q (q (w 0x284027809c83c3 0x2764698734809f 0x28608180ff0201 0x3e632b80f9155d) (w 0x20dc4608a7b0d51 0x4bc0d980de8207 0x2f1404940df8252 0x40c31b41ed8c5a)) (q (w 0x20dc1488be88207 0x7c630085ff06ae 0x4ac097806b02a9 0x12fc38a87da82ab) (w 0x1f5425d87d30126 0x12fc3ed41f9895e 0x81e27d865483ff 0x9d20fcc1f90fb9))) (q (q (w 0x1fc0804211852e 0x1fe0358075031e 0x1e3a0c7ca591509 0x1e7c12e42138d42) (w 0x91c5f384b8842b 0x13941fa85811612 0x1a8446c8ad1075e 0x185c30e861f11c6)) (q (w 0x234412e82d505ae 0xc1c884770332 0x48e0df81228437 0x40422780ad0ca5) (w 0xe7404e8b1f116e 0x12bc23d854d0ea6 0x540078100813b 0x1d4080400f8032)))))))) (q (q (q (q (q (q (q (w 0x23418d401580d6 0x23619e87f28033 0x1bca056c2ef0929 0x13c04f80830116) (w 0x5ec0b786f0809f 0x4d42b982488117 0x8c430985ed03c6 0x78e1178200826b)) (q (w 0x2174100c17904f9 0x13f4056422180fa 0x137c29f852117e6 0x2dbc03985890b0e) (w 0x3a039c81f07f2 0x3fc00a40ad8702 0x7dc02b40ff8262 0xf9c45983da80af))) (q (q (w 0x3944fa80e28263 0x2dd419c81de8447 0x89e14d81ce83bf 0x5c00680130201) (w 0x115c07385c0801b 0x9143fd40138866 0x229c22881e2802f 0x235c1b2801881cf)) (q (w 0x284431e41e390b6 0x10cc22a87830032 0x21c18c81e2845b 0x219c0604087802e) (w 0x71431c8621118a 0x195c00c820f0266 0xfdc1f885c10c12 0x3060b380c3002e)))) (q (q (q (w 0xfc400b822d010d 0xa45ea413387ee 0x3042198086838b 0x59c06183f707e2) (w 0x293c0f686ee8183 0x78e24e80c1039a 0x78c0f6c7f90181 0x10cc43841e3893a)) (q (w 0x60400b80870266 0x1d02043c3f707e2 0x39e07387050d62 0xa3c587804911f1) (w 0x140c28085c117c6 0x2dc05e80c501ce 0x12612187f9010e 0x1ac4361809916d9))) (q (q (w 0x1c143a0892f0f52 0x24c390804902d2 0x1ffa024c49d03c6 0x41c02480878126) (w 0x39e2a185368093 0x1eb412e8bfb0389 0x22ac5f188fd118a 0x5c1fb83f10b82)) (q (w 0x3b421480a4802f 0x22cc2b68663164a 0x15d403d81a1024e 0x343ff839d006a) (w 0x1f04083807b8b5e 0x124454845307de 0xec3cd40498126 0xee58f8ad91456))))) (q (q (q (q (w 0xc343d180bf0ec9 0x2960b3829b1202 0x2fe06e816b0605 0x292405f80a50e41) (w 0x1fe41f7874115da 0xfe43e083fb0f5e 0xe2a024c0491006 0x24c02440bf8ec2)) (q (w 0x167c02d86e68093 0xe74363854d0852 0x16e006856f0536 0x2963c987bb0149) (w 0x292453b801f0fe1 0x7457687e70e82 0x7e14d857f0f82 0x49e0cc83eb0555))) (q (q (w 0x15bc15589af0b3d 0x3a099c7390e6e 0xb740998ab7088a 0x1ecc5a8842905a6) (w 0x157c257839d0d8e 0xfec00f80a5001a 0x2961f7804907f2 0x1c5a099c0dd0e31)) (q (w 0x111c305418181ba 0x68406e87068343 0x2dc09981270302 0x1b1c3d988b705a6) (w 0x49e00684af0536 0x294093890d0715 0x1241f783f9003e 0x90c41583dc803f)))) (q (q (q (w 0x29dc3f380b701da 0xfbc21480351186 0x1fc400f88030092 0x1912052c7f114aa) (w 0x2dc1da847705a6 0x29401a88c30fce 0x154c1ce804907de 0x7b2052c01f1006)) (q (w 0x1ffc05287c10f5e 0x652093c1d9014b 0x29402481270e3a 0x1f044cc8802814b) (w 0x49e0528721003e 0x2c20c0c4290dc5 0x21d42c7800f0d6e 0x24bc08287a90b5e))) (q (q (w 0xfbc5a582fb0e82 0x1c8400f880308a6 0x71600687f1014a 0x1b603686590201) (w 0x7163f884ab0389 0x1d040b581050605 0x7660528721016e 0x1a9c26b8a2d0b1d)) (q (w 0x1432032c06502ba 0xb7c27881e50336 0x13ec03287e700c6 0x1ea42d78659001e) (w 0x1d04497816b020a 0xfbc3ff822b03b2 0x7c401804908a6 0x340e280a50e42)))))) (q (q (q (q (q (w 0x12dc27487e680c7 0x714093804903b2 0x59c264406380c6 0x10a43ef84af0266) (w 0x1fbc36388b716a2 0x252032c00d095e 0x1ac425086ff0302 0x1c6439c816b020a)) (q (w 0xfbc3f780b70186 0x1fac0604095895e 0x5a052c4af0f42 0x206441b8b930c62) (w 0x5e11582bd0c6e 0x1bfc358809901a1 0x1ea4007801702d2 0x1ce449780a50e32))) (q (q (w 0x1fbc032838b012a 0x1fcc3f5804907de 0x18c25787a1003e 0x5e03184bf001a) (w 0x1e240ce85c90d49 0x1efa00fc4fb0456 0x2dc45b80658246 0x5c031804907de)) (q (w 0x1f94121828c812b 0x1ecc169812316a2 0x12404a806507de 0x301a04ac01700c6) (w 0x29ac2d089c9044a 0x18b431b86ef0026 0x1fd40df89351032 0x12741fb83f10246)))) (q (q (q (w 0x12fc00b8049012a 0xcf43ea401380c6 0x1f4c0d08734802f 0xbc5a8809c8093) (w 0x18e1ce8adb0abe 0x25603184bb0f6d 0x58c2ed8915041d 0x1c442d285510df6)) (q (w 0x18c3dd87bf0f6a 0x192031c0950332 0x12bc00b8063169a 0xc5c32784bf0126) (w 0x18e00983ef0afe 0x1cc2032c5a900ed 0x19400783810eb6 0x1de3da818d0b52))) (q (q (w 0x16a459980650159 0x16c03b4095831a 0x1f6c404804880b7 0x1bf414d84af0faa) (w 0x202439c40498852 0x10a414d880f0e7e 0x10ec220828100ef 0x1b1c3d98049087e)) (q (w 0x3437e84af0782 0x276085846c8093 0x1bf402d8049017d 0x12600983ef00c6) (w 0x12bc00b81230fb5 0x16e00984bf0126 0x2cca031c1b1038d 0x169432480630216))))) (q (q (q (q (w 0x16e1f7805b0126 0x784031c0e90c2d 0xafc3cc87d70782 0x1bf41fe83f50dfa) (w 0x296009804900b6 0x1f5c49a862706b1 0x1f541e081bf0f32 0x4140aa40ad895e)) (q (w 0x2b40a4873502d6 0x1bf41fe83f5014a 0x296024801300b6 0x203c0cc879d0e0d) (w 0x159c235875b0536 0x16a4032800f0702 0xfbc1e084b5031a 0xde41c1800e815b))) (q (q (w 0x1f9434c87de817f 0x1e5c2e687028183 0xa6c0cc86cb0e3e 0x12bc25d80c081a3) (w 0x30622080d10536 0x12ec03b80d10e6d 0x2b406084af0782 0x12402d86fd07de)) (q (w 0x1a4c3954077814a 0x340bc844103ce 0xa6c34c873e815b 0x25425780ad0e72) (w 0x16c37e807707de 0x15bc42f4077814a 0x11d421481610536 0x194007838108d6)))) (q (q (q (w 0x2052032c18d0b52 0xa6c3fa871f00c6 0x1941e08559093a 0x1c641d287ee80c7) (w 0x18e03284af00c6 0x52403e89130c95 0x29403b806302f2 0x16c37e83f507fa)) (q (w 0x12600983ef0092 0x11040b7892f0139 0x1f74031c74100b7 0x19602483ef0026) (w 0x2bf203bc083001d 0x12400987dd07de 0xf2a041c0490e82 0x20c2d5874102de))) (q (q (w 0x12403280130fba 0x17d429c813c8027 0x13ec04d40498746 0x154c1ce803a80cb) (w 0x140c32f403b801a 0x1d603a80d68107 0x3a04ac86115ad 0x1ea04dc4230822)) (q (w 0x200a03dc4250aa6 0x59c009807b161a 0x1fc203dc7dd0e42 0x1fe4026809d8306) (w 0x1ec3e087ff0f5e 0x117a026c7dd0e42 0x1a541078a37153a 0x2962f485eb0c7e))))))) (q (q (q (q (w 0x1772026c1070099 0x2b646288670cd2 0x2a7c02188bf0b6d 0x117c232805d0866) (w 0x1a2c52f8121146e 0x10e06180ab0bc6 0x27c0408219035d 0xdd41b0815702be)) (q (w 0x1b0c5158653011e 0x772040c00d02da 0xeac2ca87e709ae 0x24bc04040ab884e) (w 0x3b402c80ab0e82 0x10c31181210522 0x1ebc3fc85af014a 0x59438289451006))) (q (q (w 0x1ffc3ee81670186 0x1ec3e0804d0026 0x109401d40438e42 0x1d040098b0d1006) (w 0xee3ee872102ce 0x87c52f84d50c45 0x1ebc3fc86390bc6 0x59c48082930532)) (q (w 0x2b40ca407b8186 0x1f0400980c300f6 0x1f7439080430076 0x124361403b809a) (w 0x340f7404387b2 0x1ee00687f6809b 0x11f2040c00d0645 0x3422540a5801a)))) (q (q (w 0x2b600686b68157 0xca060c00d0915 0x344594033801a 0x36006813081a3) (w 0xec031c41f00c5 0xa6c2b7809481af 0x1f0406180d71006 0x4c390803b005e)) (w 0x77 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,136901613223976),(1,8322211925),(2,4827723574395753611402740665286790),(3,9335137992516583022745),(4,8892344071105664983173),(5,1013422626704662661),(6,609139043068906731107169484932),(7,14631420108),(8,1013430876330262687),(9,14429167669),(10,84122438541352),(11,139103656788064),(12,279806488733480985624857493553),(13,15369674905),(14,138555109974229),(15,2292174759634533653170623803965444),(18,3099219650765100589062),(19,886472673890805450350734516265),(21,8412152194057900466201),(22,16711860310),(23,15101255893),(25,1099002018432221337),(26,16644874453),(27,12684992564),(28,95118829854772),(29,136353871495221),(30,136901614051380),(31,117112150016204),(32,4501514517374651056198),(33,9150598488687287459990),(34,633901773896676373164203671724),(35,14295408692),(36,1013430327111311510),(37,508962289740341333),(38,12483674284),(39,594277112988789785409853915271),(40,15238406777398121275430),(41,609131486028015899737309896756),(42,9187564039927040778292),(43,9002857887516893413428),(45,1139534415548571807),(48,15237519568273341603862),(49,139104865755351),(50,549501284194771024),(53,84121834545192),(54,7932820611758193541266),(55,20605326109425830416182819005244112918),(56,84122707042437),(57,567650473512517738081088230285010819760132),(58,9150553418602596343848),(59,119860593041549),(61,12685000756),(62,10268778536),(63,9002839854423531225128),(64,113809252466820),(65,2535581008456939921866618655162412),(66,1012719580152844824450391343129),(67,16107044904),(69,15100813328),(70,126458937704550),(72,4868347824397788202099940894433415),(73,2039848),(75,1585329197751713809),(76,112710613344391),(77,14832804046),(78,16643833896),(80,87421443301508),(82,139102516404377),(83,463918595072925721),(84,9445854452216728027188),(85,73752592523239504091488404),(86,116008745582729),(87,1878069771338424340),(88,130305886830728),(89,9002857885867223187508),(90,6510272597),(93,563000536660877332),(95,123709689569425),(96,132503634845841),(99,1080982120418246809),(100,3099161102320341663748),(101,37783101313535718560268305),(103,84122639949876),(104,118210855846020),(105,10000425012),(106,1400676115538296873),(108,594278926931011600458341023880),(109,117108257234996),(111,74959304463343811375964201),(112,1117019157935349785),(113,9002857882567748780084),(114,10000310324),(115,1139540462862303411),(117,117107988668468),(119,136903559774294),(121,1139537163924963430),(122,8117414157133750100020),(124,17614096576439607659654621670848987140),(126,175928370339857),(127,55616491376532992619085864),(128,9798992004),(129,1445773687953170535),(131,1974312),(132,1108007568553533587),(133,15101280465),(134,67627347927078),(135,120960574963764),(137,62128917282833),(138,123709957972113),(139,67077122334767),(140,1720550987905073199),(143,846777896022474804),(145,62129319616553),(146,508960090515537937),(154,4649875533688437493496081011519914428462153744),(155,8377333391694153308158770339282963),(158,1126023616599310495),(159,9224371956932157210771),(160,1103503969262198971),(161,7859029130214326296628),(162,9445746397716004724881),(163,67077793439785),(164,136901614051368),(165,97318390079528),(166,1876008),(168,1153045214363517087),(172,8191151593832687255694),(173,77380403053827703516528799),(186,14362550358),(190,1013431976714248337),(191,16175128616),(193,1892392),(194,97318524297256),(195,218259904036963),(196,90718635196456),(197,126455045472297),(199,14906365385719207501862),(201,1026915284114505769),(202,16644972644),(206,4169459613248996679725),(207,4169428084752130580505),(209,16712114228),(210,1927602769834524742),(211,131953274781737),(212,62129319952425),(213,16980549684),(214,136351858229289),(216,101715026550825),(217,136351857418281),(218,63473172402020505893931246749439442988),(219,4612122919274396745760),(220,37782842964560689657880601),(222,53332152852502),(224,175925887180817),(225,7859159749997756579892),(227,1139547610023649464),(228,16443416628),(229,131957436235982),(230,876646),(231,238048294379561),(232,1139511871801598004),(233,188022595969046),(234,22541666271249),(235,767607453075401368266445365270),(237,999917328065093785),(239,4650222623862814063106908793245410275606544388),(240,169333179719700),(243,1013428126947205273),(244,1564830),(245,279807395833728110513388732462),(248,404297493686933910047298786691599235981353),(249,1711543788650840109),(251,12550823988),(252,1835104),(255,136904230961248),(256,1013411081496887348),(257,1139547610023633080),(258,1396198904525398057),(259,169882936025191),(260,4169428083102863237145),(262,136904230862944),(264,1387177408666705940),(265,1607853794032132156),(266,18135842811234582790307848),(267,127008694296791),(269,17614360282429496646496306924706144276),(272,123705326207016),(273,73752592410659409078820916),(275,238052656455721),(288,1139543211977121997),(293,11437458731452430729220),(294,12685107252),(296,1130504672546816052),(301,15975267724133226807320),(304,16980090932),(305,16442687540),(306,1153060609606778932),(307,139102516822068),(308,118208171499572),(309,1153058410314539060),(312,3800421130838011592726),(316,117112082309172),(337,73751743860435316169031732),(339,1153058408234164276),(340,118211795263540),(342,1139532766214004895),(343,563012082740985904),(345,563012083211083824),(346,140754468642868),(353,1010270297401675909507230244912),(354,1112492474402766900),(359,139100570148916),(365,238050106318873),(368,479138177808791629520348145696749822427168),(371,1139537709519003701),(378,6936846558568276579038940627583052),(384,1139542662422634548),(385,9150305720623023947829),(390,68723033767958),(397,15053020595190753755202),(400,37783101291041914310328400),(402,1842040974185308206),(403,68725785681942),(409,959370087072161844),(422,950360687451996212),(424,1396163716596441095),(425,60480052568105),(427,126038634221539773659914281),(428,945823972857035625859088220226),(435,3726512548007385628713),(453,14227914836),(461,25692699239116721896062996),(475,120960574849172),(479,1130537661654278292),(484,8855450583504914513972),(485,1153057859149947040),(502,68726859145238),(513,119688268305299409180672066),(522,123709353992340),(540,37783433377473435775156301),(548,391846156487041044),(557,462804790350093481308189430282135533568004),(558,9335174029560744943764),(564,968387732626989209),(569,1153054010859307168),(575,270233571506159624),(579,9445872500150744842264),(590,67),(591,126038375570805974517588009),(592,8855157815443671122066),(596,1441205211099373585),(612,4169419077553345601568),(613,27716730931),(615,563012082606768176),(634,108211847827263496127111200),(639,67077592113193),(645,1117016417612955807),(649,68727060471828),(654,1139542661415510128),(662,34156213174254881670037540),(684,68727060881461),(690,68725785681945),(693,508963389520125993),(698,16980287621),(699,1720437186975457367),(700,1932095923027591238),(706,114859316620756203868667949),(711,77380587570808036982833302),(716,1387155418434150425),(721,828746454143238290),(730,1769950938648330244),(731,1787965337157812228),(733,563003285574066193),(737,15385147558008749203476),(741,3547445),(742,123709958094993),(744,1139537163857371238),(746,1139547610023706783),(747,828750303037956231),(756,3514649),(757,3547417),(759,508962286787223593),(761,14794766178158820032578),(763,15385147562959034818613),(765,53332152852505),(766,56631359103001),(769,309514329740872973494287368224),(770,3481897),(772,14942340130748496445506),(774,1783483730447679532),(776,1842030525603495980),(780,34155954870289456265691158),(787,3137847),(789,8302021238599640678559),(790,3547447),(792,210014305001551),(794,36876406926329292692013126),(800,3547457),(801,1139528367697231896),(808,1013431976244936864),(810,20737663086),(812,87971199107205),(813,139104865665236),(814,72542338299360237419946116),(822,563000536660877337),(823,309517049860838085356178350126),(824,828750302635261968),(826,136354543149262),(827,175929443950609),(833,68725987008537),(834,123709957972128),(840,3514721),(841,1121516718168203417),(843,175930249486384),(844,563012082740985897),(846,1441184868859060241),(847,563012082741321798),(850,33249260523574189116170278),(853,3481959),(856,968361341327933585),(863,1013427024415604872),(864,3481969),(865,136354073264332),(869,563012082606710825),(870,136349710737540),(872,9187325323304106098740),(873,134155519828115),(881,62128917299217),(889,131956026753228),(894,16913473660),(896,14020088513050138288205),(906,62129320009769),(910,463926290513469465),(915,15101239429),(929,2064508),(934,968375085693083783),(935,959367886438342792),(936,68726724976688),(940,227054990180374),(941,1153045213625295007),(945,68726725263420),(960,15089828501747556081668),(964,454896001514602537),(965,76170222351147474696445993),(968,10268876852),(970,9002857885867223064628),(980,118211392823449),(982,15384967400829514850324),(984,136349240836228),(1000,983018086854619077424783237124),(1004,131956496638158),(1009,136349710696585),(1014,3468379744108309454855),(1027,1139548160517644476),(1029,25636610142),(1030,1540282755446382614),(1032,3416421),(1033,34156213174253781957345348),(1036,3383607),(1037,1153045213557817503),(1039,3416445),(1042,567611759503734255396903468784800263159852),(1051,3383679),(1053,954847243776589908),(1063,9445746393866908729503),(1070,101715093651496),(1074,169881459138601),(1075,3416405),(1082,127008023134358),(1083,210015110414430),(1084,1139547611433017528),(1086,463926292661051433),(1090,25636610158),(1099,262472003526792244406432153644),(1106,1116976830227316788),(1122,3416373),(1123,1153060607593439420),(1130,3137857),(1142,25636380763),(1149,4612235513113841639501),(1154,716156463458975889),(1155,208915598639164),(1157,3121463),(1161,101165808427141),(1165,3449175),(1166,3137879),(1168,67076517937190),(1170,37783433354950489835978772),(1171,169328817643556),(1175,139102919516319),(1183,1711436585461653596),(1185,436900847075950624),(1186,563003285439946777),(1190,3468379744108309430294),(1191,1711436586065731629),(1194,175928370397209),(1198,15385147558010427047996),(1216,68725651243040),(1227,136903425654868),(1228,139102651064473),(1252,33551491928950896100589612),(1262,14020088513050473963580),(1267,1080990368634101844),(1271,9150521906050125414545),(1272,4612194978517433884692),(1273,131951059410985),(1275,8781650092015765151889),(1277,1720443784515035223),(1289,563003286044246048),(1290,53332421550112),(1293,20804460563),(1305,936845490254913669),(1307,12987016787981436035104),(1309,13134644792563942072388),(1311,1711436585461653564),(1312,18858082336),(1314,208915598639163),(1323,107606942186589563183054925),(1338,10920927381589449711621),(1345,139104865722574),(1348,3800484181232660586504),(1350,3210030734989714432004),(1353,7674638256168252850309),(1367,32988905996310),(1403,1013430876867518624),(1412,36875853429412795251048468),(1413,237502900961340),(1415,32988704538646),(1416,175924612169745),(1417,210015110307927),(1424,118211392823431),(1427,123709487833223),(1428,8892344075504718553248),(1435,1013422626436186257),(1439,1013431976714698905),(1441,1013431975909367967),(1442,170430141210649),(1445,127008022667411),(1453,72544293960510362747142292),(1458,15053034108739421585474),(1462,136349710721158),(1483,123706870472837),(1489,12876304794493026664514),(1494,210014103674967),(1503,828750302635278483),(1504,1711436586065633325),(1510,563012082741321776),(1515,247614304797877565876598923268),(1521,1842030525804879918),(1522,4612149935922680864816),(1525,21476384816),(1526,1657386792527724585),(1534,208915598770235),(1553,10805780496),(1554,13134644792563807584292),(1564,1116980129031184516)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2692197 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x25621481db0e81 0x4bc09580cd0029 0x344058858e802b 0x196454186c3019a) (w 0x4143d4892f0252 0x200c3a080b182d6 0x48c01d807d0ab2 0x3363f887ff0b5e)) (q (w 0x181435580270329 0x189431488c51022 0x41c12181bf04da 0x10a013c7f1019a) (w 0x5e408284410d0a 0xec0138741019b 0x21d2068c183004f 0x2d2c08280b1015a))) (q (q (w 0x1f9c36588030e82 0x9c01d84a50b5e 0x1d32056c0d10ffe 0x1b0c00587b10366) (w 0x2d2c2d5841f15ee 0x5e41e580cd01a2 0xec01380ad042e 0x202005c0270956)) (q (w 0x89c58540279642 0x12bc046803b8536 0x2b608182bc8103 0x1222058c0930015) (w 0x204436081eb0586 0x18f4219842d17c6 0x13243c483670c72 0x59c4aa81990bde)))) (q (q (q (w 0x48c3f587190fbe 0x33624e82430456 0x1c7c3f7871d0fc9 0x1bf2066c0cd01a3) (w 0x1f543ef88790d96 0x33406884af0246 0x157c25781b10976 0x2a058c00b0162)) (q (w 0x23b418d40cd8976 0x3c377832d0c62 0xf043d4869304b6 0x1ee439c8111093a) (w 0x1f541b38be31332 0x1fac12180810bde 0x1b2c3f981990456 0x1f7c25787ef0126))) (q (q (w 0x24c0918081895e 0x4c00580b1019a 0x1efc4cc880081a3 0x1f94049887d0076) (w 0x2c058808101a2 0x2c25f80cd0026 0xbb421b86348017 0xcdc19888128027)) (q (w 0xbb421b80408103 0x2e8c1ff40b18ade 0x20619d8080819b 0xc1ef84310199) (w 0x13ec23b80810412 0x69429185788103 0x10617684370082 0x1fc401a87e70102))))) (q (q (q (q (w 0x1ebc40182e70cb6 0x1c8400587cf0ff2 0x20616d86e0806b 0x15fc00e87e7147e) (w 0x33600587cf0536 0x81c2cc8019055d 0x10a417a40d18536 0x2bc3828673028a)) (q (w 0xe4406187f90196 0x25143ee800b0f9e 0x1a5a065c7210f82 0x91400c81b511aa) (w 0x136427081871612 0xfd420180d10196 0x1f04061839107fa 0xfbc3fc87af019a))) (q (q (w 0x1d042bf85ab0ade 0x1c8400587cf0536 0x2f5a065c7ff006a 0x1eb412e83c50052) (w 0x1f040618391101a 0x246c4ee87e7003a 0x21dc37386e9103e 0xc5428084370caa)) (q (w 0x15fc14d856f0196 0x1f3c3ff8721006a 0xab4085401d8016 0x1f743a0816f0ca2) (w 0x82401ac4290862 0xb9c3f8865b0e42 0x1ffc401800b0f9e 0xa6c04089068197)))) (q (q (q (w 0x2c3e7801d0196 0x14c41df401d8e42 0x32e48e81d28103 0x207c05c85850269) (w 0x1894224820b118a 0x3dc5a28aaf07da 0x2e62b7829b0486 0x2d940fa81190c21)) (q (w 0x2bc41b863f0422 0x17842f488c50b86 0xa6c08e82150bc6 0x200c01a865a815f) (w 0x30c23f40358f9e 0x34614d8a40819b 0x1e0401080230735 0xa6c06680d10236))) (q (q (w 0xff418d83910186 0x3dc3e740218cda 0x2e2011c7210016 0x10d401081630a1e) (w 0x5bc32887c1086e 0x1f741c284290e82 0x7401a87cf0862 0x1ebc3fc87210016)) (q (w 0x185c1428136819b 0x91c4f782590182 0x17402f85b70146 0x1c1401180af019a) (w 0x17cc2f8802102c6 0xe4433683fd0806 0x5bc32887c10186 0x10dc3ee8741070a)))))) (q (q (q (q (q (w 0x1fe43d78431086a 0xa6c21487210f9e 0x86005801d006a 0x200c17380e10e41) (w 0x1d02011c00b0f9e 0xe142d3824102b6 0x196c21280230fba 0x7600e800b1006)) (q (w 0x8400585650f9d 0x1d0200ec721003a 0x200c32d801d014a 0x6fc13840218016) (w 0x3ec01240238486 0x172c0de81e104ae 0xa6c58986ef016a 0x7408882430042))) (q (q (w 0x1b12010c00b0f9e 0x945874035844e 0x23141a881e1124e 0xae431b86391032) (w 0x77a02ec29b0486 0xa6c40f895d0bee 0x17e1fc80bb018a 0x1f0439386cd0d7d)) (q (w 0x28e01087dd003a 0x5e418180b70a25 0x29601087dd003a 0x3b451f890b04dd) (w 0x90c0a687e7014a 0x28c001829b0ffe 0x2c3e7801d00fa 0x30e4181407d820e)))) (q (q (q (w 0x6cc2eb891316da 0x843ee817900fa 0x1fa200ec741003a 0x1f7a010c7230036) (w 0x1c4a03ec7190036 0xdd400740a382ea 0x2be049801c814b 0x90c13786271759)) (q (w 0x3fc00a40cd89f6 0x17ec01640d182d6 0x15da06bc01d0016 0x14b40dd81eb0196) (w 0x6643c480410d4a 0x8ac25d87d309f6 0x12bc3ea802d0f32 0x7c2020c01d0016))) (q (q (w 0x29d426b84db112e 0x1a9400f852d0376 0x13ec0cc8789033a 0x10407884bb0fa6) (w 0x1e643eb86fd084a 0xb425780d70faa 0x8ac00e854d0016 0x12bc2e8401f815e)) (q (w 0x48c00e84af0e32 0x82020c01f015e 0x7c02087f30ad6 0x7e00e84af015e) (w 0x1a241cb82e108bd 0x1864218806100de 0x12bc07987930f76 0x7401680030f86))))) (q (q (q (q (w 0x1ed407b81670016 0x740168003003e 0x33407940218016 0xb400187c3095e) (w 0x52020c01d0016 0x104076873102d6 0xc3e186430292 0x48c00e800b005a)) (q (w 0x1f0c07987b50042 0xb400184af003e 0x1fba00fc00b003a 0xb43ed84af0bfa) (w 0x8600e801f0016 0x1efc010851d0e3d 0xb4001801f1002 0x22a00fc00b003a))) (q (q (w 0x10a431b846f0cee 0x865a282091032 0x1bf410181b10125 0x106088801f003a) (w 0x114c00b841f0041 0x7c37e85a5095e 0xb400180410f7e 0x1c1a010c00b003a)) (q (w 0x169422e80dd090e 0x48c04940418dfa 0x5c01080410f7e 0xc00f84530dfa) (w 0x74257800b005a 0x2c3c580ee802f 0x7e00b857f003a 0x8636584bb0fbd)))) (q (q (q (w 0x2bc00f819f095e 0x83200fc01d002e 0x5c057801f0d96 0x10c43e6401f803a) (w 0x13d418d40418016 0x178c34586a7010a 0x66430183fb093e 0x1040db84bb0fca)) (q (w 0x1f343ed829b02ce 0x7c3f787ab0fea 0x74257800b015e 0x944a64041802e) (w 0x156403e40258fda 0x12bc05780170d96 0x4a2030c041003a 0x1c0c03c8177040a))) (q (q (w 0x127c31c86250952 0x37400d87e50126 0x1843f7871f0536 0x74257804103f2) (w 0x524019401b802e 0xa6c34c40338a9a 0x2bc25d86cb0fbe 0x10600e8017095e)) (q (w 0xc3421a81630171 0x1c7c030c0f70aca 0x3a019c7f50066 0x441c380990c56) (w 0x1a7439f87030116 0x1b4c39381010832 0x2ac39f406f8a9a 0x1bc38f80dd02f2))))))) (q (q (q (q (q (q (w 0x12ec3f283570c72 0x1043e6829b0066 0x2c2a6801b0832 0x189200dc017003a) (w 0x73c13686af00e6 0x1b2c14d8243037e 0xfe405d80c5017a 0x207c49f845a8067)) (q (w 0x1b9c1b482f110ce 0x2f406283210c6a 0x27c4218801313f6 0xfe41c8856f09f6) (w 0x54489883a8027 0x1be398816b0292 0x116426f803517d9 0x10ac217805d01f2))) (q (q (w 0xd6115849d0536 0x32407682f10045 0x9437d8399120a 0x90c3888035024a) (w 0x78405b81bf0e62 0x1eec4328927032e 0x1ee4388806f0536 0x5c00d801d095e)) (q (w 0x24a011c00b0146 0x4c010c4af0042 0x7e40518023003a 0x5c00f849d0016) (w 0x52405b80d08027 0x133438d873b124a 0xe4400e8013098e 0x7e4051802307f2)))) (q (q (q (w 0xcc00b801f0016 0x7c0fc80230042 0x9b2009c017003a 0x90c0df805f0c4a) (w 0x1fbc3ed87bf015e 0x5c00e84af0026 0x1fd403040138036 0x10400b800b0f9a)) (q (w 0x86c25d87e4803f 0x1eac25787ef003e 0x1efc14d80c30fea 0x10400587cd0036) (w 0x1cfa005c01d002e 0x52400a89130cba 0x5638f81790e3e 0x24844f9842902f9))) (q (q (w 0xec0df8be507de 0x12bc3f7856f0486 0x2c00a871f0f56 0x5c020801b0f7e) (w 0x72005c013003a 0x1f52005c00b097e 0xdfc0524013811a 0x5e0448100802b)) (q (w 0x28cc0808069009d 0xfc09e800e8037 0x106420a80110102 0x5400d401182de) (w 0x6e17f8468802b 0x19c200ec0670201 0x984403401f9846 0x151c0e140218016))))) (q (q (q (q (w 0x2c023826104ce 0x109404080208047 0x9600582b48043 0x8600580470041) (w 0x142019c00b0285 0x9c04d40359032 0x2c1ce810f04d2 0x2c20c810e804f)) (q (w 0x1e4413485a28077 0x74201fc00b020a 0x6fc08640418016 0x1fc4027c4fb028e) (w 0x12dc0a687ff094a 0x17605a87c080a3 0x6615e8a370031 0x15a028c4bb00a1))) (q (q (w 0xb202bc00b049a 0x9842d6405f8006 0x2c01b40618016 0xe60058038806f) (w 0x38a033c00b0165 0x2c08f40698016 0x11e005804680df 0x3aa039c00b019d)) (q (w 0x2c0d1407d8016 0x21600581aa8103 0x7da044c00b0391 0x2c130408b8016) (w 0x2660058262811b 0x99204dc00b1149 0x2c03d40a58016 0x2ae005826880f7)))) (q (q (q (w 0xaa057c00b04f1 0x2c3ca402b8016 0x2de00586d08167 0xa9a05cc00b0545) (w 0x2c15440bb8016 0x30e0058a8c817b 0xb3a062c00b0589 0x2c18040c98016)) (q (w 0x33600583328197 0xd32067c00b04a1 0x2c06940d18016 0x35e005826a81a7) (w 0x1e4201ec00b0079 0x2c06d40dd8016 0x38600580e481b7 0x152054c00b0151))) (q (q (w 0x2c1e440558016 0x6005800081c7 0x14a072c00b10b9 0x2c0c440538016) (w 0x3ae00580f481d3 0x88203fc00b00fd 0x2c10040ef8016 0x3ce00581c281e3)) (q (w 0x72005c00b0445 0x7606e812900e2 0x40201ac1bf0069 0x175c48980a1177e) (w 0xf439f817300e3 0x18b40c782b681eb 0xc941ac86ef0c82 0x141c28286090636)))))) (q (q (q (q (q (w 0x3e61fe83f5037e 0x16a07dc81b001d 0x54407d405b883e 0x40e340fb82de) (w 0x18e031880281ff 0x5e407880750255 0x3ea03ac0e501ba 0x38403440fb8eb6)) (q (w 0x1d0405e802680d3 0x64a013c7cf0f82 0x943a140bd8166 0x2ac06e806c81c3) (w 0x40e0b5806d820a 0x614022857d0099 0x11602880850296 0x2340b680ab002a))) (q (q (w 0x2f402b410d925e 0x5202bc0510116 0x56055816d125e 0x27c06f8073002d) (w 0x5c403c86b10712 0xaf407e821d0e0a 0x2542654017820a 0x206401a826d05d6)) (q (w 0x1fc40df80170c6e 0x41c3ee87410956 0x1b43a040178e42 0x1c8400b806d82c2) (w 0x8bc056809c802f 0x39403881710e0a 0xbec04a4071820a 0x1c438a84c90fe2)))) (q (q (q (w 0x1c8403687e70e82 0x5c02887ff0fba 0x1b608387fe802f 0x1c1402280150e81) (w 0x1c6046850f0dc6 0x2ac00680e900d1 0x150c03884290e82 0x23446380a50a72)) (q (w 0xfbc1fc88030132 0x11400a400d8a1e 0x250c50982911006 0x19043488018802b) (w 0x260437086df052a 0x4344014019927e 0x1c1400a84330032 0x16bc00681130e82))) (q (q (w 0x1fe424e806d0a1e 0x1f740b38a150fce 0x1f7400b802b00a2 0x363e78051004e) (w 0x40403e80e900dd 0x24c0064015819a 0xbac06a8272802f 0x6fc1ea83d101da)) (q (w 0x1c7c081873e8033 0x5c00684bf0056 0x9e00681ff00a2 0x14438b87150e31) (w 0xbdc0e58004808b 0x13409680d907a2 0x5dc01c8031034e 0x22c0c581010172))))) (q (q (q (q (w 0x31c02080c90a8e 0x18405b805303d2 0xf406e803f0b5a 0x20425780450176) (w 0x143c006855f002e 0x14400b802b004e 0x9c38a8016800b 0x12bc00287d50fa6)) (q (w 0x1c4a002c051001a 0x1f1400b81750056 0x1f9a002c051000a 0x394390400d80a2) (w 0x9e0658800802f 0x1c42015c09300d9 0x1a0c0024031816a 0x8c27781928073))) (q (q (w 0x1ffc02885750042 0xc3e0802b0e86 0xcc00e4021800a 0xc9c0bb80ed0e82) (w 0x1c8404d85bb0e0a 0x14011c4310752 0x8401c80210056 0x8402e80048043)) (q (w 0x14425f80268043 0x2bc0c940278042 0x7a019c53b03f6 0x12fc38f803d01b6) (w 0x8401580050b76 0x9e0138039004e 0xfe1e0805f132d 0xc401e80dd003d)))) (q (q (q (w 0x9c01f801f8b76 0xe4002802b0042 0x9c0108005007e 0x143c2d780e08043) (w 0x1400187c10042 0x1ac0bb874e804f 0xa4404b80150e0a 0x202c37687630d22)) (q (w 0x1c84006801709b2 0x8400286830862 0x1a0c0114015804e 0x5600a8027000a) (w 0x543e0804b0019 0x32a006c021000a 0x14401080158a1e 0xcc06240178e86))) (q (q (w 0xf406d80d70152 0x1442578093008a 0x16b400680050d06 0x8428780170afe) (w 0x8e049800c802f 0xf0402f838b0352 0x3401080050862 0xe400f4021802e)) (q (w 0x8400b800d000a 0x1f9a002c1f90046 0x11c008400d897e 0x14400687e48023) (w 0x5e03a8004801b 0x5c040807f01e1 0x3a00bc00501ca 0x1fc400d86751652)))))))) (q (q (q (q (q (q (w 0x16438282291512 0x1240558129003a 0x5cc220805501ba 0x1d040f382eb020a) (w 0x5c006800500aa 0x5e0bc80c6801f 0x1400787ff007a 0x1c7c25f8720801f)) (q (w 0x2c42007c0a3001e 0x1c1440c863702c6 0x6fc5cb80ed04e6 0x404239851f0086) (w 0x2ac0b78b430fe2 0x1d042208b270956 0x6e0028385020e 0x17ac40f81f303ad))) (q (q (w 0x1bbc37386410c5a 0x12fc00d800e803b 0x7e27187008037 0x3ea010c01b0e65) (w 0x1f3c01085a9070a 0x1cfc00dc0050036 0x8e00d80868043 0x38c42785690165)) (q (w 0x151c0b780810216 0x1bf44c082910746 0x9e00284410baa 0xd8454983cd02b1) (w 0x1bcc048808f0202 0x58c38180bf022a 0x13e407c83a3004e 0x3c22983530032)))) (q (q (q (w 0x1fbc23b87f50f56 0x157c084800d095e 0x1bf401787bf02de 0x1ffc01084410baa) (w 0x8c00d87cd000a 0x1c840778004801f 0x6e00880048033 0x862d380250cb5)) (q (w 0x221200dc01b0e81 0x20dc3ac82730926 0x70411840239032 0x19bc30482b70c2a) (w 0x199434d8bc114ae 0x45c01186370daa 0x15bc07b800d08ee 0x159421a84370722))) (q (q (w 0x843a14025801e 0x1fc2013c3c1000a 0x1ebc3fc802502fe 0x3c00d87c1004e) (w 0x7f40c940198032 0x2240a9800b01e6 0x1d02013c051008e 0xf04002865b000e)) (q (w 0x8a45f580ea800f 0x241409487050fc6 0x2cfc28580091872 0x261c280dd02e6) (w 0x7c5e08a451391 0xf0c011401f8ade 0x1fc400f86d5006a 0x10d459f83ef0956))))) (q (q (q (q (w 0x342cf859d0852 0x1c3a1856f0f5e 0x6400d87c10e42 0x7e0028385001e) (w 0xebc16b80c30495 0x7cc00483ef075a 0x19043168867103e 0x1400f86ef0dce)) (q (w 0x15bc3d787f90782 0x1c840038743001a 0x6c3a087c10722 0x4fa003c00f0032) (w 0xdc59b8193019e 0x27bc06980eb0272 0x14433a816f172e 0x53c0a080768013))) (q (q (w 0x8e403d813b00ae 0x19d400482350182 0x1c1421484f913ee 0x7542b282eb0b3a) (w 0x1f040dc8385003a 0x15bc3a0816f0022 0x140d680211006 0x4443fc80190782)) (q (w 0x1e007800701ee 0x1a004c547004d 0x363ff8007897e 0x1c00280110e7d) (w 0x1407a871e8033 0x173200ec007001a 0x1cfc27c89f70fb2 0x13fc17587030852)))) (q (q (q (w 0x3dc05381d50aca 0x1eac002801d004a 0x3425787ef0fea 0x643df80030ade) (w 0x13c003c00f000e 0x39c00580a0801b 0x3740758b5b0942 0x140b9808d083e)) (q (w 0x14404280070a1e 0x2c02d87128017 0x2e3a08743000a 0x16ac00281790795) (w 0x28c003850f0afe 0x1f7a005c7210016 0x5a007c051001a 0x1401e80070a1e))) (q (q (w 0x24a00bc00b0146 0x12bc0038017008a 0x18c002400b8016 0x140bd83ca802f) (w 0x1c287857f0b56 0x6600386770e0a 0x253c49f8bfd0105 0x18e441b881f110a)) (q (w 0x1c26c856f0c6e 0x1fe401787c10032 0x1424e80170fce 0xe2a00bc0510016) (w 0x340094019801a 0x1bf407f800508a6 0x5a009c005095e 0x51c3ef401d8126)))))) (q (q (q (q (w 0x1f4200fc051000e 0x2094312860114ea 0x140c28089e70c1a 0xacc0e6829d005e) (w 0x143c002800d099e 0x1c11584d90ea2 0x12bc24e801d003e 0x2c00b80130ade)) (q (w 0x2c01687ce8017 0x1f9c257800e8017 0x1f9c049800d80a2 0x54003400f80a2) (w 0xa42da401380a2 0x286c51d84850cc2 0x23ec316881106da 0x19437786e7045e))) (q (q (w 0x14229859d179a 0x13ec05884d90ade 0x1c34f82f108ee 0x443a040158016) (w 0x6000801a8023 0x64414882131849 0x151c06882d300ce 0x1064023803b076e)) (q (w 0x40028089000e 0x600780130e86 0xec148816f0011 0x1c5426787390832) (w 0x12bc3a180070456 0x4009800f000a 0x272000c0050022 0x196c3f38743002a)))) (q (q (w 0x424e800b0782 0x225a002c09300a2 0x2094373880b0872 0x73414e85030a02) (w 0x1d4438a84cf0566 0xc1c8856f09b2 0x14115800d0032 0x127400580070002)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H4_R1.H1 := by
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
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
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
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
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
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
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
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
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
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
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
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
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
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h14 h15 h27 h28 h32 h44 h52 h58 h59 h60 h63 h64 h78 h91 h100 h108 h116
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u31 := (R u63 (R u32 (R u27 Z1560 27) 32) 63)
  have u96 := (R u32 Z1606 32)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2692197 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4163,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1110 85),(R Z2352 u14 14),Z3509⟩,⟨(R u78 Z287 78),(R (R Z1443 u91 91) u96 96),Z2560,Z3746⟩,⟨Z542,Z1809,(R u63 Z2814 63),Z3913⟩,⟨(R u21 (R u1 Z836 1) 21),Z2051,Z3166,Z4037⟩⟩,⟨⟨(R u1 Z38 1),Z1189,Z2372,Z3570⟩,⟨Z405,(R Z1525 u14 14),(R u116 Z2674 116),Z3780⟩,⟨(R (R Z591 u28 28) u44 44),(R u101 Z1891 101),(R u57 Z2923 57),(R Z3937 u60 60)⟩,⟨Z904,(R u121 Z2100 121),(R (R u63 (R (R Z3236 u31 31) u59 59) 63) u64 64),Z4089⟩⟩,⟨⟨Z88,Z1235,Z2415,Z3619⟩,⟨Z474,Z1659,(R u116 (R u100 Z2692 100) 116),Z3829⟩,⟨(R u78 Z654 78),(R u101 Z1934 101),(R u121 Z2940 121),(R (R Z3978 u15 15) u60 60)⟩,⟨Z946,Z2170,Z3328,(R Z4121 u60 60)⟩⟩,⟨⟨Z158,Z1335,(R Z2459 u64 64),Z3690⟩,⟨Z500,(R u100 Z1751 100),Z2768,Z3879⟩,⟨Z777,Z2009,(R u121 Z3039 121),(R Z4011 u60 60)⟩,⟨(R u21 Z1044 21),(R u37 Z2287 37),Z3432,Z4142⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u21 Z1130 21),Z2356,Z3517⟩,⟨Z331,(R Z1470 u31 31),(R (R Z2567 u52 52) u58 58),Z3758⟩,⟨Z551,(R u100 Z1851 100),Z2829,Z3921⟩,⟨(R u85 (R u65 Z862 65) 85),(R u100 Z2056 100),(R Z3182 u64 64),Z4043⟩⟩,⟨⟨(R u1 Z45 1),(R u32 Z1199 32),Z2382,Z3577⟩,⟨(R u65 Z434 65),(R u78 Z1545 78),(R u116 Z2678 116),Z3787⟩,⟨(R Z613 u108 108),(R u101 Z1898 101),(R u57 Z2927 57),(R Z3963 u15 15)⟩,⟨Z924,Z2117,Z3307,Z4094⟩⟩,⟨⟨(R u1 Z102 1),(R u57 (R u27 Z1248 27) 57),(R Z2429 u127 127),Z3637⟩,⟨(R Z481 u14 14),(R u37 (R u1 Z1678 1) 37),(R u37 (R u21 Z2716 21) 37),Z3835⟩,⟨(R u78 Z716 78),(R u101 Z1941 101),(R u121 Z2945 121),Z3990⟩,⟨Z972,(R (R Z2194 u44 44) u59 59),Z3337,Z4126⟩⟩,⟨⟨(R u100 Z174 100),Z1339,Z2470,Z3710⟩,⟨(R u78 Z504 78),Z1758,Z2777,Z3883⟩,⟨(R u32 Z797 32),Z2025,(R u116 Z3096 116),Z4020⟩,⟨(R u85 Z1066 85),(R u101 Z2316 101),Z3437,Z4146⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1157 85),(R u78 Z2362 78),Z3525⟩,⟨Z344,Z1500,Z2594,Z3762⟩,⟨Z565,(R u116 (R u100 Z1863 100) 116),Z2862,Z3929⟩,⟨Z883,(R u57 Z2067 57),Z3206,(R Z4047 u60 60)⟩⟩,⟨⟨(R u65 Z64 65),Z1205,(R u63 Z2388 63),Z3598⟩,⟨(R u65 Z443 65),(R (R (R Z1602 u91 91) u96 96) u127 127),(R u116 Z2682 116),Z3810⟩,⟨(R Z617 u108 108),(R u37 Z1907 37),(R u121 Z2931 121),(R Z3970 u15 15)⟩,⟨Z929,(R (R Z2141 u44 44) u58 58),Z3317,(R Z4098 u60 60)⟩⟩,⟨⟨(R u65 Z116 65),Z1288,(R Z2434 u127 127),Z3651⟩,⟨Z489,(R u101 (R u65 Z1704 65) 101),(R u101 (R u85 Z2742 85) 101),Z3866⟩,⟨(R u78 Z722 78),(R u37 Z1960 37),(R u121 Z2977 121),Z3998⟩,⟨Z1001,(R Z2217 u108 108),Z3352,Z4131⟩⟩,⟨⟨Z178,(R (R (R u27 Z1365 27) u28 28) u59 59),Z2485,Z3716⟩,⟨Z516,Z1785,Z2796,(R Z3897 u15 15)⟩,⟨Z808,(R u100 Z2042 100),(R u57 Z3111 57),Z4025⟩,⟨(R u21 Z1077 21),Z2330,Z3446,(R Z4151 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u85 Z1170 85),(R u78 Z2368 78),Z3564⟩,⟨Z401,(R u32 Z1511 32),(R (R Z2618 u52 52) u59 59),Z3773⟩,⟨(R Z586 u28 28),(R u37 Z1879 37),(R (R Z2884 u52 52) u64 64),Z3933⟩,⟨Z898,(R u57 Z2080 57),Z3210,Z4085⟩⟩,⟨⟨(R u65 Z69 65),Z1224,(R Z2404 u15 15),Z3615⟩,⟨Z462,(R (R u32 (R (R Z1629 u28 28) u31 31) 32) u64 64),(R u116 Z2686 116),Z3823⟩,⟨(R u78 Z645 78),(R u37 Z1911 37),(R u121 Z2935 121),(R Z3974 u15 15)⟩,⟨(R u27 Z941 27),(R Z2166 u108 108),Z3322,Z4117⟩⟩,⟨⟨Z141,(R (R Z1311 u28 28) u58 58),Z2444,Z3666⟩,⟨(R u78 Z496 78),(R Z1734 u36 36),Z2764,Z3875⟩,⟨Z771,(R u37 Z1972 37),(R u121 Z2981 121),Z4007⟩,⟨(R (R Z1014 u28 28) u52 52),(R Z2221 u108 108),Z3410,Z4136⟩⟩,⟨⟨(R u100 Z185 100),Z1436,Z2511,Z3722⟩,⟨(R u27 Z528 27),(R u100 Z1798 100),Z2806,Z3905⟩,⟨(R u78 Z816 78),Z2046,(R u57 Z3124 57),Z4029⟩,⟨(R u85 Z1106 85),Z2341,Z3496,(R Z4156 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4165 u60 60),(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1111 85),(R Z2353 u14 14),Z3510⟩,⟨(R u78 Z288 78),(R (R Z1445 u91 91) u96 96),(R (R Z2562 u52 52) u58 58),Z3747⟩,⟨Z543,Z1817,(R u63 Z2815 63),Z3914⟩,⟨(R u21 (R u1 Z842 1) 21),Z2052,(R (R Z3179 u58 58) u64 64),Z4039⟩⟩,⟨⟨(R u1 Z39 1),(R u32 Z1191 32),(R u78 Z2373 78),Z3572⟩,⟨Z406,(R u78 Z1532 78),(R u116 Z2675 116),Z3783⟩,⟨Z593,(R u101 Z1894 101),(R u57 Z2924 57),Z3938⟩,⟨Z906,(R u121 Z2102 121),(R u63 (R (R Z3237 u31 31) u59 59) 63),Z4090⟩⟩,⟨⟨(R u1 Z90 1),(R u57 (R u27 Z1239 27) 57),Z2417,Z3620⟩,⟨Z475,(R u37 (R u1 Z1666 1) 37),(R u116 (R u100 Z2693 100) 116),Z3830⟩,⟨(R Z670 u69 69),(R u101 Z1936 101),(R u121 Z2941 121),Z3981⟩,⟨(R u27 Z954 27),Z2188,Z3331,Z4122⟩⟩,⟨⟨(R Z163 u36 36),Z1336,(R (R Z2460 u44 44) u64 64),Z3696⟩,⟨Z501,(R u100 Z1752 100),Z2770,Z3880⟩,⟨(R u32 Z794 32),Z2011,(R u116 Z3083 116),(R Z4012 u60 60)⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2299,Z3433,Z4143⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u21 Z1133 21),Z2358,Z3519⟩,⟨Z333,(R u85 Z1475 85),(R u116 Z2579 116),Z3759⟩,⟨Z556,(R u116 (R u100 Z1854 100) 116),(R Z2853 u127 127),Z3922⟩,⟨(R u85 (R u65 Z868 65) 85),Z2057,(R (R Z3184 u58 58) u64 64),Z4044⟩⟩,⟨⟨Z61,(R u32 Z1200 32),Z2383,Z3578⟩,⟨(R u65 Z437 65),(R u78 Z1546 78),(R u116 (R u100 Z2679 100) 116),Z3789⟩,⟨(R Z614 u108 108),(R u101 (R Z1904 u69 69) 101),(R u57 Z2928 57),(R Z3964 u15 15)⟩,⟨Z926,Z2135,(R (R Z3312 u96 96) u127 127),Z4095⟩⟩,⟨⟨(R u1 Z103 1),(R u57 (R u27 Z1251 27) 57),(R Z2431 u127 127),Z3639⟩,⟨(R Z484 u14 14),(R u101 (R u65 Z1692 65) 101),(R u37 (R u21 Z2719 21) 37),Z3841⟩,⟨(R u78 Z719 78),Z1957,(R u121 Z2973 121),Z3991⟩,⟨(R Z986 u91 91),(R (R Z2195 u44 44) u59 59),Z3339,Z4128⟩⟩,⟨⟨Z175,Z1340,(R Z2482 u108 108),Z3712⟩,⟨Z505,Z1765,Z2778,Z3884⟩,⟨(R u78 Z804 78),Z2031,(R Z3101 u108 108),Z4021⟩,⟨(R u85 Z1068 85),(R u101 Z2317 101),Z3439,Z4148⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u85 Z1158 85),(R u78 Z2365 78),Z3546⟩,⟨(R Z348 u69 69),(R u32 Z1501 32),Z2613,Z3763⟩,⟨Z566,(R (R u100 Z1866 100) u108 108),Z2863,Z3930⟩,⟨Z894,(R u57 Z2070 57),Z3207,Z4081⟩⟩,⟨⟨(R u65 Z65 65),Z1214,(R u63 Z2390 63),Z3604⟩,⟨(R u65 Z446 65),(R (R (R Z1604 u91 91) u96 96) u127 127),(R u116 (R u100 Z2683 100) 116),Z3816⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),(R u37 Z1908 37),(R u121 Z2932 121),(R Z3971 u15 15)⟩,⟨Z930,(R (R Z2143 u44 44) u58 58),Z3318,Z4100⟩⟩,⟨⟨(R u65 Z118 65),Z1293,Z2435,Z3661⟩,⟨(R u78 Z491 78),Z1712,(R u101 (R u85 Z2745 85) 101),Z3868⟩,⟨(R u78 Z723 78),(R u37 Z1961 37),(R u121 Z2978 121),Z4000⟩,⟨(R Z1010 u28 28),(R Z2218 u108 108),Z3353,Z4133⟩⟩,⟨⟨(R u100 Z180 100),(R (R (R (R u27 Z1366 27) u28 28) u31 31) u59 59),(R Z2486 u108 108),Z3718⟩,⟨(R u27 Z520 27),(R Z1787 u36 36),Z2797,Z3899⟩,⟨Z810,(R u100 Z2043 100),(R u57 Z3112 57),Z4026⟩,⟨(R u21 Z1080 21),Z2332,Z3488,Z4152⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1180,Z2369,Z3566⟩,⟨Z402,(R u32 Z1513 32),(R (R Z2619 u52 52) u59 59),Z3775⟩,⟨(R (R Z588 u28 28) u44 44),(R u37 (R Z1888 u5 5) 37),(R (R Z2885 u52 52) u64 64),Z3934⟩,⟨Z899,(R u57 Z2083 57),(R (R u63 (R Z3232 u59 59) 63) u64 64),Z4086⟩⟩,⟨⟨(R u65 Z70 65),(R Z1230 u96 96),Z2409,Z3616⟩,⟨Z463,(R (R u32 (R Z1630 u31 31) 32) u64 64),(R u116 (R u100 Z2687 100) 116),Z3826⟩,⟨(R u78 Z647 78),(R u37 Z1913 37),(R u121 Z2937 121),(R Z3975 u15 15)⟩,⟨Z943,(R Z2167 u108 108),Z3323,Z4118⟩⟩,⟨⟨Z146,(R (R Z1312 u28 28) u58 58),Z2450,Z3668⟩,⟨(R u78 Z497 78),(R Z1735 u36 36),Z2765,Z3876⟩,⟨Z772,(R u101 Z1986 101),(R u121 Z2982 121),Z4008⟩,⟨(R (R Z1015 u28 28) u52 52),Z2222,Z3412,Z4137⟩⟩,⟨⟨(R u100 Z186 100),Z1440,Z2537,Z3724⟩,⟨(R u27 Z532 27),(R u100 Z1799 100),(R u63 Z2811 63),Z3907⟩,⟨(R u78 Z818 78),(R u100 Z2048 100),(R u121 Z3137 121),Z4030⟩,⟨(R u85 Z1107 85),Z2343,Z3500,(R Z4157 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u85 Z1112 85),(R Z2354 u14 14),Z3512⟩,⟨(R u78 Z291 78),Z1447,(R (R Z2563 u52 52) u58 58),Z3752⟩,⟨Z545,(R u100 Z1845 100),(R u63 Z2823 63),(R Z3915 u60 60)⟩,⟨(R u21 (R u1 Z847 1) 21),(R u100 Z2054 100),(R (R Z3180 u58 58) u64 64),Z4041⟩⟩,⟨⟨(R u1 Z43 1),(R u32 Z1193 32),(R u78 Z2374 78),Z3574⟩,⟨(R u1 Z408 1),(R u78 Z1536 78),(R u116 (R u100 Z2676 100) 116),Z3784⟩,⟨Z603,(R u101 Z1895 101),(R u57 Z2925 57),(R Z3961 u15 15)⟩,⟨Z920,(R u121 Z2106 121),Z3302,Z4092⟩⟩,⟨⟨(R u1 Z91 1),(R u57 Z1242 57),Z2421,Z3632⟩,⟨Z479,(R u37 (R u1 Z1672 1) 37),(R u116 Z2695 116),Z3832⟩,⟨(R u78 Z698 78),(R u101 Z1937 101),(R u121 Z2942 121),Z3982⟩,⟨(R u27 Z956 27),(R (R Z2191 u44 44) u59 59),Z3333,Z4124⟩⟩,⟨⟨(R Z164 u36 36),Z1337,(R (R Z2461 u44 44) u64 64),Z3707⟩,⟨(R u78 Z502 78),(R u100 Z1753 100),Z2771,Z3881⟩,⟨Z795,Z2019,(R u116 Z3089 116),Z4014⟩,⟨(R u85 Z1060 85),(R u101 Z2304 101),Z3434,Z4144⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u21 Z1142 21),(R u78 Z2359 78),Z3521⟩,⟨Z334,(R u85 Z1481 85),(R u116 Z2583 116),Z3760⟩,⟨(R Z559 u91 91),(R u116 (R u100 Z1856 100) 116),(R Z2854 u127 127),Z3923⟩,⟨(R u85 (R u65 Z873 65) 85),Z2061,Z3204,Z4045⟩⟩,⟨⟨(R u65 Z62 65),Z1201,(R u63 Z2385 63),Z3579⟩,⟨(R u65 Z440 65),(R Z1548 u96 96),(R u116 Z2680 116),Z3791⟩,⟨(R Z615 u108 108),Z1905,(R (R (R u57 Z2929 57) u58 58) u59 59),(R Z3967 u15 15)⟩,⟨Z927,(R (R Z2138 u44 44) u58 58),(R (R Z3314 u96 96) u127 127),Z4096⟩⟩,⟨⟨(R u1 Z104 1),(R u121 Z1268 121),(R Z2432 u127 127),Z3644⟩,⟨(R u78 Z486 78),(R u101 (R u65 Z1698 65) 101),(R u37 (R u21 Z2720 21) 37),Z3854⟩,⟨(R u78 Z720 78),Z1958,(R u121 Z2975 121),Z3992⟩,⟨Z989,Z2211,Z3341,Z4129⟩⟩,⟨⟨(R u100 Z176 100),(R (R (R (R u27 Z1363 27) u28 28) u31 31) u59 59),(R Z2483 u108 108),Z3713⟩,⟨Z512,Z1782,Z2793,Z3885⟩,⟨(R u78 Z805 78),(R Z2033 u36 36),Z3105,Z4023⟩,⟨(R u85 Z1073 85),Z2325,Z3443,Z4149⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u85 Z1159 85),Z2366,Z3550⟩,⟨(R Z349 u69 69),(R u32 Z1504 32),(R (R Z2615 u52 52) u59 59),Z3764⟩,⟨Z570,(R u37 Z1873 37),(R (R Z2880 u52 52) u64 64),Z3931⟩,⟨Z896,(R u57 Z2074 57),Z3208,Z4082⟩⟩,⟨⟨(R u65 Z67 65),Z1218,(R u63 Z2394 63),Z3613⟩,⟨Z455,(R u32 (R (R Z1627 u28 28) u31 31) 32),(R u116 Z2684 116),Z3817⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u37 Z1909 37),(R u121 Z2933 121),(R Z3972 u15 15)⟩,⟨Z932,(R Z2164 u108 108),Z3319,Z4115⟩⟩,⟨⟨(R u65 Z129 65),Z1305,Z2437,Z3663⟩,⟨(R u78 Z492 78),Z1729,(R u101 (R u85 Z2746 85) 101),Z3873⟩,⟨Z761,(R u37 Z1969 37),(R u121 Z2979 121),Z4002⟩,⟨(R (R Z1011 u28 28) u52 52),(R Z2219 u108 108),Z3359,Z4134⟩⟩,⟨⟨Z181,Z1434,(R Z2487 u108 108),Z3719⟩,⟨Z521,(R Z1788 u36 36),Z2802,Z3900⟩,⟨Z812,(R u100 Z2044 100),(R u63 (R u57 Z3117 57) 63),Z4027⟩,⟨(R u21 Z1083 21),Z2335,Z3489,Z4154⟩⟩⟩,⟨⟨⟨Z35,Z1182,(R u78 Z2370 78),Z3568⟩,⟨Z403,(R u32 Z1515 32),(R Z2620 u59 59),Z3776⟩,⟨(R (R Z589 u28 28) u44 44),(R u101 Z1889 101),Z2900,Z3935⟩,⟨Z901,(R u121 Z2093 121),(R (R u63 (R (R Z3233 u31 31) u59 59) 63) u64 64),Z4087⟩⟩,⟨⟨(R u65 Z71 65),(R Z1233 u96 96),Z2412,Z3617⟩,⟨Z469,(R (R u32 (R (R Z1631 u28 28) u31 31) 32) u64 64),(R u116 (R u100 Z2689 100) 116),Z3827⟩,⟨(R u78 Z648 78),(R u101 Z1932 101),(R u121 Z2938 121),(R Z3976 u15 15)⟩,⟨(R u27 Z944 27),Z2168,Z3325,Z4119⟩⟩,⟨⟨Z149,(R (R Z1314 u28 28) u58 58),(R (R Z2456 u44 44) u64 64),Z3670⟩,⟨(R u78 Z498 78),(R u100 Z1749 100),Z2766,Z3877⟩,⟨Z773,(R u101 Z1995 101),(R u121 Z3027 121),Z4009⟩,⟨(R u116 Z1031 116),Z2276,Z3417,(R Z4138 u60 60)⟩⟩,⟨⟨(R u100 Z187 100),(R (R Z1441 u91 91) u96 96),Z2541,Z3735⟩,⟨(R Z534 u15 15),(R u100 Z1800 100),Z2812,Z3910⟩,⟨Z821,(R u100 Z2049 100),(R u121 Z3138 121),(R Z4031 u60 60)⟩,⟨(R u85 Z1108 85),Z2346,Z3505,Z4159⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1129,(R Z2355 u14 14),Z3515⟩,⟨(R Z296 u69 69),(R u21 Z1455 21),(R (R Z2565 u52 52) u58 58),Z3756⟩,⟨Z547,(R u116 (R u100 Z1847 100) 116),(R u63 Z2824 63),(R Z3919 u15 15)⟩,⟨(R u21 (R u1 Z849 1) 21),(R u100 Z2055 100),(R (R Z3181 u58 58) u64 64),Z4042⟩⟩,⟨⟨(R u1 Z44 1),(R u32 Z1197 32),(R u78 Z2375 78),Z3575⟩,⟨Z429,(R u78 Z1543 78),(R u116 Z2677 116),Z3786⟩,⟨Z612,(R u101 Z1896 101),(R u57 Z2926 57),(R Z3962 u15 15)⟩,⟨Z923,(R u121 Z2109 121),Z3304,Z4093⟩⟩,⟨⟨(R u1 Z92 1),(R u57 Z1245 57),Z2426,Z3635⟩,⟨(R Z480 u14 14),(R u37 (R u1 Z1677 1) 37),(R u37 (R u21 Z2710 21) 37),Z3833⟩,⟨(R u78 Z700 78),(R u101 Z1939 101),(R u121 Z2944 121),Z3984⟩,⟨Z959,(R (R Z2193 u44 44) u59 59),Z3334,Z4125⟩⟩,⟨⟨Z172,Z1338,Z2464,Z3708⟩,⟨(R u78 Z503 78),Z1755,Z2776,Z3882⟩,⟨(R u32 Z796 32),Z2020,(R u116 Z3093 116),Z4017⟩,⟨(R u85 Z1061 85),(R u101 Z2310 101),Z3436,(R Z4145 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u85 Z1156 85),Z2361,Z3524⟩,⟨Z335,(R u85 Z1487 85),Z2592,Z3761⟩,⟨(R Z564 u91 91),(R u116 (R u100 Z1860 100) 116),Z2859,Z3927⟩,⟨(R u85 (R u65 Z875 65) 85),Z2064,Z3205,Z4046⟩⟩,⟨⟨(R u65 Z63 65),(R u32 Z1202 32),Z2387,Z3591⟩,⟨(R u65 Z441 65),(R (R (R Z1601 u91 91) u96 96) u127 127),(R u116 (R u100 Z2681 100) 116),Z3792⟩,⟨(R Z616 u108 108),(R u37 Z1906 37),(R u121 Z2930 121),(R Z3968 u15 15)⟩,⟨Z928,(R (R Z2140 u44 44) u58 58),(R (R Z3315 u96 96) u127 127),(R Z4097 u60 60)⟩⟩,⟨⟨(R u65 Z115 65),(R u121 Z1271 121),(R Z2433 u127 127),Z3645⟩,⟨Z488,(R u101 (R u65 Z1703 65) 101),(R u101 (R u85 Z2736 85) 101),Z3861⟩,⟨(R u78 Z721 78),(R u37 Z1959 37),(R u121 Z2976 121),Z3996⟩,⟨Z990,Z2214,Z3351,(R Z4130 u60 60)⟩⟩,⟨⟨(R u100 Z177 100),(R (R (R (R u27 Z1364 27) u28 28) u31 31) u59 59),(R Z2484 u108 108),Z3715⟩,⟨(R u27 Z515 27),Z1784,Z2794,Z3886⟩,⟨(R u78 Z807 78),(R Z2034 u36 36),(R u63 (R u57 Z3106 57) 63),Z4024⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2329,Z3445,Z4150⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u85 Z1169 85),Z2367,Z3563⟩,⟨Z400,Z1507,(R (R Z2616 u52 52) u59 59),Z3769⟩,⟨Z576,(R u37 Z1875 37),(R (R Z2881 u52 52) u64 64),Z3932⟩,⟨Z897,(R u57 Z2076 57),Z3209,Z4084⟩⟩,⟨⟨(R u65 Z68 65),Z1220,(R u63 Z2399 63),Z3614⟩,⟨Z459,(R (R u32 (R (R Z1628 u28 28) u31 31) 32) u64 64),(R u116 (R u100 Z2685 100) 116),Z3821⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R u37 Z1910 37),(R u121 Z2934 121),(R Z3973 u15 15)⟩,⟨Z936,(R Z2165 u108 108),Z3321,Z4116⟩⟩,⟨⟨Z139,(R (R Z1310 u28 28) u58 58),Z2439,Z3665⟩,⟨Z495,Z1732,Z2753,Z3874⟩,⟨Z763,(R u37 Z1970 37),(R u121 Z2980 121),Z4004⟩,⟨(R (R Z1013 u28 28) u52 52),(R Z2220 u108 108),Z3401,Z4135⟩⟩,⟨⟨(R u100 Z182 100),Z1435,(R u57 Z2490 57),Z3721⟩,⟨(R u27 Z522 27),(R u100 Z1796 100),Z2803,Z3901⟩,⟨(R u78 Z814 78),Z2045,(R u63 (R u57 Z3118 57) 63),Z4028⟩,⟨(R u85 Z1104 85),Z2340,Z3495,Z4155⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u32 Z1187 32),(R u78 Z2371 78),Z3569⟩,⟨Z404,Z1518,Z2646,Z3778⟩,⟨(R (R Z590 u28 28) u44 44),(R u101 Z1890 101),(R u116 Z2903 116),Z3936⟩,⟨Z903,(R u121 Z2096 121),(R (R u63 (R (R Z3234 u31 31) u59 59) 63) u64 64),Z4088⟩⟩,⟨⟨Z87,(R Z1234 u96 96),Z2413,Z3618⟩,⟨Z473,(R (R u32 (R Z1632 u28 28) 32) u64 64),(R u116 (R u100 Z2690 100) 116),Z3828⟩,⟨(R u78 Z651 78),(R u101 Z1933 101),(R u121 Z2939 121),(R Z3977 u15 15)⟩,⟨(R u27 Z945 27),(R Z2169 u108 108),Z3327,Z4120⟩⟩,⟨⟨Z155,Z1326,(R (R Z2458 u44 44) u64 64),Z3689⟩,⟨Z499,(R u100 Z1750 100),Z2767,Z3878⟩,⟨Z775,(R u101 Z1999 101),(R u121 Z3028 121),Z4010⟩,⟨Z1036,(R u37 Z2278 37),Z3427,Z4141⟩⟩,⟨⟨(R u78 Z284 78),(R (R Z1442 u91 91) u96 96),Z2548,Z3742⟩,⟨Z539,Z1808,Z2813,Z3911⟩,⟨Z830,(R u100 Z2050 100),Z3158,Z4032⟩,⟨(R u85 Z1109 85),Z2350,Z3508,(R Z4162 u60 60)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
