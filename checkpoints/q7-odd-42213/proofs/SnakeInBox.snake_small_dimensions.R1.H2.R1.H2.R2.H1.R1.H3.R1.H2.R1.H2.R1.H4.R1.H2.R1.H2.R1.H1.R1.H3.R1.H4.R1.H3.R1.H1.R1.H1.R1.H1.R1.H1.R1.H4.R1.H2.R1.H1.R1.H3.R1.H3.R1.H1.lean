import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1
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
private def s2753178 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3441021) (lf 57349) (lf 57349)) (lf 10920940888539839889416) (lf 6241787981) (lf 139104127590573)) (node (node (lf 24740957888517) (lf 1335403) (lf 24740957888517) (lf 24740957888517)) (lf 3288719401) (lf 186922681647172) (lf 2072701)) (node (node (lf 14429905047) (lf 16913031292) (lf 14429905047) (lf 14429905047)) (lf 8254906427) (lf 139103322218653) (lf 3211543)) (node (lf 10805813393) (lf 680003) (lf 1876069) (lf 3342667))) (node (node (node (lf 4630585349) (lf 9664225296) (lf 4630585349) (lf 4630585349)) (lf 1433763) (lf 15906480269) (lf 131407143362735)) (node (node (lf 82209907429028706310520840) (lf 126455112319016) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 3691421747) (lf 122060220809414) (lf 1720444884831944766)) (node (node (lf 1270064576834273307) (lf 15772336214) (lf 1270064576834273307) (lf 1270064576834273307)) (lf 68723570860061) (lf 69825364451415) (lf 3424553)) (node (lf 29139809902597) (lf 14295801989) (lf 13208364209916567371846) (lf 3293533))) (node (node (node (lf 4764917767) (lf 13087506460) (lf 4764917767) (lf 4764917767)) (lf 11879686309) (lf 16040845519) (lf 811091)) (node (node (lf 14161207443) (lf 16644472884) (lf 14161207443) (lf 14161207443)) (lf 1387141674136125476) (lf 9224371956933029675162) (lf 141304359002337)) (node (node (lf 10537361549) (lf 139653278580836) (lf 10537361549) (lf 10537361549)) (lf 851282596235411612) (lf 17114587355) (lf 3506485)) (node (lf 8412526037914533249156) (lf 15503777927) (lf 57731273498665) (lf 3359079))) (node (node (node (lf 9731907719) (lf 12215148598) (lf 9731907719) (lf 9731907719)) (lf 7449468967) (lf 1728595) (lf 140754200363192)) (node (node (lf 14295474309) (lf 14228676692) (lf 14295474309) (lf 14295474309)) (lf 828762948696850582) (lf 68725718556701) (lf 3416479)) (node (lf 999887088542466190) (lf 140200551833775) (lf 141302345490653) (lf 3506497)) (node (lf 100616656707719) (lf 745549) (lf 909419) (lf 3482023)))) (node (node (node (node (lf 1204357) (lf 3359103) (lf 1204357) (lf 1204357)) (lf 128104447402121) (lf 7315497029) (lf 1135037413930401964)) (node (node (lf 95118293082253) (lf 16912449571) (lf 95118293082253) (lf 95118293082253)) (lf 401453) (lf 14832804037) (lf 1711436585126035516)) (node (node (lf 14429642887) (lf 123159530176596) (lf 14429642887) (lf 14429642887)) (lf 12685107355) (lf 9298167940976811344076) (lf 3293467)) (node (lf 1335331) (lf 1728707) (lf 13134568226422340206660) (lf 3473749))) (node (node (node (lf 11074084997) (lf 125353990062096) (lf 11074084997) (lf 11074084997)) (lf 1925307) (lf 6376005711) (lf 1144045712696787118)) (node (node (lf 114910844690577) (lf 138549740404776) (lf 114910844690577) (lf 114910844690577)) (lf 3691405331) (lf 999917328870719638) (lf 141304358985951)) (node (node (lf 14698127515) (lf 125359358771296) (lf 14698127515) (lf 14698127515)) (lf 4094009373) (lf 12913288357382577635406) (lf 3162411)) (node (lf 55528894275589) (lf 125908377182341) (lf 13208364209366475784230) (lf 3408225))) (node (node (node (lf 13355786375) (lf 125354795368476) (lf 13355786375) (lf 13355786375)) (lf 12684992677) (lf 6510223439) (lf 2056419)) (node (node (lf 1482899) (lf 13087719478) (lf 1482899) (lf 1482899)) (lf 1499191) (lf 53332555816989) (lf 141304291885280)) (node (node (lf 12684894365) (lf 138553901154406) (lf 12684894365) (lf 12684894365)) (lf 4228341815) (lf 17114587343) (lf 3424567)) (node (lf 56628003282983) (lf 8486466157489704943750) (lf 136904835916005) (lf 3506535))) (node (node (node (lf 9731907717) (lf 1597603) (lf 9731907717) (lf 9731907717)) (lf 11879702671) (lf 6107619411) (lf 8389615675)) (node (node (lf 47832446984211) (lf 15033983072) (lf 47832446984211) (lf 47832446984211)) (lf 12416639157) (lf 105181121531399715324264476) (lf 3383707)) (node (lf 999903581216882830) (lf 4228358193) (lf 141302345474257) (lf 3227973)) (node (lf 127005338427527) (lf 12175328519692063703106) (lf 1958123) (lf 3391859)))) (node (node (node (node (lf 1335431) (lf 3473791) (lf 1335431) (lf 1335431)) (lf 8560118009301034123400) (lf 14027432133) (lf 7449927727)) (node (node (lf 918828892453707908) (lf 98967321215016) (lf 918828892453707908) (lf 918828892453707908)) (lf 401425) (lf 52232641372183) (lf 1153060609606910172)) (node (node (lf 1515671) (lf 15772319828) (lf 1515671) (lf 1515671)) (lf 12550824091) (lf 9298154428528259072156) (lf 3522845)) (node (lf 811043) (lf 46734412128261) (lf 1062977070778040516) (lf 3408215))) (node (node (node (lf 1351813) (lf 138548129792016) (lf 1351813) (lf 1351813)) (lf 4094042157) (lf 7449862223) (lf 1657385143260479568)) (node (node (lf 7674638256168252850312) (lf 13087703092) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12282388627) (lf 8255135771) (lf 141304358756543)) (node (node (lf 1286173) (lf 16644833376) (lf 1286173) (lf 1286173)) (lf 68723570810909) (lf 123710025162959) (lf 3309867)) (node (lf 99517145063557) (lf 56630687883271) (lf 131407143297191) (lf 3539297))) (node (node (node (lf 13355901063) (lf 16644276252) (lf 13355901063) (lf 13355901063)) (lf 15906349229) (lf 15101206735) (lf 1859763)) (node (node (lf 14295670931) (lf 125356540198966) (lf 14295670931) (lf 14295670931)) (lf 1396146124410372118) (lf 53332555767885) (lf 3187075)) (node (node (lf 10805797015) (lf 16912449643) (lf 10805797015) (lf 10805797015)) (lf 8523341871) (lf 53332690051105) (lf 3440955)) (node (lf 56628540203047) (lf 14027366537) (lf 136904835915945) (lf 3309933))) (node (node (node (lf 11342520453) (lf 14362632278) (lf 11342520453) (lf 11342520453)) (lf 16040452263) (lf 14295916691) (lf 114248139091603012690067514)) (node (node (lf 1237139) (lf 15436636262) (lf 1237139) (lf 1237139)) (lf 16711622839) (lf 139103053766869) (lf 3326217)) (node (lf 6509830173) (lf 175926021685296) (lf 1153045214564941984) (lf 3227975)) (node (lf 8486285992611741450374) (lf 1695939) (lf 8389501029) (lf 3187075)))) (node (node (node (node (lf 873787397950718084) (lf 9663963152) (lf 873787397950718084) (lf 873787397950718084)) (lf 1433773) (lf 15906480325) (lf 69826438291503)) (node (node (lf 13892722831) (lf 116559507521576) (lf 13892722831) (lf 13892722831)) (lf 97318457409680) (lf 1540282755446259734) (lf 1153060608667254972)) (node (node (lf 1515657) (lf 123159664394326) (lf 1515657) (lf 1515657)) (lf 4094124085) (lf 69825498701915) (lf 3227943)) (node (lf 1859747) (lf 14295867589) (lf 1062977070777794724) (lf 3539287))) (node (node (node (lf 1543577607) (lf 92369446043676) (lf 1543577607) (lf 1543577607)) (lf 7315234853) (lf 14027448463) (lf 1657384043480219696)) (node (node (lf 1237139) (lf 125356405981236) (lf 1237139) (lf 1237139)) (lf 33538661834789) (lf 14832853147) (lf 1153061709118423230)) (node (node (lf 10478164998020239958042) (lf 15301697636) (lf 10478164998020239958042) (lf 10478164998020239958042)) (lf 139100906021021) (lf 15101321423) (lf 3375413)) (node (lf 125905692565637) (lf 15503843527) (lf 1071984270166769830) (lf 3391845))) (node (node (node (lf 22541129293831) (lf 11275624488) (lf 22541129293831) (lf 22541129293831)) (lf 3288719399) (lf 14027432081) (lf 17181909224)) (node (node (lf 1482885) (lf 16644489270) (lf 1482885) (lf 1482885)) (lf 100617327796375) (lf 53332555702301) (lf 3293443)) (node (node (lf 14966546583) (lf 16913465468) (lf 14966546583) (lf 14966546583)) (lf 12819325111) (lf 1585320401457348640) (lf 3375425)) (node (lf 88859811120685952352403462) (lf 127556637982856) (lf 15638241449) (lf 3375473))) (node (node (node (lf 1384585) (lf 15302156388) (lf 1384585) (lf 1384585)) (lf 8781505959783715618958) (lf 8043744303020015894674) (lf 17114816731)) (node (node (lf 1499287) (lf 1925315) (lf 1499287) (lf 1499287)) (lf 16711622825) (lf 139103322218709) (lf 3457297)) (node (lf 15100813469) (lf 175925887369248) (lf 6913040483) (lf 3195211)) (node (lf 57727112241189) (lf 1925339) (lf 8389500973) (lf 3342715))))) (node (node (node (node (node (lf 155653) (lf 3473789) (lf 155653) (lf 155653)) (lf 10920940892388331929608) (lf 7315529805) (lf 130307497500845)) (node (node (lf 9887797112474236461060) (lf 1925283) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 401455) (lf 1531274456545771588) (lf 1711436586065690716)) (node (node (lf 14429642899) (lf 17046683715) (lf 14429642899) (lf 14429642899)) (lf 8254873627) (lf 139103053717709) (lf 3293463)) (node (lf 15100813469) (lf 811075) (lf 59930162520133) (lf 3375445))) (node (node (node (lf 4630618117) (lf 116557896908816) (lf 4630618117) (lf 4630618117)) (lf 1532079) (lf 8707854109071898083468) (lf 140203773255855)) (node (node (lf 82209907429036952849055752) (lf 11275165736) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 3959857203) (lf 122060220809366) (lf 1720444884026638398)) (node (node (lf 1270064576834265106) (lf 16644751446) (lf 1270064576834265106) (lf 1270064576834265106)) (lf 4094074925) (lf 69825364418639) (lf 3457321)) (node (lf 55528894308389) (lf 15369543813) (lf 13208364209916567371814) (lf 3211615))) (node (node (node (lf 4765048839) (lf 116558702215196) (lf 4765048839) (lf 4765048839)) (lf 12685025453) (lf 16040714383) (lf 811059)) (node (node (lf 12013756563) (lf 138550545711156) (lf 12013756563) (lf 12013756563)) (lf 169328817643556) (lf 1810525) (lf 141304358969569)) (node (node (lf 12684861595) (lf 15435915366) (lf 12684861595) (lf 12684861595)) (lf 1135011022429913260) (lf 140202699579599) (lf 3522869)) (node (lf 8412526040113556504708) (lf 127008023109831) (lf 7047274537) (lf 3408231))) (node (node (node (lf 11342520455) (lf 548899) (lf 11342520455) (lf 11342520455)) (lf 7449600047) (lf 5839167571) (lf 2056315)) (node (node (lf 14295670941) (lf 14362001475) (lf 14295670941) (lf 14295670941)) (lf 855785096552431766) (lf 68725718491165) (lf 3449251)) (node (lf 999903581619568790) (lf 17114325175) (lf 141302345490641) (lf 3522881)) (node (lf 127005875314855) (lf 647235) (lf 876643) (lf 3506545)))) (node (node (node (node (lf 1335429) (lf 3383707) (lf 1335429) (lf 1335429)) (lf 8560118009301034123428) (lf 5167947789) (lf 1957999)) (node (node (lf 112710479126669) (lf 16912769148) (lf 112710479126669) (lf 112710479126669)) (lf 3288670225) (lf 120960574963908) (lf 141304224768221)) (node (node (lf 14429905047) (lf 125358553464916) (lf 14429905047) (lf 14429905047)) (lf 16845873339) (lf 8265136760400524181660) (lf 3391773)) (node (lf 303139) (lf 1859779) (lf 13134568226422340206628) (lf 3490133))) (node (node (node (lf 13221568645) (lf 126453501706256) (lf 13221568645) (lf 13221568645)) (lf 1053944579064430754) (lf 7449747535) (lf 7449976913)) (node (node (lf 6493974569610265067656) (lf 139649252048936) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12282405043) (lf 1794139) (lf 141304358985919)) (node (node (lf 120407060603027) (lf 126458870415456) (lf 120407060603027) (lf 120407060603027)) (lf 8389107757) (lf 123710025195735) (lf 3195179)) (node (lf 88255274378863047984037892) (lf 8412670172895966150788) (lf 131407277777095) (lf 3473761))) (node (node (node (lf 11208351879) (lf 126454307012636) (lf 11208351879) (lf 11208351879)) (lf 11611185293) (lf 6510223437) (lf 2056403)) (node (node (lf 1745043) (lf 116560447045686) (lf 1745043) (lf 1745043)) (lf 34638307581975) (lf 68725718605909) (lf 141304291852512)) (node (node (lf 14832345229) (lf 139653412798566) (lf 14832345229) (lf 14832345229)) (lf 8523341883) (lf 9371954918371161194702) (lf 3473719)) (node (lf 30239321546759) (lf 14027382981) (lf 15638257893) (lf 3539303))) (node (node (node (lf 9731907717) (lf 14227767331) (lf 9731907717) (lf 9731907717)) (lf 16040468655) (lf 5839151123) (lf 8523833435)) (node (node (lf 47832446984199) (lf 15301640259) (lf 47832446984199) (lf 47832446984199)) (lf 136901614297269) (lf 123709890978005) (lf 3178761)) (node (lf 1318945) (lf 4228358177) (lf 141302345375905) (lf 3260741)) (node (lf 127005875298439) (lf 1695949) (lf 1925347) (lf 3539315)))) (node (node (node (node (lf 1597575) (lf 3506559) (lf 1597575) (lf 1597575)) (lf 8560118009301034107016) (lf 14832771277) (lf 8523735119)) (node (node (lf 1171471) (lf 100066832859176) (lf 1171471) (lf 1171471)) (lf 97318524493969) (lf 1540282755446358086) (lf 1153060609606910140)) (node (node (lf 12416458903) (lf 16644735060) (lf 12416458903) (lf 12416458903)) (lf 16845856923) (lf 9298167940976408625308) (lf 3178789)) (node (lf 1351843) (lf 55531042021381) (lf 1062977070778040484) (lf 3424599))) (node (node (node (lf 1613957) (lf 139647641436176) (lf 1613957) (lf 1613957)) (lf 3288702989) (lf 14027448519) (lf 1657385143260479536)) (node (node (lf 7674638256168252833928) (lf 116560312827956) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12550824083) (lf 104576584825608357357961242) (lf 140203773386943)) (node (node (lf 51129505521691) (lf 138553498501216) (lf 51129505521691) (lf 51129505521691)) (lf 68723570745373) (lf 140202833862871) (lf 3326251)) (node (lf 125906229469349) (lf 12027664488512300269574) (lf 1071984270166999238) (lf 3195235))) (node (node (node (lf 13356032135) (lf 138548935098396) (lf 13356032135) (lf 13356032135)) (lf 15906218125) (lf 14027448465) (lf 1728691)) (node (node (lf 1286277) (lf 126456051843126) (lf 1286277) (lf 1286277)) (lf 1396149973036613654) (lf 68725987057749) (lf 3195139)) (node (node (lf 12819112091) (lf 16913358972) (lf 12819112091) (lf 12819112091)) (lf 69823216705591) (lf 53332689952801) (lf 3277117)) (node (lf 56628540137479) (lf 127557309087940) (lf 15638257833) (lf 3342701))) (node (node (node (lf 11342585993) (lf 15033172003) (lf 11342585993) (lf 11342585993)) (lf 12819226767) (lf 14698602707) (lf 17114833147)) (node (node (lf 12282159251) (lf 876611) (lf 12282159251) (lf 12282159251)) (lf 12416622761) (lf 121510733455517) (lf 3178765)) (node (lf 6509830161) (lf 175926021685280) (lf 1153045214564843680) (lf 3293511)) (node (lf 8486322024707295297670) (lf 1794255) (lf 7315693645) (lf 3219847)))) (node (node (node (node (lf 1089541) (lf 92368640737296) (lf 1089541) (lf 1089541)) (lf 1417379) (lf 13758931085) (lf 110621361574202983892762670)) (node (node (lf 11745222791) (lf 117659019165736) (lf 11745222791) (lf 11745222791)) (lf 97318457376912) (lf 12617996332616565440534) (lf 2089087)) (node (node (lf 101165808402568) (lf 125358687682646) (lf 101165808402568) (lf 101165808402568)) (lf 4094124061) (lf 53332690001999) (lf 3309863)) (node (lf 1351717) (lf 15369609413) (lf 1892455) (lf 3391835))) (node (node (node (lf 2617319431) (lf 98966515908636) (lf 2617319431) (lf 2617319431)) (lf 7315365933) (lf 14966972615) (lf 1007715)) (node (node (lf 1269907) (lf 126455917625396) (lf 1269907) (lf 1269907)) (lf 1387141674136125476) (lf 14967070875) (lf 1153061708313116862)) (node (node (lf 85837127663781805736280076) (lf 15772450916) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 139100905971885) (lf 17114603743) (lf 3391797)) (node (lf 125906229436549) (lf 13893165191) (lf 1071983720075411622) (lf 3424613))) (node (node (node (lf 22541129293829) (lf 12080021539) (lf 22541129293829) (lf 22541129293829)) (lf 4228259887) (lf 123709085556881) (lf 140754200363192)) (node (node (lf 1745029) (lf 138550679928886) (lf 1745029) (lf 1745029)) (lf 105015642742935) (lf 68725987057693) (lf 3318163)) (node (node (lf 12819062927) (lf 17047683198) (lf 12819062927) (lf 12819062927)) (lf 140200551866551) (lf 12986944728738600452128) (lf 3408193)) (node (lf 100617059377319) (lf 127557309087880) (lf 16712016041) (lf 3408241))) (node (node (node (lf 1155085) (lf 15435874339) (lf 1155085) (lf 1155085)) (lf 1450033) (lf 1744981) (lf 17114816699)) (node (node (lf 1761431) (lf 2031683) (lf 1761431) (lf 1761431)) (lf 1116994424628740264) (lf 123709890928797) (lf 3391763)) (node (lf 1319057) (lf 1597507) (lf 106993846205060452603936802) (lf 3244363)) (node (lf 26940786663433) (lf 1053962173398220994) (lf 68726792429645) (lf 3375485))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3506557) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 10920940892388331913224) (lf 5436448781) (lf 139104127393965)) (node (node (lf 9887797121270329483268) (lf 2031651) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 3288703017) (lf 186923151433796) (lf 1711436586065690684)) (node (node (lf 118209782145171) (lf 17047249022) (lf 118209782145171) (lf 118209782145171)) (lf 94905178124558541550665754) (lf 139103053717661) (lf 3162395)) (node (lf 123705863938193) (lf 1614019) (lf 55531981545509) (lf 3391829))) (node (node (node (lf 4630814725) (lf 117657408552976) (lf 4630814725) (lf 4630814725)) (lf 1925295) (lf 1695823) (lf 1144045712696983758)) (node (node (lf 114908697043081) (lf 15771959336) (lf 114908697043081) (lf 114908697043081)) (lf 3557187603) (lf 118211594469526) (lf 14093884496544365527102)) (node (node (lf 10537361555) (lf 138552827412566) (lf 10537361555) (lf 10537361555)) (lf 4094074909) (lf 12913153249393756520526) (lf 3506473)) (node (lf 55528088969221) (lf 125908377247941) (lf 13208337187768711561254) (lf 3318163))) (node (node (node (lf 10134560903) (lf 117658213859356) (lf 10134560903) (lf 10134560903)) (lf 11879686285) (lf 8781650092566125265038) (lf 679987)) (node (node (lf 14161240211) (lf 139650057355316) (lf 14161240211) (lf 14161240211)) (lf 12416622771) (lf 53332555817045) (lf 141304224751841)) (node (node (lf 14832345243) (lf 15772467302) (lf 14832345243) (lf 14832345243)) (lf 1135011022429847708) (lf 14967038159) (lf 3359031)) (node (lf 1368103) (lf 118211393151111) (lf 7047258153) (lf 3424615))) (node (node (node (lf 1122439) (lf 1597475) (lf 1122439) (lf 1122439)) (lf 11879702695) (lf 6107603027) (lf 8523849851)) (node (node (lf 954862087519223940) (lf 14362894422) (lf 954862087519223940) (lf 954862087519223940)) (lf 855784546461073558) (lf 105181121531399715726983196) (lf 3514795)) (node (lf 999903581619568782) (lf 17114325167) (lf 123710025113761) (lf 3547567)) (node (lf 127004935774343) (lf 745551) (lf 1007723) (lf 3539313)))) (node (node (node (node (lf 1597573) (lf 3408255) (lf 1597573) (lf 1597573)) (lf 8560081976655523119240) (lf 7315628109) (lf 8523735143)) (node (node (lf 112711552966797) (lf 17046683683) (lf 112711552966797) (lf 112711552966797)) (lf 401449) (lf 1761367) (lf 141304224653533)) (node (node (lf 118209782145159) (lf 126458065109076) (lf 118209782145159) (lf 118209782145159)) (lf 12819325083) (lf 9298167940976811344028) (lf 3440925)) (node (lf 319523) (lf 1613893) (lf 13134550210374361710628) (lf 3539285))) (node (node (node (lf 1155205) (lf 15771762704) (lf 1155205) (lf 1155205)) (lf 1417261) (lf 6375989319) (lf 7449976881)) (node (node (lf 7674566190327676371080) (lf 100067638165556) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12550840499) (lf 6376104027) (lf 141304358887647)) (node (node (lf 14698111123) (lf 15033262176) (lf 14698111123) (lf 14698111123)) (lf 8389107741) (lf 140202833862875) (lf 3244331)) (node (lf 99517413531813) (lf 1630279) (lf 128108608413863) (lf 3490145))) (node (node (node (lf 13355835527) (lf 10469859356) (lf 13355835527) (lf 13355835527)) (lf 15906218149) (lf 53331750395921) (lf 2056371)) (node (node (lf 12147990675) (lf 117659958689846) (lf 12147990675) (lf 12147990675)) (lf 1396149973036711974) (lf 51133398294557) (lf 141304157634784)) (node (node (lf 121508719730829) (lf 2031723) (lf 121508719730829) (lf 121508719730829)) (lf 4228309039) (lf 1843297) (lf 3506487)) (node (lf 56628540153895) (lf 13356277897) (lf 128108608659625) (lf 3211625))) (node (node (node (lf 11342520453) (lf 14228414548) (lf 11342520453) (lf 11342520453)) (lf 12819226791) (lf 14430150867) (lf 8523833403)) (node (node (lf 1252030384766599174) (lf 15302418532) (lf 1252030384766599174) (lf 1252030384766599174)) (lf 12416639145) (lf 139103322218715) (lf 3211529)) (node (lf 2214830097) (lf 4094042145) (lf 1153045214564942032) (lf 3293509)) (node (lf 6715398561535624495238) (lf 1679555) (lf 2056427) (lf 3252619)))) (node (node (node (node (lf 1335443) (lf 3539327) (lf 1335443) (lf 1335443)) (lf 385069) (lf 15906513101) (lf 8523735087)) (node (node (lf 9731956871) (lf 11274838056) (lf 9731956871) (lf 9731956871)) (lf 97318390276241) (lf 1540282755446358038) (lf 1153060609606779068)) (node (node (lf 12416376969) (lf 138552693194836) (lf 12416376969) (lf 12416376969)) (lf 9224227824150620029082) (lf 1826911) (lf 3227941)) (node (lf 1368227) (lf 11953868503918561476612) (lf 1044961022799544484) (lf 3473751))) (node (node (node (lf 13221798021) (lf 10469269532) (lf 13221798021) (lf 13221798021)) (lf 7315267629) (lf 14966989007) (lf 1657385143260282928)) (node (node (lf 1204243) (lf 117659824472116) (lf 1204243) (lf 1204243)) (lf 6863008549520194945170) (lf 14967087323) (lf 1153061709118554334)) (node (node (lf 51129505521677) (lf 139653010145376) (lf 51129505521677) (lf 51129505521677)) (lf 95509714816837451367415836) (lf 15101321431) (lf 3457325)) (node (lf 125905424130181) (lf 12027736546106338197510) (lf 1071984270166999206) (lf 3342691))) (node (node (node (lf 7305658333200028598407) (lf 139648446742556) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 8707709976289488437388) (lf 123709085573265) (lf 137454121795762)) (node (node (lf 1482909) (lf 12214689846) (lf 1482909) (lf 1482909)) (lf 11437260579116744491030) (lf 53332555767837) (lf 3227907)) (node (node (lf 12819112087) (lf 17046683755) (lf 12819112087) (lf 12819112087)) (lf 69823216672815) (lf 53332555735073) (lf 3211583)) (node (lf 88858040197222780681601030) (lf 114362498449544) (lf 16712016101) (lf 3285391))) (node (node (node (lf 1187977) (lf 15033720928) (lf 1187977) (lf 1187977)) (lf 16040583343) (lf 14430134419) (lf 16980599003)) (node (node (lf 14429642899) (lf 1925187) (lf 14429642899) (lf 14429642899)) (lf 136901614280873) (lf 139103053766813) (lf 3293453)) (node (lf 1319069) (lf 1441185969645944864) (lf 1153045214430625952) (lf 3342663)) (node (lf 1384489) (lf 1925327) (lf 7315693613) (lf 3277179)))) (node (node (node (node (lf 872488965) (lf 98965710602256) (lf 872488965) (lf 872488965)) (lf 1532077) (lf 15906611405) (lf 140203773452495)) (node (node (lf 13892706439) (lf 123156577386536) (lf 13892706439) (lf 13892706439)) (lf 97318323159184) (lf 118211661586583) (lf 1720444884832075870)) (node (node (lf 1269787) (lf 126458199326806) (lf 1269787) (lf 1269787)) (lf 8389107771) (lf 69825498701911) (lf 3375401)) (node (lf 29140078370853) (lf 13758931077) (lf 57731273252903) (lf 3195229))) (node (node (node (lf 4764803079) (lf 100066027552796) (lf 4764803079) (lf 4764803079)) (lf 7315234829) (lf 16040714439) (lf 1007699)) (node (node (lf 1466515) (lf 12080472116) (lf 1466515) (lf 1466515)) (lf 169328817643570) (lf 14698569883) (lf 1148555359906676926)) (node (node (lf 10478164998020038606860) (lf 16644866148) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 139100905971869) (lf 140202699612375) (lf 3424565)) (node (lf 6641602578041397330052) (lf 15503909063) (lf 1908841) (lf 3457381))) (node (node (node (lf 1188959098322862084) (lf 12080930868) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 7449485359) (lf 15101206673) (lf 17181909176)) (node (node (lf 1745077) (lf 139650191573046) (lf 1745077) (lf 1745077)) (lf 855785096552530086) (lf 68725718556749) (lf 3326211)) (node (node (lf 14966546575) (lf 139654889193596) (lf 14966546575) (lf 14966546575)) (lf 17114325179) (lf 1585320401457250336) (lf 3440961)) (node (lf 96218610196615) (lf 127557309071496) (lf 1925227) (lf 3441009))) (node (node (node (lf 15944059559941) (lf 15436374118) (lf 15944059559941) (lf 15944059559941)) (lf 3288719401) (lf 1531274456545771588) (lf 16846119099)) (node (node (lf 12282159239) (lf 2031811) (lf 12282159239) (lf 12282159239)) (lf 8254890043) (lf 139103322218701) (lf 3490067)) (node (lf 1843361) (lf 565315) (lf 15504023779) (lf 3260747)) (node (lf 10920688686960707141640) (lf 1679437) (lf 110016824868412175078228012) (lf 3391869))))) (node (node (node (node (node (lf 1106053) (lf 3539325) (lf 1106053) (lf 1106053)) (lf 101716705222823) (lf 6241755205) (lf 1067481769849749676)) (node (node (lf 86321394720901) (lf 2031779) (lf 86321394720901) (lf 86321394720901)) (lf 26941055115281) (lf 14832804051) (lf 1711436586065559612)) (node (node (lf 12282159239) (lf 117661971955796) (lf 12282159239) (lf 12282159239)) (lf 12819341499) (lf 139103053652125) (lf 3277083)) (node (lf 15100813457) (lf 1630403) (lf 57731139018789) (lf 3424597))) (node (node (node (lf 1122437) (lf 123154966773776) (lf 1122437) (lf 1122437)) (lf 1532067) (lf 5436465223) (lf 1076488969238724782)) (node (node (lf 114910844559501) (lf 16644374568) (lf 114910844559501) (lf 114910844559501)) (lf 3959873587) (lf 122060220711062) (lf 141304358985967)) (node (node (lf 12550643867) (lf 139652339056726) (lf 12550643867) (lf 12550643867)) (lf 8389107765) (lf 12913288357932669026382) (lf 3522857)) (node (lf 55528894341157) (lf 125907840311429) (lf 13208364209916567142438) (lf 3375457))) (node (node (node (lf 11208302727) (lf 123155772080156) (lf 11208302727) (lf 11208302727)) (lf 15906250925) (lf 1712209) (lf 1666398938913718322)) (node (node (lf 1286291) (lf 12214362166) (lf 1286291) (lf 1286291)) (lf 846777897163571364) (lf 68725987057755) (lf 141304291885304)) (node (node (lf 10805813389) (lf 16644882534) (lf 10805813389) (lf 10805813389)) (lf 1564735) (lf 17114587351) (lf 3408183)) (node (lf 30239724216359) (lf 127008023044231) (lf 1621353597059760168) (lf 3457383))) (node (node (node (lf 11342520455) (lf 1335363) (lf 11342520455) (lf 11342520455)) (lf 12819243183) (lf 5704933395) (lf 8389615707)) (node (node (lf 1237015) (lf 15033172035) (lf 1237015) (lf 1237015)) (lf 101717107974313) (lf 105181121531399715726917660) (lf 3547567)) (node (lf 999903581619536014) (lf 1144019321196298414) (lf 141302345490593) (lf 3178821)) (node (lf 127005875364007) (lf 745539) (lf 1941739) (lf 3359091)))) (node (node (node (node (lf 1204359) (lf 3441023) (lf 1204359) (lf 1204359)) (lf 8560118005452542083208) (lf 7315496973) (lf 7449927759)) (node (node (lf 918828891648401540) (lf 17046986878) (lf 918828891648401540) (lf 918828891648401540)) (lf 3288670225) (lf 47834326425623) (lf 141304224653501)) (node (node (lf 1237129) (lf 14227955796) (lf 1237129) (lf 1237129)) (lf 16845889723) (lf 9298167940976811278492) (lf 3490077)) (node (lf 417827) (lf 55531042086981) (lf 13134568226422339960868) (lf 3359063))) (node (node (node (lf 11074117765) (lf 16644177936) (lf 11074117765) (lf 11074117765)) (lf 3288703013) (lf 7449731143) (lf 7315529777)) (node (node (lf 7674638247921714299016) (lf 12080144436) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12550856883) (lf 8255152219) (lf 141304358887615)) (node (node (lf 981886983818403986) (lf 15772418144) (lf 981886983818403986) (lf 981886983818403986)) (lf 33538661785629) (lf 15101321435) (lf 3260715)) (node (lf 125905692598437) (lf 56630687948871) (lf 127008828350631) (lf 3514795))) (node (node (node (lf 11208417415) (lf 15771861020) (lf 11208417415) (lf 11208417415)) (lf 12684992653) (lf 6510223377) (lf 1859795)) (node (node (lf 14295474323) (lf 123157516910646) (lf 14295474323) (lf 14295474323)) (lf 1396149973036711958) (lf 68725718605853) (lf 3162371)) (node (node (lf 8117414157133615939724) (lf 2031851) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 8523341879) (lf 53332690051153) (lf 3522871)) (node (lf 56627600613383) (lf 14027382921) (lf 16712016103) (lf 3178861))) (node (node (node (lf 1122437) (lf 14362001443) (lf 1122437) (lf 1122437)) (lf 11745419407) (lf 14698586323) (lf 8255135803)) (node (node (lf 1252047976952643590) (lf 15435874371) (lf 1252047976952643590) (lf 1252047976952643590)) (lf 136901614297257) (lf 123709890977949) (lf 3293449)) (node (lf 53328528777233) (lf 1441185969645944864) (lf 1013431976714698912) (lf 3211591)) (node (lf 8486322024707362447522) (lf 1794253) (lf 1941613) (lf 3449251)))) (node (node (node (node (lf 1597587) (lf 85771570872336) (lf 1597587) (lf 1597587)) (lf 10994736881380318609442) (lf 14832738501) (lf 69826438291535)) (node (node (lf 11745239183) (lf 13087604776) (lf 11745239183) (lf 11745239183)) (lf 97318457409704) (lf 1540278906820018198) (lf 1139548160517701820)) (node (node (lf 1515681) (lf 139652204838996) (lf 1515681) (lf 1515681)) (lf 1548349) (lf 53332690034775) (lf 3211559)) (node (lf 1466531) (lf 11953940561512599404548) (lf 1062975421309026468) (lf 3490135))) (node (node (node (lf 1105927) (lf 10940022812) (lf 1105927) (lf 1105927)) (lf 4094009381) (lf 16040730831) (lf 1657385142991847472)) (node (node (lf 10109185075051814371347) (lf 123157382692916) (lf 10109185075051814371347) (lf 10109185075051814371347)) (lf 1482805) (lf 16846135515) (lf 1153061709118554302)) (node (node (lf 51131384602653) (lf 126459138850916) (lf 51131384602653) (lf 51131384602653)) (lf 139100906021045) (lf 140202833862863) (lf 3522861)) (node (lf 125906229502117) (lf 14430101703) (lf 1044962122311188646) (lf 3375461))) (node (node (node (lf 1122313) (lf 11274616867) (lf 1122313) (lf 1122313)) (lf 1433647) (lf 15101206733) (lf 141303956185273)) (node (node (lf 1745053) (lf 15772074038) (lf 1745053) (lf 1745053)) (lf 101717107957927) (lf 68725987057741) (lf 3252619)) (node (node (lf 14966841505) (lf 17047576702) (lf 14966841505) (lf 14966841505)) (lf 11732696719070832541742) (lf 1585320401457348688) (lf 3350935)) (node (lf 88859811084653856798556166) (lf 1044949476048404616) (lf 136904835899561) (lf 3342703))) (node (node (node (lf 11342585993) (lf 15301640227) (lf 11342585993) (lf 11342585993)) (lf 16040452239) (lf 14698569875) (lf 16980598971)) (node (node (lf 1237127) (lf 1597547) (lf 1237127) (lf 1237127)) (lf 16711622837) (lf 123709890928845) (lf 3408145)) (node (lf 10805813393) (lf 175926021586976) (lf 1859683) (lf 3162443)) (node (lf 26940786663461) (lf 1794243) (lf 8389501005) (lf 3309947)))) (node (node (node (node (lf 2483101701) (lf 100065222246416) (lf 2483101701) (lf 2483101701)) (lf 1925293) (lf 14832738445) (lf 140203773452463)) (node (node (lf 927837190414786694) (lf 125355600674856) (lf 927837190414786694) (lf 927837190414786694)) (lf 1466419) (lf 122609976533143) (lf 1720444884832075838)) (node (node (lf 1270046982634954770) (lf 14362173526) (lf 1270046982634954770) (lf 1270046982634954770)) (lf 68723570860085) (lf 69825498701903) (lf 3408169)) (node (lf 55528357437477) (lf 15369674949) (lf 61029808136231) (lf 3277149))) (node (node (node (lf 2617434119) (lf 10469531676) (lf 2617434119) (lf 2617434119)) (lf 90673421238059478307602444) (lf 13893165199) (lf 1007667)) (node (node (lf 1728659) (lf 15772057652) (lf 1728659) (lf 1728659)) (lf 169328347856932) (lf 16846119067) (lf 141304359002361)) (node (node (lf 10478164998020239958028) (lf 138553766936676) (lf 10478164998020239958028) (lf 10478164998020239958028)) (lf 139100905906333) (lf 14967070935) (lf 3473717)) (node (lf 8412490009117514285188) (lf 14430036103) (lf 7047274597) (lf 3539301))) (node (node (node (lf 9731907719) (lf 12214255651) (lf 9731907719) (lf 9731907719)) (lf 4228243495) (lf 1008921229322190992) (lf 16712007864)) (node (node (lf 12147990661) (lf 14227767363) (lf 12147990661) (lf 12147990661)) (lf 855785096552530070) (lf 51132995575837) (lf 3350935)) (node (lf 855771900466610318) (lf 12819292335) (lf 1585320401323032608) (lf 3473729)) (node (lf 127005338443943) (lf 647245) (lf 893035) (lf 3457393))) (node (node (node (lf 24740957921293) (lf 1925155) (lf 24740957921293) (lf 24740957921293)) (lf 26941189333009) (lf 186923151433810) (lf 9372081034554964132026)) (node (node (lf 14429642887) (lf 16912449603) (lf 14429642887) (lf 14429642887)) (lf 4228341787) (lf 123709890863261) (lf 3522835)) (node (lf 15100813457) (lf 581699) (lf 8634112179769926238370) (lf 3293515)) (node (lf 10920940892388331929636) (lf 5436448837) (lf 139104127590605) (lf 3416479))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x124a338c5e50ce1 0xb7a4afc3af0a36 0x199435049618556 0x2596231849492c7) (w 0x11124b3c63d0d41 0x9ac29c816700a2 0x174c1eb496984ce 0x25b63ff87b892d7)) (q (w 0x202c3c7496f8fb6 0x25ce405874492e3 0x1ea44bac7ff0ff9 0x25e62ac868312ef) (w 0xd544bdc1c70599 0x1c4c39681ab042e 0x1b3c36a86d10dae 0x9dc04f497d800a))) (q (q (w 0x260632885b492ff 0xb3a4c1c60d0d3d 0x1d344c2c6a10c7e 0x1e5c37186e5101e) (w 0x14bc1fd49878f26 0xa8416749898a72 0x263633986909317 0x128a4c7c46308fd)) (q (w 0x202c404499181f6 0x624cac7fb1327 0x129a4cbc0f101ee 0x1f6a4ccc531076e) (w 0x18c4341899b92ea 0xac4157812e933b 0x268635f898c933f 0x268e46088c3118a)))) (q (q (q (w 0x46a4d2c2f50cbd 0x15e42d049a782fa 0x1c2e3ff870a9353 0xbe44d5c5db0cc1) (w 0x26be46186c5135b 0x26c63c7880b0f05 0x1de24d9c7ff0eb5 0x19cc34a49b58fe6)) (q (w 0x26e640587a6936f 0x26f62ae89bb9012 0x1f9e37487e70c8d 0x26fe17982f7114d) (w 0x1caa4e0c7ef0e79 0x1f843ca49c38fe6 0x1f543be49c58f8e 0x1ce24e3c3e90e0e))) (q (q (w 0xd8c17149c992e6 0x27361b182de9397 0x1ea44e7c7ff0f09 0x274e2ec859093a3) (w 0x124c4dcc9b90f1d 0x275e1de85b693ab 0x1d844ecc7af0f59 0x27761ba89db8aba)) (q (w 0x48a4efc9b30e75 0xafa091c4b10606 0x1292258c6e10e76 0x1fbc3c349e1877a) (w 0x4fc241870d13c7 0x279629a84a28e1b 0x23024f3c3990915 0x26fe4df889105f2))))) (q (q (q (q (w 0x129a4f4c6730d25 0x27b62a389eb877e 0x27aa4f7c34f0d41 0x202c3ac49f18a66) (w 0x27d636089b693e7 0x3b24fbc80b0ff5 0x25cc3ac40ed8e02 0x27e60ba815e8e03)) (q (w 0xdbc3ae89c10585 0x214417c883893f7 0x20ec06e884293fb 0x28060ba816093ff) (w 0xafa501c7450599 0x1a741ab4a058542 0x22421abc63f0546 0x282644c8a0781ba))) (q (q (w 0x1f04505c80b0fb1 0x197a507c637141b 0x3744894a118bb6 0x1b6c3814a139182) (w 0x1c0e372870e8db7 0x1c3e48a80dd1185 0x285646280dd122d 0x1dfa50bc7a70ab9)) (q (w 0x85c1f487310f4a 0x286e1df80189433 0x1cce10b86df0e65 0xb8a50ec9670925) (w 0x190c2c64a1f83c2 0x288e2a389909443 0x354512c0d71165 0xf6a4ffc9ff144f)))) (q (q (q (w 0x8aa514c3d90822 0x1ffc39d4a2b8482 0x221c47e8018945b 0xbb417c88d891fb) (w 0x28c61788892945f 0x28ce3c587af0e81 0x28de2408a35857e 0x1f843c44a398542)) (q (w 0x28f62408a3b8f7a 0x27442af4a3f8b1a 0x290e1df84a49483 0x20221adc35b0455) (w 0x277c1bc49f393e6 0x291e3d7878a948b 0x129250dc3871435 0x6541074a498ca6))) (q (q (w 0x17bc34c4a4b8326 0x293e29589ea949b 0x1f02528c535094d 0x29563db8a539016) (w 0x1a8252bc2f91155 0x194c1704a598cd6 0x297633a84c094b7 0x85a52fc6450901)) (q (w 0x14ec2b947318e62 0xbe44984a6182fa 0x282c4044a63913a 0x299625c85709417) (w 0x842533ca0b0d3d 0x1302534c5d303ca 0x1682095c4770256 0x1252535c6e90f82)))))) (q (q (q (q (q (w 0x1b843a34a6d92ce 0x265a537c73b059e 0x29c607d887111ca 0x265a539c4db027d) (w 0x218253ac8e110da 0x29de0ca819705c2 0x2002380c70106e5 0x1fbc4004a799382)) (q (w 0x29f653c868694f7 0x68c1468a450585 0x29fe2f88688948b 0x249c35f892509b6) (w 0x1d6c4008373069e 0x1cec39e86e10dc6 0x78c46682a1057a 0x2a04522889a9503))) (q (q (w 0x36c06580189503 0xc945404a83870e 0x1654422891b02e2 0x22d4019803101a6) (w 0x277c15e4a8185ee 0x6405d815e950b 0x9bc08881171502 0xbe417881ed04da)) (q (w 0xa341bc4a81832a 0x2a260b58378950f 0x46a545c16f0ab5 0x5ec0b34a8d80ea) (w 0x2a462c9890a951f 0x1af2549c9730ff5 0x2a562a38a230c96 0xd3c3438a930599)))) (q (q (q (w 0xbdc4594a978cca 0xbc417b88ac9533 0x2a7617888ca9537 0x27ba345c68b0ca9) (w 0xd3c1664a9f8a2a 0x2a8e3ac83729543 0x2a9606980c70031 0x1c061a787010599)) (q (w 0xdcc553c9b30ff9 0x1cec3ff871e9553 0x171415d81ff1557 0x1d72556c1a3051a) (w 0x2aa557c7210fde 0x57c41188430282 0x15c0b5817302e2 0xb440fe837901ce))) (q (q (w 0x1b843a2871f0eb6 0xaec39c873b0dd2 0x12ec2a541418542 0x59c0af843b1563) (w 0x14c0ca8a829567 0x2ad654283789507 0x287255bc39f0b29 0x1b8c372880f0f2e)) (q (w 0x147416687490e9a 0x1fbc3c94a1d869e 0x2ae6249880f0f27 0x287431f864513de) (w 0x19cc35a4a1d8a3a 0x203c3f787489577 0x2af635082cd0e93 0x1cb455fc7ed0da9))))) (q (q (q (q (w 0x9343044ac1800a 0x84a561c5910b2a 0x2b163048247049a 0x1c82563c33b0455) (w 0xcdc56347218fde 0x1455f877a866f 0x193435e4abf87d2 0x1b843fe8686958f)) (q (w 0x2b2e4bb86869593 0x1dea566c2a10575 0x14742494acf8fda 0x1ba63748a0295a3) (w 0x280e09484f50981 0xb32569c5ff0b21 0xa841664ad58c86 0xce419f822a95af))) (q (q (w 0x2b6e0d1858c95b3 0x59c0b0830d06cd 0x1b7636f86dc95bb 0x1ee423e86410b11) (w 0x164236fc6e10f0a 0x1e5a3dcc47d071a 0x2b863a68adf8f5e 0x1714571c1a303fd)) (q (w 0x2b9e157822a95cb 0x11fa574c34f15ad 0x25dc2af4aeb89aa 0x27564ea855892ef) (w 0xaf2576c9d10ab1 0x17c44684aef864e 0x2bce231849295e3 0xdca57acaa90d0d)))) (q (q (q (w 0x2be615e8af793be 0x22e257dc3bd1169 0x17bc2f88591064e 0x156257ec6830d0e) (w 0x26e42ac4acb9596 0x99410381ec95ff 0x2c0633d822a840f 0xc9c1bc8aa70d09)) (q (w 0x2c1657082d09607 0x2c1e19385f90d09 0x2a42584c62d0d09 0x1cec15d819b0346) (w 0xde42f7875b0dc2 0x128a548c3271606 0x17c45814b0b8a7e 0x113c2ae4b0d851a))) (q (q (w 0x2c462f88682961f 0x11fa589c9e31001 0x1e2c58ac6870c7a 0x1d0437186e51002) (w 0x1b54002473d8e7a 0x1e1c23f46d58dae 0xaf440086450dc6 0x2b4236bc73d0d0e)) (q (w 0x1b8e231847f1362 0x6f258bc12702c5 0x2b9c16f4b19806a 0xb1a58dc19503ce) (w 0x1b9c3934b1d8556 0x1d3e373874e8e4f 0x1d0a58fc1df0455 0x2b0410b4b218dce))))))) (q (q (q (q (q (q (w 0x2c8e39e82bc9583 0x1cb410b4b258c7e 0x2c9e589847e8e5b 0x1dec1f44b298d06) (w 0x2cae55386888ef7 0x1ff423e863d0d0d 0x1f7a596c6e10f0a 0x2cbe3d587df8fc2)) (q (w 0x1af2598c55f0c72 0x1afc4a04b338a2a 0x4a42604b35927e 0x2b9259bc6790a82) (w 0x25b438f4b39851a 0x18e437387e49677 0x30c15a46e78ec6 0x2a8431f89ee8187))) (q (q (w 0x2cfe1758b1c967b 0x258218ac1270629 0x18042c94b4185d6 0x2d1631f86a09687) (w 0x134423e4b479542 0x1b4436780049693 0x1b843c2847e8d9f 0x2d2e3ad83788da3)) (q (w 0x214a5a6c7850dc2 0x171449f4b4f95d6 0x2d4e3f0872296a3 0x125a5aac4d50ab1) (w 0xd8c35e4b57960a 0x2c025adc51516b3 0x198c5994b018bda 0x1ff43d686870ab2)))) (q (q (q (w 0x1d6c3b086e10dca 0xe3457e46e586f2 0x118c26989d495fb 0x1ff457e847c9667) (w 0x150435e4afd8f0a 0x15343644b5d8cf2 0x17bc31e87b896bf 0x29fc34486871236)) (q (w 0x21523dcc7fd0f0a 0x2b4253fc83d143a 0x1ada57fc51d15fe 0x6541034b618ce6) (w 0x2d8e2318ad0840f 0x2baa3c2c9b30f09 0x21524d9c325169a 0x135441e4b6595d6))) (q (q (w 0x2da622383dc96cf 0x2dae370873b0579 0x125a5b6c3a90b29 0xd3c57a4b6f8c8a) (w 0xc9c3424b718cca 0x85c4e187a296e7 0xd1c0738ab29387 0x1a1a5bac2cd05a2)) (q (w 0x1ff45bbc2bd0c7e 0x1c12370c6e10e76 0x26e42ae47058fe2 0x39c0b3473b8932) (w 0x226c28e88aa8ffb 0x2dee1ae86bc96f3 0x2df6402874116ed 0x1afc4628a1d15f5))))) (q (q (q (q (w 0x71454d82f71186 0x19642d6865f075a 0x13544294afb8b5a 0x1a603480ac96ff) (w 0x2e0626a817510a5 0x16b45c1c2f10cbd 0x2e1e405871c970b 0xa845ba47458e8a)) (q (w 0x2e260ba8a7e96eb 0x2bcc24b85150ff9 0x2dd43a687af0f2e 0x249c231854d075a) (w 0x5ac4d98b888ffb 0x245c14684630ffa 0xeb4455892711ba 0x16bc1c38a808ffb))) (q (q (w 0x196432f8053077a 0x2a9453f49b38b5a 0x1e3c405878315d6 0x2874465846316c6) (w 0x1ff41c383ad1366 0x7b4137826d1506 0xbe435f8053032a 0xef42d686590cbe)) (q (w 0x1e3e0e28afb170a 0x14c1c381951549 0x26ce14588308ffb 0x118c26a8a4115d5) (w 0x22a41468ab49483 0x236c150865f05f2 0x1ff44298171064a 0x16b457d8b850f1e)))) (q (q (q (w 0x1ff617c865e8f1f 0x46a53fc2f90cc1 0x2bee03a8a8182f6 0xaea591c3311645) (w 0x1cf41604af795ee 0x1e3c3408b5e8583 0x2dd623684a296bf 0x2e2618983110ca9)) (q (w 0x1e2e3c587af16f9 0x18be344862f06f1 0x26d61f489b50f45 0x1e1c23e84650a52) (w 0x20041ee87ef071a 0x113c412862f00ea 0x157c22384290896 0x247c47184d30ab2))) (q (q (w 0x1a604380688c5f 0x18bc0b88aa51089 0x1ee43ff875b0f52 0x14c1c38195064e) (w 0x19ec5bd462f89a6 0x1e1e137809e8cf7 0x2c422c8b5d07f5 0x894132826f04da)) (q (w 0x1e2c23f47b980ea 0x5823c5c78f09a6 0x1a400c8997024a 0x1a621d8433087e) (w 0x1a6c31784630f15 0xc9c2d685af16be 0xe1c034462f8f1e 0x1ebc3b0837880d3)))))) (q (q (q (q (q (w 0xde23c5c55f0f5a 0x2b8424b47ad8516 0x1a441142d585aa 0x5ac0b881731086) (w 0x16541cd83fa80d3 0x242c034819b132f 0xa345568a910282 0xc9c1c381c51132)) (q (w 0x7b413682250542 0x2a0c02981950592 0x9b435e86630cf2 0xbe410381ed04de) (w 0x16bc2d68053032a 0x1e3c3178b5f0b62 0x1a62d6865f0592 0x2a72548c5ad0cbd))) (q (q (w 0x18bc0348a911506 0x66c2a0899680d3 0xa3455681411216 0x2a0c46588990542) (w 0x81c0f6822504de 0x6540e282f105f2 0xc9c31785af0b5a 0x10ec5af86b10f1e)) (q (w 0x1a6029838700d2 0x1c8c34287e11005 0xc9c5568b390c7e 0x1a432f41418be2) (w 0x9b454a40698b5a 0x197c17882f903da 0x2d7c0348053032a 0x197a034c5b10b5a)))) (q (q (q (w 0x5d441d420785ee 0x134c0b586e5065a 0x1af43318afc8c5f 0x2ccc3d485150ffe) (w 0x134c22781730abe 0x1ee440e46e588c6 0x22cc1dc862f0dca 0x2874462828d1506)) (q (w 0x26fc45a81ed04da 0xbc454d82f705f2 0xe1c1d68195038a 0x16c42d785ad00a6) (w 0x197c1de80690f1e 0x5ec41940698b5a 0x1b9650586328c5f 0x185414087238d3a))) (q (q (w 0x1ee607c82de8f1f 0x14744cbc66513dd 0x16b40348658943b 0x2a0e2d6865880d3) (w 0x6f2548c5350add 0x16442ca80290c06 0xadc22b839b07ba 0x164a552c65f05f2)) (q (w 0x2bf63048ac31632 0x8640a08941154a 0xbc417c81ed1156 0x14c0ca81c50cbe) (w 0xadc362895d12ae 0x1a449a85af0b5a 0x81c4624aa59506 0x11f2552c5ad154a))))) (q (q (q (q (w 0x1bc1ee4b199626 0x16542c881bd082a 0x5044948afd0736 0x24bc0ca81c5116e) (w 0x7fa57ec1f51266 0x81c57e4b338e4e 0x6545c281ed0432 0x1afc2d785ad00a6)) (q (w 0x2a94361806903ea 0x298c32f45af9506 0x2a9436180690b5a 0x2c8a2d7c5af1506) (w 0x202c3db4a6389c2 0x1ee617887b89017 0xafc541c6430b15 0x1fbc3a187bb154b))) (q (q (w 0x1d0e40388010eca 0x1a92533ca670c65 0x1682352c5a10c76 0x183434e4afd8c82) (w 0x2d76270847e9647 0x18da404c80b1011 0x1fbc407480b9416 0x17242be85b69417)) (q (w 0x29ee53d87ba96bf 0x12825bdc031167d 0x12925c2c4730a56 0x2e360828b8b88ea) (w 0x26c64b289b108fd 0x1f025c7c53b0d71 0x175432f49f793ee 0x138459386869723)))) (q (q (q (w 0xab40df82c6964f 0x14c1704b93843a 0x10f43144b9580a2 0x185c30c8a18972f) (w 0x2e6632085a48c33 0x18cc5cdca0d0b41 0x2e7e2be85b4973b 0x1f725d0c5cf0cbd)) (q (w 0x1f763e286330fde 0xb7c5d1c26d03e1 0x168a5d2c65314b6 0x11c08d47dd8fba) (w 0xb7c5ca8ba2974f 0x2e8e08084a505c2 0x15e430685f10fb9 0x2eae4b786329753))) (q (q (w 0x190c3d787c90b49 0x18ec2d047978f2e 0x125c3cb82d4975b 0x57c297812e8f2f) (w 0x2ec622b8574975f 0x1fbc3dd4bb389fa 0x2ed651d85888f77 0x1f125dbc5ef0d25)) (q (w 0x22fc4c44a0b9416 0x1f843e349899162 0x2ee629a85728f8f 0x2e8c5ddc10114ed) (w 0x14ac27785709747 0x1f065c387c0977b 0x120a5c3c5f10d09 0x16b41704bbf9466)))))))) (q (q (q (q (q (q (q (w 0x1ef25e0c101094a 0x9c08d47bd8fc2 0x2f0e2e4865e804f 0x7b25cccb99092d) (w 0xb6e13682db009e 0x24325e2c69312a5 0x99c5154bc78c1a 0x3545ae88509457)) (q (w 0x2f2e02485b69793 0x2f36341899b0c71 0x164c5e7c651058d 0x2f4e20a857497a3) (w 0x125eac4210121 0x19945e646dd8dba 0x2f6629984a697af 0xd6a5edc09702cd))) (q (q (w 0x1384343435b86c2 0x1adc13882dc97bb 0xb825efc67306c2 0x2f86155896104da) (w 0xdd45f1c9f30d45 0x15e42d14be58c1a 0x2fa61e083da97cf 0x2f925f5c5330945)) (q (w 0xd1c1714bed851a 0x1a8c5f8c1c517df 0x2fd6306863297e7 0x1a1a3b1c7650ec5) (w 0x2f7c19b4bf78cca 0x2fc32a4bf98556 0x2ff602782dc97f7 0x1f125ffca0b0d45)))) (q (q (q (w 0xb245dd47c58fde 0x2eee21983dc8fdf 0xdd24d8c4631361 0xf52600c5f11656) (w 0x2b3c3b44c03875a 0x27323b4c39707d2 0x165a567c2ab01f2 0x1ae2602c6910c92)) (q (w 0x2c06580822b06ba 0x1e1a4bfc44312fd 0x65416d47878096 0x7be0ca81ee85b7) (w 0x19fa15ac1970569 0x17a4312467f8bda 0xf261c383c88c4b 0x15fa313c5e90c4d))) (q (q (w 0xe2423c457f8716 0xeae1c283aa88f3 0x7ca0f6c19503d9 0x6540f841f3832a) (w 0x18a62f4862883e3 0x1822303c5e70c0d 0x64c0df46098bce 0x6f60c981bc837f)) (q (w 0x70a0e0c1930381 0xc4406141c38326 0x2b3e1748ace8187 0x2e5a515c1931455) (w 0x177c2fe4b978bd2 0x7560c681d48bfb 0x75a0ecc18d03b1 0xdf41cb41d7831a))))) (q (q (q (q (w 0xece1bf83b2872f 0xe521dac37f0769 0x178430d439586fa 0x15ee2f1857a8c37) (w 0x27b20d5c18b0355 0x19c53449ed8212 0x301e1778a1094d3 0x2e4a562c5e71589)) (q (w 0x16fc5d44b93844e 0x18662f086189753 0x2e8a4b4c26912d1 0xa841ab4ba38592) (w 0x25f60c5897c86af 0x1236cc6d90009 0x1bec05b40058da6 0x1bee37e80b68da7))) (q (q (w 0x85a05bc6ff016d 0x1cac10b46fd8e52 0x85e39782168dff 0x8fa394c735047d) (w 0x1d44182423f8e6e 0x1cae3bb83e8860b 0xfa2397c77907d1 0x1dfc1f447358efa)) (q (w 0xfa63c083e88e6f 0x15ea259c79b0965 0x1ecc2bd47518f6a 0x1dde3f486468af7) (w 0x19c2323c7eb0c8d 0x1fe433847798fea 0x19c63fb86708efb 0x12ca369c7ff0da5)))) (q (q (q (w 0x1ffc3bb44b38ffe 0x1be63f086f88eef 0x1bea394c7e10e51 0x1d9438846fb8f5e) (w 0x2de3b280b68e23 0x1bf211fc765047d 0x1fc439546fd8fe2 0x1d963f9879c8e57)) (q (w 0x1bfa002c7f30009 0x1fcc39746ff8fe6 0x15ee3f9857a8e5f 0x1c6238ac7ed0e29) (w 0x1fb43b847198fda 0x1dae3ea876a8ee3 0x1cd210bc7d5042d 0x1e9437747358faa))) (q (q (w 0x1bd63d286f48ddf 0x1db2384c7a50e11 0x1e943b9476d8f4a 0x1dfe3d287a08ee7) (w 0x1cda36cc7a50db1 0x1d5c37847378f4a 0x1d5e47c80188de3 0x621f8c3f10031)) (q (w 0xe1400c43898712 0x1e064328018870b 0x623cdc8f70031 0xe1c00c437b86f6) (w 0xe2e1c58018870f 0x621f6c3ed0031 0x225c00c43f787ee 0x1e8647680188f3b)))))) (q (q (q (q (q (w 0x623d2c8e10031 0x241400c47af9202 0x1ed647280188f67 0x623eac8c90031) (w 0x23a400c47e191e2 0x1fae45880188fd3 0xfea00cc8410031 0x21a41fd4017802e)) (q (w 0x3600683fa8fdb 0x1fb2009c01307f5 0x220c3ab43fb9106 0x15fe0cc857e8eaf) (w 0x1e02061c1970185 0x22043cd47818312 0xdee433837a8f37 0x1d421c5c1990715))) (q (q (w 0x6442bd47518322 0x1e7642c879c8af7 0x1e923d0c8790f41 0x222c3d747a590da) (w 0x1ece44787b28f5f 0x1f523dac8710f69 0x21f43f047d590c2 0x1fa643a87e88fc3)) (q (w 0x623f5c85d0fd5 0x2c6c1714019906e 0x1fc60d18aa48fdb 0xaea3f9c1a30b1d) (w 0x214a3fac1a31442 0x2b023fbc325064e 0x6843fcc2a50546 0x1fd23ffc2c3057a)))) (q (q (q (w 0x23f23faca2d12da 0x253c0068013002e 0x1d6c4b6858a906f 0x17c458683790c76) (w 0xe12420c5c50346 0x1d6a432c0fd01e6 0x13841bc88698dc2 0x3cc47e4881864a)) (q (w 0x2a0c15d489781fa 0x201c4008b210f76 0x68c2e285f10d0a 0x23263a782ce9163) (w 0x238629685370025 0x23963068bf317cd 0x181c474c2510d29 0x83c12081c291db))) (q (q (w 0x7942e98a6911e3 0x23e61ad82de91ef 0x240606580db0f39 0x20ea482c60d1175) (w 0x1a42510c327065a 0x122c20c88ed91da 0x1f43864a838ce6 0x3cc3ce470d8726)) (q (w 0x261c4b24aa581fa 0x3f407987ea961b 0x2fce0f185b49637 0x302639f87bd0b15) (w 0x171445882bb0c76 0x2102605c5f10346 0x302a420c28d064e 0x27ba458c8b10c7e))))) (q (q (q (q (w 0xc5c1bc4c0b8cda 0x303e01882c6981b 0xe52608cb93055a 0x162439581a50ece) (w 0x134c26b84490b16 0x1a2431c863b0cce 0x25b44ba87df170e 0x17141bc875b0ebe)) (q (w 0x1a0a395c28d0be2 0x25b44ba858b0c76 0x119c2328abe9827 0x273c52f82bc88cf) (w 0x2c9436b4a5f945a 0x7240e78ac08daf 0x2b0633986b8957f 0x168a592c60b0c65))) (q (q (w 0x30562bc860d039a 0xfa252cc51914b1 0x18c260bc4490896 0x192c2524c198be6) (w 0x30760e68be69837 0x307e2ef85e10c65 0x30860c6818b03fd 0x19d429f84731405)) (q (w 0x1cdc3e885fc9407 0x308e15482ce8fa3 0x24f22c1c5830eed 0x14642ac4c258b8a) (w 0x30a62a38ac0984f 0x1dda615c4c31499 0x259c23f45858b0a 0x1ea43d389cf1326)))) (q (q (q (w 0x85c3a949678ab2 0x13246134217866a 0x1d4e3068be6866b 0x1692613c5470941) (w 0x30be2bc8c2d839a 0x1a52618c3bb07a9 0x140c4f34c33883a 0x151429f883693cf)) (q (w 0x15e430685a0986b 0xeb41de8947186f 0x30ee31f82cc9873 0x1eca61ec1cb05a1) (w 0x30fe4ab800d0026 0x157a620c4c308fd 0x162c43b4c438896 0x27aa622c18b0322))) (q (q (w 0x264c4c24c478212 0x23fc2f88588930b 0x31261be838311d6 0x242c625c665170d) (w 0x17943414c4d922a 0x290e0848a42989f 0x1a1a628c545094d 0xc861908c538cd2)) (q (w 0x18ec30881c90fb9 0x40c08488fc98ab 0x96c12e869e98af 0xe041be847c98b3) (w 0xa9c1a982cc98b7 0x317e1b18ac098bb 0x1692630c5e30b15 0x177c6274c638c86))))))) (q (q (q (q (q (q (w 0x31961188688989f 0x319e2fd838f0dbd 0x1692634c31d18a5 0x9645f34c6b8082) (w 0xe3c233425d84ba 0x121662d847f090a 0xe52635c03f18d5 0x151c4ae439587fe)) (q (w 0x31be1a382cc98db 0x1a72638c5790b11 0x1622639c5e50bc2 0xef42d94c75881a) (w 0x31862ef8c6098ef 0xe1263cc54711b9 0x79c1724c7b806a 0x5c00987a098fb))) (q (q (w 0x8d46324c7f801a 0x320623689e098cb 0x129a63dc19318f5 0x100c36f4c838a2a) (w 0xeb46414c8587fe 0x321e336869e9907 0x1ada644c017070d 0x4c3da4c8b868e)) (q (w 0x32364908017001a 0x2abe1bb8aaf0405 0x323e1df810d0949 0x8aa648c8150d41) (w 0x2f8c1bb4c9386b2 0x141c27a8836992b 0x326633b8696992f 0x326e62b8c35094d)))) (q (q (q (w 0x20da4c2c9731309 0x29ec2c44c9d87fa 0x307421785a494f7 0x327e0e685790b82) (w 0x129a650c60b0d39 0xc2c6084ca3875a 0x2aa65548bf68617 0xbac58e8b7b037d)) (q (w 0x30460cf858e837f 0x16d2652c01318f5 0x1d3c3e54ca78c92 0x136c1968af49953) (w 0x147c28c873695eb 0x147c28c877a9957 0x255c00b8c3e995b 0x32be2a38916987f))) (q (q (w 0x2d1e4b98993168d 0x27a2658c5471205 0x136c2ac4cb38d7e 0x65c0c982c6996b) (w 0x12a432785b6996f 0x32ee26988da9973 0x32261db83bf1911 0x32f63ac8973059d)) (q (w 0x18e465fcb2f0ab5 0x11641ce83dc9983 0x331633386829987 0xde2663c38d16d1) (w 0x332619585f91656 0x1282665c3bd094d 0xf6a666c3b70a8a 0x114c1ed4ccf80c2))))) (q (q (q (q (w 0x28a41d583d899a3 0x26161a7898499a7 0x16dc2d9827103d9 0x330e0358cc299ab) (w 0x335e1ed8a2908bd 0xf6a66cc57f0ca9 0x15fa66dccd7086a 0xac1e9457f8bd6)) (q (w 0xeac1e9402b87b6 0x337e3ac837699bb 0xb2424e8a771749 0x27464e8847e893b) (w 0x9d43134ce18ab2 0x33965608abb19c7 0x2eda619cc331965 0x7dc3194bb7862e))) (q (q (w 0x339e3ef858b17ce 0x33a61df810d094d 0x1a72675c4750711 0x1a724ddc5591376) (w 0x2fe40df4ced8cca 0x93459f41bf85d6 0x19cc5fc81bf0d26 0x18a20dfc2eb0d7e)) (q (w 0x9741bb4bf9886e 0x33be02183b284bb 0x33c61a681d10599 0x1682679c1d305a1) (w 0x128267ac42b084e 0x16bc2da4cf78a7a 0x33e634d85b30b5f 0x143628983ef0a19)))) (q (q (q (w 0x15ca289c17116a9 0x33ee29c8b5588a2 0x58c0b08273013d 0x33f61f9852f04e7) (w 0x1c8a67fc7771019 0x1ada680c60d0cca 0x1b1432e4d038c4e 0x20344ba8b869a0b)) (q (w 0x3426361865c9a0f 0xb420f814b0121 0xb605680b1048a 0x107e2f8866514cd) (w 0x324533c0650f39 0x31c5334d0b8236 0x34360698aa50236 0x1e72685c0d91a15))) (q (q (w 0x36468580f101ee 0x11e432a4d0b9122 0x3446023879c9a1f 0x15c2689c7df0c6d) (w 0x3ec4f24d158986 0x2f2e0238bca93cb 0xc9c2f88a7b0d11 0x15644dc849494f7)) (q (w 0x345e08084a29373 0x2b263328ac91019 0x34660808a5b0949 0x343668681811035) (w 0x34460138d110235 0xe2268dc44f0c71 0x113c5984d1d80ca 0x3dc08d4d1f8522)))))) (q (q (q (q (q (w 0x348e02f817b1a43 0x311a692c60d0d45 0x3fc08d4d278a2a 0x1b3c3b383969a53) (w 0x25de4bb86889a57 0x10bc30a866d1431 0x264c24986a30d42 0x5c45204d2d92e2)) (q (w 0x31c069879c9483 0x16cc03485b49a5f 0x34ce1af87b89a63 0x34d62e4857d0b21) (w 0x2d7a69bc46d0949 0x2ff45a04d3983d6 0x13c0f84bfd8556 0x17242be8d309a77))) (q (q (w 0x27164e285a09a7b 0xfac28544998932 0x34fe236848a8a17 0x1a7a6a0c39f0915) (w 0x16fc2c54d439416 0x11a44dc4d458af2 0xde26a3c4c70a2e 0xb32632c32b18ca)) (q (w 0x19526a4c18d031e 0xa8415e4d4b8afa 0x353e1a789029a9b 0x122a6a8c3271161) (w 0x4a441f4d538066 0x12ec25e89909aab 0x316e2698c5a9aaf 0x353e2b886c31a9d)))) (q (q (q (w 0x354c6acc0bb06f5 0x261a6adc4b9097a 0x23b24c3c51d069e 0x30c66c4d5d8baa) (w 0x196417b85cf0baa 0x23d425e84bf0cba 0x5c4196813899b3 0x1e343888129107e)) (q (w 0x357e08e8c5b09a6 0x1a7a6b0c17d0ae1 0x20343fd83711612 0xc9c3bb87e70eb6) (w 0x19941c183810542 0x3644574b09869e 0x1b1448188ff1612 0x13546aa4d638d86))) (q (q (w 0x2b443c889cf08fa 0x357c47f86bf1206 0xdfc66c8d6311ce 0x237c471837d0702) (w 0x33664638d571ab6 0xdea6aac60b1a79 0x358266cccd9025a 0x14742894d578d8a)) (q (w 0x356e51982bc8a27 0x357e35d827702cd 0xdea6acc0db1ab1 0xe7c4754d6381b2) (w 0x359e0bf856e9acb 0x11742b74d6988ba 0x336666c88fa9ad7 0x35b619684e11551))))) (q (q (q (q (w 0x35be30e83b90b65 0x27fa577c2a115dd 0x11b45114d71865a 0x35d6223856e9ae7) (w 0x35de1c0837f092d 0xdea6bcc5370d75 0xaf26bdc017001a 0x9340de4bbf977e)) (q (w 0xe0c1bf8c2c9afb 0x358e05d8d629aff 0x1e6266ec02b19b9 0x152400648c99192) (w 0x88c1848b011866 0x23d4433812f043a 0xdea6c0c6730d7e 0x1e141b94d8381b6))) (q (q (w 0xdf41c083250906 0x303e17b8c0e8f0b 0x240c1a78785115e 0x360426a81710612) (w 0x28423c2c83f025e 0x34c3c24d8185f2 0x36162e788ee8f0b 0x361e1c1837d15b5)) (q (w 0x1ef46c385d511d5 0xdf41c0847d0f12 0x2ccc3df4d898b7a 0x237c3c2837a9667) (w 0x231c66c88fb1b06 0x14e420a800c8f0b 0x362e3628d570aea 0x355c29c8bb30019)))) (q (q (q (w 0xc2409781790a02 0x362a6abc6c511ea 0x23d4280869902f2 0x33ea6c5cd570d8a) (w 0x13f40068d8d82fa 0x362c09783130d2a 0x1e1447386c51aae 0xdec47d8cd911ea)) (q (w 0xc4406f812e8f0b 0xdec66c87850186 0x1e1622a85728623 0x129266ccb210f7d) (w 0x1ce415e4d57876e 0x2b026c7c7e71b17 0x173c32c4d918d7e 0xdf41c08bbe9b27))) (q (q (w 0xc4605d8310977f 0x16526caccbd06e5 0xa2c1bb4d978062 0xef42e78a289b33) (w 0x22bc1938b7c9b37 0x22ba6cec5d5040e 0x16f43448207064e 0x36744758c490be2)) (q (w 0x20143c487bd09a6 0x237c47f8c5b148e 0xc4447d88e71ab2 0xc4c18686b89ab3) (w 0xbdc58488ae8627 0x2c246b188ae9b3b 0x367e36186589ac7 0x33fe3328cff132d))))))))) (q (q (q (q (q (q (q (q (w 0xe0428a853b1206 0x19626d0c2a10706 0x22c44758da38baa 0xc9c6ce89030d86) (w 0xbe417b8895115e 0xc446ac88ff1a12 0x16826acc8c711f6 0x18344c18d9d9416)) (q (w 0x240a6d2c38306fe 0xc4447f8d591ac6 0x172432c4311918e 0x111c261856e9ab3) (w 0xddc31c868302d6 0x1ef43b187db1006 0x17c462487bf12da 0x35fa6b1c8ff11d6))) (q (q (w 0x369e44a8c4914aa 0x128a6d4cb21057d 0x290a6d5c4a100a2 0x176c6d34dad88da) (w 0x17546c285bd1b4f 0x181a6d8c8c71b5f 0x195c3494db38832 0x1a5a184c3091726)) (q (w 0xc24097833d028a 0x22bc2f7864b08e6 0x23ac6c385891b56 0x1c007838306fa) (w 0x129a184c8950b7a 0x1754184433d878a 0x145459e8cb08613 0x25b44088309039a)))) (q (q (q (w 0x1f2c3e187c70e9e 0x176c2de88951afe 0x231c6d885cf11de 0x11b46d543098622) (w 0x2cf62e18da4878b 0x239c2698a971961 0x22bc1508da1064e 0x237a5c9c1cd040e)) (q (w 0x32c25c9cb931b5a 0xe0c1c082a119fe 0x26944574cb18a2a 0x311c5c988951962) (w 0xd3c5ff85a09727 0x32c635f89030c1a 0x32c267fc5c31129 0x33fa658c38306fe))) (q (q (w 0x196432f8cb105f2 0x311c28a8b9311fe 0x2e4e1848311118e 0x16cc0f484410c51) (w 0x11cc0094cff8b6e 0x28a425284a7086a 0x3686023804f07b6 0x193c25281591b55)) (q (w 0x36842db4159878e 0x23bc1e381591b43 0xc4447a83091726 0xc260c1857082b3) (w 0x19642de85c91ac5 0x208433183470522 0x187422a86b50d76 0x15cc28084ff0026))))) (q (q (q (q (w 0x23d409781790ae2 0xc4e3618313001e 0x12e435c81530ae1 0xc443618313097e) (w 0x354445743138a76 0xbe410384bf912a 0x6f25c9c8ff11d6 0x16446d8c5950c06)) (q (w 0x12f423c8013074a 0xbe410380c30caa 0x15f469e861d0d4e 0x3c47a865f1726) (w 0x239c0ac8311000e 0x364c2e786bf0626 0x22542e28d868627 0x81c17c88eb115e))) (q (q (w 0xd3c351860b1a7a 0x1e4456f896d1026 0x2b4428e85cf0cbe 0x36de1c0837f1b6b) (w 0x81a6dccbf907b5 0x2c244578dbb8b9e 0x36dc47386c511fe 0x231c1898d931206)) (q (w 0xb3a189c15911c6 0x36f61508db7869e 0x1ae26dfc063134d 0x26926e0c6b519c6) (w 0x2cf46d288950b7a 0x2c241a788af1b87 0x1b1448188ff0cca 0x1d3c5504dc58d86)))) (q (q (q (w 0x18fc6e4c7cb1b8f 0x183459e85a91b97 0xd3c0e6838306fe 0x22526e6c895167b) (w 0x37143308b3d05f2 0x231c18988ef11ce 0x373c2ed8dcc9b9f 0x373e463831311de)) (q (w 0x54c6e8ccfb1b81 0x374e29d86731b22 0x369e2de85d51b4d 0x240c6e98dd58cb2) (w 0x231c4738dc51b9e 0x1526e2c31311de 0x56c6e081ef0776 0x240c6c8867306ca))) (q (q (w 0xdfc2498ad10a2a 0x3dc03283130702 0xc440ac88e31b8a 0x22546bf87c915be) (w 0x375432c85bd0bb6 0xc4618988ef118e 0x22ba6e7c5c31afd 0x23fc6d3820715de)) (q (w 0x2b4448186bf1ba7 0x1f2c3e48b2115be 0x360444a85c31afe 0xc4c4778dc50622) (w 0xe041bf815911c6 0xc9415e4159918e 0x23ea189c2a10623 0x11b44f3415982b2)))))) (q (q (q (q (q (w 0x37561e083d89b8b 0x36aa4b4c9690161 0x2f4c34c4dd78c96 0x3fc29a89ea97a7) (w 0x12ee25d8a6493d7 0xf52532c4570add 0x15d26ecc4570736 0x293c0094ddb82fa)) (q (w 0x4c6bd4a4f9332 0x3fc19e4d7b91ea 0xefc6ec8a4e867b 0x1822527c06501fe) (w 0x14bc2604dd984a6 0x377e2be85949bbb 0x29726f0c5390add 0x356c2404a5d8a56))) (q (q (w 0x14ac2988d7a9ab7 0x10d421b86ba9bc7 0x379e2978d7a9bcb 0x1ddc3a34de98a72) (w 0x2efe1988bbe9bd7 0x13f427f88ff107e 0x192c3484ded8986 0x37be20884150916)) (q (w 0x15ba6f8c06f07a9 0x369c1034df382fa 0x369e17b8ba111de 0x369c45782a11bd9) (w 0x37cc27b84fd11be 0x23fc1508bbe9bdb 0x37d617b865c977f 0x20fc5df8df7915e)))) (q (q (q (w 0x13f427f856111be 0x2efe6f684c309ee 0x2efc6ed86c51b4d 0x240c58488fe9bdb) (w 0x376c584c6c30d8a 0x2efe5df8ded115e 0x23ba6f6c7c7186d 0x36962de85cf1b4a)) (q (w 0x37e627f81790add 0x2efe47d8bbf118d 0x240a6fdc65911f5 0xbe447d4dfd94c2) (w 0x37364638dfd1b9a 0x373459e89ab1129 0x361447d88c71bfa 0x370a6e6c8fb1bf6))) (q (q (w 0x358a6e1c8ff0cca 0x17242e88895051a 0x19946f482070b7a 0xd3c6e188ef11fe) (w 0x1b0c4818b09115e 0x373436288c7177e 0x32c1bd4bbf91f6 0x19946d282069ac7)) (q (w 0x2c244818d4f115e 0x19642b486c30ad6 0x23ec46386811b5e 0x11446bd4b09977e) (w 0x35726d2c4ed1a9f 0x19646d28d4f0cea 0x2c2447f86c5177e 0x10d46f34b0991f6))))) (q (q (q (q (w 0x197a584cbbf1612 0x115c5844d4f8ba2 0x361c6fb4b09977e 0x23ac6bf87c312da) (w 0x173c2ea889511de 0x19642de88c70bb6 0x35761468636977f 0x18d26d2c3270d11)) (q (w 0x36d44774dc38fbe 0x197c17c8895167a 0x2c24473838106fe 0x32c44774db5918e) (w 0x1b246da85bd0b9e 0x2c24473869b0a3a 0xdea658c8c7177e 0xf7401880bf1796))) (q (q (w 0x2b0c20e84150916 0x237c1cf8ab71a6a 0x15f447f88f518b6 0x2c24473865f1726) (w 0x2efc65889030d7e 0x36d619382ba817f 0x37363c889cf017d 0xe041bf85cf0926)) (q (w 0x22543e38dce9bcf 0xdfc2498d810f2a 0x379c47788c70702 0x1f2c5908dd29b9f) (w 0x360444a85c31afe 0x240c5df86bf118e 0x2a240b14d7f9962 0x35dc3c680e70ec6)))) (q (q (q (w 0x373c28a8159017e 0xc9c5c98d3d0d5e 0x22541468207115e 0x35fc4778dcd05f2) (w 0x23fc4638daf0cbe 0x32c44818bbf0d7e 0x369205fcb0911ce 0xa846c54159900a)) (q (w 0x270a544c327118e 0x31a41a68529033a 0x20141b885570576 0x291c3ad87a91642) (w 0x134c62d8b2d0f1a 0x22541468d7311be 0xdf4479886307c6 0x2fc47188e707ce))) (q (q (w 0x2c2434086c90d36 0xc9c46382a1177e 0x36bc10388af1b02 0x369a1f1c681118e) (w 0x16921f3c8c70d02 0x7342e18a8914a6 0xf9c4578d81112a 0x231c1c1837f11de)) (q (w 0x14a603a83da87cf 0x20846d783e7077a 0x1a041f18447089e 0x238c58488e7118e) (w 0x11d44f043e3817e 0xef46d08cd487cf 0x1edc6c348638b9e 0x39c28a85c5130a))))))) (q (q (q (q (q (q (w 0x15f44f084a111d6 0x225445788630c9e 0xef42e78d81040e 0x1afc48188c711ea) (w 0x238c5df83e311fe 0x360444a40bf817e 0x240c05f88ef167a 0xf8c47f8bbf0d7e)) (q (w 0x35441f40bf918e 0x231e4de86a287c7 0x218a479c0db1ac5 0x66c2cc49858afa) (w 0x2a261dc83da9387 0xf52584c17106e5 0x3fc2538065086a 0x2cf61488378965b))) (q (q (w 0x34fa05fc0bf11f5 0x11cc5854b93873e 0x2efe0ab811a9617 0x378c658c4730945) (w 0x35f42c84d639af6 0x36c6bbc64f0b2a 0x35f617888fa9af7 0x19408d4d7f817e)) (q (w 0x23ea6d0c0fd1b17 0x369e2ea8d7f0cbe 0x360e0658c8f1b05 0xdc26d3cda711f5) (w 0x1bbc38d4daf851a 0x373e35f865c9b9b 0x23fc6248a3b18b5 0x23bc6f687949477)))) (q (q (q (w 0x197c48185cf15a2 0xe041bf8a3b1b9e 0x16f432f4a3b91d6 0xb726e9ca3b18b7) (w 0x29ea6f1c0bf06c6 0xaac24588af0986 0x16940e28de30ca6 0x173c3db88ef14a6)) (q (w 0xdfc6e788ff1892 0x16f4475838306fa 0x361c4574a7b817e 0x36044b6889501ba) (w 0x23ac1bf8c370f86 0x197c53d89030b7a 0x36146d38dd311be 0x2fc6be88fb0cbe))) (q (q (w 0x11b46c180be94f7 0x20fa6c1ca7b11c6 0x22546c480d309aa 0x129402985db06f6) (w 0x194c15888af0cbe 0x40417182df1682 0x55c6744d89817e 0x36040f88dd39b42)) (q (w 0x2fc32f826d0b9e 0x35fc47d88df1b12 0x30da6f1ca7b11c6 0x23bc44a8d8714aa) (w 0x16f448185cf1b02 0x197432f88af0d62 0xb8452d82ab0946 0xdfc46f8d891bc6))))) (q (q (q (q (w 0x23ac6bf80bf0202 0x29ec47188fb1b4e 0xf8c4574a7b9b06 0x200c5c38327065a) (w 0x240c3328c490f7a 0x23ac32f8d090b7a 0x239c68288ff1b4e 0xf8e05f82f114f6)) (q (w 0x23ea53dc079134d 0x14c47943e387c6 0x35fe27c848a91e7 0x34626c1c1e305c1) (w 0x2efa6d3c0470092 0x2e3416f84a3079a 0xbc408082b108ea 0x378e1cf83e2977f))) (q (q (w 0xdfc0e285a51b09 0x238a6c2c5bd0706 0xd8c4814de78946 0xb8414f87e70cca) (w 0x1edc5298d8505c6 0x23ec32f85bd1892 0x1a0405f83830702 0xbb425f4de99bc6)) (q (w 0x378c4758de905d2 0x2ab46b244bf817e 0xa7c0e281e1112a 0xf8c01982b106f6) (w 0x22bc06b883f064a 0x379a6b2c0bf0556 0x113c4ee85150a3a 0xd1c69188210522)))) (q (q (q (w 0xc940b88d6505c6 0x35c457837b107e 0xcc32982ab0562 0x240c68288e707c6) (w 0x23fc05f82f11b9e 0x1f1c6c24821897e 0xe041bf8ad10f2a 0x277605f82f10cbe)) (q (w 0x238c23688f30949 0x240c68288e713ba 0xbc425f88ff1b9e 0xb8225fc0bf11f6) (w 0x23ec17884bf1042 0xe8443244bf817e 0xf8c05f8867097e 0x36246e9837a897f))) (q (q (w 0x12fc46f88e7177e 0x20861f180bf0066 0x358c1cd8a3d1891 0x4044108d051332) (w 0xf8c05f837d0702 0x15b2410c4bf11be 0x30dc28a89030d86 0x1edc4b88a530926)) (q (w 0xeac62484170822 0xf8c1c0837f11d6 0x34145c88033097e 0xf8e41088e307c6) (w 0x238c25f8a3b11bd 0xf8e1f188e71042 0x23ba25fc5d51705 0x2fc25f83e31742)))))) (q (q (q (q (q (w 0x1e408d43e398b6 0xf8e1f188fa9043 0xf8a432c24b0379 0xf521f1c0bf1afa) (w 0x5c3d2486780d6 0x23ce4888013001a 0x277606480d90f49 0x129c25183c719d5)) (q (w 0x2a5c2a88abc9477 0x28f61a786650e02 0xb1a55ec26b0c51 0x2d8a156c1b3055a) (w 0x12241d54bbf875e 0x12b41f444898066 0xd40de4c49881a 0x134c33289ba806b))) (q (q (w 0x8ac56c8c9898b7 0x13b42398a5c99d7 0xc36186812e94bb 0x358e22884570025) (w 0x1a4412883070455 0xb1415a42518d2a 0x1fe415e40bd817a 0xb162398cf6856b)) (q (w 0x2b04186c30d02c1 0x129a3fcc3f30a92 0x30f40d54cf78202 0x1cb436c871501d6) (w 0x2c8415e4d658e62 0x9dc22186269afb 0x86411183429b0b 0x362621383b48687)))) (q (q (q (w 0x374e55087451841 0x36d26f1c5c50b15 0x19c26dac18b031e 0xa346e94de78e6e) (w 0x37a61468c209ba7 0xcb45654ded8e4e 0x41c3c04df789b6 0xd7c19b8b7b0172)) (q (w 0x6fa6fdc18910fe 0xcdc163835b035a 0xaac0c4887f06be 0xc3c5fd41bf85d6) (w 0x78c11587810afe 0x21fc0c481ad03c2 0x3243c04bfb8556 0x21fc1af833716f6))) (q (q (w 0x283c5f34dfd8312 0x2064146860d089e 0x63468288731a46 0x215c0f5887b0b82) (w 0xb845fd8dfd10ee 0x2dec163888d1bf6 0x62443f835f066e 0x6fe0df82eb0556)) (q (w 0xb1c0df81b71925 0x21fc0c4835f066e 0x2d020c4c2eb0556 0x1ee20c4c18901f2) (w 0x1f1c408869f068e 0x6440c6860d0b46 0x2cec62241bf8cca 0x21dc14685f11842))))) (q (q (q (q (w 0x16f42e885c910ae 0x20640df887a9033 0x223415582070b7a 0x6260c48889159e) (w 0x168a0dfcbc11745 0x62444248198c1a 0x283e2998cf68313 0x15259dc1e7173d)) (q (w 0x63440c4b9f875a 0x30a25e0c5bd0322 0x1bc402e4bfb868e 0x324e6fa8884988b) (w 0x324e64986bf1109 0x2f460d985d917a1 0x221417a8de910ad 0x31da17ac74b16a6))) (q (q (w 0xbd45504c778afa 0x62442f818f031a 0x206217acc93111a 0x634550874b0f8e) (w 0x221240cc191031e 0xbd440c887b1742 0x62442f8c93111a 0x16f410388848313)) (q (w 0x374c44641898312 0xbd60c7818d0d7e 0x81a40ccbff0b45 0x294c2d14bff8bb6) (w 0x162c6f687be9927 0x175442b88770be2 0x22240c8818b0bb6 0x1a720c4c5bd0312)))) (q (q (q (w 0x81a6e9c6650a3a 0x134c4c741898312 0x6260c488849bdb 0x62442d8a2d1b69) (w 0x21cc0b888349bf7 0x16f432c86c301ae 0x215c1468de906f2 0x62442d832705f2)) (q (w 0x216c574888d110a 0x1c7c3ad886b0312 0x6346fd874710be 0x20d41788884906b) (w 0x37f620a83dc906b 0x10542c84dff8b22 0x221441a865e9c03 0x21dc0a08856906b))) (q (q (w 0x20d4701c5d50bb6 0x22140c4885b031a 0x21cc269873c906b 0x36d444686590d86) (w 0x216c0c6832715d2 0x380a6dac8350312 0x62442d8db5031a 0x37ec3a34db5910a)) (q (w 0x63c1604db59b6a 0xb060c4885b0316 0x22146fdc2f10cb9 0x2e1a701cdb510be) (w 0x223433287e70ff6 0x38160c8818f0d86 0x381443984d30581 0x62442d832708c6)))))))) (q (q (q (q (q (q (q (w 0xb067018835110a 0xb0441ac4bf10ed 0xb066da885f110a 0x29326dac2ef0cbd) (w 0x94c3034a4d862e 0x13446214e038842 0x30841b482ba9887 0x1d3c3938b211a92)) (q (w 0x22343a38ae89c0b 0x63433186730eee 0x62442d8191031e 0x2ba425887469c0f) (w 0x382e32c88849c13 0x130c28a855910e5 0x223434a8d91171e 0x2ba418b834706d6))) (q (q (w 0x25cc4ec82bb1a92 0x1c7c38e8725145a 0x215c70585bd1bd2 0x62c0c7818d05f2) (w 0x62442d8e07110a 0x21ce160888908c6 0x21ce439865d1109 0x22144398dfb10bd)) (q (w 0x62c0c782be90e7 0x217a6a4c18910b6 0x2d4c5748ae5106a 0x352439c873f12e6) (w 0x62442d818d051a 0x301c42f4835911a 0x352439c897315d2 0x215c0c4885b031a)))) (q (q (q (w 0x21cc35f888d106a 0x20d61608889110a 0x3822439c2f11a09 0x216c0c5818f031a) (w 0x2e0c42f4de98312 0x196435f888d1bd2 0x1f2a6f4c2c11112 0x21ec5e082bf1642)) (q (w 0x216c0c5818f0ba2 0x1c7a5e0cde90312 0xa3461084b18962 0x373c4468bc110ae) (w 0x216c0c5818f05e2 0x16f416088890312 0x17546f44bc19bd2 0x38262ed8de89c0f))) (q (q (w 0x216c0c5818f1c09 0x2f0442f85bd0312 0x381670488571bd2 0x192c34983171559) (w 0x215c17a818f031a 0x22245e0885f1c12 0x1efc2c585ef0582 0x16f40c581911c0a)) (q (w 0x382e0c4885b1bd2 0x2ba408b87f91119 0xbd40c4885b0cba 0x63416880e70b7a) (w 0x4c4b9809d031e 0x13c415f87810e72 0x122c06d80cb0a06 0x16341c68e0b01ae))))) (q (q (q (q (w 0x21fc0c78e050f7e 0x20d443581910316 0x2f0442f8e0910ae 0x37a42de82c11112) (w 0x21da0c7c18910b6 0x15c20c7c18f1c0e 0x63c44241918a76 0xb0621a8574831f)) (q (w 0xc5217ac66b0eed 0x28cc23f47f9855e 0x19944038686906b 0x21ae1d683d890bf) (w 0x2e341ec83a30f01 0x21ec1de89851a72 0x21dc2de85c300ae 0xa3459c8c2103fa))) (q (q (w 0x62c43f818d03ea 0x63c437818910b6 0x1b5a0c4c73f16a6 0x636193818b89a6) (w 0x176c0c487fd10ad 0x6266a4818910ae 0x2f4a0c7c0f507cd 0x19fc32a43e789fa)) (q (w 0x1e065c480c30252 0x221242bca0b1645 0xe0c3a841898312 0xe0e1c1857a8ea3) (w 0x12222bdc4211bb1 0xbac5fe4489882e 0x21be06e89dc90b7 0x312243bc4131bdd)))) (q (q (q (w 0x170c60a487b8bbe 0x22162df8c3690ff 0x23da444c6731865 0x177c3e8488d800e) (w 0x23de0b88af48fa3 0x3322140c28118a9 0x86414e49dd8512 0x170460e429b8536)) (q (w 0x222635f8888853b 0x3212446c0671119 0x170c1404af58802 0xf640198cd28503) (w 0x229c03b882e9713 0x229c03388fc80ef 0x2e2e05c8b8a971b 0x106e20b841b029d))) (q (q (w 0x2f0626284d107d1 0x329256dc57915b5 0xa846d44bd3802e 0x68c15084b097fb) (w 0x1efc316858a8963 0x12c40ff8c1597fa 0x68c2bc81cd0b82 0x305414e44b1853a)) (q (w 0x15e40e685c103fe 0x17842fa872c982b 0x6a415f4c1d8312 0x30ce0c48d2a9843) (w 0xc5c23f8a330585 0x30de34886930986 0x1632624c2eb0cb9 0x2d7262ac2bf19b2)))))) (q (q (q (q (q (w 0x19143438b139626 0x2b542d14c858c7e 0x31fe49d8c7e95ab 0x2572652c6730ca9) (w 0x332646188db159e 0x34ae03181e1041d 0x396007800701c9 0x149e39787a30a4d)) (q (w 0x59c0b48175025d 0x3a415482d0825f 0x34e6130861a8f47 0x1af26a4c6a70ca9) (w 0x3c43f44dd98c3e 0xc9c51e4de981ee 0xb042b84a3d8542 0x37be35f8aba8583))) (q (q (w 0x18da702c5010d2d 0x1fc2703c25904c2 0x8d43e84e0992da 0x2c8a11ac6310c6e) (w 0xcac34349bd937a 0xa8465e83709c17 0xfc0774cbd869e 0x129a077c2cf059a)) (q (w 0x28ea706c04f00a6 0x5400485350206 0x202e40586a28013 0x162c20485f51431) (w 0x2e12707c1890b1a 0xe844334b85877a 0x19ac290869c90cf 0x384e3ba83b49c23)))) (q (q (q (w 0x62429085231431 0x385e3b183709c2b 0x1b0462f4e19900e 0x157420085589c37) (w 0x18660c486189c3b 0x2afa3ffc1890ffd 0x6243674abf8312 0x160c480048d9f)) (q (w 0x1b72233c18908cd 0x62436a46dd8312 0x1b660c486d88dab 0x1cca398c1890e61) (w 0x62439647338312 0x1bf60c486fc8e5b 0x121237fc1890dfd 0x62450c44858312))) (q (q (w 0x85e0c482169433 0xad2696c1891a59 0x6246b242b58312 0x359606388fc8313) (w 0x387e03181e10421 0x31c710c0d311f9 0x1b6438d81d69c47 0x31de2e58c769c4b)) (q (w 0x2e82713c6d90e61 0x68c44d4e2985e2 0x7143a94e2b9236 0x18342df88188ea7) (w 0x1b3c3754e2d8af2 0x1cb438c81d48dd7 0x1c6629186a283ab 0x1ddc24284af1bcd))))) (q (q (q (q (w 0x13146704485939e 0x14743514de78a2e 0x3400987e89c5f 0xfa2718c92f002e) (w 0x1b444064e338dba 0x32d271bc4631c6b 0x190c2d14cb582e2 0x1d3c52982d11c73)) (q (w 0x38f60d182be9c77 0x2f8258fc195163d 0x4045ba4be185d2 0x6e60dc85989c7f) (w 0xd02076c00501d9 0x1dea720c2190446 0x2b9a721c51b0a2e 0x2b9e17188f903b6))) (q (q (w 0x25d451684e116ed 0x39161ad86bc96ef 0x391e3bd87710769 0x2b5a724c0b90235) (w 0x19944c14e4b839a 0x393e15586549c9b 0x169a728c60d083d 0x17e450c4ca39946)) (q (w 0x39562ea86609ca7 0xb0a72bc1f105b9 0x294c2584e598346 0x34ec16f4e5b8e3a) (w 0x2ccc2c54d3b85ba 0x216c1558e569667 0x397672d81fe9caf 0x397e3b480250585)))) (q (q (q (w 0x1642709c6dd1c25 0x87c01ac593006a 0x1252730c5eb0bce 0x12c0974e6381d2) (w 0x2792732c00f009e 0x13c5d34e6788da 0x39a6080811a974f 0x2d6e2f485ed16b5)) (q (w 0x39ae01980bb070d 0x39b606980c7070d 0x2fce2f585e917e5 0x269a737ca5b0945) (w 0x39ce03c8e7181f2 0xbb473ac0f905c5 0x39e602883c89cef 0x286273dc4470c71))) (q (q (w 0x8ec2c54e7d869a 0x42c1714e7f846e 0xc6419187329d03 0x3a164ef83709d07) (w 0xdc2728c5bf1ca1 0xd3c743c2a1150a 0xb1c06a83449d13 0x87e114821f1d17)) (q (w 0x3a361a78db511ad 0x17040e681a31cb9 0xa8c1528abe9cbb 0xecc36e87749d1f) (w 0xaec0d1893a9d23 0x1bae375805c9d27 0x2e661d880eb1731 0x392469180d30ead))))))) (q (q (q (q (q (q (w 0x3a5638a872c8eaf 0x3a5e33384cb0d05 0x1d3c5298c630599 0xd3c74088d698c7) (w 0x3ec2534e81868e 0xc5c1938bc49d33 0x1f5a5e2c5e70bda 0x184450c4e9b8e66)) (q (w 0x2b8c3e08be69d3b 0x351452a84b09d3f 0x29562f884b18346 0x229445f8e611276) (w 0xa3472e893a9d43 0x235c4528e61117e 0x197c17882f905ee 0x1b144978d31128a))) (q (q (w 0x3a8e2f585e90cb2 0xbe417b8ea111ad 0x34c44a2865f05e2 0x3a8c4a985eb0bd2) (w 0x20545908aee9d43 0x3a9e1a78e4d1d4b 0x16d446b81c515d1 0x17ae2f585e917e6)) (q (w 0x17ac4a28e8d1c99 0x1fec4c988070e9e 0x1b0c4ab8665170e 0x24bc10388bf064e) (w 0x196475189531d42 0x17ac45888a48bd7 0x254c10388bf064e 0x1ff473045eb9d46)))) (q (q (q (w 0x17ae10385eb1276 0x339a3fec19b0585 0x20044018a530f76 0x213a5f9c5790ff6) (w 0x134c26d891101ae 0x129c0298ba49223 0x11f2673ce6f0946 0xda44c14e6188c6)) (q (w 0x1f644088b870c66 0x1f0c52987c712ea 0x3a36332860d0be2 0x2f9c35181c51d01) (w 0x2292740ca531326 0x304a750c5eb0bb6 0xa043d48a19033e 0x112c22486690cce))) (q (q (w 0x177466089790ab2 0x1d5a140c5f111ea 0x5c4416884f00ea 0xa022eec16b02e6) (w 0xb32140c5bd1222 0x66c10f8973053e 0xddc59988bf0eb2 0x235c1a381cd14aa)) (q (w 0xa0428a8b5b0d7a 0x1afc4a985f10bba 0xa342de85e90bda 0x175449d85791d42) (w 0x17ac32e85cf128a 0x39c47288d6843f 0x294c4c989b910fe 0x15644dd87a70c7a))))) (q (q (q (q (w 0x7c2140c51d0c1a 0x235c07c82e31cca 0xc5c5f68347069e 0x177414084c30d2e) (w 0x255c364854b0a3a 0x17b4490865d043e 0xfe41fa8229044a 0x3a840fa85bd0bce)) (q (w 0x24ec2e789450a9a 0x22fa140c5eb0baa 0x1a5a2a5c8d71cae 0x1e9c2ac84c3181a) (w 0x179c2f68e810eb2 0x153432e86c91276 0x87c4ab860d0bba 0xa342ea85cf128a))) (q (q (w 0xa042f585bd1d42 0x5ec04f812e8bbb 0xe245d2802706ce 0x3ec62384a308ea) (w 0xa0410f85dd0a2a 0xfd411482251106 0x173c75081f507f2 0xd1c73a409f8bd6)) (q (w 0x17d42f98a18843f 0x27c684892e8453 0x27c682892e8503 0x21fc1a3854a87eb) (w 0x254c7468e511082 0x16f4112894507ea 0x3a8414681f50bd6 0x2c8a112c28112ae)))) (q (q (q (w 0x173c2f543f59572 0x2fcc1b58b8687f3 0x2514112860d1ca2 0xa342f585bd07f2) (w 0x199449d85f11d42 0x27c4978d0512a6 0xdc204fc28112ae 0x175404f4225862e)) (q (w 0x68c15d409f8bd6 0x25142e48e928503 0x1d6c4b98a2d1c96 0x2f1415083710eb2) (w 0x229445f83f9851a 0xbc417c82f711ae 0x17b44ab86b7068e 0x17ac04f86570bd2))) (q (q (w 0x177670c8b868a97 0x179e72689f306e1 0x229445f834f07f1 0xbc417c82f711ae) (w 0x17ac04f86570a96 0xfe60cd8596813f 0x152e28f86170d39 0x17a60cf82850409)) (q (w 0x16360d283930b19 0x18e22f5c34b190d 0x18e22f6c5f315ea 0x100c2fe4757851a) (w 0x21063328b22905b 0x2862427cc170ab9 0x1b52441c3190506 0x1bfc38b48a5807a)))))) (q (q (q (q (q (w 0x10062008638917f 0x1cc245fc8bf03ad 0x260a46bc3510696 0x6743ff48e5975a) (w 0x14040c848f58586 0x18ec2d149118306 0x24be3068b231243 0x2b5a49dc0eb0da9)) (q (w 0x11fa4a2c37103ee 0x2e624a9c7331782 0x310c50c495783a6 0x168a4bcc34d06d6) (w 0x3662131c25f04c6 0x27c4a749bb82e6 0x253e0cf8730813f 0x10c1014a558e6e))) (q (q (w 0x18da1dac3b5007a 0x386a214c4310852 0x1b045604ab98a76 0xe3c63a847c95eb) (w 0x1cd43cf84e696b7 0x2f161f284e69733 0x11f25f6cd890925 0x30365e083e9071e)) (q (w 0x1a1263ac0430401 0xdf46194c878cd2 0x36262038c329983 0x2ce26ccc2910c71) (w 0x17945b94e1b957e 0xc941614e578bbe 0x2d2273ac1a31ccb 0x69c1614b49871e)))) (q (q (q (w 0xdac5a24e818646 0x3a8617489609d27 0x3a8e30f836516c1 0x21520fbc1f717cd) (w 0x361435e4ea981aa 0xc746434eab82ce 0xebc0e48a189d5b 0x3ac617e87e69d5f)) (q (w 0x2fc64978bf11a49 0x1f9a759c6dd1781 0x2f6a75ac5e50bc6 0x10bc3184bdb86ca) (w 0x9fc3964427884e 0x67419182c284ff 0x10bc33583e89d6f 0x1a8a217c6a30d42))) (q (q (w 0x6744be4eb98c2a 0x1524bec1a30542 0x2ae44a04ebb812a 0xe5a75ec8d11252) (w 0x101c273879f0ed6 0x1e7e20685fc8ed7 0x80213fc28704fd 0x1cb413f82590dd6)) (q (w 0x2f12143c3e30daa 0xa1c0ff4bc587be 0x1f9a143c3e3157e 0x1202337c72d0cde) (w 0x1df26c4c47f1b12 0x1f9a3bec4af05fa 0xdc2180c2cd0602 0x18fc34142cb8596))))) (q (q (q (q (w 0x31d601e8c749d7f 0x125c01f80390401 0x102431c403998ea 0x2e64206840098eb) (w 0x165c01788648803 0x3b0603787b290cb 0x100621484ad0801 0x31d660b8c7507d1)) (q (w 0x1f9a204c4090fa1 0x14042b842b98572 0x67419782c29d87 0xa1e1518286865f) (w 0x125a37dc0e90df5 0x68c5024ec581d2 0x3b1e0e685a6940b 0x308a764c6490b21))) (q (q (w 0x841004c2381d2 0x3b2e3d186dd004a 0x8aa766c6010379 0x27c3f6422b813e) (w 0x2b6604f8ad88fdb 0x28aa561c09f1585 0x27c1ad4a2b813e 0xcde04f833686b7)) (q (w 0x23e2580c09f1601 0x27c00648f9813e 0x4e04f8012801b 0x238200bc09f002d) (w 0x27c64448e1813e 0x293e04f8a4e9913 0x218a128c09f04a1 0x27c4c24863813e)))) (q (q (q (w 0x358e04f8d62930b 0x2f4a675c09f19d5 0x27c7224bd3813e 0x2c7e04f8b1e9c8b) (w 0x1f9a04fc09f15cd 0x317413f4ae7854e 0xf8c36a86eb03f6 0x9fe153830083f7)) (q (w 0x2542180c2a71d61 0x3c43d746eb989e 0x2b9e3348ae698bb 0x149a758c00d0fd5) (w 0xd34398442d885a 0x3b3e4e7898e8a4f 0x3b4600680170fa9 0x1eba769c60d1ab9))) (q (q (w 0x358c0068ed5802e 0x253a76bc45708a2 0x114461f494f8db2 0x5f47614ed988ae) (w 0x5c00987e09d87 0x1b042b84edb801a 0x3b7e20a88ec9dbb 0x3ac600b80131d61)) (q (w 0x3e404fc363013d 0x273432686b89dc3 0x1e72771c0f906c6 0x162a772c00d002e) (w 0xd941154ee78af2 0x27418681669dd3 0x17346ef430d81ee 0x340098ed49bbf)))))))))) (q (q (q (q (q (q (w 0xc6419187309dab 0x3bb619688389dd7 0x357a777cd8502cd 0x21ac24b4d5f86ca) (w 0xd946ec4ef181ce 0x1af433d8ee89bb3 0x16442cc8199035e 0x3bce6af8b008cf7)) (q (w 0x3bd60ba817d108d 0x3bde0ba817b102d 0x20e277cc3231431 0x3dc3f54efb82ea) (w 0x358277ec0d3018e 0x18c08d4eff8d82 0x287e07e8a1e9e03 0x3c0e06380d30fd1))) (q (q (w 0x1eba782c0d30fa9 0xd641154f0781a6 0x9ec1b7435f86be 0x3c264b8895e86df) (w 0x3c2e41c80d51121 0x3c360ee809b00a9 0x3400b80130031 0x78c2a48d029e1f)) (q (w 0x27344e58ee30c9a 0x5cc5874d0386c6 0x3c461248698961f 0x12ca789c41507ad) (w 0x2b7c24944b38cce 0x3c5e19f86969e2b 0x3c6619181a70575 0x186c69c834d15ad)))) (q (q (q (w 0x3b960098ee49a73 0x4c7684f1b9766 0x3c7626a88549da3 0x2b278fc3931c65) (w 0x9840eb4f21812e 0x3c8e07b8d8a84c3 0x17360f285cd041d 0x34860be80791a41)) (q (w 0x25b44e7857916b5 0x3c963358b2296b7 0x8d2793c3af1732 0x2c5c1154f29888e) (w 0xbb47394f2b86be 0x316662c83709e5b 0x28aa797c6150c65 0x287c6958e1f06b2))) (q (q (w 0x34ae06387ae86b3 0xafc15e82370355 0x2b5c13086a2846f 0x78c2d1894284c3) (w 0x387e2f185e1038a 0x18da798cb970b69 0x301c4604f33965e 0x3cde2038b989e6b)) (q (w 0x118c28984d513a1 0x23f40f082e09e73 0xaac07c80d90192 0x19941968b269e77) (w 0x3cf62ed8210964f 0x26da79dcc071e75 0x204c49749b78d7e 0x3cfe3ca8adf0f8e))))) (q (q (q (q (w 0x22ea79acf3b1e69 0x3556591869d1aaa 0x230279dc1af1685 0x3cd4173c2ef05ce) (w 0x266e4cd8b869e6b 0x23f27a0cb2710a1 0x3d160788f4381ee 0xb1e163819b147d)) (q (w 0x59a7a3c4ef106d 0x20da7a4c26f04da 0x329a7a5c45508b6 0x77c2e98dd90c3e) (w 0x329e06c8f4483bf 0x2c4c3444f4d94f6 0x2c4e2708463065a 0x3d3e06a88510be2))) (q (q (w 0x20da7a8cf4d1261 0xe3c5cc4f538a72 0x3d560968cfc9733 0x1d8c50c834906e9) (w 0x2cc43d885f50be6 0xdd622782910abe 0x20bc04b8ca702cd 0xcdc12b836506ea)) (q (w 0x2c2598c887062e 0xd74223822b052a 0x1ea40b3855f06ca 0x23f47a289cf012a) (w 0x20bc06480d908fe 0x2cc434b85ef1a3e 0x2cc603c8673110e 0xc5c19b825706e9)))) (q (q (q (w 0x20bc68f85ef0d2e 0x19cc4438b3102f6 0x2cc604a802c86eb 0x157c223844f105e) (w 0x11fc47e89cf0f52 0x329e23180c901b2 0x20bc22789d10abd 0x150441b4f5782f6)) (q (w 0x145428d83749eb3 0x379c4e787a90ab2 0x5c403c8ca708fe 0x118c06a885109aa) (w 0x5c479c895b1eae 0x118c06a885109aa 0x14744c3896486eb 0x2fc1ba8f50994f))) (q (q (w 0x20ba1bac95911b2 0x3d3c1ba4f578522 0xd341b743759e6a 0x8f42ec8a190426) (w 0x29cc1908689081e 0x18c3b18711100a 0x2f2447e878d148e 0x351c4dc851b01b2)) (q (w 0x354428832d02e2 0x118c26981b30192 0x48c28d89c6847b 0x32d43438689081e) (w 0x1ea44028a730272 0x1e344e78a470e22 0xcb40b88bc91bce 0x8f407480d510a2)))))) (q (q (q (w 0x2fc2318f5109a6 0xdd449e8f3511b2 0xc863068bac847b 0xab41b7c6010455) (w 0xeb4786833717a2 0x1e0c0318971092e 0x36423f88fd1e8a 0x1354064888708c6)) (q (w 0x3d3449880d510a2 0x8aa207c959127a 0x15dc15689b99686 0x7140ee85a5066e) (w 0x251c24885d9041e 0x294c3d485cd0ab2 0x23f43c189cf00c6 0x118c0b880d908fe))) (w 0x24c426a80c9110e 0x35442880e714f6 0x8f44ac840f0366 0xeec375127a))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1769950938648330244),(4,127008694263955),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(19,101165808402565),(21,127557309087877),(22,8154397717272777048200),(26,71335183677961894102401192),(28,846840451219166216171825692679),(52,1121523314164293729),(59,136348636086288),(79,77075810226505036154028182),(91,15975249690491451785235),(94,102266998014131),(95,1491011),(97,100067639189659),(114,116560313417863),(118,2435213424755130548228),(119,93702007797182400056147986),(145,155039394127890),(149,9224371956933029240979),(151,67103426624814250410000526),(160,563005482315620390),(172,1927609367239819317),(196,28317776298909169624835092882556359134184931999748),(197,563003285440004149),(198,68725986992181),(199,15503909011),(200,1153061707440685216),(213,10773348923201055662084),(220,8707908163811694452869),(222,810742502202318980),(223,70427862038360933633769640),(224,1026919682362613892),(225,1026919682631049348),(234,262460819745340580137078677510),(235,10847144907794660253702),(236,10847144912193109417990),(238,5030493198350200099577706125631540),(239,1148544913472086185),(246,819750800968704134),(247,1035927981531660455),(248,1035923583082487942),(249,1035927981531652230),(251,886398317425758372751909134373),(253,51510160965145066703652261021010149380),(259,16712007861),(267,307041168527758110209454997532),(271,101167352037439),(274,175934544527408),(276,269902968825080357342314709038),(277,102266259734690),(282,61147003097275227364555517762478899266),(283,93098061459254595981475844),(287,130870204740245898366582796),(296,77380587633858430155210914),(302,886461786031288140784453672992),(304,520002970203373528736757681221962320642054),(305,13208337187768711503919),(313,67102983767830900373586054),(319,124833028297934009629335590),(320,11363649245956354228265),(323,3300654586388159867485936836937208447998410756),(333,11879645328),(334,13208364209366676987945),(342,8449455565305607004329),(346,6247244621162532862840330510188548),(348,124826092322162294972129317),(352,1153045214430617760),(354,140202431144134),(355,31240590312500690178255667498307960900),(357,11806186453391546572823),(362,215426352397781691466688806934),(365,105014636109975),(371,101717107875892),(378,15385156568508619440178),(384,15237452002731642806327),(386,126941712344346214680379418),(388,1153045214564941981),(389,9261292448533922095272),(390,67103426701361150826791047),(392,169328347856925),(393,169328482099229),(394,9224227824150620029085),(400,13208440781555660283974),(407,1387137825308483613),(410,12987079838376621506589),(411,1139514621721690274),(414,122060220784775),(417,138551150149807),(427,945882303675396962261567692846),(428,1044936280902017159),(429,1148522920622260386),(431,105015642783906),(439,9335119980315284979874),(445,80273342496835),(449,216060880781411),(450,887298196832829572),(451,896305396087570564),(452,950348591616016516),(453,124804368744580),(458,1459212464192790532),(459,1459221259950268420),(469,1026937276964839556),(473,1468220762757849094),(474,807226369962101599172454383657),(482,122060220833927),(484,1035945575865442438),(497,67),(499,9445872500153832145056),(500,15053020595190753755202),(502,923326993851793540),(504,932334193106534532),(506,38387896242240905932324934),(507,986377388634980484),(508,1062975421309026341),(509,119860593524899),(512,61147003087371706902721048117766389788),(516,307042076661112988413951754284),(525,7564052382712339865754),(527,38388006954236044078727216),(531,1657384043480211527),(532,1657381843852976176),(534,311992929976338370547667230786),(535,8276168942867201469388755357417534),(563,262468981064678267941168398340),(572,981902380739747986),(578,2556296857885749873251162739723069270084750958275720167428),(580,15302631621),(588,272378244514564324466885181462),(590,569517405619501529370367164550),(600,3984960646211910934569),(601,126035128804232467466305562),(605,1153045214363123867),(607,16711983287),(645,8265136760400524206236),(646,1135030266232471708),(649,12987079838376353505309),(659,14905446627756328017964),(660,127557309087889),(677,14093884496543895789647),(701,16913375373),(703,15436906723),(705,126035018191326966817792050),(706,126035018155287723565793317),(710,107598235323386772274356229),(727,75264413966151874183225470),(750,4612235513111425548336),(755,4686036001304657494064),(756,10920940921525658525704),(757,210015244632123),(758,126044093966893233981726768),(766,13429788191944442740780),(771,130307430383788),(772,138554371571884),(780,314470321470415540720478142508),(781,13503584176538181550126),(786,139654017630414),(787,131407076245678),(788,139654017433774),(791,139648782286864),(803,1945622115810689074),(823,8377615646859404097766704512614444),(824,14905536733288342437946),(829,5172633490890612823478247974535337),(831,1144052860663316666),(837,9482765988852080984242),(850,7748766872050519959116362566647870),(871,1751936540138848260),(872,229254349103186),(873,15384953880132746133523),(874,1787965337157812228),(875,563000536660934709),(876,1823994134176776196),(877,3318039),(878,1842008532686258180),(879,126034501659974905484714052),(880,1878069770264739893),(881,4685909894469455093830),(882,1724939137671036976),(883,1445714860993806384),(884,1860020734655873062),(885,208924121587804),(887,3318025),(888,3350793),(890,3318029),(892,3481873),(893,129660504256463213819019283),(894,1751958533056086060),(895,1769972931565568044),(896,4685743240939793858592),(897,3514653),(898,3186971),(900,3318043),(901,3416349),(902,2048751176628746425861783922286597),(903,138546787287092),(904,3547421),(906,3252517),(908,14093884489945752133694),(912,3449129),(913,38387896273773801046261808),(915,3547433),(916,128452353101016640017170444),(917,309517050082244044739005718560),(918,1783483730447679532),(919,14499618272979467206722),(920,1819512527466643500),(921,1842030525603495980),(922,14794766178158820032578),(923,14942340130748496445506),(925,29319919505397767626555414),(926,1391681010508931132),(929,14056905430107817418788),(930,2548009),(932,3137847),(935,3547447),(936,224307217989731),(937,13208620927739778359397),(939,1657384043480219689),(945,3547457),(946,3219805),(948,262473514794756239832709087236),(949,307039356430458420304583819268),(950,3318085),(952,3252551),(953,3318087),(955,1878068121400131634),(956,14757962780698666025018),(957,14610298737421724516418),(958,15053110685878018875453),(959,3318109),(960,628949710622483078592865738907),(962,9445746397715132317841),(963,113260906021007),(965,3579082725449863135264),(967,38387896264764402096791593),(969,3449175),(971,2109625640725028670359478737354774),(973,80273342496875),(974,756685010740740136),(975,13429788191944442880044),(976,1026900988382969956),(977,1396163716931960851),(978,954843394345042004),(982,1441184868859117585),(983,1134987379439861884),(985,1143994578694602878),(986,963850593599782998),(988,136901949841586),(989,3449189),(990,3481957),(992,2941225),(994,3449191),(995,3481959),(1000,307042076661112988414421516332),(1002,819735405523927094),(1006,33249445004553216239992870),(1007,3481969),(1008,1035908187637710950),(1011,1860053722890649650),(1012,1008886589873487968),(1013,810728206269186100),(1014,8523251547150365327510),(1015,118209849516195),(1016,107605761626497342771732521),(1017,107598382910851808959569961),(1018,126034354072493372836585513),(1019,138548934582325),(1020,9224227824150620070045),(1022,169335864131637),(1023,6247244621162532862840330510475270),(1028,3137893),(1029,38387453524886736060530736),(1036,314470019275912684102266372134),(1040,101166412464278),(1046,13429788191944442781740),(1050,169880721203282),(1051,136354073264332),(1056,1720444885033345118),(1063,1010265461440143036158426234912),(1067,1616862093402497118),(1069,1121500773102297223),(1071,1945624866401779772),(1073,9187519004480523124904),(1074,71335072983970160288530573),(1075,959381083127947397),(1076,1445724206037172277),(1077,127556503273543),(1079,12147802196),(1081,139104932864183),(1083,1153060607123661005),(1085,15053034108739421585474),(1087,13208440770560342286377),(1088,4612068853535994019869),(1089,2150158270771006118243477305565228),(1090,1612358492500041798),(1092,1148557009912176828),(1094,8523422683936004055175),(1099,136351724003460),(1106,14647034586384019038212),(1112,563005482785480745),(1119,262474118076930293647676858374),(1123,38387453493361538668937248),(1124,1544768760739938326),(1131,1819524075560099884),(1136,1148541615004549255),(1138,945894393560854487196821405758),(1140,9445872513899875238061),(1142,9445872513899271258316),(1144,4706083584322330999130647692378244),(1145,981901280825409620),(1146,762603103169254499858438758406),(1147,563017030140674077),(1148,77075810226508334890238102),(1150,136349240836228),(1152,117109263745064),(1154,1035926878865449012),(1160,1153061709319774365),(1168,13208422760010325221414),(1175,115465624213968196417077286),(1181,119989097627488584571437060),(1186,792375319181330021054232731685),(1191,17614319630945720442027993338986151940),(1193,56494339996462971996124667818021339180),(1195,108211478896886720403791879),(1199,12618036870511105556559),(1200,855785096552554646),(1201,1720444885033271358),(1202,1540282755446382614),(1203,38386973864503724162400288),(1204,4564057206446336809721012212007047),(1205,8523332619641111781512),(1206,3416421),(1207,3023205),(1208,3383639),(1209,3383607),(1210,3416445),(1211,37782916796576829731733536),(1212,3925075450783679227048611663367588600229584940),(1213,11437260579116744564777),(1214,3456788386828252150479121295447848218536230916),(1215,131401304367238),(1216,1071984270166614182),(1217,1720444884832018494),(1218,9187519006129790566568),(1219,12655038445049581330454),(1220,1013432525396541492),(1221,1396149973036736534),(1222,1153061709319864540),(1223,186923151450197),(1224,14899929298),(1225,3383679),(1226,3137917),(1227,1720444885033271351),(1228,123709488226454),(1229,1661896990164557884),(1230,37783433363966486458892368),(1231,981885336094474395),(1232,1148557009912430812),(1233,8707854093673433104436),(1234,136904768397481),(1235,123707407384712),(1236,13208364209916567396422),(1237,140754199969961),(1238,17181909161),(1239,9187491957590903980084),(1240,423388948346871830),(1241,1134986279256465449),(1242,12950091770787864870978),(1243,1148557009912299708),(1244,626467786025566769132109856930),(1245,1441205211233591313),(1246,38387896242242555669512224),(1247,12415565864),(1248,3449141),(1249,1062977070777794597),(1250,12654961887705280823366),(1252,2548021),(1253,1148519072331514006),(1254,1148519072331612310),(1255,3416405),(1256,194069977014354),(1257,1062975421309026473),(1258,29319919527919614859722784),(1259,1044962122311327910),(1260,3514721),(1261,1445708813008764960),(1262,68725651120160),(1263,2629941),(1264,127008023134358),(1265,3449173),(1266,15101255890),(1267,139102516822221),(1268,1153061709319864508),(1269,15101255815),(1270,17114521735),(1271,1720444884831944759),(1272,1148541614467235975),(1273,3137857),(1274,1148557008301686972),(1275,3121511),(1276,855770251199168654),(1277,2287666510257906286624),(1278,101715294879772),(1279,5637570588),(1280,999885439275024526),(1281,139102919516317),(1282,1387164214258737193),(1283,117109263073320),(1284,92364614303784),(1285,3137895),(1286,3023207),(1287,1148541614467629239),(1288,16711614633),(1289,16643686452),(1290,139646433132596),(1291,1855536379099480096),(1292,262470492037476332793191841836),(1293,968383332164452484),(1294,14093884498192760496183),(1295,855785096552456327),(1296,98966516506685),(1297,17114521810),(1298,98966583279668),(1299,10536779828),(1300,127557107761288),(1301,105015844151461),(1302,3416373),(1303,12416524342),(1304,1121498023315554344),(1305,2793781),(1306,187470289715236),(1307,3136315825087020679204),(1308,3136315825087154921508),(1309,8523395679379461947524),(1310,4686035998005652791334),(1311,31435797993682746101760036),(1312,436896998315655197),(1313,14430126215),(1314,454896551270359072),(1315,3514709),(1316,118210789007510),(1317,1044936279962443912),(1318,1153060607592603709),(1319,125909182636167),(1320,123709488152726),(1321,3383655),(1322,17614319690372888063741565640026431525),(1323,1144051206965936168),(1324,1720444883154198590),(1325,950360688727212182),(1326,1139534415481462938),(1327,1878047778421571637),(1328,140754602959056),(1329,562996686222671901),(1330,1013431976714674336),(1331,756685010942066728),(1332,1040432680804884615),(1333,15237506058024618049606),(1334,115465033918152339079282710),(1335,1391646373409341462),(1336,10134519894),(1337,85838345315539250143535116),(1338,116558367064148),(1339,101166009729078),(1340,3121461),(1341,123707407540374),(1342,1391681012522254396),(1343,140754200363177),(1344,101165137272968),(1345,633902378470235113126050308306),(1346,176475643224114),(1347,175925887311904),(1348,1044962121103302792),(1349,106389051217826614903808017),(1350,101165808402577),(1351,999903580948406414),(1352,1013430876867526816),(1353,3121463),(1354,140203706212542),(1355,38388006873147058443141158),(1356,1121512867863625780),(1357,136901613240372),(1358,1121512867863625782),(1359,1720497661725851703),(1360,1396185707164614694),(1361,226503556562976),(1362,824251100920053800),(1363,3121473),(1364,4686035995257343541280),(1365,2531625),(1366,3726512548007385571366),(1367,31434358922440823179313160),(1368,9371954918370892693659),(1369,628941247698974383220416757902),(1370,270245118056202272),(1371,1044961022799683748),(1372,140204712927415),(1373,1153061709319880926),(1374,139654017433777),(1375,2150190453584585897409895756611588),(1376,1153061709319749822),(1377,9298203974172413624516),(1378,76171071437359852419358856),(1379,1148548761762906291),(1380,1724948484660625468),(1381,37783433305411993916112928),(1382,1387141674270367780),(1383,17114259637),(1384,12618144956902162448454),(1385,9335097462319832735940),(1386,886458763938104537795170590758),(1387,1396149973036736550),(1388,1139514621251829917),(1389,107598235332395619655786537),(1390,76774980719648480066453646),(1391,3514711),(1392,2810167),(1393,89464348029142593159110694),(1394,10920927384338698674214),(1395,15237573608719084118071),(1396,1396185707164639270),(1397,1531277205324840989),(1398,1535780805556273184),(1399,169333179736117),(1400,1026920778988101686),(1401,1540282755446382662),(1402,1148557008301703358),(1403,2287666510258040504352),(1404,279256165802983456),(1405,12349259921),(1406,13208364209916567248966),(1407,38386973855493775927328800),(1408,9445881505701738938530),(1409,4612235516959112167456),(1410,1544764912113598486),(1411,1711436586065240109),(1412,1441205211233746973),(1413,14698602646),(1414,38386863152510234679238678),(1415,193520556818449),(1416,1711436586065633372),(1417,563009332888379421),(1418,14021056788618216644668),(1419,8191210155471317213334),(1420,1715922041267961924),(1421,824257697989820468),(1422,846777897297813668),(1423,1040433780048076967),(1424,3547445),(1425,1720444884832018526),(1426,1657456061760471088),(1427,572025877857714205),(1428,4612235516961729716306),(1429,1445724207111176252),(1430,968387732627292295),(1431,3023201),(1432,8154397717272776999047),(1433,267426484283635801780595769380),(1434,9482747975546707083364),(1435,1148538865957093533),(1436,1333121018595975206),(1437,8781695141208258961583),(1438,175925887238161),(1439,1121499673590669476),(1440,1121500773102297238),(1441,9335097462319832473764),(1442,1720444882952634419),(1443,15237582613717973393446),(1444,12544240887016878391373),(1445,228702445502496),(1446,187470759460896),(1447,102767992528886347565015122),(1448,1135032458745290793),(1449,3481897),(1450,1153045214564835488),(1451,26297162157928486757777430),(1452,1148555359906676919),(1453,126034354081518715711144013),(1454,1531292598487629853),(1455,1121523316177813670),(1456,1153061709319880894),(1457,12618144956902162473030),(1458,102768066315863741914849362),(1459,6715317457704702353462),(1460,127556503273553),(1461,229252201357362),(1462,8560320698775009263749),(1463,1540278906014556182),(1464,4686035995257209282592),(1465,1711436586065690677),(1466,122060220833942),(1467,15385147554160458506269),(1468,9371909852130196578344),(1469,1121499673590669445),(1470,1927609366165815349),(1471,9297861642867715055701),(1472,9297884160865851908181),(1473,16712007863),(1474,127008694296791),(1475,1711436586065633340),(1476,1044960472104222856),(1477,14430027923),(1478,1116972981131706408),(1479,1153061709118447806),(1480,16711983288),(1481,125908847091925),(1482,896317493198864519),(1483,139654017376430),(1484,168797668312490710580357389383408701423644),(1485,13614192579538177507398),(1486,33249445004553216240173104),(1487,6124994650490130194503),(1488,16711999672),(1489,69521167673649961752740008),(1490,569516195697485668369336287366),(1491,101166278246535),(1492,4686036001307274641446),(1493,1607845547359404080),(1494,13208422760010325221446),(1495,4564094339509986466142754654273678),(1496,1153045214430601376),(1497,1153060607928934560),(1498,12581165904211053658180),(1499,1153060609605869629),(1500,1153045214095081632),(1501,1044948926359699592),(1502,9445746396066401747101),(1503,103367843513969610435764303),(1504,123314344747336099095494722),(1505,136904701681848),(1506,12839492374438441771036),(1507,1035944471051493460),(1508,12544902962344274600018),(1509,1044962122310688903),(1510,37783433354957087375491120),(1511,1022420481855627428),(1513,981897982156251301),(1514,1067447680156934276),(1515,38388006945228844220153904),(1516,1148541614467629206),(1517,9408839372927153651857),(1518,14020088513048594579485),(1519,77380661434325732129390767),(1520,100617462079638),(1521,1445725306757038142),(1522,38387195225416114324766752),(1523,13208364209916567396390),(1524,1044962121102721159),(1525,1148541614467727510),(1526,846849518089057877544720277510),(1527,828762947891413055),(1528,7748766889280406320438367570681950),(1529,115154243088435586265817129),(1530,13577375654783514107952),(1531,1711437685778513980),(1532,139654017458350),(1533,1153061709319692351),(1534,238047958835236),(1535,16711590057),(1536,37782658519625305644466208),(1537,114362363740231),(1538,77380587570812985120686244),(1539,16711606441),(1540,11400574283493642354724),(1541,1720444882952609847),(1542,67797524066769768370557910805874589762),(1543,1121499673456427141),(1544,107598382910851808959504425),(1545,126035128867289459990429732),(1546,886454532439467932373360123940),(1547,15053020599039849799746),(1548,13577299091390624038989),(1549,138003139313814),(1550,14610321265866765189166),(1551,202317321011248),(1552,1387164214124494853),(1553,1396163717401862163),(1554,136354743525417),(1555,140202162667718),(1556,1153061709319692478),(1557,1153060605445120093),(1558,108202698242201285109932073),(1559,108202698242202934377373737),(1560,936862535100989575),(1561,30225949706249592599789572),(1562,136354408882380),(1563,633901773896640259145234554916),(1564,108208011408953200889102437),(1565,1396183508611162150),(1566,11437229051169969717255),(1567,1144034165945630846),(1568,186931808477266),(1569,1585320400853245984),(1570,1841981044291584004),(1571,14899929223),(1572,140754199961781),(1573,1711437685778587708),(1574,114857251049340193007632444),(1575,208915598762076),(1576,118211393142934),(1577,1711436584052031547),(1578,31435797993673398306619428),(1579,136353871487108),(1580,115464222261428487344062511),(1581,38388006954232195318456352),(1582,1134990128218931324),(1583,1153061709319749815),(1584,1603340298196131876),(1585,1072180899449401205105204060198),(1586,14020966716625668907040),(1587,126035128849273411609469005),(1588,208915598639163),(1589,13208337187768711176199),(1590,1135029716073300092),(1591,1396220891536703526),(1592,13134568226422474448964),(1593,210015244607582),(1594,67798091974239577311694488451628417072),(1595,130857387729111),(1596,1004420926618452022),(1597,108312969494662),(1598,8523251546600273993878),(1599,1026940575633997924),(1600,127008023158934),(1601,118207567093831),(1602,4612100396326377119773),(1603,1711436585125773371),(1604,8043748802220791185540),(1605,1153061709118554175),(1606,981902380337037398),(1607,118211594346631),(1608,1945624866200469566),(1609,15237506058024618049574),(1610,4685968442362444513312),(1611,1139547059999326365),(1612,1139540462862303419),(1613,1117010918779699332),(1614,136354073264205),(1615,13208332683068297371689),(1616,1720506457818873950),(1617,886432171444096440866301599782),(1618,1148557008368713906),(1619,4685909891720541560854),(1620,2941239),(1621,122408425186410819356295234),(1622,119688342092277903713206338),(1623,1004420928631717972),(1624,122060489285782),(1625,1148557009912430780),(1626,1585335794821480477),(1627,103366442524835),(1628,70126220933327874010955926),(1629,9297978721614351212598),(1630,4685743240939995267094),(1631,13614134027244725207072),(1632,3689691126247949647876),(1633,127557107327109),(1634,1711436585126035547),(1635,127552476291141),(1636,1134976383651856436),(1637,127008492937366),(1638,14430126287),(1639,1044949476047986823),(1640,1044948926292172936),(1641,8560316187477793636484),(1642,70126220951332925597876358),(1643,8560298169780749336712),(1644,2924853),(1645,8560298179126598172808),(1646,8560316187478465282246),(1647,226503556464672),(1648,3579091739247865643040),(1649,131407076245695),(1650,9445881522747927675086),(1651,569519521387192253015926259862),(1652,122060220588167),(1653,76473265944715673285705885),(1654,1720444885033402462),(1655,1468220762757849127),(1656,1396172513025081391),(1657,11437445226701466550279),(1658,13208337187768711651407),(1659,122060220711095),(1660,9408961004756541432034),(1661,140752589545632),(1662,68010157747887788702957702),(1663,76775349875234927529214087),(1664,38388006945228844958466096),(1665,77380661123576807480959126),(1666,139104932864184),(1667,1724947384947744828),(1668,140204444491960),(1669,828754701150748712),(1670,6789226070226436947984),(1671,75566202636138020875944082),(1672,55616786560470817214447656),(1673,1914090321751965744),(1674,1153045214564450397),(1675,122060220809399),(1676,968382783885336742),(1677,13577290084191100600337),(1678,950348591616041092),(1679,3984965147614997905425),(1680,123707407540359),(1681,12349218951),(1682,1720444883556876350),(1683,14429511775),(1684,968375085692944519),(1685,1134993426753814652),(1686,562167573797991605099480959979389916266540),(1687,92369513922600),(1688,9187550532977523703905),(1689,136901480038575),(1690,1121526065091354820),(1691,118211795796118),(1692,906265805156997957200971751477),(1693,69520245219352135872135336),(1694,1121527164602982497),(1695,120960709206212),(1696,125908847075538),(1697,1616862093402554430),(1698,1603340847884836900),(1700,9482775003198496850098),(1701,1126026915805282482),(1702,169328817659957),(1703,136904701313193),(1704,68726255165481),(1705,120960574963845),(1706,7748497031952146794153034841309236),(1707,118211594543254),(1708,140754200355045),(1709,3136315825087490465842),(1710,1657385142991847465),(1711,9445881505701805949078),(1712,140752589668572),(1713,123709689569415),(1714,136349979033732),(1715,1013431976714698897),(1716,123709958094993),(1717,1013431976714305681),(1718,4686035991409052614685),(1719,1148545463832297679),(1720,68725114380340),(1721,17114521813),(1722,1013431976714305617),(1723,70126147096801536703266948),(1724,9445881514501254799550),(1725,70126147105816983369056424),(1726,238048294379570),(1727,1139534415078768836),(1728,2039977),(1729,8523224525002509721750),(1730,16040902799),(1731,13134550210372281212969),(1732,841829452995864776645932007428),(1733,101165808402567),(1734,17181712591),(1735,4501446951832616607794),(1736,1148557009912316094),(1737,17181909223),(1738,2287666511357552099350),(1739,1044961022799544453),(1740,1657384043480219665),(1741,1121523315238346888),(1742,14130701413602044952646),(1743,140204444549345),(1744,101167351988359),(1745,17181909221),(1746,1711436585126035509),(1747,968375087236456583),(1748,238047824592932),(1749,122060220809351),(1750,14430150791),(1751,175926021685289),(1752,4807505549463016331527576549130372),(1753,130307430326444),(1754,136904768413865),(1755,1396185707164614678),(1756,9372022477312031572104),(1757,16711999669),(1758,1396185707164639254),(1759,1013411082570743943),(1760,9445881521098660233422),(1761,1914090322020401200),(1762,139102651064525),(1763,1950128461331185702),(1764,1616862088905768998),(1765,1616862093469212710),(1766,2416905),(1767,140204713124024),(1768,77380661420840224833650848),(1769,14093884498193632993367),(1770,1044962120297414791),(1771,138003609215111),(1772,1148555359436914863),(1773,140752589652176),(1774,9224385467731911786650),(1775,1040457421158686884),(1776,1013430876397756576),(1777,13134568224772870971428),(1778,1153061706366836926),(1779,3579078225700204462112),(1780,123155436830816),(1781,1400686560898859058),(1782,1531292599292977237),(1783,1148557009912447198),(1784,114362498449541),(1785,123709958095056),(1786,17181909173),(1787,4612235510914549547037),(1788,1013431975909367965),(1789,17181909175),(1790,1067480668794552456),(1791,8560320698774472654984),(1792,8560320698774741164228),(1793,15906668685),(1794,9335178530961348853917),(1795,1657381842846081063),(1796,126041880375620437686001705),(1797,1711436586065559597),(1798,122060220457095),(1799,484579704875981214396874133141171615416356),(1800,1720444884026613847),(1801,30830486412040401280090116),(1802,2576128491667288936085707345477676),(1803,238048428654640),(1804,209461126332464),(1805,402911936794673563889425295793762731180036),(1806,1585320401457225760),(1807,13208693008427788361832),(1808,136349979132038),(1809,16644284550),(1810,252559716987521837668862312452),(1811,262463237744553761983627837444),(1812,16711999671),(1813,8412679160296561352741),(1814,4685936921015491215398),(1815,14093884489946423287870),(1816,1008926177124515936),(1817,262470492037476332790507159556),(1818,210562651430994),(1819,210562651447381),(1820,13208364209916566986790),(1821,1072180899670766655730818007062),(1822,1387164214124494889),(1823,122060220833975),(1824,103915929854108),(1825,119687567288493311217205314),(1826,77078245444448234050519202),(1827,262474119257666047147430658054),(1828,101165808377992),(1829,11437445230550093045801),(1830,1720444885033345086),(1831,1126024165750923445),(1832,4686036001307274756144),(1833,2535571103424878000936832075251758),(1834,140754200338616),(1835,208915598762037),(1836,1387164214594281513),(1837,10957829906074121445417),(1838,3800484172986658979881),(1839,51177428020752459749913281373636362293),(1840,1531274456680013892),(1841,12617996332616565317651),(1842,169328347742237),(1843,15101255893),(1844,968375087236645000),(1845,896324638614970502),(1846,109412279885958),(1847,8191322743814277611670),(1848,123707407655048),(1849,123707407655081),(1850,1387164214124421149),(1851,104465886945446),(1852,1035945575865442455),(1853,1657439569086054448),(1854,2150158270771006118244577152786476),(1855,13134550210374361653293),(1856,169331569106989),(1857,1842030525804879918),(1858,169878707732528),(1859,279256165937225776),(1860,571990141716308016),(1861,76169189653278907144962212),(1862,13245334270802591015013),(1863,2150190453584401461496005454520324),(1864,25994783133581884581265412),(1865,14093884481147914051617),(1866,1319612968828518444),(1867,1711436585126027349),(1868,14899929286),(1869,1652879341253935148),(1870,2251609940426824538008949281472556),(1871,272378244514577812723161440294),(1872,104465887043734),(1873,1153061709319823535),(1874,210564865777717),(1875,572025879065452597),(1876,139650124464156),(1877,77078245408419437501218966),(1878,208915598770235),(1879,144296839210555928168030771995941166981159),(1880,981897982156111924),(1881,2150175606465360032561454028734468),(1882,227056332455986),(1883,169328347815977),(1884,1720444882952634415),(1885,7305658333200229924999),(1886,9335079391288017813558),(1887,1711436585126035507),(1888,1143994578895945854),(1889,1153060607929073821),(1890,12617964804669589348371),(1891,108202919607636518030991401),(1892,1130533264413204676),(1893,556753465871342752221904209435695251767302),(1894,76473302878739515617616004),(1895,229254349119573),(1896,981897982156128310),(1897,13577375652584423555113),(1898,1135026966690889852),(1899,1135030815786934396),(1900,1144038015041675390),(1901,1035947774888738918),(1902,9408979012007554154656),(1903,77380587633867778487451857),(1904,9408668240540165546146),(1905,1153061707239063735),(1906,981897982156013608),(1907,13134568226422474448932),(1908,1148522920823586978),(1909,1819512527668027438),(1910,756690507694317608),(1911,8818579617206003564694),(1912,103371717749089544889360466),(1913,77380661294707545201705110),(1914,10805313564),(1915,10804756496),(1916,2150158270771006118243477641142318),(1917,92369781587996),(1918,98966583828532),(1919,1148557008301703388),(1920,828755250907365511),(1921,123155839500384),(1922,819741453643202614),(1923,1134993427559137404),(1924,15237474528977861886031),(1925,92362466721820),(1926,7305698876042572267655),(1927,981897982155915292),(1928,9445872506202152607909),(1929,8744801638765108428936),(1930,1932095923027591238),(1931,9335178530961013186717),(1932,1387164214124494893),(1933,633901772974222057192690024488),(1934,9371648620262064889941),(1935,17614319690375003757757909580850020358),(1936,7674633752568625463432),(1937,12349341831),(1938,1720444883556876379),(1939,34894767857393082219737992989214444870743651532828),(1940,61148727136755672392880617003284004930),(1941,549700692219197857197966205078),(1942,15100993705),(1943,13577375654783513657391),(1944,76775349875234925918404774),(1945,1589831148581290032),(1947,2515281263158786803703399991230492),(1948,572010484829167645),(1949,9335097462319832473769),(1950,9187307307807158878344),(1951,12655038448898946088998),(1952,9150287691929185067090),(1953,136349576478852),(1954,16644235396),(1955,9150598491985956929693),(1956,999895335752171670),(1957,1117016417277452433),(1958,1117016414995521705),(1961,1117016417613070540),(1962,68010157747885589478375558),(1963,16644177969),(1964,1148554259388285132)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753178,get4 s2753178 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753178 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2e2211ec2911801 0x103e2e983758782 0xcdc1568bcf1371 0x1764107821304ca) (w 0x1f52156c1b300f2 0x34843d745cd81e2 0x271e03187b29373 0x257c1f489570db9)) (q (w 0x1b403187ae97a3 0x351e07887a09803 0x16542c984190c11 0x1fec4c98e4c9e6b) (w 0x7766c081dc9e9f 0x23b434884151bb5 0x3d463b187e49bb7 0x181e44486071965))) (q (q (w 0x24aa7adc60b0b69 0x212a7aec84b1e72 0x1e5426a87c7110a 0x2bfe2318ad115fe) (w 0x18ca7afc747059d 0x74c3cb4f61845e 0x358c2b747978762 0xfac1d5896a9ec7)) (q (w 0x16e41358abd17f2 0x19c0f28a690782 0x25c45298bd080cf 0x18440e885a284d7) (w 0x25ae2fb8e528757 0x5a534c0f10fd5 0x20ea55ec4ef09fe 0x2ed423e4e5381a6)))) (q (q (q (w 0x23c64788210976b 0x7760ee8d811181 0x1faa7b2c1750235 0x60c7b3c0d31c92) (w 0x18e421586329ed3 0x3dae2dc89468857 0xdda7b6c0210901 0x188c35e4f6f8506)) (q (w 0x3dce3398b8e9ee3 0x7760fa89bf03b9 0x2b7c3e388130d49 0x148c30b84930f2a) (w 0x32447e4617875e 0x3d1e27f8f468d4b 0x3ac27acc5491eb1 0x28e27bac4ed09fa))) (q (q (w 0xd4462c4f778352 0xb0c74081a9056a 0x1d6c406878d1642 0x46a15ac48114be) (w 0x1e40c180d31e8a 0x291c0ac4c5990a2 0x31640accb5d09c2 0x316623181dd0be2)) (q (w 0x36626becd7d100d 0x15bc3ef882f088e 0xaf4261873f1ad6 0x60c150853b0dae) (w 0x5644288327145e 0x316423181dd0be2 0x5664ac893d0d8e 0x124a62cc2831e5d))))) (q (q (q (q (w 0x31c6004d99875a 0xf22600c1830236 0x3cbe1ec83dd0866 0x1e0a7bcc60b0b71) (w 0xae62408a3f0572 0x126629183af0931 0xdc4316c62d16e5 0x264c3ad88070d3e)) (q (w 0xaf439c8a2d1642 0x5627bdc2a1069e 0x29bc15e41599b02 0xa8453d80e714df) (w 0x1a6c3634f7d91b6 0x78c6c28ac69eff 0x5f473b816705be 0x2b1e1b1853b01f2))) (q (q (w 0x17640da83a30b31 0x3dfc563895a9cef 0x4c1cd83d6958f 0x23f45c6804d013a) (w 0x3e0622b8836971b 0xbb45634f8388a2 0xc9c1a78a6e958f 0x10b44b24a6f8542)) (q (w 0x193c561442d892e 0x358c2408b37071a 0x1d042b78a4708ae 0x1b5c15e88fd0986) (w 0x60c29d80d3018e 0x21442ec8f7f12b6 0x2b1c46c82a114c6 0x7742318959064e)))) (q (q (q (w 0x3c47824ac782b2 0x2c9c41e4b3781ee 0x7742318a6f166e 0x3dc3d94a6f81ce) (w 0x1e40c180d31c92 0xa84531885505f2 0x175c6da8a6f11ba 0xbe453d4a6f83ba)) (q (w 0x19941938f7a964f 0x5645378b26966f 0x3c1a537cac70d86 0xc4442980f701e2) (w 0xd3c1678747145a 0x39c60388db0542 0x3df2593c95d03ba 0x300446d87f7069e))) (q (q (w 0x175c0ee82f91706 0x1b0c537895d164e 0x23f20acc159158e 0x34c0a281291ec6) (w 0x173205dc0bb02fa 0x3c43d9414581ee 0x56436645cd81ee 0xb8c357898082b3)) (q (w 0x347a537c1e31b06 0x36040ac4ac782e6 0x2c9e0ba882082b3 0x29ba600cb95070d) (w 0x28cc1884a6f8ba2 0xa8468fcaeb1467 0x7ce13281f29e0b 0x3692783c213041e)))))) (q (q (q (q (q (w 0x3d8e270831114f2 0x28627bdc6131431 0x2ca27bec4dd0996 0x118c3328dd30c56) (w 0x264c3d4855709a6 0x118c23f8783139e 0x157a315c51d09a6 0x204c5f84dd3889e)) (q (w 0x3dfe3ca8adf0f8e 0x3e161768e731261 0x25647c28b3711b1 0x14ec7714f8783ba) (w 0x256c498815905da 0x28cc5ae4ee39f0e 0x2c5a5aec2a11467 0x14ec68a4b1786ba))) (q (q (w 0x21440c182bd0e7a 0x3b8c46c82a116ba 0x118c4988f8712b6 0x7744ac832702b2) (w 0x27c10c8d028e7b 0xc9c36b4d0385da 0x2fb65f685568daf 0x2564193818b0e79)) (q (w 0x14b441b473d83ba 0x3e1e51683109dc7 0x37427c4c53b0611 0xd8c3dc4dd18a76) (w 0x1cf40ac89ac9f17 0xec41d78e3282b3 0x26b65058d248e7b 0x1d1a505c71704c1)))) (q (q (q (w 0xb3c4288e339f0e 0x29ec0738f4501a6 0x39cc46c82a1069e 0xd6447e4f8783ba) (w 0x1b2a1acc0d3018e 0x383a7c3cf870d36 0x19b41d58731034e 0x25b43bb87c70e6e)) (q (w 0x1e443ca84d1098a 0x118c4b289b10932 0x18342bc82a10a3a 0x30843358bd08933) (w 0x2d6c3bb87930f8a 0x2054406880f1642 0xa8428e84631a4a 0x126624c80e90af2))) (q (q (w 0xd623cac44f0c6d 0x942404bd18bb2 0x28b44e782bf1b12 0x182c2cf8f6a9f1b) (w 0x3dae35181c5075a 0x1cd43bc83190579 0x118c5168b5b0eee 0x77415081590d02)) (q (w 0x34c7a247798af2 0x236478288511f1f 0x3e4623181dd01f2 0x18e423e86710b05) (w 0x154c2a883190e6e 0x273c1bb83710bda 0x1d2c4b987df0eb2 0x28622c1c2a1059e))))) (q (q (q (q (w 0x160c1a4834d1692 0xa8451689cf1e32 0x1af41148b248b07 0xb3c1a38349069a) (w 0x145c2c187470fb6 0x1a0423185150a36 0x5644ad867311f6 0x19c22c1c1dd0542)) (q (w 0x1f9c39b81390606 0x1e0c22584490e22 0x13540b88de70f1a 0x21441928aeb1482) (w 0x251c47e857901a6 0x287c0f1829f0562 0x118c1b189cb139a 0x3e440ee895b11f6))) (q (q (w 0x1a044ad86c11262 0x3d7a181cf8702b2 0x1de60ee82a10ef2 0x287e0b9829106ed) (w 0x3c144288f91164d 0x1b04498830311b2 0x7740ac8f8712b6 0x74416a430388c6)) (q (w 0x1ccc1d780e9069a 0xc643be84850dba 0x3c6415e8c2108fe 0x28b44e7877716b6) (w 0xa840ac868108c6 0x273216ac57903ba 0x18040d785930ca2 0x1da2242c887013e)))) (q (q (q (w 0x11fc0018a4189a2 0x2c964e78f8d0902 0x2c9e7828f6510a1 0x131409087050e25) (w 0x1b4c19183190356 0xafc23f800301d2 0x28b44e78f8d057a 0x1c4e2318f050542)) (q (w 0x17642428b2711b1 0x3e4423181dd00f2 0x24f40ac86c11262 0xc0e7c3895b0606) (w 0x251a242c6e706e1 0x1f7c7034b279ef2 0x2ba41308e251022 0x2d260028717069e))) (q (q (w 0x12442c18369059d 0x11fa703c1dd0542 0x273c18884811732 0x221c7364b99945a) (w 0x3de61c78f1e9c4b 0x389442883251ab6 0x251c2e9840f1712 0x308c01f8491110a)) (q (w 0x1d1c3e18ae9059e 0x118c23d85811732 0xd3c03c82a111f6 0x1daa01fc5210a46) (w 0xafc240847f004a 0x1d1c51689cf0622 0x12461508463059e 0x53c22b8245011d))))))) (q (q (q (q (q (q (w 0x2ec0698d6b0ade 0x66c428820d0a02 0x356c51c8317064a 0x1dae0be80790542) (w 0xdc431c83230811 0x111c22e882f0522 0x7143b5838d07ba 0x1d6c3a387db15d2)) (q (w 0x124407580e91f1a 0x148401f893d0bb2 0x1a0423185150a46 0x77415088fb02b2) (w 0x1026498834f00f2 0x264c0028d251415 0x1e343c181a90e9e 0x282e1a784811472))) (q (q (w 0x251c5a485d316d1 0x20325b4c8fb03ea 0x185c69283e905ea 0xeb457942f58af2) (w 0x1d345c48adf1c4b 0xbd44a38b690ba6 0xe341c783930dba 0x118c23d85811416)) (q (w 0x77415088fb03ea 0xd3c58680e901d6 0x2ba47b58af285eb 0x17643a38791101a) (w 0xbd449e8a0b9f1a 0x102458680eb01d2 0x24c4360895b069e 0xa8447d815908c6)))) (q (q (q (w 0x1e40ee8303145e 0x4a404c8c9c85eb 0xd240b181671432 0x251a204c8fb068e) (w 0x102447e8779081e 0x20bc08880c701a6 0x160c14882890506 0x5d403c88fb08f6)) (q (w 0xc0c5178f0510a2 0x146c28a846303ba 0x160417a851d0a2e 0x1f6c69c86308813) (w 0x2ed436f85790e8e 0x305c1f485f3071e 0x3dda36fc7d71782 0x2ed636e8b698726))) (q (q (w 0x102407580e90dbe 0x28bc47d81dd08c6 0x147428b851b0606 0x25e4167440985ea) (w 0xc8c18c874f0f52 0x12046ad878d139e 0x45204c9d8542 0x273c389847f1483)) (q (w 0x182c33d4d3988c6 0x20dc1fe85ff046a 0xf5c09484470872 0xd1c1d6816302ce) (w 0x1f6c16784971de2 0xe3469c87470f22 0x1e447d8681193a 0x3c1442882a102ea))))) (q (q (q (q (w 0x7740fa8303145e 0x145c28d851508c6 0xbd428e895b0ce6 0x102449e85d902b2) (w 0xa54149822a8cf7 0xb3441781c5041a 0x25e464ec887143e 0x28e419183190336)) (q (w 0x25e615088fb1ab6 0x20bc0d78bdb0455 0x2f6e4438a1f193a 0x25414480a1105d) (w 0x2e3447e8a19088e 0x6c1c880210046 0x1cb2049c09311f6 0x1b7436a8c750512))) (q (q (w 0x59c09481250126 0xd1c1a4834d02c6 0x1ea43ed897917b6 0x1c4c3ad87470dee) (w 0x39c07580e9162e 0x102449e85d90cf6 0x147428d851712b6 0x5d403c88fb0a2a)) (q (w 0xbd478288510542 0x7740fa8303145e 0x2b84568409388c6 0x38dc30b842f04c2) (w 0x7740fa846307d2 0xe4646489648143 0x10260b989db143d 0x2fb42bc81d10cdd)))) (q (q (q (w 0x25c43d482cd1e32 0x1e0c4e7874f1642 0x1022337c2a10f1a 0x167c1304409889e) (w 0x25c44c98b630d46 0x1d3c0028ae90e2e 0x28e43c687830352 0x3ac1a784630902)) (q (w 0x11fa130cca701d2 0x7145cf467b8cde 0x1e4437bc2cd15e6 0x103c4a382d50e8e) (w 0x31c06988fd012a 0x102407380eb105e 0x1e447d847b0722 0xa842318f0510a2))) (q (q (w 0x1a6c0498a2f03ba 0xbd42a683030d96 0x3c6445f48c98b02 0x1d3c59082d505a2) (w 0x7d44b287990f22 0x389a45fc1dd0542 0x356c51c83230352 0x5cc1bc41a98542)) (q (w 0x28b4394875b0106 0x69c2fa82890e7e 0x1bcc39683231d02 0xe3c1c986cf0daa) (w 0x3c1445f80e90352 0x1cea041c46303ba 0x10c399836b182e 0x2c841688f19057a)))))) (q (q (q (q (q (w 0x259426287990e9e 0xd3404180eb1362 0xa8447d88c90692 0x1a6c04981dd145e) (w 0xbd42a683030d96 0x1b3e04a86f68353 0x1c4c47e87470f22 0x3ac41780c701a6)) (q (w 0x7d41c8840901ce 0x3c14428807911f6 0x213a379c2a108c6 0xc8c1b587331bce) (w 0xe341ec46f788c6 0x2bcc1d686f71ab6 0x1e447d87910f52 0xd341a482a108c6))) (q (q (w 0x3a540d5473b945e 0xaf415f80010646 0xd3439d8a2d0e26 0x24f42ec86f30692) (w 0xa8417a80930352 0x7740fa8303145e 0xae415a409391f6 0xa947bc86430c7e)) (q (w 0x1cb42f98c588353 0x308436e86d507d2 0x1e3419183191642 0x6ae7bc84811ab6) (w 0xad62408f3708fd 0x6a45cc87db0355 0x6ae76188508353 0x14841a78b991ebd)))) (q (q (q (w 0xae615084630a46 0xbd65238d1508fd 0x2144188874102fa 0x3e1446c82a11d86) (w 0x24c0ac81dd08c6 0x20da181c9310a2a 0x20da379c4ed09fa 0x2ecc2b88cfb09da)) (q (w 0xec45ab473b82fa 0x381c24b41d383a6 0x1e343c1874f12e2 0xa8423184811ab6) (w 0x56428a8c5f11b2 0x774049851d12b6 0x48405b8646909f 0x74c1a486d50ce2))) (q (q (w 0x1a0423185790ef2 0x2de0ee82a102b2 0x28b415e88830b05 0xd1c11682cf0e8e) (w 0x251c0ef8ac11602 0x1cdc39a8707016e 0x213c1c783931c86 0x221c47d84631e0a)) (q (w 0x236415085170a36 0x56428e895b18be 0x2de0ee85150126 0x3a45da88fb0dbd) (w 0x317c46c80b701d6 0x147428d851712b6 0x77423185150606 0x2de04988fb02b2))))) (q (q (q (q (w 0x36f446c8a2f1ce5 0x256c4b287990e9e 0x2ae40ac41df83ba 0xc0e49880b703be) (w 0x6aa2c1cbb31261 0x1e6459083110a76 0xc0c46c82a112ca 0x24c0ac81dd03be)) (q (w 0x20da0d5c931016e 0x3b0c0efccfb0a5e 0xc0e498817d0b06 0x264c36e842f15e5) (w 0x1ce41c7839312e2 0x214419283111ab6 0xd3c07580e90606 0x256c79688d90542))) (q (q (w 0x23ec0ac81dd08c6 0x6ac49880b70126 0xc0e12882e28357 0x5640d58ab91261) (w 0xc4417a87408c8f 0x5f429d891110a2 0x6ac32388d90542 0x24c0ac81dd08c6)) (q (w 0x3dfc4a341ab9262 0x34c44b88fd111a 0x36f446c8a2f018e 0x3ce43cc88510e9e) (w 0x77415b895b12ca 0x78418142f58b02 0x27c06388fd0432 0x26c426180f901a6)))) (q (q (q (w 0x27e1768673110e 0x27a181c2911a35 0x27e0ac82f50126 0x2bac26a817115d9) (w 0x27e231809f10a2 0xafc240877d0b09 0x3c6439989b1057a 0xd241a68b21139e)) (q (w 0x25941c887990f22 0x1a6c04f88d90542 0x1a040ee846305ea 0x27e0d580b702b2) (w 0x34c0638f0111f9 0xbd64ad8f3910a2 0x2d222c2c34f0931 0x305c30987190e92))) (q (q (w 0x7740fa84c51782 0x282323c6dd069e 0x1264323847f0cde 0x1436e871b0ede) (w 0xe3c1c986d90daa 0x9841a780eb01d2 0x7740fa8463145e 0xbd2050c95b11f6)) (q (w 0x3ce442880a102ea 0x257a050c0e712b6 0x2f0439e860f138a 0xbd623184d1098a) (w 0x2142293c3490a4d 0x340c46c464789ea 0x19ba338c093110e 0x33c460b80830692)))))))) (q (q (q (q (q (q (q (w 0x1d1c3d4847f0aae 0xa842bc82d505ea 0x143b786dd0daa 0x20e23181dd16d2) (w 0xb56069888d1ac9 0x31c069840f11f9 0x2144041894700f2 0x19c478280eb01d2)) (q (w 0x23ec0ee846308f6 0x28434d80e70b02 0x20e05b81ab013e 0x27e290834f0921) (w 0x2f92050c73b1261 0x160c0ef40b78522 0x286498817d0142 0xc420d5c1590126))) (q (q (w 0x130c2808851106a 0x2b641b286b883bf 0x103e33988870d2a 0x17641d18bbb07b1) (w 0x13d441b8f4500da 0x20c49e840f0a0e 0x317c46c8f0510a2 0x24c0ac851d12b6)) (q (w 0x118c0ee81ab0a2a 0x19be30089e88923 0x357c58b8ad90456 0x21440ba84910ce3) (w 0x256c62f88d91e0a 0x77423185150a3a 0x24f4049888702b2 0x2362248c1ab0106)))) (q (q (q (w 0x3ce44288a2f17a2 0x1b7e0d58083127a 0x1b7c4ad80f91a05 0x1b7e049888711b2) (w 0x20c49e88fb1415 0xd3c15084630922 0x77465380e901d6 0x3d62383c6df0356)) (q (w 0x19cc20786910bfe 0xe441a386b8881f 0x141c7ac867101ce 0x1c1c4ad8673081e) (w 0xa84782885102ea 0x77423184910dbe 0x24f4049888702b2 0x1a42041c1ab0106))) (q (q (w 0x24e2ff839b1d92 0x2c3a0acc2b9013d 0x6ae22782911e66 0xae646988731255) (w 0xfa2207c6dd0ea1 0xe3c3b78bc10cf6 0x98400286dd0daa 0xd3c28e846316d2)) (q (w 0x124665380e901d6 0x343a338c251171d 0x157233dc0c3024a 0x34c236fc631165e) (w 0x294c60a47079942 0x396c15f87390e6b 0x1d4615081a30e77 0x12523bcc1a112f9))))) (q (q (q (q (w 0x3ac0e9477d960a 0x213e682889c83a7 0x1e0c3a783010ef1 0x28d423f43018f1a) (w 0x68420783009107 0x1e3459082bd057e 0x2e8442543018542 0x1d3c1a78e4a881f)) (q (w 0x7ec5238f6c917f 0xafc0ff82010e82 0x1c7c72583530ef2 0xa841f18f8d0e8e) (w 0x2b720fdc751039a 0xd4e31084410886 0x9d413b8ab316bd 0x2fc2221c62904e2))) (q (q (w 0x294c4c9849501ce 0x1cf41fa449592e2 0x3aba464c63f054a 0x1c9c39a49118cda) (w 0x68c2c587bf0f6e 0x25cc13f47358af2 0x1adc2208ac092f3 0x384439e46b78ce6)) (q (w 0x3a44b2497d95a2 0x1834231851d12fa 0xd4e1a9844292fb 0x2b7c408858d12f9) (w 0x1f243e3896d16b6 0x15e4231887f0f86 0x25f63218a3e8887 0x1e2459087bd0fe1)))) (q (q (q (w 0x9c417149c58f1a 0x282e19787fe93d3 0xb0a090c7050241 0xa8c55f47059642) (w 0x294c3f385f517ce 0x28d62bc8783138a 0x29361618a4d0fe1 0xd9419b866f1601)) (q (w 0x4843b3466f9582 0x18a42208f2a8243 0x2ae62c384808ecf 0x23f2570c2490379) (w 0x34c0638b890782 0x20d46104aed8232 0x2c0613b8ab2906b 0x2c1607581cb0ef9))) (q (q (w 0x3882213c4271c8d 0xb8c16f81eb0562 0x2d6e30a8a18965f 0x20d61c9897d1069) (w 0x1df43cc81f91b51 0x7e6150846312ca 0x2d8e2c88ecd0b29 0x6ee1d181bb0b29)) (q (w 0x23f25c6c04f0b6d 0x141c772406780ce 0x1e45254b8f89ea 0x2e6630f85b49497) (w 0x2e7e1d181b51bbd 0x334a5dac0c70f65 0x1f1c60a4bbb875a 0x2f460d1874b16a6)))))) (q (q (q (q (q (w 0x24be5298993125d 0x7ec39c89730f45 0x73415081d3057a 0x30ac3f84bed88c6) (w 0x28b44e7896d08fe 0x30ae79885b68fe3 0x59c0af852f133d 0x8ac58085b6933f)) (q (w 0xb5e15782d71302 0x11fc3c68e3b0f05 0xe4c36e82f49303 0x118c2bc81a3147e) (w 0x2c843fe42f58b86 0x8ac58f8b988ffb 0x2b4e1cd8ad29603 0x25c44c9842f15a1))) (q (q (w 0x2da415f86dd0e72 0x2c3407482a108c6 0x8aa217c51d069e 0x2f4472547f98ff2) (w 0x27247254b1f869e 0x31662e08ee69733 0x30dc39f85ef0f7a 0x19cc64ec1a30586)) (q (w 0x340e1d885a49943 0xdcc4f9c9f31689 0x317a687c34f0e02 0x5cc02e4d159eb2) (w 0x1ce4262826a9a37 0x28e415f8883071e 0x9ae150846316d2 0x92601a82490b25)))) (q (q (q (w 0x33c43d183490311 0x6740d0874f1c96 0x118c23f88830f1a 0x164a69cc1cd0542) (w 0xb926afc0350482 0xd2c30c4d6581f2 0x3ba2350c6a10d3a 0x7142dc435d86ba)) (q (w 0x1a8c1d68aa10c16 0x25c44c98ad1168a 0x14743c687830e9e 0x30544a54b45869e) (w 0x23d26efc1a311ba 0x17144e24e079642 0x3382710c46308fe 0x1e0c4c9851d1d26))) (q (q (w 0x386a71dc46308fe 0x386e4a5890312aa 0x386c65985ef1bc5 0xb0c44183190c86) (w 0x1e243de87270346 0x11fc3c68b211d6e 0x378c2e288349bc7 0x378e0d18883054a)) (q (w 0x24dc69c8dfb11a1 0x118c1f18de31272 0xb0c71d88829c37 0x118c23f878d1642) (w 0x24bc70889109c87 0x170c306844b1646 0x155c72181a3126e 0x1b8c28e837f18e6))))) (q (q (q (q (w 0x1ea43c189931c36 0x1e345908eb7139e 0x28d2488c46308fe 0x220c306863f054a) (w 0x170c0d18de3106a 0x24a4473892d1256 0x2446231847f1222 0x169412b83b10ffd)) (q (w 0x24dc55f8ad90b86 0xa8c49c887911d6 0x6840d18643054a 0x244418b82c3057a) (w 0x1e0c5908a531d6e 0x2446231847f0f1a 0x1f0657287c10b49 0x24ac58f8dfb119d))) (q (q (w 0x22fc40a8d24946b 0x130c6c98910917f 0x29142aa87569223 0x19cc34885ef0b8a) (w 0x396e1af8c7c9c37 0x378c3c683170e09 0xbd2382c1a308fe 0x1edc0e787e7054a)) (q (w 0x170c2bc8c591666 0x252c4818955051a 0x17bc3318673126a 0x68c23186990d2a) (w 0x294c6fd8dde85eb 0xb0c39f8b530e72 0x1f7c3828e1b0346 0x377e0d182c30e7e)))) (q (q (q (w 0x377c4958ca11269 0x118c38282f5062e 0x124c020896485eb 0x2c844b88eb70ffe) (w 0x182c31987e50fb2 0x370428a836516c2 0x2b642f783eb04ae 0x1a5434888ed062e)) (q (w 0x250414685c30ce6 0x24e443c88eb126e 0x109a650c46305ea 0xe45688c1f1646) (w 0x1e443ed880d07c6 0xa342e287f10e3e 0x118c28e84d1098a 0x1f6c31944278346))) (q (q (w 0x171430687f11bbf 0x3884213892b051a 0x1a6434a85ef0cc6 0x184c114442788c6) (w 0xd2c1a887570c6e 0x171452283710aaa 0x14742628c73051a 0x1cfc3ef87391326)) (q (w 0x11fc1f18a2d0eb6 0x68c1618741148e 0x10047934de388c6 0x24ac14685c5110a) (w 0x12041c78de3125a 0x1f7c52383e308fe 0x1cfc3a08a531326 0x109c18b82c30e72))))))) (q (q (q (q (q (q (w 0x109e34084630346 0x1a542f786630e45 0x2c843ff47238d32 0x26c43c6819d0082) (w 0x118c23f8e430dc6 0x2efc3b44de38a3a 0x297c4b88205004a 0x1f6c3ec80570e4e)) (q (w 0x105431980ad0fca 0x1a4447685ef0842 0x20a414688eb1272 0x14742e1860d0356) (w 0x20541d88e068843 0x1084331869d07ea 0x25c6f184d1098a 0x1c8c18b8ad904ae))) (q (q (w 0x18340d5882902ee 0x24dc146851d0b86 0x24e443c88eb1252 0x118c6c98ca1084e) (w 0x23721fac9110262 0x252c2e287351bf6 0x1a6434a85ef0ce6 0x32cc2f789c48843)) (q (w 0xc5c19288550b8a 0x1e3459081a30586 0xc940b883788d3b 0x1a744948849051a) (w 0x212234ec78d0ec6 0x3992391c92915d6 0x390c3c688471642 0xbd239ac46308fe)))) (q (q (q (w 0x1a7423f87230986 0x135451a42f588c6 0x68c39a84c3084e 0x3ce4424442785ea) (w 0xbd421387239252 0x15d217ac3f51b26 0x19d476c83f582f2 0x2afa213c5010d2a)) (q (w 0xa8c59c8c590bea 0x1f9c5a987bd054a 0x327439c873f0cc6 0xe4c21383170586) (w 0x240c4aa8579147e 0x364c2e281a31296 0x14ec6e0442788c6 0x109c33988ed07d6))) (q (q (w 0x2502213cd930a02 0x109e28084271f12 0x1a643f885ef1bbd 0x318439e47358b8a) (w 0x1ef415288851c22 0x1cfc6c78a531326 0x327416186630e72 0xe4c1c78735062e)) (q (w 0x15e43068a3f06fa 0x171414681a308c6 0xb0433a8eda8fe3 0x1fc40c18ddb1766) (w 0x31fa213c4270a02 0x3b0c67d8bb30a5e 0xbd46c9842702f2 0x24463138b60884f))))) (q (q (q (q (w 0x21f44a586730ce1 0x19cc43988dc8ce3 0x2ce43388c9d039a 0x3904161873f16a6) (w 0x1c142618421062e 0x10866c984630346 0x24e42a68d391d79 0x944488467191d6)) (q (w 0x27d44768e4107d6 0x250433986710986 0x364c2108879126e 0xc9455f884a8843) (w 0x17d459c82c31b0e 0x1c9c59087bd0bbe 0x1e244e282a50546 0x11fc44188350f1a))) (q (q (w 0x20aa338c5c50346 0x5ac0b6857508ba 0x1fc44258325148a 0x19c623186710986) (w 0xc945f6887311a1 0x24e449b88490b86 0x109c2108d930ce2 0x2eac6a242f585ea)) (q (w 0xbf46118e268843 0x1f9c1a38cf1057a 0x69c35b874f1642 0x220c772878d0f06) (w 0x130c27a850708fe 0x2da42bc88951146 0xbf623182a103a6 0x2d846c2811113f1)))) (q (q (q (w 0x2b641f783650cf6 0x224c17e869511da 0x22ac3398dfb0cba 0x15fc42c848d08f6) (w 0xbf644f8d931142 0xbf46fd85851125 0x228c6c988a10b7e 0x317a17ec89f112a)) (q (w 0x338445588930a2a 0x13540b88f391e0a 0xbf623182fd1072 0x2ecc160852f1dc9) (w 0x109e28081791d86 0x1616339817d1ba1 0x308c0d446719b26 0x185c39c866b12e6))) (q (q (w 0xd3c0e983111b1e 0x22ac43988930542 0x109c41c83250ce2 0x364c45085790b7e) (w 0x1a0423182fd113a 0xbd444f88951146 0x2b413482968353 0xf0473642698166)) (q (w 0x81402b83d905eb 0xafc1c6873f16a6 0xbc446e82a11472 0x223c2318ba10b9e) (w 0x34c6d08bb485fb 0x9aa213c17505e2 0x68c5e881cd0f46 0x9ac21388dc84d7)))))) (q (q (q (q (q (w 0x17140d182fd1296 0x24d44818955051a 0x1afc3628681166a 0x109e1af87ec85fb) (w 0x109c1af865105ad 0x31cc4048c6085af 0xa84582842e884f 0x390c268851d08c6)) (q (w 0xd447bd46718346 0x391a382c4090356 0x2b4401c86370c26 0x1cfc4b88b530fbe) (w 0xf043ea47e78e72 0x1d406980c71712 0xc8c18c8705103e 0xb0c2aa87e68e0b))) (q (q (w 0x17140d1828d148a 0x173c71487048fcf 0x166c3f3867108f6 0x171421384d1098a) (w 0xf8c0d18e430a3a 0xd2c707470588c6 0x25c469687bd177e 0x232415f87390e7e)) (q (w 0x10841c981c90bea 0x15e43068a3f1d3e 0x1714213828d08c6 0x390c26284d10a3a) (w 0x31c3f047ed8346 0x1fc617880271b42 0x1fb4469817501f2 0x171421386710e0a)))) (q (q (q (w 0x109e1f1851d0346 0x1d406383750f41 0x134461988290036 0x11fc240840901d2) (w 0x2d141a78ca7160a 0x173c71488d10542 0xdd628e846308f6 0x1c1617880f90235)) (q (w 0x329c0e980e903f5 0x1d438288d10542 0x18340d588291dee 0x24e41ba89370b86) (w 0x118c28e83e3084e 0x1b6477541fb8262 0x308c01c8371038e 0x25c45a9875b15d2))) (q (q (w 0x1ce439f8a2d12e6 0xa845b4834f057e 0xa1a1bac1a308c6 0x1c7439c82bf054a) (w 0x12542f58e14850f 0x7242fa82871326 0x10841c9838f039e 0x15e43068a3f1d3e)) (q (w 0x233c71482f11256 0xa340d185c506ea 0x7ec49488e7125a 0x7ee362846305fa) (w 0xbf634e8b651269 0x19c44258e291079 0x20fc424884d0fda 0x1d438244279e72))))) (q (q (q (q (w 0x233c0b5816d104e 0x17141928375148a 0x239c4968847051a 0x7ec17e84271252) (w 0x6a435f86c508c6 0x2ce43a28ad683f7 0x259217ec34d038e 0x28b44b8875b0596)) (q (w 0x3bac15d8aad0e72 0xa342318b050db2 0xb2e17e82a10346 0xe638f87910071) (w 0x3432213c6151ef5 0x22842df860d0356 0x2de444f8e2905e2 0x227479c8839091a))) (q (q (w 0x1d3c5a446719156 0x1c642c388150932 0xf7c2248613085e 0x124413080eb01d2) (w 0x224c5b4834f194e 0x225445184630ce2 0x123444e8b79113e 0x1b1435f81fb1156)) (q (w 0x270c61b41a98352 0x24e04985ff082e 0x6a20fdc67706dd 0xd7c3fc42619b46) (w 0x1bda1b7c6970c02 0x1d6c3d48377069a 0x4841cb43df8632 0x120400180e90da6)))) (q (q (q (w 0xc641ef89cf1f1a 0x13446f382a11e0a 0xa8455a846319c2 0x1e4436787b28243) (w 0x3e3406980c70e8e 0x118c1c880e701d2 0xf7e03a82a11206 0xe344b88e2507b1)) (q (w 0xdac15e8d5b0e72 0x5cc419807507be 0x25544818b050242 0x118c7828855051a) (w 0x310c73e43df8542 0x105e3ad87a906ee 0x2c9423f8a410901 0xd2477c442f939e))) (q (q (w 0xddc1bc8c43069a 0x182c2f786348923 0x66c2be8d3d0b26 0x154c69c88831296) (w 0x1ea43ed84910aa2 0x146c28b842f0eb6 0x12fc46e82a107be 0x240c4aa828d0baa)) (q (w 0x98436286bf126a 0xf7e0d4858108c6 0x12662ff85070d21 0x23c10ec21d06cd) (w 0x161e2a08ee4811f 0x1754338c6bf0cb1 0x6a41ef88ab0cef 0x3ad43bc80ec87bf))))))))) (q (q (q (q (q (q (q (q (w 0x1e0c0d080410e9e 0x1b8c4d88e3b0f1a 0x1a54261847f1c86 0x147423183170632) (w 0xc45b1404187c6 0x27bc33180408d3b 0x3e343ad880d06e2 0xd3c65380eb01d2)) (q (w 0xf8c28e84630542 0x3adc1a887fe8083 0x3cfc24946cf86e2 0x1b4e2e181cf0762) (w 0x305c3d5879f1b85 0x1bdc6f38ce10f9e 0xd441b586fd0e66 0xf8c28e868108c6))) (q (q (w 0x34f2371c3190646 0x155436846f786a6 0x34944058c95101a 0x1c6614685c30c1a) (w 0x234c06981450ded 0x102440f81810e32 0x1b1434d8463091a 0x2f0467047458a3a)) (q (w 0x1b8c1b587330c26 0xc643a2835106d7 0x14742c084630646 0x20f446a828d07c6) (w 0x1d41ec46e39e72 0x2c3c1d6838d103e 0x291c4ec8ad10902 0x118c39c874112e2)))) (q (q (q (w 0x297c40647798a3a 0x1d54309839706ae 0x1bfc50c80010eda 0x3adc15e87ff11ae) (w 0x378c26884c50ef2 0x1b8c3a2834b06a2 0x147425f88d5107a 0x16042ea83e31e72)) (q (w 0xc0430989528003 0x1a8c1918319038e 0x20341b88ae918e6 0x3a47c6875b0e8e) (w 0xd3c6538b05117e 0x118c14680010542 0x61f1851d0b02 0x3e34450880d1a49))) (q (q (w 0x39c07480eb0dee 0xa841a78ca71df6 0x123400084bf1126 0x1b1434d858108c6) (w 0x61f18f390a3a 0x1474231832306d5 0xdae1a8834b07c6 0x36241c6801b16c5)) (q (w 0x24ac180857d0902 0x2c3458288bf01d2 0x12fc46782a1069e 0x239c44e858108c6) (w 0x1f421cbc5d5125a 0x1b8e6ae86330806 0x392c19283010569 0x3e343ad874706e2))))) (q (q (q (q (w 0xd3c04f80e901d6 0x148425f88cf0542 0x24b414683970a46 0x118c000889d11ce) (w 0x636285810d02 0x182c3068d3d11a5 0xf7c0008260813f 0x1d3c13f40018352)) (q (w 0x1e343c18171042e 0x1f7423f8ce10c22 0x1a542f7822d0986 0x1a0418b8cb30c0e) (w 0x163475941a98ce6 0x308c4af895708fe 0x25c452989cf12da 0xdc43ac875b12e6))) (q (q (w 0x1a42130c57908c6 0x1f0c2f789cf1882 0x2d84305829d0fba 0x7340d48261068e) (w 0x118c6c988bb0af2 0x19cc14688af117a 0x35720d4c8b90b8a 0x1d8c3ef83770aa6)) (q (w 0x130c23f878d0f12 0x182c1a3836504a2 0x6a428a8def1b22 0x21742318dfb115a) (w 0x17144628673051a 0x44488da31172 0x16344a781fe8353 0x2312130c9570756)))) (q (q (q (w 0x6a445b8d930b0a 0x368c45c41a98002 0x22b41a7871884ff 0x364c6fd88bb072f) (w 0x26221efc51d08c6 0x371a2a9c5711766 0x1a8c40c88150c86 0x33ec7ba85528b0b)) (q (w 0x6a41ef88b702fa 0x20ea0d4c0011122 0x2e241e08e6d1e72 0x207403a817b0dee) (w 0xd3c653840901ce 0x173c5d08e291536 0x147442e848d08f6 0xe5a1efc8c5116e))) (q (q (w 0x207403a817b0e0a 0x241445d85c30356 0x22dc28e846307be 0xe5e35f88c50d8a) (w 0x6040698b1b0235 0x22441cb81a887bf 0x2c8475b40018002 0x1a540fd86988353)) (q (w 0x1adc48841fb95b2 0xc1e1838340872f 0x1b8a2a9cedf0d21 0x1e2459087df1d6e) (w 0xc42371c28d0f1a 0x1bde150834f1d0a 0x1d163008f111685 0x148c29086e30569)))))) (q (q (q (q (q (w 0x1f4446b8484856b 0x6a43f244858e6e 0x6a61468637090a 0xd2242c96f0ead) (w 0xe345b1422d845a 0x1fe61418eea8ef3 0x15d42b984fd1311 0x2cea404c17d0d8a)) (q (w 0x191c12848198c3e 0x3d6446c8ac11e0a 0x24c68a8ea3106e 0x15f46b78673110e) (w 0x141c5e985928127 0xdbc5b1868d09ea 0x19cc40c8ad901a6 0x1642323c57d1ade))) (q (q (w 0x13d4283859317a6 0x2a3441748198d1a 0x2c14073812102e6 0xa3447d894d03f2) (w 0xa8417d81750b8a 0x118c049864711b2 0x229c61285c3128e 0x446088870b7a)) (q (w 0x191e58b822a83f3 0x34c34b8f450c02 0x7e428a8dd915b2 0x19cc44381751032) (w 0x251c049857d1ade 0x16f44538c250b86 0x7e623180011182 0x2bac19281711699)))) (q (q (q (w 0x20fc0fc8850907f 0x118c46088a7051a 0x18745ac41f98002 0x13d428388371eb2) (w 0x3b44d848bf8ce6 0x220c4e782a50072 0x68c231847f106a 0x25404e845e81db)) (q (w 0x7ac1ea8055082a 0xe3471181190782 0x24f42f789c50902 0x3e4597869701f2) (w 0x11640458f20906b 0x5cc7ac882f00ea 0xc5c56c8a451bb2 0x23260ba8673110e))) (q (q (w 0x19cc1b188bf1069 0x118c73182ca906b 0x154428d84908597 0x25c44ec875b0596) (w 0x131439c8741145a 0xa845b48883057e 0x68c464883511b2 0x153447d894d127a)) (q (w 0x229c146883f10a2 0x7e400084631182 0x3d646ec86468597 0x34c30085ff1e8a) (w 0x206433988870d2e 0x5d42e5857d1ade 0x1a3c19f80348c8f 0x15f42e580930c8e))))) (q (q (q (q (w 0xa3441f88510596 0x423188c1114e 0xb2e3078e9c8127 0x73c7578a6b050d) (w 0xc8c18c82cb1d3e 0xe4c1468de7148a 0x118c2bc8a3f071e 0x3abc5cd46478346)) (q (w 0xc641658e9f1aba 0x20662bc828d0646 0x124c59c859f1ab9 0x1cfc4b88b530fbe) (w 0x155440c82c30e72 0xe3c13580ed098a 0x68c2318579147e 0x167e7778b5881db))) (q (q (w 0x3e432380ed0a2a 0x20fc428836302ea 0x9ac46c8463051a 0x229c4a388fb129a) (w 0x3c243ec40ed9182 0x17bc12b86331432 0xc6434b836f0596 0x397a135c3170646)) (q (w 0x25c45168a5f12be 0x379c1bc87590eb6 0x74c090436f88c6 0xdbc13588d90542) (w 0x253467084c309a2 0x20fc428888711f6 0x4862318de7127a 0x9ae1b180f90b3d)))) (q (q (q (w 0x10bc3ad87a90921 0x146c13588d90542 0x379c0ba81210a2a 0x20fc42888fb129a) (w 0x118c46088a7051a 0x7e404980ed128e 0x108a090c0010ce6 0xe6c28384590116)) (q (w 0x39c7b2442f8bfe 0x73469c85510efa 0x9ac46c82fb0542 0x20bc03a842f1eb2) (w 0x2534090816b02e6 0xa3441f885111f6 0x251c23188c1114e 0x7e404980ed127a))) (q (q (w 0x282049c0010ce6 0x15c2076c9310d82 0x24c07641219dc6 0xde2049c00112b6) (w 0xc5c227817313b6 0x17fc2178697105e 0x14542a48f59192e 0x109c39a41f98ce6)) (q (w 0x1f9c18b83230632 0x390c26184d1098a 0x124614684630346 0x1d140fd82d71cb5) (w 0x18843b342d78afa 0xee40cd85b31686 0xb5c2618c971c86 0x221c246817501f2))))))) (q (q (q (q (q (q (w 0x214434d854d0d96 0x23642e5857d1e72 0x166c248893d0082 0x1b2c14688fb129a) (w 0x8d2020c69b0a9a 0x25c43ef8555177e 0x131439c873f06de 0xdac6f188f509a2)) (q (w 0x1fb4369871906a2 0x1044a385c30c1a 0x253434084630a3a 0x53a020c28d11f6) (w 0x158c79580bb04a6 0xe3402a83d50136 0x120403283c103d6 0x221c2f789c51c46))) (q (q (w 0x8d607c817d0b8a 0x1940ae80ad0535 0x234711814f04aa 0x158c29c852f106e) (w 0x33aa046c50102fa 0x15ba0aec35f18fa 0x19d40ae808d1f06 0x70411a8e050c9a)) (q (w 0x229c460888701a6 0x140407c817d0b02 0x1dcc5e283b4811b 0x124c38b871b0eca) (w 0x220c556840103b2 0x25c45a987df0072 0x1ce439f8a2d053e 0x2b64161815d04ae)))) (q (q (q (w 0x23418b868f067e 0x1a0423181310a02 0x68c2cd8931110e 0x17141ba88d901f2) (w 0x2844a688fb051a 0x230445380930082 0x37340ec408d8002 0xdc41c9835100ba)) (q (w 0xe459c82050902 0x28b45a98a470eb6 0xb0c0b6873f0e82 0x2344288325148a) (w 0xdd40d1859b08c6 0x253447d828d0b8a 0x44608093114e 0x57674282c2811b))) (q (q (w 0x79c5fc8de10c51 0x388a0f3c5b30b6e 0x3ac18042358782 0x23641a78c231b7a) (w 0x1e343a7823503ce 0x34c5b1838d0902 0xc94428850102f2 0x1a6c47d894d08c6)) (q (w 0x229c04980411262 0x172c2be859b1182 0x95e000808d127a 0x172c2be823503cd) (w 0x356a11ac50102fa 0x236415080d30ef2 0x172c2be88c1046a 0x164c3fe878c846b))))) (q (q (q (q (w 0xb5e261868d08fe 0x15ba180c3a31b2d 0xe6c1e580170a5e 0xee41808b6311fa) (w 0x172c2be81e70782 0x1bdc46c41e782fa 0x8d442882d703ce 0xa3423182570142)) (q (w 0x24c02089310d36 0x172c2be88c1114e 0x236000808d127a 0x3aba050c9f315f1) (w 0x264c4428e110bd6 0x17cc1c9828714a6 0x108451f81cf0bea 0x118c0d185791d3e))) (q (q (w 0x230414688fb129a 0x251c30688a70b86 0x79e0498001011a 0x8d634084630569) (w 0x124c70883af0dc5 0x170c3c189711326 0x1b9470842578c1a 0x1dfc3e784e70bfa)) (q (w 0xa1e1a888d70dfa 0x15c37e81c90405 0xeb42fe83d50f9e 0x1e4c3ef84930c66) (w 0x203c40884470e4e 0xa1c692880b102a 0x120423f838d080e 0xc8c18c823504ae)))) (q (q (q (w 0xa343408463064a 0x124a143c60d0b86 0xad64b889931e4e 0xad43ac87390d9d) (w 0x95c240847f080e 0x1a0423182350da6 0x8d630685c3051a 0x185c0ae81a10ed1)) (q (w 0xf5403a882e82bb 0xde41d6844702da 0x1f7c3ad84931aba 0x1ce439f8a2d12e2) (w 0x13340ae835111ea 0x120423f838d080e 0x1a0423186d304ae 0x170c14688fb129a))) (q (q (w 0x35d40d4415d8c1a 0x120423f84070986 0x148c29086e302fa 0xa1c11a815d0a2a) (w 0x251c2e1860d03ce 0x118c0208931011a 0x229c47d894d0d02 0x10600080931182)) (q (w 0x23606284bd08f1 0x512049c3471c2d 0x170456d40c581f2 0x57617c8820828b) (w 0x3a320d4c38108cd 0xdfc70941e78b7e 0x95e15486fa846b 0x3d52143c2ed1dc1)))))) (q (q (q (q (q (w 0xbbc53742b5801e 0xab617982ac85af 0x391a19fc4e11909 0x3c186436b86fe) (w 0xdbe1798f4c861b 0x8a21bac5df12d5 0xdfc39e42298bbe 0xed6075879686ff)) (q (w 0x379a165c5e10595 0x170474f440188d2 0x10862df842088cf 0x2fca234c1a31829) (w 0xdf463a44798b86 0x95e23582568923 0xc3225ec33116ed 0x307c248430d87e6))) (q (q (w 0x13363628d928923 0x20ca273cdbb0001 0x32422787b31a46 0x273c3d4855f01b2) (w 0x3aa40b884d508fe 0xbac682893508c6 0x2f7c1b18d3a8aa3 0x154415582eb0d7e)) (q (w 0x105a2a8c4e70002 0x25e41bc84178652 0x1e0c4e7851b0ec6 0x100423f8ce10f1a) (w 0x167e231817109aa 0x21542cf8d051269 0x15e417b828d01aa 0x167e0e689551282)))) (q (q (q (w 0x167c323c5d5040d 0x2fc4a588ab11ba 0x1a3615b8a9a8b3f 0x982367c46319c1) (w 0x294c4bc87bd0f46 0x1e243a7872712e2 0x734231878d0f06 0xbdc6e742618af2)) (q (w 0x427385510b3e 0x35479c840e89cf 0xbac5d0455185d6 0x2bfa369c0010b3f) (w 0x15541c684471806 0x11fc2408d5d00ea 0x6ac3c187d9102e 0x118c79c860d092a))) (q (q (w 0x1e9c28946e38a3a 0x16f43718849092a 0x118c2a880d50cbe 0x144e25f851d05d6) (w 0x2f9a2a8cd051255 0x1b8e0e28d5d141a 0x1941ea82e1088e 0xe343f48b9501fa)) (q (w 0xaac5bd82c70192 0x175449485790b7a 0xcda163c2eb0cbe 0x21d430682c71a66) (w 0x1b4c28985511a0a 0x423182eb0556 0x35441e42c789ce 0x2a6c68245139e72))))) (q (q (q (q (w 0x144e15b8513119e 0x72c2a8c40706d5 0x212442684428da7 0x3b2c43d44439e72) (w 0x11fc240874f0e4e 0x38b413087cb0fba 0x24b4146887f0c1a 0x17042218617076a)) (q (w 0x7341a784630af2 0x37d43628f5d0e46 0x18342c243b581aa 0x36ec32383b48887) (w 0x139c1638513017e 0x3ce444e42c78002 0xed64498f0b10e6 0x10240738afb1035))) (q (q (w 0x1b1444e851d194e 0xbdc1da834f1bea 0x139c00082b7058e 0xb1e17c8d4e8003) (w 0xafa000cd810001 0x2c844e78f8d1572 0x25021dac7990f22 0x4a433d44098baa)) (q (w 0x7141a985b489cf 0x1a6c6de8ae901ce 0x33ec78d43538afa 0x19d42768dda8a27) (w 0x144e0be85128b0b 0x11a230bc3251d11 0x256a323ca5316a6 0x1934172467b81da)))) (q (q (q (w 0x1bee2978f528dcb 0x3cec4a385bf1279 0x27344e5865103c6 0x214479c895b050e) (w 0x16f4443893106b2 0xbb4000894d0106 0x10479680f90082 0x11ec57682d4850f)) (q (w 0x16042318f0510a2 0x16f414388d91182 0x24c44a680410106 0x16fc4a342d58002) (w 0x2534020808305aa 0x167459342d58002 0x2ba435183ad038a 0xed43a3880d15a2))) (q (q (w 0x16f447d84630e26 0x3ac28e834f0542 0x1a5a1accca701d2 0x7d41ac46518c92) (w 0xd66000894d0106 0x106e2ff841b0b21 0x106c7ac8f8f162d 0x3cec2738b010672)) (q (w 0x19cc0ba88870afa 0x7e42178f568673 0xd1c75541f99eb2 0x5d458b8bdb0837) (w 0x1d1c3ad80790ce6 0x23ec15081d30e26 0x16f419c894703ea 0x11ec246894d0106)))))))) (q (q (q (q (q (w 0x1041ac895b03f2 0x3c1442882d5127a 0xa1c46c893108c6 0x125a0fcc0011182) (w 0x7e407382d10b3a 0x23ec38987470f22 0xce44a381d303ea 0xb5449e835912b6)) (q (w 0x16f44988f0510a2 0x1234020894d0106 0x236446082a108f6 0x7e62318001050e) (w 0x3a41da8d991711 0x1e401f839101d6 0x16f447d847b0d02 0x15344a680410106))) (q (q (w 0x118c46082a103f2 0xa1c46c834f0b02 0x1534000867b0002 0x10e4314403f83f2) (w 0x15478683db0b72 0x1bfa16ac3c103ca 0x3a2433682890506 0x388c42883251b1e)) (q (w 0x3d143e6838305aa 0x25342cd8b9f0b8e 0x24f415085bd03ea 0xf6216ac07912b6) (w 0x1dac500838d009a 0x34940e285150176 0xd3c3a3880d15d2 0x2c3219cce2300f2)))) (q (q (q (w 0x3a220acc34f02b2 0x14541928d691eae 0x203419c8d2510a2 0xb544a381d31f1a) (w 0x39c1a780830b7a 0x77c01f815901d2 0x256c02084630542 0x23ec46081f90a9a)) (q (w 0xa1c46c8681129a 0x7e42a680ed0002 0x3ce4428403f8002 0x44ad803f01aa) (w 0xf6a020c0011262 0x183411a415980ca 0x8ec31941df8c26 0x9c6d086a483f3))) (q (q (w 0xa1e17480f902fa 0x124c240839303bd 0xfa0efc971139e 0x10400088d9050e) (w 0xb5606a8850850f 0x32543ac81df0eb5 0x3a41a7846306ee 0x99c5d741df81d6)) (q (w 0x91414b8d690446 0x254058802d015a 0x117406480d911fa 0x3c7a016c17d00ea) (w 0x273c3ef84810bda 0x1d6c3af85230a42 0x20bc0b6837703be 0x3ac06a8851005a))))) (q (q (q (w 0x253423180e701d2 0xa341a7803f11f6 0x104143895b0b8a 0xdaa0efc001114e) (w 0x125c43f85ed0396 0x25c452987df05a6 0x1d643ad875f12e6 0x148429185c508c6)) (q (w 0x72c11a4297961a 0x6c1698c23092e 0x9847a2874f12e2 0x11fc016878d0f06) (w 0x21440b68137105e 0xa5c1bb837101aa 0x1040ef8b0d0a46 0x118c453828d0b8a))) (w 0xd3c01f88fb129a 0x4de000895b050e 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,139104931733589),(2,1769950938648330244),(4,127008694263955),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(19,101165808402565),(21,127557309087877),(22,74961702666184080131014801),(26,71335183677961894102401192),(28,125732122554547016065908743),(31,139100301221973),(32,1144053408606117973),(51,42208019478226786686130367369223225476),(52,1121523314164293729),(59,136348636086288),(65,9150346227178059522133),(70,117661972979867),(71,628935202221249512693071716484),(73,238057085698096),(79,75264081699521383719772214),(80,97020982920441167356534816),(91,38387195225416114324635665),(93,1117016417545461915),(94,102266998014131),(95,1491011),(97,100067639189659),(98,10134519862),(114,116560313417863),(118,140204713115744),(119,93702007797182400056147986),(144,633902378285713624794440237216),(145,155039394127890),(149,9224371956933029240979),(151,67103426624814250410000526),(155,9372085492515932397653),(160,563005482315620390),(162,13134545706772720951337),(172,127557309087879),(174,136900540366998),(196,28317776298909169624835092882556359134184931999748),(197,563003285440004149),(198,68725986992181),(199,15503909011),(200,1153061707440685216),(212,32039670540121858879045636),(213,495453140125728785),(220,8707908163811694452869),(221,1044961022799421573),(222,810742502202318980),(223,70427862038360933633769640),(224,1026919682362613892),(225,1026919682631049348),(233,3800421137435417001991),(234,262460819745340580137078677510),(235,10847144907794660253702),(236,10847144912193109417990),(238,6235476935654773530676),(243,1616862093603823717),(246,819750800968704134),(247,1035927981531660455),(248,1035923583082487942),(249,1035927981732978822),(251,886398317425758372751909134373),(252,13577299091387939422253),(253,77380587539282836839481501),(259,16712007861),(267,307041168527758110209454997532),(270,1144019320927797421),(271,101167352037439),(274,175934544527408),(276,32946955232168386186657838),(277,102266259734690),(278,71335183677961894102368301),(283,93098061459254595981475844),(286,37782658519625305644335121),(287,130870204740245898366582796),(292,71335183677961894706446504),(296,77380587633858430155210914),(299,1932092072588951571),(302,886461786031288140784453672992),(305,13208337187768711503919),(308,62870489056614781230874760),(309,9408965503957450809504),(313,67102983767830900373586054),(319,1153058405884919860),(320,11363649245956354228265),(323,1144053399412187190),(333,11879645328),(334,13208364209366676987945),(342,1139536611954204834),(346,8302021209458690121872),(348,9335174024054931456054),(352,1153045214430617760),(354,140202431144134),(355,16711999657),(357,33551491928950896100589612),(362,16644481052),(363,77682892871240829436764310),(365,105014636109975),(371,101717107875892),(378,127006948999325),(382,454893802491338793),(384,127558718603397),(385,1657384043480358929),(386,126941712344346214680379418),(387,860291444757594268),(388,1153045214564941981),(389,9261292448533922095272),(390,999912927468421255),(392,169328347856925),(393,169328482099229),(394,9224227824150620029085),(400,13208440781555660283974),(407,1387137825308483613),(410,12987079838376621506589),(411,1139514621721690274),(414,122060220784775),(415,562996686692442141),(417,138551150149807),(425,3456954465561997523072895438076626424648097845),(427,945882303675396962261567692846),(429,1148522920622260386),(430,140200551743650),(431,105015642783906),(437,32040297760945562395926534),(439,136354542821545),(442,37782953658532082238308398),(445,80273342496835),(447,262474421489161483201370275844),(450,887298196832829572),(451,896305396087570564),(452,950348591616016516),(453,124804368744580),(458,1459212464192790532),(459,9445881522747927412910),(469,13208337187768711438383),(473,1468220762757849094),(482,122060220833927),(484,1035945575865442438),(495,55617340021338174053744692),(497,67),(499,9445872500153832145056),(500,15053020595190753755202),(502,923326993851793540),(504,932334193106534532),(506,1153045214430625949),(507,986377388634980484),(508,1062975421309026341),(509,119860593524899),(512,436899197473169440),(516,1144051210187161700),(519,1121497472754827292),(523,38000224642143511900796966077098617402961032380445),(525,77078245408419435487871039),(527,38388006954236044078727216),(528,4058770141607484588068),(531,314470321581096005162735452204),(532,1657381843852976176),(533,1657384043480211504),(534,465527215438950560121555613528082893783062),(535,1139536613564719249),(545,38387232159454250710523942),(563,33249260523574189116170278),(564,108209781791927237838544937),(572,14056914439506230026281),(578,1607844447579144233),(580,15302631621),(584,1010270297069634516180458315824),(586,8377090783555639093826377032065106),(588,9445872513899338244253),(590,569517405619501529370367164550),(600,3984960646211910934569),(601,126035128804232467466305562),(605,1153045214363123867),(606,1878069769794920477),(607,16711983287),(614,139104932913377),(645,8265136760400524206236),(646,1135030266232471708),(649,9445872500154704396328),(659,1819512527802261548),(660,127557309087889),(677,14093884496543895789647),(680,262474119368400555884728066054),(681,9445872513899271258321),(701,16913375373),(703,15436906723),(705,9445872512798215635040),(706,1153060608130425051),(707,9408843893572164190248),(710,107598235323386772274356229),(719,136904701305013),(727,75264413966151874183225470),(742,139648111247486),(750,4612235513111425548336),(755,4686036001304657494064),(756,10920940921525658525704),(757,210015244632123),(766,13429788191944442740780),(771,9408979025202096079020),(772,138554371571884),(779,571987392802979869),(780,314470321470415540720478142508),(781,13503584176538181550126),(786,139654017630414),(787,131407076245678),(788,139654017433774),(789,572025878663061589),(790,14020088513050339352625),(791,139648782286864),(803,128463605808585524549951529),(808,1139540463332327612),(823,77380661434350473758285986),(824,140204713124072),(827,140204713124069),(831,1144052860663316666),(837,9482765988852080984242),(838,136901614280758),(846,626467786025566774630070681765),(848,7748194942240954539450896461873196),(859,1153061709319626942),(871,3579091739247999885344),(872,229254349103186),(873,17614339980213758802392615465089572903),(874,1787965337157812228),(875,68725651447861),(876,1823994134176776196),(877,3318039),(878,1842008532686258180),(879,33249445004549917436936224),(880,1878069770264739893),(881,50476711721037977019351081),(882,1130507972356915350),(883,1445714860993806384),(884,1860020734655873062),(885,208924121587804),(887,3318025),(888,3350793),(889,1139547060267884750),(890,3318029),(891,4685743240939995267101),(892,3481873),(893,136354543165644),(894,1751958533056086060),(895,1769972931565568044),(896,4685743240939793858592),(897,3514653),(898,136901479891080),(899,7748497032860723172618638663098462),(900,3318043),(901,3416349),(902,2048751176628746425861783922286597),(903,138546787287092),(904,3547421),(906,3252517),(912,3449129),(915,3547433),(916,128452353101016640017170444),(917,309517050082244044739005718560),(918,1783483730447679532),(919,14499618272979467206722),(920,1819512527466643500),(921,1842030525603495980),(923,14942340130748496445506),(925,31133566345106710497402916),(929,14056905430107817418788),(932,3137847),(935,3547447),(936,463926290647785513),(937,13208620927739778359397),(939,1657384043480219689),(945,3547457),(950,3318085),(952,3252551),(953,3318087),(955,1878068121400131634),(957,14610298737421724516418),(959,3318109),(960,628949710622483078592865738907),(962,9445746397715132317841),(963,113260906021007),(965,3579082725449863135264),(967,38387896264764402096791593),(970,13577299091390355341329),(973,80273342496875),(974,756685010740740136),(975,13429788191944442880044),(976,1026900988382969956),(977,1396163716931960851),(978,954843394345042004),(982,1441184868859117585),(983,1134987379439861884),(985,1143994578694602878),(986,963850593599782998),(988,136901949841586),(989,3449189),(990,3481957),(992,2109625644956859334816091282415654),(994,3449191),(995,3481959),(1000,307042076661112988414421516332),(1002,819735405523927094),(1006,33249445004553216239992870),(1007,3481969),(1008,1035908187637710950),(1012,1008886589873487968),(1013,810728206269186100),(1015,118209849516195),(1016,75264118597531275795546214),(1017,107598382910851808959569961),(1018,126034354072493372836585513),(1019,138548934582325),(1020,1819512527668027441),(1023,6247244621162532862840330510475270),(1028,9335174021313266614324),(1029,38387453524886736060530736),(1040,101166412464278),(1046,13429788191944442781740),(1051,136354073264332),(1056,1720444885033345118),(1063,9335173998770593202216),(1067,1616862093402497118),(1069,1121500773102297223),(1071,1945624866401779772),(1073,9187519004480523124904),(1074,71335072983970160288530573),(1075,959381083127947397),(1076,1445724206037172277),(1077,127556503273543),(1079,12147802196),(1081,139104932864183),(1083,1153060607123661005),(1087,13208440770560342286377),(1088,4612068853535994019869),(1090,1612358492500041798),(1092,1148557009912176828),(1094,8523422683936004055175),(1099,136351724003460),(1106,14647034586384019038212),(1112,563005482785480745),(1123,38387453493361538668937248),(1131,1819524075560099884),(1136,1148541615004549255),(1138,945894393560854487196821405758),(1140,9445872513899875238061),(1142,9445872513899271258316),(1144,574473093789347041394067308676),(1145,981901280825409620),(1147,563017030140674077),(1148,77075810226508334890238102),(1150,136349240836228),(1152,117109263745064),(1154,1035926878865449012),(1168,13208422760010325221414),(1175,15237582619218283315238),(1181,119989097627488584571437060),(1186,792375319181330021054232731685),(1199,12618036870511105556559),(1200,855785096552554646),(1201,1720444885033271358),(1203,38386973864503724162400288),(1204,4564057206446336809721012212007047),(1206,3416421),(1207,3023205),(1208,3383639),(1209,3383607),(1210,3416445),(1211,37782916796576829731733536),(1212,15237452002731508555814),(1213,11437260579116744564777),(1214,31435797935134300738838564),(1215,131401304367238),(1216,2231322579063089544568692460011542),(1217,1720444884832018494),(1218,9187519006129790566568),(1219,12655038445049581330454),(1220,1013432525396541492),(1221,1396149973036736534),(1222,1153061709319864540),(1223,186923151450197),(1224,14899929298),(1225,3383679),(1226,3137917),(1227,1720444885033271351),(1228,123709488226454),(1229,1661896990164557884),(1230,37783433363966486458892368),(1231,557130448407167381872800088206),(1232,1148557009912430812),(1233,8707854093673433104436),(1234,136904768397481),(1235,123707407384712),(1236,13208364209916567396422),(1237,140754199969961),(1238,1616862092127354942),(1239,9187491957590903980084),(1241,1134986279256465449),(1242,12950091770787864870978),(1243,1148557009912299708),(1244,76170628499310057272410236),(1245,1441205211233591313),(1246,38387896242242555669512224),(1247,12415565864),(1248,3449141),(1251,9371707178055021658238),(1252,2548021),(1253,1148519072331514006),(1254,1148519072331612310),(1255,3416405),(1256,194069977014354),(1257,1062975421309026473),(1258,29319919527919614859722784),(1259,1044962122311327910),(1260,3514721),(1262,68725651120160),(1263,2629941),(1264,127008023134358),(1265,3449173),(1266,15101255890),(1267,139102516822221),(1268,8818399452329718177942),(1269,15101255815),(1270,17114521735),(1271,1720444884831944759),(1272,1148541614467235975),(1275,3121511),(1276,855770251199168654),(1277,2287666510257906286624),(1278,101715294879772),(1279,5637570588),(1280,999885439275024526),(1281,139102919516317),(1282,1387164214258737193),(1283,117109263073320),(1284,92364614303784),(1285,6247244621162532862840330309050374),(1286,3023207),(1287,1148541614467629239),(1288,16711614633),(1289,16643686452),(1290,139646433132596),(1291,1855536379099480096),(1292,262470492037476332793191841836),(1293,968383332164452484),(1294,14093884498192760496183),(1295,175928370511889),(1296,98966516506685),(1297,17114521810),(1298,98966583279668),(1299,10536779828),(1300,127557107761288),(1301,105015844151461),(1302,3416373),(1303,12416524342),(1304,1121498023315554344),(1305,4612068869479248314397),(1307,3136315825087020679204),(1309,8523395679379461947524),(1310,4686035998005652791334),(1311,31435797993682746101760036),(1313,14430126215),(1314,454896551270359072),(1315,3514709),(1316,118210789007510),(1317,127555698237603),(1318,59156893428488453847951138301866745892),(1319,125909182636167),(1320,123709488152726),(1321,3383655),(1322,17614319690372888063741565640026431525),(1323,1144051206965936168),(1324,1720444883154198590),(1325,950360688727212182),(1326,1139534415481462938),(1328,140754602959056),(1329,562996686222671901),(1330,1013431976714674336),(1331,756685010942066728),(1332,810730955048255540),(1334,115465033918152339079282710),(1336,10134519894),(1337,85838345315539250143535116),(1338,116558367064148),(1339,101166009729078),(1340,3121461),(1341,123707407540374),(1342,1391681012522254396),(1343,140754200363177),(1344,101165137272968),(1345,633902378470235113126050308306),(1346,176475643224114),(1347,175925887311904),(1348,1044962121103302792),(1349,106389051217826614903808017),(1350,101165808402577),(1351,999903580948406414),(1352,1013430876867526816),(1353,3121463),(1354,140203706212542),(1355,38388006873147058443141158),(1356,1121512867863625780),(1357,136901613240372),(1358,1121512867863625782),(1359,1720497661725851703),(1360,1396185707164614694),(1361,226503556562976),(1362,824251100920053800),(1363,3121473),(1364,4686035995257343541280),(1365,2531625),(1366,3726512548007385571366),(1367,31434358922440823179313160),(1368,9371954918370892693659),(1369,628941247698974383220416757902),(1371,1044961022799683748),(1373,1153061709319880926),(1374,1013431426018943123),(1377,9298203974172413624516),(1378,76171071437359852419358856),(1379,486445940870971409),(1380,1724948484660625468),(1381,37783433305411993916112928),(1382,1387141674270367780),(1383,17114259637),(1385,1139538264443338957),(1386,886458763938104537795170590758),(1387,1396149973036736550),(1388,1139514621251829917),(1390,76774980719648480066453646),(1391,3514711),(1392,851279296895164548),(1393,89464348029142593159110694),(1394,10920927384338698674214),(1395,15237573608719084118071),(1396,1396185707164639270),(1399,169333179736117),(1400,1026920778988101686),(1401,1540282755446382662),(1402,1148557008301703358),(1403,2287666510258040504352),(1404,279256165802983456),(1406,13208364209916567248966),(1409,4612235516959112167456),(1411,1711436586065240109),(1412,1441205211233746973),(1413,14698602646),(1414,38386863152510234679238678),(1416,1711436586065633372),(1417,563009332888379421),(1418,14021056788618216644668),(1420,1715922041267961924),(1421,824257697989820468),(1422,846777897297813668),(1423,4685936921012873895977),(1424,3547445),(1425,1720444884832018526),(1428,4612235516961729716306),(1429,1445724207111176252),(1430,968387732627292295),(1432,8154397717272776999047),(1433,267426484283635801780595769380),(1434,9482747975546707083364),(1435,69827377422389),(1436,1333121018595975206),(1438,175925887238161),(1439,1121499673590669476),(1440,1121500773102297238),(1443,15237582613717973393446),(1445,228702445502496),(1447,102767992528886347565015122),(1448,1135032458745290793),(1449,3481897),(1450,1153045214564835488),(1451,26297162157928486757777430),(1452,1148555359906676919),(1453,2576140874392338483305826174320684),(1454,4612068869479382556701),(1455,1121523316177813670),(1456,1153061709319880894),(1457,626467786025566774630070681732),(1459,6715317457704702353462),(1461,229252201357362),(1462,8560320698775009263749),(1463,1540278906014556182),(1464,4686035995257209282592),(1465,1711436586065690677),(1466,122060220833942),(1468,9371909852130196578344),(1470,1927609366165815349),(1471,9297861642867715055701),(1472,9297884160865851908181),(1473,16712007863),(1474,127008694296791),(1475,1711436586065633340),(1476,1044960472104222856),(1477,14430027923),(1478,8560329705973257265287),(1479,9335047910075655233576),(1480,16711983288),(1481,125908847091925),(1483,139654017376430),(1484,11400551742402673942569),(1486,33249445004553216240173104),(1488,16711999672),(1489,69521167673649961752740008),(1490,569516195697485668369336287366),(1491,101166278246535),(1492,4686036001307274641446),(1494,13208422760010325221446),(1496,1153045214430601376),(1499,1153060609605869629),(1500,1153045214095081632),(1501,8560316187473632854087),(1502,9445746396066401747101),(1504,123314344747336099095494722),(1505,136904701681848),(1507,1035944471051493460),(1508,12544902962344274600018),(1509,1044962122310688903),(1510,37783433354957087375491120),(1511,1022420481855627428),(1513,981897982156251301),(1514,1067447680156934276),(1515,38388006945228844220153904),(1516,1148541614467629206),(1518,14020088513048594579485),(1520,100617462079638),(1521,1445725306757038142),(1522,38387195225416114324766752),(1523,13208364209916567396390),(1524,1044962121102721159),(1525,1148541614467727510),(1527,828762947891413055),(1528,7748766889280406320438367570681950),(1530,13577375654783514107952),(1531,1711437685778513980),(1532,139654017458350),(1533,1153061709319692351),(1534,238047958835236),(1535,16711590057),(1536,60150848751903525773131908),(1538,77380587570812985120686244),(1539,16711606441),(1540,11400574283493642354724),(1541,1720444882952609847),(1542,67797524066769768370557910805874589762),(1543,1121499673456427141),(1544,107598382910851808959504425),(1545,126035128867289459990429732),(1547,15053020599039849799746),(1548,13577299091390624038989),(1549,138003139313814),(1550,14610321265866765189166),(1551,202317321011248),(1552,1387164214124494853),(1554,136354743525417),(1555,140202162667718),(1556,1153061709319692478),(1557,9371990951566763212966),(1558,108202698242201285109932073),(1559,108202698242202934377373737),(1560,936862535100989575),(1562,136354408882380),(1564,108208011408953200889102437),(1565,1396183508611162150),(1566,11437229051169969717255),(1567,1144034165945630846),(1569,1585320400853245984),(1570,1841981044291584004),(1571,14899929223),(1572,140754199961781),(1573,1711437685778587708),(1574,114857251049340193007632444),(1575,208915598762076),(1576,118211393142934),(1577,1711436584052031547),(1578,31435797993673398306619428),(1579,136353871487108),(1580,13134568225872583925796),(1581,38388006954232195318456352),(1582,1134990128218931324),(1585,1072180899449401205105204060198),(1586,14020966716625668907040),(1587,126035128849273411609469005),(1588,208915598639163),(1589,13208337187768711176199),(1590,1135029716073300092),(1591,1396220891536703526),(1592,13134568226422474448964),(1593,210015244607582),(1595,130857387729111),(1596,1004420926618452022),(1597,108312969494662),(1599,1026940575633997924),(1600,127008023158934),(1601,118207567093831),(1603,1711436585125773371),(1604,8043748802220791185540),(1605,1153061709118554175),(1606,981902380337037398),(1607,118211594346631),(1608,1945624866200469566),(1609,15237506058024618049574),(1610,4685968442362444513312),(1611,1139547059999326365),(1612,1139540462862303419),(1613,1117010918779699332),(1615,13208332683068297371689),(1617,886432171444096440866301599782),(1618,1148557008368713906),(1619,4685909891720541560854),(1620,2941239),(1621,122408425186410819356295234),(1622,119688342092277903713206338),(1623,1004420928631717972),(1624,122060489285782),(1625,1148557009912430780),(1626,1585335794821480477),(1627,103366442524835),(1628,70126220933327874010955926),(1629,9297978721614351212598),(1630,4685743240939995267094),(1631,13614134027244725207072),(1632,3689691126247949647876),(1633,127557107327109),(1634,1711436585126035547),(1635,127552476291141),(1636,1134976383651856436),(1637,127008492937366),(1638,14430126287),(1639,1044949476047986823),(1640,1044948926292172936),(1641,8560316187477793636484),(1642,70126220951332925597876358),(1643,8560298169780749336712),(1644,2924853),(1645,8560298179126598172808),(1646,8560316187478465282246),(1647,226503556464672),(1648,3579091739247865643040),(1649,131407076245695),(1650,9445881522747927675086),(1651,569519521387192253015926259862),(1652,122060220588167),(1653,76473265944715673285705885),(1654,1720444885033402462),(1655,1468220762757849127),(1656,1396172513025081391),(1657,11437445226701466550279),(1658,13208337187768711651407),(1659,122060220711095),(1660,9408961004756541432034),(1661,140752589545632),(1662,68010157747887788702957702),(1663,76775349875234927529214087),(1664,38388006945228844958466096),(1665,108202698242201286250643463),(1666,139104932864184),(1667,1724947384947744828),(1668,140204444491960),(1669,828754701150748712),(1671,4685896366076239069216),(1672,55616786560470817214447656),(1673,1914090321751965744),(1675,122060220809399),(1676,968382783885336742),(1677,9740317738225044078596),(1678,950348591616041092),(1679,3579051201351513423901),(1680,123707407540359),(1681,12349218951),(1682,1720444883556876350),(1683,14429511775),(1684,968375085692944519),(1685,1134993426753814652),(1687,92369513922600),(1688,9187550532977523703905),(1690,1121526065091354820),(1691,118211795796118),(1693,69520245219352135872135336),(1694,1121527164602982497),(1695,120960709206212),(1696,125908847075538),(1697,1616862093402554430),(1698,1603340847884836900),(1699,1026903737162039396),(1700,9482775003198496850098),(1701,1126026915805282482),(1702,169328817659957),(1704,68726255165481),(1705,120960574963845),(1706,7748497031952146794153034841309236),(1707,118211594543254),(1708,140754200355045),(1710,1657385142991847465),(1711,71335183677961894102442152),(1712,140752589668572),(1713,123709689569415),(1714,104465887019174),(1715,1013431976714698897),(1716,123709958094993),(1717,1013431976714305681),(1718,4686035991409052614685),(1719,1148545463832297679),(1720,68725114380340),(1721,17114521813),(1722,1013431976714305617),(1723,70126147096801536703266948),(1724,9445881514501254799550),(1725,70126147105816983369056424),(1726,209460992057394),(1727,1139534415078768836),(1728,2039977),(1729,8523224525002509721750),(1730,16040902799),(1732,841829452995864776645932007428),(1733,101165808402567),(1734,17181712591),(1736,1148557009912316094),(1737,17181909223),(1738,2287666511357552099350),(1741,1121523315238346888),(1742,14130701413602044952646),(1743,140204444549345),(1744,101167351988359),(1745,17181909221),(1746,1711436585126035509),(1747,968375087236456583),(1748,238047824592932),(1749,122060220809351),(1750,14430150791),(1751,175926021685289),(1752,4807505549463016331527576549130372),(1753,130307430326444),(1754,136904768413865),(1755,1396185707164614678),(1756,9372022477312031572104),(1757,16711999669),(1758,1396185707164639254),(1759,1013411082570743943),(1760,9445881521098660233422),(1761,1914090322020401200),(1762,139102651064525),(1764,1616862088905768998),(1765,1616862093469212710),(1767,140204713124024),(1769,1585320401322639377),(1770,1044962120297414791),(1771,138003609215111),(1774,9224385467731911786650),(1775,1873557925374263344),(1778,1153061706366836926),(1780,123155436830816),(1781,1400686560898859058),(1782,1531292599292977237),(1783,1148557009912447198),(1784,114362498449541),(1785,123709958095056),(1786,17181909173),(1787,4612235510914549547037),(1788,1013431975909367965),(1789,17181909175),(1790,1067480668794552456),(1791,8560320698774472654984),(1792,8560320698774741164228),(1793,15906668685),(1796,126041880375620437686001705),(1797,1711436586065559597),(1798,122060220457095),(1800,1720444884026613847),(1802,2576128491667288936085707345477676),(1804,209461126332464),(1806,1585320401457225760),(1807,13208693008427788361832),(1809,16644284550),(1812,16711999671),(1813,8412679160296561352741),(1814,4685936921015491215398),(1815,14093884489946423287870),(1816,1008926177124515936),(1817,170977615298589),(1818,210562651430994),(1819,210562651447381),(1820,13208364209916566986790),(1822,1387164214124494889),(1823,122060220833975),(1824,103915929854108),(1826,77078245444448234050519202),(1828,101165808377992),(1829,11437445230550093045801),(1830,1720444885033345086),(1831,1126024165750923445),(1832,4686036001307274756144),(1833,98964972404764),(1834,140754200338616),(1835,208915598762037),(1836,1387164214594281513),(1838,3800484172986658979881),(1840,1531274456680013892),(1843,15101255893),(1844,968375087236645000),(1845,896324638614970502),(1846,109412279885958),(1847,8191322743814277611670),(1848,123707407655048),(1850,1387164214124421149),(1851,129757741392005),(1852,1035945575865442455),(1853,1657439569086054448),(1855,13134550210374361653293),(1857,1842030525804879918),(1858,169878707732528),(1859,279256165937225776),(1860,571990141716308016),(1861,76169189653278907144962212),(1863,2150190453584401461496005454520324),(1864,25994783133581884581265412),(1867,1711436585126027349),(1868,14899929286),(1869,1652879341253935148),(1872,104465887043734),(1874,210564865777717),(1875,572025879065452597),(1877,77078245408419437501218966),(1878,208915598770235),(1880,981897982156111924),(1883,169328347815977),(1884,1720444882952634415),(1885,7305658333200229924999),(1887,1711436585126035507),(1888,1143994578895945854),(1890,12617964804669589348371),(1891,108202919607636518030991401),(1895,229254349119573),(1896,981897982156128310),(1897,13577375652584423555113),(1898,1135026966690889852),(1899,1135030815786934396),(1900,1144038015041675390),(1901,1035947774888738918),(1902,9408979012007554154656),(1906,981897982156013608),(1909,1819512527668027438),(1910,756690507694317608),(1913,77380661294707545201705110),(1914,10805313564),(1915,10804756496),(1917,92369781587996),(1918,98966583828532),(1919,1148557008301703388),(1921,123155839500384),(1923,574473698252265855907775185030),(1927,981897982155915292),(1929,8744801638765108428936),(1930,1932095923027591238),(1931,9335178530961013186717),(1934,9371648620262064889941),(1937,12349341831),(1938,1720444883556876379),(1940,61148727136755672392880617003284004930),(1943,8560325195776425787526),(1945,1589831148581290032),(1946,9298203974172413362340),(1948,572010484829167645),(1950,9187307307807158878344),(1952,9150287691929185067090),(1953,136349576478852),(1954,16644235396),(1955,1117016417478754461),(1956,999895335752171670),(1957,1117016417277452433),(1959,1715941285405974590),(1960,3023169),(1965,1044962122310926447),(1968,13577299093589848334373),(1969,4612172453919945277469),(1971,55617229250801738645028916),(1972,68008866565876269909590068),(1975,175926021578784),(1976,9408965499558397722799),(1977,1153061709319774398),(1978,9335065932723052249140),(1982,2535563671855448907461402672087084),(1984,1117016417277452494),(1988,1153061707440685213),(1989,140204444147890),(1990,8458012418423302872946657760264198)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753178 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19e06f80cd00cd 0x214479c836f1261 0x16f42df894700ce 0x160409b808305e6) (w 0x256c01f894d08f6 0x12bc2a840678002 0x2bcc4f7848108fe 0x18344b88993139e)) (q (w 0x32543ac875b0c26 0xb4417816d06ee 0x118c58680e701d6 0x229c146834f129a) (w 0x35d405140cd90a2 0x362401084c30046 0x273c37c848108fe 0x5b41bb875b0ebe))) (q (q (w 0x3a4075802d105e 0xa3447d846301ce 0x28e428817d114e 0x125c24086d308fd) (w 0x25cc4b889cf05a6 0x5b41bb87590eb6 0x6ec7a2802d105e 0x118c4a3857d0b96)) (q (w 0x2144453828d129a 0x1f7c794856e805b 0x26043a584c309be 0x73430685c305a6) (w 0x148c29080a3005a 0x23ec23180cd0a2a 0x229c0be893d069e 0xab402080d510a2)))) (q (q (q (w 0x221c3408067127a 0x44ad8287007e 0x1e346318782805b 0x19e65485a48083) (w 0x446c8acf007d 0x5c416a40a3805a 0xfc000846319c2 0x37e26a82d4819b)) (q (w 0x33601f8001019a 0x3b2097c365025d 0x4de000802d019a 0x6ee35e83471375) (w 0xddc1bc8349082d 0x1d8c06a885102e2 0x23ec4a6878d139e 0x37c23f41df851a))) (q (q (w 0xfc000846303be 0x3b409b851b0a2e 0x4453802d0146 0x37e2e181fe8147) (w 0x20bc0f283c11d75 0x32406c844f11fa 0x11fc4e787a90abe 0x16fc0b884d5128e)) (q (w 0xab406a893d10a2 0x118c07380ed00f2 0xb44a68083110e 0xdaa09bc001007e) (w 0x125c62188fd006e 0x25c43d480c901b2 0x135423f8783139e 0x24f442885bf02e2))))) (q (q (q (q (w 0x221c23182ad01aa 0x4dc01f894d0106 0x33428b851b0146 0x401680ed0002) (w 0xb674d861a8003 0xf5201fc12902c5 0xb0409040838912 0x33629b8b548147)) (q (w 0x1b042c180a30de6 0x2841b940a39262 0xf040f48b5e8143 0xe8c2ea83d881db) (w 0x4de35f866e8243 0x77e2a483651ee1 0x15f42e4861d19f1 0x8d630a8c9483d3))) (q (q (w 0x9863ab87df0e95 0x734143c9211305 0xa241418732852f 0xb561e08386855b) (w 0x29a2179c35f05c9 0x39c6de433981ee 0x28b44b68a4c86b3 0x8d439843658346)) (q (w 0x28b4704423591ae 0x24f4266892886df 0x17141b78dde8707 0x15c443b89888723) (w 0x1c5c01d81d8876b 0xc64191825f0dfe 0x97e33a88ec83b3 0x105e1cf869d156d)))) (q (q (q (w 0x3b92244c57d0b96 0x105a257c4f10a06 0x3ccc2ae44e78b92 0x160e0308eba8aa3) (w 0x2db22cec6f50e61 0x23a44c645c78062 0x65417045ed8ce6 0xf042c1466f832e)) (q (w 0x1fe41bb458383d6 0x59a33dc8d706e6 0x1a9629c869d8132 0x1b4e2be85cb156d) (w 0x2640b384350161 0x13c428188368deb 0x19d44f388368df3 0x115c1ee47138c96))) (q (q (w 0x13c42818f0e8e33 0x1504758471b8a0a 0x1cd614488d68e47 0x1cf62be81b516d9) (w 0x1d1627c85011085 0x1d9618d83290e61 0x1cd61b9873506f1 0x19ec39a82151dd5)) (q (w 0x19ee22e83dc842b 0x32423b3c0cf11f9 0xa2474447698e9e 0xf042dc476b8646) (w 0x4c00b83848ef3 0x1df61d483a507f6 0x1e260d1819d0311 0x36f44c3874914d9)))))) (q (q (q (q (q (w 0x8d23c9c51d069e 0x1cd414683290636 0x2fc1508788846b 0x15246f7431b8592) (w 0x13c42818eb08e6b 0xd540e38ad68f13 0x1e5e04a899e86ab 0xd1c08d816b15f1)) (q (w 0x360c1718063053e 0x78c176889711fa 0x5b42c1882e8f9b 0x229c2448383148a) (w 0xc943e6889711fa 0x32c06d80d710a2 0xa34148881a8707 0x32c06d87e88913))) (q (q (w 0xe0e1c188c08b07 0x23623e6c0950159 0x11bc6ee47e79a9a 0xc147a5811d0cea) (w 0x1bfc04a80b10cda 0xa441448717105e 0xdc412c81d704f6 0x27044b9875b15d2)) (q (w 0x166c3f38739145a 0xdc4a681f509f2 0x256c46c834f0542 0x45c47e89fd064a) (w 0x32c06d80d70232 0x75e1c182fb03ea 0x36fc453828d1d11 0x236447e8851064a)))) (q (q (q (w 0x32c06d80d712b6 0x75e460838303ae 0x75c06580db1e85 0x966192884683af) (w 0x24c2075c0eb1879 0x2c846a641d783ae 0xc9406b8846860b 0x81455582c28707)) (q (w 0x3e438bc11b00ae 0x24a414681a30706 0x16f42e885c9109e 0xd4a3f3cb8305e2) (w 0x28b414089290b92 0xdc43ac875b12e6 0x1f9c46782a1069e 0x2274146848d0706))) (q (q (w 0xc945224353858e 0x17244948ef50fcf 0x5ac163889d1706 0x15f427347ed86a6) (w 0x3bd419282811252 0xd3c1bb875b145a 0x5ac3f688cf0542 0xb1c44e828d06a6)) (q (w 0x75c26688b7126a 0xd4e000891303af 0xf9c3a282c111e5 0xa021f3c317064a) (w 0x60c42144e79d0a 0xa34273832507ce 0xa841a7890b0b0a 0xb1c54e8d591132))))) (q (q (q (q (w 0x24241a98d050d8a 0x40eb88b3122e 0xd4e150828083af 0x13c41f3c46f0915) (w 0x1fb626088368b0b 0x1bd40af8ab102cd 0xc9441e46f5812e 0x181e18386068ff3)) (q (w 0xa023fecb210501 0x206615084b1176e 0x2d5c168864100cd 0x190666c82c280cf) (w 0x15b241ac4510ad9 0xfec1c4483f88ae 0x213e4f388ec87f7 0x20623fec7fd0f95))) (q (q (w 0x13642af48759732 0x9f613e837690f7 0x2122441c0d71071 0x23260b888bf81ae) (w 0x1cda13ec35104f9 0x5c444148e99c22 0x23b606b885491d7 0x387411a83350e6d)) (q (w 0xcd603a83dc846b 0x1256591863d0929 0x212a47accb710b9 0xa24293490381ae) (w 0x21ea488c37906e6 0xebc4d4487b8896 0x17d4608494f8c1e 0xca4142837892a7)))) (q (q (q (w 0xca66bb848a850b 0x3b924abc5cb07b9 0x30fa4b2c45908a6 0x38424b5c45908a6) (w 0x35c41e49818c1a 0x1d941a68f6e930f 0x263639b87659222 0xe7c03c85d907b9)) (q (w 0x24ee074893a933f 0x2b4a4d4c4531511 0x3bac48849b18c9e 0x21ec4c649c18e6e) (w 0x12564c98494931b 0x163a4e1c5d9156d 0xf6200fc01f0042 0x1e4065839f05aa))) (q (q (w 0x32c1c242d58e7a 0x105420885908b1f 0x1b4c0c982d48823 0x4c4d889e685ab) (w 0x16141ec84330792 0x1cf61cf8079133e 0x33ca4d8c00d0711 0x149c39686d91276)) (q (w 0x32c4e349c58692 0x6146b549c78236 0x27ce2978eda93b7 0x2bda124c68f0491) (w 0x20624fac32502e2 0x12146a249fd8ce6 0x5cc40b44858b82 0x277c140481782e2))))))) (q (q (q (q (q (q (w 0xa060b8832506f2 0x277e455834f1125 0x189a3fac7f51695 0x9c42d88a35887a) (w 0x1aec32586e50952 0x4044f045b18d72 0xef42e985b68d77 0xbbc16b865a9473)) (q (w 0x354449c42d78ba2 0xbc46e78bc312a2 0x255446a82d71146 0x22f216bc8d50216) (w 0x247c46a82d70b3e 0x253216bc943129a 0x25322cfc8d505e2 0x29064aa859f1b9e))) (q (q (w 0x1baa526cd091299 0x71426985a913ee 0x129c737890f075a 0x4042f185e11c7e) (w 0x2934496854712a2 0x255416b859f1482 0x228a16bc91f11aa 0x16f460f828d0bb6)) (q (w 0x260c70f8bee8b3f 0x16f42f285d11286 0xd1c28a86a28b53 0x129a2f1c2e31cde) (w 0x260c28a89430b5a 0x16b62f085e50d46 0x22f457284bf1271 0x7142d683471682)))) (q (q (q (w 0x16a4451828d0bc6 0x1f643938a531326 0x17845c1859f0fca 0x23544a682f10202) (w 0xa342e18b9c8b53 0x247c2d482d68b5b 0x16a62e785b285af 0x1bae26d83311595)) (q (w 0x3ec25383bd1175 0x146c21488b50b86 0xdd460b855b0a2a 0x10a645e83e30e66) (w 0x199c214834d12f5 0x1a1c3448c690c7e 0x25cc4ba87df13b2 0x1d643ad875f0ec2))) (q (q (w 0x136c14689dd06f2 0x224454d832d02e2 0x3d22214c2f705f2 0x14c16981ed01ce) (w 0x15f42d985b5038a 0x2e1c28a860b1172 0x264c4ba89970d3e 0x22ec3ac875b12e6)) (q (w 0xd3c14685e706e2 0x1b0c0be88c50cca 0x2a6c1968429116e 0xbe441d88c31122) (w 0x25ee17b82f10cae 0x25ec3fb828d1d0d 0x211c361885493ef 0x201c316869e9483))))) (q (q (q (q (w 0x3a2439c8b211326 0x18b633282a1057a 0x22a444e86c31156 0x25ec3fb82f913ee) (w 0x277c6cf889c93ef 0x165420c8e30949b 0x59c327843f0b26 0x3ec5118cb1094e)) (q (w 0x6740c489190a8e 0x24b415083e30336 0x218c75541899252 0x3ec511864b0c9e) (w 0x4d4344443f8a8e 0x1b6429385f90e52 0xd341a383e30312 0x1cfc6a8892d0692))) (q (q (w 0x2c84403873912e6 0x28b43ad837902d6 0x4d614682a1057a 0x2062fc80810e51) (w 0x59c2a0877d0651 0x10942c180f7012a 0x133c2708a191212 0x24b41f184c309c6)) (q (w 0x10961cf8d348313 0x120c0e689091256 0x4f400e802303fa 0x1a2431e81230bde) (w 0x149c38481890d0e 0x4d400d81a10102 0x24b41a4834d068e 0x1cfc5a98d511252)))) (q (q (q (w 0x201c3a08a470e06 0x5b4413816b1642 0xaf4516875b06f2 0x6e6cf828d0542) (w 0x1ab463d80f702c5 0x15f469a8cf90b26 0x734344892b0bde 0x95c3d1811d0266)) (q (w 0x2464075801b016a 0x201c1bc816b087e 0x28b459089730eb6 0x24a415e87390e82) (w 0x367c499828d1aa2 0x25ec15087f705ee 0x29341a78a41068e 0xbe432b82f113ee))) (q (q (w 0x120c1cf89168037 0x18f41c68b7d148e 0xb2c6498738803b 0x252c15d81cd0b86) (w 0xa842cc8d350336 0x1a1c31d8667003a 0x17bc6a8894107c6 0x122a00ec5f70bf2)) (q (w 0x245c1cf85910c9e 0x2062f784c309c2 0xa840408d7d0039 0xd3c6a889410692) (w 0x2066bd848a803b 0x138448b80b5873e 0xc1440386890986 0x25746a88941003a)))))) (q (q (q (q (q (w 0xd3c5208a4d0036 0xbc432b82f913ee 0x6e4bd87f705ee 0x17bc01a82190439) (w 0x234c4ba857d16e6 0xd1c1b885e70eb6 0x234414688dd0cca 0x340a00ec8931aa2)) (q (w 0x234c4668e8f0b86 0x1654327857d13ca 0x66c0d08483071a 0x282c75b86430c8a) (w 0x2c841a883110586 0x2df44038371148e 0x12f45fb875b0f86 0x20f446a83e309c2))) (q (q (w 0x3ae6a888d1051a 0xea4017857b0b31 0x26408a80c5015a 0xde40b6881f0d4a) (w 0x2fdc76888070ec6 0x130c27584f70ad2 0x5f407588cb016a 0x2344146883d0fee)) (q (w 0x7444988db1aa2 0x236c46786c311ba 0xbc432b82f90036 0x6e4bd87f705ee) (w 0x1a2200ec28d0501 0x15dc2c9402f92ea 0x1f1c0ff85a30336 0x171431940ad96a6)))) (q (q (q (w 0x14c0f640eb8be2 0x154a091c5b50b66 0x4ce27686751a82 0x15c452e81511961) (w 0x11bc099413589da 0x4d449141339226 0x13b42b681330002 0x13b46d185528267)) (q (w 0x13b42b681330cea 0xa847198dbc8267 0x1674042413591b2 0x4f613a8366810b) (w 0x22d20a8c05305c9 0x31c20c4c8b30002 0x92c01a41fd92da 0x302471e421d8b26))) (q (q (w 0x95e01583888497 0x23ca1b3c53116a9 0x16ea1d4cc8d0002 0x128221fc4a10c9e) (w 0x1e12267c5950c9e 0x14ac09944e38a62 0x16ee60d86908b3b 0x1a9628f86130d45)) (q (w 0x1ca6195831d1c29 0x16ca3c2c53315e9 0x162a413c57d0b92 0x203c4b687c503ee) (w 0x21043068d01101a 0x20720fbc5f10af2 0xe2425048f380ea 0x19942ee49f7870e))))) (q (q (q (q (w 0x446545dd869e 0x1f4c2fe4a41919a 0x112c60c45fd8e66 0x297607c8ea0949b) (w 0x297252fc2b71ae1 0xa3462688070126 0x81c2e88bc31132 0x245452f8d09122e)) (q (w 0x11e2049c2f110e6 0x242c62688990be2 0x24345e385d51b02 0x342448b82070126) (w 0xbc4439891514be 0x38340ab8ba68127 0x4041708b4110de 0x297648382f10556))) (q (q (w 0x147471685d51215 0x297c7c5891694bf 0xd1c0e281eb121a 0x21bc07e885b05c2) (w 0x242415582f1040e 0x1652049ca5d0126 0x12fc48541eb8b92 0x2976673890690b7)) (q (w 0x208a52fc32706e1 0x3254227816b151a 0x112c2fe4a699016 0x7fc6ae8633033a) (w 0x24bc233871d0fb2 0xd2c1a882e3038a 0x170c4878a69068e 0x147452e4a69851a)))) (q (q (q (w 0x245c5e38a690a2a 0x24544398dcf1212 0x24c45982f110da 0x301c44c8e29121a) (w 0x21b46a8885a90db 0x24c4598c071132 0x216e14685e68127 0xb0a049c0f90125)) (q (w 0x25e437f43f987f2 0x6a61d981a90ede 0x21e2436c60d0fc1 0x19c44458d511e6a) (w 0x29760cc81930436 0x1c7c4458a2d13f9 0x195c3d08ae30282 0x170c1468a5d0baa))) (q (q (w 0x1fac3ea87e1039a 0xbdc178879d10c6 0x2c00a819905f2 0x86c74541418022) (w 0x89e1138193032e 0x176c03c8a391e0d 0x27f63f58d5110b2 0x373c3d0888b044e)) (q (w 0x64c0a087ef1722 0x2c00a8199032a 0x218c43641418022 0x2c00a82f905e2) (w 0x21b251cc1990022 0x4400580151742 0x5060a0888f1472 0x20544c185c31241)))))))) (q (q (q (q (q (q (q (w 0x392c3a5874f0f8e 0xd3c3f0886d839a 0xbc43f587d510c6 0x36043ce819905ee) (w 0x28e600a80110016 0x119c3b1822511e9 0xa740e6828d0f96 0x1f543d087e1069e)) (q (w 0x28e43f78b911742 0x544478d810f3a 0x23d60a080110016 0x1e843f0834710e9) (w 0x1e743f587d5072e 0xbdc17885d50b9e 0x19cc33886bf05f2 0x4400580151b9e))) (q (q (w 0x175452e4a398442 0x1e843fe829c94bb 0xa8419387e114ba 0x1e743f587d510c6) (w 0x5417c82f705e2 0x222c0cc80110016 0x27f43d047fd9472 0x1ff43f78b91044e)) (q (w 0x50447a8a391116 0x540cc81950326 0xa620a0c0110016 0x86c1058f0700e6) (w 0x8840ca81930022 0x21e42e48f348417 0x64c10d86811aa2 0x31433741938332)))) (q (q (q (w 0x2c00a87d505e2 0x4437421b8022 0x21c400882f7044e 0x176c10541418282) (w 0xb242cd820b85f2 0x1e72113c8870436 0x86c1a7822710da 0x440a087eb0c1a)) (q (w 0x86e44380150016 0x2ce4113ca5d10f1 0x1ecc725874b16a6 0x221c0a087eb0436) (w 0x440058015039a 0x1fbe35f83968cdf 0x1fbc4458d51044d 0x166c110866f068e))) (q (q (w 0x5043f5821b0f66 0x440058015110e 0x89c1058858844f 0x82e443859b0592) (w 0x1ecc1058f8b0fa9 0x4444381970436 0x292a0cbc0150016 0x30aa105c2f90ba2)) (q (w 0x6546c985cf0d7e 0x64c44582210332 0x65c43e820b0f3a 0x5444381410fd6) (w 0x37e2005c0110016 0x26d4292401188b6 0x50627f8a64802b 0x7da0c9c4f71761))))) (q (q (q (q (w 0x33bc2d041958b82 0x131c66241978b46 0x1ce4323873e8333 0x16d46cf8b968417) (w 0x15c210dc5c916be 0x266c31942218826 0x17c42df860d0cca 0x14962758570844f)) (q (w 0x1a1a323c0fb14a1 0x151c6f7466f8996 0x19c2436c60b0ffb 0x17dc34148718bb6) (w 0x21f61558ca48d07 0x23d61c48387184d 0x12924cdc6bf1851 0xe241c389b581f6))) (q (q (w 0x9c431449fd8016 0x335251cc5b70b66 0x17545614a4b8b9e 0x20dc6a88c7f14a3) (w 0xfc41c283f70716 0x2976340800b07da 0xea2532cd510f41 0xe1452e87af1afe)) (q (w 0xfb41f889fd0712 0x299252ec00b07ee 0xe2c1d487af14a2 0xfb41f889fd070a) (w 0x92a532c00b07ee 0x1d0c5888ebf0c76 0x1e842f885c50346 0xfb41c5868114a2)))) (q (q (q (w 0xe141c4848b0986 0x37ea125ca650016 0xa7c15087d50d16 0x17545b1468b8716) (w 0x64345801d18fe 0x122c12587af0a0a 0xe241c2838b14ca 0x297471881f5056e)) (q (w 0x2c1fb83ed07e2 0x1e41ec401991fa 0x643ce88370bb6 0xfc41fb8387070a) (w 0x1faa00cc00b07da 0x92e47e801917fe 0x7343f085cf0b6d 0x1d5a282c38b038a))) (q (q (w 0x67c14e82cb07fe 0x304c3e387df0b12 0xdec3a3874b12da 0x6944e243ff8be2) (w 0xa341a68b33033e 0xdec3cd87a3059a 0x1e7428289fd191a 0x92c1648a4b0fc2)) (q (w 0xe1c1f683f107ee 0xffc345c38b0016 0x18fc31d86670cd2 0x1a0452887a10be2) (w 0x292c3f0879d070a 0xfdc12588370592 0x2c1c383ed07e2 0x123c16843ff8716)))))) (q (q (q (q (q (w 0x1b6439882a715ce 0xec40cf81a50f46 0x1eec30885a50b16 0x200423c874f14a6) (w 0x15e458888070ff6 0x141452587e107fe 0x1e741c3837b0f36 0x29443d085f10496)) (q (w 0xe2c1c28681106e 0xfc44fe8c8d0592 0xa9e00583f707da 0x16a42e78d490cb5) (w 0x5240a1816487ff 0x34ec10c826f068a 0x197435486ab05ba 0x2944185867f07fe))) (q (q (w 0xaac32a824b070a 0xfdc00c87eb05d6 0x2c1c3838907da 0x35140cd8b3f0716) (w 0xc2c33f83ff0fc2 0x198c58888010f76 0x1f5417582ab0caa 0x29443d085f1054e)) (q (w 0xe1c1c2838b106e 0xfb41f883f70712 0x92c00c87eb0016 0x342433f41438d02) (w 0x1b0c7c441498616 0x1f845d487b3054f 0x1f54525828d0a0a 0x1fac1c3814905d6)))) (q (q (q (w 0x1a0452887a10032 0x92c3ce83850716 0x52600583ed07ee 0x28643a386690eed) (w 0x1844307819f0d16 0xdec3cd87dd1666 0x132c26e84630be2 0x122c3d2824b0f3a)) (q (w 0x32340a183890986 0x29443d0857913fa 0xfb41f883f70d02 0xa341c5800b070a) (w 0x292c282829f0fc2 0x1e741c3838b0caa 0x138478781490496 0x122c3d284d31c62))) (q (q (w 0xfb41f883850712 0x50c261800b07ee 0x3c3c0a48e4f0faa 0x1e9426984e11c62) (w 0xe241c2838b0916 0x2c1f683f107ee 0x50c26180190fd6 0x3741d4414391fa)) (q (w 0xfdc4fe81430f5e 0x1fac00583ed07e2 0x21f451c41438032 0x31fc3f08a5119aa) (w 0x16f42e285c3106e 0x1fac125879d0286 0xe141fb838b0032 0xe241f683f1070e))))) (q (q (q (q (w 0x5f418640198016 0x11641eb41438a72 0xf4c7008ac28293 0x32406c87b48497) (w 0x3cc07e87b485bb 0x15e4131825c8617 0xd16006801884bb 0xdee22b8d63002e)) (q (w 0x1f320c8c6c30321 0x2a9c543438b80c2 0xee466e43ff8d12 0x5cc3d6448f8b9e) (w 0x196e07d8b748a0b 0x2cca33fc095015d 0xca2345c1cd0af2 0xc40e085d5073e))) (q (q (w 0x1d6c282862e8653 0x215419282c3145a 0x18be0cd88ab01ae 0xa3442a83250e2d) (w 0x66c2de85cd01ae 0x197c45580db0c5e 0x37e14680de8c5f 0x28b4566832511d9)) (q (w 0xa342e181ff0e3e 0x252a354c8ab039a 0x6f412686a9084a 0x237415b819b0382) (w 0x1096018862f05e2 0x1eca194c2b70651 0x13dc61f81430196 0x24d419484fb09d6)))) (q (q (q (w 0x297a194c0db084a 0xca44ad4425851a 0x36c2e689c68653 0x2cf2317c2f902fa) (w 0xb0c354ca2d0eb6 0x348c4198817064a 0x36c3d980d710aa 0x24d417c819b0196)) (q (w 0xca6194895b0c5e 0x2852317c8071b49 0x1282194c9170652 0x129a2d9c5b30882) (w 0x3352220c43d0882 0x15e462a46ab971a 0xccc2fc86888e87 0x1dde03287b28bf3))) (q (q (w 0x1e6e196816d06f1 0x32c23a1c1a30e85 0x15f40f547a58a56 0x1eb629f877c83d7) (w 0x2acc37a82651d75 0x115c56246f5812a 0x1f361d18e7707ba 0x16be2be85af104d)) (q (w 0x1c03789570791 0xd3c1508af88fab 0x373c68489328fc3 0x24d4682895c904f) (w 0x36843d74827904e 0x5f468280db0196 0xa44691883090fb 0x36c06587af1d12))))))) (q (q (q (q (q (q (w 0x1c3c3fb854d104e 0x1c3e68280d708f6 0x3414387887d11b5 0x209e51083fe8e1f) (w 0x9f613e8cab0e61 0x21f61f583f30a1d 0x117a476c17311e5 0xedc0064957886a)) (q (w 0x15f420b49c59912 0xb1c4df85c51172 0x271e46085bd1742 0x10dc02780c104ad) (w 0x2d7c51c84410b66 0x3061de8d3d0afa 0x28e41f58437091d 0x17144df42578b52))) (q (q (w 0x16f442e80c11172 0x170c4df448f9182 0x1b1445b848f1176 0x230432f86590ce2) (w 0x3ac2247c5bd0312 0x16a625a84350826 0x11ec2d9c4db13fd 0x1a044bd8da294a3)) (q (w 0x13e41da880894bb 0x265a1dac17d0d8a 0x2a6c404ca211592 0x230c06b8a5c94cb) (w 0x13ec1fa4a5d876a 0x17745eb8a21088e 0xbc3ed4a698be2 0x111c27d87571442)))) (q (q (q (w 0x231429d8a610ae2 0x22e42f885c514d2 0x5f41da88c314ba 0x19744df828d1536) (w 0x1f7c73d8a60805f 0x1a242ee8803118a 0x2d5475843b58be2 0x5f427f84ef1312)) (q (w 0x111c5eb88c49313 0x28844c483f51f12 0x22e42f885c5076a 0x19744df828d1536) (w 0x44c21984a6876b 0x262629882c10ada 0x7342e18e391541 0x175c32f4a5d8c1a))) (q (q (w 0x297444889bf14d3 0x2054407874f0f8a 0x1b0c462834f1c9a 0x29766d186c51186) (w 0x297652e84bf1159 0xf365e583cd19a9 0x48c1ed84371471 0x31c3f580ed0782)) (q (w 0xb1c3618ac3079a 0x25ec2e48b830afa 0x1b1452e88bb1786 0x36c469a40ed9b46) (w 0x172416380ed0736 0x34c52e88bb0afa 0x297445d8bc312f6 0x25ea076cda30d8a))))) (q (q (q (q (w 0x196432f86c501a6 0x29766a1829c879b 0x622535c6c50cb1 0x45c2ba4a6d81b6) (w 0x2a26348841514df 0x2a244f2c64b13c9 0x29b44c4859d1d62 0x29b646186c50cba)) (q (w 0x2a261b381131331 0x29b427c8f750312 0x29b646186c50cba 0xed2546c6570769) (w 0x1e6a558c8c50d86 0x5ac4134ab39656 0x28841138ab0956b 0x3da407688b9051a))) (q (q (w 0x224403784c3000e 0xf342e788bb0bb6 0x3b42618a8d14da 0x2ad2546ca6d079a) (w 0x2ac60c1883b09c2 0x11e458884e11ca5 0x6444628665120a 0x22ec45985f11562)) (q (w 0x176c2e780db1122 0x3b445c8a6d079a 0x14ec46243cd951a 0x7dc2e788ba94db) (w 0x6240ee88c31122 0x16f424688bd1166 0x130c07683b483ef 0x13e40c445618ac2)))) (q (q (q (w 0x158624685611186 0x1584546c5351169 0x29b4532865e8ac3 0x36843f54ab18a2a) (w 0x19742b380cb156b 0x14d445a8ab103ee 0x29b453283cd115a 0x202407688b90a2a)) (q (w 0x2a7a0fbca6d0a2a 0x199458887fb1326 0x202607688b914da 0x1fac6d3898f1169) (w 0x2c6c08d80c713fe 0x278c40488ad1536 0x4c40c18b111002 0x3b445c83cd03ee))) (q (q (w 0x2ad20fbca6d0cca 0x22b454d8183018e 0x2fbc4b14809879a 0x1fec3f58993174e) (w 0x159c5108b870196 0x20ec27088b30cba 0x22b454d8b1b1012 0x7dc3328515079a)) (q (w 0x263e53680ed1172 0x19944cb8a211a0d 0x29b428a80ed1172 0x2a7e06b8a65931e) (w 0x184c18e832b1ef9 0x1e3c1a7841f0bba 0x26fc3c7c5c5051a 0x1e3a558c5f10cca)))))) (q (q (q (q (q (w 0x2a7c45985f10cca 0x145453681f7131e 0x22bc45e80ed1172 0x22f40ee8a8c8f1f) (w 0x1e44468f6883bb 0x22440ee85bf1176 0x2a7c4598ab10f1e 0x22f4457898f14ca)) (q (w 0x29b428a80ed1172 0x19d475841dd83ee 0x15d4160855310ee 0x19742b080ed022e) (w 0x7de0ee88c30d8a 0x230c0fb85350311 0x44c25141dd83ba 0x6242a9865d0c96))) (q (q (w 0x7742b6857101da 0x28842708ab283ef 0xa440fb88c30be2 0x61c0c1881d1076) (w 0x77407688b90ae2 0xed446141f79166 0xed60fb84c301da 0x3dd40c48a890cb9)) (q (w 0xba0fbc1f7076a 0x7dc0ee8d610986 0x3fc07a87ea805f 0x7de0f3888483bb) (w 0xed64df887f1535 0x21fc11388091441 0x1d403c88910912 0x1b1446188bb03ce)))) (q (q (q (w 0x22e401786c3118a 0x9ec79e455381da 0xd3c0e68e511122 0x154c4d38b1b115a) (w 0x79c5f381c5076a 0x230c45d89050b7e 0x3b445c83cd0d8a 0x154e01786c3118a)) (q (w 0x31c00d45619742 0xbc362854d0ac2 0x334a3c7c3cd0fd6 0x1e3c1e0806501ae) (w 0x195c2a983cd01da 0x1b142a685610036 0x13cc4bd402f805e 0xd3c71640ed89e2))) (q (q (w 0xd3c6e58a5c879b 0x26fc0e6860d076a 0x89465945539536 0x1f743e585ef0ec6) (w 0xa342df8579053a 0x23144368225839a 0x158646286bf17f6 0xaa43d1846b1bd5)) (q (w 0xe54262849088d7 0x1f646388b110eae 0x1f0c529896d12ea 0x11ac36c83b10b4a) (w 0x1f74307868b034a 0x73414685790be2 0x9821cac76d0b7e 0x18fc33382d1182e))))) (q (q (q (q (w 0x2a5445a893b072a 0x182c293872d0e66 0x1a2c3ee819f034a 0x16fc2bc83e30be2) (w 0x22f44df81cd051a 0xbc45b8553118a 0x2a6c1a68349068e 0x35c1a0426185ee)) (q (w 0x86411181891112 0x1fbc61485411d62 0x230c35f8d910d6e 0x23142cd834704c2) (w 0x1952130c2f70aa6 0xb342f6829f090e 0x1d645b089730c0e 0x1afc11283770c16))) (q (q (w 0x27fc46281710ce6 0x15fc2a9828d01ae 0x62400085810b36 0xbc45b848d1186) (w 0x89613089bf039a 0x22ea130c8c31b9e 0x230c35f82611b26 0x98646186bf04fe)) (q (w 0x1afc34d8a831345 0x41c172427f9186 0x98407088ad0fd6 0x173c31382711c82) (w 0x19cc34a8d73116a 0x2d8413f84710ca6 0x1afc35b87890ce2 0x984456427f9186)))) (q (q (q (w 0x8941b188ac872b 0x35cc45a861d1176 0x1e246e7827f1172 0x230c3c487351186) (w 0x17b41ad8394844b 0x1afc42e827f044a 0x8966b988b51186 0x9866b982611169)) (q (w 0x1afc3c483630d6d 0x364435b872284ff 0x268c2f685ff06b6 0x89413088ad04fe) (w 0x230c35f869b10ba 0x9861b1899a844b 0x230a13fc6771185 0x1acc3fe435b90e2))) (q (q (w 0x22ec2d58e98872b 0x196444888ad0ac2 0x9fc45c86bf0312 0x230c6f7869b044a) (w 0x8940c48363072a 0x62461488c306b6 0x89646186bf044a 0xef4431864f1369)) (q (w 0x22ec482829684ff 0x1d64529899304fe 0x2314164834f06ee 0xa340fa848f044a) (w 0x2eb214bc8c30312 0x264c2538983075a 0x32543ac851514a6 0x32b4792435b86ee))))))))) (q (q (q (q (q (q (q (q (w 0xe563b787710e5e 0x22e42fe85d50459 0xe540cb85770af2 0x18cc22584490bde) (w 0x294c4c987df1aba 0x22f445787590ebe 0xa340fa848f0002 0x89446288c308f6)) (q (w 0x32c456989c4845b 0x22e428a85d5094e 0x18ec2bb85791646 0x230c11288c510ba) (w 0xeb452482e488d7 0x11c62d185a1038a 0x8ec50c827d1e49 0x3574319844b0892))) (q (q (w 0x11ac2388a530fb2 0xd2c1a388bd115e 0x2314247835b06a2 0x624146822506f2) (w 0x8ec2fe427d9186 0x357431985790896 0x20443e287df08e2 0x8b41bc827d101e)) (q (w 0xd6c1a3834b06a2 0x231445e88bb120a 0x22b4085828d091e 0x11ec0c48225052e) (w 0x193c12b422d9186 0x173c1de89e10182 0xa5c456810b045a 0x11ec0c4822510ba)))) (q (q (q (w 0x11d44fe40c19186 0x8ee6c08890845b 0x145422140c18182 0x22ec4fe81cd188e) (w 0x224406380d3069e 0x1c146c088ad04fe 0x5ac0b888ed1076 0x89424788c50182)) (q (w 0x306461847b0312 0x1d3c0e68c3b14b9 0x22da0c4c29d0f96 0x3060608257805e) (w 0x2dd429f89c50949 0x42c13ec46d1b8a 0x147432d88b4852f 0xd3c2e184430a2a))) (q (q (w 0x22ec0e6802f116e 0x3044598225118a 0x331a1adca9b1122 0x8a43ab85890232) (w 0x296460588b90aee 0x25b43ef8d3d1a62 0x182c30a86131326 0x32543ac875b0ebe)) (q (w 0x35c41d817106ee 0x22cc457851d138e 0xbc45b8a9b069e 0xa342e78225118a) (w 0x3202235c8c30182 0xd6c23588b50222 0xd6e44880c11166 0x170c1a781cd0885))))) (q (q (q (q (w 0x235c22488e888d7 0x17cc2fa86371022 0x2f9c3ee87d90f8e 0x183428e892f1c5a) (w 0x2c6c540448f8af2 0x22141d6886711e6 0x2074692880f0f8a 0x87c4058447089e)) (q (w 0x22bc45e848f038a 0x22b432f85d51172 0x18342e1851d08d6 0x341445b8ba11176) (w 0x30445988c306b6 0x8944628891051a 0xa5e42e8296891f 0xa5c456834f0311))) (q (q (w 0x123c45a8b911172 0xd6c5d088bb120a 0x89446288c31122 0x1faa14bc0c11166) (w 0x333408187891aa6 0x11b442e827d1486 0x9f606088b31186 0x26fa1adc9af052d)) (q (w 0x36c478448f83ea 0x1cf445c83cd038a 0x22dc28e848f00f2 0x22d416388bb06b6) (w 0x301c2ed88ad04fa 0x230c06088b3052e 0x27da060c225118a 0x89651d81090206)))) (q (q (q (w 0x9f63a787c515a9 0x22e214bc5350ae1 0x25d44c98b111aaa 0x30433287a90f4e) (w 0x17c42df8c7086b7 0x154e26986ce891f 0x1a7c40a827d101d 0xe561ca819684fb)) (q (w 0x3ac22b0ca531326 0x2c4445c457f8252 0x181e2e786608b57 0x155a313c08d0f01) (w 0x196e231851d13a2 0x3ac2359c0fb1961 0xbc46046cf88a6 0x2302397c8b70e47))) (q (q (w 0x12dc1f98dc11b26 0x14741ad44b78b52 0xd6c35988b486b7 0x196c45a47358abe) (w 0x20ec27988b30d66 0x12dc462873502e2 0x1cbc2d484c3088e 0x104c36784b79182)) (q (w 0xd1c4dd89be89e7 0x1d8c4628de50cba 0x3ac426187b106b6 0x2304209872f096e) (w 0x130c22381730abe 0x13cc40e435b8e5e 0x11b4250435b86b6 0x16a41ad88b509e7)))))) (q (q (q (q (q (w 0x1a04397854d0a12 0x3ac421988c10182 0x14221adc413096e 0x12de1f9887d01ae) (w 0x621efc07507bd 0x280406380d3012a 0x12e42d48efd0a13 0x15342098eb108be)) (q (w 0x1cac45c45a98e5e 0x360432f88910baa 0x30445e88af01da 0x20ec2868a2102e2) (w 0x1a042098eb10b52 0x2304060872f0a9a 0x153420984b706b6 0x230406086810e5e))) (q (q (w 0x294c4c988e481db 0x145474c435b8c1a 0x14362278a8a896f 0x3ac22d4cc6b19e5) (w 0x6232dc53f0a8a 0xb6425446cf8206 0x14544c842d98ca6 0x172c13885b68953)) (q (w 0x189431483bd0afa 0x18a603283d48c4b 0x2302395c06f1a39 0x1cd6340872f8182) (w 0x1292048c24f0121 0x414170424f878e 0x35cc462476d8562 0x7f60fe87da8edf)))) (q (q (q (w 0x16aa3b8ca0d0c61 0x203445d89751ab2 0x22b44df899708d6 0x1a043648dfb0cba) (w 0x294407d8b750a2a 0x199434d802f116e 0x16ae46080c10ede 0xf145ba80b9070d)) (q (w 0x39ac26043c589e6 0x19e46e044f38916 0x94413a8aba8edf 0xf12128c6730d72) (w 0x26ea13ac46d1aa6 0x199437543c5869e 0x9f431d87dc8dd7 0x18ca3c0c34f0c1a))) (q (q (w 0x7f630685bf03fa 0x1cda3c4c2f91151 0x1a1c29188d7081a 0x3844676869f0d0a) (w 0x1ce45908993100e 0x11641c5440d8cca 0x108e43284228d0b 0xafa3c7c1711bed)) (q (w 0x33023fec2a10e7e 0x2026240847f080e 0xf8627483e109c9 0x226a272c5030d2d) (w 0x298a274c8990002 0x1df42c8433f867e 0x2564531885090cb 0x248a433c9131182))))) (q (q (q (q (w 0x34d2436c9130002 0x2f2c1e0839b1e26 0x12ca438c57d0b92 0xfc2259c4650996) (w 0x3b921f8c0cb01b6 0x28aa43fc4eb09ee 0xa2c3cd488d855e 0x23a66a8893c91cb)) (q (w 0x62478c7d50379 0x263e065890581b6 0x1a2412d84031431 0x3194634837906e6) (w 0x16be2e485ae8807 0x20da4cdc17d0e09 0x2fda4d1c4eb09ee 0xd3c1968371154e))) (q (q (w 0x26d60938164935f 0x1aca185c1010615 0x13dc41f46b38a7e 0xb562ec82d4907f) (w 0xcfa2efc5df0bf9 0x2c779433f8662 0xb5616a873c8bfb 0x1d0a10dc57d0435)) (q (w 0x41c3cb473d8b82 0x1a2e2e0868a8e87 0x1f323cbc32d1565 0x28b472c407180e2) (w 0x26360b8898c8f9b 0x8d2201cc4f0805 0x12b4343423582e2 0x448544ad8cce)))) (q (q (q (w 0x2fe41e949bb9236 0x173c69883b90c42 0x271e3328b108c43 0x27462e583a30b29) (w 0x27de07a80ff0fd1 0x275e2be85cb13ad 0xa9a342c08b0d09 0x13bc18442a789f6)) (q (w 0x13ee1a7827c8613 0x2ee24ffc5331db9 0x15c2110c5350442 0x1b1428082c113e6) (w 0x114476d49f3928e 0x27cc2b28133141b 0x24344a386c510ee 0x1b141fa891d0002))) (q (q (w 0xa5a1fac9470a02 0xa5e362850102f2 0x15ba2b2c53507e9 0x14040bc8a03141a) (w 0x14ac76d49f387ea 0xfd61fa89f30a62 0xfd42b281790281 0x101e203868287eb)) (q (w 0x150401fc175007d 0x1a0e6fa80c08acb 0x3b5c22e84bb19f9 0x12ee15b817d01ca) (w 0x3b5c292c52f0a49 0x2c7c4a449f382fa 0x176c2e7893f1152 0x104c2b94a0d8baa))))))) (q (q (q (q (q (q (w 0x1fdc57c4a218ae2 0x28ae150816b0306 0xc479781011e0d 0x2e2402887af0066) (w 0x22a2019c10f0172 0x26ac45440b994f6 0x28ac72489b8821f 0x176c5ff80711186)) (q (w 0x1c3c0198079069e 0x2e846da88db0bb6 0x43c361895d0bb6 0x46a019c8a90172) (w 0x1e24019407181f6 0x2e60c187f68067 0x3b5a087c9f314c1 0x1a0c08784bb0612))) (q (q (w 0x27ea087ca610a76 0x214c3fb834702da 0x20c44d981a30d72 0x117449f86790612) (w 0x44c2b98da31dae 0x14ec34180331a12 0x364c4a4410f821e 0xc4439c89731c96)) (q (w 0x3b542ba84ff10a6 0x230c15080331dae 0xbc446d834f05ee 0x1bda089c10f12ba) (w 0x214c3fb845d1366 0x44c29783090ae6 0x236c087895d0066 0x33ec17b88c305e2)))) (q (q (q (w 0x1d444a4410f82fa 0xcc72a8607127e 0x44e6fd88db1186 0xc2603280c90f5d) (w 0x1eba25dc11301b2 0x12ec72489a701ee 0x43c0be811301b2 0x127c21d8e78821f)) (q (w 0x15cc2ba811b0106 0x39540c3845d00ea 0x26cc10240838c0e 0x10ee01387ae8227) (w 0x1ebc65e80d30fed 0x3e407b80f111b6 0xa34361895d01ce 0x10ea24fc10f0066))) (q (q (w 0x23a21dc2f11b42 0xc5c500814f0136 0x3947448129007e 0xad415b895d0f5e) (w 0x4a400d403f91b6 0xfc003802704e6 0x115c22e82b50876 0x153414686c31dae)) (q (w 0x15ac2b185690066 0x11ec228849f021e 0x46c0138308807f 0x30404dc2f7011f) (w 0x3dc06c8c5c81cb 0xfc06080e504e7 0x30201fc10f0ad6 0x8a43f940e584e6))))) (q (q (q (q (w 0x148c49f82fd0b8a 0x126c1c683a30a42 0xac03783ad07ba 0x283407b80f10f5e) (w 0xfc47f892508c6 0xcc1468cbd0632 0x1d3456f874712da 0x39407c88db1b7a)) (q (w 0x43c07386c312ba 0x17bc05640e581f6 0x18340e6828d0f02 0xf043d740ad8b86) (w 0x9ce06983db018e 0x34c13980651a55 0xa3449f84e70fee 0xd3c150803f0066))) (q (q (w 0x43c361895d141a 0x6c08c8272856b 0x283401f82b51722 0x153408786c312ba) (w 0x1d2c056893e807f 0xfc4a48e4b163e 0x2574019834f141a 0x10ea01fc10f0d86)) (q (w 0xa7c15884e70172 0xa3417182e1068e 0x12fc49f82f10066 0x5ac063843a815b) (w 0xa341b883770fee 0x71459c8b530ebe 0x12fc49f8033015a 0xac40be843a8067)))) (q (q (q (w 0xbc4019834705be 0xce072803f11b6 0x30417b817d011d 0x6a019c0e50066) (w 0xcc48a870f01ae 0x622019c54d021e 0x25f451b403f8c1a 0x2b62e18bf4811f)) (q (w 0x271205cc1250f5d 0x13bc26040e58282 0x13ac6a0410f8252 0x1d8c4a2418988de) (w 0xac43dc42738e9e 0xc260e68466856b 0x2e9467486b105bd 0x10ee2e786530cae))) (q (q (w 0x58a24dc03312b1 0x2e60ba80d30172 0xa8405c8d1f10a5 0x364c10386af1186) (w 0x24cc231849701ce 0x2e224fc9590936 0x2a3a05cc65f0222 0x12c6c98cd70d5e)) (q (w 0x2f2c1e086ab0b6e 0x7a424d89331a7a 0x2d3a25dc57d12b2 0x127c3c889cf0172) (w 0x118c25d8a4b075a 0x24cc4ac8d3d0afa 0x364a05cc8db0936 0x256469e80b90d5e)))))) (q (q (q (q (q (w 0x256425f849b1266 0x2e43568d928173 0x256424d89331a7a 0x22a45a885bd0173) (w 0x127c2e18948893f 0x1b246c9449f9152 0x14864ac849b0977 0x22a424f85c31292)) (q (w 0x252434d8520893f 0x25642e480b88a43 0x22a40d1893f0173 0xa846d487988ac7) (w 0x15ae4a4895d0ac6 0x2d4c02b80750225 0xe3439f85cf07b2 0xeb41508a37057e))) (q (q (w 0x118c2b1856b15e6 0x25644a4849f1152 0x281449f411392ba 0x22a44a4895d0172) (w 0x1b741b58ec48ac7 0x118c51b8393071e 0x291c01c8c0d0542 0x1ce43a08a2d12e2)) (q (w 0x2e449f81a30ac6 0x2574089851b0a2e 0x23fc4a889490a42 0x22a424d893308c6) (w 0x22a201cc8c3093e 0x202205cc2a10e76 0x291c3d182010042 0x1cfc3a0897316a6)))) (q (q (q (w 0x73451b82bf0e72 0x2e423182a103a6 0x230c01c88a9093e 0xb347c687468043) (w 0x68c15089510a4e 0x23fc0d086d9033a 0xa840e981cd01d2 0x120205cc8a908c6)) (q (w 0x80c02b83d9071a 0x1d2c14689cf16a6 0x19c16883ad0e8e 0xa840e6849f0172) (w 0x24fc4ac85d508c6 0xe401088a90346 0xe6c0a440219186 0xa240cf868a8073))) (q (q (w 0x1b541318731183a 0x1e8c16985a30db2 0x7344b98a5312f2 0x3545a740678af2) (w 0x20c40b78ce08173 0x32442987af1a46 0x2dfc17b80d501b2 0x24cc010895901aa)) (q (w 0x2632074c4630936 0x1e344e787630f52 0x254406a80b910a6 0x146c010846311fe) (w 0x126c49980e90a2e 0x19e42a086b88043 0x68c231808e8173 0x1bb468d8400811f))))) (q (q (q (q (w 0x1636e80050922 0x1bc47758d1b1489 0x11fc2628bc10e6e 0xa9415f8741148e) (w 0x8144af81c9000a 0x1c7c3c887db15ca 0xe4c1c781a308c6 0x119a002c28d011e)) (q (w 0xa8c74784c50596 0x273c5168e3d08fe 0x68c4b68c590bea 0xe4c1c78463000a) (w 0x1f02002c28d011e 0x15e400281cf0762 0x254449f85cf1292 0x24cc24f895911fe))) (q (q (w 0x1754454828d0936 0x846648959000b 0x256462480c0811f 0x1a6c364802111b6) (w 0x2564002849b011e 0x23e175865e800b 0x8446d8b8312b1 0x164ac8d81000a)) (q (w 0x3002010c5490de9 0x3a615580d90192 0x362a089cbff12b1 0xaac170414981fe) (w 0x3d423a8bea833b 0x3ec04d89588403 0x37448a8005124a 0xf42f981a88137)))) (q (q (q (w 0x327c2d287571cfe 0xde412e82030b1a 0x1c9c4b68a530fbe 0x1ea43d387ab0ec6) (w 0x73414685790f62 0x6a45c0855e8353 0x24cc04d816b12a2 0x2e844a485bd0066)) (q (w 0x81c17b8b91127e 0x256406e8915000a 0x6fa0d4c1131152 0x236c08082ab0876) (w 0x44c44586c90352 0x81c6fa82f70066 0x37448a8005124a 0x5ec418411392b2))) (q (q (w 0x24cc04d8113089e 0x230a04dc9590066 0x3d9a089c7350b66 0x1e6a0d4c8f30292) (w 0x386464341bf8522 0x12ea131c31d0696 0x22ec39182d18d02 0x95a169c72f1182)) (q (w 0x162212bc83b09b6 0x1b0c6c9436b92de 0xb4c08988b70727 0x209a089c8c11176) (w 0x333a169c83b02e2 0x289c169443b8782 0x17c40898723116e 0x39b41ed41138e5e)))))))) (q (q (q (q (q (q (w 0xb4c40e88f30876 0xbc45b84d3089e 0x1cbc2f8885d088e 0x22ec46081130b9e) (w 0x18e436887da8903 0x22dc2698bcd0c7a 0x17c42e2828d005e 0x230408984810e5e)) (q (w 0x3ac30887328227 0x19a433385c50922 0x95e12b82d28903 0xf7a248c4d31449) (w 0x30b424dc8ad1536 0x44c2bc87c704ae 0xe341ea83ad103a 0x1d5c223830311e6))) (q (q (w 0x22dc2e2872f0be2 0xb4a12bc8c1005e 0x62169c83b09b6 0x46c0698e4900a2) (w 0x1a241958480893f 0x95c40184911622 0xb4c1468113117a 0x1cbc2f887570892)) (q (w 0x230401788b70b8a 0x69401e805c84af 0x7343458c2d0406 0xfa4378849b0af2) (w 0x1c9c52988030332 0x31c43df87b70f7a 0x1124225881d04ae 0x22bc45e87570606)))) (q (q (q (w 0xb4c14681130b8a 0x17c4460802f116e 0x16a4033405d8e5e 0x46c45688b501ce) (w 0x23cc0c083df0352 0x15e445788bd103a 0x1f6452987e50e9e 0x18f475f8d45034a)) (q (w 0x25b416984911622 0x22dc2e285f10226 0x1f6c4ba88c1005e 0x1244563872f00ba) (w 0x230401788b705a6 0x19e2e2872f0be2 0x195c3318c8b0599 0x12441ec8b111d7e))) (q (q (w 0x80c30583ad00ae 0x23140e6829d185a 0xe3403383b51536 0x25b44ba8a5318e2) (w 0x1f6c3ec874f0e4e 0x22dc169805d0fca 0x171414688c1005e 0x44c2bc872f0be2)) (q (w 0x18440e485a280bb 0x134c2d588b280cf 0x66602e88b88227 0x2dbc16741a98baa) (w 0x368a12bc97312e2 0x13844d7429d8d86 0xed62708b7085a7 0xf7e250864f0495))))) (q (q (q (q (w 0x302061c0c30ca9 0x44e01788b70226 0x3ec252846108fd 0x265c459880d139e) (w 0x3042a388c50b56 0x37ea240c5150226 0x30401786810d92 0x12062a38481115a)) (q (w 0xcac30c846519c1 0x19945658c5b063a 0x145408988b7115e 0x30446285ab1166) (w 0x196c2a3802f07fa 0x44e24083bd1176 0x20ec232c3bf1cd9 0x22dc42e811302e2))) (q (q (w 0x129a089c481005e 0xe8c0ee448188ca 0x37fa0eec4a707be 0x1cac1c489c50746) (w 0x128c658864f08ea 0x21740ee83bf01f6 0x175408980c10d02 0x44e6c088910332)) (q (w 0xf740768d810101 0x8ec0cc85d5073e 0xc40e140ed80ae 0x1a4108820f0482) (w 0x15fa034c5db1712 0x5cc40e850908a6 0x1ea42ab855f0a2a 0xe8c23e8339139e)))) (q (q (q (w 0xf645148447071a 0x22d4269846307b6 0x30401788b70226 0x170c1a380408333) (w 0x13445d8167039a 0x34c06387eb0782 0x2bcc24b851501ce 0x5d4231878312e2)) (q (w 0x6a40cc847f075a 0x118c25f88ad1122 0x22dc08988b509a6 0x25ec020c0c1005e) (w 0x1a0445c865f0cb2 0x22440d488b30182 0x17402b80ed1b02 0x1e2a076cd811122))) (q (q (w 0x6660b8832d09b6 0x3ac402081150ac9 0xbe41cf839b1166 0x22dc69e861d0d5e) (w 0x17445c8d590d92 0xbc0608681137e 0x93420a88f08083 0x7ac69a8ac30496)) (q (w 0x1b2430e80410387 0x1a046ac857d1a7a 0x44c01788b70182 0x6a402e88b905f2) (w 0x23b44354041937e 0x12442bb855f185a 0x6a402e88b90b22 0x1c944ec871d14a6)))))) (q (q (q (q (w 0x1c9c3f287570bde 0xa3454d81cd0406 0x10445d85c301da 0x26fc060802f116e) (w 0x22cc2698e6083bb 0x22dc060838d073e 0x23cc1ee423b805e 0x8ec0ee8447089e)) (q (w 0x734101871f139e 0x6a402088bb0b86 0x22dc02e828d1172 0x3b408988b5005e) (w 0x10641d8a9b137e 0x197a02ec4d31c6d 0x2242076c0410352 0x10602080ed1422))) (q (q (w 0x197c6c081a91121 0x44e1a78b0881db 0x22dc020842901d9 0x30a017c0c1005e) (w 0x14c467b4041811a 0x180c432408d8786 0xcb4201855e8183 0xd3437e40c389b6)) (q (w 0x6a61298bd481db 0x23020eec3f30edd 0xcc46a6402f805e 0x17141b7875a8477) (w 0x72c00f8d1a8483 0x2d4c3de81ff040a 0x171412083770ffa 0x139c77586ef0346)))) (w 0x247c1a7828d0542 0x1f85fa 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16979255381),(2,138546787311701),(4,127008694263955),(5,163),(6,119860593524869),(8,1013431975707648145),(9,119860593524871),(10,262472306053458114634320543810),(11,119860593524883),(12,9798992004),(13,9482761497894420971616),(14,3726679181193598279709),(15,4340750124596159766108859745607721),(16,304930057332491587581295972818287269576839),(19,101165808402565),(21,127557309087877),(22,311994441502579288907440308268),(23,1474612),(25,138555177050236),(26,71335183677961894102401192),(28,8560320687229130383496),(31,4685936921013343674409),(32,75566202618122520841584795),(46,1724947383269908565),(51,13208337187768711372841),(52,5050891988524009747532283598930017),(56,118209849327752),(59,136348636086288),(64,70126147137343280272277672),(65,1153058408905506961),(66,262466260059102798556430442500),(70,1040455223410811063),(71,136904768413877),(72,918838238302544004),(73,136903426236500),(77,16912916604),(79,75264081699521383719772214),(80,4685896367176086364192),(81,1148557009844699232),(86,13577375654783446548521),(90,8560320695476474511528),(91,38387195225416114324635665),(92,140754602909886),(93,1117016417545461915),(94,102266998014131),(95,1491011),(96,574473397570499608220744130733),(97,63145470000283397004500115044417404957),(98,10134519862),(102,1153061707440578720),(111,1333122117302272036),(114,557140121105158535093331165341),(116,896317493198889122),(117,13577366648683569217577),(118,14352044305545041469484),(119,93702007797182400056147986),(135,9224385468831423414429),(137,11806488217657130016797),(144,1121522214585303173),(145,71939646596776408078729384),(149,9224371956933029240979),(151,631416523462150734003139920014),(153,1153060607929073883),(154,9150404785514664402966),(155,77078356174456123116920994),(158,1144045709810942134),(160,1013431975707672733),(161,123708950937735),(162,13134545706772720951337),(164,118209849327751),(168,7342659925882862485639),(172,127557309087879),(174,136900540366998),(196,125909182669013),(197,563003285440004149),(198,68725986992181),(199,15503909011),(200,1148554809278431392),(201,1153045213960839328),(202,4686036001307275018281),(203,886463599641382996314285588558),(204,563003285104361501),(206,828762948898177174),(212,130302598029444),(213,495453140125728785),(220,8707908163811694452869),(221,792358703388087824163717586961),(222,810742502202318980),(223,175930249289745),(224,1026919682362613892),(225,343046002783765802242305184471159355637928),(233,3800421137435417001991),(234,262460819745340580137078677510),(235,9372085527155850346583),(236,262474118261465293877613486089),(238,1153061707776245979),(239,140204511453359),(243,1616862093603823717),(244,1148554809681158351),(245,1121523316177797284),(246,819750800968704134),(247,1035927981531660455),(248,1035923583082487942),(249,1035927981732978822),(251,572025879065829446),(252,13577299091387939422253),(253,77380587539282836839481501),(254,4685959440113609506864),(256,140202833797267),(259,16712007861),(261,11400551763843150684201),(266,14906410433264178602016),(267,307041168527758110209454997532),(269,9187519006130461589670),(270,71335183677961894102368397),(271,101167352037439),(272,1153045214095057056),(274,1040453574143000708),(275,4686036001307274739760),(276,32946955232168386186657838),(277,102266259734690),(278,118211661054084),(282,58492522500078277034101282820262797341),(283,93098061459254595981475844),(285,1387177408398270493),(286,37782658519625305644335121),(287,130870204740245898366582796),(292,636377653311096785366848798888),(295,1040449725516660871),(296,9445881522747390787746),(299,15237402456538739040278),(300,1008892084880908341),(302,108210667240147478122979360),(303,9445872501804106473676),(304,1148557009912258743),(305,572025879401029680),(308,62870489056614781230874760),(309,9408965503957450809504),(313,130868507639794965915443237),(314,999920077985456290),(318,314473646274736963220564008998),(319,1121523315238158504),(320,30528955852337957577236509),(322,1441176622521909277),(323,945894393560854487196821340198),(331,1139547610023649437),(333,11879645328),(334,140204444524769),(339,1148554809278374045),(342,224857241894961),(346,136901949841555),(348,9335174024054931456054),(352,1153045214430617760),(354,140202431144134),(355,16711999657),(357,33551491928950896100589612),(360,1144051210053746813),(361,4686035991408582983709),(362,9335097462319027495081),(363,7181353014),(364,8191322751510859112615),(365,105014636109975),(366,117659891974230),(371,101717107875892),(377,6752310066280509227158),(378,127006948999325),(382,454893802491338793),(384,127558718603397),(385,1657384043480358929),(386,238048294395957),(387,860291444757594268),(388,33249260523575288963399721),(389,100615448461398),(390,999912927468421255),(392,169328347856925),(393,169328482099229),(394,9224227824150620029085),(397,421967749017621098016838501415330152333316),(400,13208440781555660283974),(404,139649050722388),(407,1387137825308483613),(410,127557309071505),(411,1139514621721690274),(414,122060220784775),(415,68725181423645),(417,138551150149807),(418,981897982155833478),(425,11363649245956488470569),(426,11437553313092724973609),(427,945882303675396962261567692846),(428,1396198906136027189),(429,15237582619218283118654),(430,140200551743650),(431,105015642783906),(434,1032519373351505835929488498729),(435,1153045214095073440),(437,13614183572338788548676),(442,37782953658532082238308398),(445,123709689569486),(447,262474421489161483201370275844),(449,1008923420962299957),(450,887298196832829572),(451,896305396087570564),(452,950348591616016516),(453,936836693155217543),(456,4058770140504751734825),(457,140204444541153),(458,34897343597547565584627032956023066920596131119170),(459,9445881522747927412910),(468,9335034403677772824780),(469,13208337187768711438383),(473,1468220762757849094),(474,38388006841621861051400221),(482,11806488217656794357777),(484,1035945575865442438),(486,4685936921015491158054),(496,12839492374438441811996),(497,67),(499,120960977641668),(500,15053020595190753755202),(502,923326993851793540),(504,117111881220230),(506,1139537164662710374),(507,986377388634980484),(508,93095996004977809996349493),(509,65894242622850078675615876),(511,4612172457768705663008),(512,436899197473169440),(515,1711436586065436741),(516,1144051210187161700),(518,6267579042081335271672296522612780),(519,1121497472754827292),(520,1044961022799651021),(523,76473118411324070309560488),(525,77078245408419435487871039),(527,38388006954236044078727216),(528,4058770141607484588068),(529,4787215711312213236697871265726632),(530,1441220604396478505),(531,314470321581096005162735452204),(533,1657384043480211504),(534,465527215438950560121555613528082893783062),(535,1139536613564719249),(541,1044962121102794887),(543,8781690632659889864870),(544,131406069620886),(545,38387232159454250710523942),(562,118210855977117),(563,33249260523574189116170278),(564,108209781791927237838544937),(565,572013783833567273),(568,7261635009754919340917610303512674),(572,14056914439506230026281),(576,999917325649158294),(578,3984960646213588557860),(580,11275468849),(583,1603350193733673028),(586,1022594089789506725320602665047),(588,9445872513899338244253),(590,569517405619501529370367164550),(591,896317491655188616),(596,14430126175),(598,1711436584253612092),(599,9335047913926496157736),(600,3984960646211910934569),(601,15385147559110341468186),(603,14430027871),(606,1878069769794920477),(607,16711983287),(614,139104932913377),(615,70126147146351579172995236),(625,9445746393866841620625),(626,9335178530960543686844),(627,30527664611779644701933609),(628,1139528367697362984),(633,5071152112789361026919940131930246),(637,38387896273771601955577894),(642,1441205211099373585),(645,8265136760400524206236),(646,12986944728738600034321),(649,9445872500154704396328),(658,1153045214363558048),(659,1819512527802261548),(660,127557309087889),(677,14093884496543895789647),(680,33249297399070480161701920),(681,4612122919274128515104),(688,4605276765218004650449807174307656252156117058),(690,1148538314254688406),(701,16913375373),(705,123159597596768),(706,139102919499972),(707,9408843893572164190248),(711,959375033397985412),(718,1153060607929049303),(719,202326851526763),(726,4058770141607283441705),(727,1121527164602982526),(728,77380661294731186580938902),(733,77380587570808036982833302),(739,1044961022799683717),(742,139648111247486),(750,4686036000205011607600),(751,37480722248663321169739820),(753,945851176566060885467527635054),(755,4686036001304657494064),(756,10920940921525658525704),(757,210015244632123),(758,1153061709319733421),(764,1711436584051908637),(766,9445881505701604622486),(772,138554371571884),(779,571987392802979869),(781,13503584176538181550126),(784,76775977064533432580210785),(786,1144045712361316558),(787,5152356029419529088894435685802139),(788,114362498449543),(789,572025878663061589),(790,4686035978764534865973),(791,1945623765749301301),(800,196266852524068),(803,15101255878),(808,1139540463332327612),(823,14020088513048997437500),(824,140204713124072),(827,140204713124069),(829,1044958821762605192),(831,7674638247921580048519),(834,923325895078453383),(837,32644797613767974040444964),(838,136901614280758),(846,8191286718314249896081),(848,7748194942240954539450896461873196),(850,1720444883154100286),(852,169878573285393),(853,70126220951332925597876375),(857,1794263),(859,1153061709319626942),(861,127008023134391),(871,118207634522244),(872,229254349103186),(873,127008962683044),(874,1787965337157812228),(875,68725651447861),(877,3318039),(879,33249445004549917436936224),(880,1878069770264739893),(881,50476711721037977019351081),(882,1130507972356915350),(883,1445714860993806384),(884,1860020734655873062),(885,38388006895683748143300637),(887,3318025),(889,1139547060267884750),(892,1139547059999383758),(893,136354543165644),(895,1769972931565568044),(896,4685743240939793858592),(897,3514653),(898,136901479891080),(899,7748497032860723172618638663098462),(900,3318043),(901,3416349),(902,2048751176628746425861783922286597),(904,3547421),(905,1139548711078764750),(906,3252517),(907,3732359553223034108255305516523556),(908,1044958822367002760),(909,1139532216055480348),(912,3449129),(915,3547433),(916,2576175536713622981926657091674158),(917,116009349562505),(918,1783483730447679532),(920,1819512527466643500),(921,1842030525603495980),(923,14942340130748496445506),(926,3800484180133484576809),(929,557130448407167381872800047239),(930,1139534415614607388),(932,3137847),(936,463926290647785513),(937,13208620927739778359397),(939,1657384043480219689),(945,3547457),(946,14906410421715883786269),(947,1117009816113430660),(948,1400689311288639550),(949,69822679785517),(950,968375087236694163),(952,1616852746614145104),(953,3318087),(955,1143994578895929470),(956,1071984270166507655),(957,14610298737421724516418),(958,1031444175731146949),(959,3318109),(962,1148557008301646014),(963,113260906021007),(964,1135044007711178792),(967,563017030140936221),(969,4685909891718528278550),(970,13577299091390355341329),(971,4612172457767900258321),(973,1441220603456757777),(974,756685010740740136),(975,13429788191944442880044),(976,1026900988382969956),(977,1396163716931960851),(978,123709756727446),(982,8449613206687674122437),(985,1143994578694602878),(986,963850593599782998),(989,3449189),(994,3449191),(995,3481959),(998,1878056573977665577),(1000,307042076661112988414421516332),(1002,69218899316263053487014021),(1006,33249445004553216239992870),(1007,3481969),(1008,571990141716308000),(1011,454892702174281757),(1012,1008886589873487968),(1014,619044981234851520566003335322),(1015,9408979025202230313134),(1016,75264118597531275795546214),(1018,257522056057331805708100116512),(1019,138548934582325),(1020,819740898182479925),(1022,233100156510244),(1023,6247244621162532862840330510475270),(1029,38387453524886736060530736),(1035,85771571437601),(1036,6247616059698610531864942471454761),(1040,101166412464278),(1046,13429788191944442781740),(1050,1153045214564942031),(1051,136354073264332),(1055,1153045214564884685),(1056,1720444885033345118),(1063,77380587633862830148198610),(1067,1616862093402497118),(1069,4686036001304657494057),(1071,1945624866401779772),(1073,9187519004480523124904),(1075,9298276022417515315250),(1076,1445724206037172277),(1078,139104865665236),(1079,12147802196),(1080,1121523316177870983),(1081,139104932864183),(1082,5192923331756370241040753789149225),(1083,1153060607123661005),(1085,1585320400316006429),(1086,1135030266232430748),(1087,8302030245798761267240),(1088,4612068853535994019869),(1089,117109262975004),(1090,1612358492500041798),(1092,1148557009912176828),(1094,860288146155643045),(1099,136351724003460),(1106,14647034586384019038212),(1112,563005482785480745),(1119,125358620573724),(1123,38387453493361538668937248),(1124,1026937819740512289),(1131,1819524075560099884),(1136,1148541615004549255),(1138,1441220602986995729),(1140,1117018060302491689),(1141,959359086116536353),(1146,9408807840581996822660),(1147,563017030140674077),(1148,77075810226508334890238102),(1150,136349240836228),(1152,117109263745064),(1153,126458132217884),(1154,14295384198),(1160,14906410421716219519008),(1168,13208422760010325221414),(1175,15237582619218283315238),(1181,14647106643980540108804),(1191,13208337187768913027151),(1193,13134550210372348256297),(1195,1008928926104912016),(1199,12618036870511105556559),(1200,855785096552554646),(1201,1720444885033271358),(1202,981899629007347752),(1203,38386973864503724162400288),(1204,4564057206446336809721012212007047),(1205,1144034166146474110),(1206,3416421),(1208,3383639),(1209,3383607),(1210,3416445),(1211,37782916796576829731733536),(1215,131401304367238),(1216,1720444883556851799),(1217,1720444884832018494),(1218,9187519006129790566568),(1219,117110202613788),(1220,9445746396616157946041),(1221,1396149973036736534),(1223,1745030),(1224,14899929298),(1225,3383679),(1226,3137917),(1227,1720444885033271351),(1228,123709488226454),(1229,136904298651784),(1230,37783433363966486458892368),(1231,125908377272489),(1232,1148557009912430812),(1233,1117016417478811854),(1234,136904768397481),(1235,123707407384712),(1236,1044962121035686024),(1238,1616862092127354942),(1240,65894242622850079749456006),(1242,8191210155471317213326),(1243,1148557009912299708),(1245,1139536064413335652),(1246,38387896242242555669512224),(1247,12415565864),(1248,53171269989667405922270522589984440352),(1249,1031448573777354916),(1250,981902929958592674),(1251,1711437685778587740),(1252,2548021),(1253,1148519072331514006),(1254,1148519072331612310),(1255,3416405),(1256,1040457423171911813),(1257,1062975421309026473),(1258,29319919527919614859722784),(1259,127008962699430),(1260,3514721),(1261,1013431976714281105),(1262,68725651120160),(1263,1144014372185038888),(1264,127008023134358),(1265,3449173),(1266,16846168279),(1267,139102516822221),(1268,8818399452329718177942),(1269,15101255815),(1270,17114521735),(1271,1720444884831944759),(1272,1148541614467235975),(1274,3578947602616963858461),(1275,1008924524165496928),(1276,855770251199168654),(1278,118207298977924),(1279,9408979012007419895968),(1281,139102919516317),(1283,117109263073320),(1284,92364614303784),(1285,6247244621162532862840330309050374),(1287,1148541614467629239),(1289,16643686452),(1290,139646433132596),(1291,1855536379099480096),(1292,262470492037476332793191841836),(1293,968383332164452484),(1294,14093884498192760496183),(1295,175928370511889),(1296,1153045214564819104),(1297,17114521810),(1300,127557107761288),(1302,3416373),(1303,12416524342),(1304,1121498023315554344),(1305,4612068869479248314397),(1306,131407076188334),(1308,9371990951566763475142),(1309,8523395679379461947524),(1310,4686035998005652791334),(1311,31435797993682746101760036),(1312,1139528367697477686),(1313,14430126215),(1314,454896551270359072),(1315,3514709),(1317,75264155684695099590377606),(1318,13577299091390624178253),(1319,125909182636167),(1321,3383655),(1322,17614319690372888063741565640026431525),(1323,1144051206965936168),(1324,1720444883154198590),(1325,950360688727212182),(1327,1441220604396478512),(1331,756685010942066728),(1332,136904567095465),(1333,139104932921569),(1335,1153045214430625977),(1336,10134519894),(1337,85838345315539250143535116),(1338,116558367064148),(1339,101166009729078),(1340,3121461),(1342,1391681012522254396),(1343,140754200363177),(1344,101165137272968),(1346,176475643224114),(1347,175925887311904),(1348,1153045214095073465),(1352,1013430876867526816),(1353,3121463),(1355,38388006873147058443141158),(1356,1121512867863625780),(1357,136901613240372),(1358,1121512867863625782),(1360,1396185707164614694),(1361,226503556562976),(1362,824251100920053800),(1364,4686035995257343541280),(1365,2531625),(1366,3726512548007385571366),(1367,31434358922440823179313160),(1374,1013431426018943123),(1377,9298203974172413624516),(1379,486445940870971409),(1381,37783433305411993916112928),(1382,1387141674270367780),(1383,17114259637),(1385,1139538264443338957),(1388,1139514621251829917),(1390,76774980719648480066453646),(1392,851279296895164548),(1395,15237573608719084118071),(1396,1396185707164639270),(1399,169333179736117),(1400,1026920778988101686),(1404,279256165802983456),(1406,13208364209916567248966),(1409,4612235516959112167456),(1411,1711436586065240109),(1412,1441205211233746973),(1413,14698602646),(1416,1711436586065633372),(1417,563009332888379421),(1418,14021056788618216644668),(1420,1715922041267961924),(1422,846777897297813668),(1424,3547445),(1425,1720444884832018526),(1428,4612235516961729716306),(1430,968387732627292295),(1432,8154397717272776999047),(1434,9482747975546707083364),(1435,69827377422389),(1436,1333121018595975206),(1440,1121500773102297238),(1443,15237582613717973393446),(1449,3481897),(1452,1148555359906676919),(1453,2576140874392338483305826174320684),(1454,4612068869479382556701),(1455,1121523316177813670),(1456,1153061709319880894),(1459,6715317457704702353462),(1461,229252201357362),(1464,4686035995257209282592),(1465,1711436586065690677),(1466,122060220833942),(1468,9371909852130196578344),(1470,1927609366165815349),(1473,16712007863),(1474,127008694296791),(1476,1044960472104222856),(1477,14430027923),(1479,9335047910075655233576),(1480,16711983288),(1481,125908847091925),(1483,139654017376430),(1488,16711999672),(1489,69521167673649961752740008),(1491,101166278246535),(1501,8560316187473632854087),(1502,9445746396066401747101),(1504,123314344747336099095494722),(1505,136904701681848),(1507,1035944471051493460),(1508,12544902962344274600018),(1509,1044962122310688903),(1511,1022420481855627428),(1513,981897982156251301),(1516,1148541614467629206),(1518,14020088513048594579485),(1520,100617462079638),(1521,1445725306757038142),(1522,38387195225416114324766752),(1523,13208364209916567396390),(1524,1044962121102721159),(1525,1148541614467727510),(1528,7748766889280406320438367570681950),(1531,1711437685778513980),(1532,139654017458350),(1534,238047958835236),(1538,77380587570812985120686244),(1541,1720444882952609847),(1543,1121499673456427141),(1547,15053020599039849799746),(1549,138003139313814),(1552,1387164214124494853),(1554,136354743525417),(1555,140202162667718),(1558,108202698242201285109932073),(1559,108202698242202934377373737),(1560,936862535100989575),(1562,136354408882380),(1564,108208011408953200889102437),(1570,1841981044291584004),(1571,14899929223),(1573,1711437685778587708),(1576,118211393142934),(1577,1711436584052031547),(1578,31435797993673398306619428),(1579,136353871487108),(1587,126035128849273411609469005),(1588,208915598639163),(1590,1135029716073300092),(1591,1396220891536703526),(1593,210015244607582),(1595,130857387729111),(1596,1004420926618452022),(1599,1026940575633997924),(1600,127008023158934),(1601,118207567093831),(1606,981902380337037398),(1607,118211594346631),(1610,4685968442362444513312),(1611,1139547059999326365),(1612,1139540462862303419),(1613,1117010918779699332),(1615,13208332683068297371689),(1617,886432171444096440866301599782),(1619,4685909891720541560854),(1621,122408425186410819356295234),(1623,1004420928631717972),(1624,122060489285782),(1625,1148557009912430780),(1626,1585335794821480477),(1628,70126220933327874010955926),(1629,9297978721614351212598),(1631,13614134027244725207072),(1632,3689691126247949647876),(1633,127557107327109),(1637,127008492937366),(1638,14430126287),(1640,1044948926292172936),(1641,8560316187477793636484),(1642,70126220951332925597876358),(1645,8560298179126598172808),(1647,226503556464672),(1649,131407076245695),(1650,9445881522747927675086),(1652,122060220588167),(1653,76473265944715673285705885),(1654,1720444885033402462),(1656,1396172513025081391),(1658,13208337187768711651407),(1663,76775349875234927529214087),(1664,38388006945228844958466096),(1666,139104932864184),(1668,140204444491960),(1669,828754701150748712),(1671,4685896366076239069216),(1672,55616786560470817214447656),(1673,1914090321751965744),(1675,122060220809399),(1676,968382783885336742),(1677,9740317738225044078596),(1680,123707407540359),(1681,12349218951),(1682,1720444883556876350),(1683,14429511775),(1684,968375085692944519),(1687,92369513922600),(1688,9187550532977523703905),(1690,1121526065091354820),(1691,118211795796118),(1694,1121527164602982497),(1695,120960709206212),(1696,125908847075538),(1698,1603340847884836900),(1699,1026903737162039396),(1701,1126026915805282482),(1702,169328817659957),(1704,68726255165481),(1705,120960574963845),(1707,118211594543254),(1708,140754200355045),(1710,1657385142991847465),(1711,71335183677961894102442152),(1713,123709689569415),(1714,104465887019174),(1715,1013431976714698897),(1716,123709958094993),(1718,4686035991409052614685),(1719,1148545463832297679),(1721,17114521813),(1723,70126147096801536703266948),(1724,9445881514501254799550),(1728,2039977),(1730,16040902799),(1734,17181712591),(1736,1148557009912316094),(1737,17181909223),(1738,2287666511357552099350),(1741,1121523315238346888),(1742,14130701413602044952646),(1743,140204444549345),(1744,101167351988359),(1745,17181909221),(1746,1711436585126035509),(1747,968375087236456583),(1749,122060220809351),(1750,14430150791),(1751,175926021685289),(1753,130307430326444),(1755,1396185707164614678),(1756,9372022477312031572104),(1757,16711999669),(1758,1396185707164639254),(1760,9445881521098660233422),(1761,1914090322020401200),(1762,139102651064525),(1764,1616862088905768998),(1767,140204713124024),(1769,1585320401322639377),(1770,1044962120297414791),(1771,138003609215111),(1780,123155436830816),(1782,1531292599292977237),(1783,1148557009912447198),(1784,114362498449541),(1785,123709958095056),(1786,17181909173),(1789,17181909175),(1790,1067480668794552456),(1791,8560320698774472654984),(1793,15906668685),(1797,1711436586065559597),(1798,122060220457095),(1802,2576128491667288936085707345477676),(1809,16644284550),(1812,16711999671),(1813,8412679160296561352741),(1814,4685936921015491215398),(1815,14093884489946423287870),(1816,1008926177124515936),(1818,210562651430994),(1822,1387164214124494889),(1824,103915929854108),(1826,77078245444448234050519202),(1828,101165808377992),(1829,11437445230550093045801),(1830,1720444885033345086),(1835,208915598762037),(1838,3800484172986658979881),(1843,15101255893),(1844,968375087236645000),(1847,8191322743814277611670),(1848,123707407655048),(1850,1387164214124421149),(1857,1842030525804879918),(1860,571990141716308016),(1864,25994783133581884581265412),(1867,1711436585126027349),(1868,14899929286),(1874,210564865777717),(1875,572025879065452597),(1877,77078245408419437501218966),(1878,208915598770235),(1883,169328347815977),(1884,1720444882952634415),(1888,1143994578895945854),(1891,108202919607636518030991401),(1895,229254349119573),(1896,981897982156128310),(1897,13577375652584423555113),(1898,1135026966690889852),(1900,1144038015041675390),(1901,1035947774888738918),(1906,981897982156013608),(1909,1819512527668027438),(1910,756690507694317608),(1914,10805313564),(1915,10804756496),(1917,92369781587996),(1919,1148557008301703388),(1921,123155839500384),(1923,574473698252265855907775185030),(1927,981897982155915292),(1930,1932095923027591238),(1931,9335178530961013186717),(1934,9371648620262064889941),(1937,12349341831),(1943,8560325195776425787526),(1948,572010484829167645),(1952,9150287691929185067090),(1954,16644235396),(1955,1117016417478754461),(1957,1117016417277452433),(1959,1715941285405974590),(1960,3023169),(1965,1044962122310926447),(1968,13577299093589848334373),(1969,4612172453919945277469),(1977,1153061709319774398),(1982,2535563671855448907461402672087084),(1984,1117016417277452494),(1989,140204444147890)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2753178 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x139c77586ef1a35 0x81417e834f0542 0x171414681ff0396 0x272461041cb8346) (w 0x2d4c0e5800301de 0x3bac36d81a30ffa 0xd3c14682a109ce 0x8a2001c2fd123e)) (q (w 0x1d64309899314b2 0x32ac0018377192a 0xc64775801f0be6 0x247c15082fd09ce) (w 0xe1a7828d11c6 0x245200fc6790d71 0x6c6c940ef89aa 0x351a0e5c54d1742))) (q (q (w 0x843d0424181ee 0x4a4092822b18fe 0x21e44fc8167024e 0x22c044824102ee) (w 0x234450e89408043 0x49e43c835f06ba 0x92e297853918fd 0x94e2a2853f18fd)) (q (w 0x111219cc24102c1 0x11544b440a5814a 0x9e4053844486df 0x292053c9410c46) (w 0x17c3d040498092 0x5dc0af8021024a 0x90404582530496 0x31c3d04021810e)))) (q (q (q (w 0x49a052c087012a 0x22405280211c6a 0x118c000893f09a6 0x35c485824b1252) (w 0x8604582531236 0x4ac159814d0629 0x31fc11587a10cfa 0x21e404c8097012a)) (q (w 0x84043808b0112 0x24a465380a6814b 0x13c468891b06de 0x41c084804500a2) (w 0x8ac0738c7f0f42 0x26d40b38129024a 0x5dc43c80a502ca 0x242c043808b0112))) (q (q (w 0x152027c02101ae 0x12405884330482 0x8ac09e826d04ce 0x12643c835d06be) (w 0x124111824115b9 0x12643c835d06be 0x12463f81290671 0x84043808b02ee)) (q (w 0xce2024c089009e 0x5dc02487a1024a 0x1302024c021010e 0x1e8423b830f0296) (w 0x2540ad8c7f0456 0x13c0248099012e 0x22404580870042 0x9cc566402190f2))))) (q (q (q (q (w 0x10d463f40499642 0x21e0bb8684809f 0x93a04bc3211645 0x3c400c409981fe) (w 0x2452053cf23014b 0x772083c925000a 0x33c00c41098a7a 0x14742a9412581c2)) (q (w 0x43e297810e824f 0x62094cc470249 0x4ae0c783bd0c52 0x29f209ec53d1961) (w 0x620a5c33109c2 0x52400c414d818e 0x2e8a0adc0d90192 0x64158818f08ea))) (q (q (w 0x4040a48821004e 0x14c02383d482cb 0x43408280188483 0x11c02282e2821b) (w 0x134c26d8842808b 0xf601e83b28497 0x1822129c2f91785 0x15f40f58593074a)) (q (w 0x232a133c1bd0b92 0x236c01783270316 0x3060608ed084e7 0x3041f7839f1585) (w 0x171c13340c18afa 0x1b240f482730182 0x17242be82531ab2 0x5640f640c1919e)))) (q (q (q (w 0x48c10d8b9717f2 0x356436185c90afa 0x1074313814e82b3 0xd0c01a857b0c12) (w 0x60c06b81590432 0x3042a686c30036 0x2f0c6ac85c90afa 0x1b443ad403584a6)) (q (w 0x3062698463150e 0x26145e1868d0069 0x2614520403584a6 0x53e01a825308f6) (w 0x2b4c31085851da1 0x1724338857d073e 0x356401a86c5119e 0xd625f814f1196))) (q (q (w 0x320a7c6c50b39 0x18fc5b5421b874e 0xa345438b030eb6 0x99e31f8b7284a7) (w 0x7a139c0331265 0x448c401f8a5a 0x856655821484f3 0x1fe2159ca4313f9)) (q (w 0x1f32187c37901ae 0xc563ad80d70ff2 0xc541878171130d 0x236c14684cd119e) (w 0x234416388931aa2 0xe8400c430f806a 0x63c07f811507b2 0xc562e78c81077a)))))) (q (q (q (q (q (w 0x15d2187c30f1535 0x140434c432188b6 0xef403a8b888673 0x45466d4343806a) (w 0xef432784a1094a 0x1b141a1836f90c6 0x354446d85cf0cb2 0x234416388931536)) (q (w 0xd0e466830f006a 0x40028d511535 0x234418788cb0686 0x2e841638893006a) (w 0x99c15e40359c52 0xc3e6a8884884cf 0xd0e42180011089 0xddc59c81d90409))) (q (q (w 0x68c3ad871f150e 0x32ca0ecc28d0b8a 0x139a102c3170bde 0xe9615183190696) (w 0x1baa1d3cd511249 0x193c4f043df82de 0x1d40bd87048807 0xd1c0858b40883b)) (q (w 0x127c5c444299552 0x60c17c80791786 0x1423d8a3310aa 0xa842e884630002) (w 0x2f0c0344445806a 0x111449a82f900f2 0x2694493847b005e 0x11c6dc40698ba2)))) (q (q (q (w 0xb245af8a4b04e2 0x3aa222c57d006a 0x2bbc01a40eb851a 0x46f6800488ab) (w 0x189c088815e88fb 0x2e440ac81cb04ee 0x25041a3857d0b5e 0xc9c0be8d511b5e)) (q (w 0x291c3ad847d126a 0x11ec22a8741145a 0xbc4938001000a 0xb2403488ab1b76) (w 0x12b40614069806a 0xb24163827e82b3 0x245a034c069006a 0x1eca0e5c0690196))) (q (q (w 0x315213bc06b00c2 0x15dc50a82a10346 0xe3451c85c504ff 0xf0421d83d908a6) (w 0x1b4c4a085cf006a 0x22ac03489170652 0x1614364443b858e 0xe841ee896b08ba)) (q (w 0x364c2e7843b0032 0x10ee0e58069122e 0x11561ec83c11209 0x34c200ec2a10039) (w 0x117c2e2843704fe 0x22ac19486d31282 0xf041ed8399071a 0xb1c22a83a10032))))) (q (q (q (q (w 0x245c2e781cb006a 0x9fe21d893500d2 0x17c42bb836b0ead 0x11440198a390b8a) (w 0xf6c223827f099a 0xe341d080190782 0x1b4c4a085cf08aa 0x22ac03489170652)) (q (w 0x3b6213fc1cb058e 0xe221b5c56907ce 0x122c06d864f1796 0x11c76043e78b9e) (w 0x104c22f84370b72 0xf3c1e8836b07ce 0x245c2e78d93111e 0x72c13f827700d2))) (q (q (w 0xf4c1e08ec0808f 0x11c0e5827f0b9e 0x11c1d08776808f 0x1a448b81cb04fe) (w 0x1a617f8a18808f 0x2920e5c04102d1 0xc8c21340a581ee 0x17602e8a1c84ef)) (q (w 0x39c35187491b79 0xd3c25084a50a2a 0x39c0e28cb884ff 0x24221b5cdbd15d2) (w 0x2e5c222427984f2 0x15f401a82c90246 0xd3401641238b92 0xd3c02343cf869e)))) (q (q (q (w 0x18746bc43d1806a 0x3b946a88c7e87a7 0x3644139817d1442 0xf4c6fa802f0a76) (w 0xd1c361801f1ab2 0x3dc2b28e30803f 0x7a400d8f0310e2 0xc9c45889291786)) (q (w 0xf4e35f8273113a 0xf4c1f3cdbb005d 0xd1c1e8801f1b26 0x1afc6c9401f858e) (w 0x22744948d5104e6 0xf465d082f7005e 0x35642d786af07a5 0x2e8417b802f07a2))) (q (q (w 0xb441e8c2c70d36 0x81c1c1802e85a3 0xe0e00089090b9e 0x93c1e3864f19fd) (w 0x3ec0698a3b1e06 0x81c0178325108e 0x93e2e783831232 0xb3c017829f181d)) (q (w 0xa7e07389f71b7a 0x86c71885ff1a69 0xa7c1e18cb11476 0x1964017824906d6) (w 0x17242be8035040e 0x7147ad86a28493 0x172410381d6853f 0x145414f8ae883af))))))) (q (q (q (q (q (q (w 0x24641038249005e 0x11c2be85c903ae 0xdc43ac899312e6 0xd444e824f051a) (w 0x24a41a983e683af 0xdc43ad8a2d03ae 0x22741468035049e 0xb1c1e882d104e6)) (q (w 0xea20ebc01f0016 0x34009801713fa 0x18b2124c4fd09f2 0x2e8417b802f064e) (w 0x75c2668273006a 0xe4c023401f803e 0x1c1a00fc1d7003e 0x1ce431d85771326))) (q (q (w 0x122c1c68e3d18aa 0x75e0d180350542 0x15f42e782070385 0x93e0f4839f0387) (w 0x366c32781150949 0xd41648863077a 0xa7e07d8c50822b 0xe2a060c32d0181)) (q (w 0x34c0a642cf82f6 0x5c406042d1859e 0x227c48582d11092 0x9a41238d5e8183) (w 0x172403a82070166 0xb1c06082c70afa 0x163a060c17b003e 0x2c2e783350742)))) (q (q (q (w 0x30616780c104d3 0x15f4103857b0439 0x4ea10ec2c70b92 0x1d6c0af870b023a) (w 0x9ec122837906ba 0x3dc04a805f0162 0xf9a02fc07b02f6 0x9a4485846316ba)) (q (w 0x136c5b8804700be 0x844248171065a 0x2c01a80c1043a 0x2fa2010c01f0d02) (w 0x3c40b4405f9796 0x1a9c3578041070a 0x7ac36986c90d5a 0x2c2a680350592))) (q (q (w 0x364c00f8d3d0afa 0x5a203dc5c9040e 0x11c09685410d5e 0x264c1cd8a1d17a6) (w 0xaec12687391a6a 0xe1c0cd81bd01e2 0x33544bf807b0772 0xbc150832700be)) (q (w 0xd41648d93040e 0x15f4340800b058e 0x1ee00f8d3d0b92 0x33541dc83a30fa9) (w 0x15f42e4807b000e 0x1ee16380350592 0xa841938a850a09 0x227c2e78207005e))))) (q (q (q (q (w 0x20a400f8035058e 0x18d2010c02100f6 0x31a41a683cf06ea 0x1d8c4ba87df06ee) (w 0x145c3d887a90f56 0x154c4ee855f0a36 0x212406b890b09a6 0x24e422382c9017e)) (q (w 0x7c2cd8199051a 0x227c1468035088e 0x1ee00f88c9058e 0x1ec485818d07cd) (w 0x72a03dc021003e 0x1ab435386af0096 0x1b245af8a4b0d56 0x364c103839f0796))) (q (q (w 0x172469e84370386 0xb24010807b0afa 0x7c2a682c7006a 0x5ac44040218d02) (w 0x29c42b28163108a 0x241c1cd83a3191a 0x93c35780410386 0x1b2435686a703d2)) (q (w 0x1534164828d1b26 0xd4163889b0d02 0x7c48d8d3d0afa 0x860108dbb005e) (w 0x106193818b003d 0x20e459084db0c5d 0x226419380d7057a 0xb1c2f88d510082)))) (q (q (q (w 0xd41508021003e 0x865d082f7005e 0x364c3278c270d91 0xd41648863077a) (w 0x1a0400f854d058e 0x100c43140218042 0x364a020c0350592 0x1a6c010807b966a)) (q (w 0xb1c01a82c9130a 0x19c412781068183 0x1ec2e48021058e 0x1ee34d80210182) (w 0x30676a84170751 0x10f40608ad30d91 0x34f44c28d59088a 0xb1c01a82c90afa))) (q (q (w 0x173c010801f0a9a 0xee44f38c7e8183 0x71469885b90c9e 0xc9464a8d0f0c16) (w 0x242c06b884902e2 0xd41a780010a3a 0xa34017801f008e 0x30444f8021127e)) (q (w 0xb1c03d85cf040e 0x14a402784a081e3 0xef408a836f0c9e 0x2e84078891b10c6) (w 0xb242e782070182 0x7c2a682c7006a 0x306359804f80f6 0xfdc30581c50ef1)))))) (q (q (q (q (q (w 0xc940658c951a1e 0xbc1d0884902e2 0x173c6dd858501ae 0x246c000851d1216) (w 0x24fc44f828d0182 0xd3c01082c70016 0x7c03d8047006a 0x105c56140c1809e)) (q (w 0x352a078c3ef073e 0xb2433a8ba1017a 0x41c0918223006a 0x15f42e4820701e2) (w 0xb1c03d8021009e 0xc44e840bd8182 0xf0405e84770712 0x1ec163800b088a))) (q (q (w 0x34f42e4857d009e 0x3044c2801f0182 0x13e16380350592 0xba03dc6bf04a1) (w 0x112c52a40bd81aa 0x8a431d86390b16 0x1f7c52c89ef1816 0x1854309899312da)) (q (w 0x1d643ad875f0bc2 0xb2405f8377192a 0x226a060c34f051a 0x11bc0eb40038006) (w 0x13c00f871b1e1e 0xbc6c986bf008e 0xf72078c5cf040e 0x26a4078839908b2)))) (q (q (q (w 0x173c00f881700ea 0x171400e80c101ae 0x1afc023804f003e 0x173c103802f1b26) (w 0xc9405040f1806a 0x35c41c811582e2 0xd3c163801f01e2 0xd46c986bf008e)) (q (w 0x14742e78207005e 0x364c35f8047003e 0x3c418a800281e3 0x1afc0238207005e) (w 0x13c00f82c7006a 0x3c66c985cf0cbe 0xbc00e80d710a5 0xd407888a90136))) (q (q (w 0x13c010801f058e 0x10607d804081e3 0x3c401082c7020e 0x17140b980c08043) (w 0x13a4000851d1046 0x7c2a6836f0006 0xb2432f80f1009e 0x19c402382c7006a)) (q (w 0x2e22001c0210b9e 0x1604005807505ea 0x173c00180f1009e 0x3c402084e88007) (w 0xd0a091c021058e 0x48c0d189f50082 0x19c4023834f0006 0x3c42e782c7003e))))) (q (q (q (q (w 0x13c01a82a10042 0x4c1a2400387ce 0x11446b189b0803f 0x2f2c1ec402188ae) (w 0x341fd40358782 0x11e77688a88083 0x7a027c32d1089 0x3c627f8abd09de)) (q (w 0xc8200bc017003d 0x138c00b401f830a 0x7e0c2801f177a 0x52091c613118d) (w 0x2c6458840158862 0x102096c4dd071e 0x12d400b40138026 0x19cc35f88890d2a))) (q (q (w 0x13d428380168083 0x57e18c8af88277 0x6162788503002d 0x3c20c5c52d002d) (w 0x70e3618191019a 0x21040e5c9951895 0x1dcc11788d683af 0x65c7268d450c66)) (q (w 0x33d44c987bb0fbe 0x26743fd88011006 0x18340f38579138e 0x65e33285bf0be2) (w 0x269c0be80d9014d 0xc478341e9805e 0x57407c8d21014e 0xc17c807902fa)))) (q (q (q (w 0x1b1409940318bb6 0x11d408184a2814f 0x20fc41a80168207 0x29e36284f9014e) (w 0x26743fd844b0ac1 0x18342f885bf1622 0xe52099c6650af2 0x4cc26b854f0ee2)) (q (w 0x16fc2bc88410a96 0x4ce30685f10cca 0xa242fa81a70841 0x1a94526839482bb) (w 0x1cfc52989930fbe 0x16fc2bc860d0e72 0x7ae239827e834f 0x22aa06fc1cd01bd))) (q (q (w 0x70a10ec89d1b3e 0xa847b1883902ea 0x1b0c6d1889f0be2 0x33443f4229913a) (w 0x5f4066c6c30322 0x64644e82291132 0x3cba076c34901d9 0x91c0dc42298742)) (q (w 0x19d427884f28373 0x9161f7825e845f 0x93e001852d03b9 0x271a06ec0dd005d) (w 0x912099c133132a 0xefc314424589e2 0x11b424589010826 0x15242c3425f8732)))))))) (q (q (q (q (q (q (q (w 0xb1e2a4869c84d3 0x2cb214fc3b7053d 0x3d842c542cf876e 0xc45342d18bea) (w 0x11c1da42f59142 0xba18ac6811072 0x1a04023832701c6 0xc863618df481c7)) (q (w 0x37d419ac6d7005d 0x134c2a6869b0d92 0x192c6e043459152 0x14c24e436b9446) (w 0x40468b8e6f094e 0x36419f802e86df 0x27b43ce80271df6 0xe0e511847501f6))) (q (q (w 0x22ac1c186d7137d 0x22a444c84d3068a 0x8cc034425f84be 0x4e412d85170a36) (w 0xdcc1bc8cb514e6 0x2df43ad87a90e06 0x1a619384db0dc2 0xff445188951106)) (q (w 0x22a450388eb1136 0x63405e423384be 0x225420080c31072 0x291c402878d0ec6) (w 0x118c3c1897112be 0x273c3d480031142 0xcd2061c89b08fa 0x30c0b8883901aa)))) (q (q (q (w 0x97c119889909a6 0x56465a40c39152 0x35441c804702e2 0x20144af86d7005e) (w 0x291c3b189710f52 0x11f43c68783139e 0x22a444a846309a6 0x4fa0acc0031142)) (q (w 0x1ea4381855f080a 0x5c403486e116fa 0x38c06b883909b6 0x22540ac88991412) (w 0x3b92034c8a91146 0x36ac07f8d570a7e 0x56644c846d1202 0x8ce359829f1dc9))) (q (q (w 0x134c21483151125 0xcf212fc83902e2 0x22ac09e8ee50a86 0x11c3ce80ff04be) (w 0xbc06c80d50192 0x226c0ac84d30dae 0x1a606188a900d2 0x25da06acb41005d)) (q (w 0x8ca0acc44b0bee 0x151477240c38186 0x199c2638aca84bf 0x17ec2268976862b) (w 0xcf6178836e866b 0x3e415a8d1105c5 0x2c521a2c17d05e2 0x4fa1b7c78d100e))))) (q (q (q (q (w 0xdbe270836f0e22 0xba0d6c1ad005d 0x258401742f785ee 0xbae175802e8707) (w 0xba064c0c9005d 0x6c401740d981b2 0xba6174802e8363 0xd02155c2ab005d)) (q (w 0x6cc0174341856e 0x6de0db802e8367 0x6f217dc2b705f5 0xadc0e041bd856e) (w 0xcee19d802e8383 0xba1c2cb1d005d 0x2b3c0174207840e 0xcde19b802e870f))) (q (q (w 0xba1c5cbc9005d 0x21bc017438f979e 0xe5615b8d768727 0x39021d0cbe1005d) (w 0x4dc01743a9856e 0xc1e15b8306826f 0x2b82040c2b70101 0x34401743b5856e)) (q (w 0xee615b886681a3 0xba1e1c2b70845 0x26c017419d833a 0x3a6074802e8137) (w 0xba047c08f005d 0xb74017415b82b6 0xf1e6fa802e85bb 0xba05ac2b70169)))) (q (q (q (w 0xc486402f8642 0x19416e42b79226 0x1943da43218236 0xf2e069811b018e) (w 0x258a1e7c57d13a1 0x56332869f002a 0x1ed21e8c7630429 0x8240f843d3974e)) (q (w 0x82608d82e1174e 0x24721f3c32d07fd 0x2a1a1f7c2b70002 0x11441bd43f790d2) (w 0x3df46338a1886f7 0xfee2f889751d2e 0x15cc1bd8b8503b9 0x3e042ba43ff8a66))) (q (q (w 0xd9e1b38f47177a 0x4aa200c51d125d 0x3a62095c3bd1be2 0xb6c35e44038a8e) (w 0x35bc30e85d3087e 0x1284327864b094e 0x135c0ac42db877a 0x1016070876682b3)) (q (w 0x165a1c1c2e90705 0x122c32780db076a 0x105e31e878e876b 0x99e516897504cd) (w 0x108627684fd1389 0x121c9cf230725 0xcc45ee40058002 0xfcc28882c08847)))))) (q (q (q (q (q (w 0x31c1f642c187d6 0x35c42243eb81a6 0xb5436443ed82e2 0x1c040e6889b14fe) (w 0x1534001891d0d36 0xfda213c3ed0baa 0x249444d80810986 0x109c49386711b02)) (q (w 0xe7c2ea82a107da 0xd3c01f4081920e 0xfb636283a6807f 0x2492213c1cd1479) (w 0xc9419388450672 0x82c2f78353062e 0x3dcc493420b8962 0x25cc7258ae9068e))) (q (q (w 0x1b1415083110e72 0xce6001891d039a 0x24943f088731199 0x342414589271102) (w 0x5ac0c38117104a 0x266c4664353864a 0x3424493828d1d12 0x28846464429864a)) (q (w 0x2a5c493824f0a76 0x249400d84e10582 0x23340e682a10672 0x24741a9842905e2) (w 0x2114192854d0006 0x21cc1d342c1920e 0xb0416e4339919a 0xc444d80d301b6)))) (q (q (q (w 0x2112160c06f000e 0x82c19c42dd864a 0xc48e889b07da 0x82e49180311236) (w 0x2474018803f1135 0x3424493891b0006 0x79c3a9433985ee 0x23c49282e10b7a)) (q (w 0x2334439830b0556 0xbdc68489270672 0xb04001891d0416 0x2dca105c91b1246) (w 0xb8c15583471e9e 0x79c5f381c505c2 0xce62f8860d0cca 0x24820e5c1cb1c99))) (q (q (w 0x9f41a9c63f1b92 0x1f1c49043ed869e 0x2ba4306874b04fa 0x73427d427d869e) (w 0xc9c05e804e8853 0xac40be83d2809f 0x179c1a382df05c6 0x233418582f1009e)) (q (w 0x170c146860d0852 0x1b0c49289270cca 0x247444d8da30d8a 0x248c10582c10006) (w 0x13c17c8a68809f 0x248a027c9230416 0x77c56c420b9b02 0x19cc34886930276))))) (q (q (q (q (w 0xf145a3875883bf 0x226c0e6804f1232 0x248c001891d0416 0xc2e16589208583) (w 0x1d844ec84db1ba5 0x21140b5828b0f36 0x226c0bd882502ea 0xf4e02789190416)) (q (w 0xa0449386771235 0xc94150828b0e02 0xa06001891d039a 0x248c17882f7119a) (w 0x21140b5804f1232 0x226c0bd882502ea 0x10c61e989250416 0x246c227860d0dc5))) (q (q (w 0x2e0c25f82e10b7a 0x13c48c80f90556 0x5ec412820b1136 0x24942188dcf124e) (w 0x248c001891d07a6 0xc2e1891c8877 0x10f6105889b1246 0x190c1548e911859)) (q (w 0x2abc550805900b6 0x147c4b98a53087a 0xd3c1e282c10eb2 0x238c21d88cd039a) (w 0x13c48c8003123a 0x5ec412828b02d6 0x373c493820b1136 0x248c1e989250862)))) (q (q (q (w 0x16f42278ed280b3 0x23343af8b830fbe 0x164192828106f2 0x24942188dcf124e) (w 0x2114412828b07a6 0x24740b5817502f6 0x13c48c89230006 0x1c5a02cc20b1136)) (q (w 0x38ac07c83cb05ba 0x82c02c889b097e 0x226c146892305e2 0x368c491405b8416) (w 0x247418482819236 0x1afc02d88cd0006 0x226c1468923124e 0x21d4140428b8416))) (q (q (w 0xa2c3058b61068e 0x82c44d8003123a 0x1afc339805b119a 0x73413e8923124e) (w 0xc48e805b119a 0x16e105889b1246 0x16c44d83a71235 0x63449242818416)) (q (w 0x204027891900b6 0x2494193804f1232 0x13e491828100b6 0xa0402784bf1199) (w 0xc48e85c31246 0x13e105889b1246 0x16419080d914e1 0x13e491804f05ee))))))) (q (q (q (q (q (q (w 0x1cac1ea83bb07e1 0x1661cf80cb0016 0x16e1e4805105e5 0x5ac453825312b1) (w 0x1fdc02d82fb0236 0x180c2ff83c900a2 0x121c1e180d70bde 0x4c1e4824101ba)) (q (w 0xf542ea85cb00b2 0x194c1cf899f07ba 0x1cac236846f0c9e 0xfda02cc0cb0016) (w 0x104c287405b82e2 0x136c198805a8103 0x2564498885100b7 0x20405a85d5114e))) (q (q (w 0x32c23780590042 0x105430440b58016 0xe7c4e189d3035e 0x2d2105c0590c9e) (w 0x3205ac20b01ae 0x10cc009400d8866 0x17644e983d9082a 0x1cac237864f073e)) (q (w 0x82e02c80cb0016 0xf641ca8ad30019 0xed4272400d8c9e 0x192c0098185082a) (w 0xed434b401388de 0x147465f86368483 0x121c12042538c1a 0xa3c12942418c96)))) (q (q (q (w 0x251c417885102de 0x5be02788a71262 0x7341a38d6511b1 0x18342008e2f038a) (w 0x256a129c9930ca6 0x1f643b182530376 0x20bc14786390fca 0x13c4538931128e)) (q (w 0x114c21a82410bde 0x17542e58013086e 0xe7c05a800d0b7a 0x111c395846d0c96) (w 0x11bc00580590042 0x3606e820b0196 0x13dc6b18c31002d 0x1946a0839f0312))) (q (q (w 0x3406d80cb0032 0x862e58dd48027 0xf540c284b50101 0x3fc1df82cf094e) (w 0x2a4108405980ca 0x45c0b040b58236 0x774753895a8313 0x1b34517894712b2)) (q (w 0x117c25a80b51b02 0x104c040805100a6 0xb544cf83d910fa 0x19401080dd0bb2) (w 0x32c00c801300b2 0x3406b8d4101b6 0x6246914081873e 0x117c00b84b50972))))) (q (q (q (q (w 0x4c2198051009a 0x104c06d80cb0032 0x2562026c00d1a82 0x2144498818500b6) (w 0x88c097405b914e 0x3d1402a8b5903de 0x10e40b7895b0ce6 0x114c21a887d086e)) (q (w 0x16f42ea805b07e6 0x374223804d07b2 0x16403280210986 0x36c06580190026) (w 0xe7c00680d71a82 0xeec02d40218102 0x841ee83d50baa 0x6403280130102))) (q (q (w 0x35c1cf80dd0196 0x360068d4101b6 0x542010c76311c9 0x18433f404d80a2) (w 0x16e19383f680b3 0x282a030c7d10c71 0x169c59081cf0392 0x1b8434387c3100e)) (q (w 0x206198860d0cca 0x25c45298afd0925 0x2d628d860f075e 0x2274097c069114d) (w 0x344035801882a3 0x4dc7018059015e 0xc5c192827b1966 0xdcc1bb84371036)))) (q (q (q (w 0x36141a38ce3143e 0xc42c8def1b22 0xe4a02cc8a702e2 0x206c19289bf02f6) (w 0x1644ef8a1f06e6 0x15ba02cc17108f6 0x14fc12f406b86f6 0x5c11784a0815f)) (q (w 0x279c6668a43015e 0x2272057c46d10b2 0x229c05780c31cce 0x10344038b06815f) (w 0x372061c6651642 0x22845c188931d4e 0x227a068c8a70006 0x277c0e581378baa))) (q (q (w 0x229c00188a10d36 0x1a7c1a3834482df 0xc450860d0cca 0x5be068816f114e) (w 0x20344ba8c4b026d 0x38c45380d102de 0x15b40ee837a81a3 0x34445586c30006)) (q (w 0x17c409b416f914e 0x206c45384890f2e 0x20e42a6821d02fe 0x33445388ab054e) (w 0x344455816f0986 0xdec2b640cd914e 0x334053803281a3 0xc3448040a7914e)))))) (q (q (q (q (q (w 0x1afc42c8251095e 0x229c053889d00d2 0x206c2448794819b 0x1d7c3ef80cd02f6) (w 0x16f44df83251612 0xd1c0988dcf0ce2 0x1a46f7860b1b22 0x33645380a7113a)) (q (w 0x16f40d5841d1035 0x22843068b791706 0x227405788a70006 0x4de06688ab014e) (w 0x349440a876300b1 0x22ac03480031142 0x29c44e80af16f2 0x229c066813713be))) (q (q (w 0xdec53740599106 0x1b1427c80a7848a 0x33600688a71a0a 0x20e4584832501b9) (w 0x349440a80d70ec6 0x145400188a1069e 0x227444988a700b2 0x140c13440cd819a)) (q (w 0xc1c3f7413780b2 0x26dc2f680d70752 0x22ac35f80dd026e 0x3364538003019a) (w 0x7141bc84010eb1 0x55c0bd82e30912 0x1afc5528da11156 0x37ec17880db1202)))) (q (q (q (w 0x226c41c8171064a 0x227c2df8059015e 0x229c00188a1001a 0x2be06e80d7019a) (w 0x33405788731139 0xc1440a40af914e 0x145445589df12c6 0x2bc454832700b2)) (q (w 0x37444981911126 0x2bc03488a91bf6 0x38c0eb40cd914e 0x227406686c31156) (w 0x22a402c851500d2 0x229c00188a1015e 0x164006889e80b3 0x224c75380bc80b3))) (q (q (w 0x2fdc2708839097e 0x2264420880d12ea 0xc9c05e40af80b2 0x1a0445380af008e) (w 0x18ec5298470815f 0x277c08583471646 0x226c34d860d0d46 0xaec11c8632819b)) (q (w 0x18ca071c3230512 0x941b484830f3e 0x38c11b82bd057e 0x1ccc39687d30e2a) (w 0x1ce43c187d901c6 0x277c08580d5019a 0x18fc31e834706a2 0x228c59186a30bd6))))) (q (q (q (q (w 0x226c453860d0d36 0x9602c8899000a 0x75209bc4bf114d 0x2b4c11940438086) (w 0x17bc34b86490baa 0x16444c80051136 0x3b920b7c3171152 0x27041db839b0956)) (q (w 0x1d4103852907ba 0x228c22584490baa 0x15d20c2c447112a 0x61444e86c5030e) (w 0x18cc223848906da 0x226c454816f0c62 0x5be02c8899000a 0xbdc00f83131071))) (q (q (w 0x2f200fcd050d8a 0x227458488391a9a 0x5bc1b88489003e 0x2264002889b1152) (w 0x7e3b18b2100b2 0x7a0b7c6c51b45 0x224c4ef844303a2 0x205440887df026e)) (q (w 0x183434d8581004a 0x14a200fc0af114e 0x20e423281eb12ca 0x2c8450f83131036) (w 0x277c69288150ec6 0x227417882071126 0x7c2de8b9114d6 0x14454889b114e)))) (q (q (q (w 0x226442c860d015e 0x120200fc69b00b2 0x3b92012c54701f6 0x26842a1853d0bfe) (w 0x229c034807b09d2 0x7c455805910b2 0x227414e88a6815f 0x7e00f88ab015e)) (q (w 0x2be33c8473021d 0xbd2087c3511d71 0x193c4c8401f803e 0x7a0c2c01f0a2a) (w 0xa426741898952 0x6461d185d50242 0x16544e280291bf9 0xe241d185910322))) (q (q (w 0x62423a84731a4e 0x216445385d5030a 0x227200fc01f0a2a 0x13a44538069053a) (w 0x81a014c059003e 0x226400285d51d4e 0x16445380031142 0x7c44d80291156)) (q (w 0x7c09b8892803f 0x224c19287e0803f 0x15604e80548053 0x22a202ec05d0009) (w 0xa7c05e818d171e 0x224c02e889b003e 0x27602c8899026e 0xa409bc5d5040d))))))))) (q (q (q (q (q (q (q (q (w 0x20e40b888a7097e 0x6340024029813a 0x229c33b8068813b 0x277a014c0291156) (w 0x3b3c4068983097e 0x19946cf801f0986 0x87400188a1000a 0x16444c88a70baa)) (q (w 0x3b920c2c029113a 0x227400f84ff09de 0x6c6d141898052 0xa444e8b9102de) (w 0xe8c6f84191914e 0x11444cc80f50f3a 0x13fc2778189138a 0x61444d8a4f0322))) (q (q (w 0x216400f8029113a 0xa64f58d2e803f 0x1645c58a6719a5 0xefc69740f5803e) (w 0x6262a3807a830b 0xaf20c8c06910b2 0x224c4ef82a1034e 0x228c18b868f1bf6)) (q (w 0x22844558069112a 0x6ee00f889f0006 0x3d460d86570d29 0x34c1df80ff0292) (w 0x1a424681bb1a5e 0xa444e88a70322 0x1e7432b814881ff 0x6142dd8b8b01ea)))) (q (q (q (w 0x1a407f80fb01a6 0x3d6014889d114e 0x3bec07a89bf02b5 0x4ec09740f58262) (w 0x3d4014889d053e 0x29341688a188053 0x9742f585190a3e 0x294c4c980cd0fbe)) (q (w 0x1ec43d387ab0ec6 0x16fc2bc88951146 0x336306801f113e 0x7c44f85bf05e9) (w 0x3fe1bd8a9081eb 0x3363d4896d0199 0xa0c144831d07f5 0x34040eb894f101a))) (q (q (w 0x17c40f3860d19da 0x3e419c412f800a 0x1ca40e5414985e2 0x52444989df0756) (w 0x19940f3812f025a 0x3d40c181c31156 0x229c00188a10af2 0x7c44f88951146)) (q (w 0xa444d8463000a 0x13a40a880591132 0x28c2014c0590052 0x1b0c01780831a9a) (w 0xf541d681f71156 0x206c1c6807508ba 0x2c843dd81bf091e 0x1a2440388010ec6))))) (q (q (q (q (w 0xc4508151008e 0x1427085f1114e 0x226400f889f0002 0x20e014883900b2) (w 0x22ac4038305005d 0x11c2f881970d12 0x7c44f88a31152 0x20c00188a10052)) (q (w 0x1b140a78512808f 0x11a097c0831136 0x226409788a909c2 0x11e014883900b2) (w 0x22a429983391155 0x21cc19e810105e2 0x7c44f80471126 0xc45080831136))) (q (q (w 0x142c03d404781ea 0xc35f810919ca 0x20c44d88590a8e 0xa444e805900d2) (w 0xbdc0bd8d0a81eb 0xc4c3068c950912 0x5c444a89df034e 0x228444e88931156)) (q (w 0xa441c80830006 0x426451801f113e 0x264423a80d90711 0xc4c0848515188e) (w 0x3d445589df034e 0x225442c88a31126 0xc450801f113e 0xa441c80831136)))) (q (q (q (w 0x206a00fc047113a 0xcf420e85150a1a 0x33402c889909aa 0x226c03482611156) (w 0x2284014883902e2 0x11c44e80830006 0x52c188401f803e 0x291c24186450c7a)) (q (w 0x7c453402996fa 0x11e1de8646803f 0x92202cc5331dfd 0x116c6b3406989da) (w 0x20dc0018eda8107 0x6a433a8696819b 0x2ac22d8f4b0122 0xea434a40918162))) (q (q (w 0x2212055c673072e 0x35c43640b190ae 0x294c4c9828681eb 0x71471641098c1a) (w 0x526333866e825f 0x214a0a5ccbb1195 0x232a077c24b01de 0x4493415196ce)) (q (w 0x42438e4185922e 0x15441e887e48213 0x2c20c8c28d1aba 0x12641a041978766) (w 0x8641118041002e 0x1fbc35b8d910172 0x10635f86730006 0xf5205cc213003d)))))) (q (q (q (q (q (w 0x7a0d3c419082a 0x4041d041a98366 0x6ee0bd882e8367 0x244a0e5c00d1279) (w 0x18c00f41d18126 0x776332842280c7 0x7a0f5c00d11a1 0x7a018c0311162)) (q (w 0x63c00c41ef841e 0x371411789c483ef 0x262a105c3bf08da 0xc48e420f8ed2) (w 0xba40b58da08427 0x3640648018843b 0x150c00b421d843a 0x218424042238a7a))) (q (q (w 0x21c768422f81f6 0x21841f58a030a8a 0x8bc50185451da2 0x8bc06b8a40845f) (w 0x8ce361824e845f 0x1211bc0030571 0x150c16d4127824e 0x9060018dc08473)) (q (w 0x3a2033c5c300cd 0x18ac00240e985d2 0x8960058224848b 0x1fc2016c5e10059) (w 0x5fc3a142498006 0x92e193826682ff 0x77a127c38b1425 0x68418d41df8016)))) (q (q (q (w 0x94e2df833884a3 0x23e2014c3310051 0x7a12ec2c914ee 0x986330825f85f2) (w 0x7a133c295003d 0x175c00f41ad835a 0xa062ed801e84d3 0x7a143c5d9003d)) (q (w 0xbbc00f42898ba6 0xa4e149801e8517 0x7a039c073003d 0x1b400f407980f2) (w 0x6c60d8801e80db 0x7a14ac2ed003d 0x76c00f429d85ce 0x7960f2801e83b7))) (q (q (w 0x7a0f1c1e3003d 0x6d400f41af835e 0x7860f0801e836b 0x7a108c211003d) (w 0x7d40f6401f841a 0x7c60fa81f083db 0x7020dec1f50379 0x7d414d41c183ea)) (q (w 0x7d60fa82fa841b 0x6f2040c5c30101 0xa6e2c88595049a 0xa6c153c25f0cbd) (w 0x1e41ec429b840e 0xaee0f080188573 0xafe4a680031285 0xb0640987c9012d))))) (q (q (q (q (w 0x388c1df81e11a31 0x11d447a42cf852a 0x11ec4368a2313da 0x2442168c959110e) (w 0x34c42842d5950a 0x8a2168c4d505a2 0x323c2024007800e 0x14d4483422988da)) (q (w 0x46c07e801885b7 0x11400c40fd9c92 0x18c00c404581fa 0x46c6d3814c85bb) (w 0x620a6c0270202 0x189421b805f0056 0xef463b85cb0afa 0x9a613482a68057))) (q (q (w 0x3ec12084410d69 0x34c11642e78a8e 0x233a116ca2313da 0x33a40f842ed85e2) (w 0x37c1a4825085df 0x94616687a319e2 0x1ce439f897316a6 0x6a166c1cd0542)) (q (w 0x17545c88da30ce2 0x190c63786bc85e7 0x294c7638c2d0c16 0x7a17ac1cd12e6) (w 0x714651401f84f6 0x264c5f885e30a2a 0x296a17cc60d14a6 0xa5408086bb03c6)))) (q (q (q (w 0x3494641835a85f7 0x63c01543099326 0x3f606d80fc861b 0xeb428a89ad1109) (w 0x337a18dcd3716ea 0x42c06a82f9068e 0x23c2de82eb043a 0x356140865e811f)) (q (w 0xc243ac431d8516 0x14413f88ce8643 0xb7c13681f080a3 0xac4082876d04db) (w 0x170c0848202820b 0x9b41704109851a 0x1bc3f480f30562 0x3ce178800300ca))) (q (q (w 0x3c0a136c6a90579 0x7ba13fc11b00c6 0x8420f9c0b903e6 0xb8617182e1111a) (w 0x27344e582b10575 0xaee14082a68563 0x24cc6a880d91bd1 0xaec01f89351b9e)) (q (w 0xc49585d51252 0xce407c88ce8673 0x96452243398cbe 0x24cc13c80dd01ae) (w 0x24d401f88cf04a6 0x211a129c0031256 0x37405e89091626 0x373c4998d510be2))))))) (q (q (q (q (q (q (w 0xce408d816b04a6 0x123432f85d51252 0x354406442538576 0x373c5c889331252) (w 0x24d41a7810884b3 0x233c00c81cd04b2 0x15c03280f300de 0xaec001892b04a6)) (q (w 0x2424577800480af 0x1f1c2348929001a 0x1d1c3a58a2d16a6 0x73417b82a11542) (w 0xaec02b82f1119e 0x2bba032c0031256 0x19c4499806f859a 0x233c17b892d0baa))) (q (q (w 0x24ac15d805705e2 0x3ce03289350006 0x19cc35f82cd1031 0x3cc4948d511266) (w 0xbdc4678065126a 0x24ac496805705e2 0x30a02bc2bb0006 0x15c49840658c1a)) (q (w 0x3ce17081ee8187 0x4262e181cd04f9 0x27dc25283bf0b05 0x15e02b891908da) (w 0x164210815517b1 0x5561ff87850016 0x15cc2b884eb06f5 0x94c29b818a84a7)))) (q (q (q (w 0x1b400c418b8326 0x93405c406380c6 0x6b41c24247848e 0x24620d6c29d0676) (w 0x42c2d8424d8186 0xfa2129c54706c6 0x8bc40f4259855a 0x39a213cc83d045f)) (q (w 0x4f400b427d852a 0x1e5209ec29f01f6 0x1b040aa429d8522 0x94e366825282ab) (w 0x5ec2b282c7002d 0xb860ba815a855b 0xce600580e9141d 0x14e0f7805303e5))) (q (q (w 0xa2415c83a303ed 0x7de4eb81e5077a 0x5a15cc1b5079d 0xb1411c833b9452) (w 0xcf61de828900f2 0x5a1a0c08707d5 0x99c05943458a82 0x62044c1770112)) (q (w 0x34c53a41e583ca 0xd844f48e4484cf 0x28d416c435b8432 0xd6c17182df0d7a) (w 0xeb417a42d98c9a 0xbd625184a70c96 0x1af4172827103e1 0x9bc0f8404d809a))))) (q (q (q (q (w 0x136329804c83e3 0x1f3c6ae882d0c65 0x5ac20d426f8c16 0x1af2138ca871b5e) (w 0xa141a380ed04de 0xc2a076c28d06ee 0x134253426f839a 0x94a026c1011a2e)) (q (w 0x187c0f642538d02 0x275c2e5857d006a 0x4aa01ac39b18ee 0x9c022412b871a) (w 0xb1c1a285fc808b 0x1b9402581f083db 0x7c607c816704d6 0x236a135c1010705))) (q (q (w 0xc7c629428586c6 0xab607c82ac858f 0x1282024c3270091 0x11b46e282230416) (w 0xb6416f430b8016 0x6d405c42d98016 0xb6218fc06d050e 0x78c17143458216)) (q (w 0xd6e78e891683c7 0x57a117c22f11b5 0x31e403d415f8546 0x31b41a242a391ba) (w 0xa1646d895d050a 0xa72091c51f0245 0x9621a2ca1f1ea2 0xd864638c950892)))) (q (q (q (w 0x85412c8d130ebd 0xd8210ac51f0a9e 0x2860af80a104ee 0x62212cc31d059d) (w 0x5d403841898016 0x1cdc74182d480e3 0x19c452b865e84ef 0x8b44ad43618502)) (q (w 0x854050436186c2 0x85626884c502be 0xda612f807300e1 0x28410a851f16b5) (w 0x1344262876b02be 0x388a050c94d069e 0x280c14f8837010e 0x23640508173105e))) (q (q (w 0x96405f83610576 0x57e34082d08143 0x2f0210ac25911b1 0xa8426884c504ee) (w 0x286460b812284b3 0xd3c26884c51d06 0x370a091c3190646 0xddc64a875f0a9e)) (q (w 0x17bc09182830c2a 0xd3c3f083170d32 0x85447d894d0986 0x15340af895b0d96) (w 0x280c14f833a8247 0x48c0b9807708ca 0x1de00580a10b7a 0x48e2ff865115a5)))))) (q (q (q (q (q (w 0x28403b85bd054d 0x244c185895a80ef 0x145410740a180ee 0x306c6eb834f01ce) (w 0x213c50d88d90cc6 0x36c0928229019e 0x1b2c005846d001a 0x130c48980a10d36)) (q (w 0x1ea050c0770a9a 0x57e0058917195e 0x208a107c25f00e1 0x5a10ac17306d2) (w 0x8a600589c519a2 0xf74149841919d5 0x22c22c80890166 0x1cc50181770452))) (q (q (w 0x232c1a783451046 0x57c5e3831d0502 0x130c03b80a10006 0x36b409240898016) (w 0x208a044c0890117 0x325400b8291085e 0x2ce50185150a8a 0x193c0da86cf0945)) (q (w 0xe6c2ff8ad30b32 0x1b40904277988e 0x271425084750032 0x280c0598c4704ee) (w 0x232c48b834f178e 0x16fc485831d0ce2 0x16f400182b7042a 0x284044808b0016)))) (q (q (q (w 0x82c64d407780ee 0x11b46e28d53186a 0x72a044c9130016 0x62045c9470b7e) (w 0x26623680cb0132 0x130c42884d50111 0x3bdc08d407780ee 0x2ac30283068113)) (q (w 0x1ec4db86bf0446 0x28600580031342 0x251a03bc2bb00ed 0x151c640895b03ae) (w 0x24f40948c570a2a 0x244c428800d01c2 0x256426984db064e 0x88c36440ab80ee))) (q (q (w 0x2ce14086590732 0x153426182751a7e 0x1b410740e18016 0x32bc4f681030032) (w 0x38426980ef122e 0x232c14586608243 0x48434d8ea70d92 0x153426982b70502)) (q (w 0x48603b80ab01c2 0x3bc3c4807900e1 0x2ac03b812101c2 0x20f406782b280e3) (w 0xabc16f407788da 0x2ae005835f0456 0x33e489800d11d1 0x3860d186410289))))) (q (q (q (q (w 0x22fc090c5450f59 0x34fc1c6890301c2 0x2c001832704ea 0x109c01289168253) (w 0x3bc15b81d10296 0x134c26d80cf0252 0x2c03884c30d02 0xe3407081ca804b)) (q (w 0x251c06b8851064a 0x11b46a9848b0132 0x26603884c31226 0x28b43ef8eb700c1) (w 0x186146875b0ebe 0x16ec00b872b034d 0x3ec14f86cb13c2 0x63c1de8a0305a2))) (q (q (w 0x944ac854d0986 0x251c04c84d510a2 0x183c6ae40cf8016 0x170c3af80610fbe) (w 0x17bc61c85ba80c3 0x4a61b283910f86 0x17fc10c81bd1809 0x4a449e81fb0736)) (q (w 0x1b2c06980170c1a 0xb4407d829f12b6 0x130c14685c31406 0x944ac80710a9a) (w 0x33c04c84d510a2 0x126411140998016 0x2c339807b0d7e 0x33e178814c80f7)))) (q (q (q (w 0x212c19281710fe9 0xe3449b85c501ae 0xc1468d3f1726 0xd5435282588253) (w 0xddc3ac89731326 0x20aa0a2c34f051a 0x234c0a281730682 0x3ec14f8249002e)) (q (w 0x6244a58a0302ea 0x4a415b84d51096 0x25244a180710986 0x26400188ef004a) (w 0x24c46541298016 0x236a0a6c109028b 0x2e4c647893f1cba 0x2454146846d024a))) (q (q (w 0x1afc03d884e8397 0x1cf20e8c46d0ce6 0x323c4a088dd0542 0x4941c681d11726) (w 0x57e0af846d1a7e 0x11b40848c8f00ed 0x4c42368d53024a 0x53426181cb02be)) (q (w 0x1de26181cb02be 0x5c4522839f127d 0x245442987f71a7e 0x25020a6c0770986) (w 0x5c469f8a45073e 0x130c42a835b064a 0x32c6d6801882bf 0x72e261846d1aa6)))))))) (q (q (q (q (q (q (w 0x43c2f5832f1431 0x264c51684490a9e 0x29143ac875b00c2 0x1324192817106f2) (w 0x2f1c421828d09b2 0x57c0e5890f11be 0x130c03b814d0142 0x264001802500e2)) (q (w 0x6244a040618252 0x33e08080ce80ef 0x113c0c8414d82ea 0xb5c0a6822f02e6) (w 0x12342e181090c1a 0xa120afc3e309a2 0x1d4400188db05e2 0x6240a682a28313))) (q (q (w 0x53600584c30ea2 0xddc16585551ab9 0x9c475b83470632 0x1d6439c87d91d56) (w 0x5d407d82f50c96 0x12fc0a58c6d1446 0xc47f895d127e 0xa3426884c508f6)) (q (w 0x6f20a5c14d0b86 0x2b4c2cc86491e2e 0x34c00b839b0bfe 0x1ec5018409053e) (w 0x130c0a6814b00ee 0x264c1ab8e3c80ef 0x35743f287d91642 0xa346558c171016)))) (q (q (q (w 0xe041be8a3e80f7 0x1ccc37f875500f6 0x57423381c90e62 0x170c0d18579074a) (w 0x1da03dc28d0c1a 0x12fc0a8407782be 0x215403d81091092 0x1dc077884d0142)) (q (w 0x11ec26284d509a2 0x9403884c300c2 0x24aa012c1290132 0x484494406187ea) (w 0x4244ff891680e3 0x24c48488cb0306 0x1de001806101ae 0x14204cce671251))) (q (q (w 0x57446b831b021a 0x26449a892d0c1a 0x4940e881211cce 0x11b413a8d3f1aa6) (w 0x146005800300c2 0x242404cc28114d5 0xf843bf807700a2 0x4c401284c30d02)) (q (w 0x24ac070807080a3 0x2502038c38d064e 0x14d4038407781c2 0x2c69f82750006) (w 0x1c429a80b280e3 0x2c13982751a7e 0x42c585806a80e3 0x3a9c46582db02f2))))) (q (q (q (q (w 0x14cc06840b3891a 0x245c070c6c30466 0x1c415b89090166 0x94261805104e6) (w 0x25cc1ac830880a3 0x3bd40674071869e 0x2ce0988109119e 0x2cc085c22d1269)) (q (w 0x9415d800300c2 0x3c082410d852e 0x1d2400a400f8006 0x239c496834f15d2) (w 0x33c46781cd0216 0xc495848d02ea 0x5d407d827e802b 0x1374265801504be))) (q (q (w 0x144012810d04e6 0x191c35980e4802b 0x14600581830a6a 0x14d40684015802a) (w 0x11b46a9805681a3 0x42441e40579212 0x2a7408482b681cb 0x24a082cd051cce)) (q (w 0x399c465410b9cce 0x24da085c1090216 0x3544298852b0efa 0x42c48682751a7e) (w 0x15c001810504e6 0x1df403b41058016 0x34fc298852b071a 0x245c4a5832504ea)))) (q (q (q (w 0x384001810510aa 0x34a203bc00b00ae 0x32c00c856700c6 0x11b413a8d530cba) (w 0x245a082c00b04be 0xadc04988cb1d4e 0x97c6828273020a 0x15e02b80e100ee)) (q (w 0x2b41a583510bbd 0x1f646d7832f1cea 0xbc417c87590e72 0x170c08488cf0202) (w 0x24ac49a8325051a 0x9cc05082bb0006 0x130c42384df09c2 0x1b140a780d080ef))) (q (q (w 0x3c77a80448143 0x216c08082f1068e 0x9cc3fb84e101ca 0x34603b84c30142) (w 0xc94744823704e5 0x344425828d09c2 0x279434840d18006 0x23743a889410bfe)) (q (w 0x53c4398989002e 0x13841398d050d8a 0xc06888551296 0x346261807701c2) (w 0x1384070c0311091 0x9a468282730fee 0x15c03b80d104be 0x5601284c3002a)))))) (q (q (q (q (w 0x14d40bc8a0300d5 0x5426180251262 0x1b1c0bc836680af 0x15c34d80251262) (w 0x5e407f4057802a 0x15c4ad84c3015e 0x15e01280151262 0x1ae07381010269)) (q (w 0x1ac3d2817d01fd 0x24c402b88510986 0x244a03bc025002a 0x1644ac84e11ae6) (w 0x15c428807712b6 0x130c01280151262 0x2524269890c802b 0x24bc02182c0804b))) (q (q (w 0x276433685f504b6 0x1b7c2a888c70f4e 0x16fc306855d137a 0x15e0f182d88087) (w 0x20da02ccb0b002d 0x5a03bc9990f4a 0x1822057c9990f4a 0xa1c18f85990372)) (q (w 0x3fe005822a81a3 0x2712082c00b066d 0x2c1ae410b8016 0x486005872a821b) (w 0x3a2092c00b08c9 0x2c50d40e98016 0x8c20580848017 0xdcc09c813f05fe)))) (q (q (q (w 0xa44141875b0e06 0x220401484bd16fa 0x2564192894d13ba 0x5242fb826e810b) (w 0x17e416386870d12 0x12f459087c3100e 0xcc447d88d91a9a 0x1d6408941298b86)) (q (w 0x256a038c32500e2 0x251c04580711ae6 0x361408e816880e3 0x3ec2a386bd0272) (w 0x1d0433983470e06 0xc4c0428af912b6 0xa8403889130fc2 0x1c61928171002a))) (q (q (w 0x183417c87d90539 0x91c0d785988117 0x24f40ed839b0156 0x22c2de85bf01e6) (w 0x2c2c0bd8837105e 0xa5403c8101053e 0x151c1b182d881e7 0xa540b280f312b6)) (w 0x1c446c8101128e 0x79c8511262 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,16979255381),(1,2040039),(2,8322211925),(3,8560325195777566638213),(4,127008694263955),(5,118210855846020),(6,1876181),(7,9187446923794593243177),(8,1013431975707648145),(9,15369773269),(10,14429167669),(11,14631420108),(12,9798992004),(13,9482761497894420971616),(14,3726679182293311234077),(15,8560036937908456136744),(16,1950127360879861777),(18,9298194957618987671645),(19,101165808402565),(20,4612100396326914007069),(21,1144041314314805394),(22,38085258954455229361668140),(23,140204444491828),(24,9187491927349770289205),(25,138555177050236),(26,77077544427637189627002921),(28,8560320687229130383496),(30,1468220762757849097),(31,572013784303329321),(32,9408979025202163204149),(33,21103644623549703608238214155182866464),(34,7010591510957118374034),(35,15503990999),(36,15975443351874444894249),(38,631424986385772045755894652969),(39,1753174),(40,15101255837),(41,574473698805677192465142054952),(42,7637843850511506276487),(43,631416523351488288909409042472),(44,118211326083222),(45,563000534513295392),(46,572010484829167671),(47,1044962122311270535),(48,1139537160098857056),(49,9799016488),(50,6267579042081187684208907964088373),(51,1612345298024521769),(52,139103322218702),(53,9150553417501473415197),(54,9195003944),(55,37782843036619382200901673),(56,74961887286708165115551773),(57,9731907624),(59,1117016417076084886),(60,1122344),(61,21103644623549703608220202506928955433),(64,21104029996760417504022823292138496029),(65,1013431976714674321),(66,76171476635160096463388701),(67,112710479126663),(68,828744803935289360),(69,4361173682033457003695553706205201),(70,1040455223410811063),(71,75263565195190918942457904),(72,344406965955945965054546257237442011660420),(73,136903426236500),(75,115465624213968196417077318),(76,139104932864040),(77,16912449588),(78,53332153114677),(79,75264081699521383719772214),(80,1139547610023690455),(81,1148557009844699232),(82,1237124),(83,77380587534781989078606009),(85,828762948428464278),(86,13577375654783446548521),(87,123709488201878),(88,4686022490508392906822),(89,5050874653432421439865267285303337),(90,15237479035876695269455),(91,38387195225416114324635665),(92,8560118009300698333224),(93,1117016417545461915),(94,1286196),(95,1491011),(96,314468205776475773916842106912),(97,15033172055),(98,10134519862),(100,1204276),(102,119860593524838),(103,1121514516997472413),(104,623990998330158984835948912680),(106,16711614504),(108,1089588),(110,1744948),(111,1333122118241820708),(112,616563056637574874197393842204),(113,111232539094348426329341997),(114,55011880748630405911224348),(116,13356163124),(117,1657393389731881001),(118,33618106124972089155614881401853678110636285100061),(119,1135023664799686749),(120,123709890871453),(121,74961887327305439725920296),(122,139104865665181),(126,959367887981904008),(127,12483674284),(129,14899929235),(130,139100905914420),(131,138552828133500),(132,572013781216305193),(133,119861197504711),(134,17114325164),(135,210015244501039),(137,11806488217657130016797),(138,4685909895567288737821),(144,14161166473),(145,9335097462319430082748),(146,14430036125),(147,572010484829167648),(148,5030488229662646450173225996722205),(149,127008023117893),(150,4612235513112969232461),(151,6161784534403293888574),(153,2576175536713918192893777844813890),(155,16711983156),(157,139103053660317),(158,17114521804),(160,1013431975707672733),(161,123708950937735),(162,136903425425462),(168,7822239228153448603702),(170,140204712927447),(172,563003284903133216),(173,118209849327668),(174,495452590638014509),(178,118209849516192),(183,139104932896993),(191,68009087940328049276493959),(194,1144053407936053374),(197,1153061707440627872),(198,68725986992181),(199,15503909011),(201,1153045213960839328),(202,4686036001307275018281),(203,6612380004436461027237247475892230),(204,563003285104361501),(206,828762947891413044),(211,130305886830728),(212,125905154768936),(213,495453140125728785),(214,1139511322648936488),(215,125905692565544),(216,90718635196456),(217,118209782341684),(218,125905155432488),(219,125905692565556),(221,16644317200),(223,175930249289745),(224,1026911433608568873),(225,1148554809277939869),(233,3800421137435417001991),(234,262460819745340580137078677510),(236,1029998152983246860678685073440),(237,100617059360808),(238,14020097521897116704797),(239,1153061709319864477),(240,100616522227752),(242,1040423332942479400),(243,1616862093603823717),(244,123707407269940),(245,117110202990646),(246,633902376662242493929675210897),(247,8560118003803140194344),(248,77077507502610099444383785),(249,574473698252265853157117050920),(250,1116994424627699753),(251,127008962699304),(252,13577299091387939422253),(254,4685959440113609506864),(256,140202833797267),(258,1148557009911390269),(259,16712007732),(260,576949578330841125005674414230),(262,11879448617),(264,8560118009300832550952),(265,136903559790678),(267,307041168527758110209454997532),(269,1031444175261311109),(270,12281348129),(271,101167352037439),(272,1153045214095057056),(274,127008492937348),(275,4686036001307274739760),(276,8560271153131190100104),(278,17114521757),(282,58492522500078277034101282820262797341),(284,140203236450511),(285,1387177408398270493),(286,37782658519625305644335121),(287,130870204740245898366582796),(288,9445881521099935301838),(290,69825498636373),(291,8744801627218558124072),(293,229256563884085),(294,15034138720),(295,1531360221137092660),(296,51513588692382592347804902897488306214),(297,9408956493459191423101),(299,15237402456538739040278),(302,9408668240540568223894),(303,16711622696),(304,140754200363048),(305,572025879401029680),(307,116558769872980),(309,118210252169268),(310,270245118056071185),(312,792358703388051795370255548457),(313,138555176222816),(316,1139510764906971152),(318,968374535937130536),(320,16712015912),(323,15638241320),(324,15638257704),(325,136901614297128),(329,97318524297256),(330,12416639016),(333,9187523509730156249220),(334,1657385142991986705),(335,1761487),(341,12282388532),(342,9408758316381741752465),(344,9408668240538688847912),(346,136901949841555),(347,14227914836),(348,127008962027560),(349,2039848),(351,876646),(352,15790984941429569863750),(354,140202431144134),(358,93393430738892324237385769),(359,1117010917370077224),(361,4686035991408582983709),(362,122105418761067390839439392),(363,7181353014),(366,80273543823400),(368,118209849303092),(371,1153061709118644439),(372,12416639028),(373,136901614297140),(374,1121519464933490742),(375,69521425950584441463431209),(377,1148554809546342496),(378,8377266582831491193191153260748841),(379,16711622708),(380,1022603459001754453713636622439),(381,127008022913064),(382,454893802491338793),(384,127558718603397),(385,1657384043480358929),(386,238048294395957),(388,124829523650771927469711422),(390,139653480751319),(391,8412417927876459175964),(392,169328347856925),(393,169328482099229),(394,4612122919274396745760),(398,16711606312),(400,97024229799635456451469374),(404,139649050722388),(410,309515538777373061912037949457),(412,1148541614467506228),(414,140203236450344),(415,68725181423645),(417,1139528367697264668),(425,38387933167259749374681126),(426,11437553313092724973609),(429,9371900838335818244189),(437,9445881510103007027406),(439,4612068857383210950668),(442,37782953658532082238308398),(447,262474421489161483201370275844),(450,846777897297674292),(451,17114259508),(455,1022420481855488052),(466,4685927890723740713001),(476,9298276022415903858738),(482,11806488217656794357777),(483,17181909044),(486,4685936921015491158054),(495,38388006895683748143276049),(497,67),(499,4612172457767430520861),(500,15053020595190753755202),(502,4685968447862754172966),(503,1139537163924963430),(506,1139537164662710374),(507,4612100382582011928608),(508,93095996004977809996349493),(509,567611759361752436411184634296069907660844),(512,124826276816636177120157734),(513,17114521798),(515,1711436586065436741),(519,1121497472754827292),(520,1044961022799651021),(523,563003286044172317),(526,16711606417),(527,38388006954236044078727216),(530,1441220604396478505),(532,38387896273771601955577897),(533,1657384043480211504),(534,465527215438950560121555613528082893783062),(563,33249260523574189116170278),(565,572013783833567273),(568,7261635009754919340917610303512674),(572,14056914439506230026281),(578,3984960646213588557860),(586,1022594089789506725320602665047),(600,3984960646211910934569),(601,15385147559110341468186),(603,14430027871),(606,1878069769794920477),(607,16711983287),(627,30527664611779644701933609),(642,1441205211099373585),(646,12986944728738600034321),(658,1153045214363558048),(659,1819512527802261548),(719,202326851526763),(726,4058770141607283441705),(733,77380587570808036982833302),(742,139648111247486),(750,4686036000205011607600),(755,4686036001304657494064),(756,10920940921525658525704),(779,571987392802979869),(781,13503584176538181550126),(824,140204713124072),(829,1044958821762605192),(837,32644797613767974040444964),(848,7748194942240954539450896461873196),(850,1720444883154100286),(857,1794263),(861,127008023134391),(874,1787965337157812228),(875,68725651447861),(883,1445714860993806384),(884,1860020734655873062),(889,1139547060267884750),(892,1139547059999383758),(893,136354543165644),(900,3318043),(901,3416349),(902,2048751176628746425861783922286597),(905,1139548711078764750),(908,1044958822367002760),(912,3449129),(915,3547433),(916,2576175536713622981926657091674158),(918,1783483730447679532),(920,1819512527466643500),(921,1842030525603495980),(923,14942340130748496445506),(930,1139534415614607388),(932,3137847),(936,463926290647785513),(945,3547457),(946,14906410421715883786269),(953,3318087),(957,14610298737421724516418),(963,113260906021007),(964,1135044007711178792),(967,563017030140936221),(969,4685909891718528278550),(971,4612172457767900258321),(977,1396163716931960851),(978,123709756727446),(989,3449189),(994,3449191),(998,1878056573977665577),(1006,33249445004553216239992870),(1007,3481969),(1008,571990141716308000),(1011,454892702174281757),(1014,619044981234851520566003335322),(1019,138548934582325),(1020,819740898182479925),(1023,6247244621162532862840330510475270),(1035,85771571437601),(1036,6247616059698610531864942471454761),(1051,136354073264332),(1056,1720444885033345118),(1069,4686036001304657494057),(1071,1945624866401779772),(1078,139104865665236),(1081,139104932864183),(1083,1153060607123661005),(1085,1585320400316006429),(1088,4612068853535994019869),(1090,1612358492500041798),(1099,136351724003460),(1106,14647034586384019038212),(1112,563005482785480745),(1131,1819524075560099884),(1136,1148541615004549255),(1147,563017030140674077),(1150,136349240836228),(1181,14647106643980540108804),(1193,13134550210372348256297),(1195,1008928926104912016),(1203,38386973864503724162400288),(1209,3383607),(1210,3416445),(1215,131401304367238),(1216,1720444883556851799),(1223,1745030),(1225,3383679),(1227,1720444885033271351),(1228,123709488226454),(1229,136904298651784),(1233,1117016417478811854),(1235,123707407384712),(1245,1139536064413335652),(1247,12415565864),(1255,3416405),(1258,29319919527919614859722784),(1260,3514721),(1261,1013431976714281105),(1262,68725651120160),(1264,127008023134358),(1265,3449173),(1267,139102516822221),(1272,1148541614467235975),(1281,139102919516317),(1287,1148541614467629239),(1289,16643686452),(1291,1855536379099480096),(1292,262470492037476332793191841836),(1294,14093884498192760496183),(1296,1153045214564819104),(1297,17114521810),(1300,127557107761288),(1302,3416373),(1312,1139528367697477686),(1314,454896551270359072),(1315,3514709),(1319,125909182636167),(1321,3383655),(1324,1720444883154198590),(1325,950360688727212182),(1327,1441220604396478512),(1340,3121461),(1344,101165137272968),(1347,175925887311904),(1348,1153045214095073465),(1353,3121463),(1356,1121512867863625780),(1357,136901613240372),(1361,226503556562976),(1365,2531625),(1366,3726512548007385571366),(1379,486445940870971409),(1382,1387141674270367780),(1385,1139538264443338957),(1395,15237573608719084118071),(1399,169333179736117),(1400,1026920778988101686),(1413,14698602646),(1424,3547445),(1425,1720444884832018526),(1428,4612235516961729716306),(1432,8154397717272776999047),(1434,9482747975546707083364),(1435,69827377422389),(1436,1333121018595975206),(1470,1927609366165815349),(1480,16711983288),(1501,8560316187473632854087),(1507,1035944471051493460),(1521,1445725306757038142),(1522,38387195225416114324766752),(1525,1148541614467727510),(1534,238047958835236),(1554,136354743525417),(1559,108202698242202934377373737),(1562,136354408882380),(1570,1841981044291584004),(1571,14899929223),(1573,1711437685778587708),(1579,136353871487108),(1593,210015244607582),(1600,127008023158934),(1607,118211594346631),(1610,4685968442362444513312),(1611,1139547059999326365),(1612,1139540462862303419),(1615,13208332683068297371689),(1621,122408425186410819356295234),(1624,122060489285782),(1632,3689691126247949647876),(1633,127557107327109),(1637,127008492937366),(1641,8560316187477793636484),(1666,139104932864184),(1668,140204444491960),(1675,122060220809399),(1681,12349218951),(1682,1720444883556876350),(1702,169328817659957),(1704,68726255165481),(1716,123709958094993),(1718,4686035991409052614685),(1719,1148545463832297679),(1734,17181712591),(1738,2287666511357552099350),(1742,14130701413602044952646),(1743,140204444549345),(1745,17181909221),(1746,1711436585126035509),(1751,175926021685289),(1753,130307430326444),(1755,1396185707164614678),(1758,1396185707164639254),(1762,139102651064525),(1767,140204713124024),(1785,123709958095056),(1789,17181909175),(1791,8560320698774472654984),(1797,1711436586065559597),(1798,122060220457095),(1802,2576128491667288936085707345477676),(1809,16644284550),(1815,14093884489946423287870),(1835,208915598762037),(1843,15101255893),(1848,123707407655048),(1850,1387164214124421149),(1857,1842030525804879918),(1860,571990141716308016),(1868,14899929286),(1874,210564865777717),(1875,572025879065452597),(1878,208915598770235),(1883,169328347815977),(1915,10804756496),(1930,1932095923027591238),(1937,12349341831),(1948,572010484829167645),(1952,9150287691929185067090),(1954,16644235396),(1955,1117016417478754461),(1969,4612172453919945277469),(1989,140204444147890)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2753178 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0xd1c23886430621 0x294c080860d0612 0x288c325804c823b 0x256c026c54706c6) (w 0x1d643ad8a2d023a 0x3cc14685c306f2 0x5c44a3807111b2 0x1c64988851064a)) (q (w 0xa245148c351d31 0xc4a079c3bd00f2 0x5c4543875b145a 0x111c095411d864a) (w 0x244c28a855b0906 0x27646408ccb08c2 0x1d8408086bb139e 0x47454388d90eb6))) (q (q (w 0x5c4192807101e6 0x1c642880151262 0x28b42ff821b07f1 0xde4522875b127a) (w 0x20c327882f02da 0x14d43798d17044a 0x23400b828d064a 0x882041c1010f4a)) (q (w 0x20c363808502d6 0x5434d8e671226 0x4043d2808d002e 0x1bcc6b4882e8107) (w 0x25644cc816d0a6a 0xc94753806b0fc2 0x256c0aa83b880d7 0x1c473382a100d6)))) (q (q (q (w 0x11c4a3406b90a2 0x1ae038806b008f 0x23629a86f31be5 0x145408ec17d1441) (w 0x19943fd89931646 0x2344ac86c703ba 0xd1c11e408d8d36 0x61c02b893d105e)) (q (w 0x9f414a828702d6 0xf740aa89590a66 0xe7422b8beb0242 0x2bc4f882010032) (w 0x2344ad804d0202 0x399c4898015128e 0x2bc22b8999064a 0x283c4ad404d8202))) (q (q (w 0x1341de82fb0106 0x2144038806b11b2 0x46c0638062809b 0x2c0d385ba80af) (w 0x34c64b8837018e 0x18e07d829f1406 0xb3c46c8ea712b2 0x20ba035c04d00f2)) (q (w 0xc9c04383f702e6 0x46403189591c46 0xa7c5858165106e 0x42407d88d902ea) (w 0x544ad86cb00d6 0x132035c931009a 0x1ae4a3806b045a 0x3ec29a814100ed))))) (q (q (q (q (w 0x13403580718306 0x1de1b182ac80d7 0x2782041c0f300d5 0x63c07d80630242) (w 0x1b2c49e8d5112b2 0x20c035804d061a 0x18e03583bd0806 0x13603180710099)) (q (w 0x33a031c6010219 0x12442f406b8302 0x212a024c34f064e 0x1244a483f50c2e) (w 0x12614680031296 0xb9a038c32106ed 0x214a041c6730d7e 0x1ae46d883100d6))) (q (q (w 0x21e0ee8a790475 0xb5c05f813311a1 0x2be039867a811b 0x65a063c7511281) (w 0x32ac03d83e50cd6 0x4841cd8dfe80f7 0x288c09e864f08ea 0x44409284a4819f)) (q (w 0xe6c661829a81e7 0x3cc32784730452 0x3ce03a85d51722 0xff42538cb10215) (w 0x156c0738a190a2a 0xd546de8a590d4a 0x1d844b9899313b2 0x5cc1e2844f0eb2)))) (q (q (q (w 0xc9442580f31056 0x24ac74483230632 0x234c1468049069e 0xf8c00189431296) (w 0x2b32079c4bf0576 0x16640cd80df1556 0x1acc00b839b0bfe 0x9e206fc5d5053e)) (q (w 0x1d8c543850502e2 0x12941d685a10f96 0x5c569864f0aee 0x27c07d829f0d66) (w 0x175425f80df11ba 0x4ec091409f8b86 0x37e14f86b3002e 0xc5c2ea810910aa))) (q (q (w 0x1534364809f064a 0x37c3fc410b9b46 0x1b2404f83170216 0x17546d184bf0a9a) (w 0x24d408488ce813f 0x12fc04f827302de 0x1534028801a813f 0x368c04f86810d92)) (q (w 0x33c15d80f31722 0x6e00a804d0baa 0xff43528a5907d1 0x1acc5fe8017102a) (w 0x3a0c1a783e3053e 0xd3c17e892b09ce 0xa344a182a10092 0xc15d81a31296)))))) (q (q (q (q (q (w 0x5d473a840e8093 0x5ac0ec8a2d05e2 0x12446982f102ca 0xaec0018943126e) (w 0x27e08480c68093 0x1cc40a2877500f5 0x7240e78dc50e66 0x5741d2846711b6)) (q (w 0x2374468860d011a 0x123416b828d07c6 0x250203dc3fd013e 0xde43ac82f9148a) (w 0x3bda046c5c3051a 0x5d407d88550116 0x22c192808c8117 0x1ec178816502d6))) (q (q (w 0x3ec14f86b3002e 0x5e15d80490b86 0x1b1454480690141 0x233c6a880331a0a) (w 0xaec024809f11a2 0x54026801b002e 0x24d4059884680d3 0xc9c19282731a0a)) (q (w 0xbc40b2816b011a 0xaec00b80690202 0x54026801b0092 0x35440418948802f) (w 0x2cd2024c003126e 0x1c741388b39064e 0x192c12082f50eb2 0x3ec14f8a230a8e)))) (q (q (q (w 0x7342e1869b0006 0x20c46d40698092 0x1ee03488d11aa2 0x17bc329825504b9) (w 0x641068485191e 0x51c0c0844f0382 0xc943fb806b01a6 0x24fc0d18a45062e)) (q (w 0x3c6e7816b00b6 0x1ec08082f102ca 0x3e15d804900d2 0x12c4556820504e5) (w 0x16e0e682a11aa2 0x14cc361811d0279 0x126024805b1252 0x24a402dc2f11a11))) (q (q (w 0x554176406991a2 0x1a46a882731b9e 0x5c15d800f0092 0x3e02680150036) (w 0x15d42b884110df5 0xb0431e8f14802b 0x112450b40178162 0x1b9c1bc401b816a)) (q (w 0x1361dd80548093 0x16d42db83c112fd 0x172c2be8d6f0f0e 0x1a61a7811480ab) (w 0x1a4035c0d710a1 0x256c28e895910da 0x287203dc00f1246 0x248c4ad807b1d4a))))) (q (q (q (q (w 0x279c3f6407b801e 0x296c389815702a6 0x78402686f905c6 0x32c1ef88fd12b2) (w 0x35c06d80fd10a2 0x14740b981271226 0xa54007892312b6 0x1ec46c80f900f2)) (q (w 0x134540882e809b 0x1ec46c829501f2 0x291449e404d80f2 0xc9479c8913001a) (w 0x3c491895b02e2 0x35c489404d809a 0x134428809d00f7 0x2752026c00f1246))) (q (q (w 0x20e0b884db082e 0xa84045c73705a9 0x23628d8517064a 0x1ec2050c289128d) (w 0x23443d80b1860a 0x3c491894d11f6 0x22a059c32511b2 0x21ec2ae84c90892)) (q (w 0x22e19282a10ab2 0x2cc04583250161 0x22e46c894d11f6 0x2c619282a104d9) (w 0x23da045c08b00d5 0x1cdc50c85270cd2 0x2d6691898e8167 0x22e045817100d5)))) (q (q (q (w 0x244c007809d1245 0x274489408b8116 0xa5406d82b0813b 0x5c41928a4501f2) (w 0x3403d893d10a2 0x274045804d08f6 0x1f9a026c00f1246 0x64c41b408b82e2)) (q (w 0x2760be85251b1a 0xa4441780950121 0x36c4c78e8904f6 0xc9404e86c709f2) (w 0x134498885102fa 0x21c002409192b6 0x256c03c80911226 0x214446c800f1246))) (q (q (w 0x6fc125875a812b 0x24f42f88d69105e 0x27602689310026 0x2744d18143131d) (w 0x5f405189590a76 0x13404a893110a2 0x20bc14380ae813b 0x17c41c6816d127a)) (q (w 0x13847b18029010a 0x28c4ac809d1226 0x24c4428817d012a 0x21646c82a1009a) (w 0x7a04ac29114bd 0x4340258a5f035e 0x2ec0b18161068e 0x1d6c59b895b0a76))))))) (q (q (q (q (q (q (w 0x3d147118aef145a 0x24c40c1828701a6 0x1e403d8005009a 0x3c49188d9010a) (w 0xd1c04a882e803f 0x2ec261816313b6 0x1d6c403853b1b4a 0x2cdc1258b2112b6)) (q (w 0x24c40c188d915de 0x2a4c6db404b809a 0x132c21640959896 0x92c36b879109ba) (w 0x253447d800508c6 0x17c402580e7012a 0x14193801f127a 0x3c491808500f6))) (q (q (w 0x7e02688d90542 0x342014c4e10051 0xa1c1d181b50e32 0xa5403c8e708097) (w 0x7e0268931003e 0x244a042c4f910d9 0x24f204ac93d0026 0x5b44368a450026)) (q (w 0x5f42b886c7064a 0x134498801f001e 0x24f204ec851105e 0x1d6c0098a2d1cea) (w 0xc940b6837910da 0x1bec22b85750d8e 0x134498800f02fa 0x27400f882f051e)))) (q (q (q (w 0x84403409d90a2 0x256419886650d0e 0x214404e84c3010a 0x134498801f001e) (w 0x388a010c82f12b6 0x60c00f81f51e46 0x2562042c04d1262 0x1bea04ec00f01ea)) (q (w 0x3c42b8857508ae 0x1ec00086c71b1a 0x248c01080018306 0x860268931001e) (w 0x7144c7817f05c9 0x225c1b88b39068e 0x1f3446c875b0e3e 0x24f414683250122))) (q (q (w 0x3c436801301b6 0x24c40108075003e 0x251a03dc851009a 0xf741d685cb0102) (w 0x291c241838d07aa 0x244c23184e116fa 0xcc4458893d0026 0x23ec428807b12b2)) (q (w 0x248c4ad801f129a 0x134498845d001e 0x248a010c02100ea 0x134498800f0002) (w 0x220404a40018042 0x28c4ac816d1aa2 0x4026893102fa 0x2144417801f051e))))) (q (q (q (q (w 0x251c0f881288043 0x10941ee83470b96 0x12f4014875b071a 0x354449e80131226) (w 0x7c29d8d690986 0x256403a845d10a2 0x24c401081870146 0x7c2010c04d0002)) (q (w 0x3e41b1816700aa 0x14ec6a8893d010a 0x60c04e8001003e 0x7e02689310042) (w 0x14ec042801100ed 0x13449880010042 0x97c05a4001803e 0x7e007804e8023))) (q (q (w 0x17cc05c827b0091 0x97c14080790896 0x27c19285bf011a 0x245c194800d1282) (w 0x14744a5895511ba 0x8600180bf000a 0x400180691295 0x245c00888328053)) (q (w 0x27c00689168023 0x2f8c08940498212 0x42026c60d069e 0x4192804d0162) (w 0x8400280290092 0x1002008c01f0002 0xd2c1a887d903aa 0xdc40f80b7053a)))) (q (q (q (w 0x31408d898f02f6 0xa0412f8079000e 0x1fe42df815d0116 0x234c465860d03d6) (w 0x3c00888d511ba 0x7c01080050006 0x352003c1710002 0x4614086710f12)) (q (w 0x167c49b81cd04a1 0xc35f86711b46 0x3449f40218542 0x1f7c01081070053) (w 0x1d743af89730e42 0x4400e8a870eb2 0x76192800f0002 0x74465808b03d5))) (q (q (w 0x5c400280010022 0x2502003c01f000e 0x3449b401d897e 0x112c0718a188043) (w 0x18dc1a5863f075e 0x18344c08b23012e 0x43c01085c317ca 0x1f7c00e851d18e6)) (q (w 0x1d7c5298993145a 0xa3454387590eb6 0xc941f180030116 0x40028093063a) (w 0xa435f8dfa8093 0x12418e808b0126 0x1c0b880050002 0xa041304007803e)))))) (q (q (q (q (q (w 0x12619883f68053 0x124026c2bb0001 0x1e0b8800709b6 0x1e4c0d580e70111) (w 0x97c42a851d0c1a 0x21242df801100f2 0x21140028843001a 0x4001884b001e)) (q (w 0x12c41028aac8023 0x212400881cd013e 0x144298843001a 0xc425800f108a) (w 0x3532008c2a10002 0x4419382bb059a 0x212c00788450023 0x126000884d0006))) (q (q (w 0x119c64a81c5043d 0x2154146851d0c1a 0x212c4298dcf063a 0x12fc42482f10006) (w 0x1a4187831c80d3 0x4024883d097e 0x126003800f108a 0x205c20e80111079)) (q (w 0x2114425884d0092 0x4001800f000e 0xdd2003c00f049a 0x3e402240118a46) (w 0x2022c2b502fa 0x175405340498132 0x1b1427c8d050cb2 0x61417989ba80d3)))) (q (q (q (w 0xa840e68109155a 0x1240348a4107de 0x15341398003001e 0x1261928001000e) (w 0x12400388730001 0x1c000854d04e6 0x234475389408093 0xc4010801300d3)) (q (w 0xcc400380031b3e 0x1d602480010502 0x97c68480871295 0x1de00188d3121a) (w 0x1e44d3804b0b99 0x367c3408ea704be 0x3144d3407b8502 0x1ec12f80790096))) (q (q (w 0xa2025c0770d02 0x12c03480298d86 0x403a803100ee 0xc60248331000e) (w 0xc400080791335 0x5f40c54031800e 0x354401080690d86 0x1c00980010006)) (q (w 0x252a009c0310092 0xc4a025c8d3166e 0x3a9c4aa8069859a 0x1d419f88ca80eb) (w 0x24e4034404b8096 0x1b0c6d188d1126e 0xc6a8801f0096 0x12400380130002))))) (q (q (q (q (w 0xc01040138062 0xbc4022401f9aa2 0xcc400e885b068e 0x402d801f1aa2) (w 0xc40248013000e 0x7c19f8092803f 0x4e00080130092 0x7e2a6809904e5)) (q (w 0x15c442a887711c1 0x45c4c780e50aea 0x1b14001884b10e6 0xd0c3a2801f1a0a) (w 0x21142a68273000a 0x4c0038001001e 0x3a9c0148854803f 0x382010c0031096))) (q (q (w 0x8441e828b1722 0x1c00f83270002 0x12fc07240218026 0xc3c2ea8d9f10aa) (w 0x4c425801f0042 0x1e0008003000e 0xd3c6db87491c5d 0x1a009c60d0542)) (q (w 0x373c0c2401f81ae 0x245400183ef0026 0x3c0278005028a 0x15a009c00104be) (w 0x97c00980e702ea 0x102009c001000e 0x77c40c89bb00c6 0xb340c286730d7e)))) (q (q (q (w 0x243c0a280130212 0x7c48a83ef1212 0x13c00280070006 0x612009c00f0002) (w 0x60c04c81090386 0xcc03080d7028a 0x13c00280130a9a 0x1c0008003001e)) (q (w 0x97c13380568027 0x243c037402182ea 0x243404988cb0042 0x7c00380010006) (w 0x634007804f0026 0x86009800f049a 0xc4868ea70289 0x12fc59b88d28053))) (q (q (w 0xc66a88003126e 0x1a840d0837f1b39 0xb0c32182a51c2a 0x199403282bd1d6e) (w 0xd2c1a8860d0b86 0x106193828d0bce 0x1f0c0208e150965 0x16b42d0811f0bee)) (q (w 0x1ffc46b83b10e12 0xaf475b8643054a 0xd2c1a8860d0b86 0xc9c032828d0bce) (w 0x260400880ac8083 0x200c4c987df1082 0x395c02040118ff6 0x179c1a8834b0022)))))))) (q (q (q (q (q (q (q (w 0xa3419380290062 0x1bc46e401187c6 0x70c4a5801d12aa 0x354402780110306) (w 0x4001800f009a 0x7c00980070262 0x145c18a40018042 0x3e11881f8800f)) (q (w 0x162004c0090055 0xef451480fb053e 0x4e00080dc8023 0x10a200ec38f0b25) (w 0x95c551401f8c1a 0x436483c68043 0x6403681f28053 0xc600089be8057))) (q (q (w 0xf6c51480a912ad 0x2e40f780531c1a 0xa1c03c815b0056 0x40d480c903ee) (w 0x10602780310a9a 0x3fa022c0010179 0x18fc37440499932 0xcb447b83730eb2)) (q (w 0x4170404b82e2 0x7e2e1801e809b 0x1a6c332830d128e 0xef416280cc80af) (w 0xd64a38239006a 0x166c2a3829f06d5 0x1b3402b895b006a 0x446c854d0136)))) (q (q (q (w 0x7342e1835280af 0x251c02cc60d003e 0x3b202dc69b061a 0x21443ac87d902e2) (w 0x151c07d804505ea 0x256c01a86730b86 0x160402b868100b6 0x248c46c894d0082)) (q (w 0xd3422480b2806b 0x5c4025819913ba 0x12e15c81e48083 0x2e412182470039) (w 0x7b200ec0010352 0x43414c817b0072 0xac02980f7003a 0x2e40f782650096))) (q (q (w 0x6a4064828700f2 0x1744ad89bf0002 0x21b4366891311b2 0x42a6800d091a) (w 0x1040e380b2803b 0x27740ac80070892 0xa340b8832d0332 0x10602288508073)) (q (w 0x134c00e804b8072 0x244c4a688d9000a 0x7601a80bf001a 0x7401ac001026d) (w 0x14e00082f6803b 0x32202bc005009d 0x406c405d8002 0x18e00082aa80c3))))) (q (q (q (q (w 0x284a032c001036d 0x41c240698002 0x1be0008a9880db 0x81a03ac0011535) (w 0x41c340778002 0x206000810480f7 0x85a042c001049d 0x40ce40878002)) (q (w 0x22e00080e88113 0x56a046c0010135 0x417440918002 0x25600082ea8127) (w 0x6a2017c001005d 0x40d840978002 0x26e000821c8133 0x6b204ec0010365))) (q (q (w 0x40f4409f8002 0x23e000808e8147 0x9aa053c0010671 0x293c01540018002) (w 0x25c018805d050e 0x25e0298d048057 0x62054c0351261 0x3c8c03080ad80ba)) (q (w 0x2a2058c17d015f 0x2401580a9803a 0x16a015c0a90d36 0x23401580a902de) (w 0xb4c028884a80b7 0x199400f800d056e 0x2a4015828d00b6 0x26054869b0012)))) (q (q (q (w 0xae01880790145 0x16415b40518152 0x84c4914059801a 0x36347a3801480b7) (w 0x21442be85cb0306 0x1a0434d86c7128e 0x199400f828d05a6 0x24028805900ae)) (q (w 0x60c05740158152 0x54001884b00a6 0x199400f828d05a6 0x2a4028805900ae) (w 0xac49840098012 0x7e0308018802b 0x244ad8201149e 0x166491801d1262))) (q (q (w 0x4fc241807d1981 0x25cc38589cf0f46 0x1e5c3ac875b0bee 0x138423181bf02da) (w 0x35a203ec005065a 0x1f4417845d1662 0x17408c8019006e 0x5f4057828d0b02)) (q (w 0x114428853b00c2 0x1942c94019839a 0x1e5c0b385ef021a 0x172c2be882f00aa) (w 0x17c05640378a76 0x5f4052803708ba 0xc04022885109c2 0x644a3857d0b96)))))) (q (q (q (q (q (w 0xa34489895b000a 0x74004893100b2 0x2601a8051001a 0x236400cc0750161) (w 0x2600e8009119e 0x20403680650155 0x34489401d813a 0xd600484bf001b)) (q (w 0x18404988970039 0x214200ec9590012 0x41a380451ada 0x2400e80350136) (w 0xd4129895a806b 0x240538009003a 0x2425f803512b6 0x140228f40803b))) (q (q (w 0x74027403588c6 0x7401a800c803b 0x7603d895a801b 0x2425f8009001a) (w 0x360b880408013 0xa4466980710141 0x174030882f0016 0xc403c80af02f6)) (q (w 0x12da01ac00901f6 0xfc0608947077a 0xd3c49e847b006a 0x360048931001a) (w 0x16fc03c8011128d 0x236400685bd184a 0x360348009127a 0x27466582ef0111)))) (q (q (q (w 0x22c25340118126 0xd428a8966806b 0x135400083470202 0x24c404d804510a2) (w 0x364918069001a 0xde199807f06dd 0x42020c2bb0019 0x146080800102ae)) (q (w 0x15600680530099 0x16630681cd07d9 0x3a6408180610015 0x24dc06085150017) (w 0x16f4048816b00b2 0x24001807700a6 0x24402888d080bf 0x34020805f00ea))) (q (q (w 0x145409740658012 0x40088089068e 0xeb425b40118202 0x294c4ec88850a1a) (w 0x207c14e87d90fc6 0x20f430685c302f6 0x4c032801102a2 0x17c03a80550122)) (q (w 0x822008c00d0082 0x404e803502ae 0x234c03b80630202 0xc02f80750022) (w 0x233a000c00d0082 0x104146803f011e 0xc000892b1252 0x60278009001a))))) (q (q (q (q (w 0x1a2006c175015d 0x14034401188f6 0x2449e40358002 0x14743c7806a8083) (w 0xd601a86650002 0x401a82451225 0x5e2df8016806b 0x1f1404c8bbb1109)) (q (w 0x1e40e2880f03de 0x14741a783cd1a4a 0xadc140825f1216 0x4246803500ae) (w 0x12202ac0090026 0xa4c10840498102 0x130c6d9804903b6 0x1e9c039855907ae))) (q (q (w 0x125422383ad1046 0x26c02180170356 0xa0402a88cb013e 0x243c083851d04be) (w 0x242c2df8003178e 0x123401a8057056e 0x5e00480130002 0x2a1c11a800f010d)) (q (w 0x1e9c3ec83510696 0x6c24a8c950eb2 0xa3446580950136 0x2f1c2df801708d6) (w 0x242c48788df056e 0x428e848d00ae 0x2400980350006 0x3c3408028801f)))) (q (q (q (w 0x2007c69b006a 0xb72000c00f0186 0x174007c11b004e 0x5e018817d01f6) (w 0x6e029817d0121 0x9e01880b10001 0xd600080930161 0x16402780470001)) (q (w 0x5f40578031184a 0xd446c80090002 0x234402c89368087 0x6c00040478012) (w 0x315a000c043009e 0x3e02e800f00c2 0x6e4658059056d 0xc49b85c3008d))) (q (q (w 0x1ca2021c009127a 0x89c23c8067080e 0x15e40f381fd032a 0x11e46a88d30c1a) (w 0x20344cb812d1c29 0xcac30a861307f6 0xd3c2ee841f0093 0x118c05f894d11b2)) (q (w 0x17c414682630cca 0x4c2e2801b000a 0x15601380430002 0x199414680bf008d) (w 0x171400d80050be2 0x9c02180010026 0x122023c0550006 0xfc2ee841f057e))))))) (q (q (q (q (q (w 0x17c41318047069e 0x6c00284630cca 0x9c14680430b8a 0xd405f80010026) (w 0x6e2a3800a8003 0x4c489805712b6 0xc0c0dd40278002 0xcb434488030fbe)) (q (w 0x17c4269804510a2 0x244c2df8041004e 0xc4020800f0026 0x5c498400f9246) (w 0x32007c923001e 0xebc04140178062 0xdc29340358a36 0xde19682a91b2a))) (q (q (w 0x149c31f89751c15 0x125c01081d30f22 0x24ec01b837f0daa 0x1c3419a87370ef6) (w 0x5c400384d308c6 0x2ba003c035065a 0x2144003882f02f6 0x9c05f8931002e)) (q (w 0xc446c894d0082 0xac00780111226 0x1c000801c800f 0x1c19e8946800f) (w 0x3e000895b1246 0x1a2440089e30109 0x17c40228851065a 0xadc02b846309a6)))) (q (q (q (w 0x1234003893d0022 0xaec00a8009001e 0x247c2318b28800f 0x244a007c5f10bca) (w 0xc49b4011805e 0x1c61285c50b86 0x5ac1f340158012 0x34057884301de)) (q (w 0x1bc6e789150be2 0x244c48b890b1212 0x400480070026 0x4c0088916802f) (w 0x256a008c001002e 0x6c49140178002 0x2534025401d802e 0x7400284d311f6))) (q (q (w 0x4400388d91262 0x7a002c01700f6 0x142998201188e 0x22946174005802e) (w 0x1c7c3e187a30406 0x6941fd872d0e8e 0x1844307868b033e 0x17c42bc81cd0fba)) (q (w 0x5e0088007002a 0x5c7568ae70ff5 0x17c414684630af2 0x311200bc011000e) (w 0x1f5c0ff80230076 0x67c11f85e912a6 0xd241a6802d0c36 0x1f7c6d780eb0856))))) (q (q (q (q (w 0x200c3b187270f76 0x1e5c34488071002 0x114428832d09c2 0x5c2f8828d002a) (w 0x23ec491805711b2 0x4003894d127a 0xf9a00ec0090022 0x114428801f89c2)) (q (w 0x15c00e809b0be2 0x44003893d000a 0x1dcc01e40058012 0x1d941018c9f185e) (w 0x1e9c3b1872714a6 0x2c28a850d0f62 0x5ec42a835b1066 0x17044aa81cd009a))) (q (q (w 0x5ac14689411296 0x24d402980030122 0x4c0008007091a 0x14446e400b8012) (w 0x1402980910016 0x2152005c001000e 0x2440b58183003e 0x25c02980330be2)) (q (w 0x400880071282 0x6c002800b0012 0x6e0318f8a8017 0x14c01c800d1091) (w 0x24e4494891b09a6 0x2fc005800500ae 0x4400380090592 0xb2405f8016801b)))) (q (q (q (w 0x13c06184d3001e 0x44006800b00ae 0x7602980ae801f 0x2b1c425882b02ee) (w 0x9400a85f10072 0x3c49582bf00b6 0xc16480bf001a 0x1400580570d02)) (q (w 0x360098011000e 0x14468801b1281 0x207a007c0010012 0x242698af1158e) (w 0x1ec01440138022 0x170400e817b0026 0x1a0402780c3001e 0x34002800b00ae))) (q (q (w 0x252a007c011000e 0x1400188d300f6 0x36006800f0002 0x2502007c00b009d) (w 0x240068005005e 0x17843ee40098002 0xb2405f800f002e 0xa342bc85c1039a)) (q (w 0x2400580570be2 0x252a003c0070022 0x140018007005e 0x12000c001001a) (w 0x800d0032 0x0 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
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
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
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
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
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
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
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
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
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
  intro h12 h28 h32 h44 h56 h58 h59 h60 h64 h74 h76 h79 h100 h108 h120 h122 h123
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2753178 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3876,(R u1 Z3 1),(R u1 Z3 1)⟩,(R Z1013 u28 28),(R u37 Z1907 37),Z2797⟩,⟨⟨Z264,Z4007,Z264,Z264⟩,(R u56 Z1189 56),(R (R (R Z2141 u10 10) u44 44) u58 58),Z3158⟩,⟨⟨(R u76 Z548 76),Z4100,(R u76 Z548 76),(R u76 Z548 76)⟩,(R u21 Z1462 21),Z2371,Z3424⟩,⟨(R u76 Z814 76),(R u37 (R u1 Z1677 1) 37),Z2541,Z3670⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3904,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1065 85),(R u101 Z1941 101),Z2851⟩,⟨⟨Z376,Z4027,Z376,Z376⟩,(R u57 Z1239 57),(R (R Z2217 u108 108) u123 123),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R (R Z642 u5 5) u15 15),Z4128,(R (R Z642 u5 5) u15 15),(R (R Z642 u5 5) u15 15)⟩,Z1510,Z2394,Z3510⟩,⟨Z897,(R u100 Z1753 100),(R Z2615 u59 59),Z3747⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3948,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1103 85),(R u101 Z1998 101),(R u57 Z2926 57)⟩,⟨⟨(R u65 Z447 65),(R Z4047 u60 60),(R u65 Z447 65),(R u65 Z447 65)⟩,(R (R Z1313 u10 10) u58 58),Z2325,Z3293⟩,⟨⟨(R u74 Z702 74),Z4147,(R u74 Z702 74),(R u74 Z702 74)⟩,(R Z1547 u96 96),(R u79 Z2424 79),Z3569⟩,⟨Z933,(R u100 Z1801 100),Z2651,Z3784⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3986,(R u100 Z174 100),(R u100 Z174 100)⟩,(R u21 Z1142 21),Z2064,(R (R Z3104 u108 108) u122 122)⟩,⟨⟨(R u74 Z503 74),Z4082,(R u74 Z503 74),(R u74 Z503 74)⟩,(R Z1391 u123 123),Z2348,Z3331⟩,⟨(R u79 Z772 79),Z1597,Z2464,Z3618⟩,⟨Z970,(R u37 Z1875 37),(R u37 (R u21 Z2716 21) 37),Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3880,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1025,(R u37 Z1911 37),(R Z2803 u120 120)⟩,⟨⟨Z287,Z4013,Z287,Z287⟩,(R u56 (R u32 Z1197 32) 56),(R u74 Z2161 74),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u79 Z556 79),Z4115,(R u79 Z556 79),(R u79 Z556 79)⟩,(R u85 Z1481 85),Z2376,Z3447⟩,⟨Z830,(R u101 (R u65 Z1703 65) 101),(R Z2562 u58 58),Z3712⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3910,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1073 85),(R u37 Z1960 37),(R Z2856 u120 120)⟩,⟨⟨Z399,Z4032,Z399,Z399⟩,(R u57 Z1251 57),(R Z2222 u123 123),Z3240⟩,⟨⟨(R u79 Z648 79),Z4133,(R u79 Z648 79),(R u79 Z648 79)⟩,(R u32 Z1514 32),(R Z2408 u15 15),Z3517⟩,⟨Z903,Z1758,(R Z2620 u59 59),Z3759⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3953,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1107 85),(R u56 Z2019 56),(R u121 Z2939 121)⟩,⟨⟨(R u76 (R u74 Z488 74) 76),Z4052,(R u76 (R u74 Z488 74) 76),(R u76 (R u74 Z488 74) 76)⟩,Z1341,Z2333,(R (R Z3314 u96 96) u120 120)⟩,⟨⟨(R u74 Z709 74),Z4152,(R u74 Z709 74),(R u74 Z709 74)⟩,(R u32 Z1554 32),(R u79 Z2428 79),Z3575⟩,⟨Z943,Z1817,Z2675,Z3791⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3992,(R u76 Z178 76),(R u76 Z178 76)⟩,(R u85 Z1158 85),(R u57 Z2076 57),(R u57 Z3112 57)⟩,⟨⟨Z528,Z4086,Z528,Z528⟩,(R u76 Z1423 76),Z2355,Z3341⟩,⟨(R u79 Z776 79),(R u32 Z1608 32),Z2475,Z3635⟩,⟨Z981,(R u37 (R Z1888 u5 5) 37),(R u101 (R u85 Z2742 85) 101),Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3884,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1040,(R u101 Z1932 101),(R u56 Z2813 56)⟩,⟨⟨(R Z298 u69 69),Z4017,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u56 (R u32 Z1202 32) 56),Z2188,(R Z3205 u122 122)⟩,⟨⟨(R u76 (R u74 Z594 74) 76),Z4119,(R u76 (R u74 Z594 74) 76),(R u76 (R u74 Z594 74) 76)⟩,(R u85 Z1490 85),Z2380,Z3458⟩,⟨(R u21 (R u1 Z849 1) 21),Z1730,(R Z2588 u122 122),Z3718⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3916,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,(R u21 Z1078 21),(R u37 Z1972 37),(R (R u56 Z2880 56) u64 64)⟩,⟨⟨Z404,Z4037,Z404,Z404⟩,(R u121 Z1277 121),(R u37 Z2296 37),Z3247⟩,⟨⟨Z671,(R Z4138 u60 60),Z671,Z671⟩,Z1519,Z2413,Z3524⟩,⟨Z923,Z1785,Z2639,Z3764⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3958 u60 60),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1111 85),(R u100 Z2042 100),(R u121 Z2943 121)⟩,⟨⟨(R u74 Z495 74),Z4057,(R u74 Z495 74),(R u74 Z495 74)⟩,(R (R Z1365 u28 28) u59 59),Z2340,Z3318⟩,⟨⟨(R u79 Z751 79),Z4158,(R u79 Z751 79),(R u79 Z751 79)⟩,(R u32 Z1562 32),Z2439,Z3593⟩,⟨Z954,(R u100 Z1857 100),Z2682,Z3816⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3998,(R u100 Z183 100),(R u100 Z183 100)⟩,(R u85 Z1168 85),(R u121 Z2100 121),Z3129⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4090,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,(R u76 Z1430 76),Z2361,Z3359⟩,⟨(R u32 Z793 32),(R (R u32 (R Z1628 u28 28) 32) u64 64),(R Z2484 u108 108),Z3645⟩,⟨Z985,(R u101 Z1894 101),(R u56 Z2764 56),Z3866⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3898,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1060 85),(R u101 Z1937 101),Z2824⟩,⟨⟨(R u79 Z335 79),Z4023,(R u79 Z335 79),(R u79 Z335 79)⟩,(R (R Z1232 u96 96) u120 120),(R (R Z2195 u44 44) u59 59),(R Z3210 u122 122)⟩,⟨⟨(R u76 (R u74 Z605 74) 76),Z4124,(R u76 (R u74 Z605 74) 76),(R u76 (R u74 Z605 74) 76)⟩,(R u32 Z1501 32),Z2385,Z3501⟩,⟨(R u85 (R u65 Z875 65) 85),(R u100 Z1749 100),(R Z2593 u122 122),Z3724⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3943,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1083 21),(R u101 Z1988 101),(R (R u56 Z2885 56) u64 64)⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z4042,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,Z1293,(R u101 Z2311 101),(R Z3260 u123 123)⟩,⟨⟨(R Z694 u10 10),Z4142,(R Z694 u10 10),(R Z694 u10 10)⟩,Z1536,(R u79 Z2417 79),Z3563⟩,⟨Z928,(R u100 Z1797 100),(R Z2645 u123 123),Z3776⟩⟩,⟨⟨⟨Z147,Z3982,Z147,Z147⟩,(R u21 Z1130 21),(R u100 Z2050 100),(R (R (R Z3099 u108 108) u122 122) u123 123)⟩,⟨⟨(R u76 (R u74 Z499 74) 76),(R Z4062 u60 60),(R u76 (R u74 Z499 74) 76),(R u76 (R u74 Z499 74) 76)⟩,Z1381,Z2344,Z3325⟩,⟨⟨(R u79 Z763 79),(R Z4165 u60 60),(R u79 Z763 79),(R u79 Z763 79)⟩,(R u79 Z1591 79),(R (R Z2458 u44 44) u64 64),Z3614⟩,⟨Z962,(R (R u100 Z1868 100) u108 108),(R u100 Z2689 100),Z3826⟩⟩,⟨⟨⟨(R u100 (R u76 Z187 76) 100),Z4002,(R u100 (R u76 Z187 76) 100),(R u100 (R u76 Z187 76) 100)⟩,Z1180,Z2112,(R u121 Z3143 121)⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4094,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,(R u76 Z1440 76),Z2367,Z3395⟩,⟨(R u79 Z807 79),(R (R u32 (R Z1632 u28 28) 32) u64 64),(R u57 Z2490 57),Z3663⟩,⟨Z993,(R u101 Z1901 101),(R u56 Z2768 56),Z3872⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3877,(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z1014 u28 28),(R u37 Z1908 37),Z2798⟩,⟨⟨(R Z269 u5 5),Z4008,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u56 (R u32 Z1191 32) 56),(R (R Z2142 u10 10) u58 58),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u79 Z551 79),Z4101,(R u79 Z551 79),(R u79 Z551 79)⟩,(R u21 Z1467 21),Z2372,Z3428⟩,⟨(R u76 Z816 76),(R u37 (R u1 Z1678 1) 37),Z2547,Z3707⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3907,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u85 Z1066 85),Z1957,Z2852⟩,⟨⟨Z379,Z4028,Z379,Z379⟩,(R u57 Z1242 57),(R (R Z2219 u108 108) u123 123),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R (R Z644 u5 5) u15 15),(R Z4130 u60 60),(R (R Z644 u5 5) u15 15),(R (R Z644 u5 5) u15 15)⟩,(R u32 Z1511 32),Z2399,Z3512⟩,⟨Z898,(R u100 Z1754 100),(R Z2616 u59 59),Z3752⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3950,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1104 85),(R u101 Z2000 101),(R u57 Z2927 57)⟩,⟨⟨(R u65 Z449 65),Z4048,(R u65 Z449 65),(R u65 Z449 65)⟩,(R (R (R Z1314 u10 10) u28 28) u58 58),Z2329,Z3296⟩,⟨⟨(R u74 Z703 74),Z4148,(R u74 Z703 74),(R u74 Z703 74)⟩,(R Z1548 u96 96),Z2425,Z3570⟩,⟨Z934,Z1808,(R u56 Z2654 56),Z3786⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3989,(R u76 Z175 76),(R u76 Z175 76)⟩,(R u21 Z1144 21),(R u57 Z2067 57),Z3105⟩,⟨⟨(R u74 Z504 74),Z4083,(R u74 Z504 74),(R u74 Z504 74)⟩,(R Z1392 u123 123),Z2349,Z3333⟩,⟨(R u79 Z773 79),(R u79 Z1598 79),Z2469,Z3619⟩,⟨Z971,(R u37 Z1878 37),(R u37 (R u21 Z2719 21) 37),Z3831⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3881,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1037,(R u37 Z1912 37),Z2806⟩,⟨⟨Z288,Z4014,Z288,Z288⟩,(R u32 Z1199 32),(R (R Z2164 u108 108) u122 122),Z3187⟩,⟨⟨(R u79 Z557 79),Z4116,(R u79 Z557 79),(R u79 Z557 79)⟩,(R u85 Z1482 85),Z2377,Z3452⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 (R u65 Z1704 65) 101),(R Z2563 u58 58),Z3713⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3911,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u37 Z1961 37),(R u56 Z2862 56)⟩,⟨⟨Z400,Z4033,Z400,Z400⟩,(R u121 Z1265 121),Z2276,Z3241⟩,⟨⟨Z651,Z4134,Z651,Z651⟩,(R u32 Z1515 32),Z2409,Z3519⟩,⟨Z906,Z1763,Z2626,Z3761⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3954,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1108 85),(R u56 Z2025 56),(R u121 Z2940 121)⟩,⟨⟨(R u76 (R u74 Z489 74) 76),Z4054,(R u76 (R u74 Z489 74) 76),(R u76 (R u74 Z489 74) 76)⟩,Z1358,Z2335,(R (R Z3315 u96 96) u120 120)⟩,⟨⟨(R u74 Z715 74),Z4153,(R u74 Z715 74),(R u74 Z715 74)⟩,(R u32 Z1557 32),Z2429,Z3577⟩,⟨Z944,(R u100 Z1845 100),(R u100 Z2676 100),Z3792⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3995,(R u100 Z180 100),(R u100 Z180 100)⟩,(R u85 Z1159 85),(R u57 Z2080 57),(R u57 Z3117 57)⟩,⟨⟨Z532,Z4087,Z532,Z532⟩,Z1424,Z2356,Z3351⟩,⟨Z777,(R u32 Z1609 32),Z2481,Z3637⟩,⟨Z982,(R u101 Z1889 101),(R u101 (R u85 Z2745 85) 101),Z3841⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3885,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1041,(R u101 Z1933 101),(R u56 Z2814 56)⟩,⟨⟨Z300,Z4018,Z300,Z300⟩,Z1214,(R (R Z2191 u44 44) u59 59),(R Z3206 u122 122)⟩,⟨⟨(R u76 Z597 76),(R Z4121 u60 60),(R u76 Z597 76),(R u76 Z597 76)⟩,(R u85 Z1493 85),Z2381,Z3488⟩,⟨(R u85 (R u65 Z862 65) 85),Z1732,(R Z2589 u122 122),Z3719⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3917,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,(R u21 Z1079 21),(R u101 Z1985 101),(R (R u56 Z2881 56) u64 64)⟩,⟨⟨Z405,Z4039,Z405,Z405⟩,(R u121 Z1280 121),Z2299,Z3257⟩,⟨⟨Z675,Z4139,Z675,Z675⟩,Z1520,Z2414,Z3525⟩,⟨Z924,(R Z1787 u36 36),(R Z2641 u123 123),Z3767⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3959,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1112 85),(R u100 Z2044 100),(R u121 Z2944 121)⟩,⟨⟨(R u76 (R u74 Z496 74) 76),Z4058,(R u76 (R u74 Z496 74) 76),(R u76 (R u74 Z496 74) 76)⟩,(R (R Z1366 u28 28) u59 59),Z2341,Z3319⟩,⟨⟨(R u79 Z753 79),Z4159,(R u79 Z753 79),(R u79 Z753 79)⟩,Z1566,Z2444,Z3602⟩,⟨Z956,(R (R u100 Z1865 100) u108 108),(R u100 Z2683 100),Z3817⟩⟩,⟨⟨⟨(R u76 Z184 76),Z3999,(R u76 Z184 76),(R u76 Z184 76)⟩,(R u85 Z1169 85),(R u121 Z2102 121),(R u121 Z3132 121)⟩,⟨⟨(R u76 Z541 76),Z4091,(R u76 Z541 76),(R u76 Z541 76)⟩,(R u76 Z1434 76),Z2362,Z3372⟩,⟨(R u32 Z797 32),(R (R u32 (R Z1629 u28 28) 32) u64 64),(R Z2486 u108 108),Z3649⟩,⟨Z988,(R u101 Z1895 101),(R u56 Z2765 56),Z3868⟩⟩⟩,⟨⟨⟨⟨Z35,Z3900,Z35,Z35⟩,(R u85 Z1061 85),(R u101 Z1938 101),Z2832⟩,⟨⟨(R u79 Z343 79),Z4024,(R u79 Z343 79),(R u79 Z343 79)⟩,(R (R Z1233 u96 96) u120 120),(R Z2196 u59 59),Z3211⟩,⟨⟨(R (R u76 Z616 76) u108 108),Z4125,(R (R u76 Z616 76) u108 108),(R (R u76 Z616 76) u108 108)⟩,(R u32 Z1503 32),Z2387,Z3505⟩,⟨Z883,(R u100 Z1750 100),Z2594,Z3735⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3944,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1085 21),(R u101 Z1995 101),(R u57 Z2923 57)⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z4043,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,(R (R Z1310 u28 28) u58 58),(R u101 Z2317 101),(R Z3262 u123 123)⟩,⟨⟨Z695,Z4143,Z695,Z695⟩,Z1544,(R u79 Z2418 79),Z3564⟩,⟨Z929,(R u100 Z1798 100),(R Z2646 u123 123),Z3778⟩⟩,⟨⟨⟨Z153,Z3983,Z153,Z153⟩,(R u21 Z1131 21),Z2052,(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R u76 (R u74 Z500 74) 76),Z4063,(R u76 (R u74 Z500 74) 76),(R u76 (R u74 Z500 74) 76)⟩,Z1384,Z2345,Z3326⟩,⟨⟨(R u79 Z764 79),(R Z4166 u60 60),(R u79 Z764 79),(R u79 Z764 79)⟩,Z1592,(R Z2459 u64 64),Z3615⟩,⟨Z967,(R (R u100 Z1869 100) u108 108),(R u100 Z2693 100),Z3827⟩⟩,⟨⟨⟨Z247,Z4003,Z247,Z247⟩,Z1182,Z2117,(R u121 Z3144 121)⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z4097 u60 60),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,(R Z1442 u96 96),Z2368,Z3403⟩,⟨(R u79 (R u76 Z808 76) 79),Z1659,Z2511,Z3665⟩,⟨Z995,(R u101 (R Z1904 u69 69) 101),Z2770,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3878,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1015 u28 28),(R u37 Z1909 37),Z2799⟩,⟨⟨(R Z270 u5 5),(R Z4011 u60 60),(R Z270 u5 5),(R Z270 u5 5)⟩,(R u32 Z1193 32),(R (R (R Z2143 u10 10) u44 44) u58 58),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z554,Z4102,Z554,Z554⟩,Z1470,Z2374,Z3441⟩,⟨Z818,(R u101 (R u65 Z1692 65) 101),Z2551,Z3708⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3908,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1068 85),Z1958,(R Z2853 u120 120)⟩,⟨⟨Z392,Z4029,Z392,Z392⟩,(R u57 Z1245 57),(R (R Z2220 u108 108) u123 123),(R Z3237 u59 59)⟩,⟨⟨(R u79 Z645 79),Z4131,(R u79 Z645 79),(R u79 Z645 79)⟩,(R u32 Z1512 32),(R Z2404 u15 15),Z3514⟩,⟨Z899,Z1755,(R Z2618 u59 59),Z3756⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3951,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1105 85),Z2009,(R u57 Z2928 57)⟩,⟨⟨(R u65 Z450 65),Z4049,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u74 Z1317 74),Z2330,Z3302⟩,⟨⟨(R u74 Z704 74),Z4149,(R u74 Z704 74),(R u74 Z704 74)⟩,(R Z1550 u96 96),(R u79 Z2426 79),Z3572⟩,⟨Z936,Z1809,(R u56 Z2660 56),Z3787⟩⟩,⟨⟨⟨(R u100 (R u76 Z176 76) 100),Z3990,(R u100 (R u76 Z176 76) 100),(R u100 (R u76 Z176 76) 100)⟩,(R u85 Z1156 85),(R u57 Z2070 57),(R u57 Z3106 57)⟩,⟨⟨(R u74 Z510 74),Z4084,(R u74 Z510 74),(R u74 Z510 74)⟩,(R Z1393 u123 123),Z2352,Z3337⟩,⟨(R u79 Z774 79),(R u79 Z1599 79),Z2470,Z3620⟩,⟨Z972,(R u37 Z1879 37),(R u37 (R u21 Z2720 21) 37),Z3832⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3882,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1038,(R u37 Z1913 37),(R u56 Z2811 56)⟩,⟨⟨Z293,Z4015,Z293,Z293⟩,(R u56 (R u32 Z1200 32) 56),Z2170,Z3198⟩,⟨⟨Z558,Z4117,Z558,Z558⟩,(R u85 Z1487 85),Z2378,Z3454⟩,⟨(R u21 (R u1 Z842 1) 21),Z1712,(R Z2565 u58 58),Z3715⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3913,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,Z1076,(R u37 Z1969 37),(R u56 Z2863 56)⟩,⟨⟨Z401,Z4034,Z401,Z401⟩,(R u121 Z1268 121),(R u37 Z2278 37),Z3245⟩,⟨⟨(R u79 Z657 79),Z4135,(R u79 Z657 79),(R u79 Z657 79)⟩,(R u32 Z1516 32),Z2411,Z3521⟩,⟨Z920,Z1765,Z2630,Z3762⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3955,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1109 85),Z2026,(R u121 Z2941 121)⟩,⟨⟨(R u74 Z491 74),Z4055,(R u74 Z491 74),(R u74 Z491 74)⟩,(R (R Z1363 u28 28) u59 59),Z2336,(R (R Z3316 u96 96) u120 120)⟩,⟨⟨Z717,(R Z4156 u60 60),Z717,Z717⟩,(R u32 Z1558 32),Z2435,Z3578⟩,⟨Z945,(R u100 Z1848 100),Z2677,Z3794⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3996,(R u76 Z181 76),(R u76 Z181 76)⟩,(R u85 Z1166 85),(R u121 Z2093 121),(R u57 Z3118 57)⟩,⟨⟨(R (R Z533 u12 12) u15 15),Z4088,(R (R Z533 u12 12) u15 15),(R (R Z533 u12 12) u15 15)⟩,(R u76 Z1428 76),Z2358,Z3352⟩,⟨(R u32 Z791 32),(R u32 Z1620 32),(R Z2482 u108 108),Z3639⟩,⟨Z983,(R u101 Z1890 101),(R u101 (R u85 Z2746 85) 101),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3886,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 Z1044 21),(R u101 Z1934 101),(R u56 Z2815 56)⟩,⟨⟨(R u79 Z331 79),Z4020,(R u79 Z331 79),(R u79 Z331 79)⟩,Z1220,(R (R Z2193 u44 44) u59 59),(R Z3207 u122 122)⟩,⟨⟨(R u76 Z599 76),Z4122,(R u76 Z599 76),(R u76 Z599 76)⟩,Z1496,Z2382,Z3491⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z1734 u36 36),(R Z2591 u122 122),Z3721⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3941,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1080 21),(R u101 Z1986 101),(R (R u56 Z2883 56) u64 64)⟩,⟨⟨Z406,Z4040,Z406,Z406⟩,Z1282,(R u101 Z2304 101),(R Z3258 u123 123)⟩,⟨⟨Z686,Z4140,Z686,Z686⟩,Z1525,(R u79 Z2415 79),Z3531⟩,⟨Z925,(R Z1788 u36 36),(R Z2642 u123 123),Z3774⟩⟩,⟨⟨⟨Z139,Z3960,Z139,Z139⟩,Z1128,Z2046,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨(R u76 (R u74 Z497 74) 76),Z4059,(R u76 (R u74 Z497 74) 76),(R u76 (R u74 Z497 74) 76)⟩,(R Z1367 u59 59),Z2342,Z3321⟩,⟨⟨(R u79 Z756 79),Z4160,(R u79 Z756 79),(R u79 Z756 79)⟩,Z1571,Z2450,Z3608⟩,⟨Z957,(R (R u100 Z1866 100) u108 108),(R u100 Z2687 100),Z3823⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),Z4000,(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,(R u85 Z1170 85),(R u121 Z2106 121),(R u121 Z3137 121)⟩,⟨⟨(R u76 Z542 76),Z4092,(R u76 Z542 76),(R u76 Z542 76)⟩,Z1435,Z2365,Z3378⟩,⟨(R u79 (R u76 Z804 76) 79),(R (R u32 Z1630 32) u64 64),(R Z2487 u108 108),Z3651⟩,⟨Z989,(R u101 Z1896 101),(R u56 Z2766 56),Z3870⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3901,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u85 Z1062 85),(R u101 Z1939 101),Z2849⟩,⟨⟨(R u79 Z344 79),Z4025,(R u79 Z344 79),(R u79 Z344 79)⟩,(R (R Z1234 u96 96) u120 120),Z2211,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z618,Z4126,Z618,Z618⟩,(R u32 Z1504 32),Z2388,Z3508⟩,⟨Z894,(R u100 Z1751 100),Z2604,Z3743⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3945,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1086 21),(R u101 Z1996 101),(R u57 Z2924 57)⟩,⟨⟨(R u74 (R u65 Z440 65) 74),Z4044,(R u74 (R u65 Z440 65) 74),(R u74 (R u65 Z440 65) 74)⟩,(R (R (R Z1311 u10 10) u28 28) u58 58),(R u101 Z2320 101),(R Z3263 u123 123)⟩,⟨⟨(R Z696 u10 10),(R Z4145 u60 60),(R Z696 u10 10),(R Z696 u10 10)⟩,Z1545,Z2420,Z3566⟩,⟨Z930,(R u100 Z1799 100),Z2647,Z3780⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3984,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,(R u21 Z1133 21),(R u100 Z2055 100),(R (R (R Z3101 u108 108) u122 122) u123 123)⟩,⟨⟨(R u76 (R u74 Z501 74) 76),Z4064,(R u76 (R u74 Z501 74) 76),(R u76 (R u74 Z501 74) 76)⟩,(R Z1389 u123 123),Z2346,Z3327⟩,⟨⟨(R u79 Z765 79),Z4167,(R u79 Z765 79),(R u79 Z765 79)⟩,(R u79 Z1595 79),(R (R Z2460 u44 44) u64 64),Z3616⟩,⟨Z968,(R (R u100 Z1870 100) u108 108),Z2700,Z3828⟩⟩,⟨⟨⟨Z258,Z4004,Z258,Z258⟩,(R u32 Z1187 32),(R (R Z2138 u44 44) u58 58),(R u121 Z3150 121)⟩,⟨⟨(R u76 Z546 76),(R Z4098 u60 60),(R u76 Z546 76),(R u76 Z546 76)⟩,(R u21 Z1456 21),Z2369,Z3408⟩,⟨(R u79 (R u76 Z810 76) 79),(R u37 (R u1 Z1666 1) 37),(R u121 Z2516 121),Z3666⟩,⟨(R Z1010 u28 28),Z1905,Z2778,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3879,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1020,(R u37 Z1910 37),(R Z2802 u120 120)⟩,⟨⟨Z284,(R Z4012 u60 60),Z284,Z284⟩,Z1194,(R u74 Z2150 74),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R u79 Z555 79),Z4114,(R u79 Z555 79),(R u79 Z555 79)⟩,(R u85 Z1475 85),Z2375,Z3446⟩,⟨(R u76 Z821 76),(R u101 (R u65 Z1698 65) 101),Z2557,Z3710⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3909,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,(R u85 Z1069 85),(R u37 Z1959 37),(R Z2855 u120 120)⟩,⟨⟨Z395,(R Z4031 u60 60),Z395,Z395⟩,(R u57 Z1248 57),(R (R Z2221 u108 108) u123 123),Z3239⟩,⟨⟨(R u79 Z647 79),Z4132,(R u79 Z647 79),(R u79 Z647 79)⟩,(R u32 Z1513 32),(R Z2406 u15 15),Z3515⟩,⟨Z901,Z1757,(R Z2619 u59 59),Z3758⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3952,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1106 85),Z2011,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R u76 (R u74 Z486 74) 76),Z4051,(R u76 (R u74 Z486 74) 76),(R u76 (R u74 Z486 74) 76)⟩,(R Z1336 u122 122),Z2332,(R (R Z3312 u96 96) u120 120)⟩,⟨⟨(R u74 Z708 74),(R Z4151 u60 60),(R u74 Z708 74),(R u74 Z708 74)⟩,Z1553,(R u79 Z2427 79),Z3574⟩,⟨Z941,Z1811,(R (R Z2671 u36 36) u60 60),Z3789⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3991,(R u100 Z177 100),(R u100 Z177 100)⟩,(R u85 Z1157 85),(R u57 Z2074 57),(R u57 Z3111 57)⟩,⟨⟨Z512,Z4085,Z512,Z512⟩,Z1422,Z2353,Z3339⟩,⟨(R u79 Z775 79),(R Z1601 u96 96),Z2471,Z3632⟩,⟨Z980,(R u37 Z1882 37),(R u101 (R u85 Z2736 85) 101),Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3883,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1039,(R u37 Z1915 37),(R u56 Z2812 56)⟩,⟨⟨(R Z296 u69 69),Z4016,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u56 Z1201 56),Z2185,Z3199⟩,⟨⟨(R u76 (R u74 Z593 74) 76),Z4118,(R u76 (R u74 Z593 74) 76),(R u76 (R u74 Z593 74) 76)⟩,(R u85 Z1488 85),Z2379,Z3456⟩,⟨(R u21 (R u1 Z847 1) 21),Z1729,(R Z2567 u58 58),Z3716⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3915 u60 60),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1077 21),(R u37 Z1970 37),(R u56 Z2875 56)⟩,⟨⟨Z402,Z4036,Z402,Z402⟩,(R u121 Z1274 121),(R u37 Z2284 37),Z3246⟩,⟨⟨(R Z669 u69 69),Z4136,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1517,(R u79 Z2412 79),Z3522⟩,⟨Z922,Z1782,Z2636,Z3763⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3956,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1110 85),(R u56 Z2031 56),(R u121 Z2942 121)⟩,⟨⟨(R u74 Z492 74),Z4056,(R u74 Z492 74),(R u74 Z492 74)⟩,(R (R Z1364 u28 28) u59 59),Z2339,Z3317⟩,⟨⟨Z721,(R Z4157 u60 60),Z721,Z721⟩,(R u32 Z1560 32),Z2437,Z3579⟩,⟨Z946,(R u100 Z1851 100),(R u100 Z2681 100),Z3810⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),Z3997,(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,(R u85 Z1167 85),(R u121 Z2096 121),(R u57 Z3124 57)⟩,⟨⟨(R (R Z534 u12 12) u15 15),Z4089,(R (R Z534 u12 12) u15 15),(R (R Z534 u12 12) u15 15)⟩,Z1429,Z2359,Z3357⟩,⟨Z792,(R u32 (R Z1627 u28 28) 32),(R Z2483 u108 108),Z3644⟩,⟨Z984,(R u101 Z1891 101),Z2753,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3896,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1936 101),Z2823⟩,⟨⟨(R u79 Z334 79),Z4021,(R u79 Z334 79),(R u79 Z334 79)⟩,(R (R Z1230 u96 96) u120 120),(R (R Z2194 u44 44) u59 59),(R Z3209 u122 122)⟩,⟨⟨(R u76 (R u74 Z603 74) 76),Z4123,(R u76 (R u74 Z603 74) 76),(R u76 (R u74 Z603 74) 76)⟩,Z1500,Z2383,Z3500⟩,⟨(R u85 (R u65 Z873 65) 85),(R Z1735 u36 36),(R Z2592 u122 122),Z3722⟩⟩,⟨⟨⟨Z88,Z3942,Z88,Z88⟩,(R u21 Z1081 21),(R u101 Z1987 101),(R (R u56 Z2884 56) u64 64)⟩,⟨⟨(R Z429 u10 10),Z4041,(R Z429 u10 10),(R Z429 u10 10)⟩,Z1288,(R u101 Z2310 101),(R Z3259 u123 123)⟩,⟨⟨Z687,Z4141,Z687,Z687⟩,Z1533,Z2416,Z3534⟩,⟨Z927,(R u100 Z1796 100),(R Z2644 u123 123),Z3775⟩⟩,⟨⟨⟨Z141,Z3981,Z141,Z141⟩,Z1129,(R u100 Z2048 100),Z3096⟩,⟨⟨(R u76 (R u74 Z498 74) 76),Z4060,(R u76 (R u74 Z498 74) 76),(R u76 (R u74 Z498 74) 76)⟩,Z1369,Z2343,Z3322⟩,⟨⟨(R u79 Z760 79),Z4161,(R u79 Z760 79),(R u79 Z760 79)⟩,(R Z1579 u15 15),(R (R Z2456 u44 44) u64 64),Z3613⟩,⟨Z959,(R u100 Z1867 100),Z2688,Z3825⟩⟩,⟨⟨⟨(R u100 Z186 100),Z4001,(R u100 Z186 100),(R u100 Z186 100)⟩,(R u85 Z1171 85),(R u121 Z2109 121),(R u121 Z3138 121)⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4093,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,(R u76 Z1436 76),Z2366,Z3393⟩,⟨(R u79 Z805 79),(R (R u32 (R Z1631 u28 28) 32) u64 64),Z2488,Z3661⟩,⟨Z990,(R u101 Z1898 101),(R u56 Z2767 56),Z3871⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3902,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1064 85),(R u101 Z1940 101),Z2850⟩,⟨⟨(R Z349 u69 69),Z4026,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1235,Z2214,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R (R Z639 u5 5) u15 15),Z4127,(R (R Z639 u5 5) u15 15),(R (R Z639 u5 5) u15 15)⟩,Z1507,Z2390,Z3509⟩,⟨Z896,(R u100 Z1752 100),Z2613,Z3746⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3947,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1102,(R u101 Z1997 101),(R u57 Z2925 57)⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z4045,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,(R (R (R Z1312 u10 10) u28 28) u58 58),(R u101 Z2322 101),Z3291⟩,⟨⟨(R Z697 u10 10),Z4146,(R Z697 u10 10),(R Z697 u10 10)⟩,Z1546,(R u79 Z2421 79),Z3568⟩,⟨Z932,(R u100 Z1800 100),(R u56 Z2648 56),Z3783⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3985,(R u76 Z172 76),(R u76 Z172 76)⟩,(R u21 Z1140 21),(R Z2061 u120 120),(R (R (R Z3102 u108 108) u122 122) u123 123)⟩,⟨⟨(R u74 Z502 74),Z4081,(R u74 Z502 74),(R u74 Z502 74)⟩,(R Z1390 u123 123),Z2347,Z3328⟩,⟨(R u79 Z771 79),(R u79 Z1596 79),(R (R Z2461 u44 44) u64 64),Z3617⟩,⟨Z969,(R u37 Z1873 37),(R u37 (R u21 Z2710 21) 37),Z3829⟩⟩,⟨⟨⟨Z261,Z4006,Z261,Z261⟩,Z1188,(R (R (R Z2140 u10 10) u44 44) u58 58),Z3155⟩,⟨⟨(R u76 Z547 76),Z4099,(R u76 Z547 76),(R u76 Z547 76)⟩,(R u21 Z1461 21),Z2370,Z3410⟩,⟨(R u79 Z812 79),(R u37 (R u1 Z1672 1) 37),Z2537,Z3668⟩,⟨(R Z1011 u28 28),(R u37 Z1906 37),Z2796,Z3875⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
