import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s2678281 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 12080472116) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 127004935774343) (lf 15906480325) (lf 1666398938913718322)) (node (lf 1171471) (lf 106114751783081) (lf 1540282755446358038) (lf 3375385)) (node (lf 7822122132367603810436) (lf 1548349) (lf 6510338127) (lf 3539285)) (node (lf 51131384569877) (lf 680003) (lf 1071984270166769830) (lf 105563317338136))) (node (node (node (lf 11074084997) (lf 123158187999296) (lf 11074084997) (lf 11074084997)) (lf 483375) (lf 14966972615) (lf 2056411)) (node (lf 7674638256168252850312) (lf 3691421747) (lf 123709622509721) (lf 3211559)) (node (lf 3691175943) (lf 12953559221) (lf 193520556802128) (lf 3490145)) (node (lf 88521223381137) (lf 954875284410613892) (lf 1080992019110461608) (lf 116558702215196))) (node (node (node (lf 10134560903) (lf 125358553464916) (lf 10134560903) (lf 10134560903)) (lf 12685025453) (lf 123709085556881) (lf 210014103650366)) (node (lf 29139004465171) (lf 1387137825643986964) (lf 9224371956933029675162) (lf 3359031)) (node (lf 1261021641035644936) (lf 4362592303) (lf 1876069) (lf 3309933)) (node (lf 1351843) (lf 5436399625) (lf 16175177901) (lf 14362632278))) (node (node (node (lf 92919001325703) (lf 16107962464) (lf 92919001325703) (lf 92919001325703)) (lf 4228243471) (lf 1744981) (lf 3252619)) (node (lf 99516071190675) (lf 105015642742935) (lf 15101305045) (lf 3408201)) (node (lf 972865490711134344) (lf 1441187619047702576) (lf 61029942616103) (lf 3473791)) (node (lf 125906229436549) (lf 1794243) (lf 132507192107185) (lf 14362673238)))) (node (node (node (node (lf 1597573) (lf 13087719478) (lf 1597573) (lf 1597573)) (lf 8486322024707295297670) (lf 5436465223) (lf 1859795)) (node (lf 96216999387271) (lf 106114751766697) (lf 122610110881991) (lf 3490073)) (node (lf 1237015) (lf 35738221977629) (lf 778327) (lf 3473751)) (node (lf 103914654638235) (lf 1859779) (lf 197919140266084) (lf 123155503644696))) (node (node (node (lf 11074183301) (lf 15772155968) (lf 11074183301) (lf 11074183301)) (lf 1532077) (lf 14966972559) (lf 17248919773)) (node (lf 82814444134824463330082835) (lf 12282405043) (lf 136903762026649) (lf 3195179)) (node (lf 100615582834835) (lf 103915996946589) (lf 141302345490593) (lf 3391845)) (node (lf 123705863938193) (lf 6912860231) (lf 909419) (lf 126454307012636))) (node (node (node (lf 11208351879) (lf 16107864148) (lf 11208351879) (lf 11208351879)) (lf 15906218149) (lf 1728595) (lf 17249018049)) (node (lf 29139004497941) (lf 103366241173668) (lf 51133398294557) (lf 3506487)) (node (lf 88520954929301) (lf 4228309039) (lf 13134568224772871192612) (lf 3342703)) (node (lf 1351717) (lf 7047094281) (lf 1957999) (lf 1335403))) (node (node (node (lf 92919001391241) (lf 16107995236) (lf 92919001391241) (lf 92919001391241)) (lf 12819243183) (lf 1531270608053633044) (lf 3350935)) (node (lf 117110136283283) (lf 104465886920854) (lf 14832804045) (lf 3162443)) (node (lf 6107144219) (lf 106115691323553) (lf 13208337187768711561254) (lf 11275468816)) (node (lf 1368103) (lf 7315529805) (lf 9445818464107210014928) (lf 1376363)))) (node (node (node (node (lf 1335443) (lf 125356540198966) (lf 1335443) (lf 1335443)) (lf 128104984289417) (lf 6375989319) (lf 140754200363224)) (node (lf 44531361898505) (lf 132504104607917) (lf 999917878962176150) (lf 3490077)) (node (lf 1677910023) (lf 106115557187765) (lf 122610177982670) (lf 3178845)) (node (lf 121506840682637) (lf 6778691653) (lf 136905372803303) (lf 16107372568))) (node (node (node (lf 1006706695) (lf 15033983072) (lf 1006706695) (lf 1006706695)) (lf 1053944579064430754) (lf 53331750412305) (lf 140754267504860)) (node (lf 10403111059) (lf 12282388627) (lf 1117015867454570648) (lf 3326251)) (node (lf 118209782161559) (lf 7084401006900703232156) (lf 9445746397716005191840) (lf 3359079)) (node (lf 123708011454617) (lf 56630687948871) (lf 1958123) (lf 1376291))) (node (node (node (lf 13356032135) (lf 126458199326806) (lf 13356032135) (lf 13356032135)) (lf 8707709976289488437388) (lf 6107619411) (lf 141303956250849)) (node (lf 46732801155093) (lf 103366241058964) (lf 51132995575837) (lf 3350935)) (node (lf 119307817394327) (lf 106115691372719) (lf 128108474179749) (lf 3449251)) (node (lf 99517413531813) (lf 1477237857751433224) (lf 13503516619794991923246) (lf 2031651))) (node (node (node (lf 42333143965709) (lf 16644882534) (lf 42333143965709) (lf 42333143965709)) (lf 16040452263) (lf 121510330671253) (lf 3547567)) (node (lf 99516071190661) (lf 12819341499) (lf 1826911) (lf 3293515)) (node (lf 120409073868947) (lf 141300197728417) (lf 128108608413863) (lf 126453501706256)) (node (lf 56628540137479) (lf 7315628109) (lf 9445818464106941382832) (lf 100067638165556)))) (node (node (node (node (lf 1409359877) (lf 16644489270) (lf 1409359877) (lf 1409359877)) (lf 1044928033423917192) (lf 14027448519) (lf 140754200363224)) (node (lf 6493974569610265067656) (lf 132504104607889) (lf 123709622509781) (lf 3440927)) (node (lf 47830433718279) (lf 12685107381) (lf 1585320401457348688) (lf 3318163)) (node (lf 1288081172219478030) (lf 55531042021381) (lf 132506789388457) (lf 98966515908636))) (node (node (node (lf 2617368583) (lf 2031683) (lf 2617368583) (lf 2617368583)) (lf 7315267629) (lf 132506252353743) (lf 140753327849660)) (node (lf 1220629) (lf 29140480991253) (lf 104576584825608357357961242) (lf 3375413)) (node (lf 963853893275631750) (lf 35738356211759) (lf 1859683) (lf 3506535)) (node (lf 1008911880453062808) (lf 127008023044231) (lf 1639370194860736556) (lf 12886237248))) (node (node (node (lf 1677795333) (lf 125359358771296) (lf 1677795333) (lf 1677795333)) (lf 3288719375) (lf 14295916691) (lf 3162371)) (node (lf 46732801122309) (lf 1396146124410372118) (lf 15101305051) (lf 3506497)) (node (lf 119307817394313) (lf 105015844192430) (lf 1044961022799544484) (lf 3359103)) (node (lf 125906229469349) (lf 1679555) (lf 131407143362735) (lf 12886278208))) (node (node (node (lf 112710479126669) (lf 2031851) (lf 112710479126669) (lf 112710479126669)) (lf 1450033) (lf 990909030104334484) (lf 3326223)) (node (lf 117108525670533) (lf 16845889723) (lf 53332690001999) (lf 3391829)) (node (lf 119859250946194) (lf 1153027620231053472) (lf 131407143297191) (lf 10939990040)) (node (lf 96218610196615) (lf 14832771277) (lf 1007667) (lf 117659824472116))))) (node (node (node (node (node (lf 1106053) (lf 16107601972) (lf 1106053) (lf 1106053)) (lf 127005875364007) (lf 13758931085) (lf 2056419)) (node (lf 1140973575) (lf 132503030849705) (lf 1540278906820018198) (lf 3408153)) (node (lf 7822230220957885309074) (lf 35738222026805) (lf 794719) (lf 3359063)) (node (lf 10478164998020038606868) (lf 1614019) (lf 1071983720075411622) (lf 13087473688))) (node (node (node (lf 13221568645) (lf 125357211287616) (lf 13221568645) (lf 13221568645)) (lf 10994736881380318609442) (lf 16040714439) (lf 2056379)) (node (lf 7674638256168252833928) (lf 3959857203) (lf 136903762043033) (lf 3227943)) (node (lf 5838659591) (lf 106115557073053) (lf 123710025212065) (lf 3514795)) (node (lf 106113677893785) (lf 1026932878448541828) (lf 1117020816129425576) (lf 117658213859356))) (node (node (node (lf 11208302727) (lf 126458065109076) (lf 11208302727) (lf 11208302727)) (lf 15906250925) (lf 132505178579089) (lf 1720442135247568958)) (node (lf 46731190509587) (lf 11363464594523139899412) (lf 1810525) (lf 3408183)) (node (lf 153933305790484) (lf 532543) (lf 13134568226422340206660) (lf 3211631)) (node (lf 1368227) (lf 7047012361) (lf 15906676941) (lf 15033720928))) (node (node (node (lf 84122371432581) (lf 16644833376) (lf 84122371432581) (lf 84122371432581)) (lf 7449600047) (lf 51132995510293) (lf 3260675)) (node (lf 117108257235091) (lf 104465887019174) (lf 123709890928797) (lf 3424585)) (node (lf 972865490711117960) (lf 175926223028272) (lf 61029808136231) (lf 3506559)) (node (lf 6641602578041397330052) (lf 1053962173398220994) (lf 132507057856721) (lf 15033761888)))) (node (node (node (node (lf 1204359) (lf 116560447045686) (lf 1204359) (lf 1204359)) (lf 97318121808009) (lf 6376005711) (lf 1859763)) (node (lf 113809185431687) (lf 97318390276241) (lf 119311441649815) (lf 3522841)) (node (lf 1677910035) (lf 35738221912093) (lf 123710025195735) (lf 3490135)) (node (lf 121506840682651) (lf 1613893) (lf 132506789404901) (lf 125354526933016))) (node (node (node (lf 13221666949) (lf 16107700288) (lf 13221666949) (lf 13221666949)) (lf 1433763) (lf 16040714383) (lf 17248919741)) (node (lf 10134659219) (lf 12550840499) (lf 136904298930329) (lf 3244331)) (node (lf 118207768879251) (lf 12685058221) (lf 123709890961569) (lf 3457381)) (node (lf 123708011454621) (lf 6912925767) (lf 876643) (lf 10469859356))) (node (node (node (lf 13355835527) (lf 16644735060) (lf 13355835527) (lf 13355835527)) (lf 12684992653) (lf 5839167571) (lf 17248952545)) (node (lf 46731190542357) (lf 103366241173652) (lf 53332555767885) (lf 3522871)) (node (lf 84122774184073) (lf 516151) (lf 13134568226422339960868) (lf 3482023)) (node (lf 55528894341157) (lf 1477237857751449668) (lf 7449927759) (lf 1925283))) (node (node (node (lf 684626317392527492) (lf 16644866148) (lf 684626317392527492) (lf 684626317392527492)) (lf 16040468655) (lf 1531274456545656852) (lf 3416479)) (node (lf 86321931657349) (lf 855784546461073558) (lf 14832803997) (lf 3195211)) (node (lf 10404369013426366930962) (lf 141300197744817) (lf 13208364209916567142438) (lf 13087408144)) (node (lf 30239724199943) (lf 6241755205) (lf 9445818464107210014896) (lf 1925288)))) (node (node (node (node (lf 1597587) (lf 126456051843126) (lf 1597587) (lf 1597587)) (lf 792726454291169416) (lf 7449731143) (lf 17181909224)) (node (lf 44533509398537) (lf 106114751733905) (lf 972895731106496662) (lf 3522845)) (node (lf 3691192343) (lf 106115557187741) (lf 1843297) (lf 3277149)) (node (lf 6936696433977169445004) (lf 5704818693) (lf 132506789404841) (lf 16644243480))) (node (node (node (lf 1543577607) (lf 15302418532) (lf 1543577607) (lf 1543577607)) (lf 3288703013) (lf 6510223437) (lf 140754267504828)) (node (lf 14161207443) (lf 12550824083) (lf 1117015867454554264) (lf 3178801)) (node (lf 118209782145171) (lf 1564735) (lf 9445746397716005126304) (lf 3408231)) (node (lf 123708011454609) (lf 56630687883271) (lf 1925347) (lf 1376419))) (node (node (node (lf 7305658333200028598407) (lf 15772336214) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1433647) (lf 5839151123) (lf 141303956250817)) (node (lf 29139004465157) (lf 1499191) (lf 12839366271999406604316) (lf 3375425)) (node (lf 119307280507017) (lf 105565935583414) (lf 130307497435301) (lf 3187075)) (node (lf 95119098552453) (lf 647245) (lf 132507192058063) (lf 2031779))) (node (node (node (lf 9887797121270329483268) (lf 1966187) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 12819226767) (lf 990910679573217476) (lf 3383707)) (node (lf 117108257235077) (lf 12685107355) (lf 53332690034775) (lf 3342667)) (node (lf 102265051635858) (lf 1153027620231151792) (lf 131407143526599) (lf 16107307024)) (node (lf 10846928735012479320070) (lf 7315496973) (lf 9445818463007429755056) (lf 105565196386356)))) (node (node (node (node (lf 4630585349) (lf 13087801408) (lf 4630585349) (lf 4630585349)) (lf 1044931881915957384) (lf 14966989007) (lf 2056315)) (node (lf 7674566190327676371080) (lf 8855234388183685070992) (lf 136903762043093) (lf 3490079)) (node (lf 47832447000599) (lf 12685107357) (lf 193520556818524) (lf 3375457)) (node (lf 1288081174635429910) (lf 125908377247941) (lf 136904835899561) (lf 100066027552796))) (node (node (node (lf 2617434119) (lf 2031811) (lf 2617434119) (lf 2617434119)) (lf 7315234853) (lf 123709085573265) (lf 210014909087838)) (node (lf 15944596496403) (lf 33538661720085) (lf 14967087323) (lf 3391797)) (node (lf 963870385950048390) (lf 4362592311) (lf 6913040483) (lf 3309929)) (node (lf 1008911880453062800) (lf 963883583311200390) (lf 16175177957) (lf 1335363))) (node (node (node (lf 1677860873) (lf 126458870415456) (lf 1677860873) (lf 1677860873)) (lf 7449485359) (lf 14698602707) (lf 3187075)) (node (lf 83417800140907063963435012) (lf 1396149973036613654) (lf 14832853205) (lf 3522881)) (node (lf 720660063086346376) (lf 1581121) (lf 1062975421309026468) (lf 3383707)) (node (lf 125905424130181) (lf 1794253) (lf 1080995317913600174) (lf 1376323))) (node (node (node (lf 112711552868493) (lf 2031856) (lf 112711552868493) (lf 112711552868493)) (lf 35737416622097) (lf 990910679573102740) (lf 3522835)) (node (lf 117110136348821) (lf 12550824091) (lf 6510338135) (lf 3424597)) (node (lf 1286173) (lf 1153027620096835744) (lf 1071984270166999238) (lf 11275534360)) (node (lf 127005338443943) (lf 15906513101) (lf 811091) (lf 123157382692916))))) (node (node (node (node (node (lf 1204357) (lf 16644472884) (lf 1204357) (lf 1204357)) (lf 6715398561535624495238) (lf 15906480269) (lf 2056403)) (node (lf 3154255887) (lf 106114751783057) (lf 1540282755446259734) (lf 3424537)) (node (lf 7822230220957683957892) (lf 35738222026781) (lf 6376087639) (lf 3408215)) (node (lf 10478164998020038557708) (lf 1630403) (lf 1908841) (lf 116558433779736))) (node (node (node (lf 11074117765) (lf 126456722931776) (lf 11074117765) (lf 11074117765)) (lf 1433773) (lf 13893165199) (lf 16846119099)) (node (lf 1812111379) (lf 3557187603) (lf 136904298930389) (lf 3309863)) (node (lf 5838921751) (lf 12953559213) (lf 123710025179297) (lf 3539297)) (node (lf 123705863938201) (lf 1630279) (lf 1117024664621449384) (lf 123155772080156))) (node (node (node (lf 13355786375) (lf 14227955796) (lf 13355786375) (lf 13355786375)) (lf 12684992677) (lf 132506252353681) (lf 17249018097)) (node (lf 46732801122323) (lf 1387141674136010772) (lf 53332555817045) (lf 3424567)) (node (lf 153933305790472) (lf 4228341815) (lf 13134568226422340206628) (lf 3285391)) (node (lf 1466531) (lf 7047094341) (lf 15906676909) (lf 15302156388))) (node (node (node (lf 92918464454789) (lf 126459138850916) (lf 92918464454789) (lf 92918464454789)) (lf 7449468943) (lf 1531274456545771588) (lf 3293443)) (node (lf 99516339626131) (lf 104465887019158) (lf 15101305037) (lf 3457353)) (node (lf 1946378259) (lf 175926223011888) (lf 13208364209916567371846) (lf 3539327)) (node (lf 8412490009117514285188) (lf 5436448837) (lf 132507057660081) (lf 15302197348)))) (node (node (node (node (lf 1335431) (lf 117659958689846) (lf 1335431) (lf 1335431)) (lf 128104984289445) (lf 7449747535) (lf 1728691)) (node (lf 113261375774854) (lf 132503030833321) (lf 122609976533143) (lf 3244315)) (node (lf 30238247673875) (lf 33538661785629) (lf 123710025162959) (lf 3539287)) (node (lf 103914654638229) (lf 5704884293) (lf 136904835916005) (lf 126454038577176))) (node (node (node (lf 13221798021) (lf 16644571200) (lf 13221798021) (lf 13221798021)) (lf 1532079) (lf 1712209) (lf 17248788669)) (node (lf 10403094675) (lf 12148170899) (lf 1117015867454570708) (lf 3260715)) (node (lf 100615582834823) (lf 12685058205) (lf 141302345441441) (lf 3506533)) (node (lf 106113677861009) (lf 5839052807) (lf 1007723) (lf 16107405340))) (node (node (node (lf 11208417415) (lf 123159664394326) (lf 11208417415) (lf 11208417415)) (lf 15906349229) (lf 6107603027) (lf 17248952513)) (node (lf 29138736029701) (lf 99517749035156) (lf 53332555767837) (lf 3277117)) (node (lf 119307280507029) (lf 516143) (lf 130307766132933) (lf 3391859)) (node (lf 55528894275589) (lf 1477237857080344584) (lf 7449927727) (lf 1966115))) (node (node (node (lf 756683911430455428) (lf 15435915366) (lf 756683911430455428) (lf 756683911430455428)) (lf 12819226791) (lf 121510599237781) (lf 3449251)) (node (lf 99516339658901) (lf 4228358203) (lf 14832738461) (lf 3244363)) (node (lf 102814874558611) (lf 141300197744801) (lf 128108608643271) (lf 116557896908816)) (node (lf 56628540203047) (lf 7315497029) (lf 8892402629997261095088) (lf 1966248)))) (node (node (node (node (lf 873787397950718084) (lf 15772074038) (lf 873787397950718084) (lf 873787397950718084)) (lf 1044931881915957412) (lf 7449862223) (lf 17181909208)) (node (lf 97316510998665) (lf 132504104607913) (lf 999917878962077846) (lf 3359007)) (node (lf 5838675991) (lf 12953559227) (lf 53332690051153) (lf 3293533)) (node (lf 8117414155484147122316) (lf 6778560517) (lf 136904835915945) (lf 10940022812))) (node (node (node (lf 4764803079) (lf 1966147) (lf 4764803079) (lf 4764803079)) (lf 4094042157) (lf 53331750395921) (lf 140754267373756)) (node (lf 12013756563) (lf 6863008549520194945170) (lf 1794139) (lf 3211569)) (node (lf 118209782145159) (lf 35738356244535) (lf 9445746397715736690848) (lf 3424615)) (node (lf 864779649611399312) (lf 127008023109831) (lf 2056427) (lf 12080930868))) (node (node (node (lf 1122313) (lf 16107880534) (lf 1122313) (lf 1122313)) (lf 3288719399) (lf 14430150867) (lf 141303956119745)) (node (lf 46731190509573) (lf 1396149973036711974) (lf 12839352759550854397980) (lf 3408193)) (node (lf 119307817394325) (lf 105565935583406) (lf 1062977070778040516) (lf 3219847)) (node (lf 125905692598437) (lf 12175328519692063703106) (lf 132507192058031) (lf 12080971828))) (node (node (node (lf 86321394720901) (lf 1966315) (lf 86321394720901) (lf 86321394720901)) (lf 16040583343) (lf 990910679573217428) (lf 3244301)) (node (lf 117110136316053) (lf 16845873339) (lf 6510338139) (lf 3391821)) (node (lf 119857237680274) (lf 1153027620231151776) (lf 131407143526567) (lf 16644177936)) (node (lf 10847144907794593103878) (lf 100344827939109294114897932) (lf 1007715) (lf 13087703092)))) (node (node (node (node (lf 9463472261) (lf 116561118134336) (lf 9463472261) (lf 9463472261)) (lf 1044931881915941000) (lf 16040730831) (lf 1007707)) (node (lf 7674638247921714299016) (lf 8855301943827497320592) (lf 119311441764505) (lf 3522847)) (node (lf 3691175955) (lf 106115557138605) (lf 1585320401457348688) (lf 3408225)) (node (lf 1288081174635429902) (lf 117111747289221) (lf 136905372803241) (lf 105563585773596))) (node (node (node (lf 4764917767) (lf 117661971955796) (lf 4764917767) (lf 4764917767)) (lf 7315234829) (lf 132505178595473) (lf 210014909087806)) (node (lf 29138736029715) (lf 1387141674136125476) (lf 16846151899) (lf 3506485)) (node (lf 1253401) (lf 4362592311) (lf 15504023779) (lf 3342697)) (node (lf 303139) (lf 1035941177349128326) (lf 132507057823917) (lf 1597603))) (node (node (node (lf 84122371432583) (lf 15033262176) (lf 84122371432583) (lf 84122371432583)) (lf 4228243495) (lf 14430134419) (lf 3195139)) (node (lf 83418980840616371454885892) (lf 11437260579116744491030) (lf 14832853149) (lf 3547567)) (node (lf 972865490711134356) (lf 1441187619047702576) (lf 1062977070777794724) (lf 3408255)) (node (lf 125906229502117) (lf 1695939) (lf 1076488969238724782) (lf 1597608))) (node (node (lf 918828891648401540) (lf 35737416605713) (lf 1761367) (lf 3178773)) (node (lf 117110136283269) (lf 16845856923) (lf 6510338135) (lf 3473749)) (node (lf 51129237069845) (lf 565315) (lf 1071984270166999206) (lf 98966247473176)) (node (lf 100616656707719) (lf 14027432077) (lf 811059) (lf 125356405981236))))) (node (node (node (node (node (lf 1335429) (lf 105565330604086) (lf 1335429) (lf 1335429)) (lf 8486285992611741450374) (lf 1695823) (lf 2056371)) (node (lf 9961593105863934074886) (lf 132504104607919) (lf 119311441748167) (lf 3473689)) (node (lf 7822230220957885309060) (lf 35738221977645) (lf 6376054863) (lf 3424599)) (node (lf 88521223397525) (lf 1728707) (lf 7047274597) (lf 117657945423896))) (node (node (node (lf 13221601413) (lf 12885778496) (lf 13221601413) (lf 13221601413)) (lf 1417379) (lf 16040845519) (lf 16846266589)) (node (lf 1812127763) (lf 3691405331) (lf 123709622493337) (lf 3162411)) (node (lf 47832446984199) (lf 12953559197) (lf 123710025113761) (lf 3375461)) (node (lf 106113677893777) (lf 5839118407) (lf 893035) (lf 125354795368476))) (node (node (node (lf 10134610055) (lf 15772319828) (lf 10134610055) (lf 10134610055)) (lf 11611185293) (lf 1080978823360118928) (lf 17249018081)) (node (lf 15944596496389) (lf 103915996881045) (lf 53332555816989) (lf 3473719)) (node (lf 153933305774088) (lf 516155) (lf 13134550210374361710628) (lf 3309935)) (node (lf 1859747) (lf 5436383241) (lf 8855504637150434525356) (lf 15436374118))) (node (node (node (lf 92919001325701) (lf 15301697636) (lf 92919001325701) (lf 92919001325701)) (lf 11879702695) (lf 1531274456545771540) (lf 3326211)) (node (lf 117108525670547) (lf 100617260679318) (lf 15101304989) (lf 3490121)) (node (lf 3959660571) (lf 106115691421857) (lf 13208364209916567371814) (lf 10939924496)) (node (lf 8412526040113556504708) (lf 6241787981) (lf 141303419314385) (lf 15436415078)))) (node (node (node (node (lf 1597575) (lf 123157516910646) (lf 1597575) (lf 1597575)) (lf 128104447385737) (lf 5436465167) (lf 137454121795762)) (node (lf 1187857) (lf 106114751766673) (lf 999917878962176198) (lf 3326235)) (node (lf 47830433718291) (lf 11658617006051033448476) (lf 123160269373646) (lf 3440987)) (node (lf 121506840682645) (lf 6778626117) (lf 128108608659625) (lf 10201423896))) (node (node (node (lf 1105927) (lf 14228676692) (lf 1105927) (lf 1105927)) (lf 1532067) (lf 6510223439) (lf 15906611389)) (node (lf 14161191059) (lf 12550856883) (lf 1008925627905638552) (lf 3309867)) (node (lf 118207768879239) (lf 12684992669) (lf 9445746397716005191888) (lf 3539301)) (node (lf 123705863905425) (lf 6912794631) (lf 1941739) (lf 16644276252))) (node (node (node (lf 13355901063) (lf 125358687682646) (lf 13355901063) (lf 13355901063)) (lf 15906218125) (lf 5704933395) (lf 17248821441)) (node (lf 46730922074117) (lf 846776247694688404) (lf 53332555702301) (lf 3309885)) (node (lf 88520954929289) (lf 106115691405495) (lf 130307766132901) (lf 3252619)) (node (lf 10773348923200854310916) (lf 1477237857751449608) (lf 7449731119) (lf 1966243))) (node (node (node (lf 24740957921293) (lf 16108011622) (lf 24740957921293) (lf 24740957921293)) (lf 11745419407) (lf 119311307415701) (lf 3514795)) (node (lf 117108525703317) (lf 4094124083) (lf 8265136760400524181660) (lf 3260747)) (node (lf 120407060603027) (lf 106115557105825) (lf 131407277777095) (lf 117657408552976)) (node (lf 56628003266567) (lf 5167947789) (lf 9445818464107209818288) (lf 2031784)))) (node (node (node (node (lf 1089541) (lf 16107618358) (lf 1089541) (lf 1089541)) (lf 8560081976655523119240) (lf 7449731087) (lf 16712007896)) (node (lf 97317584773257) (lf 132503030800529) (lf 999917328870719638) (lf 3408159)) (node (lf 30238247673863) (lf 103916399665309) (lf 1585320401457348688) (lf 3342685)) (node (lf 8117414157133615890572) (lf 55531042086981) (lf 136905372803301) (lf 11275567132))) (node (node (node (lf 1543626759) (lf 1966275) (lf 1543626759) (lf 1543626759)) (lf 3288702989) (lf 6510223377) (lf 137454792966332)) (node (lf 7748434236364146507923) (lf 1482805) (lf 6241869851) (lf 3326257)) (node (lf 819738705199775878) (lf 4362592315) (lf 9445746396616225063072) (lf 3457383)) (node (lf 1008894837687255184) (lf 118211393151111) (lf 1941613) (lf 12215148598))) (node (node (node (lf 1677795335) (lf 16644751446) (lf 1677795335) (lf 1677795335)) (lf 4228259887) (lf 14698586323) (lf 1157561459784024256)) (node (lf 46732801187861) (lf 1396149973036711958) (lf 123709890978005) (lf 3440961)) (node (lf 119307280490633) (lf 105565935550638) (lf 1062977070778040484) (lf 3416479)) (node (lf 99517145063557) (lf 1695949) (lf 132507191861423) (lf 12215189558))) (node (node (node (lf 95118293082253) (lf 2031723) (lf 95118293082253) (lf 95118293082253)) (lf 8781505959783715618958) (lf 972894631594852500) (lf 3211535)) (node (lf 99516339626117) (lf 12819325083) (lf 6510338139) (lf 3375445)) (node (lf 119859250954395) (lf 9445602264933595480224) (lf 127008828350631) (lf 85772107743256)) (node (lf 100617059377319) (lf 14027432133) (lf 1007699) (lf 116560312827956)))) (node (node (node (node (lf 10000343173) (lf 117660629778496) (lf 10000343173) (lf 10000343173)) (lf 385069) (lf 14027448463) (lf 1007675)) (node (lf 7674638256168252850316) (lf 1466419) (lf 136904298930391) (lf 3178789)) (node (lf 47832446984211) (lf 106115557138589) (lf 193520556818512) (lf 3440993)) (node (lf 1288081174635397134) (lf 125908377182341) (lf 1117024664621465828) (lf 13087506460))) (node (node (node (lf 9597689991) (lf 123159530176596) (lf 9597689991) (lf 9597689991)) (lf 11879686309) (lf 132506252353741) (lf 210014908956734)) (node (lf 46730922074131) (lf 1387141674136125460) (lf 16846119067) (lf 3522869)) (node (lf 1261021641035644936) (lf 4362592303) (lf 8634112179769926238370) (lf 3178861)) (node (lf 319523) (lf 7047094343) (lf 16175177933) (lf 14228414548))) (node (node (node (lf 92918464454791) (lf 15772418144) (lf 92918464454791) (lf 92918464454791)) (lf 7449468967) (lf 8043744303020015894674) (lf 3227907)) (node (lf 86321931657363) (lf 105015642841239) (lf 123709890928845) (lf 3375433)) (node (lf 972861642219094152) (lf 175926223028284) (lf 1892455) (lf 3441023)) (node (lf 125905692565637) (lf 1794255) (lf 141303419363565) (lf 14228455508))) (node (node (lf 918828892453707908) (lf 1369121227842879504) (lf 1540282755446358086) (lf 3277077)) (node (lf 6641530511650192507012) (lf 9224227824150620029082) (lf 6510338127) (lf 3490133)) (node (lf 51131384569883) (lf 581699) (lf 1044962122311188646) (lf 100065759117336)) (node (lf 127005875314855) (lf 14832738501) (lf 679987) (lf 126455917625396))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x11fa43ec33b06bd 0x13ac3d7487f8756 0x220618083090c6e 0x220e34287510e3d) (w 0xb42442c2a905c9 0x1202443c0f703ae 0x17dc31f48898896 0x1ca63ab87289117)) (q (w 0x1a0433987030909 0x13f4447c145111b 0x1f6201807c9123 0x1c0a449c4fd0909) (w 0x225e36f88958eb6 0x1a0444cc75b0d81 0x226e150814305ae 0x1a7c0e7489d81a2))) (q (q (w 0x73e00086590cb6 0x50a34fc60b0af9 0x22c04e489f8236 0xe8a450c3e300fe) (w 0x11cc23a85bb0056 0x228e22b86210c62 0x2b60c380ad02e5 0x12040c3c8950d01)) (q (w 0x18fc2fc82d6914b 0x19bc3af86c9114f 0x22a6383870b0cda 0x1202455c0610fdd) (w 0x181423a48ad8bfe 0xa8416b48af8c62 0x119a459c1251163 0x1d6c3ac48b58896)))) (q (q (q (w 0x22e60928482916f 0x22a424048bb8896 0x22f622581250a12 0x17fc18480c9057d) (w 0x224e08a8892917f 0x230632486471041 0x1bda461c0f508e9 0x1b52462c7030eb6)) (q (w 0x1d5437548c78eae 0x232e3ad871a9193 0x233e28f88cd8eb2 0x1472468c8c508d1) (w 0x147a469c66b0e3a 0x235636c866f0e42 0x1d2c38448d786ba 0x226435c48d98e6e))) (q (q (w 0x23763ab86f891b7 0x232c38148df8e3a 0x19ac38e85209197 0x232c23f48e18df2) (w 0x19cc3ac864091c7 0x1c82473c71b11cb 0x23a636c87218e46 0xd74463c8c70d75)) (q (w 0x234e46986f886bb 0xb0237dc7510df5 0x23ae37f866f0d7a 0x18fa476c5f70c75) (w 0xcf431f48ef919e 0x23ce3ad86d291e3 0x19cc47ac6d306c5 0x226436948f78eb2))))) (q (q (q (q (w 0x23ee1b182d511f3 0x8c247ec1d10461 0xa541bd42898512 0x240615082c091ff) (w 0x18ca481c5bb0c71 0x19bc34849058c0e 0x200c07a88488d23 0x1abc38c86f0920f)) (q (w 0xb9a484c22307aa 0xab4165490b83fa 0x52487c0e9121b 0xa541b9491181d2) (w 0x245619086349227 0x1ac611186690d61 0x11fa48bc45508e9 0x7f417449199116))) (q (q (w 0x247619686349237 0x11d248fc6230461 0xaa4165492189d6 0x249611f82309247) (w 0x52493c7570d75 0x18e241dc7d31076 0x24ae27689298b7e 0x1bfc496c7230d79)) (q (w 0x23ae4758468925f 0x1d2c37e49318542 0x151c23489338e56 0x24de27d851e926b) (w 0xb2a49cc1ff0b01 0x7dc174493b865a 0x23ce4798758927b 0x11aa47bc8f70c81)))) (q (q (q (w 0x1c8c37f48e191c2 0x14a629486348dff 0x24fe0e081c30431 0x1cc24a0c5b70c71) (w 0x250e39387318eb6 0xb9a4a2c61d0c7d 0x250c2b449478c1a 0x252631084c09287)) (q (w 0x17aa4a5c4e50a5d 0x17fc234494d8b76 0x1abe3578222929f 0x12024a8c4e71239) (w 0x1c0c3ac89539116 0x19ac36147598ce6 0x71417387b68cd7 0xaa449d49558386))) (q (q (w 0x68c193837a92af 0x19cc36082d892b3 0x244607e891092b7 0xd7a4aec33d05a9) (w 0x2e40af495f8da6 0x58a4b1c10912c3 0x1894307496581d6 0x259e27e847e8c4b)) (q (w 0x17441ea88c90e85 0x1c2c48c48c98682 0x1b24336866f0ebe 0xcf427d82d50d8a) (w 0x25a63a887069233 0x23c423f896b8ebe 0x13ec48c85f90bfe 0x25b62b886169233)))))) (q (q (q (q (q (w 0x1b8a4b7c34306c5 0xf3c371c71f0ea2 0x1d4436243cf8a3e 0x18fc16a86c58ebe) (w 0x25c63a7865e8e3f 0xb424b9c0010d56 0x155c2ac862b08de 0xcac118446f83b2)) (q (w 0x25c437649758632 0xb324b8c3d50002 0xaa416648fd91fa 0x25e6322879092ef) (w 0x155a4bdc33d06c5 0x188c307497d8b86 0xb524c0c2b312ff 0xcbc11849838542))) (q (q (w 0x9bc04649858636 0x261e466863e84df 0x23be1a1850311dd 0x150a333c6690ccd) (w 0x1c8c38546698bf6 0x24324c5c6c91313 0x221c00a890d81ca 0x263e0728956931b)) (q (w 0x8c24c8c61b0c7d 0x3dc4ab4993855e 0x265e19e8982932b 0x119a4ccc6210c1d) (w 0x184a4cdc4cd01ae 0x267e4bc899d8ae2 0xd7a4d0c34f06e9 0x268e28d88e991d2)))) (q (q (q (w 0x208a471c8e30a35 0x237c28d49a58722 0x26a6225847e934f 0x231e15f88c706bd) (w 0x12124d5c49b0c21 0x262c16c49ad9316 0x26be08d82a1090a 0x45444849b189f6)) (q (w 0x1b9e39186e69123 0x26be40389af0fe5 0x51c345c6710d15 0x26d61c884649367) (w 0x23ccc0cb0f31 0x259a32fc6610cbe 0x19862258467118a 0x26de136826706e5))) (q (q (w 0x1f52312c45b0c49 0xb924dcc7f103fe 0x264e0e182031326 0x183a4ddc2a90591) (w 0x19c436542f985f2 0x26f615680148d97 0x8c24dfc2cb110e 0x34448049c183f6)) (q (w 0x19c633886be9203 0x88a35fc9730445 0x1bb41ea46ab8d56 0xca418b82308ddb) (w 0x26f2194c9bf062f 0x25ce16882cb03ae 0x16d430382f511f9 0x148437183ca8b6b))))) (q (q (q (q (w 0x26f602a814691fb 0x54118845d1301 0x23824c0c1db03aa 0x1d5c34149bf899a) (w 0x1ca437049c38d76 0x1be44a782c0938b 0xa416546bb8d76 0x271e12282ca8df3)) (q (w 0x26744e4c6450fd9 0xab44bf82309397 0x19ac35d497f83a2 0x25fc40180d11306) (w 0x260419e88690722 0x70c4158875102e 0x7ec0ff81c903d2 0x240446d895c8cd7))) (q (q (w 0x19ac00a46bb8542 0x15dc02881c3070a 0x205c35d88028cd7 0x7fc33581d71056) (w 0x191430b84871396 0x7a40e4899d0c92 0xb02335c99f0ae2 0xd2c44e46bb81a2)) (q (w 0x191430949018226 0x2606480880692ff 0xd8c02a82790439 0x19cc34086d3028e) (w 0xcf4150895d0d82 0x25fc40b49cd81a2 0x19ac0f48981139a 0x26062b8899f03fe)))) (q (q (q (w 0x15c44c0897f1005 0x273632486129303 0xd7c14f83010591 0x19b436086d712ba) (w 0xcf434086850ce6 0x25cc19687ac8cdb 0x183a360c0b90196 0xa2c11886230556)) (q (w 0x15402d821d0ee6 0x121c33686c1028e 0x185c4158875102e 0xe144c086130c8a) (w 0x15dc02881e90386 0x7ec0ff866b133e 0x1b922bbc571139a 0x19b6343866b8e96))) (q (q (w 0xad2360c0d10f31 0x9e447d46e5816a 0x51a3ccc21d067a 0x17e4478466d8cda) (w 0x260603a819691f7 0x155a4e7c05b0ed1 0x272430949d18b8a 0x18fa2bbc5710aee)) (q (w 0x237434149d38bf2 0x275e265846493ab 0x196632d86590001 0x120a32dc8950d71) (w 0x112c08d889f030e 0x276e266851a93b3 0x119a4eec1090909 0xca410249df93aa))))))) (q (q (q (q (q (q (w 0x2e4065879d0386 0x1c0c33986f708ce 0x201c414811b0906 0x112c02883a5070a) (w 0x19cc38184828653 0x1f624f0c4670dee 0x7ec3ec49e383fe 0x13ec0f489af0652)) (q (w 0x26343ec4329874a 0xca4266879d065a 0x7a40e18385135e 0x207c27d899f00a2) (w 0x278c1d286490aee 0xf1c28f43298c92 0x1bdc38d814708d2 0x259c38186730d02))) (q (q (w 0x3441d2844b09f6 0x1a163a88684935f 0x27961b181430dae 0x26be32289af10a9) (w 0xe943fc89191371 0x265400a49b983d2 0xe140ff8797131e 0x1e6a4c7c0510386)) (q (w 0xcec16d49e79232 0x1c2c33786c90fae 0xcb44c68893022a 0xe941c2898f13ce) (w 0x26e402881e90386 0x267c2bb8329135e 0x19be27d88e28653 0xe942258329099a)))) (q (q (q (w 0xca6322857710aa 0x184a2bbc44b12cd 0x51a194c5710652 0x1c0c449498d80b2) (w 0x19ce28f871b0ce6 0x21224c7c49b0fc1 0xca64ce86450652 0x272a4d7c6490fb1)) (q (w 0x246442949b983fe 0x215240ac8151052 0x20a61d288171232 0x201c3f989b1103d) (w 0x26e44b6849b1052 0x19244cf81e9074a 0x1fce194899d0c8a 0x70c0fd897512e5))) (q (q (w 0x185c24d881490a7 0x24443f681ff10a6 0x192432283290fe6 0x70c1d28385133a) (w 0xca62b8805103d2 0x51a3f9c71b0a35 0x126c30b4815819a 0xeee1c283ba90a7)) (q (w 0xafa488c077013d 0x4240a18689125a 0x1214465851e9233 0x25b61cf847a925b) (w 0x201a4b9c4fb0fc1 0x12a430b499d93c6 0x35c2668660933f 0x26c625186168cc3))))) (q (q (q (q (w 0x26a194c3290ae2 0x7a4414406380c6 0x26e42b886130c8a 0xd2c45e43298652) (w 0x26e6324882a9053 0x15c419486130c8a 0x15c622a84908653 0x272e17e82fb0c1d)) (q (w 0x278e16e898b0905 0x18624f3c4a90c21 0x236c15f49e98956 0xd8c47c82da91b7) (w 0x23e6200855685b7 0x1c9a4f5c45508ed 0xd0c31f49ed8eb6 0xed425749ef8a12))) (q (q (w 0x15942fa864293e3 0x44006813893e7 0xeac284848493eb 0x27e6252861493ef) (w 0x27ee319854f0591 0x18524fec0ab0201 0x8fc16449ff893e 0x280612186330c0e)) (q (w 0x27dc0c3c1870281 0x59c0b489089407 0x281e4ea8140940b 0x28262c886510c25) (w 0x282e112822906a9 0x28362c6853d0afd 0x283e00280030271 0x32c503ca0708d1)))) (q (q (q (w 0x284e32a89fe9423 0x26ea50ac50d091d 0x20ea37cc2a90df2 0x14942494a178266) (w 0x23142334a19892e 0xc8c1184a1b9112 0x277c0a043138626 0x26964d2846893bf)) (q (w 0x8a415581e50591 0x13c02882e6943b 0x288621185da943f 0x288e2e585cd1211) (w 0x2782512c8970799 0x15a24f0c44b0756 0x1c2c2fe87230e72 0xdec1a883128bfb))) (q (q (w 0xc4c4d0470b86f2 0x1c2c14882870462 0x120c2fe89e28e17 0x1ce6391872c8bfb) (w 0x18ca4d0c9330a85 0x1d2c39b49e38b6e 0x255609889548e6f 0x289e21c850d0a69)) (q (w 0x59404180850d7d 0x20e0cd819f02ce 0x160a35fc8c508c9 0x4241734a29874a) (w 0x1d2c3954a2b83d2 0x58400f815c8e57 0x28b607682d08e97 0xb2a517c26706f1)))))) (q (q (q (q (q (w 0x2e431a8a318c0e 0x28ce23284690986 0x72430389e30a95 0x8c24f1c2d10596) (w 0xdec1a783510522 0x80c1714a3586ea 0x28e61a78230946f 0x12424b5c96b1111)) (q (w 0x841684a3b8a56 0x16ec3194a3d803e 0x29061d58854947f 0x120c2a389ed0e05) (w 0x27b629d83ab0722 0x2492521c9050591 0x1142bf492584d2 0xb441558924948b))) (q (q (w 0xb22523c37b0596 0x182c1664a498c16 0x29361fd85369497 0x2527c40500fd) (w 0x1bc50246678cce 0x1252502c183030a 0xbc41aa4a518a16 0x7860f082cc94a7)) (q (w 0x11a4232817d0335 0x1d6c3a886f70d32 0xe4424087030e0e 0x9c417146998896) (w 0x221413682e68e07 0x188c11887078552 0x295e29d856694ab 0x2966442870714a5)))) (q (q (q (w 0x1b6a4e3c9c70599 0x99c17446db8dba 0xeac29d856894b7 0xaa452c82ca94bb) (w 0x297e124863894b3 0x151a530c7390d11 0x5042fd86890e72 0xc08047399422)) (q (w 0x1341714a638016 0x1cd63a8873494cb 0x11d23a8c2d312a9 0xc54118495589c2) (w 0x14f42bd4a67864a 0xd4452d837894d3 0x286e2258a1a94b7 0x11da535c5c90b05))) (q (q (w 0x1b7434e4a6d8046 0x29be301855a8d3b 0x29c630385af0c65 0xc841ba82cb148e) (w 0x29ce0928812948f 0x29d6012824703c9 0x9ba03ec02700f9 0x70453a40498092)) (q (w 0xad60e282b484df 0xef22eec5b10bb9 0xe2429f43bd870a 0x117e1c3845e8a7f) (w 0xe8a1d0c3830741 0x70c10243a38706 0x8260e18208840b 0x176a103c1c3040d))))) (q (q (q (q (w 0x16bc2e345db8b62 0x7960e081e48b5f 0x79a0f1c1c103c5 0xbec37241e78382) (w 0x171e0e0892485f7 0x16e2372c5b11441 0x6fc0f945b98b4e 0x6fe0df81f483e7)) (q (w 0x29720fac5a90ba1 0x4544fb45d18b0e 0x27de32389f8924b 0x28724fcc32b1401) (w 0xf844514a01845e 0x28762d48a229147 0x1ce2450c00f1141 0x6f40e747398196))) (q (q (w 0x73e3328000837b 0x232ec65d0001 0x19ec05440018cc6 0x198e35382228153) (w 0x88a332c6a90445 0x1ba41ea42238d5a 0x1a9e37583d48cf7 0xf52354c6ef07a9)) (q (w 0x1bcc1ea46ad8de2 0xfd637a83f487ab 0x180225cc70f0971 0x1d6c34a46018e9a) (w 0xfd63ab83f48d2b 0x1a22300c7570c01 0x1c8c34d46898e46 0x1a4e36e86928d37)))) (q (q (q (w 0x198a054c6dd0151 0x1d4c33d46638ea6 0x19763aa865c8cf7 0x1a9a332c7550cc9) (w 0x1d3c35146a78eaa 0x63a280008d47 0x1aa2111c7450445 0x1c6438a46a98e8a)) (q (w 0x73e38c81ce8dbb 0x19e2356c7190d59 0x1b4434746798da2 0x1ade36886b68d1f) (w 0x521eec3dd0029 0xe0c00a4387870e 0xe161c280148707 0x521c4c3890029))) (q (q (w 0xf8400a43d987b2 0x1b463ee801487c3 0x52374c8330029 0x206c00a46eb905e) (w 0x1bc641b80148ddf 0x52379c8090029 0x20c400a46f58f06 0x1c563fa80148e1f)) (q (w 0x5238cc76b0029 0x4c1f140158f3e 0x1c8e3de83e28027 0xf8a004c00907c5) (w 0x1f2c391400f801e 0x14fe0e3853e87c7 0xe2217dc1c505f5 0x1ecc3684389838e)))))))) (q (q (q (q (q (q (q (w 0x1ba63e286e88da3 0x1bba375c7bf0dd5 0x1f3c37846ef8f72 0x1bce3db86f28de3) (w 0x1c3a37ac7790de9 0x1ed438a470f8f86 0x1c663b387188e2b 0xba200ac7950029)) (q (w 0xf6c45147239326 0x1d3600188a08e8b 0x1bba3a7c58713d9 0x20ea3a9c12d0252) (w 0x21e4004800f0026 0x4b4094883a8eab 0xcec09282d68eaf 0x1d9e0ff857e8eb7))) (q (q (w 0x1d943b5c6cb05ad 0x16bc12686348f07 0x11ec20086050f3f 0x1ef627088af08ea) (w 0x24223e5c2690539 0x151c2d3823907da 0xa843ad43ed8a8a 0xaa40eb82cc8fbb)) (q (w 0x251c0fe83868feb 0x1e7e3cf86309013 0x22ca40dc4390a5d 0x28e2417c2a111b6) (w 0xdec1ba8285051e 0x20ce1a883789063 0x20de4188a67050a 0x228613482730131)))) (q (q (q (w 0xaac451c0290591 0x9a411888db9402 0x291c1bd837513f2 0x113c22689709327) (w 0x27b6065846a92e3 0x280626680cb11c1 0x51c4eac9d508d5 0x288e26680cb1443)) (q (w 0x17ec16881c90a8d 0x1ca423584650172 0x253c15f4a3991ba 0x247a4a7c92711ba) (w 0x90e31c86350486 0x264a48fc49b0c29 0x9240f249938642 0x181c16482cb0052))) (q (q (w 0xb2a52ec6390c6a 0x8c246dc2ab11b6 0x197a53ac28f050a 0x13d44a24a77821a) (w 0x29e63028492928b 0x1dd227bc4f70a35 0x29ee3e9887914ea 0x13d44a288cd0a35)) (q (w 0xa9c16b4a7d898a 0x1192540c10d14ff 0x131427b4a83898a 0x2a1e2618940950b) (w 0x2a2605f810b0285 0x237445b888b08cd 0x2a2e28d871d0e36 0x1b32546c6230c69))))) (q (q (q (q (w 0x19fa111c30f0446 0x131c27b40018002 0x19fe201807e89ef 0x1b361a585030c81) (w 0x73a547c0fd08e9 0x17e416a4a918176 0x2a5603b80989527 0x29da1a3c3470c7d)) (q (w 0x44c16b4a77822e 0x18fc45b8680952f 0x1b2c45b88a69533 0x285a453c7250e36) (w 0x96c31e4a17826a 0xdf42324a9b84ae 0x96c3204a9d8702 0x2e40a34a9f84ae))) (q (q (w 0x19ec39f85b89543 0x2a8e11c873f8b4e 0x95c12a8a931535 0x8e611c85b884af) (w 0x70c2d8827112e9 0x1ade35b83d48b63 0x15a2000c00101b9 0x95452b40dd807a)) (q (w 0xe5c4b84a5784b6 0x2a4e54e846708d6 0x105620884150ac9 0x37254dc3211245) (w 0x14ec2a140dd8076 0x2a960b5819c953b 0x26ea553c42f0dd9 0xfc45514aa98642)))) (q (q (q (w 0x16b42d4863a9547 0xcdc30f863e9557 0xfc61f88542955b 0x18c2557c45508f1) (w 0x103431d4ab18b6e 0xe0a559c4ff0a3e 0x9645524ab5805a 0x2ade21b83d0954b)) (q (w 0x18fa55cc20305d5 0x70455a4abb8666 0xcfe19f8362956b 0x2af62d385ab0a85) (w 0x7d255fc61f0c79 0x80c2be47498e92 0xd441b94ac18baa 0x147c37183d09587))) (q (q (w 0x2b1650b84908dc7 0xe2c3458aa1155d 0x2a8628f86e30e4a 0xd7a556caad1211) (w 0x1d52563c6850dae 0x18da564c4ed09ba 0x23ec16b4acb8c46 0x18ea47dc899116e)) (q (w 0x19e40434acd8b92 0x9c41184acf833e 0x180c311857f0af6 0x2b4631c86350b82) (w 0x11d423b83ff0745 0x2b5600280e915a7 0x146a56bc6230c65 0x1be40f24ad98816)))))) (q (q (q (q (q (w 0x17542c04adb9376 0x25d42e0863295bb 0x241d14adf8462 0x13fc27a86ac95c3) (w 0x13fc27a86ec95c7 0x13340658a8a95cb 0x2a0e2268a8295cf 0x2ba622a849b08e9)) (q (w 0x24aa575c7650c81 0x4fa576c645065a 0x146a09fc6c90d12 0x10d42904aef8986) (w 0xa1c11844358996 0x70416442918522 0x220c28f4af1838a 0x18242bf4883828e))) (q (q (w 0xa641bd4af3892e 0x1e5418f8af08533 0x1b4c44c82d68f2b 0x23ee19e88fa95eb) (w 0x15fc2bd82710409 0x14fe2d9853e95ef 0x16ce19e88fb11e9 0xb2a47ac8df08cd)) (q (w 0x11741c348a39146 0x140c1a188f695f3 0x2bf620e85da95f7 0xcfa55bc05b156d) (w 0x295c1b1427b84f6 0x295e19d82d6867f 0x2c062ff8aff8226 0x147a581c4010745)))) (q (q (q (w 0x2b642904415882a 0xce40f682d495b3 0x29dc0f882d88673 0x2c1635786ab039e) (w 0x102620684090ac9 0x140428f4415882a 0x2c260fb82e2960f 0x2c2e1cc80cf08d5)) (q (w 0x15be2b784230779 0x13c210848d0775 0x117e059845e891b 0x147a586c4a30c29) (w 0x7403f4b0f886e 0x21fa588c09f0142 0x3b41654b138bee 0x2c5e3238614962b))) (q (q (w 0xd4e1a9822d06ad 0x14a21abc64f148d 0x192c31845298a46 0x2c5a58dc5bb1633) (w 0x138423d4b1d8956 0x2c862dd8630963f 0x584082800b00d9 0x20ca3a5c74b02ba)) (q (w 0x28d418a8a670522 0x2c8e20c83ba946b 0xb0a522c0431489 0x1902161c1c90ce2) (w 0x22542404a6b94d6 0x57a593c71b164b 0x1202594c2e70086 0x2c9c28d4b2b8bee))))) (q (q (q (q (w 0x28d63268a34964f 0x2a2a596c6490c29 0x2cc606b8b2f899a 0x1852599c8951111) (w 0x251c2494b358c8a 0x10841de4b378262 0x124c59dc4911673 0x1040b14b3d88ba)) (q (w 0x171431b4b3f82ba 0xe4435f887e9683 0x16f40ee85568d7f 0x2d0e06b8a1a8b7b) (w 0x15f25a2c5910c25 0x155a194c57b0652 0x165c3094b478a7a 0x163429e85549693))) (q (q (w 0x1c0e13a87029697 0x22125a6c4550925 0x2d22532c2a914ca 0x17dc5924b498c8a) (w 0x2d3e28f88ef0e36 0x12124f6c39113d9 0x1341034b518756 0x2d564c3851a96a7)) (q (w 0x2d5e2c6853d0651 0x247a5acc58d0c25 0x8ec39f491f8c92 0x121446c856496b7) (w 0x69c53a837a96bb 0x79451e809c96bf 0x28e437041e584e6 0x24d61c8893496c3)))) (q (q (q (w 0x1a025b1c499122d 0x138431c4b659666 0x26864d0846896cf 0x6cc41b4b698722) (w 0x2dae1c8846a906f 0x120a5b6c451164d 0x14f43074b6f8236 0x2dce15082be96e3)) (q (w 0x2dd6239802b08e9 0x13345bbc9d50285 0x19c4b24b798196 0x2dee24f8b1692cb) (w 0xb4416582ad1569 0x2df60648142956b 0x11aa5bfcab508f1 0x22a25c0c0cb099a))) (q (q (w 0x276a5c1c4fb067a 0x24bc15f49db89f6 0x2e1627e8b26925f 0xdfc45c4b87824a) (w 0x1114299437f8702 0x76416848b98c96 0x2e2e06b82be9713 0x18e25c6c24903c5)) (q (w 0xc9c31a4b8f864e 0x2e4e2a984789723 0x18da5cac32105a1 0x1dac3864b9789d6) (w 0x2e6633882be8ed7 0x14d24a8c64712a1 0x19c43974b9b8876 0x12442108492973b))))))) (q (q (q (q (q (q (w 0x2e860d8815c973f 0x146a5d1c49b0921 0x2e9619d8113114e 0x2e0254bc2a1152d) (w 0x11da5c0c6d511ba 0x58a5d3c47507fe 0x2bd41af4ba98046 0x2eae33583cc95eb)) (q (w 0x18425d6c5910c21 0xd2c54b4baf8b1a 0x12425d8c6cb152f 0x12525d9c48f009e) (w 0x126c5d94bb5876e 0x1a6c3644bb788aa 0x2bfc19d819b1773 0x19443084aff8226))) (q (q (w 0x155a5dec49f1777 0xe842ac4bbf8b76 0x1342494bc192fa 0x2c7c2a686109787) (w 0x16fc1d14bc5915e 0x16c0a24bc78b76 0x2f2e030821a9793 0x12745e6c0ef1241)) (q (w 0x181431a4bcf88aa 0x18d4179817297a3 0x2f563028bb297a7 0x2ee60cd8bb905ad) (w 0x14c2526ca4d0c71 0x18025ebc64f0362 0x117405b4bd98542 0x2f6e09580e1055a)))) (q (q (q (w 0x2f7610a826d06f1 0x2ed256bc5bb15ad 0x2f7e2868bb5825e 0x24525f0c50b1291) (w 0x24bc2344be38c9e 0x2f965d98384925f 0x11cc5f3c6050c61 0x295a5f4c3f707f6)) (q (w 0x44c09f4a578542 0x2fae26c879e827f 0x2baa5f6c5950c2d 0xac1684aeb8d96) (w 0x155c4be83a10c56 0x25f60ec88530ab2 0x184a467c8cf0c81 0x19143ed8bef8b3a))) (q (q (w 0x1e40514bf1906a 0x16744bf40798886 0x17cc20e85ea97e7 0x2fde27e851a97eb) (w 0x245a5fcc3bd091d 0x20e248bc0f5093a 0x116c2484bf197e2 0x15645c6855497f7)) (q (w 0x2ff60ff8218971b 0x240a594c12d1651 0x161430b4bff8c96 0x300e25486149803) (w 0x30162a184c31561 0x25fa603c2b90c01 0x13842394c098b22 0x30360ff82e69817))))) (q (q (q (q (w 0x57a607c0f50599 0x2cda608c0230056 0x143a59bc043008a 0x3841664c1387b6) (w 0x5bc05b4c1583b2 0x16e611d85b882df 0xb6260bc1d912ed 0x4c3754c19915a)) (q (w 0x211e423800f0012 0x306e07080f10dd5 0x125424883b915f1 0x307613585da95f3) (w 0x307e0ec82ab0591 0x17aa144c2810511 0x18e44c285d50506 0x7ec141821a9843))) (q (q (w 0x13344d3899a9847 0x30962528610934f 0x9140f1c02d03c5 0x18c430185570aaa) (w 0x309e32285bb1206 0x15942b4825f03e5 0x15a629e876683e7 0x30a6193864d0c71)) (q (w 0x2b2e11889851595 0x30ae06280d90ccd 0x2f8626c845b17c1 0x18c412682f10461) (w 0x13ac4244c2d8c6a 0x30be06480d10f5a 0x76012801d0425 0x30c6014801f0425)))) (q (q (q (w 0x30ce09884a10929 0x254a2b4c58f0ad1 0x30de19e8c3589f6 0x49436489891111) (w 0x19143e64c399166 0x1d3e225874e9877 0xeac2e888d90909 0x30fe07881e0987b)) (q (w 0x124a563cac70285 0x4d44854c418262 0x310e1c885469217 0x8623fac0f10fe9) (w 0x24f2622c1d7003e 0x22dc4454c4786a2 0x312e2818a8a9893 0x23b42404c4d899a))) (q (q (w 0x313e59b816091db 0xb32628c6471619 0x16bc3194c538c1a 0x16143094c5589ca) (w 0x316627d8c3c98af 0x1f3262dc59b0c25 0x1f443d886130b3a 0x18f23d8c7d11876)) (q (w 0x10041d047cd8d8a 0x2b760fd8adc8fa3 0xeea188c311183d 0x56a61dc57d0846) (w 0x1d9a62ec12d00c2 0xabc1714c5f9876 0x101412785ae98c3 0x318e256815c880b)))))) (q (q (q (q (q (w 0x18d2632c4af0c2d 0x191c6124c6789ce 0x31a63028478984b 0x14da635c4eb0c69) (w 0x6c45eb8c6d8836 0x31be30e860097af 0x58a638c3e709a9 0x1544b04c7380ce)) (q (w 0x31d601683a092c3 0x31de2df843f0be5 0x14d2526c4e51499 0x2552222c1af088a) (w 0x24aa29ac4550932 0xdb41744c79864e 0x11545d14c7b82c2 0x306e07a8c1a9747))) (q (q (w 0x2fa263cc64d18f1 0x164c6114be987f2 0x2b762c98adc9847 0x2cf23a2c4db0e89) (w 0xa045ee4b3d8016 0x20de327883697bb 0x2d3a4bec59b12f9 0x164c6104b4f89f6)) (q (w 0x40c00281069843 0x41e1568c148207 0x309a56ac45915a9 0x7445544c158b2e) (w 0x131426583d4984f 0x1ec40638a9098fb 0xcb4518891c9523 0x11a263fc4eb01f6)))) (q (q (q (w 0x10140cb4c07980e 0x73416044058c72 0x188426e891c9903 0x184c2ce87d89907) (w 0x14fc3074c858c8a 0x32262008638990f 0x225460c4c8b8746 0xffc63a4c199132)) (q (w 0x114c0878482991b 0x2e742a34c8f8756 0x2d940a14b9d8582 0x3246078875296cb) (w 0xbb617682ef05a9 0xbbe01685510745 0x154629d83ab0ac9 0x15962e0832b0c71))) (q (q (w 0x324e03081fd0431 0x325600580030209 0x36a64bc3ab0905 0x36e3d886590cfa) (w 0x58a32cc1091879 0x2e5233ec4a70362 0x1dca5cac0f503ae 0x12a443d4c99886e)) (q (w 0x3d453882ca9937 0x29c664d83210c9a 0x121264ec64d1935 0xeac28c88cb9196) (w 0x21c43ba8437024a 0x2454261881910ae 0x6b40ac8c230a06 0x29c41188c9d11fe))))) (q (q (q (q (w 0x181c15581d11936 0xb2c578892305a2 0x12a424e80f50642 0x14241a5895282b3) (w 0x225445b8a71824a 0x12a40ac88629937 0xb2c3068ad282b3 0x2e5419080f51712)) (q (w 0x172413b415982b2 0x151c2dc8542972b 0x31b429845b98bf6 0x327624c8c0a98db) (w 0x13602680510929 0x327e08a850911d9 0x3286220843b0011 0x328e3cf85c50c61))) (q (q (w 0x329628f83e70a35 0x20a653c6450c21 0x1ec450240838f62 0x28763d88a1c940b) (w 0x19721f6c7b107d9 0x1ec44b8465d8f62 0x199e3d8866692e3 0x73a32fc7b10cbd)) (q (w 0x1ec435741cf8f62 0x1ac63d886b08d5f 0x198a355c7b10d55 0x1ec433246638f62) (w 0x2a4e3d88a928ccb 0x2422556c7b11559 0x1ec411149098f62 0x63d880008447)))) (q (q (q (w 0x2c1253bc7b114ed 0x1ec46154b058f62 0x30ae1a1835e8f63 0x32a63c9849d10ad) (w 0x32a424d84a90f0d 0x16542cd88649953 0x32b650581e69957 0x2122657c6451091)) (q (w 0x20ea658c7910952 0x231a06fc0df01d6 0x32ce1a1850313a6 0x32d60e786a5037d) (w 0x31c465bc6a90e25 0x67401b86669973 0x34c0be80c10336 0x66c01b819c8183))) (q (q (w 0x31c406287b102d6 0x19ec34787110182 0x147c652840d07aa 0x1b4c34a85a90a36) (w 0x143a01bc6d90e42 0x2fc401b40c18976 0x18fc30f8cb306be 0x140c1a18641128a)) (q (w 0x34e34f82e6806f 0x14f40ff858f0af9 0x19ee034821282fb 0xd7a388c59910f5) (w 0xd0c01b87650db6 0x181c0fb82e6806f 0x8c2638c6371596 0x181c31182e703ee))))))))) (q (q (q (q (q (q (q (q (w 0x5e60bc81949967 0x197c357868d1549 0x166c30b4aa5839e 0x32f627d8a8a9977) (w 0x1d5c41d806102c1 0x14ec49a496592ca 0x24007870e926b 0xf5242fc85f0026)) (q (w 0xe9c1e54cbf8cce 0x1f344c14cc1885e 0x1f360f685cd0692 0x330e22e81330921) (w 0x3222662c5bb0be5 0x18842774c8987fe 0x852663c6330c72 0x18c2664c21b0042))) (q (q (w 0x3243d04ccb8c0e 0x128429b4ccd81a2 0x9340cb4ccf8362 0x70c4e0424d849e) (w 0x15c2668c5811383 0xef424a45718262 0x4545b24af995f2 0x894116833099a7)) (q (w 0x8041dc857e99ab 0x13e427986ec99af 0x336e12d81f499b3 0x2e2a66ec33b15e9) (w 0xe3465f4b8b8612 0x180c30582fe99bf 0xa8408d82d699c3 0x339663a855699c7)))) (q (q (q (w 0x6fa673c0450775 0x4c41734ce984be 0x584055816299d7 0x47c0938cbe99db) (w 0x33c6530854299df 0x2d4e1718b5305c9 0x2df233ec0f30cf9 0x3cc0b14cf38d12)) (q (w 0x33de08d848499eb 0x277617583a513b9 0xac1d04cf98b06 0x155c0f1855499f7) (w 0x33f6075815a83c7 0x33fe09580e302bd 0x16ce27d811b0b65 0x340627d8b830909))) (q (q (w 0x36c26484d10dd9 0x115464e40db8cbe 0x138422a8b74993b 0x34164a384909a07) (w 0x184a683c0d119a5 0xc1c3584d098c8e 0x343663e8d0b8606 0x225445b888b10fd)) (q (w 0x2f0e0288bc29a1f 0xb2a688c0510779 0x191443a4d1381ea 0x1e0c3204d158c26) (w 0x46c19e8b83115a 0x73c3524d1789f6 0x158c38f4d1983e6 0x13ec5c18d01115a))))) (q (q (q (q (w 0x1c7e08d833d1a2e 0xf2a68dc0d1129d 0x19024e2c543138a 0x167443a4d1d8686) (w 0x1e0a3f5cd150fd6 0x1740b04783915a 0x34561c8846890eb 0x33da582c0bd1609)) (q (w 0x4340a14cf789f6 0x13fc2e5863a9a3f 0x3441c8894e9a43 0x15c32e86b49a47) (w 0xeea692c27f00b2 0x132c2904d27809e 0x34ae33286a09a53 0x102e20584110795))) (q (q (w 0x1aba0dfcd2b037d 0x1f72208c341066e 0x139c5c74d2b8d96 0x3e44b64d2d8c9e) (w 0x34c601381969a5f 0x159a699ca850e7d 0x19c67e4d358bea 0x974131856699fb)) (q (w 0x98e079815e84bb 0x159e0f481c90425 0x11923f5c7eb10f1 0x134a1f8c39707e2) (w 0x402269c6a90e26 0x1aa654d8aa90052 0x1c4e190864f14b9 0x21e631b861b0c75)))) (q (q (q (w 0x255a31ec33d0c79 0x193c1bd4d3781da 0x1fac52a4d398642 0x186c55d82e494ab) (w 0xd440e182309a77 0x1fac17282e7069e 0xd1e30f83469a7b 0x18fc209861d07a9)) (q (w 0x2a6c3bf4d3f8c82 0x139c3d3477f8efa 0x139c3d54d4190b2 0x70c1714d4390ba) (w 0x180c2aa4d45838a 0x35262c585549a8f 0xd7a53fc11f14fd 0x14f46a44d4b8302))) (q (q (w 0x8c63f582309a93 0x1c8a3a6c7eb0e99 0x1fac4c247238fd6 0xc5e3f58316930b) (w 0x171a189c7eb0625 0x1fac53345c78fd6 0x25d63f5897494cf 0x264a004c7eb0011)) (q (w 0x1fac41849938fd6 0x90e3f582429063 0x3a53ac7eb14e9 0x1fac009400f8fd6) (w 0x2b463f58ad08027 0x2b8256fc7eb15bd 0x1fac1484ae18fd6 0x28d63f58a348523)))))) (q (q (q (q (q (w 0x20da385c7eb0e15 0x1fac5af48378fd6 0x30b63f58c2c96bf 0x3082144c7eb0511) (w 0x1fac5654c218fd6 0x32863f58ca09597 0x3342638c7eb18e1 0x1fac4e04cd18fd6)) (q (w 0x1fae3f58cb29383 0xc84659caf11325 0x2a60b280a89a9b 0x325a6a7c8dd1369) (w 0x70416648c5918a 0x4c3684d51838a 0x188c62a4d538012 0x27e414482430622))) (q (q (w 0xc8469c88ff0502 0xdd41a7828891ff 0xa244194c5586f6 0x20ce62a831514ce) (w 0x7ca69cc53b0a89 0xc1c35740dd81ba 0x3443fd4d558606 0x16ec2ae4d578f12)) (q (w 0x120a6adc5991ab3 0x14ec2a34483875a 0x1e4406888029abb 0x1ddc06b877c9abf) (w 0x49c2414d618d82 0x70c4fa82e68907 0x246e096891a93eb 0x358e141828d0461)))) (q (q (q (w 0x26ea6b2c11516f9 0x74469e4d6783b2 0x35ae29d81f29ad3 0x6ac6b6c32718a9) (w 0x1e5c69b87d49adf 0x91431c4d718fae 0x39407b86f4848b 0xa940544d738eee)) (q (w 0xc1c0e582bc8153 0x35de02082129aeb 0x354a6bcc2b11819 0xd3c1184d53801e) (w 0x315452d8a669af7 0x35f61548c0c98ab 0x35fe606860b0ecd 0xb8a3bfc77f0f01))) (q (q (w 0x193c47f4d8183fe 0x360e0e08aa891ff 0x36161908a311229 0x35ea2a5c5b70a95) (w 0x2bc447f4d7b86a2 0x86c2cc81e69b0f 0xe4c66f4d898426 0x2fc067866699bf)) (q (w 0x362e4ab87a8817f 0x36364ba82690425 0x1ca446e853b07e1 0x15a4372817c87e3) (w 0x356e0e08d5a9b1f 0x1f1a512ca2508fd 0x28926c8c1c5181a 0x164c6bf4a258756))))) (q (q (q (q (w 0x16642dd8d469aff 0x356c3e74d479642 0x33240f382149ab7 0x260c67486409b27) (w 0x36560d18d6c99d3 0x365e64b88d90ba1 0x30ee2ca8c3b0afd 0x36663d780cb0f25)) (q (w 0x1d5a6cdc0b912ad 0x34ec55847f58fea 0x1d8c296852b0a86 0x26240ad815f0e52) (w 0x289423f80550e0a 0x14ec15483ab0722 0x112c3fa8d7d10e2 0x34fa558cc1710d6))) (q (q (w 0xfc445b86670686 0x1c7438d88e3007a 0x218c4ed84cd164e 0x1fd46be88711562) (w 0x1ebc6cc80d50186 0x112c41c886b1b36 0x30e05c8c170a12 0x183c22f83db17d5)) (q (w 0x191c30985950a7e 0xaa4230861b17e6 0x1d8c60b847d13de 0x296408488891312) (w 0x5206ac35b0172 0x4b4094870f13b6 0x1e94065878888bf 0x34ee4ed87ac97d7)))) (q (q (q (w 0x3545f9845f17d6 0x222444a871b1b36 0x25dc52c81d70212 0x14241ad80b90186) (w 0x20145f988028187 0xe1a061c0c301ab 0x117e29f860f0166 0x29623a9ca9b0ea5)) (q (w 0x271e15489c71a7a 0x1d4e4bb81d70ea5 0x1dfc06583210f39 0xb2c4ab89c70ea6) (w 0x1d4e05c82d30552 0x19560d586551ad9 0x3523bfc4af1659 0x134a061c0c30ea6))) (q (q (w 0x190420b84b707d6 0x1d8c0cf819b08d2 0x26241a1869d11ba 0x286c444870d0e0a) (w 0xb9c41c844b0212 0x5ec15485130a12 0xf1c234475383fa 0x2d3c34588dd0282)) (q (w 0x424444870d0e0a 0x34e21e3c4fb0896 0x1c1443581c90e52 0x22246b389bb0b6e) (w 0x130c08a832d18e2 0x21c41998cbd1416 0x13ec1e38d7d05d2 0x20ec0fe875310c6))))))) (q (q (q (q (q (q (w 0x3b407280f70f26 0x1f4c1ad80c312ae 0x1d4e2848ab0878f 0x112c4ed84cd11e9) (w 0x105c2fa83ec8f3b 0x67c4f783470c82 0x1a74394876306c2 0xc040e482530db6)) (q (w 0x132438687051312 0x222416582cd12ea 0x14241a181151436 0x305c43587530f26) (w 0x218c3e988390552 0x36321f6c7af0f3a 0x72449a4753858e 0x1d4c6b389bb10d6))) (q (q (w 0x21c4030891b03fa 0x3c40708d7d1076 0x1d4e3e9844b0fea 0x59420b8031197d) (w 0x67c23486410036 0x23743b181410336 0x1c144c4868b0d3a 0x222426884c90e1a)) (q (w 0x14241a181151436 0x1ebc1f687530f26 0x20e4061844b078e 0xf1e0e882c88063) (w 0x4e21f6ca0f0201 0x7dc17182691aee 0x1e423a9c2a9062e 0x24404347f597e6)))) (q (q (q (w 0xf542698679169e 0x99420b837d07d6 0x67c2348641096e 0x23743b181410336) (w 0x1c144c4868b0d3a 0x142450d88890e1a 0x191c25740918896 0xccc04887f489a7)) (q (w 0x39409c802f14ca 0x30c23e810912ae 0x23d60188d3702f6 0xd54404838905f1) (w 0x7f44e380e501ee 0x221438382e70386 0x20261ad82a911ea 0x1d4e07282c70ea5))) (q (q (w 0x5438783431899 0x75c094812d163a 0x25ac4f748f592ee 0x14fc307861b0a12) (w 0xeea558c2a9182e 0x185c2c0864713e2 0x2cc55885950c26 0x42423e84610272)) (q (w 0x105c1be8cbe8167 0x11a4320801b02ca 0x1d8c0a0819b033e 0x2624345869d11ba) (w 0x1344264870d0e0a 0x14240488a1b1112 0x1fd438180b3005e 0x112c19982e112ea))))) (q (q (q (q (w 0x23d415482cb0212 0x24606180311012 0x7dc0ff85b508bd 0x75c0488a6505c6) (w 0xaa460b89770596 0x1e74323885e8123 0xf841ec83dd0c2a 0x4b4078814d002a)) (q (w 0x24405583ed0156 0xc4061847d08c2 0xd546a240919012 0x244115822f0167) (w 0x2c7442f409186b6 0xf841ec83dd0f3a 0x59607880e1002a 0x183a1beccdf08d1))) (q (q (w 0x74429f80af14aa 0x1be44dd8d670202 0x7f44e3816512ea 0x35f438382e70386) (w 0xaa406184610122 0x283a018c8090062 0x4b4080409181e2 0xb2a0b2c0ab0006)) (q (w 0x237468a43ed92ea 0x35ea20bc8890e0a 0x23744d2445f83a2 0x16d628488890e0a) (w 0x4e2404c1090896 0x11f44048d7b14ca 0x1d4c4dd8d6703a2 0x1d4e07280ed08fa)))) (q (q (q (w 0x1bba3cac7950f71 0xc5c0fe89bb08be 0x1d4c442870705ce 0x255c07280f70f2a) (w 0xc415480c302f6 0x594048883a88bf 0x2a6c23e84610156 0x35a44dd4091905a)) (q (w 0x20b404887538642 0x305c2da40918552 0x4e22dac1090896 0x16d464880ab02ca) (w 0x2cb20b2c47d08c2 0xc8437c8101029a 0x11840b28a9b0156 0xbe411840918122))) (q (q (w 0x1bbc0e8853f015e 0x25d437c89bb1ace 0x1c1c4428d7d07da 0xaa417381fd0386) (w 0xc422f80910ea6 0xc606a80c30552 0x86a048c64718cd 0x8c414680af99ce)) (q (w 0x1d9c13a86e50846 0x182c17485950d3e 0xdf2061c2e7055e 0x1654309414d91ba) (w 0xbe60ea89d082cb 0x15f21bec05b0ee9 0x7e410d43ed8baa 0x159c6cb445f8506)))))) (q (q (q (q (q (w 0x112c61188710e9e 0x2c8c2f845678506 0x1d3c43885d519a2 0x38416681c9041e) (w 0x19c030883b055a 0x25d418c82830ace 0x17ba2b3c7d308fa 0x18bc14185b58bae)) (q (w 0x18441d46f992ea 0x13ec5c188888ea7 0x133448e87ae8f2b 0x192c2b348098986) (w 0x217e19d88bc8acf 0x22f622588c51369 0x18fa42fc85f1031 0x186c1a5850912d6))) (q (q (w 0x277a462c12517c6 0x1dd446284c300b6 0x6cc6cc81250f26 0x218c47f81ab0362) (w 0x231641687d30896 0x262440487631321 0x13ec1998889164e 0x112c14a864d06e6)) (q (w 0x2c9a404c87b0642 0x202441648f58896 0x217c0928809918a 0x155a42fc0311032) (w 0x28b2462c5bb0b32 0x2744118491d865a 0x23fe0d888fe92d7 0x25aa4c8c3db0a21)))) (q (q (q (w 0x99c4ba8c1f1492 0x2eea4b5c219043a 0x326c37b49a58b3a 0x23064608612938f) (w 0xc5c11882ab1629 0x2ac63e88556945b 0x151c2a18cc116b5 0x1ca41f8866b1506)) (q (w 0x21fc382870911ba 0x112c1c8886f0a76 0xfc65f8886109f6 0x2c8e58e859d0b2a) (w 0x7ec10c80611875 0x2c74591897f07e2 0x35441688a4b12ea 0x30742bd4b2388fa))) (q (q (w 0x8041c283dd0712 0x55c49f821d0432 0x2fcc1f885950c2e 0x2c8c58e80f101c2) (w 0x2c8e5f9886887e3 0x9ac5e543f187e2 0x7ec305857d1876 0x28b61968a2d162a)) (q (w 0x28ca5ddcbf3102d 0x36a4f1c9e31266 0xf344da840b0032 0x225437386ff1352) (w 0x47c09387270e5a 0xeac49a874f0a8e 0x21bc1c8844b0a76 0x2fcc0e4813d17e2))))) (q (q (q (q (w 0xc442f83f11776 0x7440e08a2c81b7 0x2fcc430440b8b2a 0x237c4da4935963a) (w 0x26a626689db11bf 0x24d4516c44b0f5a 0x36c23e840b17e6 0x217c591885f07e2)) (q (w 0x292c315855681b7 0x24fc4b543f185a2 0xe245e0462b83b2 0x41c315806700c2) (w 0x118406d859b03b2 0x7a410c40db90be 0x236646c8550926b 0x1ea24b5c59d194d))) (q (q (w 0x2e406589e3065a 0x2f044e384689783 0x5941c8844b0f1a 0x36c3fa49c78c8e) (w 0x332c1664bc190be 0x11a42a180b90b6e 0x72426188dd0e52 0x2dbc3a788bd0e0a)) (q (w 0x14ec1d58bc10236 0x217c2258647138e 0x21824e3c39101b6 0x154405f840d18fa) (w 0x19ac39b84690796 0x1c1438481f111ba 0x46c5b788bd1b2e 0x2fb443783ab0f22)))) (q (q (q (w 0x2eec4e384af12d6 0x112c23e84610722 0x36c42f803117e2 0x25441968a30917b) (w 0x217c45e8b2292a3 0x155c01587d0917b 0x134c30947d18ab2 0x118445e859b0c2e)) (q (w 0x36e06d885f08fa 0xece1d981f10bf9 0xb4415581d10461 0xc5e18b85fd8596) (w 0x24d242fc11b0f29 0x112c3a78d970392 0xc441487f0917b 0x3014232403181b6))) (q (q (w 0x1cdc3b189f281b7 0x172c23f87091312 0x18521d8c3b10a0e 0x141e5f788610956) (w 0x1be23f8c4ab1349 0xa5443d46f98872 0x28cc1958566926b 0x1424444870511ba)) (q (w 0x1841c445678896 0x166431588c500ce 0x1f424d2c1d9020e 0xeac438853d0b1e) (w 0x2e2452487d0938f 0x284602d8a109463 0x188c11889c107d9 0x23746034a338c06)))))))) (q (q (q (q (q (q (q (w 0x112c64b874f0e0a 0x151a5c4c53b0722 0x1ca430084690572 0x358c05742b991ba) (w 0x35fc157869f0846 0x24c2057c1ff181a 0x2e44d04601839a 0x2eee2e485809343)) (q (w 0xafa5e0c1ff0185 0x7fc61d4c05915a 0x21c260fc53d180f 0x308e0f481ff0ba2) (w 0xe1246cc8d910fd 0x35c3ce4c4d943e 0x1afe22586be98cf 0x336466088971111))) (q (q (w 0x3643d8865f18fa 0x21fa44bc4cb018a 0x2346225839111a2 0x87410c82670411) (w 0x32941838a1c84cf 0x30e619d8c3898e3 0xac441d4c9189fa 0xa241b58c60994f)) (q (w 0x266c21b88d286d7 0x68c0d687af0eea 0x2d0e5a187ae91a7 0x14da65fc27306f1) (w 0x249c5c54cc1887e 0x22ec4c5875a99bf 0x262e19d889c8eb7 0x21ba69cc1091111)))) (q (q (q (w 0x336269fc59d0b2a 0x19543d44cd98d46 0x1e9a32ac1650f8e 0x166c30c4d459b2a) (w 0x20443e28d449ad3 0x33f46538c0c9023 0x2eee1d28bba99fb 0x218c6a2c64b10f5)) (q (w 0x23444b08a249adb 0x234627d83910896 0x1d8c55685f91ae9 0x172c41686710572) (w 0x1c3438289890b9a 0x236432684cb098a 0x167c29d86bf10fe 0x20e4018844b10e2))) (q (q (w 0x33f22fcc3910a82 0x259400586bf8252 0x17e42c986570346 0x118423e8513095a) (w 0x112c27e89a70f5e 0x22f22fcc0311ada 0x289446880550212 0x22f627d83910896)) (q (w 0x2d3c0d084370ee9 0x20b4084812912ca 0x1f4c23e864d015e 0x2f2c35f896491a3) (w 0x234432b81a306d6 0x1ebc45e887103fe 0x1f4c22584fb134e 0x118423e8513095a))))) (q (q (q (q (w 0x1e4c0188d6d0bf2 0x1afe41488188bf3 0x287443c45f98bf2 0x262426184cb0ec6) (w 0x21c41d5887f11c6 0x29f42dd859911a2 0x195c18083070606 0x20e41ad80370686)) (q (w 0x1ebc230847d095a 0x218c22584fb134e 0x22f6326887a90f3 0x351443c88d1905a) (w 0xc443586bf0f26 0x337c36145f98bf2 0x103c1328aac8d7f 0x1a743b1819f0c82))) (q (q (w 0x22241f3870d1312 0x13ec2258b4f170a 0x1eba132c34314fa 0x324440c440f934e) (w 0x238e637875c91b3 0x2222300c3990c01 0x158c674476b8ed6 0x225445b85770c82)) (q (w 0x1b2c32e89970d42 0x24c438086f7039a 0x49c19e844b08d2 0xc22b1c795023e) (w 0x17e62fc85091a0e 0x3372350c0d116c9 0x13943aa47958612 0x49440c493189b2)))) (q (q (q (w 0x33f4512887092c3 0x17d406d49a780aa 0xe442fc89ef0c36 0x17842c04a258896) (w 0x30843ab848d1992 0x12363e98cfd0b26 0x237439487631449 0x142444487051312)) (q (w 0x105e22584168bc3 0x139c19382950809 0x2e406b87af12b2 0x1c1446e8d150362) (w 0x112c2f0882d1112 0x15043c985f90062 0x56a2f0c8630a12 0x25844d3cc5d134e))) (q (q (w 0x69405c85090896 0x4241c880d70f5e 0xc43c988630bc2 0x30343058a6a944b) (w 0xeac17488710666 0x22dc23f8c23074a 0x11a437b88950e62 0x424535c44b0722)) (q (w 0x28942f0850912c2 0xdc18382648bc3 0x4a4256896484cb 0x144c23e846118c6) (w 0xc406b87af0172 0xf4401a83ca895b 0xe444da8437112e 0x1c2446e866b0896)))))) (q (q (q (q (q (w 0x1dd441c88890e0a 0xc406b87af0342 0xc446c8417095a 0x1ebc49a8958882f) (w 0x222438288dd1336 0x105c41684ad8896 0x14243c985f90062 0x1a540ce44178bc2)) (q (w 0x21413d816b0da6 0x73c32f86af0d1a 0x48c183830314fa 0x6843ba80370686) (w 0x31463387af1072 0x2e4042cc6301b2 0x144c23e84610247 0xd5213dc0310212))) (q (q (w 0x188c3f582e5044a 0x206426186350c0e 0xd0c09283011516 0x1f4c018827b006e) (w 0x9ee1ad81090bf2 0x31543d784cd11a5 0x1f4c22588191b2a 0x42413d882d024a)) (q (w 0xc428485e1082e 0x1d6a13dc7930bf2 0x180c46244178756 0x1a3643d85e19636) (w 0x218c06b87af09ce 0x286c261868c8d2b 0x218c3ab81db0d2a 0x21ea346c7931032)))) (q (q (q (w 0x269c34ac38b1a8e 0x35c3d784e7034a 0x1d6e40c844b0172 0x286c23484c30d29) (w 0x222438288dd0eb6 0x1e4c431868d0896 0x17840ea87ea8d1b 0x21c23adc5bb1632)) (q (w 0x1bdc2e9889510fe 0x35c21c84670bd2 0x136427287af0eaa 0x16ec3ad84c309ce) (w 0x1f4c225887b0b32 0x218c40c868d0212 0x17e401885091872 0x90a346c27b10d6))) (q (q (w 0x1fae4ac83270502 0x1ebc06b869508d1 0x9ec435844b0fd6 0x222438288dd0062) (w 0x17e44198819024a 0x20b43e987930362 0x1a56431868d0a12 0x1a5426184e71685)) (q (w 0x6c44198819024a 0x218c346882d0a12 0x1e4c2fc87d30062 0x21ea34ac4fd0d1b) (w 0x42409147eb9206 0x1fac2618b27197a 0x118401b83430602 0x17e4018844b08fa))))) (q (q (q (q (w 0x1a34289827b10d6 0x3312091c7930d2a 0x10b4388887b052a 0x237427e871d0a32) (w 0x36543d7899b099a 0x12b234ac7d30896 0x1a5440c84fb024a 0x21ac3468123105a)) (q (w 0x17e4018879304f6 0x9ee2848cd28247 0x48e018812301a2 0x17042fccd7b06e5) (w 0x1914430468d852a 0x225e09186470d2b 0x99444b48d989fa 0x1924415803117e2))) (q (q (w 0x27ca4b0c1230c8a 0xd1c6528307143a 0x1d8c01b8343150a 0x22544c487370e36) (w 0x29044d3c47f0e12 0x1f3c40b8bc110de 0x19145f8844b08fa 0xc446c88970246)) (q (w 0x192441589610212 0x258244bc1230c8a 0x1e4244bc897024a 0x216a283cbf30a0e) (w 0x23660b286190956 0x48a4b0cb1d10b5 0x3444f9c8970a0e 0x34fc3094a1b8062)))) (q (q (q (w 0x28941d589a6944b 0x225c0918bf10896 0x286c4d3c5090062 0x2ab669f88d89437) (w 0x2c6e5f98c5b10d1 0x269c50d827b13e5 0x13ec1c88562934f 0x237439480da8ac7)) (q (w 0x325c5c487050c36 0x27ce29d83910896 0x1ca415c861b01b5 0x4540a140db91ba) (w 0x316c58e88588573 0x2d0e25786149437 0x36a408c8111045 0x204206dc53b0722))) (q (q (w 0x198438280db18b6 0x13ec22583ab10fe 0x10cc66c4811944a 0x1ccc1e5887f01ba) (w 0x289606d86e10e0a 0x11f423088111685 0xc444b85070a26 0x256414a88688a0f)) (q (w 0x1f3a408c8230f4e 0x2042411c1c1118a 0x259c38280db18b6 0xc444b844b0cc2) (w 0x4944f946618756 0x256414a886e9023 0x1c1446e899b0f52 0x209453984fd0902))))))) (q (q (q (q (q (q (w 0x594018844b0cc2 0x198628382d3112e 0x2316257896b0f21 0x144c23e84610cc2) (w 0x1324054814c8cc3 0xecc1d8870d0e0a 0x4941a588bb13c2 0xadc22587771ac2)) (q (w 0x1e341d58bf10062 0xa22054c89702ca 0x6ac048837b0c46 0x1e043c480a9064e) (w 0x225c28386610ef2 0x225c4088a1a8123 0x141c33080910062 0x198444b816512c2))) (q (q (w 0x46c35040918122 0x4f42898b428153 0x2a20a6c46108fa 0x2a601880910a12) (w 0x11fc38280db1635 0xc428483ab0896 0xe4450843b3912e 0x20dc6558771022a)) (q (w 0x1f1c40986550c26 0x2d0c0b2844b104a 0xecc230847d027a 0x24644b80910152) (w 0x1fb4054cb490fc9 0x141e13482428767 0x145a32acb1d0fc5 0x16443f6466191be)))) (q (q (q (w 0x24430987e70d43 0x21fc06d87048ee3 0x24427d83b30896 0x2443bd86550ee2) (w 0xece19087d481b7 0x1f9432ac39113c5 0x24123b8c44b0faa 0x200c16882cb0a9e)) (q (w 0xecc30987711692 0x264c2958a5c8ee3 0x32cc3ea478d8642 0x188c15589fa9023) (w 0x200c57889f90462 0xdec13488111692 0x5541d9861306ea 0x2443b8877b165a))) (q (q (w 0x26bc04887d901b6 0x11843bf40db8122 0x144c06d813d08fa 0x61e0c3888882ab) (w 0xece32486a10c25 0x1f9c3eb83ab13b1 0x61a350c3b301a2 0x1da402d81150a12)) (q (w 0x1a843d987e3106e 0x2d243f6418781a2 0x1f8c30a878d0d43 0x61c32487d50f66) (w 0x36e06d809102aa 0x556284834b0ed5 0x61e17189b716a5 0x24604880db0fb1))))) (q (q (q (q (w 0x22244c487631555 0x1e3a06dc09109f6 0x8443f4414d829a 0x1eac0d1895902b6) (w 0x21ca108c0b901ae 0x2da4433476b9692 0x184c108876b0ee3 0x19242d585a70896)) (q (w 0x2444138649029a 0x268206dc0db0212 0x1dac43386550722 0xc842d585a70896) (w 0x209c32480db1002 0x12ac59640db8122 0x219c62d87e8829b 0x169c225821196d2))) (q (q (w 0x1e3c06886490b56 0x350c6c24655829a 0x112c10880b90196 0x1e3c32485ab0b4e) (w 0x2002108c85d029a 0x36c42e82110caa 0x2732048c091104e 0x24206dc0910b0a)) (q (w 0x1914415409198ae 0x552048c0db0122 0x13343d740db824a 0x84646981a302ab) (w 0x19560d180ed148d 0x1fba3b5c2a101b5 0x20623bfc0910246 0x1fbc25681251066)))) (q (q (q (w 0x1f4c22584fb0422 0x2f74161870c895b 0xc04533888901ae 0x25641bd81250f5e) (w 0xa843f78509052a 0x1f4c2c28a351032 0x21ec04887930362 0x2443c984ad10c6)) (q (w 0xb0e3bf8091117a 0x4246be8b871031 0x13ec26687ef11ea 0x1f4c32a87af0896) (w 0x1f4c3f788ff10c6 0xb0c402887b0c9a 0xb0e048879310e2 0x12b649f82890435))) (q (q (w 0xb2a32ac8290fad 0x21dc161477f81c2 0x1c450242c38122 0x13f41084071830a) (w 0x84622581b110c6 0x8443f7893506f5 0x21ea3d5c0910f26 0xc42c3886b134a)) (q (w 0xb0c3d588050fde 0x1eae048879310ee 0x21ac43d82751299 0xa242c2858706f2) (w 0x201410887ef0246 0x1eac18a832114ce 0x1f4c3c988770586 0x84604888bd0122)))))) (q (q (q (q (q (w 0xb8a161c11b1011 0x7fc61387ab9af6 0x16bc31b48098552 0x142468382109023) (w 0x20966138d7a9027 0xb12413c1f71b25 0x204c40248679386 0x175453348138122)) (q (w 0x2ac46ad48898bd6 0x1c0e081c70f8a 0x22ee56b8290912f 0x842469c1d91461) (w 0x2443f788130586 0x84440488188423 0x234c435858710e2 0x11843f781230b0a))) (q (q (w 0x1f4c43b88130642 0x246048882d0122 0x17542e983e30461 0x180c31086230652) (w 0x8c2108c5bf0b82 0x2b0431c82c38b82 0x202631a86030c46 0x274a409c5d70bd1)) (q (w 0x7a45dd48d391e6 0x16dc1d289c491bf 0x2b0411848f3885a 0x31d247ac6030c46) (w 0x180c2aa85571912 0x165c2dd8645147e 0x27cc29d8a2491ff 0x16142c887e70756)))) (q (q (q (w 0x1fa4322844b0c26 0x24d616983910fb6 0x11a4380868b0571 0x1dec225839101a2) (w 0x24d649a87e3163a 0x24d43eb8c910121 0x282420b87e6927f 0x1f5c150893f0fc6)) (q (w 0x2a43ea8091126a 0x24d62c58b46882f 0x355220bc4170fdd 0x13b4318493f839e) (w 0xfec3cf494d8b86 0xcc6178833092c3 0x205a4b0c9610c61 0xe845c649a19922))) (q (q (w 0x27424d7c0030743 0x2e2a122c5c5048a 0x105c3f649c58542 0x3ae0758980882f) (w 0xafa469c8d3118d 0x9c33f435d86ba 0x15c624e8570804f 0x340a33fc2a9187d)) (q (w 0x192c63b49818932 0x274e24e8cfe93a3 0x25c2411c1c71045 0x7144fa49718702) (w 0xc5e6a8831693b3 0x8422fecaf10bf9 0x193434642118b22 0x262e089898a8d1b))))) (q (q (q (q (w 0x2ba3c6c64f0f19 0x192c37c40af8b26 0x2786196890c8df3 0x154c5bf80031605) (w 0x181c31b860d08f2 0x3ec16884eb0596 0x161c2a849e3865a 0x27ce1908d868aa3)) (q (w 0x27d619684e714b9 0x27e642d879d0f51 0x35c458e879d0fc5 0xadc13d877b1052) (w 0x28b443049fb882e 0x28261248632940b 0xb0a502ca0510d1 0xb0e31a86390c46))) (q (q (w 0x16ac3b84a11930a 0x269a2d3c9a70b4e 0x2dbc1e18771957a 0x1bdc37e88950e56) (w 0x112c1c88d15140e 0x4b460f43c38236 0x16c0a34a079782 0x16142cd85a69437)) (q (w 0x13ec69c45a78896 0x1f3c40b88611782 0x2254322864710de 0x34542c386f70c26) (w 0x2442d3844b08fa 0x11a41e28936944b 0x1c1444a88dd0e36 0x13ec503886f10fe)))) (q (q (q (w 0x112c23e889710c2 0x2442308b490b4e 0x169c30b84af1646 0x2442308a2508fa) (w 0x28945918b49102e 0xf1604885a71a12 0x269c44bcbf310e5 0x1e221e2c091078a)) (q (w 0x24de5f8877d0ac6 0x1ffe3ff8c091005 0x1ffc2b186951559 0xf1449b8bf10b0e) (w 0x1cac3b8809104f6 0x112c1c88d150dfa 0x2d2443245638122 0x268443046959812))) (q (q (w 0xb4c04887ff0d2a 0x265c2b086408d2b 0x1c344c486cb0ec6 0x200c43084fb0aee) (w 0xcf434a83ab17e6 0x27ec2b18091078a 0x13ec3ae8aaa8ac3 0x16ac400885d17b2)) (q (w 0x112c2b089a70b5a 0x15864fd83c50122 0x1ddc12984e71421 0x180408f8b8b196a) (w 0x295c4cb84830542 0x19c444a877d0ef2 0x1bdc46c87910d96 0x112c68a85870e02)))))))))) (q (q (q (q (q (w 0x9ec5f880910b4e 0x47e3238513078a 0x1bfc6a384c31169 0xafc49786bd0716) (w 0x1e4415088ff0602 0x112c230877d0f16 0x27a43c789a7023e 0x9ec1e285610c8e)) (q (w 0x47e04889fb0b4e 0xfc430b815709a5 0xf1631581d918b6 0x24743d68c0913f1) (w 0x87c39f85490392 0x132c353874303ea 0xe9c1df85f50a2e 0x251455588f10c82))) (q (q (w 0xe4427d879d12ce 0x1c7437e872b116e 0x24419e858711ba 0x345437b889506fe) (w 0x3024430437f8896 0x23141bf885b077f 0x11f451285870786 0x1cac3b8809108c2)) (q (w 0x112c1c88d150dfa 0x11f41e28b230122 0x342404885a708c2 0x2444fd85a7023e) (w 0xdfe30382ea823f 0x9ee08f827b0f25 0x2cca1e1c6030c6d 0x345453586f70212)))) (q (q (q (w 0x105c40c83f18896 0x1faa241c11f0a12 0x2a2c18084c310f2 0xd0c2848863006e) (w 0x21ac20b827b1032 0x2014048876b0906 0x108c693427b823e 0x134e0be8569015e)) (q (w 0x11a4261838b1a8d 0x21fc38288dd08ce 0x11f432584d310e2 0x206428487d30896) (w 0x1dac241886b082e 0x21ec13d811f100a 0x554337427b823e 0x305c6b389c7065a))) (q (q (w 0x11841f8886b03b2 0x9ec08f84fb0896 0x47c40c88630fde 0x145e08f87ee8907) (w 0x1fbc08f850907e1 0x24c21f8c11f1032 0x7646b385e10df2 0xfc443585170fa6)) (q (w 0x120c08f881904f6 0x20ea08fc11f10f6 0x221c48685fd08be 0x20a408f427b865a) (w 0xe440928566823f 0xfc632589a510d6 0xd7a22fc95b0d01 0x32c3cb448391a6))))) (q (q (q (q (w 0x152605c89570a2f 0x1ddc27d84cd164d 0x2e44ab844b0a92 0x1f5a2a4c10917d6) (w 0x15863bd809110be 0x2e44ab854914b1 0x1f8c2b0809106b6 0x1e9a2a4c11f082e)) (q (w 0x1c6c4ed8d8b0e9e 0x30245a48481112a 0x4244bb81c90896 0x1586048835b14b2) (w 0x120444a871b1a75 0x34dc22585030ac2 0x2441ad8a590212 0x1a6442c45618172))) (q (q (w 0x1c3c33f85090686 0x4a409685610f4a 0xd6c69b8a590212 0x47c05c8091082e) (w 0x15263f786550a92 0x1dea2b0c31911b5 0x2e44a885178a2e 0x2c7420b8549023e)) (q (w 0x6c46a644178a92 0x105e20b87ee8a93 0xcf42e68aeb0671 0x15de3228bac8ac7) (w 0x47c20b8bf31abd 0x16ae43989a68b4f 0x184c2d6c5850b3a 0x180620b80910beb)))) (q (q (w 0x21bc5e0810904c9 0x11f440b88610f9e 0x1914048841717e2 0x180432288730c02) (w 0xd1c63886408c57 0x1d8c1a18037150a 0x259c44a89890e36 0x18ac1d5886109f6)) (w 0x19140488bf10896 0x300c76b0c02 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,207993875794555023565875363844),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,702641815212294172),(14,792726454290980997),(19,108313439338637),(24,6235476935654773530676),(27,53330676514869),(36,13825794191),(38,999917878961823879),(49,62870046267194771252543621),(56,47189744013587044282383003896950980625),(60,72845344589573134576918664),(62,108313439240333),(65,47522051017481406482645613344060481540),(66,12455143119164968473845502400601206454938570888197166422220821),(72,5839167552),(84,136905372270692),(86,102265387180181),(87,72846303991414398502846614),(89,864793395318866083),(95,15089819494548301324294),(96,123160269398222),(97,616563962926232836933973983382),(105,8781695141205171814550),(106,12080980020),(109,47834460512306),(110,886453928013460644046087569431),(111,1116979029519540358),(117,66497856775238581711151237),(129,954862087519273109),(131,1031423831812808851),(143,5839167508),(145,9150346227178059522133),(159,1400649722359873544),(166,136904298733721),(170,1116978476005171285),(172,8265100717857529208985),(178,140754200354985),(183,66196437058138960729112723),(188,544759510679549845812714553484),(190,1071983720276615337),(195,633894820470041541673359917224),(222,30225580658762184805892100),(223,32040297616812779986280454),(231,1823994134176776196),(240,1031423832416747653),(241,71335183677961894102401192),(242,2542568099300901199494519804879232591740412044),(243,1026919682631049348),(249,886453928013460644046087569414),(250,1648378493358686254),(258,819750800968704134),(259,1035923583082487942),(260,1035927981531652230),(264,9261387053816468004961),(273,32038784983802034472189980),(280,102266259734690),(284,200118431744049),(289,9445723861023284641954),(290,9445777926762090168493),(294,8744747577974843482260),(299,1720545485649223727),(302,13208337187768711503919),(305,7969952790685863182469),(306,262472607989742584118135660566),(307,70126183859670450447646854),(311,125355601207437),(317,614091105826284892410797523080),(324,869296994543542434),(328,1085473625552068770),(332,9445818439364976574609),(346,837769598330101906),(348,153937466564628),(353,9445818454208383664290),(365,2398355982998929981462),(374,1396149423549374502),(375,128106796458149),(380,1044961022799356073),(381,100067639189659),(392,1031430430090764457),(393,869298643609600157),(395,815247201408360596),(404,9187550532977523703905),(408,7084410015749225414812),(412,11437445232199360462895),(415,886461786031288140784655122479),(419,25636356155),(425,12886466742),(427,8301904127414055993492),(430,19647332235247982129578004),(437,77680605177708426292412578),(446,136349105725449),(447,1130507972356915350),(449,887298196832829572),(450,896305396087570564),(451,950348591616016516),(452,124804368744580),(464,574473397570472581673432449156),(465,125358017388676),(472,3837386685927465279550),(473,136904701386920),(477,117661570228358),(478,126457663250566),(479,136904701640800),(481,129757607592124),(482,75264192591702843997986985),(483,846776247694762153),(487,3837359668177857462280),(490,15053020595190753755202),(492,923326993851793540),(494,932334193106534532),(496,986377388634980484),(497,119860593524899),(502,8892375605650314879142),(504,5030634336813305654301449136021559),(506,126034501605920164077404172),(514,633897844075997771393242734740),(516,13208337187768711651407),(517,616563962926223829734652092569),(519,74959156637158852818255925),(520,1819512527936544812),(522,108211847831768195333365839),(523,11275001941),(538,1585320400853245969),(546,77380144799411771630887057),(559,1265541735216627734),(567,636371306339849828376350466217),(577,3468280653922062213140),(582,23386791817769652182213566523249622117312646815878),(598,8560158547195238596744),(604,126941712488478997090025498),(617,72846304058985436283216034),(635,193520556793885),(643,9445723862673290305698),(651,756690509506453525),(660,1126023616867565729),(666,123709488275604),(671,15436906723),(676,77379665184049909915254937),(677,13135149190774270754852),(680,1612349146651205719),(688,125356876406952),(689,3800452653286959759407),(690,1153054010523426989),(691,2854832985567462696439116885927113957378129942),(692,1040457421293019305),(695,131407277514886),(696,999917329071923353),(699,136905372786904),(723,1121495273463013461),(725,8855198320898054201409),(726,9187527980335105744961),(727,1080994217999302828),(728,131404324577447),(729,3579060199205053530137),(730,77380144848943670346776751),(732,110025384135141628253405252),(734,8892375604550803300525),(739,105015844151461),(744,1612345298226176038),(749,131957436039342),(750,131407076245678),(752,8892362091552495181988),(762,9445854454961077395521),(764,77378373745326066140283042),(766,846776247426293908),(768,1121519458356731957),(786,1017933926738911410),(798,1720442135247331383),(812,5571380636553549897766),(813,2810165),(814,1769950938648330244),(815,1787965337157812228),(816,30528956037008634526974032),(817,1751958533056086060),(818,1769972931565568044),(819,1842008532686258180),(820,13134568226422340083780),(821,3481929),(822,180871340654600),(824,3547445),(825,3579091736498750930969),(828,3350799),(829,6494015113553259995281),(830,8301994206003068993669),(834,3449113),(836,3514649),(837,3547417),(838,72846525257770440561336482),(839,3350811),(840,3514653),(841,3547421),(845,3514655),(846,3547423),(847,1071984270166614182),(848,16711983272),(849,3252519),(852,64080189707046046227693714),(853,1783483730447679532),(854,14942340130748496445506),(855,1819512527466643500),(856,1842030525603495980),(859,11252991316006586122306),(861,11363577184513824161817),(863,11474257655553352679453),(864,810733700538114069),(866,3137847),(869,3547447),(870,210014103674935),(872,92368775725188),(877,3547457),(878,3318109),(881,3837359668177857445896),(882,131957435981998),(883,3514697),(884,1026900988382969956),(885,954843394345042004),(886,14610298737421724516418),(887,864771401797632064),(888,131951194325124),(889,819735405523927094),(890,684627416702812184),(893,3449173),(895,3514709),(897,131403921899695),(899,100617462079638),(901,77380144655275139454468253),(903,1008886589873487968),(904,136355080085673),(905,8412728728486946447528),(906,810728206269186100),(908,657604719426961424),(911,36876037964422370969444377),(912,3514721),(913,1040435979809554582),(916,3416421),(917,3481957),(920,3383655),(922,3449191),(923,3481959),(924,2109620688359891957056469400207368),(927,4021795574921199894572),(930,1153054010456604885),(932,1837529677708247086),(933,4381525415373278522137955332702352),(934,4422080338314117699579800034803847),(936,118209782243481),(937,9150346253019401756804),(938,136354073264332),(939,1116993323170717828),(940,1860038328989499414),(941,596756318240751955725606207638),(947,8560329705973257527465),(949,47834460512309),(959,846776247694598291),(961,115767265224433358701256726),(966,68917073730254266416038050),(970,2398324456702160904214),(972,574455261395439747099699593254),(975,9445858997602831007948),(981,7121267469051774681250),(984,15089819494550180372486),(990,77380107919436072361828500),(997,8855301951524280041616),(998,549495783079452719),(1000,8560320698774942154901),(1006,1396163717603188789),(1016,1121528813467279513),(1017,226505905651804),(1018,136900540301336),(1023,136901278089268),(1028,633898146455076184830179205282),(1032,75566719190011379015188652),(1033,77380144848956864553672879),(1034,1261037034399662085),(1037,77380144799411771899838671),(1041,15369314467),(1042,7121303500598176719010),(1043,574473093752453557095543177385),(1044,5839167543),(1047,3210012724991399206932),(1048,77378373745326065200660625),(1049,9445602261084029599904),(1051,1013416031312691345),(1053,136349240836228),(1059,981901280825409620),(1065,136904768676053),(1071,3579060210200840953881),(1075,1265544484197007380),(1082,7969714099905612619911),(1086,175926223011895),(1087,1540287703718486098),(1088,75567014373941497767108661),(1089,3579091732646768836616),(1090,104465887043734),(1091,846776247090651269),(1092,5192893616968946868773949726392482),(1093,210013029818430),(1094,1265563178176659478),(1095,3468379737509561810952),(1096,436896997308571656),(1097,1540284404713701401),(1098,3383639),(1099,16711491691),(1100,3383607),(1101,2287643992258225815572),(1102,3136225745947647483926),(1103,1261055728110739476),(1104,7047444454062500708488),(1105,103366241173637),(1106,1265563178176757782),(1107,1589822349669490710),(1108,1544786353395785750),(1109,136349710622855),(1110,1540282755446104086),(1111,9445795936212126179476),(1112,1396149973036736534),(1113,1396163717401862197),(1115,3383679),(1116,8892344075504718184593),(1117,77380144817410225342914722),(1118,17249009857),(1119,11363568183911840456729),(1120,136904767701056),(1121,8117540287063797440665),(1123,2398355985748044693524),(1124,2251609940124593083105291987853375),(1125,1589822351347335190),(1126,3137889),(1127,495449291633590334),(1128,17249009728),(1130,176478126587984),(1131,29319919473864323361112112),(1133,1026924081684324520),(1134,3416405),(1135,1044962114592628775),(1136,3579082728199984545812),(1137,1724932539460239410),(1138,227056533880894),(1139,194071185047614),(1140,194068164886588),(1141,25692699239112873404039188),(1142,14094852763866106617878),(1143,67076719509569),(1144,1720442134173589559),(1145,71636566447463096424087620),(1146,75868987556423628141985954),(1147,495447640419844144),(1148,8560320698774472663204),(1149,1860038327513047062),(1150,3837359667078345834564),(1152,46732935602201),(1153,1153054011127726268),(1154,140753327587507),(1155,1080948033208352820),(1156,262470492037476332793191841836),(1157,968374537145360519),(1159,117110606307475),(1160,62870636653085369849487502),(1161,9445818439365111021737),(1162,1153058958325850293),(1163,990910129817165977),(1164,5571186955378340601876),(1165,855784545856987271),(1166,99516809453721),(1167,136903627808961),(1168,972894631594533012),(1169,103366375415956),(1170,188023401275417),(1171,3416373),(1172,1153054010523623612),(1173,1153054009516851357),(1174,3579091736498750930966),(1176,136354543149262),(1177,2924885),(1178,1085497268072390820),(1180,8781695141206178586793),(1181,99517748977812),(1182,855784546259771542),(1183,2150098845719558045365482201071620),(1184,140752253845613),(1185,13171443699621292458022),(1186,210013231210558),(1187,116010759012502),(1188,999920078253867162),(1189,9445746397715736690893),(1190,1153058958929928349),(1191,15384967400829514850324),(1193,14094852755069543628822),(1194,1013428677710069908),(1195,100617461932180),(1196,1153027619291373721),(1198,1396151622304153638),(1199,226503757905980),(1200,9445858997602831007953),(1201,972861641278545941),(1202,614083548232077333611588821138),(1203,1540284404713799750),(1204,3449175),(1205,136905372663977),(1206,8449599696438547349637),(1207,21475369008),(1208,32039670540121858879045636),(1209,117659019255903),(1210,103915996954786),(1211,100617461989524),(1212,141303955521560),(1213,175926222970928),(1214,77682671420237205743247529),(1215,16712081640),(1216,123709488275589),(1217,1396149973036736550),(1218,103915527094429),(1219,194071990353982),(1220,3514711),(1221,382841706145816601),(1222,153933305774085),(1223,1121515618522431574),(1224,122609909481677),(1225,77379665039928123897168032),(1226,100617461932165),(1227,1396151622304178214),(1228,124259512500402),(1229,12544222866021097578525),(1230,1040437078246555702),(1231,136904768659609),(1233,3579091739246523301948),(1234,1085493416425758873),(1236,3726679199887645098013),(1237,1153058409375523029),(1238,1400671166997774358),(1239,574473397570472581673432449159),(1240,136904768675993),(1241,238045945298952),(1242,1531279404817883218),(1243,1153027620096827559),(1244,141303956242496),(1245,103366375415972),(1246,153940822007828),(1247,3579051200253008257044),(1248,1040433780048076967),(1249,2531609),(1250,11363577191111229612061),(1252,17249018024),(1253,124258908332187),(1254,16712007873),(1255,92368640614409),(1256,1085495068646285488),(1257,968391028141875336),(1258,1265562078530797588),(1259,12544222866021097775172),(1260,117660026429592),(1262,846811137941312940441556729943),(1263,27808430166937916458303496),(1264,12147990675),(1265,14295670941),(1266,2398355979149095649300),(1267,1153058409375506585),(1269,972895731307806868),(1270,12544240884268098887705),(1271,210014908899393),(1272,69823731201487537983512728),(1273,1013416031178530976),(1274,9445759910161537106077),(1275,16711950549),(1278,7822122132367738052740),(1279,140754200305879),(1280,3579051200253008257049),(1281,3800421106097120772104),(1282,8855464099251397255253),(1284,1153058956178202789),(1285,12886466733),(1286,1121523316177813670),(1287,117657945956485),(1288,9445818454207444041885),(1289,136904298913985),(1290,8302007728900404797638),(1291,1117010917370028164),(1292,8302003222551192674454),(1293,153933305774097),(1294,33551491928950896100589612),(1295,109413689344135),(1296,3394583752915957219336),(1297,3579051193653321211912),(1299,77380144799408473029337248),(1300,1071983720075149383),(1301,100617259638807),(1303,9445602264932722991264),(1305,75868987556423627403763874),(1306,1085473625350619296),(1307,1040435979809603759),(1308,1032498818955718821412696924228),(1309,68010268703105347361185942),(1310,103366240837765),(1311,1153058959735431356),(1312,131955757473863),(1313,1153051259596873892),(1314,1044962122310688903),(1316,124807187701924),(1317,124806717800596),(1318,9445746394416463446176),(1319,1067447680156934276),(1320,8302021240249378193558),(1321,105565935607982),(1322,9261089783251350077590),(1323,1396151622304178198),(1324,864791745917010068),(1325,9445602261084432236694),(1326,9445759907413227905192),(1327,1153042463503786149),(1328,2924825),(1329,954848893111279751),(1330,104465887043719),(1331,106115557081250),(1332,1071984270167023814),(1334,7969952822021810364549),(1335,1130533264211607716),(1336,210029672849463),(1338,869296994543485073),(1339,14647012062339038109700),(1340,1130522268155822230),(1341,1116998822943662096),(1342,53332421550142),(1343,1396163717401862163),(1344,1396149973036507155),(1345,1531277205727518788),(1346,193520556793941),(1347,140750105714781),(1348,153937332346899),(1349,3579091739247865479188),(1350,140752253845691),(1351,8117540287063797440645),(1352,14942159953224739758086),(1353,6896281739058667973788143892611076),(1354,53199119357155448965939336),(1355,170427993727001),(1356,154489571754046),(1357,106115154485396),(1358,13134568226422474448964),(1359,210013029539887),(1360,4462662491399397460933783316537352),(1361,4021809092317285990449),(1362,26125523834746536901935366280785028203013233229828),(1363,119687567288490562035482690),(1364,106115154485412),(1365,25636462686),(1367,990910129817288852),(1369,1720568579890094159),(1370,887312492832915590),(1371,12101532540045589946385),(1372,8523251546600273993878),(1373,210019539697758),(1374,1603340298196131908),(1375,210014103388219),(1377,9445602263833748308143),(1378,74961592143371466979074180),(1379,2398355985746165415956),(1380,136354274590877),(1381,8707854090377985540253),(1382,210022760923230),(1383,8296213658008639173179419511619590),(1384,633898146455076184830850334882),(1385,8412688192243149996164),(1386,1026939476591943827),(1388,193520556802127),(1389,8412562074958963245224),(1390,1085494517078286505),(1391,77380476912842898882805922),(1392,1026940575633998021),(1393,14942340134597927993410),(1394,14610298741271156064322),(1395,3579091735398031007769),(1396,1121517267924459668),(1398,1121528812125200541),(1399,193528878342238),(1400,12617949347),(1401,70126220933327874010955926),(1402,2398355985748178911254),(1403,70126220951332925597876358),(1404,549710667369995814319500083332),(1405,60479649620016),(1406,131957436063918),(1407,3468280650073100206105),(1408,1396161518579933209),(1409,130307430326404),(1410,28317776302989068642130713966038496449290116964356),(1411,193520556703823),(1412,855784546461147305),(1413,12544240884268098854917),(1414,140754200223897),(1415,193520556818449),(1416,515044718053547161499015979150),(1417,1540298699438800983),(1418,846776247694631065),(1419,16711950552),(1420,1126032413833306332),(1422,16711950489),(1423,1013428677709955220),(1424,1153058959735431388),(1426,1860038328989663254),(1427,3579091739247999860758),(1428,7969817696441138839687),(1429,1540298698834763798),(1430,16711876801),(1431,3579091735398031007764),(1432,3579091735398031204381),(1434,16712081624),(1435,7969961814377993674887),(1436,126458804101254),(1437,69521204589670402033369222),(1438,1035946675980648595),(1439,972865490711117959),(1440,1126025815689494701),(1442,140754200436967),(1444,16712081637),(1445,1121526065091354820),(1446,972895731307823254),(1447,436896997979987990),(1448,1540287703718486038),(1450,549492487162134590),(1451,1121527164602982497),(1452,140754200355045),(1453,4021795574921199894565),(1454,272378244514564324466885181462),(1455,77378373745327714468077713),(1456,814621372041491893030451060804),(1457,1013430876867567764),(1459,1153051262080164028),(1461,1531279404817883156),(1462,3579091739248268337174),(1464,1126026915805282482),(1465,1387141674270367764),(1466,990910679573217413),(1467,3394583752915957235732),(1468,3579051193653321211926),(1469,16711950551),(1470,1261037034668236822),(1472,11843246591219194896409),(1473,12654903331561725681686),(1477,11363577191111095369757),(1479,1153051261744455837),(1480,1153058958325850269),(1481,71637304411861567680061588),(1482,7010555477762455486575),(1483,1126029663510429853),(1484,1950091627557437460),(1485,77379554490087314904318097),(1486,257522057164172478927826354196),(1487,972895731106570390),(1488,8302007716801951219860),(1489,1121518367436087446),(1490,3579091739246523244569),(1491,972894631594926228),(1492,7969880736940317376645),(1493,1914087020935282696),(1495,1153058409308528856),(1496,238047958835225),(1497,999917878962176135),(1498,8191327264457945718919),(1499,1121518367436087431),(1500,3468267139274218094614),(1502,1121528813937500375),(1503,1085495068914892964),(1505,972895731106242695),(1506,633900564196007928050386378900),(1507,132507057561732),(1508,153933305790481),(1510,972894631594533017),(1511,118211795460249),(1512,140752254034108),(1513,9445858986602882359442),(1514,1130525566757953671),(1515,77379554481080115649847449),(1517,968373436022988947),(1519,8302007728900203028615),(1520,123709756727450),(1521,1126023616666280117),(1522,549710667370013849059780083844),(1523,140753327849683),(1524,1153040266158547149),(1526,136904701575337),(1527,140754200436905),(1528,67),(1529,16712081577),(1530,9445818463007429746864),(1531,193520556802135),(1532,69521425955105635693084806),(1533,999919528296767638),(1534,8560329682331811217544),(1535,1085493419378966716),(1536,16711876713),(1537,140754200207513),(1538,846844077627690166491336065044),(1539,75264155684703895750516870),(1540,16712081639),(1541,1013428677710069956),(1542,1040432131183288470),(1543,959366238378950809),(1544,972885831676248197),(1545,123160269275341),(1546,9187564042126399799464),(1547,1031424932129874068),(1548,15237433991081509568534),(1549,815235655193903188),(1550,131957436039345),(1552,633898146602650137418580377757),(1554,136904768757973),(1555,869295345544569001),(1556,1085497267333898397),(1557,21475369020),(1558,9445858986605231325346),(1559,1080985410160762901),(1560,792726454291046533),(1561,8302034750497363517593),(1562,14094852756718811070486),(1563,115465033783040500491018262),(1565,75264155684703894810968198),(1566,3800484194429417340950),(1568,7969961829224420925593),(1569,13134550210374361849892),(1570,8560104494653659848837),(1571,869295345141883030),(1572,227055460048958),(1573,436899747094577172),(1574,7342628397935618048132),(1575,65289927183388373549236359),(1576,136904298913945),(1577,116010624778388),(1580,3800484196078684782614),(1581,140754200338601),(1582,6752269527285920596103),(1583,574474002033391384641664237702),(1584,104466155495590),(1586,9187523506980572004504),(1588,1130524467044843668),(1589,1153058957856047261),(1590,9445746396616225054880),(1593,7969754636150751002757),(1594,116561924366501),(1596,132504910045341),(1597,636366469308212113727013699720),(1598,123314344747336099095494722),(1599,140751784026269),(1600,11363649242107861958661),(1601,140752186679453),(1602,136905372467264),(1603,1126026365982359730),(1604,140751247286460),(1605,9445759907413831942276),(1606,121510263562405),(1607,1540287703248216083),(1609,8560113501852780404871),(1610,954862087519248519),(1611,1540287703248683030),(1612,131951059804241),(1613,27716673591),(1614,123709488275652),(1615,1720563081526566937),(1616,1013429776952729733),(1617,9445858997602294005933),(1618,193520556818509),(1619,1116993324915409028),(1620,119311306506264),(1622,8412580093755452072068),(1623,141303956013140),(1624,1121528263173898264),(1626,30830043577577798159613956),(1627,12876304794493026664514),(1628,2150165702038314504837535380291612),(1629,136904567357609),(1631,9445602257236141539471),(1632,77380144799410672119685280),(1633,999917878961954963),(1635,77379960327461936544841884),(1636,1044931881915957381),(1637,140753327849651),(1638,954848886466486293),(1639,77379554481079565961142425),(1640,71939646596761015184359593),(1642,864795044384989340),(1643,8560329705974398263431),(1645,1648378493358686257),(1648,1022421581635739802),(1649,11437373172956055117849),(1650,71335183677961896250147013),(1651,117661570228361),(1653,968374537145335961),(1654,972865490711109768),(1655,2150158273491163044391432973639684),(1656,10367556615365907464260),(1657,1932073379146440726),(1658,7969952794534355206277),(1659,12618009843414642122777),(1660,56829324605287432133439569433671221335),(1661,116561924366485),(1664,3579060201954503745558),(1666,8191327264456335212694),(1667,423386199433322521),(1669,15089914069593136472110),(1670,17614238568164229386743457245607403566),(1671,1860043277261791294),(1672,126457663250599),(1673,959370086871089305),(1674,1531279404348096532),(1675,4058720593213074628633),(1676,59485062437019034444379789088444694532),(1677,15384967400829514850329),(1678,210014103650369),(1679,1261038133911388179),(1680,1720442134777831503),(1681,15385039467769401614361),(1682,163422896224259102404061036553),(1684,1585320400853270605),(1685,1950106471769759797),(1686,129757473153181),(1687,8449599696438547423365),(1688,66498188942734347585355909),(1689,871542734464543411328028000300),(1690,13208422760010325221414),(1694,869295345343234198),(1696,1026942217787015196),(1699,9445818459158333653161),(1700,1085497268072390852),(1701,11806335077677747380245),(1703,1878056576125411410),(1705,119860593524904),(1706,14905446628856040955950),(1707,8264952076524132671509),(1708,1085495068914647204),(1710,13134550211474074664996),(1711,1080962876816662549),(1712,810733705034899477),(1713,1085469776657326242),(1714,1261055727976554521),(1715,1031427681043259561),(1716,1153058409174204585),(1717,886453928013460645695355011078),(1718,17249009760),(1719,77379554359464781218594973),(1721,6678405983748827086872),(1722,11363649248705133297709),(1724,1040432130579153043),(1725,869299743725289634),(1726,1040432131384615062),(1728,1040435979809603753),(1729,106115154485411),(1730,1153042463839395988),(1732,596741507091464576815783280772),(1735,8855477612800871088297),(1736,824251651481321574),(1738,77378373722800370482389145),(1740,1116978479696093205)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2678281,get4 s2678281 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2678281 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2d243ff85870ff9 0x180440080311006 0x169e2d38b1d082e 0x2444b58c010b55) (w 0x105c23e8461095e 0xc62c380308b57 0x2814437840b1239 0x118423e83c512fe)) (q (w 0x102e20b85a70b56 0x102c439803110d1 0x11f41e2897f056e 0x16b420b85a708c2) (w 0x17d2018c091082e 0x105c04880310c8e 0x11f408480848063 0x1e4c43b80b908c2))) (q (q (w 0x99443184fb01a2 0x217c4ab8818810b 0x47c05c87931b32 0x25d42fe42658062) (w 0x20e443b8084878b 0xc408f809110c6 0x27844438752810b 0x1eba13dc32d04f6)) (q (w 0x2694435827b1352 0x47c05c844b04ca 0x105c09185850122 0x214402886310ee) (w 0x216018887b0062 0x123466485e50a65 0x308405781ff0eae 0x192c27381a50fa6)))) (q (q (q (w 0x178401687568123 0x161c435875b1a8e 0x1f4c62e809110e2 0x192c0d284e70b0a) (w 0x2443b588188123 0x1ebc43b812308fa 0x2e420b808501ae 0xc408f80d10f26)) (q (w 0x246018880510f6 0xb2c40c829f01b5 0x47c05c832d12ae 0x35f2057c0910062) (w 0xfc42b388190212 0x161c43883910c96 0x21ac43b8123010a 0x2bc6cc8417134a))) (q (q (w 0x21ec0188091023e 0x182c17240318062 0x24619e87d6810b 0x172417583330c81) (w 0x4242bf85810c16 0x22dc4b38481074a 0x3082057c4fb112a 0x192c41185bb09ce)) (q (w 0x47e06c893e81b7 0x48e4ba8a8d0461 0x1fba132c6030c69 0x454452427b8c8a) (w 0x2acc46442eb8572 0x3294555888b0c76 0xe042fb87250eca 0xfc601887de8703))))) (q (q (q (q (w 0x114c08788a50285 0x105e44681428817 0x39e07384591241 0x112e3fb89f70ff5) (w 0x2e3a229cc090fd9 0xa423d448d89d6 0xddc142824288f7 0xdde22987ee8487)) (q (w 0x114e0e281c305cd 0x1dda2b3ca75013d 0x139442345a798d6 0x141c1bd45ab89b2) (w 0x1654632450786ea 0x16b6018847d1096 0x7fc2af8d910185 0x1a2c3928bf68bc3))) (q (q (w 0x179626181150286 0x1654603804f0ecd 0x332412481e68beb 0xd8c4154601842a) (w 0x9e40a186890db2 0x18dc17183330c02 0x17d4301860b0a7a 0x16545f985e10212)) (q (w 0xe02315c1ff08fa 0xe0627d848108a2 0x1a043458895105a 0x179431581150286) (w 0x1d522f2c3770abe 0xbaa315c4db09d2 0x8c232ac2bf0bfe 0xb8c178866f84d2)))) (q (q (q (w 0x17d4120860b038e 0x7fc2ca85e1042a 0xc0427e86548cff 0x1a2415c45e58bca) (w 0x18022f2c5e50d7a 0x1e941b18b9704f2 0x2b1c34483090db2 0x282c0f3867f0286)) (q (w 0x14f41718333141e 0x17d408486030c16 0x1f0c41085950186 0x11f42d685e510c6) (w 0xddc06a837703fe 0x22dc2e488ec8187 0xe9438d8581112a 0x35627d892d0a3e))) (q (q (w 0xe02108c2110c69 0x50c340868b112a 0x203c403855f022a 0x191c0b240c38186) (w 0x17960ff8c5e8b5b 0x1f4c40483011855 0x19fe1a184828cab 0xae41758c490d01)) (q (w 0x16b441683430a12 0x1a562ca8c248573 0x30e1bb82b90185 0x17ca15cc64902c9) (w 0x10b443d82950d1a 0xae43e981ff01aa 0x17c29e85e481ab 0xdbc0db84ad104e)))))) (q (q (q (q (q (w 0xc9c192831514ce 0x1f4c0ff883301aa 0x22f423e82b910c6 0x164c43d40d58572) (w 0xae408a80d50d33 0xc944138a6681ab 0x1384404829509a6 0x1c0c37244d38c9e)) (q (w 0x994303857d0ece 0x329a353c1ff0c6a 0x24f41718cc90082 0x299c1b3836f095a) (w 0x7fc26986a7062a 0x1f4c327883309c2 0x212c06a86990572 0x356018847d0572))) (q (q (w 0x30c06a82b91031 0x1a7c4ee40c386ee 0x18ec19985c90b02 0x13ec05785f71116) (w 0x1d9a057c8b7112a 0x1aba06ac389070a 0x2caa269c3050616 0xb8a31dc9ef0a12)) (q (w 0x172419985830c16 0x1214476888b074a 0x1a6644a88b70902 0x222c2e48a2908fd) (w 0x1fd43c9447f8c82 0x23b2061c3770186 0x1a9e67b8c1911be 0x1a5641686951039)))) (q (q (q (w 0xc1c162823306c9 0x225445b86a68467 0x18fa353c4fb0236 0x1a02357c6cb0eca) (w 0x1be6061889f1936 0x1c0e30d84fb11e1 0x1dea382c6f90f25 0xc43c28c250b2a)) (q (w 0x320432d89668e87 0x97c2c08cb5074a 0x265c53f812703d2 0xa845f8855f14ae) (w 0x169a093c5c9067a 0x249c15f83010612 0x2d5c3c581270d86 0x1c0c44586410b92))) (q (q (w 0x1e1419e84fb0542 0x1d92093c5950062 0x1dec3c081271a56 0x1df438287430f12) (w 0x1c144bc80c30df2 0xae43bd40c38df2 0x30e37c87050186 0x10642238ca10745)) (q (w 0x28443cd412787ee 0x169e0e181ff03f6 0x2b840068d6313a1 0x15fc23c85d30776) (w 0x181431186210afa 0x196e2c984e10c06 0x2704570841d0b05 0x14cc19783f7024e))))) (q (q (q (q (w 0x18143108479080a 0x10144b0831b0c06 0xeea093c4e10a66 0x33546c746f9801e) (w 0x108c37c47038f36 0x27041cd857f0afa 0x1814311862108f2 0x33e237cc58f0a7a)) (q (w 0x180c303861b159a 0x186c44a88b71576 0x1e7c1eb89908e0b 0x1a041be81448e87) (w 0xe944ce85828e9f 0x327c242863b0b92 0x6a43a78895116e 0x49e08a8603024e))) (q (q (w 0x6a42248b250e9d 0x2584200853308f2 0x138409386310f3e 0x10842c14127822a) (w 0x180c3108511084e 0xcbc18d89c10e86 0x1ebc0938525080a 0x2e423e85410f7a)) (q (w 0x18d2093c4e10192 0x14f412287030df2 0x1be2200c58f09c2 0x115c5c9452589c2) (w 0x9ac522800f042e 0x5f46c785e50846 0x20642c7853d0ad2 0x18c44a6831b1382)))) (q (q (q (w 0x91420085250c6a 0x49c435853d0b1e 0x30c06480b908fa 0xe94668412789c2) (w 0x22dc64f84850b92 0x20b20bec115112a 0xc6c0be86d31856 0x196c31a8301065e)) (q (w 0x36c23e859309c2 0x138409385a70f5e 0x218c06180c90172 0x6a445c40db8a12) (w 0x3c0098382824f 0x5f61cf839b07c6 0x212a06dc0db0fdd 0x36e06d82458062))) (q (q (w 0x1802057c1ff015d 0x28442d385bb0506 0x1edc3cd84eb1842 0x13ac32a431b8b26) (w 0x2bc36987af105a 0x32443d85930636 0x9143f780db0186 0x15c1d6888e81b7)) (q (w 0xcbe6b680da8637 0x15f44c285df0c6d 0xe7e302860907da 0x13ac1cf84b11241) (w 0x11f40ff87d30f5e 0x2e440c85930a26 0x212c28986570192 0x36c19787ef0062))))))) (q (q (q (q (q (q (w 0x142434c40db8186 0x10142e28524865f 0xe7e69681ab0c6a 0x90a1d6c1ab0a0d) (w 0x65c126807d1af6 0x6ac2584243864e 0x181423c89210486 0xc9c275848d0c6a)) (q (w 0x20643e9884b0f5e 0x32405c803108fa 0x36c45e80db0186 0x90e08c831a81b7) (w 0x1c1206dc0db1009 0x262431d424d8406 0x295c36587650d92 0x1006416811b0637))) (q (q (w 0x2012202c11b186d 0xe7a200c0db0802 0xe7e27583270c9e 0x22a436587651869) (w 0xd2c27d811b19c6 0x212c23e839f10c6 0x193c1d6439f8062 0xe7c3f743ad864e)) (q (w 0x36c20080b90f5e 0x34c206dc0c30192 0x11d42588b030356 0x240c31a860508f2) (w 0x1ebc19384eb091a 0x32406d864d1096 0x30c05c803108fa 0x230206dc8050802)))) (q (q (q (w 0x22dc44a85950c76 0xe7c0578816873f 0x32b2057c1150b2a 0x1541718bfd141e) (w 0x17d40a2860b0a7a 0x165423e81ff0bc2 0x178408480db0572 0x11f40578681102e)) (q (w 0x13ec3f940af81b6 0x36c5f980ae873f 0x12945d787bc815f 0x2bc3f644018c8e) (w 0x20c2057c0db1812 0x29c2292c327034e 0xc6c41045a78eca 0x2bc3f1811b0572))) (q (q (w 0x2e406d840101b6 0x1b2c1c040c38186 0x157c4158a571706 0x254a1c0c2b90236) (w 0xcf452b8b830d8a 0xe043f6440189f6 0x30e05780db0186 0x13ac19382110919)) (q (w 0x302406142118c8a 0xc6c34a40c381b6 0x1f7c018811b0572 0xc405780db107e) (w 0xae43ef431b8186 0x36c18d8401103a 0xc406180af0236 0x19145f787d4815f))))) (q (q (q (q (w 0x2bc06d80c39006 0x14142288480815f 0x147c27b8aa681b7 0x2bc3c9431b994a) (w 0x302405787908703 0x42431d43818702 0xa7c19988c68a0b 0x7fc3ab8c0d05d2)) (q (w 0x2e407983090fde 0x177e1c080ef0f5e 0x1ebc3f781a512c9 0x1384253847508b2) (w 0xd7c19786d28bcb 0xb9c17181090666 0x179418487ef03fe 0x138425384750c1a))) (q (q (w 0x17960948d78865f 0x177c1c0832f10c5 0x296c5338506865f 0x1f4c41681b10c9e) (w 0xcbc079875709c2 0x2e8441645df8702 0x6c45d4463b894e 0x2c7c31d882d0eae)) (q (w 0xcbc1c084a70bbe 0x1f2a197c80510c6 0xa845cc45df9416 0x195438685a68cab) (w 0x19c3a945a78612 0x20642d387ae8cab 0x20ea2d3c0b901de 0x57c22c8c111156)))) (q (q (q (w 0xcbc2d38955163e 0x2622d3c381094e 0x193c28340998112 0x196e180882e8caf) (w 0x1d54310834b0c6a 0x193c29b8c6d17d2 0x2e441688190362 0xe0425384e1065e)) (q (w 0xe042d3863b0b4e 0xa843ca45a7900a 0x42407788190f5e 0x14244c484808c77) (w 0x112440c87dd0d92 0x129c197863b12aa 0x18ee2d381090702 0x206432b834b0cb5))) (q (q (w 0x52409d800d105a 0x138423e80b901c6 0x20641a588a88277 0x255422485090902) (w 0x129c197863b0276 0x20142d381090702 0xe0c605413b90c6 0x2400983e3070e)) (q (w 0x31b43a2843f001e 0x192c25384e10a6e 0x12063588748865f 0x1f8a2d3c3a31815) (w 0x4ec25489f717da 0xc4425813b8702 0x12ac5f687de8c77 0xc409d883f0c76)))))) (q (q (q (q (q (w 0x9b453344ab8702 0x11ca31dc37906f6 0x22fa32dc4db08ae 0x35941758683124e) (w 0x270c5b942eb8192 0x225460246958286 0x50c3418681124e 0xb8a358c1150192)) (q (w 0x16ec30046c58c1a 0x18062c989c10bd6 0x4946718cf30d91 0x4944d688b28df3) (w 0x8a41ac47038696 0x12a45964359844a 0x1d0e0028b028e0b 0x29615380a515fd))) (q (q (w 0x3c1c380ff08f1 0x5f41f180130012 0xeac38142a78b86 0xd2c37c47498fce) (w 0x1d3e3cb877b0df3 0x140c3a782110e91 0x225449287e68e93 0x4545be86811812)) (q (w 0x19623a7c7970ef6 0x196617182e503d2 0x1ecc3eb8d7b030d 0x30a431a85c10c0e) (w 0x1d3c2758211064e 0x180c51f42118e92 0x84660182108e93 0x2e423a7c867028d)))) (q (q (q (w 0xcd4582475389d6 0x19c467181431aea 0x1c3402c86cb0d16 0x46c1508485111e) (w 0x7940db43358756 0x18cc56f85c10bc6 0xb2c168860704de 0x184c148846d06e6)) (q (w 0x31fc4c9856114ba 0xc8457886151806 0xcba0f2cc851692 0x1814239426f8362) (w 0x158621385ee865f 0xc5453382910b69 0xb0e53382c28c2b 0x1cc42428a2b0ba1))) (q (q (w 0x21fa2e8c3ab112a 0xc84164475b88a2 0x1c0a3b5c1c1038a 0x2dd42d347038a12) (w 0x17404c45a789c2 0x2f5a04cc3e100bb 0x181c1644771894e 0x1dde190891503b2)) (q (w 0x2d9a3bec0ab01fd 0x181c19083c70b5e 0xe0a3c0c4e10f3e 0x9c071828500ba) (w 0x1d4c23a8b7514ce 0x115c32d86351946 0x2fa422387550c42 0x129c0d887710a6e))))) (q (q (q (q (w 0x169a02ec7d309c2 0x25845f4865b8c0a 0x13845e2478b89c2 0x2f9c605478f894a) (w 0xa9e270817d054e 0x3c3cac3e3070d 0x39c6978605129a 0x13840be82a71816)) (q (w 0x1e6e0d88a34854f 0x299a2b2c5650245 0x133c290479d850e 0xc8452e479f8866) (w 0x22a43c189528f4f 0x261a3c1c34b024a 0x1ede1b9851b0666 0x1352197c32f0c69))) (q (q (w 0x37424247cb996e 0x37643f83ab0bf6 0x299a1a6c34d0c81 0x2841bd837904e6) (w 0x1f761498069035a 0x11443518d210dd9 0x225443f80dd0bee 0x37645b8aab0e62)) (q (w 0x7040e1867b0e31 0x19ee0088007001a 0x244a38cc11b16f9 0x1fae19088250c9a) (w 0x15523f9c1d91551 0x31821fbc3fb07ee 0x2c4a3fac4ad069e 0x22dc44a89ef0a12)))) (q (q (q (w 0x299c1b38b088fef 0x1dac3da47fb8c1a 0x1e0e28487828ed7 0x2a741e583e90e7d) (w 0x1bd607e86f487d3 0x22541d58c8f1a31 0x297c09147b58e62 0x26340e747fd92ea)) (q (w 0x300c3f747ff9522 0x1914326882c9003 0x200c4dc88d09007 0x20264f387ee900f) (w 0x2024407c9c90fdd 0x168432288009013 0x25122d0c8090b46 0x1fb2228c45111c6))) (q (q (w 0x1f8c3f787d90422 0xcd2108c7d5100e 0x1f943bd89730ac6 0x2fc423e87e70fd2) (w 0x168410887e30542 0x1ed438d43358faa 0xf3c28f805700b2 0x198c35947b58756)) (q (w 0xcdc1a0880184fe 0x15141af83650396 0x18c431a85b70602 0x1f2c4b4875a866f) (w 0xd7c31f83090ebe 0x181c30d86590666 0x1c9c28d84c3066e 0x10dc06e86d30e36)))))))) (q (q (q (q (q (q (q (w 0x161c3da842f0866 0x1dec3eb89730a76 0x1f9c3f487e50fb6 0x8443f1803108fa) (w 0x1f5440783350b42 0x8464fb87ee81bb 0x37219ac9f70f25 0x300c3bd40dd8422)) (q (w 0xccc4af43378fde 0x34021b2c6590ba2 0x2bbc52e45458236 0x17441b283010e36) (w 0x13ec2a287d70552 0x7941d587e30fca 0x1fb406e83370fde 0x3763f387ed04f6))) (q (q (w 0x46c38f8b831655 0x84406e41e589f6 0x846269835e81bb 0x1fbc3228b4501b9) (w 0xc2401b40dd8fda 0x187c1a2863e84f7 0x28741c783e8866f 0xcdc44586410762)) (q (w 0x1c9c36f85870756 0xe5467743659a1e 0x15442e583e9071e 0x35d41b2875f0e6a) (w 0x343c35c86df0e4e 0x13ec19e840108a2 0x161c29d83ab0542 0xe3e68882e886cb)))) (q (q (q (w 0x123a0f0c0fd03c1 0x2af21cac4550932 0x174c53443b18722 0x21dc44b87e887d3) (w 0x1ce1f980728803 0x15f42bd80510409 0x8161368a2e80a3 0x2c4179818902e5)) (q (w 0x8bc0b941898c6a 0x18840c48bfa82e7 0x6265f084d90a62 0x136431885e30c31) (w 0x62442b88550c42 0x62601884d90a5e 0x206415086bf14ad 0x130417980ac87e7))) (q (q (w 0x1364310845712aa 0x25842cd87de815b 0x18c429786110bc6 0x188431a80ad1096) (w 0x2b60c484d90a62 0x6260e281c70c1d 0x2f4a0b9c01102e5 0x2ae411842f38c42)) (q (w 0xc9431a44519af6 0x2d424b83bd08a2 0xbcc00580b102e2 0x13641ef81ab02e6) (w 0x142c22d862117c2 0xc9431c41738c9e 0xef422885458b82 0x2c40b880b5092e))))) (q (q (q (q (w 0xf7c22382f30016 0x2f8441b845b07b6 0x193c28584d90a66 0x136432786211722) (w 0x5cc22d86210312 0x84c2a781e6816b 0x166c3f041718436 0x51c3418d23109e)) (q (w 0x184c31a883d0602 0x32402d885713ee 0x1fe43d1876f0f0e 0x188405a84d9122a) (w 0x5ce0d881b30c9e 0x6263d789f70f41 0xbce3c989f70f09 0xbcc358844b1009))) (q (q (w 0x18d418081890a12 0x188426c89150a26 0x5cc01881b10c9e 0x1f0441987e082e7) (w 0x5cc05a864f0313 0x1f4c41987ee8897 0x14ce41987de88a3 0x114458b84a513b2)) (q (w 0x2d409e84518c9e 0x5ce225803102e6 0x1e4c425826f00b9 0x2c74179405d8c9e) (w 0x112c018817300ba 0x6ac018818882e7 0x2d632780b502e6 0x1d4c05a87bf0a65)))) (q (q (q (w 0x193c31081730356 0x5ce4198992816b 0xc840ee8d7b06e9 0x11f422841899552) (w 0x1efc4fb87d285e7 0x2aa412687fc8897 0xeac438813b17c6 0x16c5e4888f0d02)) (q (w 0x6cc3ba84e10c9e 0x144c2848793022a 0x4ee22582f313ee 0x1f7a126c28906e5) (w 0x2fbc42442f38276 0x4ec179884b0c9e 0xa6c4db82e28277 0x7746bd83731176))) (q (q (w 0x2aa415483210c9e 0x1aa20eecd83106e 0x1384291883d1986 0x5cc4fa87130f1a) (w 0x4ec3278d8303ba 0x32745818b6682e7 0x4cc69e83250fbe 0x1f8415880050c9e)) (q (w 0x3fc4aa41dd8276 0xa6e22a84991302 0x1f7c27083ad0fc2 0x7760b9813b03ba) (w 0x6ac6448c6d07c5 0x327414d84e1064e 0x443e087bf0932 0x5cc0ee82f38c9e)))))) (q (q (q (q (q (w 0xa9a0eec0b50276 0x12644c08ac50a1a 0x2f92225c85708aa 0xa9c28683951986) (w 0x1f8422a84991302 0x7743ef864f016a 0x4ec05a817305e6 0x193c3f9844a82e7)) (q (w 0x27dc0b9813b016a 0xe564fb885683bb 0x32243c0444b8276 0x193c6c183210fd6) (w 0xd9c644801288a3 0x4cc66182e50a1a 0x35bc419829b0562 0x126464e845105e6))) (q (q (w 0x2d432781dd0896 0x212a0b9c1730276 0x4cc69e41dd96f6 0xa6e1548c270d52) (w 0x4ec0b981dd1079 0x2dc1a781768277 0xac422e813305ca 0x5de346887a82e7)) (q (w 0x1434248852b0c72 0x20cc5bd8a191a22 0x5dc31941dd8c9e 0xb9c1b381dd0c0a) (w 0x20cc5bd8c0d05ca 0x24f453341778c9e 0x28ec31a41dd86ce 0x181c30681dd0a52)))) (q (q (q (w 0x5de327883302ee 0x77615782df0499 0x9361b982ff0511 0x123c307856d0a7d) (w 0xb7c22489de85bf 0x92410a821300aa 0x35ec1b482e10b8a 0x18d4261852b049a)) (q (w 0x5d441986330a52 0x77408480b51ade 0x7412841758c9e 0x189c247838503a6) (w 0x7630285230a56 0xb8400e82c310f5 0xa241b983511af6 0x20cc5bd81750c46))) (q (q (w 0x4d43278d6f0d82 0x2d43278d6f02e6 0x108c13b401d82ee 0x123c1c28009084a) (w 0x5d627285230a56 0x14bc20c83fb0011 0x16fc43d41dd891e 0x2dec0ee850d0012)) (q (w 0x774035817083bb 0x332441d417182ea 0x1ac10d41dd8b0a 0x2b7443d42499992) (w 0xb7e1c88a9c849b 0x21c416f871110d5 0x1a0c3948249049a 0x122c0ee837d0282))))) (q (q (q (q (w 0x5d466585b702e2 0x299c3fd81f705c6 0x74192836706de 0x5cc0bb8109026a) (w 0x20dc14d81030d82 0x2d43278d6f1066 0x1f4c5bd813b08c2 0x108c2f7401d96f6)) (q (w 0x5c65bd87928207 0x2fbc42a401d803a 0xc442b80310c9e 0x1f8200ec01d0276) (w 0x7409d81738062 0x284c00e87ee8277 0x16dc334401d8276 0x2374394863908d2))) (q (q (w 0x5d600981048277 0x1efa0bbc1730fbd 0x14420eec7c10062 0x29345338a5b0262) (w 0x14c46368537088e 0x1e6c0d880b50c9e 0x215a05ac01d106e 0x12843ef824d8062)) (q (w 0x2c743278833016a 0x77205ac01d0362 0x7405a829b8ea2 0x2d4230805c816b) (w 0x17600e8b1d027a 0x138414d883302e5 0x740d8864f00ba 0x20cc0c48548816b)))) (q (q (q (w 0x193c02e84e10536 0x20f20c4c01d0362 0x193c41983f1016a 0x6c402e84e10536) (w 0x4c43a540b5803a 0x20dc0c480b50942 0x1384273829b1066 0x193c00e81b100ba)) (q (w 0x106400783bc803b 0x193c58687ee80bb 0xf8c1c18c9c816b 0x3284423800f0026) (w 0x14345cd41898882 0x1104618807e8537 0x299c3ee863b1142 0x19ec4ac8163064a))) (q (q (w 0xa4c034837b06f2 0xbce0d8864f011e 0x52c1de8a510025 0x36243008c95020a) (w 0x8944f984a104de 0x9d44ac8205045a 0x2d4327828106f2 0x13640ba414b8362)) (q (w 0x52c2238ccf09c2 0x128417981b113e6 0x193c05a828112b2 0x333c21f887a8297) (w 0x193c586814b09ca 0x35c4938b728297 0xa8416b86eb0d86 0xe1c00a871512aa))))))) (q (q (q (q (q (q (w 0x2cfc084812b0de6 0x128400e814b02ba 0xc044ac822b13e6 0xa041bc833306f6) (w 0x560d880b50c9e 0x81400a8c3118e5 0x12840d8864f0502 0x142c0564015816a)) (q (w 0x29343e98a66815b 0x6c43278b0d0942 0x2b458680150eaa 0x21ea00ac4a10c9e) (w 0x540d88a27161a 0x18c200ac64f0942 0xc09b40b594f2 0x51c00d846a8297))) (q (q (w 0x2374392868b019e 0x640a140cf8e3a 0xa241aa4175828a 0xba41738269055e) (w 0x51c0198a92840b 0x28ca134cb0b0286 0x6c4b8426f8b26 0x51c23584670066)) (q (w 0x3ec5b1401b8286 0xac409980b685e7 0x183424740b788ba 0xd3e2c6855885ff) (w 0x80c391827501a5 0x2fcc3ef4203844a 0xfee157829086d3 0x2122224c437079d)))) (q (q (q (w 0x2ac09c436986d2 0x11462ca8bfc8897 0x864649806701a9 0x325a233c5e503fe) (w 0x1a044938895117e 0x144606481430d06 0xa5414483110b3d 0x15fa188c2130432)) (q (w 0x772294c1c3038e 0xa720eec9f716f6 0x89c10a826700d2 0x8ac0e181c1001a) (w 0x128c59a87ce844f 0x1fc41b287c284cf 0xa763e487bb0f66 0x1c00880b30de5))) (q (q (w 0x2ce117822b001a 0x71416680311835 0x99c3e081c1001a 0x1bbc14e80b28457) (w 0x8ac38a82670f82 0x8be0088007001a 0x15fc2be85d30775 0x70c11787c70b22)) (q (w 0x343e98267038e 0x1f142cb8bbe845f 0x1f4c0e381c1045e 0x1f0c1b286e8845f) (w 0x1f2411381dd0b36 0xb4c13387c10abe 0x1c543dd86ef0166 0x1c00687d30456))))) (q (q (q (q (w 0x34368822f0022 0x2ce3bc8011000e 0x71c0e1800d1875 0x99c05987c70da2) (w 0x1c00887790fa6 0x16ec49a40b3801a 0x15c459c8492838f 0x77624e84550262)) (q (w 0x89e20483a90795 0x1f040188c030dd5 0x1c0088649161a 0x1f4c0598779001a) (w 0x8ae3b587b88167 0x2afa117c4a31659 0x4dc24b4267868a 0x142c26b8530853b))) (q (q (w 0xbce27182f2868b 0x123a1b2c9410a85 0x9c42ed4409893e 0x169226bc57f0af6) (w 0x138e2c1857b03fe 0x2eca299c50d1765 0x2f432e453f8a16 0x14ec12e833e8a93)) (q (w 0x2e9c177847684bb 0x12943c787bc85df 0xfa61da83e8867f 0x24b223bc02d08f5) (w 0x176a23dc4f9085e 0xabc11844f9844a 0x109c247454f9a7a 0x109c24a45518af6)))) (q (q (q (w 0xec0a244238846 0xed450a403b80ae 0x137e26f8cc08adb 0x2c605580b10325) (w 0x11a418085fb06c9 0x64e46e87291a36 0xd3a1b2c50b17f5 0x3a423a434f8a7a)) (q (w 0x324463457d88b2 0x128c5f645838542 0x80c37280d28b2f 0xc07f42038916) (w 0x16863be8ad281ff 0x345214cc1a70531 0x169646e87290b72 0xdca1e6c3af0799))) (q (q (w 0x299c45d43fb87f6 0x15c32f45b9850e 0x127424745d180b2 0x115424745e388aa) (w 0x140c68e46018936 0x16e632685b88c1f 0x275a308c3d71825 0x162c1f4438d871a)) (q (w 0x92e125807e87d3 0x186629e858f19ad 0x124a30fc34b119d 0x4cc17346278772) (w 0x1934161463f8562 0x19660798a6c8587 0xe1232ec6110745 0x18045db8ba30156)))))) (q (q (q (q (q (w 0x19a6281851a8c03 0xc6a07fc00b01fd 0x1804574467b95ca 0x180622a849b16ea) (w 0x11d2354c42f160d 0x9d42ed46b19952 0x14f42c782f88d7f 0x1526066854885f3)) (q (w 0x2ac00f80410dd5 0xbc4120866e8b1f 0x165462289768483 0x1e8a337c1d703fe) (w 0x1b063fc87870192 0x1b4608581110cbd 0x17fc2fdc5fb1739 0x71c3e746df88d2))) (q (q (w 0x116c4cc46e98382 0x39407b86f08dd7 0x1e1401887868ddf 0x936126884a8e23) (w 0x1c4e07180f307b9 0x1bd22e3c2af0b8d 0x6cc14d46f581d2 0x352464681c68537)) (q (w 0xef424947158b76 0x16aa1dec90b181a 0x8f403945ab89c2 0x8f607a86f480e7) (w 0xf1a075c1a101d5 0x139c093431d863a 0xf1e22d853e824f 0x18ea19fc647067d)))) (q (q (q (w 0x139c1d641c38386 0x62621d8188875b 0x313a21dc3b50aa1 0x16a4240453f825a) (w 0x154632686148903 0x32e21d3c3a708f5 0x114c10243e787ce 0x114e2948ad0840b)) (q (w 0x36020c9c0d10325 0x24378447b9af6 0xe1c62086f28a53 0x194c3094387870a) (w 0x140c30f45a98b3a 0x213c01888408c2b 0x51408b80be8c3f 0x10cc694463b828e))) (q (q (w 0x199c05f8d1e8de7 0x18ee31d805900ae 0x19342dd8a6f147d 0x1c7e3258b668deb) (w 0x18141eb8bd517f1 0x25c42e883cc8e47 0x113422782270dda 0x19640108c52879b)) (q (w 0x7fc3fa444f81ea 0xd0c2818b548e97 0x1d6e4658bf68ea3 0x18ec1ea477989fa) (w 0x10bc1d488fc8f03 0x51408880be8753 0xf5437685d1028e 0x10bc28f40bf9512))))) (q (q (q (q (w 0x1bcc35480be8f1b 0x96c2b540bf950a 0x45424246a984aa 0x93e1278a4e8f1f) (w 0x1e42061c0c31009 0x1dfa3cdc7ad0196 0xff403f477f855a 0x89414288a10142)) (q (w 0x16e446d829080ff 0x30a142c2950642 0x31a43a943fd8642 0xa84184835c8f73) (w 0x14cc007435d81ae 0x162c2de43c7878e 0x12641a245338a7a 0x16f6325894a868b))) (q (q (w 0x2e0c27d88ad15e9 0x189e09786268f77 0x21223e1c2a9181d 0xa141bd47c58062) (w 0x29dc57247c78642 0x1f7c4d587e08f93 0x82613682088fab 0x13ec59385f716a9)) (q (w 0x9a656c82688fbb 0x1bc23f5cab513d5 0x61a09ac1350266 0x28f4061418787f6) (w 0x1e8c01887a087f7 0x1fc656f80c28f47 0xbf423c874302f1 0x5e60ca8605097e)))) (q (q (q (w 0x24420b7c2b102dd 0x89457e85db0856 0xbf615a86ea832b 0x12fe2ed822503c5) (w 0x1d0e5ac8645102d 0x80c2f0c5f50bc1 0x14f40ff8cbb0ad2 0x2d243a187ed0b1a)) (q (w 0x15a6018884c8407 0x182c3b3848b0bc1 0x185c0ff82e305d2 0xe445bb45e18b2a) (w 0x35043c4883f1aae 0x34462545f58986 0x1d0c57d881c8e87 0x13bc0bd85f50f22))) (q (q (w 0x282c2d786370986 0x30c13c836b0482 0x102409a866f1992 0x7fc3e789b10936) (w 0x172419986130c2e 0x1afc21383df07ae 0x303408486090c06 0x9d437287670c16)) (q (w 0x4d62ca82030bc2 0x2042204c38110a9 0xf14164846d047e 0x191c3e784af0812) (w 0x182c09a87cf0482 0xf5c37287670c06 0x185c2f082750d7e 0x4d62ca82030c26))))))))) (q (q (q (q (q (q (q (q (w 0x282c123836d013d 0x79c17885fc847f 0x354055823f0462 0x85410d804100d6) (w 0x7fc3e781351992 0x1afc2158afd0c26 0x1b943b3860b181a 0x165410185e104ea)) (q (w 0x177c0128062826b 0x4b43a5821b01aa 0x119c2f2815102a6 0x1d9c3058c0d026a) (w 0x1afc3728afd0856 0x185c0ff87cf04ea 0x177a031c5e10b2a 0x1d2c10d80250136))) (q (q (w 0x17940a88153189a 0x26e0ff87cf08ce 0xe043c386c113c9 0x35613c85e10666) (w 0x2c406a8381103d 0x79c2288097012a 0x177c50580ab1246 0xdac0848a0f0272)) (q (w 0x9040ff85950c26 0x109404d85e10f9e 0x13c24583bb0832 0x2562ca86170bc2) (w 0x6e204bc9e11621 0x79c04b852d13c2 0x9241c2823f08f6 0x26c04a8cc9042a)))) (q (q (q (w 0x178430981ff0f9e 0xeec212841907ae 0x13c2ca86170916 0x18c49c80d30d3e) (w 0x205c2ca820303fe 0x1a0c261813a809f 0x1f82031c1471442 0xd4451b409596f6)) (q (w 0x13e02787ec812f 0x26e28188d512dd 0x30aa058c0dd0fc1 0x2d1402740d38daa) (w 0x174c1da858081ab 0x13c32280d4826b 0x35600282fc809f 0x176c57b83d7135d))) (q (q (w 0x2fa09dc53d0dca 0x3a416741538e42 0xadc1c04203855a 0x115424d8472847f) (w 0x1e444cf88488493 0x16544bf879084eb 0xbf629e846e85e3 0x9d62ca8c0904e9)) (q (w 0xc41b5cc0910a9 0xacc5b8427584ea 0x48408f42b38c46 0x19c452b82bd0582) (w 0x47e1508bf10d96 0xbc20a5c0050295 0x20fa13ac2750b2e 0x53411782bd8ad2))))) (q (q (q (q (w 0x176c02842f18e0a 0x13843c5853680a3 0xf163f580c28703 0x1e9a204c2750fd9) (w 0x176409d44518c92 0x4ee2c6804f05a6 0x30a233c8f9069d 0x305427c42cb8596)) (q (w 0x12a40bb446f83c6 0x122e2808c7c88f7 0x1022254c3910fbd 0x128c23d44098aee) (w 0x9d43bd82750812 0x1026004879484eb 0xe7a23dc33d0fb9 0x11dc629439f8d4e))) (q (q (w 0x160223bca8f01fa 0x3c29444f98772 0x11ee08d847a8a03 0x1402294cbed0fd9) (w 0x10bc46745018026 0x14a62bb85288a5b 0x119a2b4c1130289 0x2182233c58d0a7a)) (q (w 0x15de6048529093e 0x5943f042bd857a 0x15dc15e86470062 0x20fc2d687de82cb) (w 0x12941df416582ca 0xeca0b2c52902ca 0x278c06142bd8572 0x4f423e84af0767)))) (q (q (q (w 0x594289852904ea 0x15de4c78528877f 0x226423285ff12b9 0x1196341868111ba) (w 0x8dc12b82ed0445 0xfd445b897b06be 0x1c7438d86db0d96 0xf5437984330e4a)) (q (w 0x18cc2db84650c76 0x15ec0f484c30c06 0x27c42e9813508a6 0x1fa453e84a9080e) (w 0xcf43f287d51aa6 0x19141968aed1906 0x15dc2578c851692 0x30c09e8bf10b22))) (q (q (w 0x5ec0b285130a52 0x13c15e8275077e 0xbb65f982378fda 0xca41c4820109f1) (w 0x13c447243898b2a 0x1040a38af30d02 0x8041dc821b00aa 0x1bbc66b84ae8403)) (q (w 0x278437843bf81f6 0x15fc10d8ce70772 0x7ec13585d91992 0x14a135c3bf062e) (w 0x30744f2842b0212 0xcf410082790416 0x1bbc257832d0592 0x15cc49d80b901f6)))))) (q (q (q (q (q (w 0x1724135860b0aea 0x144c294813d009e 0xbb411b85950186 0x12ba100c27502ca) (w 0x3ec07b80e50712 0x14a40618275027a 0x182c49d81650a26 0x30c0b282010652)) (q (w 0xaf441582370b2a 0x3c20440e585da 0x225445b840481ef 0x1f64027827502ca) (w 0x2ec2e840fb857a 0x3ec340889f028a 0x9d408d8bf10dda 0x3943cb87e9009e))) (q (q (w 0x13cc2638b6c81f7 0x3ec267847a8403 0x1f643cb83a70402 0xaf4072804f0236) (w 0x3ee3f0816504ea 0x29dc38e8a850dd9 0x2374219842f00b2 0x27b45008a2316f2)) (q (w 0x2fc45a487e50952 0x13343f48275009e 0x1f7c0b280e50f2e 0x1fb429480fb0936) (w 0xec4572851a81f7 0xf24395871d0ba2 0x1bf446e810d0866 0x2dac5bb8a2111c2)))) (q (q (q (w 0x3ea105c39117e2 0x352c0a1423797e6 0xe7c369826b8d02 0x215419e811b0d4e) (w 0x82a176c82b0f5a 0x21a4657879b099a 0xbb424d813d0f5a 0x3ec2ca8613046e)) (q (w 0x9d40b282bd01ca 0x12ba072c529009e 0x39429e82fd12fa 0x144c2948275027a) (w 0x1654061861302ca 0x1b6c1b140e581f6 0x596473851a81f7 0x9a206ac0d50741))) (q (q (w 0xc242c14237899a 0xadc057836a84d3 0x2be13a813d01ca 0x163429e8ce51695) (w 0x17144e08a0c857b 0x252415e83a10912 0x14f4057849b07b6 0x1417d860d0b1a)) (q (w 0xb4c07282b7056a 0xdc40e4005809e 0x86c02a874f01a2 0x192417c89c10602) (w 0x11bc31b81c9183a 0x14042e184670c62 0x39415b8607000a 0x14f4057849b04ea))))) (q (q (q (q (w 0x2072002cb570b1a 0x249c45b86bb0c7a 0xad615086830d02 0x6fa176c9011039) (w 0x8d4181803b108a 0x25ec1af895d0d76 0x1d9436d86cb0ce2 0xbb4150833d0c7a)) (q (w 0x121c5b8861b056a 0x176c26b82b904a6 0x170c233846f0392 0x157c00286eb0a02) (w 0x39415b8275009e 0x14f45ab85c90936 0x1402002c0af0b1a 0x1eb201dc4dd09da))) (q (q (w 0xae4415833d04d2 0x9d4002803b009e 0x18a425f42b581ca 0x14f407282b70c26) (w 0x2d5c00282b50b1a 0xae44c58820800b 0x1441f8275009e 0x2bc24f849b1692)) (q (w 0x354280400581ca 0x78c112805081ab 0xb4c00280d50b86 0x126c07282b7009e) (w 0x2d242c6853d015e 0x13c1698050800b 0x146116858d0a7a 0xec19e82690f49)))) (q (q (q (w 0x12245ab84c11042 0x116c4e584d70bb6 0x127c0728275009e 0x188c116858d0a7a) (w 0x2d2400280510572 0x1174159403b815e 0x119c5a581db0706 0x186401d85010b86)) (q (w 0x1ba4057800500a2 0xa843cc40059692 0x1bc40ed834f0046 0x28340f4861908ba) (w 0x27c42bd813b009e 0x14f413a813d093e 0xadc057849b0b1a 0xbb45a4800501ca))) (q (q (w 0x15ec09d82b9009e 0x9d409e849f13e2 0x2bc24d858d0a7a 0x2d2400280e5056e) (w 0x8c159829c8047 0x4ec21382310c32 0x28342bd85c504e2 0x141eb89f1057a)) (q (w 0x14f42c686e91692 0x39415b813d05a6 0x126c24f8275009e 0x126c4244005815e) (w 0xee60480af0047 0x16440a89c31901 0x3562fd88ea80a3 0x10bc09dc5cf119d))))))) (q (q (q (q (q (q (w 0x2b9437686ab03b7 0x1442658a7710e6 0x29f444e8bf10416 0xcf446383070606) (w 0x20ac43482a101a2 0x3560e680d483c7 0x30240f182b90fd9 0x9d407280050076)) (q (w 0x127c6048861009e 0x3340284005815e 0x13e18188c68077 0x14626d84e90a01) (w 0x14da002c0050a51 0x6cc14d81890b56 0x3965d88764815f 0x2a5a0c4c1bf132d))) (q (q (w 0xcf4463413f827e 0xc7c06141bf8542 0x14641e08d6a83c7 0x73c398871d0d4a) (w 0x44437b88dd00b2 0x13344f68a230216 0x2ada088c58716f2 0x69c3b489cf0cda)) (q (w 0x1f5c08887970e16 0x1ecc3ed89010a06 0x143f385870ca6 0xc04543411181a2) (w 0x1ca4691846b05be 0x82e068858711ba 0x290a116c43d0aa1 0x194c08880c30642)))) (q (q (q (w 0xb7c62185b70392 0x13344f686fd0e56 0x161c29d87df0952 0x9a63bd80050fce) (w 0x150406e891f0fc1 0x2adc2618b6084e3 0xa64061876908a2 0x9a43cb83270222)) (q (w 0x5dc2548b0d0ef6 0x15042c382710fbe 0x1f8c32980050fce 0x4464fb80a98152) (w 0x2520bbca1d0c85 0x4443ef80a90062 0x2a60be8472812b 0x260a04ac0950fd9))) (q (q (w 0x39436641118d96 0x9a645180c281cb 0x9c61bc879d06e9 0x30a13ac3770fcd) (w 0x10fc2de429b85e6 0x3b607680c2853b 0x30a159c8850185 0x23741c642ad855a)) (q (w 0xae63268544856b 0x30a0e8c1d10185 0xb3406142bd8592 0x3d607a80c28593) (w 0x30a166c2cf0185 0xadc08242cf85a2 0x38607080c2820b 0x30a074c0e90185))))) (q (q (q (q (w 0x3f406140f181e2 0x75e0eb80c281fb 0x30a154c2a90185 0xc6406142ab8556) (w 0x7660ec80c285a3 0x30a0f3c2b703cd 0xcb406142c7858e 0xbce19580c285db)) (q (w 0x30a17cc8c30185 0x265406142fb9376 0xc5e4ba80c285fb 0x30a18cc7070185) (w 0x292c061431f9492 0xca651c80c28643 0x30a195ca9b0185 0x2bb4061432d95b6))) (q (q (w 0xdae56a80c2869f 0x30a1bac5b10185 0x2454061437794ca 0xe265ed80c286f3) (w 0x30a1c6cc170185 0x41c061439f922e 0xe8664180c2820f 0x30a1d8cb150185)) (q (w 0x31fc061415982b2 0xefe15b8cd48773 0x35821edca550185 0x35cc06143f5856e) (w 0x102615b8d5e880b 0x30a228cd670185 0xd5c061445393e6 0x116e6c280c286af)))) (q (q (q (w 0x30a232c91d0185 0x344c061446793c2 0x121e3bb80c288df 0xcc2091c1230185) (w 0xc740614331856e 0x122615b84aa863b 0x30a153c2b7054d 0xc4406144ab8aca)) (q (w 0x12fe15b877c8623 0x30a260c57d0185 0xadc2d044d7921e 0x13b652c80c289bb) (w 0x30a11ec23d0185 0xadc07f44f38dde 0x7860f080c281ff 0x30a15bcc530185))) (q (q (w 0x1f0c061444f889e 0x14a63e380c289f3 0x30a101c2030185 0x1dfc0614285850a) (w 0x14ce29980c28a8b 0x210a061c4770185 0x20f223bc84b000a 0x24cc4f645518f06)) (q (w 0x18d42db84c305be 0x240441e45658c66 0x1834165457393ee 0x126422a80a88aeb) (w 0xfe61fc87548153 0x3cc4b644bb8976 0x102e05d840a8aef 0x141645b88950a09)))))) (q (q (q (q (q (w 0x31622bec3fd0595 0x33ec166457f824a 0x28fc37a83ff0c0e 0xffe1fe864d1206) (w 0x1c7c4c08bc71939 0x110403d85668b07 0x2341de875500da 0x12841b28161173e)) (q (w 0x89422e87d30362 0x20ec1588d3d0452 0x2cbc3d7407b8262 0xccc0ae80b901be) (w 0x1ec431850305ca 0xd96098883b0562 0x24421dec5031661 0x236112808d07f2))) (q (q (w 0x125c20d84291221 0x1dc0cb808d076a 0x4c40ab806d02de 0x56a046c83b08ba) (w 0x1ebc191808d01be 0x218c1728333077a 0x18fc103836500f6 0x20ec1588d3d044a)) (q (w 0x222c207408d8262 0x1c6c0ad88b701be 0x29ec1478b0f00da 0xccc69e8229011a) (w 0x1ec431850305ca 0x1b6098883b0562 0xef43d788bd1b29 0xb9419987d300da)))) (q (q (q (w 0x20ec158807b10c6 0x2cc43d7406d8262 0x218c281806d0346 0xac4172833300f6) (w 0x84a036c1311076 0x8141b683671412 0x195448d86070a9e 0x1fbc4858c4703fa)) (q (w 0x1ee00581310fa6 0x5ec0828c5d0fdd 0x21aa046c00b08c2 0x222c31b8d150b8a) (w 0x1c6c26188dd116e 0x140c5878a8b0e3a 0x1dd453d8a9481bf 0x138c2cf41058452))) (q (q (w 0x28c02585e7032a 0x7541238775020a 0x2e4199821301be 0x153c1898205095a) (w 0x3654303860b055e 0x7f432a8c5d1236 0x1ebc3f7890b188e 0x14fc2508863011a)) (q (w 0x1f4c036800b00f6 0x311c3f7400b8262 0x28d443d404b8a9e 0xdb4042406d8fa6) (w 0x171453786330ab6 0x2dac1c5886b03be 0x146438e88dd08d6 0x1ebc26680d70a06))))) (q (q (q (q (w 0x6b43ba84370346 0x12c19281b110c6 0x1f4c098800b00da 0x2e018881910ae) (w 0x12e51389310a6d 0x215a036c64d04e1 0x1cdc69a407b963a 0x21545f98856810b)) (q (w 0x37e3958d5c811b 0x2daa046c08d0fc1 0xbb41d8410591ba 0x21604286c682af) (w 0x5be08a81131019 0x3de22c845701ed 0x6563168813062d 0x117a0cbc7831031))) (q (q (w 0x199a0efc14303d2 0x1b440a24035806a 0x81e2818346840b 0x1fb43f7849b1669) (w 0x1f8435080dc844b 0x1fba112c2250fde 0x286a114c7ed1692 0x1c8c02e424781a2)) (q (w 0x176302848f0a5e 0x260a138cb0d0ef5 0x54a147c34903d6 0x2e0443e43138d16) (w 0x11ac1f2801a8647 0xc9611283f08037 0x26d41a3c6f30799 0x18e43bd84c31616)))) (q (q (q (w 0x1f6c3f482ed161a 0x191411287df0952 0x1f9c2c3853b0fda 0x8a43f287ef000a) (w 0x1c8437f87270e62 0x34413843498e5a 0x151c39686ff0dbe 0x1f9400287e70a76)) (q (w 0xd9611287df0452 0xcb437987810fad 0x2c341a4877b0b82 0x89c541836505da) (w 0x1a2c39886ff0e42 0x151c39787270e5a 0x1f7c25487db0fd2 0x14ec3f68645044a))) (q (q (w 0x1f9c11487e50b0e 0xf52196c7ef000a 0x1a2c390863b0de6 0x23821a4c72f0e5a) (w 0x181c21982cd0172 0x18e4319873f0986 0xd2416f85b70476 0x101c3eb809114fa)) (q (w 0xe846a982fb0ef6 0x1fa41a782ed161a 0x8943ef84a90fb6 0x2543ec87ed0c8a) (w 0x1f9c11487e50b0e 0x2460e487ef000a 0x105454286f30e7d 0x1f6c105871d0e66)))))))) (q (q (q (q (q (q (q (w 0x161c29d82250fbe 0x191413882290fca 0x25600287e70fda 0x1dec068834708d1) (w 0x1cc437f8721161a 0x25416f87270e5a 0xcb404881cd0396 0x1f7c25487db0fd2)) (q (w 0x14ec3f68645044a 0x1f9c11487e50b0e 0x9c204ac7ef000a 0x1ca46ae80910416) (w 0x1f9c2c380950dc2 0x1f7c3f780050c8a 0x8a43f282250952 0x161c13a40918fda))) (q (q (w 0x27fa04ac2290fca 0x1f8c3f681cd8ca2 0x18e2048c7ef0122 0x5ca105c64b05da) (w 0x24611287df0122 0x194419289ff0fc1 0x2c3428b41738fda 0x1f8404882250fbe)) (q (w 0x8ec6994271864a 0x1cac38e82df1886 0x238437e88dd0866 0x19141d4827116d6) (w 0x2540b987e3099a 0x8943ef87db0952 0x1f9c29d80910f2e 0x1fb411487e5000a)))) (q (q (q (w 0x139449440918fde 0x5ce018807a812b 0xb4c0b783010d29 0x8a61408090844b) (w 0x226416c81e904ee 0x50c44d86810666 0x188c3e7823b8462 0x2d9c31a8bff0b8a)) (q (w 0x10a4213816f044a 0x138415082d30a1a 0x188c11d42718c9e 0x193c5b386350b8a) (w 0x8ee3e784e10542 0xdbc53381df04ed 0xb4c0b7823b06ce 0x12520efc7cf0542))) (q (q (w 0x10640ef8981097e 0x14bc21c841f083a 0x31b40d5877104e2 0x77e05c864f09c2) (w 0x181422a82250c69 0xf5c05c81df0b4e 0x1eba0efc64f09c2 0x27dc34a82258192)) (q (w 0x115431a816f0602 0x6ac0ef84750c0a 0x193c27082d318da 0x8ee1a5889a83bf) (w 0x1264138c78310ad 0x215a0efc1df094a 0x77c19a427596a2 0x77e32784e10ee2))))) (q (q (q (q (w 0x9de0ef81710e21 0x932140cd690121 0x144c13b801505e2 0x2404425427783be) (w 0xbc613b81df05b3 0xc960188b7b0ae5 0x20f43d186f904ed 0xc943df8b7b075a)) (q (w 0x77e13b82f103be 0x215c03d85730f0d 0x894284841680f7 0x1ea112c7d3075a) (w 0x142c3aa407b8f06 0x5416c879284ef 0x15bc05a42f180f6 0x2fa42df89d10bde))) (q (q (w 0xa1c3aa80ff097e 0xb0c0568955064e 0x260422a84990b06 0x193c3e9893105e2) (w 0x73403d801503be 0xfd43c2407b80f6 0xeac1124287999a 0x8fc3c988710236)) (q (w 0x4fa112c9f7072a 0x27dc05c879306fa 0x2b415380af0f7a 0x193c23082250932) (w 0xb64057c07b03be 0x1c4209fc1711426 0x1544057813f1202 0x195a057c13f015e)))) (q (q (q (w 0x16ac03d81b10f9e 0x77c057801502e6 0x540a6824c827f 0x38c04c414d815e) (w 0x140407b8a7512aa 0x15dc5f484470496 0x53425383810a6e 0x4fc18a832714ce)) (q (w 0x540d881730b56 0x77c03d87cf015e 0x3d42a8407b8c9e 0x6c40b9876b06ae) (w 0x212a04cc07b002a 0x242057c5511426 0x280c43840f788a6 0x215c092879306fa))) (q (q (w 0x9bc0d9845b0172 0x1294058822b08a6 0xae42df8bff0b4e 0x2d9c04c835b0b06) (w 0x13841bc860507fa 0x2c6057864f00f6 0xdf40a085091531 0xccc42b81250f26)) (q (w 0x27dc22d83730172 0x26422982890366 0xde4311861b07fa 0x2bc327807b09c2) (w 0x4fe04880b10f9e 0x322426083c70705 0x4fc64e89810932 0xde430280b10f9e)))))) (q (q (q (q (q (w 0xff432780af09c2 0x15b402e40af80f6 0x29e202ec6050a1a 0x4c1f18385026e) (w 0x21ec2df83c70012 0xde431c860500ba 0x284c04c83fd05a6 0x17632780ad00f6)) (q (w 0x17403d852301ed 0xf8c09b8af88163 0x3de00780090026 0x4040e281c10599) (w 0xab42be413787ba 0x4fc0558490827f 0x2ae058807b08ba 0x4dc1db82ff0595))) (q (q (w 0x1ec1fe80ab0202 0x3dc27380af08c2 0x2b402e84e50162 0x2ae16980990c9e) (w 0xc42080c1d7059d 0x244c0eb83fb0412 0x17c42f785bb0b46 0x125421183b5050a)) (q (w 0x2ac00380030296 0xb4c05880f70872 0x1ec509809907fa 0x174272864f015a) (w 0x1ce202eca1310f6 0xdf443581130722 0x86c2c287930f5e 0x48c03581c9136e)))) (q (q (q (w 0xc7413482bd0512 0x121c53186070c46 0x6cc295845b06f2 0xd6c11584530356) (w 0x284c23083fd0c9e 0x17404c80af00f6 0x316c048405d8122 0x1184126864f00d7)) (q (w 0x1ce2055c05d015e 0x6cc0e4876f00b6 0x2443038453057a 0x187c1c885870aca) (w 0xeb40b787a30156 0x1f04126800510a2 0x1184018805d0e22 0x1ec1fe8099015e))) (q (q (w 0xf3202ec2d30c9e 0x27b468a805909a2 0x1cc437386ff028e 0x1cbc393872d0d16) (w 0x32c1c8853b0b0e 0x2ae08d841680f7 0x196a057c54b0c6d 0x138419786351912)) (q (w 0x37603480dc8163 0xe442c380df0df9 0x335c04840df96d6 0x44c11d40f78b0a) (w 0x4de3528d6a8247 0x2420a5c38d0121 0x2fcc048414d83aa 0x5ce2cc809082df))))) (q (q (q (q (w 0x2420d5c4510121 0x161c16f41b383fe 0xf2c00c8034838b 0x55423b401987a2) (w 0x24201ac55f000a 0x29dc33d406980d2 0x51c0a1879f00b2 0x13ba0eac6890e42)) (q (w 0x1f220efc3d707be 0x7fe56383970732 0x82642a8bf30fc1 0x8961bb844b0565) (w 0xb3a115c5930121 0x24211dc0f107fa 0x8ee11d81d783ae 0x242125c21d0121))) (q (q (w 0x74404841018202 0x1c3c070813e83a3 0x4fe11d808d002a 0x584030c0610121) (w 0x9be2cd80908477 0xa26046822f10c5 0xb2a153c1d90121 0x128411d42d98c16)) (q (w 0x4fc09782890362 0xab4164413f811a 0x1934294423b81c2 0xff428187b68513) (w 0xb7e3b58288855b 0x21ea178c4a31975 0xa2217fc08d045e 0x68e2d487d30346)))) (q (q (q (w 0x7642cc86550439 0x10dc3304107820e 0xab43ba85030bee 0xd6c4018289035a) (w 0xa54083886b0fa6 0x133428981591096 0x16a442581a30f5e 0x4fc289815905fe)) (q (w 0x4fe0988318820f 0x566095812f1075 0x242083c1070121 0x7ec04841a38426) (w 0x7ee0d6887483b3 0x124a078c0f10201 0x4bc0af80450aea 0x84e30382ca8203))) (q (q (w 0x20a10ec031020d 0x1c1442442ad8d3a 0xb2e083803110f6 0xd5a17fccbb0121) (w 0xc460d882cf0382 0x206443181250fb9 0x18d41b984c30666 0xaac15482910c9a)) (q (w 0xb2c16781c10426 0x2420e0c57d020e 0xb2c0e082918b52 0x202a0e0c3fd0622) (w 0x41c018801d0132 0x1c6a04cc1c101ea 0xccc58782cb9a1e 0xa140d683730eda))))))) (q (q (w 0x241c1fe864d0512 0x20fc09e80b309f6 0x41c04c81c101ea 0x3d423b81070062) (w 0x24204cc21d0382 0x4ac59e410785e2 0x21a2095c4a3000a 0x8bc04641c1820e)) (q (w 0x1c141b4421d8062 0xd44616421d843a 0x12f440c8c7b05d2 0x2f0c5cf850f0182) (w 0x5840d8821d1766 0x4f40598387025e 0xb393a6 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,207993875794555023565875363844),(2,2040039),(4,119860593524869),(5,9150454339406364327989),(7,119860593524871),(9,119860593524883),(10,123709488111769),(12,1012734087889932557149410598930),(13,6896712543703496560643748416135188),(14,15101075639),(17,1121528263174971476),(19,108313439338637),(24,712789),(26,1040448072624906333),(27,53330676514869),(29,454892702778204165),(36,13825794191),(37,633900262407274879963031535776),(38,999917878961823879),(39,2398355985198288879636),(40,131956228137166),(46,15101075511),(48,10268778631),(49,5192762355425396866640459671437320),(52,10268844169),(53,17181909221),(54,1085473625820381344),(56,47189744013587044282383003896950980625),(57,1207024624592855044),(60,72845344589573134576918664),(61,883921228384465493431310065689),(62,108313439240333),(63,3914977999496187675971710406951044),(65,47522051017481406482645613344060481540),(66,11474428817081627369510),(70,1753174),(72,168),(74,1153054010859167932),(75,1040437629077045423),(76,12953264180),(77,53331683188784),(82,3468280650071422443539),(84,69219305198682468769243342),(85,3468379737511575101460),(86,1153045214363582679),(87,881488873952330796395127144484),(88,9445759910163886284988),(89,4381532852988701921359624315895862),(90,77379960309449737796894870),(91,968374535534575763),(95,106395802780203537243062297),(97,990910679572586548),(103,1589821251701121029),(105,27917819964),(106,257522056684557133011377881093),(109,188022595969046),(110,8412674648454556885079),(111,3800484193329771479060),(112,84122639949876),(114,495449289016123417),(115,118761551274131),(116,117107988783156),(117,8117414155484079988869),(118,86321931657268),(120,103364361756724),(122,117108257234996),(123,1040455773166035049),(125,238048629997616),(126,117107988668468),(127,702645114753835061),(128,65289927205902523059724340),(129,77380144848943670346965168),(130,1878056576125411348),(131,136904567349401),(136,1950092727203307558),(143,8782545827361573785455010276212754),(145,30240126738452),(147,1085491220153868433),(149,136903627317395),(154,8892375605649576943782),(155,1000363754440829465052869738502),(157,3579091732650393059375),(159,968374536943902772),(165,125906363514932),(166,15369347237),(169,129667624807785148856156185),(170,1116978476005171285),(171,97867072217140),(172,1117010915356762244),(178,495449291633688638),(183,2040049),(184,123709487775768),(185,16175145189),(186,153933305790469),(187,63473111507745439605254032235312922668),(188,5091471663012079791457442678866060),(190,1031444175731146949),(195,5192893615154119108663922715328674),(196,51509735024642892350943815467968856070),(201,8458398696517618137968984505884697),(202,4888645092304447207052646332776500),(203,16644489303),(209,96768164659336),(213,125906699345972),(217,15503646887),(222,30225580658762184805892100),(223,292766964819337236),(224,1121528263040245860),(225,1153027619291455648),(226,1603340847884836949),(227,132506655170724),(230,136905372737751),(231,1823994134176776196),(232,11611185204),(234,1062184593820041681650153889812),(235,11074052148),(236,15503581351),(237,436900846203551791),(238,8486470664936548933766),(239,1008927826794635420),(240,1031441424602669108),(241,106115556941876),(242,3800466176181140906009),(243,1026915284114505781),(249,886453928013460644046087569414),(250,1648378493358686254),(253,7969862718693315846279),(255,9683574666995102301517801255785972280425500057620),(256,436899197472710678),(257,959370085729984564),(258,14647975838706609225732),(259,25636380731),(260,16711860310),(261,8892393616749886677044),(264,122113314174702019548659741),(265,138001326964788),(270,16711688345),(273,32038784983802034472189980),(274,7896062248092404195380),(275,108210962388052657274740804),(276,12953460911),(277,16175145191),(278,72846488427335437107085457),(280,102266259734690),(281,11807303351597028188180),(283,58492928527080002236423593118786592788),(284,200118431744049),(285,90170222338100),(286,959348643239198744),(287,127003794268213),(288,105016045478050),(289,51682885181447),(290,16644735063),(291,1261054628464893969),(292,1121517267924459716),(293,127555161325704),(294,16644751572),(295,130302598029444),(299,1720545485649223727),(302,108210667240147478123126831),(305,7969952790685863182469),(306,140752723869884),(307,210014103363639),(308,103366039478324),(309,1020159309868109682623417360406),(311,16712016101),(312,16644751415),(314,12618689956779578343446),(315,9150598493086072553676),(317,53330676457501),(320,140754200338648),(323,954848893110493205),(327,1396146124611772423),(328,16712081601),(332,9445818439364976550033),(333,1013428127953821748),(334,1085491220154351821),(339,15369281588),(340,12282388532),(341,12550823988),(342,71946615440029235647253068076711813124),(345,104465886789684),(346,1878054376632369229),(347,116009483796532),(348,132505916678317),(350,103366039732276),(353,1085488469428781218),(355,103914923008052),(356,97867541938228),(357,1589827299619561534),(358,846774597487591476),(359,103365100077108),(360,12685107252),(364,124807187431476),(365,2398355982998929981462),(367,132504104468532),(373,3468379734762661847065),(374,12684861492),(375,8597155632980245651604),(377,12684992564),(380,8117540287063797211188),(381,103366375276596),(382,100615851122740),(383,16711983320),(393,130882047757133743477243929),(395,103915527094324),(396,100617059221556),(397,119696643127111072944242717),(399,124807187562548),(400,124805576818740),(401,240186059804080545189710766105),(404,1032498816114906718314271637556),(405,106115154214964),(407,9445723876418863530172),(408,7084410015748688412725),(411,210013029621815),(412,11437445232199360462895),(415,1121528263711826068),(418,9445746396066402181280),(422,210014103650351),(425,12886466742),(428,12819284141),(430,25692072022793869228113949),(436,16711843924),(437,1026939476591665204),(442,131404324462644),(444,1153058958325850164),(446,136349105725449),(447,1130507972356915350),(448,77380107919436072361828512),(452,968358592548855860),(455,8486430124843791212694),(463,990910129816936500),(464,140752186482740),(465,125358017388676),(467,53332153065494),(468,3837386691425694507076),(473,14295474228),(476,140751783829556),(477,117661570228358),(479,864795044049289269),(481,129757607592124),(482,65289927318511755197464628),(483,8302007728900404772999),(487,3837359668177857462280),(490,15053020595190753755202),(492,923326993851793540),(493,9261089778302876565556),(494,932334193106534532),(496,986377388634980484),(499,262471399174598938578800623644),(500,1085494519158989007),(502,8892375605650314879142),(505,74960115813791545119973398),(507,1044961022799651021),(510,12953559092),(511,8892362084403857621044),(512,107),(514,5608481308422950846488),(516,1080947479157317653),(517,423386195674996755),(520,1819512527936544812),(523,3468379737509561810964),(538,1585320400853245969),(541,70126220951342823417462991),(546,77380144799411771630887057),(548,3837359668177185939464),(551,7969952790684990742580),(562,90170490822708),(563,10537295924),(567,959370086669557812),(573,3579082729298489434137),(575,945889561695021247652740915262),(576,4095636594410358423596),(577,3468280653922062213140),(580,127000036171829),(581,123314344747337199144050754),(582,1153051261274693789),(597,9445818454207444041780),(604,126941712488478997090025498),(605,1117015317967151310),(607,5756068781163868618805),(608,990910679572701236),(617,14905446628856040898589),(619,117110606028852),(622,4624924244112600370573806167687221),(623,77380144799408472895103136),(630,864791743836618804),(633,1080950232232017972),(635,193520556793885),(636,959367336950964276),(642,227059285286977),(643,9445723863772801810592),(648,31133049881308641494245398),(658,9445602261083559796881),(662,495449291633582142),(665,1085494519158644788),(666,123709488275604),(674,103364361871412),(676,14499438108649850052614),(688,77380144848951916751347888),(689,3800452653286959759407),(690,5192915885377821227249141350113305),(692,153935319080968),(696,999917329071923353),(703,3800484196078684921894),(705,1085491219684565180),(711,954846144130785364),(722,1032552008850969758149064032276),(723,8412728726289265606860),(727,1080994217999302828),(729,3579060199205053530137),(730,77380144848943670346776751),(732,1085493417231130786),(739,860288146155643045),(744,1787965337627672585),(750,131407076245678),(753,999917329072046233),(764,77378373745326066140283042),(768,9187478468785342161058),(775,210014103674945),(776,15034212557),(778,60479649742903),(783,125358688600164),(786,1017933926738911410),(787,8523368657784918974599),(789,136354274648270),(797,15090697706923750776857),(799,118209782268051),(812,7969952822022145908869),(814,1026943875309674628),(815,1787965337157812228),(817,1751958533056086060),(818,1769972931565568044),(819,1842008532686258180),(820,23623114844),(821,3481929),(824,3547445),(825,3579091736498750930969),(828,3350799),(829,119696643127111071736283165),(830,8301994206003068993669),(831,423374103127695380),(834,3449113),(837,3547417),(838,72846525257770440561336482),(839,3350811),(840,3514653),(841,3547421),(844,124830114095222513684111382),(845,3514655),(846,3547423),(847,1071984270166614182),(849,3252519),(852,13208337187766832341039),(853,1783483730447679532),(854,14942340130748496445506),(855,170982246170686),(856,8117526774611486359576),(859,11252991316006586122306),(866,116011228913830),(869,3547447),(877,3547457),(878,3318109),(881,3837359668177857445896),(886,14610298737421724516418),(888,131951194325124),(889,193520556744781),(893,3449173),(897,47833453879349),(905,7859245309593845407878),(906,1085494519159038164),(908,10330568524685056909337),(912,3514721),(916,3416421),(917,3481957),(920,3383655),(922,3449191),(923,3481959),(927,4021795574921199894572),(930,1153054010456604885),(932,1153054011127783612),(934,4422080338314117699579800034803847),(936,67076719607873),(937,1153058957856088221),(938,136354073264332),(939,1116993323170717828),(940,1860038328989499414),(941,3579091739247999762454),(956,436899747228860438),(960,5679337159514763458467752835473433),(966,193520556818511),(967,1540282755446259737),(973,1080949682677129237),(975,193520556679197),(981,7121267469051774681250),(984,15089819494550180372486),(986,17282053276058650089243089998113587225),(988,77379369982103185106641044),(989,29319661151891647615131670),(994,16107864151),(997,262471399174598936929398964252),(998,549495783079452719),(1000,8560320698774942154901),(1006,436899747228794902),(1016,77380476912842898412945460),(1019,227056064061505),(1023,122414069709916001290829830),(1024,3910970979345934680080),(1025,17248952384),(1037,77380144799411771899838671),(1044,5839167543),(1053,136349240836228),(1065,136904768676053),(1086,175926223011895),(1087,1540287703718486098),(1088,75567014373941497767108661),(1089,3579091732646768836616),(1092,5192893616968946868773949726392482),(1093,210013029818430),(1095,3468379737509561810952),(1096,436896997308571656),(1097,1540284404713701401),(1098,3383639),(1100,3383607),(1102,3136225745947647483926),(1104,7047444454062500708488),(1107,1589822349669490710),(1108,1544786353395785750),(1111,9445795936212126179476),(1112,1396149973036736534),(1115,3383679),(1119,11363568183911840456729),(1123,2398355985748044693524),(1126,3137889),(1127,495449291633590334),(1128,17249009728),(1131,29319919473864323361112112),(1134,3416405),(1136,3579082728199984545812),(1140,194068164886588),(1143,67076719509569),(1145,71636566447463096424087620),(1146,75868987556423628141985954),(1147,495447640419844144),(1149,1860038327513047062),(1152,46732935602201),(1153,1153054011127726268),(1154,140753327587507),(1155,1080948033208352820),(1156,262470492037476332793191841836),(1157,968374537145360519),(1164,5571186955378340601876),(1167,136903627808961),(1171,3416373),(1173,1153054009516851357),(1174,3579091736498750930966),(1176,136354543149262),(1185,13171443699621292458022),(1186,210013231210558),(1187,116010759012502),(1191,15384967400829514850324),(1194,1013428677710069908),(1196,1153027619291373721),(1198,1396151622304153638),(1201,972861641278545941),(1207,21475369008),(1213,175926222970928),(1215,16712081640),(1216,123709488275589),(1218,103915527094429),(1220,3514711),(1229,12544222866021097578525),(1231,136904768659609),(1233,3579091739246523301948),(1240,136904768675993),(1241,238045945298952),(1246,153940822007828),(1247,3579051200253008257044),(1250,11363577191111229612061),(1254,16712007873),(1256,1085495068646285488),(1258,1265562078530797588),(1269,972895731307806868),(1270,12544240884268098887705),(1271,210014908899393),(1275,16711950549),(1278,7822122132367738052740),(1285,12886466733),(1288,9445818454207444041885),(1289,136904298913985),(1291,1117010917370028164),(1294,33551491928950896100589612),(1295,109413689344135),(1296,3394583752915957219336),(1299,77380144799408473029337248),(1306,1085473625350619296),(1311,1153058959735431356),(1312,131955757473863),(1321,105565935607982),(1328,2924825),(1331,106115557081250),(1339,14647012062339038109700),(1340,1130522268155822230),(1342,53332421550142),(1344,1396149973036507155),(1346,193520556793941),(1349,3579091739247865479188),(1355,170427993727001),(1358,13134568226422474448964),(1359,210013029539887),(1360,4462662491399397460933783316537352),(1361,4021809092317285990449),(1362,26125523834746536901935366280785028203013233229828),(1367,990910129817288852),(1371,12101532540045589946385),(1377,9445602263833748308143),(1380,136354274590877),(1381,8707854090377985540253),(1383,8296213658008639173179419511619590),(1385,8412688192243149996164),(1393,14942340134597927993410),(1395,3579091735398031007769),(1396,1121517267924459668),(1402,2398355985748178911254),(1407,3468280650073100206105),(1408,1396161518579933209),(1409,130307430326404),(1414,140754200223897),(1415,193520556818449),(1419,16711950552),(1420,1126032413833306332),(1423,1013428677709955220),(1424,1153058959735431388),(1428,7969817696441138839687),(1430,16711876801),(1434,16712081624),(1435,7969961814377993674887),(1437,69521204589670402033369222),(1440,1126025815689494701),(1444,16712081637),(1446,972895731307823254),(1447,436896997979987990),(1450,549492487162134590),(1453,4021795574921199894565),(1454,272378244514564324466885181462),(1455,77378373745327714468077713),(1461,1531279404817883156),(1466,990910679573217413),(1467,3394583752915957235732),(1468,3579051193653321211926),(1469,16711950551),(1477,11363577191111095369757),(1482,7010555477762455486575),(1483,1126029663510429853),(1487,972895731106570390),(1490,3579091739246523244569),(1493,1914087020935282696),(1498,8191327264457945718919),(1500,3468267139274218094614),(1502,1121528813937500375),(1503,1085495068914892964),(1508,153933305790481),(1510,972894631594533017),(1511,118211795460249),(1512,140752254034108),(1514,1130525566757953671),(1519,8302007728900203028615),(1528,67),(1529,16712081577),(1530,9445818463007429746864),(1541,1013428677710069956),(1557,21475369020),(1559,1080985410160762901),(1561,8302034750497363517593),(1566,3800484194429417340950),(1576,136904298913945),(1594,116561924366501),(1596,132504910045341),(1598,123314344747336099095494722),(1602,136905372467264),(1603,1126026365982359730),(1605,9445759907413831942276),(1612,131951059804241),(1614,123709488275652),(1618,193520556818509),(1620,119311306506264),(1624,1121528263173898264),(1631,9445602257236141539471),(1635,77379960327461936544841884),(1637,140753327849651),(1645,1648378493358686257),(1648,1022421581635739802),(1653,968374537145335961),(1654,972865490711109768),(1656,10367556615365907464260),(1658,7969952794534355206277),(1659,12618009843414642122777),(1666,8191327264456335212694),(1667,423386199433322521),(1669,15089914069593136472110),(1670,17614238568164229386743457245607403566),(1671,1860043277261791294),(1674,1531279404348096532),(1675,4058720593213074628633),(1681,15385039467769401614361),(1682,163422896224259102404061036553),(1689,871542734464543411328028000300),(1694,869295345343234198),(1703,1878056576125411410),(1706,14905446628856040955950),(1708,1085495068914647204),(1710,13134550211474074664996),(1717,886453928013460645695355011078),(1725,869299743725289634),(1740,1116978479696093205)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2678281 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd6c43d88030e89 0x1084060c50f043a 0x8be09781610362 0x6c402984290181) (w 0x18da029c12f02c2 0x21ea060c63106e2 0x11cc1d180c10b76 0x14740888724850b)) (q (w 0x7a404c84370696 0x184402982850986 0x2cc278822f14f2 0x1dd40b081b110c6) (w 0x14e09781fb043a 0x154c059c2190121 0x11cc0608b030a9a 0x2f540268bb50c56))) (q (q (w 0x4bc0b0821d00a6 0x35ec04b8186809b 0x14e15c82c30d1a 0x24204bc6af1161) (w 0x242060c2a91216 0x61e173812f83fa 0x2520fdc1d105f5 0x2fcc3e940958c96)) (q (w 0x85e10b809083fb 0x1bc210cc59d0121 0x1ee20fec09103fa 0x5bc3aa422f89d6) (w 0xf741ec83e10de2 0x440fe428583fa 0x7f620d84ba8023 0x1eaa105c4e70415)))) (q (q (q (w 0xcf43dd42898552 0x1fe139807e85e3 0x2420cac62f0329 0xa34048428b8516) (w 0x74e0e98090851b 0x242149c2930121 0xa5c0484295852a 0xa0e1418090852f)) (q (w 0x242106c20d0121 0x194048406780ce 0x17e02f809080cb 0x2420fbc1f70121) (w 0x83c04841f983f2 0x85610a8090841f 0x1592048c21b0121 0x32c11b421b8b0e))) (q (q (w 0x8de15385588197 0x8da17dc2a908dd 0x8ac10b423782e6 0x18fc14243118366) (w 0x5cc2f640218042 0xc762818ba4862b 0xc96290848b0a3d 0xcb614682830461)) (q (w 0xcd642b83ab0f1d 0x11e213bc50d04ed 0x212c22a839d01f2 0x21a07cc3d71592) (w 0xfc04f40398072 0x65c42b403f8146 0x576071815c813f 0xa120cbc0670cf9))))) (q (q (q (q (w 0x5866768161025a 0xa120aec12902b9 0x5740cb816100c2 0xccc305847e82bb) (w 0x1a6408482e905ce 0x65e45b88950366 0x1321a3c1d30345 0x2e7c1c7434980c2)) (q (w 0xa121a7c455169a 0x4a4142435781c6 0xd9613788528253 0xa121a7c131069d) (w 0xdb630684591652 0x98a1b7c1d709f1 0x2cec5a6426380ce 0xc59b804c86e3))) (q (q (w 0x11541a4404d88aa 0xabc19643498006 0x582157cceb0122 0xdb4177416199ea) (w 0xdb630b80f509f2 0xdc21bbc2970141 0x1145a6437188aa 0x86443040458082)) (q (w 0xe0e018883f133e 0x2421c2c26f133d 0xe1e17482e70b8e 0x4a2146c28d0495) (w 0xe0c4314129825a 0x6cc1158090825b 0xbbe17781a28707 0x19c107823b0509)))) (q (q (q (w 0x5bc430420f80c2 0x2ce1c380b28477 0xe1e17182410429 0x125a081c4190205) (w 0x40e081843d0ac2 0x421c6c29512b1 0x2d6a003c007001a 0x14ec0e28d5d044e)) (q (w 0x461c981bc801b 0x10c11881d10495 0x1c54481404383f2 0x16e42c585bb1112) (w 0x11b402281a2837b 0xa1431a87f103f2 0xaf407e86070556 0xa541fe8203059e))) (q (q (w 0x8ac0ec83ec83f3 0x3c00982848407 0x139426c80098012 0x2efc4e88c74801f) (w 0xbd4301832d0aaa 0x16ec00389031642 0x143440d401382e6 0x17ac47985f08497)) (q (w 0x80c14185810a72 0xbd611581d90baa 0xe3e37087290389 0x2efa196c32d0bdd) (w 0xa9c2ae43938e92 0x10c10a439582e6 0xe7626f80088087 0x57625381b102b9)))))) (q (q (q (q (q (w 0x126451383450739 0x1dc14582508363 0x5342ab428b829a 0x19c142414d8b8a) (w 0xac6158834580c2 0x620fdc2f303f5 0x2fa00cc0c508c6 0x171414542f390e6)) (q (w 0xa360e8828c8517 0x90617082410345 0x3412024c049042d 0x33aa10bc4a10262) (w 0x2421cec1b30d3e 0xeb6115828303b2 0x18921d8c31f0fa1 0x4c415943b78556))) (q (q (w 0x18b408083c48567 0xef624e839f01ea 0x1bc21e2c05b1a49 0xd3a1e5c05f00ca) (w 0x136c004434f893a 0x3ce0798284879b 0x67c0ce80a702d5 0xabc31f8344814f)) (q (w 0xe320b5c22b0366 0x9ec3d0419d8c9a 0xe360fb8a66855f 0x2b2a1e8c2970705) (w 0xf0c5df43d7829a 0x28741a689088787 0x13e151804e869b 0x1b5c36c868502a5)))) (q (q (q (w 0x51c1e086a882a7 0x1d7c484868b0e6a 0x23dc320842f0eca 0x120c1838a1d119e) (w 0x7043c842a3809e 0x1c8448482f304ba 0x10bc36d868b0e6a 0x233c3b2875f0ec6)) (q (w 0xc1c1818a1d0c1e 0x21bc2818343006e 0x131441a887b000a 0x20020e0c4010996) (w 0x233c2b188f70862 0x8ca179c33d09fe 0x76a119c6db0ce2 0xe6406a41db89fe))) (q (q (w 0x1d9412a811081ab 0x13fc2e7864111ee 0xcc0c44111867a 0x1c9445383cf0d96) (w 0x233c1928a1d0826 0x35544848ae3085e 0xc1c19e804f1a16 0x2143e64189837e)) (q (w 0xa8450e833903da 0x16ec29e83d6810b 0x197a0f6c0070456 0x1b1a12ac839023a) (w 0xa3c019803d1756 0x3541c882550067 0x1694361403d8542 0xa841c8803d05ae))))) (q (q (q (q (w 0x7b4435403d867a 0x1d040428871007a 0x94c08886ad0dda 0x6fc02783070312) (w 0x7040b7883910ee 0xcf426184c50996 0x10bc3928324807b 0xc1c6858909023e)) (q (w 0x145454f40858606 0xb6c33587650032 0x7ac01986c70d96 0x44463e87b1051e) (w 0x118c01b82bb010a 0x20e443b803d018a 0x131426581c102de 0x28741794019867a))) (q (q (w 0x5bc00c88188067 0x5cc6ac40198382 0xb14435838b0392 0x249c0688d23129e) (w 0x3561af86d5007b 0x16c392827f01f5 0x10bc35a88830a3e 0x3554484866515c6)) (q (w 0xd0c02780d5060e 0x356068883910ee 0x19043b283130ec5 0xa8c0a9836319b6) (w 0x3541a080d10a06 0x21dc41c86ad0e8e 0x131426581c102de 0x5bc06a834103b6)))) (q (q (q (w 0x3ee26284cb0382 0x2874438822b0739 0x2b8c21788cf0b92 0xdc1838d551212) (w 0x47e027883910ee 0x1d9412c869d014d 0x87c2e6834d11ee 0x5ae003816a814f)) (q (w 0x1a3c0c4c503014d 0x21dc0bd81db98fa 0x13c0b588711072 0x5bc00c8343023e) (w 0x7ae26284cb0382 0x17340f584ff0a59 0x5ac4388343023e 0x132c0e0816f0032))) (q (q (w 0x342c01b411f898a 0x172c46741eb90ee 0xd320f6c4ff085e 0x15ac39b87610a06) (w 0xebc110821f0b9a 0x47c3d881eb03de 0x5ac43881ed18fa 0x20e443b80190686)) (q (w 0x131426581c102de 0x47e30386368033 0x21ac2dd828b1595 0x643c941eb800e) (w 0x660e0816f01f6 0x237445b888b1a29 0x147c2c4871d0e36 0x1cf4571842f0066))))))) (q (q (q (q (q (q (w 0xc1c6858d551212 0x20e443b81bf009e 0x212019c33d0542 0xcc06280370576) (w 0x26a019c83910ee 0x3382042c61519b6 0x22c2bd828502da 0x1242c2842b084a)) (q (w 0x28403b823103ce 0x1a40d080eb0146 0x10b421b8775052e 0x16244388541010a) (w 0xd6c1a98503014e 0x94c19e858502f6 0x1ab43a3873b0442 0x21dc41c88190222))) (q (q (w 0x16ec5654049800e 0x161c30d886b1682 0x1c12989850f9a 0x31f4347804880ef) (w 0xcc1298111130a 0x21dc26584c50f26 0x206426180191072 0xec2c44033800e)) (q (w 0x31f435686670e76 0x43408b811100ee 0xcf4019889d01aa 0x132c26288190542) (w 0x130c00c883910ee 0x7b468680368067 0x1e4c0b5834310e2 0x21dc26584c501aa)))) (q (q (q (w 0x76a01dc0331072 0x1e4c0b5887103da 0x21dc26584c502f6 0xec1a082211072) (w 0x180c0a640338066 0x21ac2dd86371596 0x26ca024c007130a 0x183c46787650792)) (q (w 0x140c0a9896f04b6 0x20e443b803301a2 0x21ec00c803b0682 0x175c1fb80088067) (w 0xee2f985eb0c06 0x342a03bc58512fd 0xdc63e868f0312 0x13140bd81ed009e))) (q (q (w 0xd0c41a84010996 0x16144d8886f0812 0x640198077000a 0x13d425b8afe8033) (w 0x2941e240338542 0x48c04d86e3060e 0x23a2027c503006e 0x44438b851f1a16)) (q (w 0x1f2c26a84ff085e 0x96c0274077867a 0xfac21980e50136 0x21dc0bd803300ee) (w 0x212c5e787931072 0x104409d404f8032 0x1b7401b83071a16 0x135427f842f0e2e))))) (q (q (q (q (w 0x1de41c88770f96 0x2c3c18383031001 0x1b6c390835f06c6 0x13d44a287650ec6) (w 0xdf421b8aa0810b 0x9740f5408b8eea 0x1d7c12986db0e6a 0x21dc4a280850eca)) (q (w 0x17541aa837e8147 0x22042f68a170c46 0x1d542df844301f2 0x21c411581b3026a) (w 0xd0c01b83010146 0x12d427a808b052e 0x212c5e7879306b6 0x23c2e688008147))) (q (q (w 0x22c46783070606 0x21dc28180370136 0x212c5e787930686 0xc0c12d84808117) (w 0xdc04d88cf060e 0x22c047c5030686 0x28c03b83d30866 0x640bd804f1032)) (q (w 0x186c440404f8986 0x21ac2dd803711de 0xf4c219808f0b0e 0x22e00c884b009e) (w 0x12412983430109 0x1262c288770b0e 0x220447a8a0b06fd 0x285c003835b006e)))) (q (q (q (w 0x4d43aa85bf01f2 0x206402488710366 0x22c03b84b50066 0x5ec261804f0b0a) (w 0x644258bcf0f26 0x21240b7803390f6 0x144c30840198032 0x1241b283a28093)) (q (w 0x11543008b750492 0xcc00c80070936 0x75436c40198986 0x16ec18a403390fa) (w 0x13e13d87ae8093 0x115407186270509 0x21600c804e80ef 0xabc0b784cd0f59))) (q (q (w 0xdc2045c019010a 0x1972047c4bf01fe 0x2ba45ba808f020e 0x115430082490936) (w 0x6404280050116 0x6600385130986 0x6c2042cb7b0476 0x14d42c1864b031a)) (q (w 0x218c425887b0117 0x1e2047c0850032 0x6a414b8277137a 0x3441238775024e) (w 0x80c50840798f26 0xc042c3826510e2 0x1e4341803d0326 0x192c009886b0722)))))) (q (q (q (q (q (w 0x21ec00384610f26 0x23c00c88630986 0x10fc13b408f810a 0x12e325804b0a62) (w 0x218c04781a50942 0x21ec04284c30032 0x282c198408f810a 0xc24278867e8137)) (q (w 0x28e3d787930192 0xa74056824b0011 0x23c05180a78c96 0x130c042801910c6) (w 0xc2401e80d281ab 0x1e4c06a84991096 0x64431808f0f5e 0x34e042887b010a))) (q (q (w 0x1dc31185dd0659 0x212c29a89811632 0x12c293850d0c96 0x128405382770b7e) (w 0x9e41ae4077800e 0xb942ee88190bde 0xd74675881881ab 0x17cc2f482790af2)) (q (w 0x332c05a80d50456 0x4c41f940b58b7e 0x26c03b80b50212 0x149c04a8343077e) (w 0x12c325850d04ee 0x12843d7835b014e 0x130c05ac87b00ef 0x21443180d3011e)))) (q (q (q (w 0x16ec01d40198032 0x2cb4415403b9642 0x2160b780190936 0x1aa047c901102d) (w 0x5bc069c82b0c92 0xe3c55b40d58032 0x18e4072c7730b6e 0x21a41c883270a4a)) (q (w 0x130c003886f0f5a 0x19243098585000a 0x354424808f099a 0x640b780851056) (w 0x5bc430816f0f22 0x3561148ac2810b 0x1234193805310f5 0x14e00387530c0e))) (q (q (w 0x140c089834b012d 0x14c40c87530c36 0x234400c882d0986 0xea029c8630032) (w 0xa5459081730c42 0xee00388030586 0x2ee4493817f057d 0x2a5c089834b0d86)) (q (w 0x21ea04bc0c90542 0x140c04b40f9810a 0xba414f8918812f 0x3540fb830105c6) (w 0x218c04b88191af6 0x1e4c02987af0192 0x3e416182b91006 0x64042882d0986))))) (q (q (q (q (w 0x17e440c4053800e 0xae419382951202 0x130c07c8803000e 0x212c26687af0f26) (w 0x214416886300a6 0x29dc0a240538032 0xdf422440858ba2 0x7440c40978eea)) (q (w 0x1434054401d80ba 0x7441640a98a16 0x14c5bd80530032 0x3e624f82fe80a7) (w 0x1ac45ba834906ad 0x11f442584551952 0x6740aa80fb827a 0x20b4029887b0986))) (q (q (w 0x14c00a88630032 0x20aa07fc019105a 0x87400c84a3166a 0x48a00cc05301fe) (w 0x18aa029c7af0192 0xec0b985bb17ea 0xee1ad8803052a 0x1c174838d06e5)) (q (w 0x1704081862a81ff 0xa5407f8d7b0572 0x1c22a835b1006 0x18ac317822c8207) (w 0x68c014802d155e 0x19414a8a6703ee 0x4360038103142e 0xdcc6bd82e1068d)))) (q (q (q (w 0x40c50b8065021a 0x1c1ad8803052a 0x17bc2218cc68207 0xae42e081df0bba) (w 0x1c6bd835106ce 0x72406f886a821b 0x19404881a302e6 0x3fc5338a1703ee)) (q (w 0x212c438810d06e6 0xd6c40181b70206 0x20640038a35052a 0x1e4c3d780c900a6) (w 0x82029c01910f6 0x28d410a81b700be 0x8ac14a81b30706 0x48c40c4065800e))) (q (q (w 0x1e4c3d780c900ca 0x1f2029c87b00a6 0xae40bc83a300ea 0x1d4c246803b045e) (w 0x2e4068884b09d6 0x31e41ad8803064e 0x1e4c43d80530246 0x285c0c3828480cb)) (q (w 0x241412880b703a6 0x17040c781910316 0x28d41b98d7b0572 0xc9c40180651032) (w 0x14c43d829506b6 0x42c1e24053800e 0xd8c0a1814704b6 0x59439286db0d16)))))))) (q (q (q (q (q (q (q (w 0xd0c2818669060e 0x20e4032c019006e 0xf1410286aa80eb 0x1b6c345896f04b6) (w 0xc1c18181650e4a 0xdc1a185030cd2 0x6403a80cd017a 0x218c416883910ee)) (q (w 0x74029c79300a6 0x1c1184075905a 0x2de0038a6680fb 0x2d7a066c007062d) (w 0x1c1ed4103800e 0x4360038a108217 0x141a088c0070585 0x1c2554123800e))) (q (q (w 0x53600385248277 0x18020a9c0070e25 0x1c1444155800e 0x1b6003806c82db) (w 0x9020bcc0070329 0x1c021417f800e 0x61e003832c8087 0x7e20c4c0070379)) (q (w 0x1c1c3418b800e 0x13740518490800f 0x212c22a84991302 0x29a051c07500a6) (w 0x2a624c84e10152 0x91c2f982970ee9 0xf449886830872 0x16ec054884b0026)))) (q (q (q (w 0x5cc3c980530c96 0x1d43d7830910f6 0x1cc2c38a9c807b 0x1744188867510e2) (w 0xa5c40c82a50392 0x27145c582c5030a 0x1541be805900b6 0x288433886930e56)) (q (w 0x27b41c887010dfa 0xc243c980c91072 0x1ebc01e886b0146 0xf643d80750032) (w 0x139c045864b0025 0x4e01e887b00a6 0x3441c889d500f1 0x1e4c00c808b1096))) (q (q (w 0xf4009886b00a6 0xb4c005401390f6 0x574425403d8026 0x138405a400b8016) (w 0x35740e5808280a7 0x1b0c36487290d36 0x6b40f4877505ba 0xb40b181090346)) (q (w 0x5c32c82630716 0x54c2c38ad313d6 0x18ac43585030696 0xa541a480fb0076) (w 0x21ec3d7883910ee 0x32a422a82a1105a 0x11f4009813d1096 0xb6438881910c6))))) (q (q (q (q (w 0xfbc03785f702ed 0x11ac4cd816902ce 0x237445b8183030a 0x1c9438e871b0d26) (w 0x140c06b84370a32 0x2dc014807e80ab 0x1b41bd815b0346 0xa540d680690386)) (q (w 0x2dc01288a08053 0x1b41bd81590346 0x6b403480290386 0x4740084025852a) (w 0xb042358b6b03e2 0x19c446e82d505ae 0xc34392871d0d96 0x1dd421b80550a32))) (q (q (w 0x200c281834b004a 0x20b443d88390032 0x218c3d780d70542 0x21c440c802d0026) (w 0x17c40fe85e28023 0x3ec31585d3076a 0xb611582951096 0x146443581050e39)) (q (w 0xb423080d70312 0x943ba8503086e 0x218c3d780191006 0x44416887b0026) (w 0x32a402681dc8023 0x212a012c13d08fa 0x5ac0098025007a 0x20b443d80130022)))) (q (q (q (w 0x464168013002a 0x14c0094015809e 0x11140388774804b 0x1dc49884070a1a) (w 0x20e443b80190c96 0x12843d7830910f6 0x226434883390026 0x35c4e286b90d7a)) (q (w 0xa843d780251096 0x21c400a88630022 0x5600a8862805b 0x1c742198d331539) (w 0x237447083a90e56 0xe442c381cb0dfa 0x71201ec0df16d6 0x16dc29d85871286))) (q (q (w 0x26c51f863310d6 0x18341d281e905ca 0x2e7c61982170c0a 0x212c03b89310a1a) (w 0xd6c43d864b004a 0x128409888710022 0x4c0168819002a 0x540128010805b)) (q (w 0x4d44988076804b 0x1ae444c895d03d2 0xa84012884b138a 0xb40b5822b1032) (w 0x1ebc008887b0026 0x4c0ce8011802a 0xad44844015905a 0x7b42fb871d0b9a)))))) (q (q (q (q (q (w 0x146c0b283070606 0xdc1a1875114fa 0xb642580258a06 0x1360088bcf0025) (w 0x21dc41c8019005a 0x218c43d801510e2 0x13e2508bde805b 0x694029c4e70095)) (q (w 0x15600880130942 0x694250805310f5 0xb60098011005a 0x1b6c34e8aa512f5) (w 0x1c9406c80c50242 0x2a2c45383070606 0x140c01b8a7d0a36 0x212c19d88771072))) (q (q (w 0x440bd8019009a 0x4c0b58819002a 0x4643d8863005a 0x46008805510f5) (w 0x187422681690971 0x150c28c84330e7e 0x19ac395871d044e 0x237437d81cb0e62)) (q (w 0xe4428186f70dfa 0x1eb44f6853b01be 0x21a43c8886f106a 0x1443082871092) (w 0x1614035849f0936 0x4e41586490c26 0x56169808f0f21 0x5343b9805b00c5)))) (q (q (q (w 0x1e4440b84090722 0x16144248869002a 0xc9c324806b0c26 0x4e009882b0936) (w 0x9200ac0230021 0x54437883510e6 0x218400880050032 0x640098011093e)) (q (w 0x2cb400840138022 0x1443740158026 0xb641a80648047 0xb405c8c2f15d1) (w 0xbfc434402d8022 0xb442480d1007a 0x5401188351056 0x1e4400c80110026))) (q (q (w 0x4458b8860802b 0x47a009c0150026 0x282c308809b0b5e 0x2d345cf8a1f00a2) (w 0x4c41a781dd0ae2 0x2bd200ac455179a 0xcf418488c712c6 0x205c41587ad0542)) (q (w 0x1422a8bcd002a 0x8740958345020e 0x5600880130946 0x21cc42480251055) (w 0x1400c801510de 0x44009821d17e2 0x4c0088c5110c2 0x9c4008c01102de))))) (q (q (q (q (w 0x5600e88628027 0x6614a880301fd 0x21ac35683c9026d 0x1e7c1d3892d0402) (w 0xeac43b88390076 0x32438c814100ae 0x1e4c08a882d10f6 0x96008885709fa)) (q (w 0x4442b83ab0e05 0x13ac06a810c805b 0xb440c8803064e 0x20b443d80250f5e) (w 0x1cdc38d80311096 0x1c3438488950d16 0x13f43c98871066a 0x215c11f801110ae))) (q (q (w 0x5641680150022 0x249c44a88bf10fd 0x343a012c6830d02 0x1c9438d82330822) (w 0x51c3ff85d10636 0x46406484fb004a 0x21a012c511021e 0x12dc0cc819b04c2)) (q (w 0xe9c3bc8ca50f96 0x19dc27e88771072 0x16c2a4869d0e36 0x341c20b870d112a) (w 0xbac44988910486 0x21c41d5811509fa 0x218c00888571072 0x215c11f8793002a)))) (q (q (q (w 0x142442b402d8022 0x3554615403d8022 0x43436d81cf04a6 0x1ebc3868059017a) (w 0xcd4121888f082e 0x21dc41c811505d6 0x9342708793002a 0xeac43d802d0c96)) (q (w 0x4442b823f10e2 0x1d5c0ad4015807a 0x282016c06901d6 0x10b403481ad197e) (w 0x2c3c28f81110eea 0x1d643ee871b0986 0x24201ec4fd052a 0x53c0a486c505de))) (q (q (w 0x2dc00c81f702a2 0xd2c03683731032 0xa54401803d0666 0x93400a8857105a) (w 0x21c201ec87b0022 0x1c6c19981971a1e 0x1dd440c8b0f0032 0x200c0ce8029024a)) (q (w 0x42441684fd10f6 0x4442b8015007a 0xb9c15880b28033 0x3ca014c22b0366) (w 0x9ec00c403d81c6 0x1dd40d0802c809b 0xc0438d84eb161e 0x212c07780370fee))))))) (q (q (q (q (q (q (w 0x215c27d80190062 0x5400988190022 0x1dd200cc04d0f5e 0x1d5c587806707a2) (w 0x21c40cb80290e36 0x206427d80150032 0x21ec00888570026 0x66008809e8027)) (q (w 0xd14071845912a9 0x218c00580148053 0x2e00c82d30026 0x26c0b980950745) (w 0x251c17480911816 0x98c0af803d025e 0xb62538161034a 0x9d400b82ad0e19))) (q (q (w 0x9f401681090eae 0x343c369836104f2 0x12241a1850910e2 0x4442b88771072) (w 0xc240d7877510f6 0x129c0b081a50f5e 0x5400988630032 0x129c014800b105a)) (q (w 0x91400a801310c6 0x932005c01110ae 0x35ac434401389c2 0xc6c03580570d46) (w 0x1a2c39b871b0282 0x4543868709112a 0xeac41a88731126 0x20aa00ac0c90046)))) (q (q (q (w 0x4b43d6821d04f6 0x5200bc08d0016 0x192405586130b0a 0x290406480251056) (w 0x21bc41a88730f22 0x4410484fb000a 0x5c43087ad0016 0x4410440158022)) (q (w 0x8743c840178016 0x27dc1b440199056 0x5400b800b0062 0x40c64c8672802b) (w 0x188c27d8649064e 0x21241d586490ea6 0x21bc430882b0032 0x8240188015000a))) (q (q (w 0x27ba00bc0110016 0xf9c4c4861d0ec6 0x13ec3ad892d090a 0xc4439883502f6) (w 0x21bc5208115074e 0x5c4308015000a 0x8e00580110412 0x6840848c99169d)) (q (w 0x3bc1a2816302be 0x8c3c88cb101ce 0x5400b88611092 0x4400582090062) (w 0x2c40c68380802f 0xcfc25286470502 0x212400b800b002a 0x4400582090062))))) (q (q (q (q (w 0x440b7800a8023 0x2c843018bbe8017 0x5622180088023 0x2e5200bc2190c25) (w 0xeac61e8b5d03d2 0x2fc40ea40238a76 0xa60b98392804b 0x1ab2016c5d10635)) (q (w 0x1e7c27b8ae30f1a 0xf627483cc806f 0xa9c0b98321177d 0xef4586404d8016) (w 0xbb45cb40518016 0xe1443d40538016 0x13600580f5009a 0x5f403e800b076d))) (q (q (w 0x14cc1f48203046e 0x62a02ac00b0a7a 0x11c416640598c9a 0xa1202dc00b0c6e) (w 0x3040a581e101d2 0x162031c00b0552 0x32a417f40598016 0x19623e804d0f26)) (q (w 0x25143cf80850dd9 0x31c45b86850e42 0x1b4c36b86d90176 0x1ebc180835f0066) (w 0x182c0f6805300b6 0xe545df88710c06 0xcf42dd817300aa 0xa9c43b882d10f6)))) (q (q (q (w 0xd9440c800b17e2 0x21ea019c06500c6 0x2c153836500b2 0xe6c1e340338066) (w 0x126464e80e91076 0xcc43185351302 0xce005845506ca 0x3a414180431075)) (q (w 0x5cc0f080cd05a2 0x21ec15481ab0296 0x2c15381e51032 0x21c40e3887a80a7) (w 0x14e00582a700a6 0xa9c32581730021 0x138443d80118016 0x1343c9805310c6))) (q (q (w 0x14e416803310ae 0xee029803b10f5 0xec0268b490f21 0x334136800680a7) (w 0xaa40d5814b044a 0x156005826f054e 0x2254447871b0059 0x21cc40b8cf70236)) (q (w 0x13ec2058bf10756 0x2184016c7ad10de 0x1345a483b300aa 0xcc1048053000a) (w 0xce005803b13ee 0x1e14202842d137d 0xa141ba80e10092 0xac1418043042a)))))) (q (q (q (q (q (w 0xe2c06682d10172 0x2efc1ca831f0642 0x5cc15380330b76 0xffa015c87b0016) (w 0xee0058033054e 0xf0a021ca850f01 0xa9c26185bb05da 0xb3a024c00b02e6)) (q (w 0xcc0f1804d8762 0x14e0058173054e 0x124029831d1059 0x12640c802b10f6) (w 0xcc42584cd0639 0x20b401d887a80a7 0x206402487af00a6 0xc4046402b8056))) (q (q (w 0x2d243c888491362 0xee015803304de 0x229c47d8681017d 0xc0402640498226) (w 0x14e5a4802a809b 0x1c84021c6f30085 0x15636b86d90d0a 0x7b402a804d06bd)) (q (w 0xcc153826f067a 0x1443788730016 0x205c06980331092 0x2fc4015803b00a6) (w 0xee01882088057 0xaf2026c00b05d9 0x2c16440538016 0x16e00582ce80b3)))) (q (q (q (w 0x3a2031c00b01c1 0x2c07e40658016 0x1a6005830e80cf 0xaaa035c00b0551) (w 0x2c168406d8016 0x1c600582c680df 0xbe2039c00b07f9 0x2c48340758016)) (q (w 0x1e600582fc80ef 0xc6203fc00b0199 0x2c19440838016 0x22e005832a810f) (w 0x88a047c00b06d5 0x2c00040918016 0x26e00583748003 0xde204fc00b04d1))) (q (q (w 0x2c1c440a38016 0x2ae005839e8153 0xee2058c00b0741 0x2c08540b38016) (w 0x2de0058464816b 0x4ea05cc00b08cd 0x2c14d40bb8016 0x2fe00583b2817b)) (q (w 0x1302062c00b08dd 0x2c26b40c98016 0x34600584ec819b 0x5b2069c00b0479) (w 0x2c15b40d58016 0x366005844e81af 0x3b2070c00b05bd 0x2c07a40e38016))))) (q (q (q (q (w 0x30e00580c281cf 0x55a074c00b09e5 0x2c0bc40eb8016 0x3be00582a681db) (w 0x151204cc00b0131 0x2c10540f38016 0x3ee00582d881eb 0x40207ec00b0425)) (q (w 0x2c0eb40ff8016 0x40e00581d08203 0x4fa082c00b06d9 0x2c10741078016) (w 0x43e00581aa8217 0xbea08cc00b0295 0x2c078411d8016 0x47e00581fa81e3))) (q (q (w 0x302090c00b0519 0x2c1b740c18016 0x2e00582b28257 0xac4318b4910c1) (w 0x3c21c80ec8057 0x3bc32580110052 0x21ea008c02b02e6 0xa6008802b01f2)) (q (w 0xa442a80330f89 0xec12640118022 0x1fc0fb80068053 0x285c00f817e8057) (w 0x1fc0fb808305c6 0x46408780ef00d6 0x3bc015401f8022 0x7c137810f00d6)))) (q (q (q (w 0x163c0bf401f8022 0xcc0fb808305c6 0x46408780ef00d6 0x44087807f0022) (w 0x7c01980288023 0x6c29040118022 0x6e34086f70e36 0x5604e843d0029)) (q (w 0x6ec2eb843d030d 0x1fc037862d0c5e 0x2b4c06c80f102c6 0x2ac01e80e708aa) (w 0x115424e8bcd0022 0x212c046887b0f26 0x29402b8000803f 0x15a40ba81430302))) (q (q (w 0x1b4c340887d063a 0x2064089850311f6 0x218c00f882d17e2 0x31c042867a8003) (w 0x7e39080250f3e 0x96066809f0509 0xa603280670509 0xae033810100b1)) (q (w 0x285c142806501a1 0x1ac42580c10056 0x342000c8570002 0xac14280650266) (w 0x7a019c06b0182 0x1b6444c86851502 0x2ba00fc6d30dae 0x21c07e81c90986))))))))) (q (q (q (q (q (q (q (w 0x1ca4071804d016e 0x81c11a809080af 0x1d7419c896f06be 0x15c14f86d50d86) (w 0x5ec1c8833d01d6 0x1b4101807c80af 0x2dc07580fb0206 0x38c02b8871009a)) (q (w 0x1e4c40c886b10ee 0xc0404340578022 0x133428d89a30e3a 0xcf428180570f5e) (w 0x4443583911032 0x1c742fb8d4e80af 0x21ea02ccb550a36 0x3dc142405780ae))) (q (q (w 0x13405c80f101f6 0x161c438879301c6 0x162032c01110d6 0x21c403280350a06) (w 0xcf423080570b0e 0x4008886b1032 0x24c0a2403590c6 0x1b4c340851f06c6)) (q (w 0x15e19e88fb114e 0x12643b833d0091 0x88413381c503e9 0x1a040348729116e) (w 0x18ec11c82350d06 0x1d043a3836306be 0x2b8c02a8c7d0d9e 0x21dc265804909fe)))) (q (q (q (w 0x440bd833d10d6 0x12640c8bf1063a 0x19628f88cd066d 0x10d2024c04910c5) (w 0x134c48481cf019e 0xc8a034c4cd060a 0x1be19e8ae703fe 0x242408b839716f1)) (q (w 0x1a6185830500d2 0x237434287210195 0x21636a86d70db2 0x198c03486b304fd) (w 0xc2c042836304ae 0x22dc540806f060a 0x2b9c27f801b1132 0x1243d78d99099a))) (q (q (w 0xcf401a813d14fa 0x206443b886b10c6 0x20b40088bf10002 0xbdc081807c8037) (w 0xa1403180a900b6 0x1e4142403581e2 0x18e06080498172 0x2c0608a530069)) (q (w 0x2b9a005c793020e 0x18c3d783430a06 0x6c41688630016 0xdca000c8570002) (w 0x2e03982950c9a 0xa1400dc10100b5 0x16e06680d3006b 0x1ac06080730049))))) (q (q (q (q (w 0xa14033801a804b 0x34f402489fc8037 0x304045811f013e 0x126039809900d6) (w 0x6a01ac0e90069 0x10ec438401b819a 0x16142c3826517a2 0x16421b86e30986)) (q (w 0x1dd41be85030722 0xa6419984b30012 0x19340058c790162 0x2643c9886310d6) (w 0x4405f884b00e6 0x19e000885710f6 0x1cc433585870019 0x136c21e874c801b))) (q (q (w 0x5201ec03d09d2 0x18e41398621049e 0x17c01e81110146 0x9400d83590006) (w 0x2c326829500e6 0x94573884a804b 0x38419981b70a06 0x2643c988630016)) (q (w 0x442b887b0f5e 0x1c74021400180ce 0x552012c0870d06 0x11545ba82490cba) (w 0x1e4201ec0110936 0xc72021c05102de 0x205c021803d0986 0x20ac000820902de)))) (q (q (q (w 0x4104816f0066 0x128c07180fe807b 0x440b788688087 0x2a8c678863a80a3) (w 0x25ec012839118fa 0x161c0f68a7d00aa 0x14ec43988490722 0x10c3c88bf1067a)) (q (w 0x14402680b9006a 0x4104816f007a 0x8240b78063102e 0x5bc002886f0002) (w 0x40b7882b0002 0x140c1a18058804b 0x5bc42487ad099a 0x94000803d00a2))) (q (q (w 0x8ec000816f1056 0x69c07240258002 0x1e4403981230c72 0x4443483910132) (w 0x69c1e580a0806b 0x2043b9842d0526 0x1c740cf8ab70a32 0x130c04386970dc2)) (q (w 0x140c089834b006a 0x1e4432480730172 0xe44002886f0132 0x14a01ac01110d2) (w 0x86c06f86070392 0xd43d6879b099a 0x21a44378849102e 0x264002879110c2)))))) (q (q (q (q (q (w 0x1614008864900e6 0xa4448f89cd0092 0x410480250002 0x96008886a8003) (w 0x7c41ea869d159d 0x10dc3868b5d04be 0xeac2c3857f03da 0x131c2678b4f04ea)) (q (w 0x14ec5f884fb08fa 0x20b419e87af10ee 0x4943ee8001024a 0x20b419e80bf004a) (w 0x4018884b0002 0x1f403680c4806b 0x8ac1d6812100fe 0x120420383ba807b))) (q (q (w 0x7642ea827d0b02 0x19446788d704a6 0x16c21b830100fe 0xf406e80610eea) (w 0x20b4438833d0456 0x401a84fb08fa 0xc442587930022 0x1ada01ac87b0002)) (q (w 0x9fc65280db081a 0x96c45388a90a3e 0xcf41788057046a 0x21dc41685b31a2e) (w 0xd408d8bf109f6 0x20c03f40358002 0x2064095811d0252 0x401887931096)))) (q (q (q (w 0xa5c01f403d806a 0x161c1428027012e 0x12c404784730756 0x2fc435813d128e) (w 0x1ac23e824d0056 0x6a013c011023e 0xae0fb812f00fe 0x1f7421684c3004d)) (q (w 0x6e41998115169e 0x20b409e84fb05d2 0x11f4126802b017e 0xbc0f940278002) (w 0x1c2409c86a50e6e 0x23c1d58587006e 0x141438d84b104ea 0x13ec29d80270212))) (q (q (w 0x21ac43b8839027a 0x93405f87af105a 0x4440c800108fa 0x11c0208376804f) (w 0x23c58781390eea 0x6e428f842d0962 0x21c40cb82e70e36 0x1ac05f802b004e)) (q (w 0x11f443d8819049a 0xf409e803509f6 0x8a013c0110002 0x57c084804706a6) (w 0x1842c2820d00fe 0x35c142899f018a 0x1d406480c30c1a 0x44002886f10d2))))) (q (q (q (q (w 0x130c165851a8047 0x1dc658833d0046 0x5bc437882b0f22 0x9c01d800509f6) (w 0x8e169800108fa 0x1ea4436801f04d5 0x79423d833d11f6 0x2fc400284fb190a)) (q (w 0x7e05f80010236 0x7c43781e51055 0x9c00280010046 0x11f4013803b06d2) (w 0x4ac082401f8002 0x5bc3c888171962 0xe40cf402386d2 0x1c341ea869d0cf2))) (q (q (w 0x80421b843304be 0x7b461e8b5d090a 0x161c19981090f6a 0x1eb452082e305ce) (w 0x2fc29d806b0056 0x21cc434886f102e 0x1427d816f106a 0x11f401d801f0046)) (q (w 0xda40088001004e 0x9c000847d0076 0x130c645832e803f 0x2c19981150fba) (w 0x6c43d80030c9a 0x4404c879300e6 0x7c04c847d0962 0x91400040038002)))) (q (q (q (w 0xa4400c40038006 0x2fc016400b86b6 0x2c16980050522 0x12bc59a8848800b) (w 0x20a404c847d000a 0x1600f80030002 0x205c015811f01a9 0x11f401d83690522)) (q (w 0x14000801f0006 0x411d88628003 0x213c0e6886a8003 0xe00888690002) (w 0x11f401289f70c3d 0xe00880010006 0x3cc004804f0509 0x192c056809501e2))) (q (q (w 0x10e42da40058942 0x1fc325800f0c5e 0x1c40ac815e8013 0x42c04d81a30202) (w 0x149c2df89d10bde 0x2402580a704ee 0x192c002807f0506 0x42508b7b10f6)) (q (w 0x16000808d02e2 0x18fc05a81b3190d 0x27c142845d0266 0x4403580c1023e) (w 0x22402280148013 0x100c01481b50506 0x6c42d3874500fe 0x2f42c18c9d0a6a))))))) (q (q (q (q (w 0x4432584550932 0x7145308bc88017 0x80c09388710eea 0x43413285b704ee) (w 0x139c02680f51256 0x3452007cb7b0c96 0x1a0446e88991602 0x3c6cc81430d06)) (q (w 0x4f4089800b1096 0xc005cb7b00ba 0x20b2007c001000a 0x1740078015990a) (w 0x1ec006400f8002 0x1a0434384c909a2 0xbd40a18b7710e2 0x1ebc6cc83910212))) (q (q (w 0x1fc026884b0106 0x20e440c80090066 0x192c09e800316f6 0x72006c35b0002) (w 0x100400680151426 0x360008005001e 0x2ef400e800b1059 0x1a005c0010b0a)) (q (w 0x1fc1d681b30042 0x161c00480c110e2 0x2ef4005881900d6 0x4046800d0b0a) (w 0x21ea001c0050006 0xc42a800116f6 0x22bc0618b028007 0x129c3258013163e)))) (q (q (w 0x11f4000801101ce 0xc400140058f26 0x1600180051096 0x1b4c34087ff0421) (w 0xd0c3ac840b0486 0x94c3d78509022a 0x93441680bb0166 0x4325801d0026)) (q (w 0x1441c887708fa 0x194400b40058006 0x21ec002c001000a 0xc3e2800113ee) (w 0xa 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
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
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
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
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  intro h15 h16 h20 h28 h36 h44 h56 h58 h59 h60 h62 h63 h64 h79 h92 h100 h122 h123 h126 h127
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2678281 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4044,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z972,(R u101 Z1937 101),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨Z300,Z1213,(R (R Z2193 u44 44) u59 59),Z3432⟩,⟨Z507,Z1500,(R u15 Z2391 15),Z3715⟩,⟨Z690,(R u37 (R u1 Z1677 1) 37),(R Z2645 u123 123),Z3925⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4070,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1050 21),(R u101 Z1995 101),(R u126 (R u121 Z3137 121) 126)⟩,⟨Z404,(R u57 Z1239 57),Z2256,Z3500⟩,⟨(R u15 Z529 15),(R u126 Z1539 126),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3762⟩,⟨Z814,(R Z1760 u100 100),(R Z2696 u100 100),Z3950⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4116,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1104 85),Z2052,(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨Z465,(R (R Z1312 u28 28) u58 58),Z2325,Z3572⟩,⟨(R (R Z587 u16 16) u44 44),(R u63 Z1562 63),Z2541,Z3816⟩,⟨(R u85 (R u65 Z862 65) 85),(R u36 Z1825 36),(R u126 Z2794 126),Z3998⟩⟩,⟨⟨⟨Z175,(R Z4137 u56 56),Z175,Z175⟩,(R u21 Z1143 21),Z2117,Z3322⟩,⟨Z488,Z1384,(R u126 Z2367 126),Z3653⟩,⟨(R Z616 u92 92),(R (R Z1630 u16 16) u64 64),Z2601,Z3884⟩,⟨Z929,(R u101 Z1898 101),Z2889,(R Z4024 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4052,(R u65 Z23 65),(R u65 Z23 65)⟩,Z988,(R u37 Z1959 37),(R u121 Z2942 121)⟩,⟨Z332,Z1219,Z2201,Z3437⟩,⟨Z512,Z1512,(R u63 (R u15 Z2401 15) 63),Z3721⟩,⟨Z700,(R u101 (R u65 Z1704 65) 101),(R (R (R Z2669 u20 20) u56 56) u60 60),Z3931⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4074,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1062 85),(R u101 Z1999 101),(R u126 Z3198 126)⟩,⟨Z429,(R u121 Z1265 121),Z2265,Z3519⟩,⟨Z541,Z1543,Z2471,Z3776⟩,⟨Z818,(R u36 Z1771 36),(R u37 (R u21 Z2716 21) 37),Z3954⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4120 u56 56),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1109 85),Z2064,(R u126 Z3303 126)⟩,⟨Z471,(R (R Z1336 u92 92) u122 122),Z2336,Z3578⟩,⟨Z592,(R u63 Z1571 63),(R Z2566 u58 58),Z3825⟩,⟨Z883,(R u36 Z1837 36),Z2806,Z4007⟩⟩,⟨⟨⟨Z184,(R Z4144 u56 56),Z184,Z184⟩,(R u85 Z1157 85),(R (R Z2141 u44 44) u58 58),Z3328⟩,⟨Z495,(R (R Z1392 u92 92) u123 123),(R u126 Z2372 126),Z3661⟩,⟨(R u15 Z622 15),Z1640,(R Z2618 u59 59),(R Z3900 u20 20)⟩,⟨Z936,(R u37 Z1908 37),Z2906,(R Z4028 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4057,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1034,(R u37 Z1969 37),(R (R Z3099 u122 122) u123 123)⟩,⟨Z360,Z1223,(R Z2219 u123 123),Z3456⟩,⟨(R u15 Z517 15),Z1527,(R (R Z2434 u79 79) u127 127),Z3742⟩,⟨Z712,(R u36 Z1726 36),Z2678,(R Z3936 u56 56)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4086,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u85 (R Z1075 u69 69) 85),Z2020,(R u126 (R Z3205 u122 122) 126)⟩,⟨(R u65 Z443 65),(R u121 Z1277 121),(R Z2274 u100 100),Z3525⟩,⟨Z548,Z1547,Z2484,Z3784⟩,⟨Z822,Z1782,(R u101 (R u85 Z2742 85) 101),(R Z3981 u20 20)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4126,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1128,(R u57 Z2076 57),Z3307⟩,⟨Z475,(R (R Z1340 u92 92) u122 122),Z2347,Z3613⟩,⟨Z598,Z1584,Z2583,Z3861⟩,⟨Z920,(R (R u36 Z1844 36) u44 44),(R Z2829 u56 56),(R Z4011 u60 60)⟩⟩,⟨⟨⟨Z262,(R Z4151 u60 60),Z262,Z262⟩,(R u85 Z1168 85),Z2161,Z3339⟩,⟨Z499,(R u85 Z1475 85),Z2382,Z3668⟩,⟨Z663,Z1648,Z2630,Z3911⟩,⟨Z956,(R u37 Z1913 37),Z2910,Z4034⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z4062 u60 60),(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z1039 u92 92),(R u101 Z1985 101),(R (R Z3104 u92 92) u122 122)⟩,⟨Z400,Z1228,Z2250,Z3463⟩,⟨Z521,(R u126 Z1533 126),(R (R Z2457 u16 16) u44 44),Z3756⟩,⟨(R (R u15 Z746 15) u16 16),Z1732,Z2686,Z3944⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4097 u60 60),(R u1 Z100 1),(R u1 Z100 1)⟩,(R u21 Z1080 21),Z2045,(R u126 (R Z3210 u122 122) 126)⟩,⟨Z459,Z1296,Z2299,Z3563⟩,⟨(R Z560 u79 79),Z1558,Z2488,Z3791⟩,⟨(R Z826 u79 79),Z1811,(R (R Z2777 u56 56) u62 62),Z3988⟩⟩,⟨⟨⟨(R u36 Z156 36),Z4133,(R u36 Z156 36),(R u36 Z156 36)⟩,(R u21 Z1132 21),(R u121 Z2100 121),Z3317⟩,⟨Z479,(R (R Z1365 u28 28) u59 59),(R u126 Z2358 126),Z3618⟩,⟨Z609,(R (R Z1605 u79 79) u127 127),(R Z2591 u122 122),Z3880⟩,⟨Z924,(R u101 Z1890 101),Z2851,(R Z4019 u20 20)⟩⟩,⟨⟨⟨Z288,(R Z4157 u60 60),Z288,Z288⟩,Z1182,(R Z2168 u122 122),Z3390⟩,⟨Z503,(R u85 Z1488 85),Z2387,Z3708⟩,⟨(R (R Z670 u69 69) u79 79),(R Z1657 u92 92),Z2639,Z3921⟩,⟨Z968,(R u101 Z1933 101),(R u57 Z2925 57),Z4040⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4046 u56 56),(R u65 Z19 65),(R u65 Z19 65)⟩,Z980,(R u101 Z1938 101),(R u121 Z2939 121)⟩,⟨(R u15 Z305 15),Z1215,(R (R Z2194 u44 44) u59 59),Z3433⟩,⟨Z508,Z1501,(R u63 (R u15 Z2392 15) 63),Z3716⟩,⟨(R Z694 u16 16),(R u101 (R u65 Z1692 65) 101),(R Z2646 u123 123),Z3927⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4071,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1996 101),(R u126 (R u121 Z3138 121) 126)⟩,⟨Z405,(R u57 Z1242 57),Z2259,Z3501⟩,⟨(R u15 Z530 15),Z1540,Z2465,Z3763⟩,⟨Z815,(R Z1761 u100 100),(R Z2697 u100 100),Z3951⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4117,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1106 85),Z2053,(R u63 (R Z3237 u59 59) 63)⟩,⟨Z466,(R Z1313 u58 58),Z2329,Z3574⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),(R u63 (R u15 Z1563 15) 63),(R Z2562 u58 58),Z3820⟩,⟨(R u85 (R u65 Z868 65) 85),(R u36 Z1828 36),(R u126 Z2796 126),Z4000⟩⟩,⟨⟨⟨Z178,(R Z4138 u60 60),Z178,Z178⟩,(R u21 Z1144 21),Z2135,Z3323⟩,⟨Z489,(R (R Z1389 u92 92) u123 123),Z2368,Z3654⟩,⟨(R Z617 u92 92),(R (R (R Z1631 u16 16) u28 28) u64 64),Z2613,Z3885⟩,⟨Z930,(R u101 (R Z1904 u69 69) 101),Z2897,(R Z4025 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4054,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1027,(R u37 Z1960 37),(R u121 Z2943 121)⟩,⟨Z333,Z1220,Z2205,Z3439⟩,⟨(R u15 Z513 15),Z1514,Z2409,Z3722⟩,⟨Z701,Z1712,Z2674,Z3932⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4075 u56 56),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1065 85),(R u101 Z2000 101),(R u126 Z3199 126)⟩,⟨(R u65 Z434 65),(R u121 Z1268 121),Z2268,Z3521⟩,⟨Z542,(R u126 Z1544 126),Z2474,Z3780⟩,⟨Z819,(R u36 Z1773 36),(R u37 (R u21 Z2719 21) 37),Z3955⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4121 u60 60),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1110 85),(R u57 Z2067 57),(R u126 Z3304 126)⟩,⟨Z472,(R (R Z1337 u92 92) u122 122),Z2340,Z3579⟩,⟨Z593,(R u63 (R u15 Z1572 15) 63),(R Z2567 u58 58),Z3830⟩,⟨Z901,(R (R u36 Z1839 36) u44 44),(R u63 Z2823 63),Z4008⟩⟩,⟨⟨⟨(R Z189 u100 100),(R Z4145 u60 60),(R Z189 u100 100),(R Z189 u100 100)⟩,(R u85 Z1159 85),(R (R Z2143 u44 44) u58 58),Z3331⟩,⟨Z496,(R Z1393 u123 123),(R u126 Z2374 126),Z3663⟩,⟨(R Z643 u5 5),Z1641,(R Z2619 u59 59),Z3905⟩,⟨Z953,(R u37 Z1910 37),Z2907,(R Z4029 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4058,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1036 u92 92),(R u37 Z1970 37),(R (R (R Z3100 u92 92) u122 122) u123 123)⟩,⟨Z372,Z1225,(R Z2220 u123 123),Z3458⟩,⟨(R u15 Z518 15),Z1529,Z2435,Z3746⟩,⟨Z718,(R u36 Z1727 36),Z2680,(R Z3937 u60 60)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4088,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1077 21),(R u36 Z2022 36),(R u126 (R Z3206 u122 122) 126)⟩,⟨(R u65 Z447 65),(R u121 Z1280 121),(R Z2275 u100 100),Z3545⟩,⟨Z554,Z1553,Z2485,Z3786⟩,⟨Z823,Z1785,(R u101 (R u85 Z2745 85) 101),(R Z3982 u20 20)⟩⟩,⟨⟨⟨Z139,Z4128,Z139,Z139⟩,Z1129,(R u57 Z2080 57),Z3308⟩,⟨Z476,Z1341,(R Z2353 u62 62),Z3614⟩,⟨Z600,(R (R Z1602 u79 79) u127 127),Z2586,Z3866⟩,⟨Z921,(R u37 Z1873 37),Z2838,(R Z4012 u60 60)⟩⟩,⟨⟨⟨(R Z270 u5 5),(R Z4154 u56 56),(R Z270 u5 5),(R Z270 u5 5)⟩,(R u85 Z1169 85),(R Z2164 u122 122),Z3341⟩,⟨Z500,(R u85 Z1481 85),Z2383,Z3670⟩,⟨(R (R Z665 u69 69) u79 79),(R Z1654 u92 92),Z2632,(R Z3914 u56 56)⟩,⟨(R Z957 u20 20),(R u37 Z1915 37),Z2911,Z4035⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4066,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1040 u92 92),(R u101 Z1986 101),Z3105⟩,⟨Z401,Z1231,Z2252,Z3465⟩,⟨Z522,(R u126 Z1536 126),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3758⟩,⟨(R (R u15 Z747 15) u16 16),Z1755,Z2688,Z3945⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4098 u60 60),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1083 21),Z2046,(R (R u63 (R Z3232 u59 59) 63) u64 64)⟩,⟨Z460,Z1305,(R u101 Z2304 101),Z3564⟩,⟨(R Z564 u79 79),(R u15 Z1559 15),(R u57 Z2490 57),Z3799⟩,⟨(R Z827 u79 79),(R Z1813 u100 100),(R u126 Z2790 126),Z3991⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4134,(R u36 Z159 36),(R u36 Z159 36)⟩,(R u21 Z1133 21),(R u121 Z2102 121),Z3318⟩,⟨Z480,(R (R Z1366 u28 28) u59 59),(R u126 Z2361 126),Z3619⟩,⟨(R Z612 u92 92),Z1606,(R Z2592 u122 122),Z3881⟩,⟨Z925,(R u101 Z1891 101),(R Z2856 u127 127),(R Z4020 u20 20)⟩⟩,⟨⟨⟨Z289,(R (R Z4162 u56 56) u60 60),Z289,Z289⟩,Z1190,(R Z2169 u122 122),Z3410⟩,⟨Z504,(R u85 Z1490 85),(R u63 Z2388 63),Z3710⟩,⟨Z671,(R Z1658 u92 92),(R Z2641 u123 123),(R Z3922 u20 20)⟩,⟨Z969,(R u101 Z1934 101),(R u57 Z2926 57),Z4041⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z4047 u60 60),(R u65 Z21 65),(R u65 Z21 65)⟩,Z983,(R u101 Z1941 101),(R u121 Z2940 121)⟩,⟨(R u15 Z308 15),Z1216,(R (R Z2195 u44 44) u59 59),Z3434⟩,⟨Z510,Z1503,(R u63 Z2394 63),Z3718⟩,⟨(R Z697 u16 16),(R u101 (R u65 Z1698 65) 101),Z2647,Z3929⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4072,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1060 85),(R u101 Z1997 101),(R u121 Z3150 121)⟩,⟨(R u1 Z411 1),(R u57 Z1245 57),Z2261,Z3505⟩,⟨(R u15 Z531 15),(R u126 Z1541 126),Z2468,Z3764⟩,⟨Z816,Z1765,(R Z2699 u100 100),Z3952⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4118,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1107 85),Z2057,(R u126 Z3301 126)⟩,⟨Z469,(R (R Z1314 u28 28) u58 58),Z2330,Z3575⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),(R u63 Z1566 63),(R Z2563 u58 58),Z3823⟩,⟨(R u85 (R u65 Z873 65) 85),(R u36 Z1830 36),(R u126 Z2797 126),Z4002⟩⟩,⟨⟨⟨Z179,Z4141,Z179,Z179⟩,(R u21 Z1145 21),(R (R Z2138 u44 44) u58 58),Z3325⟩,⟨Z491,(R (R Z1390 u92 92) u123 123),(R u126 Z2369 126),Z3656⟩,⟨(R u15 Z619 15),(R (R (R Z1632 u16 16) u28 28) u64 64),(R Z2615 u59 59),Z3886⟩,⟨Z932,(R u37 Z1906 37),Z2901,(R Z4026 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4055,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1028,(R u37 Z1961 37),(R u121 Z2944 121)⟩,⟨(R (R Z352 u69 69) u79 79),Z1221,Z2214,Z3445⟩,⟨Z515,Z1517,Z2413,Z3724⟩,⟨Z709,(R u36 Z1723 36),Z2675,Z3933⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4076 u60 60),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1066 85),Z2011,(R u126 Z3200 126)⟩,⟨(R u65 Z437 65),(R u121 Z1271 121),(R Z2270 u100 100),Z3522⟩,⟨Z546,(R u126 Z1545 126),Z2480,Z3782⟩,⟨Z820,(R u36 Z1774 36),(R u37 (R u21 Z2720 21) 37),(R Z3957 u56 56)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4124,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1111 85),(R u57 Z2070 57),(R u126 Z3305 126)⟩,⟨Z473,(R (R Z1338 u92 92) u122 122),Z2342,Z3602⟩,⟨Z595,(R u63 (R u15 Z1573 15) 63),Z2579,Z3835⟩,⟨Z903,(R (R u36 Z1842 36) u44 44),(R u63 Z2824 63),(R Z4009 u56 56)⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4148,(R Z190 u100 100),(R Z190 u100 100)⟩,(R u85 Z1166 85),Z2156,Z3333⟩,⟨Z497,(R u21 Z1449 21),(R u126 Z2375 126),Z3665⟩,⟨Z650,Z1642,Z2623,Z3907⟩,⟨Z954,(R u37 Z1911 37),Z2908,(R (R Z4030 u20 20) u56 56)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4060,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z1037 u92 92),(R u37 Z1972 37),(R (R (R Z3101 u92 92) u122 122) u123 123)⟩,⟨Z391,Z1226,(R Z2221 u123 123),Z3460⟩,⟨(R u15 Z519 15),(R u126 Z1530 126),Z2437,Z3747⟩,⟨Z722,(R u36 Z1728 36),Z2682,Z3942⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4095 u56 56),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1078 21),Z2026,(R u126 (R Z3207 u122 122) 126)⟩,⟨(R u65 Z449 65),Z1282,Z2276,Z3546⟩,⟨Z558,Z1554,Z2486,Z3787⟩,⟨(R Z824 u79 79),Z1808,(R u101 (R u85 Z2746 85) 101),Z3984⟩⟩,⟨⟨⟨Z141,(R Z4129 u56 56),Z141,Z141⟩,(R u21 Z1130 21),(R u121 Z2093 121),Z3309⟩,⟨Z477,(R (R Z1363 u28 28) u59 59),(R Z2354 u62 62),Z3615⟩,⟨Z604,(R (R Z1603 u79 79) u127 127),(R Z2588 u122 122),Z3868⟩,⟨Z922,(R u37 (R Z1888 u5 5) 37),Z2839,(R Z4017 u20 20)⟩⟩,⟨⟨⟨Z284,(R Z4155 u56 56),Z284,Z284⟩,(R u85 Z1170 85),(R Z2166 u122 122),Z3375⟩,⟨Z501,(R u85 Z1482 85),(R u63 Z2385 63),Z3672⟩,⟨(R (R Z666 u69 69) u79 79),(R Z1655 u92 92),Z2633,(R Z3915 u60 60)⟩,⟨(R Z959 u20 20),Z1931,(R u57 Z2923 57),Z4037⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4068,(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z1041 u92 92),(R u101 Z1987 101),(R u63 (R u57 Z3117 57) 63)⟩,⟨Z402,Z1232,Z2253,Z3467⟩,⟨(R u15 Z524 15),Z1537,(R (R Z2459 u16 16) u64 64),Z3759⟩,⟨(R (R u15 Z748 15) u16 16),Z1756,Z2691,Z3946⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4114,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1086 21),Z2047,(R (R u63 (R Z3233 u59 59) 63) u64 64)⟩,⟨Z462,(R (R Z1310 u28 28) u58 58),(R u101 Z2316 101),Z3569⟩,⟨Z565,(R u63 Z1560 63),(R u121 Z2516 121),Z3800⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z1814 u100 100),Z2792,Z3992⟩⟩,⟨⟨⟨Z172,Z4135,Z172,Z172⟩,(R u21 Z1140 21),(R u121 Z2106 121),Z3319⟩,⟨Z484,(R Z1367 u59 59),(R u126 Z2365 126),Z3620⟩,⟨(R Z614 u92 92),(R (R Z1627 u16 16) u28 28),(R Z2593 u122 122),Z3882⟩,⟨Z927,(R u101 Z1894 101),(R Z2858 u127 127),(R Z4021 u20 20)⟩⟩,⟨⟨(R Z296 u69 69),Z1196,Z2170,Z3412⟩,⟨Z505,(R u85 Z1493 85),(R u15 Z2389 15),Z3712⟩,⟨Z678,(R u37 (R u1 Z1666 1) 37),(R Z2642 u123 123),Z3923⟩,⟨Z970,(R u101 Z1935 101),(R u57 Z2927 57),Z4042⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4050,(R u65 Z22 65),(R u65 Z22 65)⟩,Z985,Z1958,(R u121 Z2941 121)⟩,⟨(R Z323 u5 5),Z1217,Z2198,Z3436⟩,⟨Z511,Z1511,(R u63 Z2399 63),Z3719⟩,⟨Z698,(R u101 (R u65 Z1703 65) 101),(R u36 Z2650 36),Z3930⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4073,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1061 85),(R u101 Z1998 101),(R u126 Z3192 126)⟩,⟨(R u1 Z417 1),(R u57 Z1251 57),Z2262,Z3517⟩,⟨Z532,(R u126 Z1542 126),Z2470,Z3775⟩,⟨Z817,(R u36 Z1770 36),(R u37 (R u21 Z2710 21) 37),Z3953⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4119,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1108 85),(R Z2060 u100 100),(R u126 Z3302 126)⟩,⟨Z470,Z1331,Z2333,Z3577⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),(R u63 (R u15 Z1569 15) 63),(R Z2565 u58 58),Z3824⟩,⟨(R u85 (R u65 Z875 65) 85),(R u36 Z1831 36),Z2802,Z4004⟩⟩,⟨⟨⟨Z181,Z4142,Z181,Z181⟩,(R u85 Z1156 85),(R (R Z2140 u44 44) u58 58),Z3327⟩,⟨Z492,(R (R Z1391 u92 92) u123 123),(R u126 Z2371 126),Z3658⟩,⟨(R u15 Z621 15),Z1635,(R Z2616 u59 59),Z3899⟩,⟨Z934,(R u37 Z1907 37),Z2902,(R Z4027 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4056,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1031,(R u37 Z1962 37),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨Z353,Z1222,(R Z2217 u123 123),Z3449⟩,⟨Z516,(R Z1525 u62 62),(R (R Z2432 u79 79) u127 127),Z3737⟩,⟨Z710,(R u36 Z1724 36),Z2677,Z3934⟩⟩,⟨⟨⟨Z88,Z4082,Z88,Z88⟩,(R u85 Z1069 85),(R u36 Z2016 36),(R u126 Z3204 126)⟩,⟨(R u65 Z441 65),(R u121 Z1274 121),(R Z2271 u100 100),Z3524⟩,⟨Z547,(R u126 Z1546 126),Z2482,Z3783⟩,⟨Z821,(R u36 Z1775 36),(R u101 (R u85 Z2736 85) 101),(R Z3958 u60 60)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4125,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1112 85),(R u57 Z2074 57),(R u126 Z3306 126)⟩,⟨Z474,(R Z1339 u122 122),Z2344,Z3603⟩,⟨Z596,Z1580,Z2580,Z3854⟩,⟨(R Z906 u20 20),(R (R u36 Z1843 36) u44 44),(R u63 Z2826 63),(R Z4010 u56 56)⟩⟩,⟨⟨⟨Z261,(R Z4150 u56 56),Z261,Z261⟩,(R u85 Z1167 85),Z2158,Z3337⟩,⟨Z498,(R u21 Z1452 21),Z2377,Z3666⟩,⟨Z651,Z1646,Z2626,Z3908⟩,⟨Z955,(R u37 Z1912 37),Z2909,(R (R Z4031 u20 20) u60 60)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4061 u56 56),Z35,Z35⟩,Z1038,(R u37 Z1974 37),(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,⟨Z396,Z1227,(R Z2222 u123 123),Z3462⟩,⟨Z520,Z1532,(R (R Z2456 u44 44) u64 64),Z3749⟩,⟨Z723,Z1729,Z2684,(R Z3943 u20 20)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4096 u56 56),(R u1 Z99 1),(R u1 Z99 1)⟩,(R u21 Z1079 21),(R u36 Z2029 36),(R u126 (R Z3209 u122 122) 126)⟩,⟨Z455,Z1288,(R u37 Z2285 37),Z3551⟩,⟨(R Z559 u79 79),(R u63 Z1557 63),Z2487,Z3789⟩,⟨(R Z825 u79 79),Z1809,Z2753,Z3986⟩⟩,⟨⟨⟨(R u36 Z150 36),(R Z4130 u60 60),(R u36 Z150 36),(R u36 Z150 36)⟩,(R u21 Z1131 21),(R u121 Z2096 121),(R Z3315 u127 127)⟩,⟨Z478,(R (R Z1364 u28 28) u59 59),Z2356,Z3616⟩,⟨Z606,(R (R Z1604 u79 79) u127 127),(R Z2589 u122 122),Z3875⟩,⟨Z923,(R u101 Z1889 101),Z2842,(R Z4018 u20 20)⟩⟩,⟨⟨⟨Z287,(R Z4156 u60 60),Z287,Z287⟩,Z1180,(R Z2167 u122 122),Z3384⟩,⟨Z502,(R u85 Z1487 85),(R u15 Z2386 15),Z3707⟩,⟨(R (R Z668 u69 69) u79 79),Z1656,Z2636,Z3918⟩,⟨Z967,(R u101 Z1932 101),(R u57 Z2924 57),Z4039⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z4069,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1044 21),(R u101 Z1988 101),(R u63 (R u57 Z3118 57) 63)⟩,⟨Z403,Z1235,Z2255,Z3488⟩,⟨Z528,Z1538,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3760⟩,⟨(R (R u15 Z749 15) u16 16),Z1758,(R Z2694 u100 100),Z3948⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4115,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1103 85),Z2051,(R (R u63 (R Z3234 u59 59) 63) u64 64)⟩,⟨Z463,(R (R Z1311 u28 28) u58 58),(R u101 Z2322 101),Z3570⟩,⟨(R (R Z586 u16 16) u28 28),(R u15 Z1561 15),Z2537,Z3810⟩,⟨(R u21 (R u1 Z842 1) 21),(R u36 Z1824 36),(R u126 Z2793 126),Z3996⟩⟩,⟨⟨⟨Z173,Z4136,Z173,Z173⟩,(R u21 Z1142 21),Z2112,Z3321⟩,⟨Z486,Z1379,Z2366,Z3652⟩,⟨(R Z615 u92 92),(R (R (R Z1629 u16 16) u28 28) u64 64),Z2594,Z3883⟩,⟨Z928,(R u101 Z1895 101),Z2887,(R Z4023 u20 20)⟩⟩,⟨⟨(R Z298 u69 69),(R (R Z1205 u20 20) u56 56),(R (R Z2191 u44 44) u59 59),Z3417⟩,⟨Z506,Z1496,(R u63 Z2390 63),Z3713⟩,⟨Z681,(R u37 (R u1 Z1672 1) 37),(R Z2644 u123 123),Z3924⟩,⟨Z971,(R u101 Z1936 101),(R u57 Z2928 57),Z4043⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
