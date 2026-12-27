import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s2695591 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 138552827412566) (lf 57349) (lf 57349)) (lf 4228243495) (lf 5839151123) (lf 68726725247036)) (node (lf 92918464454789) (lf 101716973658265) (lf 6375989279) (lf 3293509)) (node (lf 47830433718279) (lf 1859779) (lf 136904835915945) (lf 123155503644696)) (node (lf 95119098552453) (lf 1794255) (lf 62129856946225) (lf 16644333688))) (node (node (node (lf 1597587) (lf 131956831289446) (lf 1597587) (lf 1597587)) (lf 97318524493969) (lf 52232641372183) (lf 141304224686305)) (node (lf 9961593105864873598982) (lf 4094124061) (lf 140752589668512) (lf 3342673)) (node (lf 1677901844) (lf 47834058006599) (lf 1925227) (lf 117658213859356)) (node (lf 11342766215) (lf 1695823) (lf 9445818464107210014896) (lf 12080144436))) (node (node (lf 11074183301) (lf 33538661834789) (lf 14967070931) (lf 3211529)) (node (lf 12013707411) (lf 103915996946589) (lf 128108474179749) (lf 3342703)) (node (lf 10404369013426366930962) (lf 127008023109831) (lf 68726792429645) (lf 14362001438)) (node (lf 385069) (lf 1712209) (lf 2056403) (lf 15033172035))) (node (node (lf 13355901063) (lf 12416606375) (lf 1826911) (lf 3211559)) (node (lf 12147925139) (lf 12819316910) (lf 127008828350631) (lf 126453501706256)) (node (lf 123156108116112) (lf 110514274869385) (lf 1957999) (lf 1597603)) (node (lf 7315267629) (lf 101553901283135817486237712) (lf 136905708339384) (lf 117661166649416)))) (node (node (node (node (lf 548871) (lf 15772418144) (lf 548871) (lf 548871)) (lf 12819243183) (lf 14698602707) (lf 140754468946108)) (node (lf 110512261111941) (lf 4094124059) (lf 123160269373646) (lf 3293511)) (node (lf 10256777031044682629126) (lf 11953832472922519257092) (lf 132506789388457) (lf 15771828248)) (node (lf 125905424130181) (lf 5436448837) (lf 62129789829168) (lf 1376323))) (node (node (node (lf 1409359877) (lf 16108052592) (lf 1409359877) (lf 1409359877)) (lf 1080961229026328720) (lf 51682885550102) (lf 141303889133792)) (node (lf 360314359609671688) (lf 4094074925) (lf 1859683) (lf 3293533)) (node (lf 88520954929301) (lf 56629748359175) (lf 1007723) (lf 10469859356)) (node (lf 127005338427527) (lf 6375989319) (lf 1007715) (lf 123157382692916))) (node (node (lf 1006706695) (lf 32988906012708) (lf 1126021967331868826) (lf 3178773)) (node (lf 1220629) (lf 851282596235411612) (lf 1044961022799544484) (lf 83572547584016)) (node (lf 51131384569877) (lf 8486430125394151096454) (lf 110016824868412175078228012) (lf 876574)) (node (lf 1417379) (lf 53331750412305) (lf 1728691) (lf 15435874371))) (node (node (lf 13745036271623) (lf 855785096216887446) (lf 53332690001999) (lf 3162411)) (node (lf 99516071190661) (lf 507964) (lf 8781695141208057757862) (lf 136349106503696)) (node (lf 417827) (lf 1044945627757707400) (lf 7584210991) (lf 14362632278)) (node (lf 11879686309) (lf 123709085573265) (lf 8389615707) (lf 13422649416)))) (node (node (node (node (lf 1106053) (lf 126459138850916) (lf 1106053) (lf 1106053)) (lf 16040583343) (lf 1720468) (lf 8255168575)) (node (lf 110512261243017) (lf 16845873339) (lf 53332622934096) (lf 3244363)) (node (lf 118207768879239) (lf 15369576645) (lf 136905372803273) (lf 10469228572)) (node (lf 8412490009117514285188) (lf 7315497029) (lf 132507192107217) (lf 15033761888))) (node (node (node (lf 2483200005) (lf 136355548954736) (lf 2483200005) (lf 2483200005)) (lf 11289668610479358230546) (lf 1108003719927611542) (lf 3227907)) (node (lf 1204243) (lf 8389107757) (lf 1876069) (lf 3318163)) (node (lf 6789122479188201341064) (lf 98531217785703672605851654) (lf 2056427) (lf 138548935098396)) (node (lf 101716168335497) (lf 7449731087) (lf 811059) (lf 15772057652))) (node (node (lf 1543626759) (lf 103916265447589) (lf 68725987057741) (lf 3277079)) (node (lf 29139004497941) (lf 1564735) (lf 61029808365639) (lf 11275468816)) (node (lf 846764701413179532) (lf 40136939708425) (lf 139104396091597) (lf 16912449566)) (node (lf 1925295) (lf 62128917192781) (lf 2040055) (lf 1597547))) (node (node (lf 40133852274697) (lf 1107989974287171734) (lf 53332689936415) (lf 3326251)) (node (lf 12147990677) (lf 1597507) (lf 132506789404901) (lf 10200834072)) (node (lf 1466531) (lf 745549) (lf 110620845065368920025317422) (lf 15302156388)) (node (lf 11611185293) (lf 123709085556881) (lf 16980599003) (lf 138551887888456)))) (node (node (node (node (lf 1204359) (lf 136354743648356) (lf 1204359) (lf 1204359)) (lf 3288702993) (lf 1761367) (lf 8188051518)) (node (lf 86321394720901) (lf 16845856923) (lf 123710025113761) (lf 3178833)) (node (lf 963853893275631750) (lf 13758931077) (lf 9150666052579048063176) (lf 98966515908636)) (node (lf 1324083581831888902) (lf 15906513101) (lf 141303419347153) (lf 1925288))) (node (node (lf 11074084997) (lf 1532083) (lf 6376104027) (lf 3318163)) (node (lf 5570224147) (lf 68723570745373) (lf 59380406698020) (lf 3211631)) (node (lf 828750302635278472) (lf 113812943986823) (lf 62129722662957) (lf 12080021534)) (node (lf 8560081976655523119240) (lf 14966972615) (lf 2023651) (lf 13422362691))) (node (node (lf 10134560903) (lf 846777897163571348) (lf 12839366271999406604316) (lf 3293467)) (node (lf 86321931657363) (lf 516143) (lf 56631426072614) (lf 109960827043856)) (node (lf 123705863938201) (lf 40136872591368) (lf 130307497500845) (lf 12080930868)) (node (lf 1417261) (lf 53331750363153) (lf 2039929) (lf 16643981379))) (node (node (lf 92919001325703) (lf 16711622837) (lf 6376087583) (lf 3326257)) (node (lf 17044108140563) (lf 811075) (lf 136905372803303) (lf 10201096216)) (node (lf 55528894275589) (lf 1695949) (lf 131407143362735) (lf 1335403)) (node (lf 1433647) (lf 132506252353681) (lf 2072701) (lf 14362173526))))) (node (node (node (node (node (lf 155653) (lf 125359358771296) (lf 155653) (lf 155653)) (lf 7449468967) (lf 1761491) (lf 141304224768237)) (node (lf 110510650499205) (lf 136901614182553) (lf 105784551419033653416149022) (lf 3342661)) (node (lf 47830836371475) (lf 1613893) (lf 128108608430249) (lf 125354526933016)) (node (lf 125905692598437) (lf 1794243) (lf 62129856716849) (lf 16912449571))) (node (node (node (lf 873787397950718084) (lf 136354877866086) (lf 873787397950718084) (lf 873787397950718084)) (lf 132503030849705) (lf 51682885648454) (lf 141303956250849)) (node (lf 113261375774854) (lf 8389107771) (lf 1153045214564843680) (lf 3178845)) (node (lf 13745371906056) (lf 56630151028807) (lf 893035) (lf 123155772080156)) (node (lf 15503532199) (lf 5436465223) (lf 8892402629997261095088) (lf 13087703092))) (node (node (lf 13221666949) (lf 33538661834773) (lf 16846151899) (lf 3293449)) (node (lf 14161191059) (lf 139100905971885) (lf 130307497435301) (lf 3252619)) (node (lf 102265051635858) (lf 127007486173319) (lf 68726792429613) (lf 15033171998)) (node (lf 483373) (lf 53331750412361) (lf 2056371) (lf 15033983072))) (node (node (lf 13356032135) (lf 12819308711) (lf 53332690034775) (lf 3227943)) (node (lf 86321931657349) (lf 4228358193) (lf 131407143297191) (lf 9664552976)) (node (lf 1335331) (lf 1044949476249747652) (lf 7584211047) (lf 13422362659)) (node (lf 4094009381) (lf 123709085573321) (lf 140754200363192) (lf 123158724870216)))) (node (node (node (node (lf 286739) (lf 131956428636256) (lf 286739) (lf 286739)) (lf 16040468655) (lf 14430134419) (lf 139105000063164)) (node (lf 92919001391241) (lf 12819341499) (lf 122610177982670) (lf 3342663)) (node (lf 10268893331) (lf 11953940561512599404548) (lf 136904835899593) (lf 131951596797976)) (node (lf 125906229502117) (lf 6241787981) (lf 62129789599792) (lf 1597608))) (node (node (node (lf 2483101701) (lf 16643981419) (lf 2483101701) (lf 2483101701)) (lf 1466419) (lf 1108007568553951430) (lf 3162371)) (node (lf 7674638247921714299016) (lf 4094074909) (lf 6913040483) (lf 3342685)) (node (lf 88520954929289) (lf 56630687948871) (lf 1941739) (lf 15771861020)) (node (lf 15503515783) (lf 7449731143) (lf 1007699) (lf 125356405981236))) (node (node (lf 1543577607) (lf 32988906012692) (lf 68725987057755) (lf 3277077)) (node (lf 15944596496403) (lf 1135011022429913244) (lf 1062975421309026468) (lf 85771570872336)) (node (lf 88521223397525) (lf 8486466157489704943750) (lf 139104396091621) (lf 1925150)) (node (lf 1532077) (lf 62127843434513) (lf 1126035161941164210) (lf 15436636262))) (node (node (lf 40133852209159) (lf 1107989974287270054) (lf 6510338135) (lf 3195179)) (node (lf 10268876933) (lf 4161241136) (lf 9076843046387410583718) (lf 138548129792016)) (node (lf 811043) (lf 1044949476249747592) (lf 7449927759) (lf 15033172003)) (node (lf 12685025453) (lf 123709085556937) (lf 8389615675) (lf 15772221512)))) (node (node (node (node (lf 1204357) (lf 15301697636) (lf 1204357) (lf 1204357)) (lf 1450033) (lf 14094467220) (lf 7449862207)) (node (lf 6198790635083801870468) (lf 12819325083) (lf 6510329948) (lf 3260747)) (node (lf 14429659287) (lf 13490495621) (lf 136905372803241) (lf 10469269532)) (node (lf 8412526037914533249156) (lf 7315628109) (lf 132507192107185) (lf 15302197348))) (node (node (node (lf 4630683653) (lf 138554572243056) (lf 4630683653) (lf 4630683653)) (lf 1482931) (lf 1108007568553853078) (lf 3252619)) (node (lf 1543675923) (lf 8389107741) (lf 59930162520101) (lf 3178861)) (node (lf 720660063086346376) (lf 98531217821735768159698950) (lf 1941613) (lf 286750)) (node (lf 101716168319113) (lf 4058707078566841466894) (lf 679987) (lf 131953475846196))) (node (node (lf 2617434119) (lf 103916265447573) (lf 53332555702301) (lf 3293463)) (node (lf 29138736029701) (lf 4228341791) (lf 61029808136231) (lf 98965710602256)) (node (lf 52231030431767) (lf 44535120453641) (lf 139104396091565) (lf 1376291)) (node (lf 1532067) (lf 53331750395921) (lf 16577781975) (lf 1925315))) (node (node (lf 9740205138888510980100) (lf 1107989973884518550) (lf 6510338079) (lf 3178801)) (node (lf 12147925125) (lf 565315) (lf 136904835916005) (lf 10939990040)) (node (lf 1859747) (lf 745551) (lf 132507192058063) (lf 15435874339)) (node (lf 15906218149) (lf 132506252353737) (lf 16980598971) (lf 123159664394326)))) (node (node (node (node (lf 1335431) (lf 138553766936676) (lf 1335431) (lf 1335431)) (lf 7583703085) (lf 52232641470535) (lf 7382745150)) (node (lf 112710479126669) (lf 9224227824150620029082) (lf 141302345490593) (lf 3211601)) (node (lf 1253401) (lf 15369543813) (lf 8855486620552901755048) (lf 10469531676)) (node (lf 11745435815) (lf 15906480325) (lf 141303419347121) (lf 16107503728))) (node (node (lf 13221568645) (lf 1466515) (lf 6241869907) (lf 3326211)) (node (lf 3025491222364862709779) (lf 103916399665309) (lf 55531914428452) (lf 3244399)) (node (lf 828750302635262088) (lf 127008023060679) (lf 68727060930637) (lf 548894)) (node (lf 8560118005452542083208) (lf 16040714439) (lf 2023635) (lf 13423370312))) (node (node (lf 11208302727) (lf 828761849185206420) (lf 12839492374438441861148) (lf 3178789)) (node (lf 99516071190675) (lf 516127) (lf 60480052314150) (lf 117657408552976)) (node (lf 123705863938193) (lf 43985364631560) (lf 8855504637150434525356) (lf 548899)) (node (lf 3288703013) (lf 62127843385361) (lf 140754200477928) (lf 16644595832))) (node (node (lf 110511187370119) (lf 12416524441) (lf 6376054863) (lf 3227955)) (node (lf 47830433718291) (lf 1614019) (lf 132506789404873) (lf 13087473688)) (node (lf 10773132750418740527108) (lf 1679555) (lf 1080995317913600174) (lf 1925283)) (node (lf 3288719399) (lf 8855378520966094717072) (lf 68727664902236) (lf 15772336214))))) (node (node (node (node (node (lf 286725) (lf 126458870415456) (lf 286725) (lf 286725)) (lf 7449600047) (lf 1794259) (lf 139105067180221)) (node (lf 92919001325701) (lf 1116994424494424216) (lf 123710025195735) (lf 3211591)) (node (lf 47830836371463) (lf 55530505183301) (lf 136905372803301) (lf 126454038577176)) (node (lf 99517145063557) (lf 1053962173398220994) (lf 62129722499121) (lf 16912769148))) (node (node (node (lf 1089541) (lf 138553901154406) (lf 1089541) (lf 1089541)) (lf 132503030833321) (lf 51682885648406) (lf 141304157634784)) (node (lf 1187857) (lf 33539064504349) (lf 1153045214564843680) (lf 3195229)) (node (lf 1677901832) (lf 56630687899719) (lf 909419) (lf 125354795368476)) (node (lf 127004935774343) (lf 6376005711) (lf 9445818464106941382832) (lf 109963242962996))) (node (node (lf 13221798021) (lf 29140480991253) (lf 14698569883) (lf 3293453)) (node (lf 14161207443) (lf 139100905971869) (lf 1062977070778040516) (lf 3187075)) (node (lf 119859250946194) (lf 127008023044231) (lf 110016382146554406048989228) (lf 15301640222)) (node (lf 10994736881380318609442) (lf 62127843434569) (lf 1859795) (lf 15301640259))) (node (node (lf 7305658333200028598407) (lf 12416508055) (lf 6510338139) (lf 3309863)) (node (lf 99516339658901) (lf 4161241136) (lf 9076870068535266394310) (lf 15771762704)) (node (lf 303139) (lf 936859236700815496) (lf 62129856897103) (lf 13423108168)) (node (lf 7315234853) (lf 132505178595529) (lf 2056315) (lf 125357748158536)))) (node (node (node (node (lf 548883) (lf 136354475212896) (lf 548883) (lf 548883)) (lf 12819226791) (lf 14161584277) (lf 140754468831420)) (node (lf 110511187435657) (lf 12685107379) (lf 1843297) (lf 3162443)) (node (lf 118207768879251) (lf 13758963909) (lf 136904835899561) (lf 136349643374616)) (node (lf 125906229436549) (lf 7315529805) (lf 62129655382064) (lf 13423149128))) (node (node (node (lf 4630585349) (lf 16912449643) (lf 4630585349) (lf 4630585349)) (lf 3959857203) (lf 999917328870719638) (lf 3187075)) (node (lf 7674638256168252850312) (lf 8389107765) (lf 15504023779) (lf 3211615)) (node (lf 101715631349911) (lf 56630687883271) (lf 1958123) (lf 131951865233436)) (node (lf 92919941079177) (lf 5302181903) (lf 1007667) (lf 126455917625396))) (node (node (lf 2617319431) (lf 29140413874196) (lf 53332555816989) (lf 3326229)) (node (lf 29138736029715) (lf 1135011022429847708) (lf 1062977070777794724) (lf 9663922192)) (node (lf 103914654638229) (lf 1646665) (lf 132507057823949) (lf 16107044894)) (node (lf 1433763) (lf 53331750395977) (lf 16712130791) (lf 876611))) (node (node (lf 13745036271621) (lf 1107989974287270038) (lf 53332690001951) (lf 3244331)) (node (lf 12147957909) (lf 507952) (lf 9076870068535266164902) (lf 85772107743256)) (node (lf 1351843) (lf 1044949476249731208) (lf 7449927727) (lf 15033720928)) (node (lf 15906250925) (lf 132505178579145) (lf 1007707) (lf 131954818023496)))) (node (node (node (node (lf 1335429) (lf 15772450916) (lf 1335429) (lf 1335429)) (lf 3288719377) (lf 14094467220) (lf 8188182622)) (node (lf 7379454317793297612932) (lf 16845889723) (lf 6510329936) (lf 3293515)) (node (lf 14429642899) (lf 125907571875973) (lf 132506789159081) (lf 10940022812)) (node (lf 8412526040113556504708) (lf 3984911095072614285324) (lf 141303419363537) (lf 15436415078))) (node (node (node (lf 4630814725) (lf 138555109113976) (lf 4630814725) (lf 4630814725)) (lf 12550840499) (lf 9076798001593970114710) (lf 3260675)) (node (lf 1812127763) (lf 68723570810925) (lf 59930162274341) (lf 3309933)) (node (lf 828750302635278484) (lf 118211393167559) (lf 68727060930661) (lf 1335326)) (node (lf 6789194545579406164104) (lf 14027448519) (lf 67076786634802) (lf 136351522422836))) (node (node (lf 4764917767) (lf 101716973625493) (lf 68725987057693) (lf 3162395)) (node (lf 10182728842672787832836) (lf 516155) (lf 60480052543558) (lf 9664225296)) (node (lf 279240221072211982) (lf 44535120437257) (lf 139104127590605) (lf 1376419)) (node (lf 1925307) (lf 62127843418129) (lf 2023655) (lf 16107044931))) (node (node (lf 84122371432583) (lf 12416622761) (lf 6376087639) (lf 3211569)) (node (lf 6641530511650192507012) (lf 581699) (lf 128108608659657) (lf 11275534360)) (node (lf 1351717) (lf 745539) (lf 132507192058031) (lf 15436374118)) (node (lf 15906349229) (lf 123709085524113) (lf 16846119099) (lf 125358687682646)))) (node (node (node (node (lf 1597575) (lf 15435915366) (lf 1597575) (lf 1597575)) (lf 7583703057) (lf 52232641470487) (lf 141304224751857)) (node (lf 112710479093893) (lf 1548349) (lf 140752589668560) (lf 3260753)) (node (lf 13745439023113) (lf 8412634141899923931268) (lf 9150634525732254580904) (lf 13087506460)) (node (lf 96218610196615) (lf 13758931085) (lf 141303419117745) (lf 16644374648))) (node (node (lf 11074117765) (lf 12550824083) (lf 8255152219) (lf 3350935)) (node (lf 10134659219) (lf 139100906021045) (lf 59380406452260) (lf 3285391)) (node (lf 10404224882845128286226) (lf 118210990497927) (lf 68727060930605) (lf 1597470)) (node (lf 8560118009301034123400) (lf 16040845519) (lf 2023603) (lf 14362001475))) (node (node (lf 13355786375) (lf 846776247694688404) (lf 12839492372788972978204) (lf 3227941)) (node (lf 10268876947) (lf 4228341791) (lf 131407277777095) (lf 123154966773776)) (node (lf 123705863905425) (lf 43985364615176) (lf 9298240007368015970476) (lf 1597475)) (node (lf 4094042157) (lf 62128917192721) (lf 1153058410315186360) (lf 16912449603))) (node (node (lf 110512261111943) (lf 16711622825) (lf 52232641437727) (lf 3350935)) (node (lf 17044108140551) (lf 1630403) (lf 132506789404841) (lf 109961363914776)) (node (lf 10773348923200854310916) (lf 1794253) (lf 1974385) (lf 16107044899)) (node (lf 4228259887) (lf 1728595) (lf 68727664902204) (lf 131955757547606))))) (node (node (node (node (node (lf 155655) (lf 15033262176) (lf 155655) (lf 155655)) (lf 11879702695) (lf 1728659) (lf 140754468946156)) (node (lf 110511187370117) (lf 4228358203) (lf 123710025162959) (lf 3227975)) (node (lf 10256524826167014998022) (lf 55530236715013) (lf 132506789388489) (lf 10201423896)) (node (lf 125906229469349) (lf 1679437) (lf 62129789829200) (lf 12080971828))) (node (node (node (lf 872488965) (lf 16107044971) (lf 872488965) (lf 872488965)) (lf 132503030800529) (lf 47834259308566) (lf 141304157569248)) (node (lf 216182128902242312) (lf 68723570860085) (lf 140752589553824) (lf 3277149)) (node (lf 1677885448) (lf 47833655336967) (lf 876643) (lf 126454307012636)) (node (lf 15503581351) (lf 7449747535) (lf 9445818463007429755056) (lf 117659824472116))) (node (node (lf 1105927) (lf 33538661720085) (lf 16846119067) (lf 3293455)) (node (lf 7748434236364146507923) (lf 139100905906333) (lf 1062977070778040484) (lf 3219847)) (node (lf 1286173) (lf 7896134315035445444742) (lf 110016824881924623630434348) (lf 15435874334)) (node (lf 1433773) (lf 62128917192783) (lf 1859763) (lf 15302418532))) (node (node (lf 1122313) (lf 12819161239) (lf 53332690034719) (lf 3326247)) (node (lf 10537345173) (lf 4161241136) (lf 9076870068535266394278) (lf 131951059927056)) (node (lf 319523) (lf 8560226109437932765320) (lf 7584211023) (lf 14362001443)) (node (lf 7315365933) (lf 132506252353743) (lf 1024123) (lf 126457259802696)))) (node (node (node (node (lf 9518817198302440767492) (lf 138553498501216) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 16040452263) (lf 1720516) (lf 8255299647)) (node (lf 110512261177481) (lf 12685107355) (lf 53332690051153) (lf 3195211)) (node (lf 10268893319) (lf 125907840344261) (lf 128108474212521) (lf 138548666662936)) (node (lf 6641602578041397330052) (lf 6241755205) (lf 141303419363565) (lf 14362673238))) (node (node (node (lf 4630618117) (lf 16913358972) (lf 4630618117) (lf 4630618117)) (lf 3557187603) (lf 1108007568553951382) (lf 3195139)) (node (lf 7674638256168252833928) (lf 4094009373) (lf 8634112179769926238370) (lf 3244383)) (node (lf 101715631349909) (lf 98530627489893313900199942) (lf 1925347) (lf 136349911810076)) (node (lf 128104447402149) (lf 7449862223) (lf 811091) (lf 12080472116))) (node (node (lf 4764803079) (lf 32988905898004) (lf 68725718605853) (lf 3211543)) (node (lf 15944596496389) (lf 1135011022027194524) (lf 1892455) (lf 10939924496)) (node (lf 720662262378037388) (lf 44535120453701) (lf 132507057823917) (lf 16643981342)) (node (lf 1532079) (lf 62127843418185) (lf 16712130775) (lf 1925187))) (node (node (lf 40133852209157) (lf 1107986675349635222) (lf 6510338127) (lf 3309867)) (node (lf 10537312389) (lf 491568) (lf 9076870067985174806694) (lf 10200793112)) (node (lf 1368227) (lf 647245) (lf 7449731119) (lf 15301640227)) (node (lf 12684992677) (lf 132506252353741) (lf 1007675) (lf 136352864600136)))) (node (node (node (node (lf 1597573) (lf 131956697071716) (lf 1597573) (lf 1597573)) (lf 7583703087) (lf 1605780) (lf 8188182590)) (node (lf 9887797121271134789636) (lf 12550824091) (lf 6510313552) (lf 3342667)) (node (lf 14429642887) (lf 15369609413) (lf 136904835670185) (lf 11275567132)) (node (lf 1368103) (lf 14027432133) (lf 141303419347177) (lf 1376363))) (node (node (lf 10000343173) (lf 12148170899) (lf 1794139) (lf 3293443)) (node (lf 3422740499) (lf 68723570810909) (lf 59380406698052) (lf 3342701)) (node (lf 828746454143238280) (lf 127007486189767) (lf 62129722662989) (lf 1376286)) (node (lf 8560118009301034123428) (lf 14966989007) (lf 2056439) (lf 138550545711156))) (node (node (lf 4765048839) (lf 846777897163571364) (lf 68725718491165) (lf 3244315)) (node (lf 10182836931262867980292) (lf 4228243487) (lf 60480052543526) (lf 13087408144)) (node (lf 88521223381137) (lf 43985364631620) (lf 139104127590573) (lf 12080021539)) (node (lf 1053944579064430754) (lf 62128917192777) (lf 2023639) (lf 16107724912))) (node (node (lf 92918464454791) (lf 12416622745) (lf 52232909938719) (lf 3244337)) (node (lf 1237015) (lf 680003) (lf 128108608659625) (lf 98966247473176)) (node (lf 55528894341157) (lf 12175328519692063703106) (lf 132507191861423) (lf 1925155)) (node (lf 8707709976289488437388) (lf 132505178546321) (lf 1135045110511911098) (lf 126458199326806)))) (node (node (node (node (lf 1335443) (lf 15772467302) (lf 1335443) (lf 1335443)) (lf 11216124826914795126800) (lf 47834326425623) (lf 141304224751841)) (node (lf 918820095555379332) (lf 4094124085) (lf 123709957996704) (lf 3293521)) (node (lf 13745371906056) (lf 1630279) (lf 9150666052578913616040) (lf 109961632350236)) (node (lf 127005338443943) (lf 1062963875027648652) (lf 9445818464107210014928) (lf 16912810108))) (node (node (lf 13221601413) (lf 1482805) (lf 4501428942933745877018) (lf 3178761)) (node (lf 10403094675) (lf 139100906021021) (lf 130307766132933) (lf 3309935)) (node (lf 10404369013426501156891) (lf 127007083520135) (lf 62129722466349) (lf 13422362654)) (node (lf 8560118009301034107016) (lf 16040714383) (lf 2056419) (lf 14362894422))) (node (node (lf 11208417415) (lf 846777897163456660) (lf 12839492374438441746460) (lf 3309861)) (node (lf 10537312403) (lf 4228243487) (lf 128108608413863) (lf 125353990062096)) (node (lf 88521156264080) (lf 114912455614661) (lf 9298226494919463764140) (lf 1335363)) (node (lf 3288702989) (lf 101553310987325458780586000) (lf 140754200477880) (lf 16913031292))) (node (node (lf 84122371432581) (lf 16711622809) (lf 6376054815) (lf 3178821)) (node (lf 47830836387863) (lf 1728707) (lf 136904835915977) (lf 117657945423896)) (node (lf 99517413531813) (lf 1695939) (lf 62129856946257) (lf 16107462768)) (node (lf 7449485359) (lf 6107619411) (lf 68727664771132) (lf 136353804124246))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x108a41bc3250845 0x182a41cc32b08d2 0x16f4138483b853a 0x8cc136426984d2) (w 0x20f62f3861884e3 0x10a241fc5ab0c31 0xc94214484188da 0x16f42e384e69087)) (q (w 0x211e2b18616908b 0x10442a580430639 0x10142f88607081e 0x52c05f81429093) (w 0x54414781448287 0x1c40924145829e 0x53e2d984248297 0x104402180df0045))) (q (q (w 0x17042084151881e 0xd22426c6071097 0x213e216842f0ba6 0x10ca428c5e70bfd) (w 0x104a216c42d0b76 0x92a219c0f30626 0x214e2d982ab01a2 0x181a420c0ff1081)) (q (w 0x12ac26a48558b6e 0x2166076841090af 0x131242dc6c70d1d 0xcec218485d8a1e) (w 0x21862d5861490bf 0xc3420748638846 0x61c40a81d690cb 0x75a433c16d02fe)))) (q (q (q (w 0x3b438c486982fe 0x21b6186841690d7 0x1852437c3f3094d 0x3b43c348718b5a) (w 0x21d607687a490e7 0x145c43bc5d10bc1 0x21ee07687b490f3 0x194a43ec54b0c19)) (q (w 0x3b43d946398c72 0x19bc35886948ca7 0x177a43fc1c506ee 0x68413748818b9e) (w 0x22162e885de9107 0x221e070823704b1 0x218a444c0e10045 0x17821d6c3ad0762))) (q (q (w 0xcf401143b18a2e 0x223614e86089117 0x19c60e2863d0ce1 0x6ea447c4030821) (w 0x684134489180c6 0x22562d884ba9127 0xbb244bc2c50c11 0x39c435489985a2)) (q (w 0x226e119825890d7 0x227613b827b0f0d 0x75a44fc27b0e2d 0x1f6c01148a183d2) (w 0x9ec3cb47db8f02 0x229623584949147 0x962453c23b0045 0x66c13448a9858a))))) (q (q (q (q (w 0x222e17e888a9157 0x6ea456c1590e85 0x4ca457c16d02de 0x17b430c48b182b2) (w 0x16ec2e4826e9167 0x22de2f88448916b 0x186a337c66f0389 0x6940de48b98ac6)) (q (w 0x229c13748bb8a06 0x229e0d185d5067e 0x169a45ec5ad0499 0x109245fc553044a) (w 0x1cf401148c1907e 0x175c137473d8e6a 0x22a611988a89187 0x23161a083370fc1))) (q (q (w 0x17fa463c2ab0495 0x1e32464c455056e 0x3cc44448cb84fa 0x173446585e09113) (w 0x10420b48cb89be 0xc340778416919b 0x101420383850046 0x100c21748cf82a2)) (q (w 0x9fc13c86f691a3 0x2356071813a91a7 0x132246bc21d05dd 0x17d42e548d98622) (w 0x23762d685fe91b7 0x108a46fc2790bc1 0x238e1fe88e188d6 0x11ac472c3d70929)))) (q (q (q (w 0xddc42d86b891cf 0xb64475c57111d3 0xd1c201815091db 0x23be031816f05fa) (w 0xbb2478c2b305dd 0xb6c37748f385b6 0x19b4361863091eb 0xb0c0eb48f7801e)) (q (w 0xc7c1ab48f9857a 0x23f629985fc91f7 0xd5a434c86904b5 0x8cc12d48ff87ae) (w 0x240e2aa84c49203 0x8f611e85f30b95 0x75a482c29d04b1 0x1252483c2bf058e))) (q (q (w 0x18f431d490988e6 0x18f611b80c68c77 0x932485c5f10b95 0xf5c24b490d82ea) (w 0x16940f6859e921f 0x24462e685da83db 0x7b42af491389be 0xab417741ed8b3e)) (q (w 0x245629e85fc8abf 0x125248bc0ff0249 0x28c056491987ba 0x18cc318800e815b) (w 0x18ce20488da8c63 0x48246dc6710d81 0xe442fd491b81ee 0x24160648904923b)))))) (q (q (q (q (q (w 0x75a48fc23304ad 0x23dc0e24921833e 0x248e13c890091ef 0x12da336c66d0389) (w 0x1a441bb49258b52 0xb0415d81d68d23 0xb0629a86008577 0x14c42e1829110d1)) (q (w 0x249e033812690d3 0x962494c04104b1 0xf7436c492b83de 0x9e448f492d87ae) (w 0x24c603886d0925f 0x131a499c27904e1 0x16b430c49358aae 0x18b4315800e926f))) (q (q (w 0x18b606285ca8c57 0x48249cc0f70851 0x24f607b893b8192 0x236a49fc1f50591) (w 0x1864102857105aa 0x34c09348db8c2a 0xb9616d82e49283 0x250e239846b0e81)) (q (w 0xcec1a08403109d 0xbf42f082650f1e 0x68c26f80630b9a 0x1e6a427c46108d6) (w 0x213c30e88cb11ca 0xe12427c1a31226 0x14c42e585f110ca 0x1e3c47083fd0b96)))) (q (q (q (w 0x984427833b066e 0xc7c17e81a30bc2 0x213e27084df0b9a 0x232e26f85cd11bd) (w 0x176a4a2c31b0991 0x233c1a349478c4e 0x233e031816f05fa 0x92a46ec8dd0495)) (q (w 0xab412549498456 0x1b1432a494b81a2 0x233c19d88ee8cab 0x23be0668120919f) (w 0x23224a6c0ff0e7d 0x8ac13648c98bce 0x25460688126929f 0x1e7a4a9c31b082d))) (q (q (w 0x1c5a4aac1a3109e 0x14c4467849308aa 0x98421785cb08c2 0xd0420185e104ca) (w 0x68c27084df0b9a 0x54438b495792aa 0x1704031816f05fa 0xb4417441518346)) (q (w 0x84c47e85a292b3 0x189c2f382ad05de 0x138c1da848d109e 0x1e3a427c95509be) (w 0x8ec2e548fd88d6 0x213c3c3495b880e 0x11b439c484f9196 0x244c0d1884e92bb))))) (q (q (q (q (w 0xbf44ab8346909f 0x124a489c063109e 0x233c38c845512ba 0x213c46587a70f62) (w 0x232e46489130676 0x1c84471c8e30b95 0xc7c46788cb02a2 0x213c130833b09c2)) (q (w 0x137c2e689130bc2 0x14c447187fa82a3 0xcec270831f02a2 0x173448985e104c2) (w 0x17820a8c95509be 0xa0c2f044e184fe 0x232e2038410909f 0xa5e14c82970b95))) (q (q (w 0x179c14cc2db0c31 0x14f415a85fc919f 0xddc42d86ac91c7 0x216e07b84268d5b) (w 0xb32489c21d0d99 0x72c167495583de 0xc0c20b42cb8596 0x255e2018412859f)) (q (w 0x12e214cc47f0531 0x11fc214495d8b62 0x16bc26a495f864a 0xf6c1ad4961884e) (w 0x25962b1861492c7 0x259e0e381cb05c1 0x173427984ad09d5 0x25ae14582cc92d3)))) (q (q (q (w 0x24a61198929125d 0x24be20484850855 0x175c08a840b0861 0x25be201843092db) (w 0x103a4b8c1150fb5 0xf6c3694973862e 0x25de25584d692eb 0x72c11a819104ad)) (q (w 0x184031826e92f3 0x25f61dd857a92f7 0x25fe2b5856d10fd 0x22224c0c5af09b1) (w 0x12b4273488985fa 0x261627f85e09307 0x135a4c3c56312ed 0xe412d49898ac6))) (q (q (w 0x13524c5c0e90276 0x3b412d498d8b52 0x26462f38614931f 0x12961f384870949) (w 0x23524c9c4850941 0x14d42fe4995810e 0x266618f84ee932f 0xb4441e499b8ac2)) (q (w 0x200423f8750933b 0x10c426f826e933f 0x65c07b826e9343 0x173427985e09347) (w 0x9641458954934b 0x3b412c495584b6 0x26a618f84ea934f 0x20f24d5c3030975))))))) (q (q (q (q (q (q (w 0xc943f649ad88fe 0x82445049af8ffa 0x26c602e84ea9143 0x26424d9c0ed0825) (w 0x171c12b49b58ac6 0x26e62e984ee936f 0x17ea31dc63b001d 0x6ac13749bb8bce)) (q (w 0x26fe1928426937b 0xb824e0c32509b5 0x73c16649c38516 0x27160c6825a859b) (w 0x9ba4e3c20f04d5 0x27261198271041a 0x272e2db85f303ae 0x27361ed85630b15))) (q (q (w 0x270e13889c91385 0x9a2495c92b04b5 0x16224e7c19705a2 0x126c09c49d18ac6) (w 0x27561ed858c93a7 0xc944ebc4ab09b1 0x276e2f3829893b3 0x277611989c304b1)) (q (w 0x96c20983110321 0x278606185ca93bf 0x13124f1c05f04d5 0x13924f2c54d061e) (w 0x12fc30349e7895a 0x27ae2f3861693d3 0x27b641282b30e4d 0xd2a2fbc5310bed)))) (q (q (q (w 0xbf41a4434b85fa 0x12be18084ae8693 0xc721a3c2fd068d 0x14b42bd431d85f6) (w 0x156e295855a8af7 0x6422aec52b0ab9 0x5b40c7419182da 0x64e0b68192831f)) (q (w 0x24ca0cac16d0329 0x173c2ed49338ba2 0x27c62e785e093df 0x25f2450c16d1141) (w 0x148c2a4497d8a5a 0x151e29185468a93 0x6622a2c5230a89 0x5a4118419982ce))) (q (q (w 0xc2e179830a8463 0xcca197c2f5065d 0xbd4198433385ea 0x5ee0b2817a8663) (w 0x15c2184c2f30611 0x5940be45718a4a 0x22ee03e88ba82fb 0x2612494c2791251)) (q (w 0x9f443c49858b9a 0x257e07f895e90f3 0x21224bcc1d312f1 0xbf445343838706) (w 0xeb623d83ac9093 0x3a453c52512fd 0x18bc00746378c6e 0x3e31a800e8c5f))))) (q (q (q (q (w 0x71231ac6690389 0x19ec11841c58cd6 0x19a634683768463 0xdda335c68f06ed) (w 0x1a541bb467b8d26 0xdde34b83768d1b 0x19a231ac6c50c69 0x1b1c35246698d8a)) (q (w 0x18be363862e8d1f 0x19aa0e2c6c70389 0x1b0c32e466b8d8e 0x198e36186628cbb) (w 0x8c2343c6c30d0d 0x1af434e42318d86 0x3e35e800e8d27 0x190a33dc6bd0cf5))) (q (q (w 0x1ac432246438d62 0x191e35886468c8b 0x1a0232cc6b10cb1 0x1ac434446818d62) (w 0x1a56358869e8d13 0x18da34bc6b10d51 0x1ac434646378d62 0x199e33e86668d1b)) (q (w 0x19e2326c67d0c99 0x1f4c01146798cfa 0xdfe1bf80228cfb 0x8a17fc2ff0045) (w 0x1d7401142fb85f6 0x1a7e3e880228d3b 0x8a178c2f10045 0xc0401142fd85fa)))) (q (q (q (w 0xdee1bd80228603 0x8a352c78b0045 0x1eec01146a98f8e 0x1af63ef80228d63) (w 0x8a361c7d70045 0x1f2c01146c58f7e 0x1bee37d80228d8f 0x8a3aec7c30045)) (q (w 0x1b5c011478b8f46 0x8e38e80228daf 0xe12010c0210709 0x5c1c2471d8ec2) (w 0x7600e8384802f 0x19f21c2c77b0e39 0x5cc257467d8ef6 0x1a760b1869c895f))) (q (q (w 0xbc234fc7790d3d 0x5cc18042f18ebe 0x1a963aa86a48603 0x1ac2354c7710d51) (w 0x1e1435e46b18eca 0x1b0e3bf86c28d7b 0x1b1a362c7690d89 0x1bcc37d46c78eea)) (q (w 0x1c763b6875c8df7 0x1b5a3aec7590f15 0x1c5401146cf8d9e 0xe0e1be83828047) (w 0x105c203831305fd 0xab439846d78822 0x8b447b47618556 0xe40c8477b845e)))))) (q (q (q (q (q (w 0xbea01cc25b1256 0x1f6a3c5c10f0216 0x13aa3d1c10f0216 0x1efe0d187bb8baa) (w 0x169c2f982250591 0x14242a5860d0c0e 0x156c0fa86088f87 0x105c1cd85c10f8f)) (q (w 0x8a23e5c84d0822 0x7a40ca42298412 0x69428188bb0376 0x61c11b825a8fa3) (w 0x1f5e16d82e88fa7 0x27523efc2ab05dd 0xdaa47bc21d0a6a 0x1f5a4bfc3f30a2a))) (q (q (w 0xe4443f49d58556 0x12e425d852303c2 0x1004193863093e7 0x1eb24fac4250852) (w 0xbb24fbc7b30ac6 0x61412d49f9843a 0x1c624fec23313f7 0xbfa4ffc2ad0566)) (q (w 0x181a500c8b50342 0x101c17d47c78f8e 0x281620b88591407 0x281e087810b0d49) (w 0x2826087810b0eb9 0x1052505c1a309cd 0x10412b4a0d8606 0x25e64bc8235141f)))) (q (q (q (w 0x962508c1f30ab5 0x2ba4bcc23512f2 0x11944594a1380ce 0xf1c1e88376942b) (w 0x286629b8376942f 0x185250dc60f0b69 0x182a50eca170bda 0x161a50fc55b0b86)) (q (w 0x17042184a218a6e 0x289606781269447 0x1942513c6130929 0x1522514c109001e) (w 0x124a515c68d0d6a 0x17cc3044a2d88ca 0x3e007864a945f 0xc72325c44d1459))) (q (q (w 0x3c42084a2d808a 0x1862519c4031463 0x28d621785e508c2 0x135251bc0f30821) (w 0x2ba51cc4ab0ac6 0x1862041c0990106 0x3f4092409985ba 0x148c29285869477)) (q (w 0x5ac25c876e947b 0x32420a4a3f82ca 0x1f7429a84b69483 0x1f1617982f90f8a) (w 0x148c29485fd1059 0x29162f389969487 0x17ea523c0c90821 0x17ac2ff4a498a52))))) (q (q (q (q (w 0x25c608b89709497 0x29360fe81ff0c2d 0x293e0fe81ff0c35 0x972528c0c9024d) (w 0x1acc2a34a538466 0x19ca52ac5230cd2 0x19a434c4a578c6a 0xcec215469987c2)) (q (w 0x7842a34a598ba6 0x296e2eb88d08a8f 0x149c25c4a5d81ee 0x2986239875094bf) (w 0x1802524c5231491 0xa8c5254a6383ba 0x12ce25985b494cb 0x1362007c00f01ad))) (q (q (w 0x7ec4bb40d780aa 0x12ac25c4a6783fe 0xea41d784d494d3 0x35e02980d694d7) (w 0x12da33bc6310ced 0xf0c3484a6d8956 0xdcc1b883e094df 0xe3c1c984bc87c3)) (q (w 0x1a9c065845c94e3 0x29ce348867b0c62 0x148c2a386710d6d 0x14a4292861494eb) (w 0xb542f7861894ef 0x29ee1c984b694f3 0x35a53ec33b09c9 0xe9c30a4a7f8956)))) (q (q (q (w 0x297a540c46f092a 0xb541744a5f8a46 0x2a1649285fc9507 0xbea543c3c306b5) (w 0xb4c1744a89808a 0xf641ae4a8b8546 0x2a3e5238120951b 0x7845314a918806)) (q (w 0x2a4e16c82ec94c7 0x9ca54ac0f30d79 0xb4430c4a978356 0x2a260b68a889533) (w 0x2a6e18f84610859 0x15c2050c0a1014d 0x149c25b4a9d8d76 0x17bc30b4a9f8a46))) (q (q (w 0x2a8e01082fc9543 0x15c2552c2db0e89 0xa8c54146c18d82 0x15d40d384e69507) (w 0x2aa61e18494954f 0x25c62eb8971085d 0x8dc070892b13bd 0x45c21849df8866)) (q (w 0x21fa555c5d7067a 0x17042074aad94f2 0x2ac61838358955f 0x185252cc40314b1) (w 0x83c0eb4ab38ac2 0x16fc2f984eb09ca 0x2ad630686090aa6 0x27c255bc33b06d5)))))))) (q (q (q (q (q (q (q (w 0x3842084ab989f2 0x247c49481909577 0x15d42764abd84f2 0x2b0627c85e0957f) (w 0x2af2561c4730925 0x270e49989c312ce 0x124a562c01d1511 0x5c18e4ac788aa)) (q (w 0x11bc232868c9593 0x11bc23286909597 0x15cc46284ec959b 0x2b3e201840e918b) (w 0x125a568c0c9111d 0xf6424a4ad387a6 0x5c40b6825695ab 0x2b6618f843495af))) (q (q (w 0x2b6e07880f30045 0x2a8e19a833d1545 0x17ea56ec2b305d1 0x38456d4adf8bd2) (w 0x12be29784ae95b7 0x1632570c0e10825 0x283c12c4ae387ba 0x2b9620582fe941f)) (q (w 0xaee07882bb04b1 0x177a573c27910ed 0x1c45464ae98c4e 0xd5c1d48494951b) (w 0x2bb613a879295d7 0x492575c3c315d5 0x299c1764aef80d6 0xc142a084b695e3)))) (q (q (q (w 0x2bd61cd831c95e7 0x125257bc32306ad 0x15c1974a6b94d6 0x295e52b821e95f3) (w 0x135257dc0670371 0x29ac57ec3a70746 0xbcc17c84b694d7 0xbcc1ab87b895ff)) (q (w 0x8641774b0185ea 0x2c1623884949607 0x17f2583c5ab0bfd 0x11b42494b09855a) (w 0x2c3618881909617 0x65c587c0f704d1 0x2c4e075813a9623 0xd2a58ac61f0bbd))) (q (q (w 0x14d42c44b178772 0x2c6e31086069633 0x181a58ec5d11629 0x17544de4b1f8a96) (w 0xec2e489b2937b 0x14d4542498b9316 0x121c02e83489643 0x26c2591c42f0862)) (q (w 0x16c09b49b180b6 0xab45904b2584de 0xb0615682c09643 0x177a593c533096d) (w 0x22d42184b298c3a 0x1ec17f4b2b8226 0x2cbe1dc8348965b 0x1352598c431085e))))) (q (q (q (q (w 0x22e2599c5650646 0x4e259ac2db08e6 0x13040c84b378222 0x16409d4b39808a) (w 0xc4c5864b3b826a 0x6464958190961b 0x260441b4b3d84b6 0xb4407b8269032e)) (q (w 0x2606192883d1086 0x2cfe2a7818b098d 0x139a5a0c5351375 0x12525a1c4e502a2) (w 0x12b42634b4588da 0x2d2628285dc968f 0x2d2e27984ad0989 0x105a4e3c211138d))) (q (q (w 0x3843524b0d961a 0x6ac4b44b4d81e6 0x17444f1893292d3 0x18745a449e38466) (w 0x2d3e0f28a549693 0x27d407d81010c75 0xeca5a8c69106ee 0x159c19083ad875a)) (q (w 0x152c42a8b488767 0x2d56188840e96a7 0x25ba5abcb0d04b5 0x45c4e14b59822e) (w 0x118c24949c38ba2 0x11444874b5b8896 0xac453182ee96bb 0x2d7e25685ca94c7)))) (q (q (q (w 0x2d8620780430821 0x4825b1c08511a9 0xfcc24e4b6581a2 0x3bc189841696cf) (w 0xbcc17a88fe96d3 0x2dae2f385b491ff 0x23825b6c33709c9 0x5125b7c2f705ea)) (q (w 0xf8c24f409d813a 0x174c53e4b71890e 0xbdc17a842696e7 0xbcc17a835896eb) (w 0x2de62e9843096ef 0x105a5bdc1f3031d 0x24409b4b7d8622 0x217e2e9885e96ff))) (q (q (w 0x13325c0c3110825 0xa0c1d84b838622 0x10bc1dc8430970b 0x2e262e7842e970f) (w 0x9225c5c4ff1221 0x13e42ed4b8d855a 0x13cc4884b8f8b9a 0x2e46201842a9223)) (q (w 0x2e4e2158061085d 0x2e4a2adc39b0ab5 0x176a5cac5cf0806 0x152c2634b978c46) (w 0xbdc17a84229733 0x94612884c69737 0x176a5cec4610939 0x213420b85bb097e)))))) (q (q (q (q (q (w 0x152c2a8831c973f 0x2e8e18884c49743 0x10425d2c40310c9 0x2ea62018ba781ce) (w 0x18225d5c3e506d9 0x11142084bad8b82 0xfcc1e08b00888b 0x2ebe0768b7c9603)) (q (w 0x2e025d8c40310bd 0x12b42644bb3880e 0x2ede5c982fc976b 0x2dae17c82f716d5) (w 0x2ee620785c10c0d 0x13b25ddc3970732 0x24525dec5d30676 0xf6c2c549158562))) (q (q (w 0x7d42ae43db843a 0x2f0628085e0977f 0x158c17c82f509a9 0x2dbe5b787c09787) (w 0x2f1617b88370f71 0x295a01cc0910071 0x16823adc7cd0eb6 0x1ec09945778aee)) (q (w 0x2f1e076888e94af 0x9ca5e4c311159d 0x10242174bcb85a2 0x2f3e0758136979b) (w 0x23462eb811311a1 0x17142648b7b0989 0x2f4615582e896f7 0xbd4211847f0e75)))) (q (q (q (w 0x2f4e17b8acf0f7a 0x4e25d9c0dd1765 0x2c925eac10f00f6 0x175c1394b25821e) (w 0x2f660d1826e97af 0x1e2c4ee85bb10b1 0x1d7c076898f008a 0x4da5e9c23317a6)) (q (w 0x2caa5edc03b0086 0x2f762eb805b00ba 0x13825efc37d0911 0x144c2f04be18ba2) (w 0x171c1374be38ba2 0x25264a4826c97cb 0x2ea43de847f0845 0xbdc17a89d50e36))) (q (q (w 0x9dc5e94be78e76 0x2f4c5f387a097a7 0x61c06d825a97a7 0xe601c813697cf) (w 0x9625f4c1f1031d 0x61c4804beb84ea 0xab41744bed84ea 0x10bc1a28ae497df)) (q (w 0x15ea572c5d3085a 0x8d412b4bf18416 0x88c2d04bf3830e 0x2fd630689070aea) (w 0xdda5fbc5d504d5 0x63a5fcc3930872 0x13140f78bfb808a 0x181c2df84c717fb))))) (q (q (q (q (w 0x2ffe30e854b10fa 0x135426c82030331 0x300e25687be9803 0x8cc13c80f104b5) (w 0x101c070863c980b 0xf8c1f5801c980f 0x10401b81b49813 0x1dee3bd824a9817)) (q (w 0x132a606c1130859 0x13dc60145598ab2 0x9240f286009807 0xe8c1984c0f856a) (w 0x304e19284d89823 0x1d5c0b281691719 0x11fc16d88c0971b 0x16ac14c8732982b))) (q (q (w 0x2f434e4c17884a 0x66c47c892904b2 0x58c49989e304d6 0x9e42e882330eee) (w 0x305e2358c169833 0x1dca605cc0b13f9 0x1dbc60dc76313b2 0x1d9c28685170a02)) (q (w 0x59c02c8117037a 0x145c2808c1a983b 0x305c3b54c1b82ce 0x174460d85dd0c3e) (w 0x1d9c3b78c1784f2 0x1a7408a80bd0fa6 0x3dc13c8c0b183a 0x272410682090ea6)))) (q (q (q (w 0x25e23e9c2790ba2 0x3dc3b782e1182e 0x2f434e81170ece 0x24a413c823304b2) (w 0x58c3bb87d311f2 0x12bc14a89e092f3 0x6840d181d70d3a 0x8cc3bb816302fe)) (q (w 0x25e413787530ba2 0x96449482570ba2 0x58c3bb87d311f2 0x1d4a494c2790466) (w 0x1f4c47c8257030e 0x24a411981630eee 0x3cc34e47d384f2 0x1f4c60c87529253))) (q (q (w 0x8cc4ac826a8fa7 0x25e614e82790ba2 0x1a7443484af0c59 0x25e402f819b0346) (w 0x58c3a98bed030a 0x24f449182590ba2 0xba2316c23304f2 0x24cc434c2d1053a)) (q (w 0x6bc3a9493d8c5a 0x24f412b826f0bc2 0x18b413c85d10466 0x95e29a8a3e835f) (w 0x304a316c2791109 0x1dba49ec16b02ce 0x59c4c4425784ae 0x26243b9497982d6))))))) (q (q (q (q (q (q (w 0xff418189b29313 0x5940b485b50976 0x1df4282876f02d6 0x179c0d786f112f2) (w 0x17843b987d30f06 0x1df20d7c2790ba2 0x2b9c27c84f304ae 0x6be3e98783035e)) (q (w 0x1df212bc1130861 0x1d4c27b85091312 0x24a23c1c16b02ce 0x175c55d841316b2) (w 0x24a607989fa8fa7 0x26224bcc1171105 0x1cca4c4c7630a06 0x96414e82e905b6))) (q (q (w 0xc7c20187d29367 0x276426c83030ece 0x1dbc3b187730976 0x59c284851509fa) (w 0xba23b7c16b02ca 0x3dc1688121120a 0x17540d1826f04d6 0x9d4119834d0a32)) (q (w 0x6bc3a987830ede 0x59c3b7877d1312 0x1bc20b3c75302d6 0x9d44d9816701da) (w 0x1a720b3c2330ea6 0x1d8a0d7c10f0216 0x9d4119893d0072 0x17543b985d70ece)))) (q (q (q (w 0x27ea28cc0ed17da 0x14643b1c1af01d2 0x1d8a28cc2750466 0x27743b1c2750466) (w 0x1a723b7c2750a32 0x6843b780db01d2 0x8cc28c876304de 0x24a434e451984ea)) (q (w 0x9bc0d080e10ec7 0x6ea3b7c2750466 0x1cca3b9c185006e 0x1a7408b8767182a) (w 0x9d40b382670ee6 0x1d8a133c0bd01ee 0x2f4133826b00be 0x17e13a82330ede))) (q (q (w 0x1ccc133c0ff1829 0x17c2eb87670e67 0x105202fc5190de2 0x1ccc378476f9356) (w 0x6140db45198a32 0x9ac08a82090d3a 0x25e40b3819b1392 0x59e11985d704ea)) (q (w 0x9d44bc81150ec5 0x14643b382330bae 0x9d411989288ec7 0xa4c49581d68ee7) (w 0x1dcc34e840b018e 0x25e40b3876304e2 0x58c28c87670bae 0x17c13a82330eee))))) (q (q (q (q (w 0x58e23f842480bf 0x12e20b3c1a71305 0x218421242938a66 0x17e02f87528a33) (w 0x296234ec5c904b5 0x100c5c0476388c2 0x1df62568a7c8eef 0x18523c1c39106ad)) (q (w 0x125a3e9c5e708d6 0x67c55f486188aa 0x241620389de833f 0x24f627383bb068d) (w 0x260e08780790261 0x1efa4c4c05f1719 0xcfc27549ab927a 0x173456049b3834a))) (q (q (w 0x174413e85e093bf 0x5940b4824c93c3 0x2c724fdc05f0eae 0xedc2534a3f84fe) (w 0x4d404281ae876f 0x9ec4fd80c90276 0x1c4c1558248835f 0x5a43a981af02b2)) (q (w 0x1bc402f875702ca 0x1bc62358492835f 0x5a41ff85ed0b69 0xe2c22e416b82d6) (w 0x5ac45284930e27 0x35432686ab08d6 0x1dac4fd82490556 0x2c0028169035e)))) (q (q (q (w 0x17c3ab898902ca 0x16ac47040058e66 0x59a005ca810746 0x266c28c41678baa) (w 0x9ac07b85c70852 0x5ae23585d504d2 0x6be2a883ef0b4d 0x9322d3c29d0fad)) (q (w 0x1d5c0b28169148e 0x143b3840300be 0x17e5e986f8800b 0x2e220b2c27913c5) (w 0x9d44fe41698806 0x1be62e68b428c9b 0x2d62399c5cd16bd 0x18745a947538bae))) (q (q (w 0x1d9e2eb89788eaf 0x2fe23b5c27b17c5 0xa045f348a58a46 0x67e27e819e92f3) (w 0x24124c1c27b1305 0x175c5954905803e 0x1f4600887d09313 0x28aa4cdc0ed1409)) (q (w 0x17544d049e38a46 0xece23d83b29343 0x2fd24fdc92b16ad 0x16e427649fd89fa) (w 0x8dc4bc44e989d2 0x25e62038aba89db 0x2ffa3e8c07d0fa1 0xf141d94a058a0a)))))) (q (q (q (q (q (w 0x270e13c89c28767 0x28ae3ce807d0fb5 0x225a53ec0211589 0x93244bc0f11096) (w 0x9f42ee4abb82f2 0x12bc2e54abf8ba2 0x2b161cd860c9583 0x109a573c3f5094d)) (q (w 0xc94595c40101f6 0x2afe2898abe9687 0x1410f875b0ced 0x1d6e19284d48cef) (w 0xff45064b538956 0x1832506c42306ae 0x6625abc5530586 0x3ec2124b59809a))) (q (q (w 0x1e40d081ba96bf 0xc1429b84b69713 0x22242084b8d8b5e 0x3b40c8898e97a7) (w 0x2f8e23588428323 0x29a25f3c46d1085 0x14d425e4bf58a6a 0xf741ec87ec97f3)) (q (w 0xede1db84a097ff 0x302e0fd82030b15 0x21fa5f5c23317d5 0x12ec25c83910a72) (w 0xcec4974c13800a 0x11d430a4c178ba6 0x11fc28c4c198bda 0x11dc2124c1b81fe)))) (q (q (q (w 0x1a2c1984c1d81fe 0x11d423d887e983f 0xfa400b4c21800a 0x171420a4c2387e2) (w 0x12541c58492984b 0x173c30e85da984f 0x236e00288da9853 0x27ca453c005114d)) (q (w 0x1431549f3800a 0x18be002862e8c57 0x18c231dc0050c75 0x1431b4631800a) (w 0x19be002866e8c6f 0x19b2338c0050ce1 0x1431a466d800a 0x71600281c48c6b))) (q (q (w 0x28a24fac00513e9 0x145564a29800a 0x21fe002887e955b 0x3a539c00514e5) (w 0x1453a400f800a 0x2d460028b5094eb 0x21fa002c0050ef5 0x37c352477b8786)) (q (w 0x30b628689e09857 0x6f2617c5cf1651 0x12da618c0790342 0x187455f4c33860a) (w 0x30d633d86a6957f 0x13d43be4c378e26 0x30e631b866e8efb 0x35c31b86650331))))) (q (q (q (q (w 0x18c435d4c3b8166 0x23841d583270ae2 0x86443f4c3d906e 0x14044f04c3f8d32) (w 0x68c27b84e693c3 0xf643754c41895a 0x18ac31f4c438fe2 0x18dc32f4c4580e6)) (q (w 0x198c0cc465f82fa 0x11ec30d4c478cda 0x5c00e871c9893 0x167a625c8090042) (w 0xdda2cfc55107da 0x4542174c4d8c76 0x181a627c40b0bae 0x140c2734c518b86))) (q (q (w 0x2482629c5c70b7a 0x3156274892182de 0x116262bc2771391 0x10b262cc6690d46) (w 0x197a62dcae50692 0x197e124824b0062 0x159c30a83a50b0d 0x71c0e782c898bb)) (q (w 0x31860bb824898bf 0x1a42631c275123d 0x15c2632c46908c6 0x9dc4e24c6783fe) (w 0x17545ec4c6981d2 0xc4c075841697b3 0x105c01b836498d7 0x179c4234c6d8626)))) (q (q (q (w 0x11fc07f842498df 0x31ce0d184ee98e3 0xd1a63ac5d51881 0x17545054c7780ba) (w 0x31e6089826e9417 0x31ee09c80bd0275 0x2e8e297852b1745 0x229a58cc5631631)) (q (w 0x31f630b883d08f2 0x28e229ec53d10fd 0x175c2e54c7f863e 0x320629785310806) (w 0x18ec4524c838466 0x307e31d8c1e990b 0x321e139831f1271 0x20ba644c5d509de))) (q (q (w 0x2fec2624c8b8c16 0xc6c2654bfb898e 0x43406e8136991b 0x324616d874a991f) (w 0x4e2649c7d70e95 0x2fc17e4c958226 0x23cc3a54c978086 0x263a64dc2131933)) (q (w 0x327e1198c9d84ee 0x64611982770321 0x74440a8867098d 0x746297852b03aa) (w 0x756297852d1415 0x14ac29882ad1915 0x100c5b04867853a 0x14b42ea8c729417))))))))) (q (q (q (q (q (q (q (q (w 0xa044d34c8b8a5e 0x8cc1354ca1853a 0x78c0f384b89947 0x329615682e683c7) (w 0x19c2653c27d13e1 0x20da654c29f0552 0xac443f4cab907e 0xb4407b8272995b)) (q (w 0x5ec32e866c995f 0x32c6133874a82f7 0xb445874cb38e12 0x32d60318348961f) (w 0x32de2e8827f0bbd 0x291265cc5e70bf9 0x18dc3324cbb855a 0x32fe22588a6997b))) (q (q (w 0x33063d882ad1925 0x103a661c3251471 0xb446374cc5863a 0x14e429b887e998f) (w 0x332e0ba84ca9993 0x2aea4c0c46b1301 0x3346264ccd81a6 0x334607b8424999f)) (q (w 0x334e237856b0c29 0x108a66ac4751899 0x335e19283ff08ea 0x28a266cc6350d65) (w 0x320c6604cdb845e 0x320c65887fa9907 0xe3c24b4c838e12 0x49a658c3cd06ba)))) (q (q (q (w 0x29740904cc195a2 0x1f3c2908a7314bb 0x1fec23784610872 0x29b440a4cdd88d6) (w 0x33741c783931746 0x207c660806d00d2 0x1b9423587fb16e6 0xf041fb8497092a)) (q (w 0x14b43f585150b46 0x1b9664d852f0a56 0x18c418380310975 0x4940938a7f0166) (w 0x2b625b9c4ab0f9e 0x198c07b8c010bae 0x1cac162860a95b3 0x48406680cb0f62))) (q (q (w 0x1ac318840315b2 0x14c45668b7300de 0x12ac3e7852b0a42 0x1cae23587fb08c2) (w 0xf341828a7b092d 0x8ac64087fa94f7 0x10ec2da883715b3 0x30025d1c493087a)) (q (w 0x19945b9806b06a6 0x12545d1868d0d22 0x12ac5358a7b0e56 0x199641787cf0a42) (w 0x219c2358ad90491 0xf043d88175092a 0x14242d181d1098e 0x14bc295852d102a))))) (q (q (q (q (w 0x18bc33a41d19936 0x14be10f806f00d6 0x199440f84fd03a9 0x188440486e503a2) (w 0x1e643038829105e 0x14ac2988c83105e 0xb5455041d18e12 0x12542258a168a57)) (q (w 0x40431d45318926 0xa9c2fe466581f6 0xc7c64546e58bd6 0x2594395c423103e) (w 0x1e640e885ed07fe 0x20a61c685489013 0x16a40808c4709ad 0x20be2b189650a32))) (q (q (w 0x108c1d98b8d10fd 0x140c18f88150fd6 0x7542ea8c8b1882 0xb54404882f103e) (w 0x7443e785210a5a 0x1caa404c7090f32 0x148453c883f105e 0x2024384879903a2)) (q (w 0x1c260e8821b042e 0x140c40a8c330fd5 0x207c43f81d51882 0x17b42b185670b02) (w 0x186430d8a790b52 0x1e643e785210a5a 0x174c0e882170436 0x74430d8563103e)))) (q (q (q (w 0x326438487fb1922 0x756030834683a3 0x18c2290c21b05cd 0x2e4c33e452d864e) (w 0x100c50585d7189e 0x7442308cb30ff6 0x17ec1c5858683a3 0xb54337467d8a76)) (q (w 0x2634423470985b2 0x1e6465087d68e57 0x746119874b03a2 0x254a3a5c21d11e5) (w 0x76c124479981de 0x1fae2d484d68f9f 0x21fa3fdc56312ca 0x11445694809874e))) (q (q (w 0x18ac32480d4902b 0x80410284d681ab 0x207e0ba81b48c93 0x324c43381d10f61) (w 0x1ec607f812083a3 0x199431d832d084d 0x219e21e85b4905f 0x18524a9c5430bf9)) (q (w 0x17f253dc60b0bca 0x161c41345eb8bd6 0xaa40bb824e95a7 0x254e158895295b3) (w 0x22a25b9c07b0d79 0x22e2072c0e504ee 0x272a454c7fb139e 0x6ac27549cb83a2)))))) (q (q (q (q (q (w 0x179454c826c939f 0x9dc3874ba38b6e 0x32060ae86cc9867 0xdda04cc5ef0131) (w 0x186c30c83ab0bda 0x17bc14386189907 0x322e0ac886e8bdf 0x324616982d70cd9)) (q (w 0xf6265803d17d1 0x2fa60b8816f04d5 0x324e3d486210f65 0x131264cc10f0d79) (w 0x5241744c9b8b7e 0x75e0e881d68293 0x7b2483c1d1120d 0x74445041ed83a2))) (q (q (w 0x23e60e888f89143 0x7200bc1d1002d 0x744010401d83a2 0x2ad60e88ab48043) (w 0xaea564c1d11591 0x74455142bb83a2 0x27f60e889fc9547 0x308a604c1d11811)) (q (w 0x74453e4c2383a2 0x31560e88c5494fb 0x1d720e8c1d11241 0x9dc12c4921802e) (w 0x8400e86c69943 0x744904cb3802e 0x12c1ad49218042 0x5c01086a49983)))) (q (q (q (w 0x337e06b8c0099bb 0x2ed2670c5ad0491 0xaa43374bb589ee 0xacc38b4ce3853e) (w 0x25fe048897e99cb 0x339e0b8816d04b5 0x1b32456c8ad0e21 0x21fa674c71102ae)) (q (w 0x27e43654ceb8552 0xba2676c15902ba 0x61c5da4cef8546 0x25d64ba835c976b) (w 0x1c72449c10f1125 0x75a678c0d901c6 0x2d92679c223044a 0x61c6314cf581fe))) (q (q (w 0x33e62558c0099ef 0x1e1a67dc56110ad 0x8a67ec71701ca 0x33fe00b8021003a) (w 0x16920f7c1ef0c19 0x3182680c3f30a2a 0x8ec5ec4c618552 0x337600e8cdc9a07)) (q (w 0x1efa682c23317b1 0x140c683cbd90b8e 0x342e10e87de9a13 0x1cda62bc5d518ad) (w 0x15a430b4d0d8fae 0x2bc0f881949a1f 0x3102041c1b90106 0x2be2ea8c0312fa))))) (q (q (q (q (w 0xb9a0f8c1e50491 0x238c38486170b02 0x31062f382ad0bfa 0x344630b8c6705cd) (w 0x20e04783f50105 0x1622689ca4d05cd 0x13f46834d158ad2 0x14242a58c9a9a0f)) (q (w 0x21246844c9b963e 0xe2e1c583569093 0x65c0d184d71039 0x13aa68bc5270a4a) (w 0x25f4273493d927a 0x346e0ac81349a33 0x25f268ec1010c6d 0x2f6462982690422))) (q (q (w 0x2552629c1a31a12 0x1822684c25911f2 0x31dc0de4d1f8c3e 0x60e0c189349a43) (w 0x348e31083f9094d 0x2632692c621163d 0x1424263498d8ac6 0x155c0eb4d278a96)) (q (w 0x34ae49a81d69a53 0x2444bf85151121 0x2fcc4db8d2a9123 0x6ec0df820711f2) (w 0x144c31185e2840f 0xe64245849c936f 0x1f1c303837906fa 0x185c2b084e697e7)))) (q (q (q (w 0x61c45782069a57 0x34b65268d14840f 0x75a5e0c5cd1781 0x96412f823502fe) (w 0x14f629d853c9a5f 0x1b4a698c5a91825 0x1e41804d33843a 0x14241038d27010a)) (q (w 0x12ea276c18709da 0x33cc6904d35848a 0x341c11c88450776 0x344a683c1a317b2) (w 0x85c68a4d1385b2 0x34861938c4c9a2b 0xbf269bc5b90991 0x14342f04d3992f6))) (q (q (w 0x336666c85449a77 0x31da69ec6311921 0x129a69fc5a507ce 0x8646104d4187de) (w 0x31ec08786a89a87 0x42c1374d458272 0x42c08786b09a8f 0x352e0bb887e9a93)) (q (w 0x353628985011041 0x353e0b6816f036d 0x3136196832b1899 0x196a6a8c97d0f7d) (w 0x5f232ac13f0caa 0x354e125824d0552 0xbb26aac6370e11 0x8745714d57842a))))))) (q (q (q (q (q (q (w 0x34942df8d2695c7 0x356e16d88b89ab3 0x29f26aec06d1281 0x326c2f883e707de) (w 0x1f0e6928d590f86 0x2ad253ec02b049d 0x20120cfc19f120e 0xcb44b04ab5947e)) (q (w 0x86c6234d598202 0x5b4693877e9abf 0x358655986f89a4f 0x1e543c885cd1629) (w 0x359619b84ea9ac7 0x22a621280f71151 0x13a26b3c3c714e5 0x159c6984d698ae6))) (q (q (w 0x26430d86190ad2 0xc540c684c89a63 0x2440958d06862b 0x4ae6a781a3037a) (w 0x22be3b28091115d 0x13aa6a7c20b02cd 0x16a44b24d199a32 0x35a619b8d689ad7)) (q (w 0x33cc146828b17ed 0x240e1878902851b 0x18342a9c55303ad 0x18242df85f3154e) (w 0x2db62b98b6c9adb 0x7a65fd81e9098d 0x186430a82d5114d 0x2ad655a87049adf)))) (q (q (q (w 0x35825a3c4f1168d 0x34a26b0c5bf0bca 0x15543034d298be6 0x278e1c689e29ae3) (w 0x1f1a6b9c22d10fd 0x34a43064d758732 0xb22694c9070c12 0x35d43034d778516)) (q (w 0x35e62f2888c9aeb 0x7be2ab81ef1269 0x162a49ac1570261 0x85c6714d7b8c26) (w 0x2c562e78b149afb 0x31a23bec5d30ef9 0x9ec4494c698466 0x341613a8d049127))) (q (q (w 0x2e226b4c4fb1ad1 0x18840d74b8984f6 0x30c613d8c30835f 0x349a645c6211915) (w 0x17545534d2782e6 0x2db627d8b6c9aff 0x307253ac1e114e9 0xbd460f4c1d87fe)) (q (w 0x13b614084ec983f 0x14f2697cad71a5d 0x148c664453d8a46 0x313617a8c4c9993) (w 0x34225d1c5c31745 0x13f46834d0999ce 0x320e17a8c829a0f 0x236a041c15b0105))))) (q (q (q (q (w 0x13f40cf48db94ee 0x304e52f8c12833f 0x226e16280f11135 0x2e2a641ca771905) (w 0x5bc47c4b8b8c3e 0x278e4f1858a9b03 0x182430685f30aa5 0x1c40934553920e)) (q (w 0x361623f8d5a9b07 0x9ca6c3c5f117e5 0x7526c4c5b70b86 0x31d46018d070776) (w 0x362e03d836a83ab 0x2e3a6c6c1e70b11 0x85c3384d8f8c3a 0x23e46974d918436))) (q (q (w 0x16e42e3826c9a5f 0x12b45fe8b469b27 0x2ff619f82fc968f 0x158413982d10c35) (w 0x3dc27584e90b8e 0x17544708425063e 0x152c4fe4d9588d6 0x27f6310857d1a4e)) (q (w 0x28be47c8a2f03ad 0x307a6cbc5bf0c11 0x8440574c1f88f6 0x70c14f865e9b33) (w 0x1c2c04887ec9b37 0x367e3d8874e9b3b 0x20fc30a8a8111d9 0x3686117824c91db)))) (q (q (q (w 0x4826d1c0fb0241 0x1ec439b4da58202 0x93c0bc80049b4f 0xba416c8da995b2) (w 0x304421d84229b57 0x1092608c6890d1a 0x304421d8dad8202 0xb6c39c4c118d1a)) (q (w 0x36c61e38c109b5f 0x1e446d9c61f0bb5 0x1ec43a64db58f3a 0x36e66d386f49b6f) (w 0x1692465c0df1195 0x23344a24dbb8aea 0x15441c24dbd8636 0x175427d8d6d16da))) (q (q (w 0x18242f8860d1b2e 0x2e8e2358ba296db 0xd4c5a883ff11c1 0x253a6dfc06f0786) (w 0x253e174824b05a2 0x75a6e0c00b0929 0x35f41764dc3834e 0x37163848d7d85d2)) (q (w 0x1ce26e3c2d91a1d 0x13d446c4dc98f62 0xc5c2654dcb895a 0xa643774dcd8aaa) (w 0x374660a86ee9b9f 0x48407f89e10e9d 0x2fc40dc4dd39b72 0x82610481d69bab)))))) (q (q (q (q (q (w 0x26aa6ebc2171b51 0x2ff24d5c1a30baa 0x172411d87bf16c2 0xb646754dd98b8e) (w 0xffc41f824b1502 0x29e461385b30b56 0x26aa675c46b1b2a 0x2db46b68d970036)) (q (w 0x376e2ea841916db 0x8ac0908caf05d1 0x84c57d4caf8496 0x93c0ba82ef024e) (w 0xa746e481a315f7 0x246c6c44ddb9bb6 0x139c3df897d0422 0x68c2ea86091b2e))) (q (q (w 0x377414e8afa9bbb 0x86c3844ddd8346 0x376c6ee8dc89bbf 0x365417b8cea9bb7) (w 0x1d0c0d1846b14ee 0xaac6574ceb8f62 0x16ac1ff88ec995f 0x1ea42358c271b2a)) (q (w 0x15f467587af0f42 0x2512476c1a3099e 0x18a20c4c4ad0312 0x374c6ed85d911da) (w 0x211464348ed9b72 0x1854168856109d2 0x11ac6ca85ab107e 0x17545b64c878baa)))) (q (q (q (w 0x139c3df821112fa 0x17543048d971b12 0xeec6ea4b6d8346 0x211412687bf02ea) (w 0x33ae0d1822b0b8e 0x160c2c0845b0729 0x308423a802d004e 0x24dc34b86370c2e)) (q (w 0x9346e282170b5a 0x5d43a6873b0e92 0xb4417682130372 0x2db43108ceb04e6) (w 0x2bec14e82a9053e 0x3dc07d810100ce 0x17e420c8121024e 0x68c65787b1091a))) (q (q (w 0xe4461040278baa 0x24dc68784bb0972 0x2bee2d685b10482 0x34546248c191431) (w 0x1994318866d0ad2 0x2b6414f8afb1576 0xb9a50cc10101f6 0x28660808a191bae)) (q (w 0x1efa57dcd5109cd 0x2bea5b6c30105fa 0x68c2ea8173039a 0x31266cc8c7495f7) (w 0x23b46dc80271b91 0x23b650c8120804f 0x2aec09080fb1a39 0x8ac48d82729433))))) (q (q (q (q (w 0x23b416887091432 0x1d243a6874515b2 0x13f40d185d50e76 0x23b66dc84f70f62) (w 0x246e15082af0cdd 0x28661748ddf05dd 0x9c3d888ed0e71 0x2aec1838894804f)) (q (w 0x2e34348489582f2 0x23b621289f507fe 0x338a5c6c02d0975 0x28666e28a190382) (w 0x27f43e14ceb8c6e 0x2d542038b6c8f87 0x300c19f85030312 0x34760138dd09a1f))) (q (q (w 0x22542b08c750e05 0xb6c23f86370c36 0x286437781050206 0x40e385870700be) (w 0xaac10980830dd9 0x27e436482e905da 0x343c6ec827305a2 0x1c2c08186fd0a06)) (q (w 0x36e40d185d50de6 0x20e07b80270dee 0xa7412585ad1b9d 0x20c31084fd1ada) (w 0x1bdc6dc85d50de6 0x92a041cd1d004e 0x239437e4103845a 0x11ac27e85030e16)))) (q (q (q (w 0x20c38081a3190e 0x2fda013c0271b72 0x158416884ef0b8e 0x10a428c883f063e) (w 0x11fc041c5d5084a 0x15844cc8422912b 0x1d724ccc61b107e 0x37c3ed4d0f81be)) (q (w 0x93c0ed82ee9a3b 0x12c43e54d518552 0x17946954d958192 0x6ba695c5b70b7e) (w 0xd1c564801b19e6 0x139c27584150ae6 0x16fc2e085f30be2 0x34fa0d7c4fd0b6e))) (q (q (w 0x33cc0eb81b90aea 0xafc39a85d5033e 0x7d412481750e22 0x6bc3048607053a) (w 0x10646ca84fd0346 0x12c423f80d10192 0x17043b74d3f869a 0x1c6c609476f8192)) (q (w 0x350c1774c138e5a 0x56c3a4873b0d9a 0x128c17482d91826 0x1dbc3e38d75070e) (w 0x11fc23a846101a2 0x181a3b7c4b108f6 0x1dbc0d181af0526 0x16c41168243048a)))))))) (q (q (q (q (q (q (q (w 0x12c406484191a7e 0x2d9c39f41af869a 0x32425881af0f96 0xd1a0d7c47f08c2) (w 0x13ac1da8243803a 0x17c420a81d1062e 0x12b42db85c10be6 0x317c057429389ee)) (q (w 0x161c2b08c74815f 0xa4c30385330e9a 0x7bc1a684a30782 0x90a149c4f7095a) (w 0xc5c27584e70776 0x17cc2f8841503a2 0x13dc25685b70b82 0xbbc489874c8487))) (q (q (w 0x182414e80af02b6 0x13dc0f782930486 0x2be1a68745095a 0x106405787c30e89) (w 0x11fc23080270192 0x1f2c5be873e815f 0x1d144fe871e83df 0x6bc05781ef16ce)) (q (w 0x118401380d10192 0x2be23f874308fe 0x170c2f28ab31911 0x99c38841af8b7e) (w 0x179454c81ae83df 0x90e06487ca835f 0x218a149c3fd0849 0x300c63a831f0ac2)))) (q (q (q (w 0x90e01382430947 0xc7c2d283c11419 0x241c0cf8cf30aea 0xafc27e87350baa) (w 0x67e42586090e7e 0x35a420884050915 0xc7c62a476f96ce 0x3fc60d84290ac2)) (q (w 0x182416382bf033e 0x10643b784fd1096 0x32412181a303de 0x1d0a0cfc02701a2) (w 0x2bc0cf81ef84ce 0x67e07b8082815f 0xe1400e802105f5 0x1cda121c31b062e))) (q (q (w 0xbfc20a42bf84ce 0x7400b8ac90042 0x69c2a942c7870a 0x2be05782be8edf) (w 0x68c64384f70f95 0x212e6d88a188f87 0x13f4431c1a3190d 0x9c06487c31227)) (q (w 0x29dc42547c3815e 0x2394425c46b184e 0x1bc424a874d0e76 0x27f623584cf04ce) (w 0x124c24a83d71095 0x5bc3b7484b88d6 0x5ac43486088edf 0x1c5c235876f035e))))) (q (q (q (q (w 0x3443e1828513fa 0x1efa057c0af004e 0xd6c181831f184a 0xc0c612416b86ba) (w 0x11c19389ab06b2 0x5ac1e783770c76 0x404675416b8832 0x34820d7c0cd01a6)) (q (w 0xc161ae835b060a 0x161a193c06b0c6d 0x14944098a9f06aa 0x1ac31b8a190a46) (w 0x2ddc08e8b7486ab 0x4945ba83548edf 0x4745bb81ae86ab 0xd5606680d306aa))) (q (q (w 0x14644fa83ab1539 0x1d241aa47c38852 0x1ac67543558e7e 0x1cfc1aa84f702d6) (w 0x1d2406680d30192 0x17143df416b8e76 0x140c36b8411067e 0x1d3439a816b06ab)) (q (w 0x32423a847f08f6 0x128c476874482d7 0x1d3439f81af0766 0x2e6c53b80d304ce) (w 0x140c57d8354835f 0x9c064816b035e 0x6be23f874e82d7 0x7ba0b5c16b057d)))) (q (q (q (w 0xd56057816b0c42 0x1efe24689130c51 0x306450a82d91879 0x21a61e18b5107fe) (w 0x9b461382d11905 0x238421280f70cca 0x2e6c20885c907fa 0x175423580d30192)) (q (w 0x21a6235886891c3 0xd543df828511c1 0xc2a057c027015e 0x40457743558cfe) (w 0x1efe13387388cff 0x81441f40af815e 0x1f0e3e18519084a 0x1f2a470cc150e85))) (q (q (w 0x109a476c61f1222 0xc0c59349a99352 0x28361fe841093fb 0x29dc65888690929) (w 0x21a606980cd08d6 0x101c202838505f9 0xcdc19f8313061a 0x13fc1b5836d0822)) (q (w 0x26c40b782fe866f 0xd842e2840709d6 0xcdc20884170076 0x5aa19bc5cd09fe) (w 0x23b20b5c0af1b1e 0x239c3d443619b1e 0xbfa476c0c906c2 0x1714203835f139e)))))) (q (q (q (q (q (w 0x105c20883370626 0x23b43d284ff0b9a 0x1eca1afc0c90eb2 0x2bc013835f1b1e) (w 0x86c64840af82d6 0x1f2a0b5c2ef05d2 0x13c6b3435f96fa 0x2c2c0928495184e)) (q (w 0x3fc2368841183a 0x11d41ff842489ff 0x35602f80d491db 0x34c43818c030de9) (w 0x108c18f80d50062 0x16ac2f680b3020a 0xa644ea82db182a 0x1bdc23f870700be))) (q (q (w 0x2a66057870b004e 0x223406a80310491 0x24dc2f280b3020a 0x275416d8299182a) (w 0x2a64310847f0dee 0x2bc01387010dde 0xc62818862804f 0x3560578a990ddd)) (q (w 0x309c24a864b14dd 0x2bc48986f4820b 0x33b2013c02701aa 0x1e4449813905a2) (w 0x1c5c06ac10f04f6 0x1cf2431c0230e5a 0x3dc087888d982a 0x9ec125822b17b2)))) (q (q (q (w 0x1a945038a9694df 0x92c11582e905a2 0x3ac06e80c90baa 0x3ac1558a6f0556) (w 0x37443180c901ba 0x1e42431c0e701d6 0x281e39182ab14de 0x9ca537c27b18a5)) (q (w 0x281a54bc1ab12b2 0x37407580e710c6 0x1c42431c0270192 0x9ec13780f7182a) (w 0x1c5c503c5d50346 0x1cf254cc4110b92 0x260c13780f7112a 0x17540d1827b16c6))) (q (q (w 0x101c352498382b2 0x90c1de849e953b 0xd7428f84ef0782 0x4cc03389b100ba) (w 0xd342ea810f0356 0x51254fc4170606 0x2a7c54e403f807e 0xfc2e489830b8a)) (q (w 0x101c2028a9902b2 0x2fda01fc4170822 0x5160d1827b12b2 0x26a254cc9d50e79) (w 0x4ec09980f704ca 0x87436849a98baa 0x1b460ae87df0f36 0xc6c01d851f1351))))) (q (q (q (q (w 0x105c3688a9f1532 0xaac0a2840507fa 0xd342e485c5080e 0x340a01fc411007e) (w 0x23824d4c27b0216 0x259c2ad48e181ee 0x22d46288c49082a 0x68c13d8bd904d2)) (q (w 0x24fa2adc8e10f22 0x9cc30486070472 0x18a42ad493f9b12 0xfe4318027007e) (w 0x101c2e48983140d 0xefc67f455b8822 0xc340d584ef00ca 0x1c7c011807b067e))) (q (q (w 0x15e448340658baa 0x90c30581ab09de 0x26c402e851f097e 0x5642ea801b14ae) (w 0x1940ac81330d4a 0x101c2e285c1082e 0x1c7a032c411080a 0x194635803b1162)) (q (w 0x305439f4065882e 0x3dc087888d18d6 0x223652b86d6877f 0x101c2ad83bf00c9) (w 0x218c013803f0822 0x175454b8a9880cb 0x156e15584070b92 0x156c01d86d10265)))) (q (q (q (w 0x105c01383bf028a 0xaac20884070b92 0x19601f886300ca 0x194314835f0fc5) (w 0x1c7201fc863007e 0x9a032c0dd01d6 0x1d44ba4145913a 0x34cc479435f80ce)) (q (w 0xd7c09c873902ba 0x51445a840f0606 0x3ac3ae81ab0f66 0x1e1a0a2c02701ba) (w 0x9c0a287a514de 0x1d7444e8bda828b 0x9c20b8411080e 0xd7c44e8b2486bf))) (q (q (w 0x17540a284110b92 0x51601f87a9004e 0x2d8439c83fd02c5 0xfc0a280f71412) (w 0x259c114403f804e 0x320468588ac828b 0x5c5b641638e9a 0xe0c1f78385003a)) (q (w 0x188443784a7076e 0x35b2114c9a909fa 0xbbc168829d17d2 0x8a4095821305da) (w 0x175431084fd04f6 0xe0c1f78cdc86bf 0x188443784a7076e 0x1c5c4ea8736877f))))))) (q (q (q (q (q (q (w 0x1b462f282988ab7 0xa741558609115a 0xefc0ac855a90c7 0xfc013841906be) (w 0x35b4146812a86bf 0x13f40d1827b0452 0x103a095c5d50c42 0xe14114c2ff05f6)) (q (w 0xa3600e80170042 0x129c1db838307de 0x4e21dfc62110de 0x9ec6838849010e) (w 0x23843b684190f22 0x19c43604849804e 0x108c52783ab0d83 0x11fc479861b107e))) (q (q (w 0xa7c15488ad05b6 0x1f5c3a143ab8556 0x133c42483ab1163 0xd7c403857d004e) (w 0x4ac3c3435f807e 0x1ea401387590832 0x331201fc03f06be 0x129c5f98bbb0b82)) (q (w 0x2e2c075812f09e6 0xd8458e8db30c3e 0x358a095cd8f0b9a 0x133c5f0827f0a02) (w 0xeae1418bc086bf 0xfe013835f007d 0x29b21afc405081d 0x2d1a424c5330606)))) (q (q (q (w 0x9aa4bac54b09e2 0x291a4c1c5bb0b92 0x53c212824b07fa 0x295e2d78422940f) (w 0x29be37480710fdd 0x5cc1c284050b95 0x3d420a4a9782e2 0x8400b801d05fe)) (q (w 0x2a662aa8243070a 0x181c5b08af5081d 0x2a7e28885da953b 0x2a762db85bb1539) (w 0x2c7c64d85f10485 0x105c022898e9567 0x3b411982770322 0x27ec516825a8323))) (q (q (w 0x213420b85c90aa2 0x268c4ec49fb8822 0x75a4d1c3250852 0x17cc0c18cf30aee) (w 0x15de284854b0b7e 0xe0c4268551058d 0x4bc44882fc858f 0x654202841101ba)) (q (w 0x22464bf8c6b0916 0x105c2e489290639 0x24a642c80ed0502 0x2aca516cb611989) (w 0x33d43a645778aee 0x6a41a184ee9567 0xf8c24e41a98af2 0x2b2605e80f48687))))) (q (q (q (q (w 0x21f450285bf04a1 0x14142a58b1f0eae 0x1d5e2e08a2c84a3 0x18343048af5155d) (w 0x2d1e12980f315df 0x27f642689fd082d 0x12ac4fe80c91b4d 0x1d5a4fecd8f0f2a)) (q (w 0x36ca5b6cd751776 0x141458f8bd98b6e 0x2e7e5cf84109827 0x27a62f889e906bd) (w 0x183430484bf155d 0x90c54c8bb8897f 0x2ee61c282fe9533 0x1e642e08d71003a))) (q (q (w 0x90c54c840f1196 0x182425f8bd89533 0x2d5e5ab8a2e897f 0x1cdc41b85ab0531) (w 0x31846234bd98f1a 0x312653f85b3187b 0x125a629cd790531 0x31d61e68c5588a6)) (q (w 0x1c0414e80ed1941 0x1d0c11982670fae 0x320e23f87429903 0x18ea648c91b05dd) (w 0x36941bb869900da 0x192c06881271b46 0x326e2358495184e 0x1f5a650c4191285)))) (q (q (q (w 0x33ae39b8c5398a6 0x12ac5348a6b1a95 0x29d41228a6899db 0x2c0a122c2ef1b52) (w 0x2c34c887f055e 0x29e424a8c270c96 0x9dc01c4cf388d6 0xe6076823311c2)) (q (w 0x1822470cc190d19 0x16ac4544aaf955e 0x33c27f4cff92ca 0xff466840cf8f62) (w 0x340e2d5883689ff 0x33c39b4d0792ca 0x2744414858a819f 0x107c28c48298ac6))) (q (q (w 0x22a62b18a391152 0x1c240bb895d18c1 0x1f7c17481fd14ea 0xa746864d218556) (w 0x21cc44e823304b2 0x2c3468d210f0e 0x29e461384950afa 0x17e4235864b0c52)) (q (w 0x1e242468ceb0bb2 0x2d42439c7930f2e 0xbb2512cdbf144a 0x289467982d9149e) (w 0x192c61384950016 0x10642be88fd144b 0x3152679c7970f12 0x33c3cd4d2187a2)))))) (q (q (q (q (q (w 0x17e443986f519e6 0x1cda067c7970f12 0x2c61b85ed0532 0x17e46138493092a) (w 0x106447e87970f12 0x35741f0400b819e 0x236c34a8637106e 0xb642f682a919c6)) (q (w 0xffc21280fb142a 0x1a5661a845c819f 0x21ce20884ff1119 0x215a446c0ed0e71) (w 0x21ca2b2c5650656 0x21043a6487382ae 0x33ce2358dc0986b 0x168a699c2670e89))) (q (q (w 0x25d40f48a7b0ac2 0x7a62a584f1095a 0x18542b8c2050ae1 0x29ee073841692eb) (w 0x186a69fc22f020d 0x2f6416d88f318ce 0xf0c53b868d0d7e 0x2c2c5a288e5089a)) (q (w 0x31d408d805f08da 0x2f6666f84289617 0x350e41b83250b5e 0x124a585cb0b0e6d) (w 0x1e326a5c463089a 0xf743614b0b9616 0xd94046807b0d9e 0x2dec2118507063e)))) (q (q (q (w 0x31ac5aa8baf07fa 0x2ecc18884950782 0x2c585846b011b 0x7a411f8cfc9617) (w 0x30dc1ff88370f2a 0x17c00585f90786 0x17643148b0b0236 0x29dc613848d19d6)) (q (w 0x1e3424a83c10926 0x1c420f4c4191286 0x11b4188841701ce 0x2c58581e9011a) (w 0x23633281248017 0x2c0f4c2bf0de9 0x2c2e0d58c868017 0x1d1a675c5631831))) (q (q (w 0x31ac6a24cfd9226 0x1a3c3894d458fca 0x20dc6a183ff0cc2 0x198c66986908d1f) (w 0x20dc6a185ab07fe 0x293c48d471394ee 0x357653b87d711e6 0x17c325868d19fa)) (q (w 0x309c6e08a770236 0x17b414c8cfc9ac7 0x309c3898d63186e 0x17c6e084950926) (w 0x2c2fc8a770236 0xb6c50a869499fb 0x29dc08d805f13aa 0x358e61384931b82))))) (q (q (q (q (w 0x1f7c17481fd187d 0xf826b3c64b0556 0x7143498ce31606 0xf8632786510c72) (w 0x35442da84d111b5 0xf8408380b3016e 0x109421182d900aa 0xffc2f68a151832)) (q (w 0x358c53c8d670d2a 0x29dc2be811b00be 0x309c24984951b82 0x28545278c3e816f) (w 0x29dc04c82db11e6 0xc7c2558bd8820f 0x1454018836b0f5a 0xc63d587a50122))) (q (q (w 0x34bc0fc8c3f1921 0x198c01880ed19ce 0x17c32586910d1a 0x370453b857d0236) (w 0x227424a83c1184e 0x33f42fc80b714f2 0x3dc45540318016 0x339c697842505a2)) (q (w 0x1a5439c83ff142a 0x2274083803110d6 0x12542498c27016e 0x17c00585f91b82) (w 0x29dc67e857d0236 0xffc66881308063 0x1cb434a80e702ae 0x2de413811b00be)))) (q (q (q (w 0x352c098c68d1ab9 0x209c08d805f184e 0x1d3424a83c311ca 0x1b9c13d808b016e) (w 0x17e447283c307b2 0x125461380310016 0x26a4410464f8926 0x224c6358ced0d86)) (q (w 0x205c41387ed14ea 0x207a328c11b00be 0x204c52f8d170122 0x86c43f88a30fd2) (w 0xb441698651078e 0x1f7c174821303fa 0x194608d805f0556 0x31ac4cd810f026d))) (q (q (w 0x36743f687b30ca6 0x1a4e44e811b0efe 0x46c02f87e90261 0x104427f81368263) (w 0x227409884ff8122 0x352c3288693078e 0xc432785f9184e 0x246a098c4950016)) (q (w 0x1eb417482ed14ce 0x1a3444987d105a2 0x21d43d587af0eba 0x4c407680eb01ba) (w 0x194444e8693078e 0x46c02f85f91a96 0xc424a864f184e 0x1e2c09b41318016)))))))))) (q (q (q (q (q (q (w 0x31ac0738651882e 0x36743f6872d04f6 0x1b8a40fc11b0efe 0x1de439487e910e6) (w 0x9ec04589348dc7 0x4da394c6d90e3e 0x1ca4048887384f6 0x1a541ff842501ee)) (q (w 0x1b8e08d805f0dc6 0x8fc3e88a6d0e4d 0xc0c2c2886b0e4a 0x2804168840f05da) (w 0x1c5444f8893021e 0x37407380230e3e 0xf1c1ee86e301d6 0x124c6138495103e))) (q (q (w 0x281c07b88728b0b 0x21fa394c73f0122 0x324125822d0e92 0xba40fe821b0e52) (w 0x46c02f82ab0fbe 0x223427f873e8e53 0x1d341e38729113a 0x193c2c28d4b0262)) (q (w 0x2c2fc8495184e 0x7543d640318062 0x21c43e74131913a 0xba40fe8c67043e) (w 0x350c09882ab0fbe 0x19ac33386790d72 0xf642268a7706ee 0x12542498c270786)))) (q (q (q (w 0xd3408d805f0832 0x2c2be8d2709da 0x128c41041318062 0x209c1bb86671a86) (w 0x309c47283c3089a 0x46c02f84950926 0x4c6018800b0262 0x1b9c13d808b016d)) (q (w 0x309c47283c307b2 0x4c467e84950926 0xdb205bc00b0bf2 0x1fb418881318a1e) (w 0x4c20eac11b1b3a 0x224a098c3110122 0x21d435882ab12b2 0x1cfa1ecc0eb01ba))) (q (q (w 0x2fb43d284a393aa 0x12541e0813107b2 0xf660058031016e 0x17c2be8dc1020d) (w 0x13b661384950236 0x7545ff83c70dc5 0xf04098871f01ce 0x754276873e83ab)) (q (w 0x309c1e0813107b2 0x2c2fc84950926 0x2fb2018c0b70062 0x2b4a05bc7b30ca6) (w 0x240a0eac5230a4a 0x250c01843d98b8a 0x33431d40318832 0xd4c21444ed81a6))))) (q (q (q (q (w 0x13fe63a8c65092a 0x10a41d1844d14e5 0x161624a8493184e 0x161463283d318a9) (w 0x18bc32084ff00e6 0xf4e01480cb0c62 0xd9e287831106cd 0x1541f08d3f0b69)) (q (w 0x109421182d909a2 0xffc21e8a151832 0x17c0838d67186e 0x37046138493092a) (w 0x158c470410794f2 0x370438981071432 0x8fc0138705184e 0xc4383805f0bf2))) (q (q (w 0x81e2878206820f 0xf8638984530925 0x68469780e10df5 0x9d437982691156) (w 0x3dc6e844ff8ee6 0xabc17544ff89fe 0x12546138c3f114e 0x20fc30d88390ada)) (q (w 0xf8427f82d1142a 0x1bb4383805f14f2 0x1bdc00582751136 0x1c12157c031020e) (w 0x2c38582af1226 0x22a438142af8062 0x2464364808f040e 0x81e13a8d070dfa)))) (q (q (q (w 0x1c1468281a3033d 0x1bdc13a82af040e 0x41e018800b020e 0x67e2d7841b09a9) (w 0x226a083c46b020d 0x34c622420784ea 0x109409081250802 0xabe214832d1736)) (q (w 0x4841ff80d314e5 0x309c2498b9b084a 0x21041958c3685d7 0x1a3a1f0ccf5183a) (w 0xbaa27fc83710a6 0x49421483c9009e 0x3132157c495055e 0x352c093869900da))) (q (q (w 0x30da175c32b01a2 0x16bc1ff885314d6 0xf4c200800e8b0b 0x10942148029009e) (w 0x3e5cd81250242 0x1f94284854b0b45 0xbbc2da8213048a 0x33c16c856109a2)) (q (w 0xf0453c8a151832 0x30dc21e841f0202 0x2e6c15780fb05d6 0xcac24a8c2714ee) (w 0x16d21e9c4930bf2 0x33c25582d9048a 0x2e6c3a28a79142a 0x5e45c640cf94ee)))))) (q (q (w 0x33c24a44d19282 0x33e249843d184e 0x6cc0d685b917c9 0xc441b384cd098a) (w 0xf4c28a80cf0a96 0x40407b83e10782 0xbac61b841f063e 0x2c27f82af01f6)) (q (w 0x12546138a771736 0x17e419581070926 0x124c53b83e10e9a 0x41c5cd8495184e) (w 0xcf8bf2 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,2150098844208105591415719610859524),(5,1139503072822435927),(7,307041169856085832344984035350),(11,119860593524869),(14,119860593524871),(16,119860593524883),(17,702641815212294172),(19,1139537711398584407),(24,1139494826485227607),(28,68917036764701926009602135),(30,71335072983970160288530573),(31,1139537711398125655),(47,548888),(50,1008890439170834528),(65,8523224515651023069206),(70,15089828501747555958788),(76,6308716575),(78,65894021054729772913016965),(80,5476443726140886604736308961148934),(86,515045322516465976012119801990),(87,9335092931777203462169),(91,8855468572614253740084),(103,5131749245067103094674827963326517),(106,8301796025628023988252),(107,56631425687559),(114,139100368904345),(129,32989308690452),(130,119687567288492760521785373),(131,1139477232688488472),(149,9335174024612942626969),(152,1031438677367398553),(161,102265387180181),(162,131954214576272),(164,51131451678741),(165,40133852315665),(167,51682885394454),(168,1121523314164293729),(177,72543850936874578869657630),(178,136901949825159),(179,1071984270167023791),(180,136904097587350),(181,1783487581959716895),(189,32038674276312695781498884),(190,1315106069726666756),(193,9335097462319832473769),(196,1044962122512277637),(199,810742502202318980),(200,125356473647257),(201,1026919682362613892),(202,1026919682631049348),(204,161631296610310),(207,495452590235639891),(212,9076838540037728886919),(215,136347495686231),(226,1769972931565568044),(232,1040433780048076967),(234,16107003984),(235,102266259734690),(241,55531914371117),(244,11275534423),(246,633901471333153050184327495884),(247,123151745474585),(248,490925348289396781),(259,139100369002653),(260,860289795288826018),(276,89070240841860),(280,1787960941393371154),(286,9335160511064274591891),(289,125908712800453),(290,11327886675342454764609679558388916566151087374342),(296,9445872513350387933352),(299,1108003719927611545),(307,5838725145),(308,104465954029718),(312,1107989974287294614),(326,14631420108),(329,116004785676310),(331,1108009767241474203),(332,8187994143),(349,6789217068525882196125),(351,11275001881),(352,563012082607030325),(355,77380587593330432562233492),(357,138551150149788),(358,1135011021691650204),(359,1212485),(370,4026925087),(376,80273342496835),(381,887298196832829572),(382,896305396087570564),(383,950348591616016516),(384,124804368744580),(386,144296506903556983148246651605430898327556),(388,1459208065542299652),(389,1459221259950268420),(394,8560320698774204096645),(398,1026932878649892996),(403,122406432757867286043369476),(407,12027664488512367419398),(408,12027736546106405347334),(409,12027736550504854511622),(411,1121523314768552084),(417,1153045214564835529),(419,963883583378350214),(420,1035941177416278150),(421,1035945575865442438),(426,1747451636101980164),(431,1794244),(432,1139547610426384532),(443,15053020595190753755202),(445,923326993851793540),(447,932334193106534532),(449,1153060609002791112),(450,119860593524899),(453,418877101442646084),(469,136904701190297),(470,4058707082415199346758),(472,1121531560635859113),(473,62128246087753),(475,140752589545632),(479,139104395993248),(492,9335097462318826102985),(493,62129789542417),(534,122060220711062),(537,115462211281029),(546,14698111124),(593,109955995050013),(594,9445818456958974943392),(599,15436906723),(601,4501496501875354517541),(607,9445872513349582594236),(616,454917441991155717),(624,136905708339353),(628,1071984270166769830),(630,15089733919008555704326),(652,60479448473622),(656,62126568210477),(661,901179),(662,119989097659022580941733892),(663,18610672720312785016853349397329739785),(664,123315045795675641727402050),(670,309519165997544756919495245870),(674,13429734148748914294828),(675,13429788193594314162225),(676,13429788191944442740780),(681,9445872508947844579485),(684,8449626711987856973988),(685,11275567157),(686,1135039063399170220),(687,8389042224),(690,508963389520404559),(696,13503521126143398363199),(699,77380587638373577204768930),(701,131957436039342),(706,1382790499148251182429213585587087174837641241),(719,77380587593335931865243849),(723,1548319),(757,68726724984891),(759,6308732987),(763,138555311210682),(789,1751936540138848260),(790,17181909173),(791,1769950938648330244),(792,1787965337157812228),(793,9076816018191838306482),(794,1751958533056086060),(795,1823994134176776196),(796,3318039),(797,1842008532686258180),(798,7748447747163028619411),(801,3318025),(802,3318029),(803,3318031),(804,56631426015279),(805,6510305309),(806,99517144924293),(808,6789131486387321766020),(810,10810197383048111292443),(812,3318043),(814,3252517),(815,247607957346947703477347958790),(817,3252519),(818,15089828501747556081668),(819,3350823),(820,14352044320389790793794),(821,14499618272979467206722),(822,1783483730447679532),(823,1819512527466643500),(824,1842030525603495980),(827,2271773491464582780496249394085892),(829,14794766178158820032578),(830,563017031214809165),(831,47833654960135),(832,3318085),(835,3252551),(836,3318087),(838,14942340130748496445506),(840,14610298737421724516418),(841,8855198347837766697012),(842,307041169708493860410606764060),(843,3318109),(844,2271892346101135253292025345753104),(846,950360688592978068),(847,80273342496875),(850,92368775725188),(852,1026900988382969956),(854,12950091770787864870978),(856,900800198816596040),(862,1134987379439861884),(864,277332120402588641210264829996),(865,1080944183911415920),(866,963850593599782998),(867,1035908187637710950),(871,657604719426961424),(872,16845037599),(875,110511791440006),(882,68726724976693),(888,6510313559),(892,9187550532977523703905),(893,684627416702812184),(900,222108462866476),(905,31133418946813199731204162),(910,1008886589873487968),(917,508967237945180222),(921,9224493560170953719986),(926,80273342496798),(933,7583555601),(937,14430027911),(939,138004011778248),(941,495452590436966473),(942,810728206269186100),(944,138548934582325),(945,127008023060575),(947,968375086901174407),(949,136905372278937),(951,391853304252145685),(953,12148088965),(955,125908511432852),(957,17614238560735380151456110419145769004),(958,1071983720276877513),(961,490936345016475718),(965,887298197302730884),(972,15369216133),(977,1116976830361927800),(984,47830836387860),(989,1044962122311188646),(991,98961885397017),(993,277329399876705093782939549700),(994,138553766846531),(995,9445872513900076630220),(997,1153060608935755924),(1001,68726859505751),(1003,491551),(1005,1116972980930379896),(1007,3557163037),(1013,67627347927078),(1021,62129319952422),(1028,2251609936497483573855380341899308),(1034,68725986926609),(1039,8855198347837766696988),(1044,110016824886424924320038956),(1047,1012666085185398941849200246788),(1051,463922444504809545),(1052,463924093772251215),(1053,139105000063037),(1054,8389378110),(1055,6308913214),(1057,463922444504735766),(1058,1071984270166614182),(1059,67077793439806),(1060,130305349181541),(1061,34155917976801307974344729),(1062,140754468831380),(1063,1121531562716111001),(1064,8389361724),(1066,140754468921580),(1067,60480052568134),(1068,14094344345),(1069,83018967040070),(1070,8707894651363880632489),(1071,1040449725517078678),(1072,68725986951197),(1073,633901770612746021303512178741),(1074,14094541001),(1075,441403896880578610),(1076,2271870062273438549775082861010952),(1077,84122639171612),(1078,13758963860),(1079,1153054010859135136),(1080,7382745139),(1082,900804048113434676),(1083,16712007864),(1084,16711753897),(1085,1116976830227611700),(1086,1153060609002873020),(1087,262470492037476332793191841836),(1088,140754200223928),(1089,9076626844464413065351),(1090,17181909176),(1091,103366442524819),(1092,896315842521899142),(1093,7933005284632488460420),(1095,1761428),(1096,22016411003540544496654006744473520818853065793689),(1097,104464947290247),(1098,8523224515650552848406),(1099,140754468380829),(1100,1564720),(1102,12416393268),(1104,105015844151461),(1106,15053034108739421585474),(1107,33551491928950896100589612),(1109,855785096015585430),(1110,725163659088871452),(1111,8560118005452340666440),(1112,15033172028),(1113,6308978750),(1114,116010826121366),(1115,1139532766213980314),(1116,62129319952446),(1117,8523301086745796616327),(1118,67623522172948),(1119,77380587593332631719485609),(1120,51682885484566),(1121,968375086901149846),(1122,609139345669368572183893950536),(1123,29140413816852),(1124,68725986730013),(1125,1286291),(1126,13154689157),(1127,8389378079),(1128,14899929241),(1129,136901613223960),(1130,6789122481387425824901),(1131,7583793169),(1132,1044961022799585444),(1134,563000534983155732),(1135,136905708339381),(1137,563017031214342189),(1138,62128917299273),(1139,62128917241929),(1140,13540387581146570522690),(1141,2271904730338006202848682145497134),(1142,6107619350),(1143,29138736037907),(1144,8389001245),(1145,393247),(1146,10201063448),(1147,563012082606874641),(1148,1139514621721690274),(1149,109406776270916),(1150,117659019255903),(1151,62128917127235),(1152,101167217803412),(1153,9335097462319832735945),(1154,905324692319305875),(1155,1139514621251829917),(1156,6510215199),(1157,9335160511064878760114),(1158,90713266470932),(1159,62128917282889),(1160,140754200355045),(1162,68727664943149),(1163,47830836387848),(1164,62128917299217),(1165,1819512527667970077),(1166,563017029805252677),(1167,103366442524836),(1168,981897982156111924),(1169,136901345706132),(1170,67627213692996),(1171,9194119188),(1172,8412634141898849984665),(1173,828761849185280148),(1174,900799097895395409),(1175,1108009218089869510),(1176,756683907134595081),(1177,136901949825174),(1179,6308741171),(1180,83019436843078),(1181,9999425558),(1182,609136625549358436973267959942),(1183,633901773748859193205139406998),(1185,14362091615),(1186,1044961022799282309),(1187,9298280544712867512544),(1188,74355948497792502709264404),(1189,562979093835128857),(1190,900767759061950487),(1191,9076626829063934615572),(1192,29139004497928),(1193,68727664844845),(1194,76169374120719644240347284),(1195,14430011540),(1196,1564732),(1197,137455464104083),(1198,59380406312996),(1199,463918595274170393),(1200,495452589698629654),(1201,508946894765039624),(1202,67077793439838),(1203,1564845),(1204,1121523316177813639),(1205,1135012122142802076),(1206,14430027923),(1207,135254360244374),(1208,9150584977888807780472),(1209,15369650381),(1210,110621214004751794283593791),(1211,60480052568102),(1212,1482899),(1213,1107994922089595015),(1214,131957435981998),(1215,8892344063958369771673),(1216,6788964825709895409737),(1217,116011228922022),(1218,136904701452472),(1219,62129320009766),(1220,968382783885197465),(1221,6789217058628868055173),(1222,67627549253702),(1223,828761849185206425),(1224,8389509214),(1225,1153045214363574432),(1226,7416419867934143488133),(1227,563017031214735420),(1228,74357461319966529617059902),(1230,12818817118),(1231,138552827412575),(1232,70428452356703584194543766),(1233,609122116483614184726271287369),(1234,136904701681848),(1235,846777897163571353),(1237,70126220951341722898866310),(1238,68725315715103),(1239,8855401035659521876039),(1240,9076843046387410083975),(1241,74357498236005667703169159),(1242,68727060881502),(1243,1121528813467402409),(1244,8781690634858913120422),(1245,8389492828),(1246,1040432680938946695),(1247,463918595878494230),(1248,495452589698654246),(1249,9187505487632045244551),(1250,8449437547608159715461),(1251,1108016912322150575),(1252,1107986675551035542),(1253,76473819184912146277613718),(1254,508963387641036817),(1255,9076843046387410583687),(1256,62129655570480),(1257,77681785949476976015360136),(1258,3557023773),(1259,56631627399206),(1260,463926292795432998),(1261,8389320735),(1262,1107986675550830740),(1263,136905372786872),(1264,16711999657),(1265,20605326119331164229889256190315462700),(1266,8892375604550803497161),(1267,9076870068535266418886),(1268,1153060608466002139),(1269,8389509182),(1270,1135033560404377661),(1271,140754200363223),(1272,136904768676024),(1273,2048766033420227578026672261546020),(1274,119989355976491107170304004),(1275,1080990366486618164),(1276,7583809553),(1277,633901773564562891453913956500),(1278,633901773859769334626960203801),(1279,98966516506685),(1280,63777626147688221615734916),(1281,950367834143244420),(1282,9335174030110768922792),(1284,810732055700734004),(1285,1761413),(1286,1212499),(1287,846777897163571333),(1288,1080994217999302821),(1289,7674638256168252833801),(1290,6510305342),(1291,123314603042287727034376258),(1292,222108932980789),(1293,499953440211329074),(1294,1010193228270035548701096288322),(1295,76473413554713553729380524),(1296,508967237811044429),(1297,1130538760830238870),(1298,277330608913236705748344610841),(1299,61029405556799),(1300,25994340227052891329839108),(1301,9150490364358582894712),(1302,125358420099272),(1303,9445872475962495828130),(1304,14094344349),(1305,14429888669),(1306,9261373528722122129470),(1307,14094344325),(1308,62129320009798),(1309,17044108017671),(1310,7584178256),(1311,139104932864153),(1312,14094467093),(1313,16912310332),(1314,68727060865084),(1315,1720341),(1316,8389484636),(1317,68725651243067),(1318,8187682863),(1319,6308634671),(1320,9999425544),(1321,103366241058964),(1322,307042983687519092713074475052),(1323,54432134520902),(1324,127008492937417),(1325,14899929238),(1326,122060219293716),(1327,7181475876),(1328,138546787393631),(1329,8389361709),(1330,8389361723),(1331,56631627227183),(1332,59380540940324),(1333,56631426293839),(1334,59380540940356),(1335,9150485859658302169097),(1336,55531578957860),(1339,876638),(1340,770107),(1341,13154623641),(1342,270245116042616837),(1343,56631627014151),(1344,8188076111),(1345,1024059),(1346,563009333827764284),(1347,436892599463755784),(1348,108312969494662),(1349,8389091359),(1350,436889300592959505),(1351,14093066262),(1352,14428610582),(1353,393263),(1354,9297974246605583335548),(1355,1126035160598937763),(1356,77380587539281739475484824),(1357,118207567093831),(1358,1153060609405518024),(1359,1153058410315260105),(1360,7382483003),(1361,65894390187793823386845316),(1362,15301640255),(1363,9076883579334148505775),(1364,53332622827593),(1365,118211594494087),(1366,262471701406026817888745537580),(1367,140754468503740),(1368,454903699236519941),(1369,8854941606371163086873),(1370,9335174024054931456024),(1371,8560329699926614810760),(1372,1121528813870309560),(1373,454892702778163205),(1374,9187505472788638302376),(1375,139104932995241),(1376,9224480048822248685746),(1377,6510313503),(1378,1153060606586691772),(1379,68725987065885),(1380,6641530511650326749316),(1381,14942340134597927993410),(1382,14610298741271156064322),(1383,1761476),(1384,1761301),(1386,53332622778385),(1387,103366442524835),(1388,55528894341140),(1389,99515802632220),(1390,8389115933),(1391,68726725247067),(1392,115461875736723),(1393,62129655521297),(1394,8523395679379461947524),(1395,1153045213155164305),(1396,9298280544712867446968),(1397,53331616145476),(1398,125356742189156),(1399,9445872501802764042372),(1400,56631627333679),(1401,563005485335814217),(1402,1067478469435760772),(1403,463914747386470468),(1404,12027664488512367419431),(1405,1080991469421273251),(1406,56631426162767),(1407,7248584771),(1408,132506252353603),(1410,53331683303455),(1411,68725651431484),(1412,68727664902197),(1413,1044962116203454551),(1414,905318094377099412),(1415,101166210342935),(1416,104465952989207),(1417,828750302635163781),(1418,1139547610023649464),(1419,1035950524204638342),(1420,563012082741321776),(1421,1139548160853377249),(1422,139104932864184),(1423,1153060609606951141),(1424,563012082606833717),(1425,609136020865038158979241525385),(1426,9076626844463339307143),(1427,130298906689604),(1428,1139547611433148600),(1429,47833453633555),(1430,63778253305456582278062212),(1431,1035950523265114246),(1432,74357424376962982666748038),(1433,508963389319012425),(1434,62129319976991),(1435,7932928701997742358663),(1436,1049447026616762533),(1437,828750302635262087),(1438,68915560935102388437680260),(1439,8892375604550803300525),(1440,68727060865116),(1441,463918595274121235),(1442,53332153073695),(1443,77380587534768242834186389),(1444,9335174032860353700024),(1445,1121526065091354820),(1446,99517077823622),(1447,307042983687519092713074475045),(1448,17614177713508382658974751463701684228),(1449,495452590638293065),(1450,15369650377),(1451,9445872508948314439842),(1452,161631296610313),(1453,68725987041367),(1454,563012082338472009),(1455,423386199231766547),(1456,1720453),(1457,6789163015433608175749),(1458,29139004497942),(1459,1153054010859307209),(1460,13490167941),(1461,8389156914),(1462,9445872508401713029320),(1463,15033098307),(1464,1013428127551529120),(1465,76169742915970285777748092),(1466,5839020054),(1467,4899495944),(1468,1040449725517054102),(1469,70126147096801536703266948),(1470,15369576596),(1471,7416419872881677353108),(1472,125908175888532),(1473,1062977070777835684),(1474,1121531560635736217),(1475,1108003719927685270),(1476,1044928033289609351),(1477,1139547610426384585),(1479,140754200436967),(1480,135254830145734),(1481,1108007568553951367),(1482,136904097587335),(1483,1121531563320606945),(1484,9335137996365948010660),(1485,6308945987),(1486,140752589553759),(1487,1153060609539743892),(1488,9335137999112780685444),(1489,1130504671606874199),(1490,14430085321),(1491,14094147737),(1492,14429692057),(1493,8892375592454497796232),(1494,140754468626620),(1495,125907571744921),(1496,127008023060630),(1497,125907571515539),(1498,1040457421158785193),(1499,609133602644441524198700105860),(1500,65894242622850078675615876),(1501,140754468610253),(1502,8781695141207319584934),(1503,1135039063399170237),(1504,136904701313193),(1505,7584145475),(1506,900776556631875651),(1507,14429888665),(1508,15369691337),(1509,1107983376009314367),(1510,1108007568822427798),(1511,828746454143139973),(1512,4161183773),(1513,945865335302799494),(1514,905324690909896839),(1515,968378385436033174),(1517,887310291930628229),(1518,968375085223190663),(1519,123160269275341),(1520,16712007833),(1521,463924093772177430),(1523,3800466176181677580310),(1524,135252682408099),(1525,103366241099924),(1526,125906229469332),(1527,8389115957),(1528,131957436039345),(1529,77380587633869427754934486),(1530,563012082741321764),(1531,1040435979876712614),(1532,563012082606833700),(1533,71335183677961894102401192),(1534,8523301094991194112132),(1535,1080973868241920017),(1536,1324114921872998406),(1537,127008962560169),(1538,136901345706141),(1539,99516138307731),(1540,1013429776953188487),(1541,62127776063527),(1542,122060220711065),(1543,563000534513369133),(1544,4516045199375589387113056489969447148821430297),(1545,9445872513350387933409),(1546,5838725142),(1547,1040455223679312073),(1548,7382720599),(1549,60478978252825),(1550,50033617788953),(1551,252568483212491190554824065028),(1552,262472003526792244406432153644),(1553,1013429776952729733),(1554,15235317908),(1555,6510329933),(1556,1139547611097530583),(1557,756691059061342340),(1558,16711983273),(1559,1139547611097391288),(1560,1044931881915850887),(1561,1135008823070654488),(1562,8854941611871003263001),(1563,2515281262251981717995589676318748),(1564,262463237744553761983627837444),(1565,255045269210546299798540165124),(1566,262473815845506918486712311814),(1568,1819522976518586421),(1569,9298059812248247607377),(1570,21763099804354644795244548),(1571,3910970977696532979718),(1572,2150190464163609219298578835759127),(1573,1008926177124515936),(1574,262474421489161483201370275844),(1575,14899929235),(1576,140754468831411),(1577,140754467610655),(1579,1040431031470203030),(1580,262472305979671133941301526556),(1581,549710364806472495737670254724),(1582,67077793480783),(1583,103915929854108),(1584,55528894382125),(1585,103366241099940),(1586,119687567288493311217205314),(1588,125906229338245),(1589,13490135173),(1590,114362699792517),(1591,68727060881470),(1592,47834258989081),(1593,9076870067985174806697),(1595,963883583378350217),(1596,9076766459352000544921),(1597,828750302635253896),(1598,2535603288958688493228051057180703),(1599,109408991109221),(1600,123157449801815),(1601,123151745540183),(1602,269899643983874462136911577092),(1603,1044962118283829335),(1604,589329282504707858800415850583),(1605,9335137992515777699993),(1606,1062975421308764293),(1607,968375085223272584),(1609,9482765963555997745204),(1610,968375085693083784),(1611,7342691439533838475398),(1612,9297848146915528573052),(1613,18611342116593473933674999726842552345),(1614,99517749035161),(1615,12148048025),(1616,6510338135),(1617,1107989974287294630),(1618,68723637919792),(1619,136904768676009),(1620,1842030525804879918),(1621,463922444504735806),(1622,2535563670948496279326199804018734),(1623,9076545710942247395348),(1624,53331481927688),(1625,1035947774888738918),(1626,1035941177416278183),(1627,17181909145),(1628,8389492796),(1629,68727060865077),(1630,1328598175166021636),(1631,2535576054278599099717986134999084),(1632,360328107061862407),(1633,508963389520404553),(1634,1026936177453236356),(1635,105011749986407),(1636,279807395833728110513388732462),(1637,1062975421309026341),(1638,454892702778204165),(1639,17614096554156082120614521895129235460),(1641,67077122302031),(1642,2150170652891555898194179481714692),(1643,56630956449865),(1644,277331515939669825596911108140),(1645,212945635988693620552458354692),(1646,119860593524904),(1647,1324114921872998423),(1648,67623992074276),(1649,1819512527668027438),(1650,92369446740029),(1651,101167217795220),(1652,725163654659670032),(1653,62129319927895),(1655,8389115963),(1656,8264848494286016135264),(1657,6510272591),(1659,125906699329705),(1660,1324114922074324998),(1661,131398552559686),(1663,828724460756123735),(1664,77380144857960215047700649),(1665,553999385324347465),(1666,127005741097110),(1667,508963389050642505),(1668,57732997103667068974366868),(1669,62125963976721),(1670,1376316),(1671,6641535013599545688116),(1672,110621214004751793209720892),(1673,8187772975),(1674,7584186415),(1676,74357793388417197140197542),(1677,8301863581822666064020),(1678,9150292207624044707960),(1679,1139548161390158012),(1680,62128917159965),(1681,1139543211976687761),(1682,1139548160853319905),(1683,1139536611148849264),(1684,9445872502350774812829),(1685,1130531065322324030),(1686,67077793480751),(1688,2292174759029812597039816574795807),(1689,125351037165593),(1690,3726683693039764267029),(1691,1112516666678870180),(1692,74356280539201229489848452),(1693,1121531562514907305),(1694,262463237929012188374643032068),(1696,1153054010859167904),(1697,1324114921604702281),(1698,68915560840513050219675720),(1699,9076626844464211763347),(1700,900804048248143944),(1701,53332421566493),(1702,1121524411662205030),(1703,1044962122512343215),(1704,3557138452),(1705,10773348928149528936452),(1706,32038969473756369778688004),(1707,4161134609),(1708,495452589698260999),(1709,62129319952415),(1711,34156065375092620120088582),(1712,9261387048868261929054),(1714,74357498236005668106084518),(1717,62129319993438),(1719,36876037950913222093062188),(1720,1153060609606852813),(1721,2150158270771006118239079124811820),(1722,9445872513900076630225),(1723,860291444757594268),(1725,508958990064410672),(1726,1819516378978697269),(1727,1085495069049110703),(1728,1139514621721690279),(1729,40133852299281),(1730,62129319895071),(1731,77380587588826834210087126),(1733,8560226109437932413063),(1734,508967235126427693),(1735,139104932995303),(1736,1842034377115516977),(1737,124807321944214),(1739,140754468757692),(1741,30225580726324977457053702),(1743,1116958684124225556),(1744,29139474219027),(1748,262473816140686350512724017158),(1749,32040260759361126771359750),(1750,423386199231766535),(1751,12080111668),(1753,1139547611433074913),(1754,9335160514359990354016),(1755,1080925489058750484),(1757,77380144830941916288123055),(1758,127558718603397),(1759,17614238570640714038949529946905845769),(1761,1040433780048060578),(1763,8188207151),(1765,127008962584740),(1766,1139536614974398628)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2695591,get4 s2695591 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2695591 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3442c188710495 0x6b624a87df0556 0x6b461b843d12c9 0x161441c8423019e) (w 0x12546138b9b0bf2 0x1efc0838a770926 0x21a409340cf820e 0x309c24a8b9b1b7e)) (q (w 0x28542b88c18835b 0x304464d86bf186e 0x1eb4679884b035a 0x124c61380cf103a) (w 0x41c2fc8b9b092a 0xc66508031004e 0xb444558d8104d1 0x33e13a829d05d2))) (q (q (w 0x6f40d08cf70d51 0x14cc2cb859b14d2 0x182430580670c52 0x5d40bf89cb024e) (w 0x247c56b80c901c2 0x9d43b980cf17d6 0x3c07b848d0bb2 0x41c00585f914ee)) (q (w 0x23620d6c031047e 0x250c0d641b38a1e 0xb425e41ad8832 0x289439342af8056) (w 0x29dc00780f71a0a 0x1822175c23f0bf2 0x3c07b80cf1746 0xbac2be862914ee)))) (q (q (q (w 0x41c24685d90bf2 0x81c13a81ad047e 0x10644a1800b0062 0x1f2442d8d04801f) (w 0x6b400782f505ee 0x1c12005c00b0062 0x2ff41b4400f804e 0x6240488bb30622)) (q (w 0x2192018cdcb02da 0xed41a5801d07b2 0x244098835f06d2 0x88c6dd40cf8622) (w 0x8940ca410796ae 0xbfa0d6cc311712 0x3446574207802e 0x18ac3e6863485d7))) (q (q (w 0x8bc080817d0cb6 0x354412781fd045a 0xbbc174824b0242 0x49a0bec2ab01a2) (w 0x3440be836794fa 0x61c013417d8556 0x2a3a018cdcb0062 0xa4e5b384610526)) (q (w 0x10146c583390915 0xfcc07688590dae 0x340a1e9c62116ce 0x1d0c1ecc29908fe) (w 0x1e4221ec7e307c3 0x130c42644cd8016 0x3b44c7841713f6 0x13fe119862104ee))))) (q (q (q (q (w 0x1e543c683d90e6d 0x7a44318d0c8ae3 0x1884437800b0f0e 0x160c27f81e88b07) (w 0x341a266c4cd0ae2 0x99c3a344ff9906 0x1e6c6c287368ae3 0x27e41ef44cd899a)) (q (w 0x1a3433587090d36 0x16242c585390a6e 0xdb402e83628b07 0x1336266879480bb) (w 0x16165a986131085 0x166e683847f0e89 0x16d4330822f0c5d 0x168e32486110332))) (q (q (w 0x31ac32881ad00c9 0x9ec04885150eda 0x2c11f83e10fc6 0x1ea401c843c80cb) (w 0x1d0a01cc00b00ca 0xe440580659b0a 0xe600584cd0e02 0x6b63a68cc30e7d)) (q (w 0x16122dcc0f30df5 0x1846255832519be 0x18ae5b38b1712fd 0x1cfc4ec8b110b09) (w 0x1d1413d88930c56 0x190620c82d105b6 0x2802327c62118a5 0x8400b8a2d0252)))) (q (q (q (w 0x12741f383ef058e 0xe0c39f8cab08c2 0x9ec1df87350c42 0x22fc19c88908253) (w 0x2d9c4bf862b07a6 0x1cd4094851507e6 0x188426684190c9e 0x18842668641077e)) (q (w 0xb1e2a889288253 0xce400d83d31121 0x2d9c4bf862b117e 0xefc310851507e6) (w 0xc7c424836287a7 0x108c28a83f31636 0xa6441f86fd0bca 0x1bbc16d847f07b2))) (q (q (w 0xe426681290e06 0x1a4c4ea881e8253 0x2f521f7cd8507b2 0x3b439e873902c6) (w 0x31ac39a865101ba 0xfbc13d81ad0122 0x342c3d541ad8016 0x57407687250dbe)) (q (w 0x31ac6a2865102b2 0x9ec3b887e50122 0x6b60d688170b36 0x2742315cd850ddd) (w 0xcb46238cc90436 0x28e42b289771832 0x190616c82d50ac6 0x6b4315c62b0e15)))))) (q (q (q (q (q (w 0xe601c84cd0252 0x185419685ad1879 0xb6416a897710ae 0x10a462484228253) (w 0x34c56c41ad89a6 0x67c19685a3188e 0x12ac309897710ae 0x30e20cfc2d905aa)) (q (w 0x15b46308a7f01f6 0x186c53c89371182 0x7ba269c937199a 0x31846aa41ef8016) (w 0x53e212814f0802 0x12ec53483910489 0x16d43848ce302ee 0x53c07d841f0c6e))) (q (q (w 0x183c0d684d9065a 0xb542558a770252 0x2d4c3f4412985b2 0x4a20a7c613033e) (w 0x12ac0a7812989a2 0x2c045ce8b9a829f 0x53e2be814f033f 0x2d9c2308b9b0251)) (q (w 0x4a6255857d029e 0x4820a7ca7709a5 0x90412385b5083a 0xa7c30489f30bca) (w 0xbb41748a67053a 0x53c23d84750956 0x67c2fc81290c42 0x29fc65e41298c42)))) (q (q (q (w 0x53e5a185850c22 0x53c0d6c06f1561 0x22ac517414f864a 0x1ce407b873504ea) (w 0xa4c28a83f3117e 0xb440a7873f0c42 0x27ca0a7c621033e 0xa741508c6302ea)) (q (w 0x11d438882ed05d2 0x2d4c655856d0ad6 0x67c39c88970e7e 0x4a40a784ab0c42) (w 0x133401c81ef04ce 0x15841098d00833f 0x2d9c230861b05da 0x1884094814f033e))) (q (q (w 0xe413384cd03de 0x4a601c82670e8a 0x53e080832d0851 0x1f520cfc40116bd) (w 0x1d2432042419786 0x91612082670e9a 0x14a42c18a671abd 0x30644bb8aa1065a)) (q (w 0x159451c8cc3108e 0x2c122874d0ac6 0x99c3a2824104ce 0x349201cc0390252) (w 0x4a62be8d270aee 0x202a067c50f019d 0x16a43ad424589fe 0x1bba149c5630c2e))))) (q (q (q (q (w 0x33c21e42a188fe 0x133400584190e02 0x1884094432d8072 0x258458884da8253) (w 0xc9413d874d0ac6 0x4e21c8c73f05a2 0xff44df80f704f6 0xd5c0338303081e)) (q (w 0x118424f83c106b6 0xe4439f83251956 0x33c00583ef02c6 0xe419681290832) (w 0x14fc4e84163899a 0x311c330821b0cd6 0x136c02983918332 0x306419283b312c2))) (q (q (w 0xfbe16c82d50ac6 0xcb409481630c55 0x1a720b1c039099a 0x21d40c388590502) (w 0x149c1f7441d8f4a 0xa4e14985630eb6 0x17c067841d016e 0xcb4094841902c6)) (q (w 0x6ca05bc4cd0072 0x341a067cb550b8a 0x61c06786fd0542 0x4a405b870b0dee) (w 0xe42668163065a 0x33e1168d9a816f 0x90413382930e99 0x1acc171882882c7)))) (q (q (q (w 0xa8606786350cbe 0x86c15481f113a1 0x16c42d488470542 0x158c067839109ae) (w 0x354c144865483e3 0x8bc06680bb0496 0x278c68a42898006 0xd8a150c1c1042e)) (q (w 0x1fa41e083110a1e 0xa2415081f1147a 0x146418f832b0836 0x99c258817d12c2) (w 0x5f62b18c191ab2 0x10841508a7703e1 0x7c62b18c190656 0x11ec144c2d90721))) (q (q (w 0x16a42938d6b108e 0x33c0f884db09aa 0x356460c817d01f6 0x9040b1874d0ac6) (w 0x4a425885f904ce 0x2dc266803903de 0x2df45f687a4819f 0x29dc53c839082c7)) (q (w 0xcac21082a10ff6 0xa220bec5631832 0x35ac423847b05aa 0x136c26a85a90a4e) (w 0x30640b1893b02fa 0x1d342b182931ab2 0x17e406782670482 0xe40f781290962))))))) (q (q (q (q (q (q (w 0x2c6a01cc0b7099a 0x27542f287ad058e 0x56439387470532 0x2c40284cd077e) (w 0x1b1a05bc0390e0a 0x3540ac88cb16c6 0x1d1a067c27b0e4e 0x33e06780d593aa)) (q (w 0x2c4028705099a 0xe41a680b71042 0xc64592837a816f 0x105c0b1c5bb0b92) (w 0x2164140892912f2 0xd3405b87ad01da 0xe43828775099a 0x33e0678820816f))) (q (q (w 0x1c1405b87e707a6 0x1064266800b100a 0x169c3a340b78072 0xa042e4825902fb) (w 0x2dc3d680ed10b2 0x2de01c8705099a 0x2c4028129019d 0xe42668705016e)) (q (w 0xa042e4898e819f 0x33c3d6818710b2 0xe42668705016e 0x109c60f8424816f) (w 0x1b5c208804707fa 0x49406480290196 0xe42b840cb8242 0x2c01f4039816e)))) (q (q (q (w 0x2c64080b78072 0x16ec28189b28017 0x284412e40cf8b8a 0x64405b41298c16) (w 0x41a0c8c2bf0dea 0x41e281862107e6 0x7be00d81731355 0x25e420b8ce702c5)) (q (w 0x58e14088591252 0x341437780f71129 0x58c0f8c2750346 0x58e0c880b70072) (w 0xe40b180ed03e1 0x328a0b1c191016e 0x7444ac82750baa 0x2fac14e82c3057a))) (q (q (w 0x7c60c880b70072 0x32409080f71a09 0x2dc01c816303e2 0xa0467341638322) (w 0x33c18986d70df6 0x7c62088417080e 0x2fc445d82550371 0x1f41b584e907c6)) (q (w 0x1bec083833f034a 0x3b407080f30de6 0x2a5a0d2c50303e2 0xc3436b816f1aca) (w 0x16ec2e085c5019e 0x33e2818411082e 0x1c42083c735020d 0x341457d80f70196))))) (q (q (q (q (w 0x32407887b1020e 0xd3428181a5019e 0x133c05b819102c6 0x972065c00b0072) (w 0x23e2067c60b0986 0x339a083c2fb0352 0x90c067810704ee 0x172420384050636)) (q (w 0x216420b85bb0b82 0x32c0f484ad01da 0x3232067c0b70072 0x82c0dc4107831a) (w 0x7440eb89b1108a 0x16f411b823505f6 0x33c5f680b682c7 0x17542e541918196))) (q (q (w 0x2ed40b184c70c0a 0x12b427b8183030e 0x6240c8840d19ee 0x33c05b84f7176a) (w 0x10640f780390196 0xe406580cf09ee 0x302419f8362819f 0x2d541af80e105fe)) (q (w 0x2dc0c6800b161a 0x5b426280310aae 0x33c6e5831109ea 0x2e01c80cb095a) (w 0xaac018c7d70e9d 0x2de005879c8073 0x341a065c61d196d 0x18d433940cf88d6)))) (q (q (q (w 0xf343894163843e 0x1e543c488fd092a 0x60e3c687910832 0x18840058cb70f39) (w 0xde424541898dea 0x2fcc24e85c1145a 0x20c20c8cb6d1b0e 0x69630f88191986)) (q (w 0x62400584190322 0x27f43c941898306 0x60c310800b0f3a 0x2a746da41898312) (w 0x146c0d2800b091a 0x6260c1800b0312 0x36cc28d89fd1569 0x208c408861f153a))) (q (q (w 0x60c246800b0312 0x32dc4fe86fc8313 0x187c54e8db30a36 0x2c0c487ef0fca) (w 0xb5443f41838306 0x64656a86e88313 0x2dc30e8b8f0305 0x6964598d30816f)) (q (w 0x1e343cd88fd11c9 0x1f5c3a641a98832 0x2dc0d4879083a3 0x2d1c0958026816f) (w 0x106430f8b1d06c2 0x1e7405bc0b70306 0x44c42f412b8016 0x6a613a81b68307)))))) (q (q (q (q (q (w 0x75641383d703a9 0x9a20f4c0f31389 0x21c5e741ef996a 0x149c29284d483e3) (w 0x148c584882c8417 0x7543f442358a52 0x148c2948b0883ab 0xa4e2058b228513)) (q (w 0x1d2214cc57313cd 0x1494294861705b6 0xafe16d861a8543 0x234a163c2db17dd) (w 0x188c419432d8236 0x44c1394361901e 0x2bf41d28a568723 0x1124147814287a7))) (q (q (w 0x18242f884050822 0x336a0a1c4a10be2 0x49c125804b00de 0x3dc09143ef8242) (w 0x5c40b985ca881b 0x107e19a842a883b 0x100c50580f50821 0xd0e2438342884b)) (q (w 0x121c5c88c4f176d 0x175c2018a0b1532 0x11263f58616887b 0x370a20fc487083d) (w 0x122e25684ef02de 0xd2212bc5d704ad 0x2b3a1a4c3b5003a 0x74010838505f6)))) (q (q (q (w 0x50a250c3f11846 0x16dc51144cd890a 0x10c4220848889a3 0x45417d4441885a) (w 0xa409044d3822e 0xa8c610451b824a 0x90c20745278562 0x16dc2e08a348a7f)) (q (w 0x15c622583768acb 0x494026804f09b1 0xbfc215457794fe 0x1adc2a4458385fa) (w 0xf4451045498ce2 0x168e27984c88b0b 0x93a2dec0bd0231 0x2d5406485c51996))) (q (q (w 0xc442fe853316fa 0x181600587a68bcb 0x26e2308c623171d 0x1072315c17302de) (w 0xb845f4441d8806 0x74c0e685d104fe 0xe42320c6f30f02 0x6c49e439185a2)) (q (w 0x1cd2327c17302de 0x2c3c2865393b6 0x1d64435825c8cab 0x5c414e82ad0566) (w 0x10e4211466b82da 0xe3c1c5467987fe 0x195632a87688717 0x1592347c39318b1))))) (q (q (q (q (w 0x5c41c8841d0226 0x1ab4241439182de 0x19542e98390883b 0xb6c39a43918eea) (w 0x18ae19d862a8cab 0x265c3aa85150d85 0x92c2d685e50d52 0x7c06480ed0eba)) (q (w 0x1a922f2c01b002a 0x1aa44cb86c30a2a 0x179c33585e516fa 0x7c00d800b0f0a) (w 0x6c35245e5802a 0x22ba349c015003e 0x17941a6869304f6 0x5cc0b684c68bcb))) (q (q (w 0x229c3098cee8d37 0x150c2b6856b155a 0x14cc34d86a916a6 0x21442fe86790726) (w 0xc943bc875f0bce 0x6c00587850cd6 0x1e12356c015003e 0x1a92359c00b1972)) (q (w 0x1ae62bf86c30a12 0x316456e81530e79 0x17fc2118679091e 0x13544b085a90b5e) (w 0xf4c1c687790ebe 0x14cc265830306ae 0x5cc0b6866b0d66 0x6c00587850ee2)))) (q (q (q (w 0x1ae41928015003e 0x14cc265830306ae 0x5cc0b687710d66 0x2c3c2866b064a) (w 0xe442f286b10d5a 0x6c00a801f0c82 0x1c24677448f8de6 0x19e42a1868d114e)) (q (w 0x1de43af85ff0bfa 0x12ac5798b530cd6 0xc94005878507a6 0x19e600587850bce) (w 0x5b40b88281131d 0x109c200862e8d67 0x36a45ac8c3b0cc2 0xb402686b30eba))) (q (q (w 0x80c33c835b06ae 0x12ac5a989d90a3a 0x19ac356848f0962 0x1e142f286b1064a) (w 0x7c3bc875f0016 0x133c2ec801b002a 0xe4632086f30722 0x44c4688b2f0861)) (q (w 0x2bda247c4030bae 0x275439a451d95fa 0x6c3628ba90046 0x1d62011c015003e) (w 0x5b40b88023193a 0x17961d4887e8047 0x8e37983910045 0x5cc0b6850711b1)))))))) (q (q (q (q (q (q (q (w 0x31bc58789608723 0x2b6c12e46418ac6 0x11cc39a466b8eb2 0x296233cc3d7092a) (w 0x3322315c62b077a 0x22e404c82010bda 0x12ac3fd84b70c2a 0x2f2420786a90606)) (q (w 0x100c3af84610e7a 0x18ac36385630742 0x5400f86790eca 0x175c215462b8036) (w 0x1d9419a862b0d53 0x2c36284030cf2 0x18ae00d801f002a 0x17c45e486290f8d))) (q (q (w 0x15f45d2862b070a 0x1b1433c8765091a 0x7c00a87db0016 0x2be426a462b8036) (w 0x1a0c18446ad89ae 0x17ac22886710d67 0x7f410d80330c02 0x1de417482ef150a)) (q (w 0x18ac3c285350cf2 0xcc14e825c8067 0x3240b681710eb2 0x12f616784bc8067) (w 0x12f412382cf1509 0x18ac3c285350066 0x112c56f40338192 0x20e44178377059f)))) (q (q (q (w 0x15741c38b8107fa 0x1da436384cb0a66 0x3343bb8dcb0622 0x5400f81c901a6) (w 0x1d7c0b9816d0036 0x72606487850ef2 0x132c1fec5331971 0xa743c281730622)) (q (w 0x1d640b6817104ba 0x8c01987710392 0x19e43b2857d0192 0x6cc35240338c56) (w 0x19e43b2817302da 0x1dc400d801f002a 0x1b1c663826882e7 0x5400f8d0504ea))) (q (q (w 0x2fba0d9c16f0036 0x6cc5eb875d05a2 0x2b8c62280fb0d8a 0x49c07b804b055e) (w 0x1d7c0b781710242 0xcc0b985350046 0x7c00a862b0f0a 0xce34986790036)) (q (w 0x5ce0bc895d1575 0x23c36741b381a6 0x7c109821d0372 0x5bc0b6801b002a) (w 0xab4159866a8393 0x145c0e442af853a 0xcc33c87650eaa 0xaba019c65505da))))) (q (q (q (q (w 0x7260b6801b02e2 0x3d4253814d15dd 0x318a157c7cb16da 0x195417444bd82da) (w 0x12f42f5c29d0997 0x11d46d644bd8eaa 0x33422c863707fe 0x18ae34b80d301a2)) (q (w 0x195601182670e69 0xc9a335c04d0245 0x48428d8125019a 0xb8450c8bd701ee) (w 0x7340b781710d62 0x1b143bc875f03a6 0x8c25e875d0caa 0x5c600d801f002a))) (q (q (w 0x23c0ad8b710159 0x1c54367875507ea 0xb6c5e889f90426 0xcc3b681cd11e6) (w 0x12f43ae86550d8a 0x5c400d801f002a 0xb6c39e40338e6a 0x5c60198228815b)) (q (w 0x31ca0e6c4610b05 0x22e430d86c70ac2 0x1a9401982fd0602 0x175c01981cc83a7) (w 0x73405681d2839b 0x83c2bd40ad8bae 0x23920e6c4eb09ca 0x1ec439e41d388e6)))) (q (q (q (w 0xbfc207420f8192 0x9c280884e8453 0x68c28f43278b9a 0x109a25ec4ef09ca) (w 0x111c01045018b56 0x111e25683410b96 0x294c26484f1177d 0x12b418d818d020e)) (q (w 0x14f415c85fc8a3f 0x3a436242b98ce2 0x43c362465581b6 0x33431746798216) (w 0x12ac3248af08c5f 0x1ae65cf87ca8d27 0xf3435fc451092d 0xa661a082988d8f))) (q (q (w 0xade06882b7049d 0x1312364c0451199 0x11a421446cf8a9a 0x11402084128dc7) (w 0xef421544138806 0x10b2215c5d309ca 0x28ea379c3bb077a 0x492389c63100d6)) (q (w 0x10ba029c06b00a6 0x1c561bc837d0912 0x1ca660086671149 0x79e0f381e105dd) (w 0x2b823afc4ad0f75 0x56c24f4765880e 0xe261c4830a8ee3 0x2ac13981b10129)))))) (q (q (q (q (q (w 0x7ac4b380190146 0xb242128c5f02be 0x314425385f3029a 0x2bd420886070c1a) (w 0xe741cb83791416 0x100c2eb8acf145a 0x28e2428bcc812b 0x4d2055c4ad0b45)) (q (w 0x30417e415f84fe 0xeac3cf40418082 0x22e441241b1963a 0xb6c65b83610362) (w 0x274a0d8cb1d08fe 0x280a164c16917ba 0x2cec09d84110076 0x1e7a1b0c15914f6))) (q (q (w 0xb242474397963a 0x2e140d888010226 0x17443a883971782 0x6c658e848d196e) (w 0x24ac4c78b39082d 0x5a164c4110b92 0x10421cbcaa3066a 0x1ce21cec45510d6)) (q (w 0x100c1d5c7a713b6 0x17ce18b84168b47 0xfc61f883e91241 0x188c3d98daf18dd) (w 0x181e65b861f0f6e 0x269204ec37d0139 0x181e30387ad065a 0x4aa3bac0e30265)))) (q (q (q (w 0xa0c50587a718d6 0x1de63db86070362 0x168e3bc85a316c1 0x177a3bcc5cf1721) (w 0x346a3dfc11b11a6 0x46c469814710d6 0x265a2d1c5a31412 0x1eac2f385a313fe)) (q (w 0x234c44245a38c0e 0x46c2d187b30c46 0x10442dd87be8b47 0x187c0d883bf025e) (w 0x24823dfc5a30f6e 0xedc6ba8bbb0be2 0x181c35c812f094e 0x168c3db861f0362))) (q (q (w 0x4343ae45a38f7e 0x28e43d646078222 0x1f2e6d7861a8f7f 0x1e1a3e6c61d153d) (w 0x1eb23e7c7a510f2 0x2d243d980cf134a 0x1eb23e8c7b70f9e 0x2afc19387b3019e)) (q (w 0xd342e887d1016e 0x1eca05bc7b70f9e 0x1edc09580cf140a 0x9a193c7cf069a) (w 0x1edc19387ad065a 0x2de05b827d016e 0x1ce2193c5131851 0x1ecc45c832d88e6))))) (q (q (q (q (w 0x1edc05b87a7064e 0x27843d640b79b5e 0x4407a40b7816e 0x1fee56484108fa3) (w 0x2b2205bc0b70f0d 0x25435c82af01be 0x25658a861f1416 0x168c3db834d064e)) (q (w 0x1f3c25880b70f52 0x2e7468343278f0e 0x36cc28987b316da 0x1e1c19387a7153a) (w 0x187c3e7834d0962 0xc9e05b87a90f6e 0x1b4c258c21d1399 0x11840a1849d07e2))) (q (q (w 0x1e9c60987b31a0e 0x1ea43db861f0f9e 0x1e1e19387ab016e 0x1eac3c384cd0879) (w 0x1edc30f8759064e 0xc9e05b87a90b46 0x1e9c6c789110129 0x187c19387ad004e)) (q (w 0xd3405b87a90b46 0x17ea05bc7b70f9e 0xae615c853d08b2 0x107435382df05ba) (w 0xc9e2f383770cf6 0x29a221ec3431241 0x168e29c89d103b6 0x1efa33dc3450ea5)))) (q (q (q (w 0x161a353c31f0676 0x110c2e5478787ae 0x30605e80c1085e 0x10c214cc5d30531) (w 0x1d7407a83450c0e 0x293c43f46078ba6 0x1edc2d3860a8f4f 0x1ce21cec493073a)) (q (w 0x18c23dfc461119e 0x1aa23e7c06f00d6 0x158c39546a98806 0x207e2eb84308e57) (w 0x12dc25d857f169d 0x309c1d3840f0606 0x1eac3d08403092a 0x182225bc7b70c0a))) (q (q (w 0xafa414c60b0b1e 0x324c26642bf88e6 0x2dc3da86050f52 0x2f24302483f8bf2) (w 0x21062fc80b70f6a 0x2dc3da86a90c09 0x181435384610bf2 0x2dc3da88410f56)) (q (w 0x1aa63e586a78bf2 0x18143548bb113ed 0x17e405b87b50afa 0x9410d817a8f97) (w 0x5c416d88f3034a 0x1f2c08a81170e72 0x1aa42b486a714f2 0x1eac30287af0f42))))))) (q (q (q (q (q (q (w 0x17e405b87b51082 0x1a9e0438b2c82f7 0x2dc3da8ba50c09 0xde45ef46a98bf2) (w 0xe5c64b88b68f97 0x1d642018ba5081e 0x2dc3da8605067a 0x1ed4302888f0bf2)) (q (w 0x1ed219ec5f9016e 0x12ac2fc80b7096e 0x215c21b87ab0f5a 0xcd418f848d0912) (w 0x21043d5833b0f5a 0x2dc3da860508c2 0x1aa41cb43358bf2 0x5ec3ac8335107e))) (q (q (w 0x17e405b87b50c0a 0x1aa421e4335867a 0x1ea40bd8c93107e 0x17e405b87b50c0a) (w 0x10de4928618867b 0x1d7424a83c118d9 0x175c4b68441022e 0xcf424683350c0a)) (q (w 0xcb42fc80b70f6a 0x31b43ae432d867a 0xf9419a896d1556 0xcb4302817b0f66) (w 0x100c2fc80b70f6a 0x17e405b87b50c0a 0xa66278829882f7 0x2952196c9750c31)))) (q (q (q (w 0x147425d81e50c96 0xe1c3d684ab14da 0x21ac181831d0c0e 0x103c5b08ba901ba) (w 0x1e943d084030822 0x15f430287ab02f6 0xcd62fc80b70f6a 0x24842a885a70c19)) (q (w 0x1ea464984cd0e72 0x2dc3da8605066a 0xcca19ac57d0bf2 0xcce1ab835d009e) (w 0x41219ec34516f1 0x28543d3443d8c62 0xbb417481dd0132 0x1ebc1e1847305b6))) (q (q (w 0x24242398c270f42 0x8ec08a826e8883 0x100c55544898bae 0x119c43f44b78f4a) (w 0x192e4b983348a3b 0x15f46498b1f0669 0x152c39c85f1073a 0x100c32583351242)) (q (w 0x1efc3db433588c2 0x100c2eb8b87066a 0x356a19ac8d10226 0x1eb416d872b1536) (w 0x104406e86070e72 0xcd43d98ba91416 0xc7219ac1130806 0x3bc687439d8f96))))) (q (q (q (q (w 0x5a405e82fc8a97 0x32b20b4c779172a 0x18644c882050bde 0x175c38a45ef8bce) (w 0x110439c46078806 0x246c10b85468883 0xb6c3eb883d086e 0x1ad43d587af11e6)) (q (w 0x49c035806f0c6e 0x2c462d873908c2 0xc0c02180f50032 0xde406487590f42) (w 0x1bdc1a68147070e 0x14fc4478335081e 0x1e941be840306f2 0x15943054043974a))) (q (q (w 0x1ce416d87d7053a 0x127a21bcacf0736 0x1b4c1f8815b0f7e 0x10dc3db80c91b06) (w 0x152c25b837d0c0e 0x1bdc44780430e32 0x48437b4043866a 0x10c07b80c9066a)) (q (w 0x110425b4043911e 0x1f421bec88f0a96 0x32452e43f18032 0x10de19a86f7111e) (w 0x5ec3d2806f0879 0x2b1c39c87b701f2 0x49c025843708c2 0x1e841be87190242)))) (q (q (q (w 0x32419a86f70f5e 0x121c490417b911e 0x5ec3d48437090a 0x23ec21640438086) (w 0xbb20bdc12101ee 0xc6c4ab433583ba 0xbbc16b8cac86fb 0x223a21bca8b05da)) (q (w 0x10f62018b6102d2 0x11221e1c3c31609 0x8442bd44418ac6 0xc4c2698bb08893) (w 0x4c071809c896f 0xf5404b401382b2 0x30e204bc0a9014e 0x2762558a670aee))) (q (q (w 0xf4a053c0d30c5d 0x7ac10440a98746 0x8260da81eb8516 0xc2201ec03d073d) (w 0x3f469e428b805a 0x3f4318439f81f2 0xb4c31a43a381f2 0x56c57343d385ae)) (q (w 0x117c1b8845a8a8f 0x116e00587dc86e3 0xcfe2ea833f139d 0x8cc12c82650c79) (w 0x846108827288bf 0x59e2ea81a702ce 0x45401089e5068d 0x139c13983bb12fa)))))) (q (q (q (q (q (w 0xa542fa80190f76 0x12b411984070b96 0x117a2a5c1cf0baa 0xa5c148854b01c2) (w 0x12b42ea84070b96 0x38412e42918466 0x75c0c584c703ea 0x7c11984ad034e)) (q (w 0x153c22442978522 0x9bc0eb8255098e 0x8cc05e816704e6 0x1eec1dd8291003e) (w 0x1754256829709ce 0x131c0fa825c88bf 0x3145e941f58316 0x117c0fa81d702ce))) (q (q (w 0x7c14882970f76 0x31611984ad0032 0xcc3bf83910c9d 0x90c367801c83eb) (w 0x9cc14a85cb080a 0x8cc271834700c2 0x12b46bf8b3f03ae 0xa462b985d503ea)) (q (w 0x6ac14ac18d0d49 0x13244a282fa852f 0x117c601829688bf 0x31414884eb0356) (w 0xa462ea81f5095a 0x6ac17e818d08bd 0x31425684e709ca 0x1b0a14bc5d503ea)))) (q (q (q (w 0x117c0c684c982e2 0x1840b3897c89c7 0x12b427181ab0f76 0x17540fa80c50466) (w 0x16441b14167852e 0xc5418882fd098a 0xa5c0b38291067e 0x31425685d503ea)) (q (w 0x117c0c3829482cf 0x1a920fac4ad018a 0x1a6c27385930352 0x5b40b780330efe) (w 0x12b406281f5002a 0xd144e740c58baa 0x59c06281a98baa 0xcc3bf40c5895a))) (q (q (w 0x59e204890a8067 0x31a413b8d471a71 0x13dc3cd41f58466 0x1f3a148c0c509e2) (w 0x3fc48b84270802 0xc7c677866d0e6e 0x7d437a87970f12 0x321214ac00b0f3e)) (q (w 0x17f403584010742 0x109c28d83470bfe 0x3dc0308501024a 0xb4417182731912) (w 0x1bd4005879f052a 0x85c3c4879d0f1a 0x13d411984ad0436 0x137418f84f709e6))))) (q (q (q (q (w 0x13c401984df03ea 0x86e14885d5018a 0x18421388891419 0x13c4019831f01ee) (w 0x22641394291818a 0x31426f82330522 0x13dc3c7821b0baa 0xc5c20a421b818a)) (q (w 0xbf408a8c07088e 0xd14201888906fa 0xcc11985d50436 0x25b410dc0c509e2) (w 0x2b605686c28523 0x13bc5eb83bd0891 0x175408b81ab086a 0xa5e079837c852b))) (q (q (w 0xa5414b82910159 0x13c411984ad0806 0x842056c21b018a 0x17540eb848b034e) (w 0x31427880330466 0x276c39b42118436 0x17dc1c0857a8523 0xa5e4ed874e852b)) (q (w 0xcfe2028243082d 0x27ac40082670e1d 0x15e419f437d85b6 0xcc2ea848b03ae) (w 0x104410d80c509e2 0x62e0c58558867f 0x1bba0e7c1cf0af5 0x9546e6812106fa)))) (q (q (q (w 0x8440eb80f7138e 0x6ac2778561039e 0x32407980ed06f6 0xcc11985d50be6) (w 0x2b410d80c509e2 0xc5c0c5837912f2 0x27ac3cf418b895a 0x846005878e839f)) (q (w 0xb6c39b41cf839e 0x13dc2b0879d039e 0x2b410d84ad09de 0x17540d580c509e6) (w 0x73e08789bc815b 0x9742ab82bd067d 0x3cc0c681070a3e 0x12b40c580ad0992))) (q (q (w 0x25e406284f10466 0xebc21c88ea815b 0x186430b81ff0b02 0xe4c2fc8a4305ce) (w 0xab442885e71612 0x374075837e818b 0x62e11c88a0820f 0x24c01b8c250df1)) (q (w 0xd8c1b483f70b2a 0x3842dc409389f6 0xc341f6836c831b 0x7f41c6887e8437) (w 0x299417782e90c02 0xe4c474425594c6 0x179c42885fd1a22 0xebc2f385ff0872))))))))) (q (q (q (q (q (q (q (q (w 0x1dea12ec9eb107a 0x309c24984950896 0xb9c0f085fc867f 0xc1c1ab437b8562) (w 0x1a341d983a70a8a 0xe343c143078a4a 0x18c21bec38b1376 0x21fc18383a71982)) (q (w 0x10a421183ff0802 0x19b461086b71322 0x2642183c66f0ce2 0xca1bfc83d040a) (w 0x44c33c438b8722 0x1060b680408723 0x2e7a0c6c0ed0319 0x187c25f44018c3e))) (q (q (w 0x109e30f86b88813 0x1522223c3e90941 0xd04215445f8a46 0x122e29286c08857) (w 0x27d2250c3210dc5 0x3346d044bf9736 0x12f62ea84bc89bb 0x69226fca770bdd)) (q (w 0x292412a41a594be 0x138e00b84c884ab 0x1a8c1bb85e70571 0x71c16642b98cd2) (w 0xbf417f8256859b 0x17a421c85fe84af 0x10e60ed84b885fb 0x43608681110e39)))) (q (q (q (w 0x2a62275c6210c19 0x348c15744f193d2 0xedc2e885db09e2 0x232c07380ef0a8e) (w 0x111a157c15b0c3e 0x13c60ad84a71326 0x23cc1098a13024d 0x32cc223809b0e8e)) (q (w 0x100c20880c902b6 0x2c3fb8ba90e0a 0xfd40bd87e68137 0x26c242849f0782) (w 0x2ea418180c90e0a 0x1fdc2018acf0822 0x127a04dc15b0016 0x208c04d83e9090e))) (q (q (w 0x26e0ad84f10c3e 0x225c69182af0d71 0x1fdc00588230c3e 0x182204dc15b0136) (w 0xedc65985f102fa 0x1fdc00588230c3e 0x109c0a6840882b7 0x32cc1f183e716da)) (q (w 0x2eec0ad84990286 0x1fdc00588230c3e 0x5343688d1e82b7 0x187c0ad84a70e8e) (w 0x56e3fb800b1046 0x1f340958d4d0bb5 0x109c20085bb0afa 0x208c30f815b0822))))) (q (q (q (q (w 0x2b3a0adc7f70016 0x1d1c2d3815b158a 0x1c1407b814a82f7 0x1f9c1a48159085a) (w 0x121c1a183b7093a 0x1b84266817b1966 0x20820a5c15b0136 0x1b840a586210e96)) (q (w 0x264204dc7470136 0x2d120a5c3a7074a 0x2c3cf415b87ba 0x80410284da82f7) (w 0xd6c1c4835882fb 0x20044cf8d068403 0x1fc2102cbc1104a 0x26dc419820510f2))) (q (q (w 0x11846ad42058f3e 0x282c2088169055f 0x20cc3c284030ea2 0x8145e08825136e) (w 0x8163cf827d0f3e 0x1dd20d8c27f0361 0x3fc3a84343810e 0xe263d887508693)) (q (w 0x2d521d3c2791309 0x99c3a843e7880a 0x21e0438b7287eb 0x100641280cf0fe1) (w 0x1934216c10b1931 0x12665f38750888f 0x24ac14782cd03ad 0x101c11b863d110e)))) (q (q (q (w 0x255444986bc859b 0x1e1416682330c9a 0x4d2140c281088e 0x1d435e42cd885a) (w 0x46c619407580fe 0xd84140879e888f 0x203c22380ed0f0a 0x4ec4c582cc8503)) (q (w 0x21a166c44701da 0x3b409b8b7f120a 0x1252043c11b1866 0x25e403a8a611886) (w 0x46c0438c33026e 0x263a03ac28101da 0x4b421682330d92 0x230a03ac2cd00ea))) (q (q (w 0x172409440878466 0xb14208886d0b82 0x285c35f412981e2 0x14c4234846306ee) (w 0x150c0f18cb8825b 0xa06235837e83c7 0x2dc3da80430c09 0x10c1d540b78f6e)) (q (w 0xd3c2114043816e 0xb161908a86816f 0x2ba2166c319082d 0x18ea18cc5cd13be) (w 0x79c65c434f8cfe 0xd042438c0c86c3 0x10b64ce82688757 0x125a223c3d710c1)))))) (q (q (q (q (q (w 0x1154159825584aa 0x12441c685fa88c7 0x3fc214438d88a2 0x12540ee88088923) (w 0x293c50a8099184e 0xb6c17687d7057e 0x127e1c7891c857f 0xcb2266c0e11529)) (q (w 0x9dc4ee432d8bda 0x12dc1b442778b76 0x13c619e84c889b7 0xcf228fc98d12c9) (w 0x37c26441118222 0xa9c525453181de 0x4cc03d84c88a87 0xce41b1407b8686))) (q (q (w 0xd0e00588328267 0xd8e031805b06c9 0x151608b81150991 0x151e02d805904d1) (w 0x4544b680a3072d 0x12145b343978bae 0xe16201841f070a 0xad465c81e5049d)) (q (w 0x101c08c89dc83cb 0x1d438742b58b76 0x107e00587f680eb 0x48a2a4c00b0fe5) (w 0x2c3fa454b8212 0x15662288cbe8aaf 0x333a2b2c6271221 0x30b43cf457381a6)))) (q (q (q (w 0x164616387408af3 0x17da2c9c2c70ddd 0x1ccc21784438886 0x134c544823b0816) (w 0x72c3e9878f0352 0x131c5fd816d008a 0x30b4488858f098a 0x158405685cd0af2)) (q (w 0x5b627984ad0df2 0x15e627984ad1b79 0x33432f458f8992 0x256c2c745958496) (w 0x15922c7c4ad0b9a 0x2fea0b6c48d02da 0x30b43c7455d8aba 0x256c6de84c88acb))) (q (q (w 0x15ec0e38bfb0c06 0x27bc0d484030856 0x12b427980ad185a 0x9c2b2442b8b9a) (w 0x2f8421580ad02da 0x5b427984ad0df2 0x1cca0b6c16d1b1e 0x6a4544823b0816)) (q (w 0x63a215c4f3095a 0x2d2c05581f30826 0xc6c2a24565815a 0x28c313431b8aca) (w 0x2694130824302ce 0x139c18d85651222 0x13cc2e684e50682 0x25f42684167895a))))) (q (q (q (q (w 0x131c5fd842b038e 0x134605684f3095a 0x15740e681c712f9 0x13441cd87910c3e) (w 0xc6c0b389110de6 0x13cc25685cd0aca 0x163a0b3c16d015a 0x72c4be829512d2)) (q (w 0x187c2ae81c7838e 0x244405684f3095a 0x1fcc0138626839b 0x7361cd81cc852b) (w 0x187c0e681c717f5 0x2f8448884ad052a 0x2c220e3c0ad09e6 0x15e40c741cd8b5a))) (q (q (w 0x2ac0568b4b03e6 0x9c30f87f28157 0x72c2fb858e831f 0xd1c1bc83810aba) (w 0xc4427980ad095a 0x276c37741f38156 0x13940d581f2852b 0x63c05581c709ce)) (q (w 0x12b42e68be11222 0x203a055c0ad09e6 0x59c055418f840a 0x276c3a140ab82da) (w 0x2b920d5c7f302cf 0x11421584d30886 0x72c2a784c5098e 0x312a022c4ad09e6)))) (q (q (q (w 0x75c2a682390c66 0x173414c804517f6 0x12b42798d7f015a 0x6ac308876d1b1e) (w 0x2ac6c7818f0c22 0xd3a022cc2d02da 0xddc09080d3019a 0x2b2c50c40ab8942)) (q (w 0x2da4465817082db 0x104406e8256838f 0x3ac4ab41cb8806 0x100c19e81cb17b6) (w 0x7ce07682c88397 0x248c12bc6c91679 0x1bfa14cc23304f2 0xa640c689c3052a))) (q (q (w 0x9e42e685e103e6 0x10a0f9c9e1008a 0x19c20f9c1f31976 0x276c3a242998562) (w 0x72c18dc7f50593 0xce022827f0066 0x11401981130635 0xce02281f30e06)) (q (w 0x72e15681cd0495 0xb1c39b41cd8a6a 0x95a18dc9e103e7 0x8cc13c8c0501e2) (w 0x2784022831b0086 0x259c4b58abc84af 0x104c15a433d82ca 0x5c407989230822))))))) (q (q (q (q (q (q (w 0x46c2fc8979067a 0xcc4f0804504f2 0xc6c021403384ae 0x28fc04a40338066) (w 0x1e3c30f862d1716 0xcc1028b8b0256 0x1d32019c9e1008a 0xcc3cd425793b6)) (q (w 0x4ac18c403393c2 0x95c41942b5930a 0xc6e2a284f08633 0x268219ec8cb16c2) (w 0xd1e2a2831b0476 0xc121a7c9e10f35 0x33408f42c5858a 0x6cc1eb82c501f6))) (q (q (w 0xb16160844b0a6a 0x4743e784a10d21 0x19940964305819a 0xc1429a81b30242) (w 0xb045ae844b058a 0x1e343c780af0f3e 0x1e5c3c487930dea 0x9fc1a789e1008a)) (q (w 0x71a0d9c2790086 0x1e241a68c45008e 0x334068871711ae 0x4b2162c2ad01a6) (w 0x73406982c5011a 0x1bd43c780af0f3e 0x1143cb87890f26 0x10c13f834f13c2)))) (q (q (q (w 0xcda046c1b304f2 0x4b2057c4950782 0x100c19e412d8c76 0x10c4f0855a8367) (w 0x23604681b304f2 0xd1a0e6c6271101 0x23420189f116c2 0xc163eb8740858b)) (q (w 0x2cec085807f02e1 0x39c0ab815f0276 0xb1415a878e80ff 0xcc4f08045011a) (w 0xce4f080330f22 0x63c0d5827d1571 0x2e5c0198791157e 0x23601984f90b9a))) (q (q (w 0x2fba0afc2ad1b55 0x34c06686370e12 0x57e4a9867f02be 0x1cfa0b8cb8f0065) (w 0x10a0d5c043058e 0x13e44f8827903e6 0x7ce4f0878f0066 0x7cc4008ca70f3d)) (q (w 0xcc0b8861d09f2 0x18744f0879e83e7 0x1e4a15ac03302e2 0x1e242f3879702be) (w 0x7cc15a804513c2 0x13e45f086ee82bf 0x57c15a82c70066 0x57c4f0878c82bf))))) (q (q (q (q (w 0xad646f804282bf 0xcc27c85cd02be 0x2c2a162c3a702bf 0x2340f9803309f2) (w 0xcc27c8c86866f 0x75a19ec08d03e6 0xb2c04f829b03ee 0x31a04fc0df017e)) (q (w 0x1664010809f088a 0x101c1f283f70b3a 0x7cc23580ae813f 0x19c528815f011a) (w 0xbec6b0809f06d6 0x24c189830d0326 0x544131826504c2 0xcdc19e816f034e))) (q (q (w 0xb140b8861d008a 0x13e42f0827d17c2 0x11ac2e6815f0066 0x1c3a022c1f3011a) (w 0x2f84022808d8b26 0x187427c82c50086 0x129a019c03302e2 0x301c021404596da)) (q (w 0x27e07680428127 0xfac1f18c09040d 0x2fe00b8bb8815f 0x1a72063cce50f3d) (w 0x37e51b80f30d92 0x86010801d09c5 0x1b9a076c5ed0839 0x3c4021415197fe)))) (q (q (q (w 0x2fe00e80be81e3 0x820afc56f0c35 0x19a41aa402187d6 0x15c0fd8c4682df) (w 0x64e4da87e682e3 0x1f1a0d3c27d1639 0x5920f9cb5510ca 0x25e43b986b1198e)) (q (w 0x26dc3f680330fce 0x6ac13e8b1d040a 0x21e413e8b1d040a 0x50e30f81428357) (w 0x2ba0fbc2ad10a1 0xf9c5aa836d080e 0x5dc53442078622 0x39c43642618a72))) (q (q (w 0x996507804284c7 0xa6e03780d30245 0xafa162c4fb1779 0xd8438442bf88e6) (w 0xc4e0778c2a8597 0x10a19bc3a1065d 0xab4078433d9466 0x3372063c5f9018e)) (q (w 0x2aa21a3c4a51a82 0x115446e434f88d2 0x31c6864355855a 0x24cc02140c78f3e) (w 0xde629d860086c3 0x10a1c0c0c7111d 0x130459e4237846e 0x105c06f869d0bc2)))))) (q (q (q (q (q (w 0xe6e20885c90b76 0x7f46a88d730495 0x124a1d0c2e905de 0x9e41cd43a78896) (w 0x3134214439b8086 0x1cdc163839a87cf 0xc94498835a8737 0x1e7c063839a87d7)) (q (w 0xe6e2a884ea818f 0xdf42148b2b19a9 0x15a4526858a87ef 0x8b452285948827) (w 0x10762f388e3054e 0x33405d894b027d 0x11fc23a841b045e 0x19bc25f86310cb2))) (q (q (w 0xd4c209841d0cda 0x1ac2f388e307ee 0xbb205dc3b316ea 0x2c416413f9af6) (w 0x106e0688d5087ef 0xbbc58481db19c1 0xd72215c2a903ce 0x10a221c49f079e)) (q (w 0x96c021417f82fe 0x9c6138804284b7 0x10a12cc2590085 0x97c021427984f2) (w 0x3d611f80f484bf 0x10a06dc0db0085 0x3a402140e181c2 0x94e129804281d3)))) (q (q (q (w 0x10a079c0f30085 0x9d40214185830a 0x8ce119804284eb 0x10a15ec2bd0085) (w 0x8fc1424187830e 0x65611f8194850b 0x10a161c2c30085 0x247c021444590b2)) (q (w 0x131e4958042897f 0x10a268c9550085 0x277402144e391f2 0x13c64e4804289cb) (w 0x10a279ca310085 0x25e402144f98c9a 0x10ce219804289f7 0x10a29ccb4d0085))) (q (q (w 0x59402142bb8576 0x153e576804282cb 0x10a2a8cbaf0085 0x8fc5bd455b978e) (w 0x159648080428abb 0x10a2b4c8890085 0x394021456f9396 0x15e6682804281cb)) (q (w 0x10a2bdcc570085 0x33dc021458f9a12 0xc5618a80428b27 0x35da2cac23f127d) (w 0x8fc01f459d847e 0x3e11f800e807f 0x10a2dccb570085 0x8fc01345cb8c5a))))) (q (q (q (q (w 0x173611f8ac8804f 0x10a212c23f0849 0x1d9402145ef934e 0x17d644380428be7) (w 0x2522fbc23f0ff5 0x2b40214095847e 0xf611f803c815b 0xfc20c6c18d0085)) (q (w 0x7d4021423f847e 0x7a60f4804283eb 0x10a043c0870085 0x4a402143f18d3a) (w 0x17ee64f80428253 0x10a03ac0750085 0x9dc02146018caa 0x1336266804284ef))) (q (q (w 0xc9a021c0df0085 0x8206fc4790902 0xa8c14c402187c6 0x5de0bb8bf48533) (w 0x3472193c45106f1 0x2e941cb437996d2 0x7242c14397803e 0xb6c41e87d708c2)) (q (w 0x2b3c1c282fa87c7 0x13241f186bd0c42 0x2aac2eb8a0b0e7a 0xe165d283970806) (w 0x10e21cbc5e718f9 0x2e8456743e383c2 0x10e61c284eb1416 0x90a275c00b0ea1)))) (q (q (q (w 0x100c5678b870146 0x153428384c48487 0x2a0443f430f861e 0x153647b86da898b) (w 0x31bc2c1c2db0e81 0x187c31188010ffa 0x1ffc01987f7196e 0x181659a87408c07)) (q (w 0x174414183b10fc1 0x1dac3ff43b18ffe 0x181c16087fc8c0f 0xb063ff8c2d0fea) (w 0x1154390807f0a99 0x1fcc30387fd0582 0x30b43fa82830c06 0xec2160c7ff0762))) (q (q (w 0xcc3fb856307b6 0xb044008abf0ffa 0x27543a043b18ffe 0x1fc2a6c72107b7) (w 0x2afc3fe83b10db6 0x1ffc14182c11002 0x18041c8888280ff 0x1392074c23301d2)) (q (w 0x1fc07484f90722 0x1e3c3ff82830ba2 0x3a6464872080ff 0xc12160c23304b1) (w 0x27c16083b1853a 0xe601c872e8583 0xd9419c810716f9 0xc445d9838b0d4e)))))))) (q (q (q (q (q (q (q (w 0xd8c2dd81f4820f 0x13d420181070696 0x1a9c188836506da 0xba20facbb30716) (w 0x18413982d10ec2 0xf453d85550696 0x2fc1a5836303ea 0xdb41b284f5020e)) (q (w 0x17242dd83110262 0x1a9c20184050b8a 0x5a01ecbb30716 0x56c3a84017876a) (w 0x200441986eb101e 0x1e441aa8716820f 0x2df453d80c90f3e 0xe2c01e80af0622))) (q (q (w 0x2fa057cbb3080a 0x21741b48399076a 0x10142e283110a1e 0xf45d9838b0d4e) (w 0x157448180168263 0x1e7200bc5c506d2 0x2bc00b850b0422 0xf435384030622)) (q (w 0x4c45d984050716 0xf644e82c0802f 0x5e5aa80170aa1 0x17142038dbd01e9) (w 0x5c188840f082e 0x2eac00e40af8a0e 0x157417f830f00fa 0x1e6446585c5080a)))) (q (q (q (w 0x141c188838b081e 0xf9409940af815e 0xe2c114401d803a 0x4c618880af0be6) (w 0x7600e83ed00b9 0x17618a85c50865 0x174188801d0261 0xc441af8507015e)) (q (w 0x101c20280be803b 0x2be1c684de80bb 0x9ba05fc2bf0e81 0x16403e805b050a) (w 0x103c0e385bb0b92 0x5c00e88310622 0x740788416803b 0x19c4a8401d8622))) (q (q (w 0x5c386801d0e5e 0x105c01b8a2a803b 0x742f940598622 0x33fa00ec31100b2) (w 0x22d4207405988d6 0x186188806100c6 0xe2c0308569082d 0x143c3ce40618622)) (q (w 0x74188806106d2 0x7413a879c803b 0x53c28d812c803b 0x18e16582e880c3) (w 0x2ea438b89d50ab5 0x3dc548412d8e6e 0x4ce09686f50263 0x3e433b415b94b6))))) (q (q (q (q (w 0x1f5c0908a4f03ba 0xd64038806b11e6 0x1cdc04c857d035a 0x6b418f881e835b) (w 0x14fc20787930606 0x121c242888f0192 0x100c099815b08c2 0xe143c6812d0dea)) (q (w 0x3bc5b287168267 0x25bc29c86a501ee 0x56e2eb875312da 0xc4c0d6c9d50e2d) (w 0x147c3ca83450ad2 0x1bd43aa815b063e 0x4ce099879b025a 0x1bd4099846114b9))) (q (q (w 0x104439b80c9025a 0xa440bd412d8806 0x23aa096c12d0f1e 0xb7424883210572) (w 0x257c60d847f05be 0x18ea099c9ad183a 0x2a0c262415b809e 0xbbc228844b03c2)) (q (w 0xab44288b091a26 0x11941d3417b8bce 0x7d62d88d3483c3 0x125c23183a5158d) (w 0x84622a85ff0bd2 0x1e443c48797057d 0x14e2096c737025a 0x1e6a0d6c313035a)))) (q (q (q (w 0x6b444742739ab6 0x1f3413941ad8e6e 0x118439b80330f2a 0x1e742e781ad1726) (w 0x1e52142c403025a 0x2e4c230803304e6 0x1e7420185cf035a 0x3312139c737025a)) (q (w 0x2e4c008848d0f96 0x141420185cf035a 0xa14096879d1852 0x53421242c184e6) (w 0x10e41a38253025e 0xe0c20882c10f22 0x100c139861d185e 0x6b400c812d0f3a))) (q (q (w 0x2a7a00cc381050a 0xfa41f5412f8ba2 0x2eec0108cdd0f1a 0x187c0a1849d0782) (w 0x4b43ce80330f2a 0x1e7a0a1c0190f1e 0x1e3c0a181ad93b6 0xfaa0a1c7370032)) (q (w 0x12743c683c107f2 0x1e540a1862316ce 0x1e7400c878f0066 0x28fc0d64143825a) (w 0x643c781430dea 0x50e39b812d0f3a 0x1f342ed85050255 0x2862139c61d035b)))))) (q (q (q (q (q (w 0xb4441c83610d1a 0x259430d80f70b56 0x124c229844d0a32 0x1744139879b0ac6) (w 0xcc3ca87890f2e 0x1e7406380190f1e 0x1e4400c88fd025a 0x2cd439b42738286)) (q (w 0x4b43ce80330f2a 0x1e6a142c1430f22 0x643c78285035a 0x6b6096879d018e) (w 0x85c4c3829f188d 0x1cdc13088f30fae 0x11c3cb87930252 0x1e6c067878d038e))) (q (q (w 0x1e542e881ad0c3a 0x1c5c00c878f0066 0x50c3c880c704e6 0x103a094c12d0f3a) (w 0x142c18882b50aba 0x33c3c68b690252 0x17440d6861d0f36 0x1e4406382730e2e)) (q (w 0x1e7401987950286 0x31e00c878f025a 0xcc3ca8d5b0e6d 0x31c230812d0f3a) (w 0x4a607f8842818f 0x31c3cd861d04a1 0x1f320a1c12d0f3a 0x1e6c0a1812b0ba2)))) (q (q (q (w 0x1e7400c878f018e 0xa443c740c7825a 0x66063879f0032 0x40a02bc057188d) (w 0x302c3f540c7853e 0xba2096c5630826 0x7ec3f54143866a 0x2b143ab41ad949a)) (q (w 0x9da0e3caaf0c12 0x111436484170f16 0x1aca128c5fb013e 0x12e401685370c76) (w 0x824135402d8976 0x14ac16c8c208413 0x158c63789b50cfa 0x1c3a130c5e7122a))) (q (q (w 0x11ec1d64273852a 0x1c220a5c14b0ad6 0x2c139427792a6 0xa1419e86fe850b) (w 0xba415982ad0dda 0x164c00c429185a2 0xad656e86ec852b 0xb0619f83c30a39)) (q (w 0xd741ab802902b5 0xb2e02a8a2882b7 0xd8216ecabf0031 0x1ff216fc1650b7a) (w 0xc3e01987f70c0a 0xc4e084800300e5 0x1fca187c2dd061d 0x69e00c830f034e))))) (q (q (q (q (w 0xc3e31083b110f9 0x1d040ac89d50e41 0xc563b483bf04a2 0x18c14c8a4d1525) (w 0x20540f0868d06ee 0x6fc00c40638bce 0x61e0c38018837f 0x620a8c92d02a1)) (q (w 0x1e400c41e19a76 0x73e11981ce80f3 0x62190c0330e8d 0x6ec00c41ab8356) (w 0xcd624887428377 0x122a143c2871541 0x7f4002433f875e 0xbbc02582e90836))) (q (q (w 0x34415581270242 0x138c0cd8208868f 0x8cc27c8265006e 0x29b201bc18504ea) (w 0x62104c541093e 0x15142bc434b84ea 0xd562eb8019006e 0x9c40cb82d10881)) (q (w 0x1cd401b8545010e 0x1d1c00c85d70afa 0xd2c2be873506aa 0x250c67f42718ea2) (w 0x9e458e87470e86 0x1d04005874f0066 0x1d02138c75104e2 0x8f40eb435595a2)))) (q (q (q (w 0x12fc2c9817f095e 0x102c278857909c6 0x1d9c01b873d022a 0x1d042eb801904ea) (w 0x1d3416e874f0016 0x8cc3a8873504e2 0x2ee03780ba806f 0x8f629981c91971)) (q (w 0x2e6435e82fb0d36 0x9c654483010992 0x9c413ac5090031 0x72426542718992) (w 0x17ac0e342dd85f6 0x9c416e87850c42 0x9c617d84c9070a 0x2c0958abf0f01))) (q (q (w 0x123409987348257 0xe1c178869f0046 0xc5c358812b0d7a 0xbec13886c5061a) (w 0x9d4264412b8992 0x9c432986c48267 0x4bc3c042dd85f6 0xb743c286210016)) (q (w 0x9c436284c9063a 0x1af2095c2fb0256 0x14145cc869b047a 0xbec54483010992) (w 0xff434d412f8256 0x2c35e81c90266 0x4bc3c0413385f6 0xbec13886c50266))))))) (q (q (q (q (w 0xe4c24b412b8256 0x4ce2eb8bca825f 0xbc434f82bf0e69 0x4ae095871d05f6) (w 0x145400c41c9959e 0xaac4ea83ee847b 0x861f9802084e3 0x33620e7c89d039d)) (q (w 0xcc25e42dd8a46 0x30606180c085e3 0x81a061c52511d5 0x7fc0d642078716) (w 0xbee2f38d12835b 0x2520a5c32b0295 0x12ac2bb4095870a 0xa0e14180188603))) (q (q (w 0x144c00c430d8bc6 0x8961128018862f 0x620c0c1810031 0x143400c417f82fe) (w 0xd5e28b80188657 0x621afc4f70031 0x13f400c43618a1e 0xd96281801886c7)) (q (w 0x6213ec27d0031 0x88c00c4227844e 0x88611080188447 0x62045c08b0031) (w 0x24400c408f811e 0x21604280188123 0x62040c0810031 0x1f400c407780ee)))) (q (q (w 0x6160c2801880fb 0x6213dc27b0031 0x67400c419b8336 0x68e0d18018833b) (w 0x62044c0890031 0x6dc00c41a18342 0x6d60da8018836f 0x620dec1bd0031)) (w 0x198372 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,2150098844208105591415719610859524),(5,16979533911),(7,9334737104521325355032),(9,1013422626637553797),(11,15369576601),(12,1044931881714614408),(14,1117018615159128116),(16,123709689569481),(17,1335320),(19,1139537709519003701),(22,2292162378721913613683965797933062),(24,16643981372),(25,2040039),(27,8321925150),(28,136349911810101),(30,117658012532788),(31,1139537705760907317),(32,896314743211597958),(33,12349120564),(34,77380587588826834209931424),(41,40134791864327),(43,3911029531088892821543),(44,828724460756148311),(46,14161658060),(47,548888),(48,170159960956100156623481428655716446683154),(49,4612163453319438155793),(50,1008868445850959959),(58,138546787024920),(59,9731907719),(60,10268778631),(61,594271973283083419918869364882),(62,13490004103),(63,117658012811350),(64,9731907717),(65,8523224515651023069206),(66,10268778629),(67,968375086095712308),(68,13490004101),(69,10268844169),(70,138548666081304),(71,13490069641),(72,13490135177),(73,84672462872628),(74,626472924366137529570195341365),(75,5435965562736259444524163438542852),(76,6308716575),(77,1139537164662710374),(78,17614360282423148789742580149585592324),(79,10268876852),(80,5476443726140886604736308961148934),(81,1108009218089869462),(83,14499438108649850052614),(84,56630687965263),(85,17614238560737193540185532362572111894),(86,15504023604),(87,309521885637935053062493716541),(91,3468379744110390091845),(93,2535581006945081580983943738605577),(95,963828600883822658),(96,9076816018191837995155),(97,277332120254960645426268094510),(98,563006032944021557),(99,3959857172),(101,139104932995225),(103,508963389251969097),(106,126450682732573),(107,56631425687559),(109,84122639949876),(111,20771479608896829206319986093723213855),(112,10000425012),(114,139098758258740),(116,7895909093815544889397),(118,2494998853555208902241349538431006),(120,10537312308),(121,10000310324),(122,5756068780064155664437),(129,32989308690452),(130,119687567288492760521785373),(131,9298240000219847721084),(134,8265109703064537825376),(136,1040449725516685447),(148,3800452665382795468825),(149,108311694327940),(150,62129319837743),(151,59929893929037),(152,14429642777),(153,968371787560828991),(159,62128782966832),(161,507949),(162,131954214576272),(164,51131451678741),(165,68726389661775),(167,463922444504342535),(168,1080973871396167761),(173,123615616863447787264712722),(175,51682348613679),(177,33853833920188962826453008),(178,136901949448244),(179,123153691705431),(180,9187478466033005797508),(181,1783487581959716895),(182,34156065550758296368463925),(183,262473514794756239832709087236),(184,3911029531089094148135),(185,486444288650149893),(187,4612194981816908029997),(189,563008234047684661),(190,56629546967087),(191,11611185204),(192,11611185285),(193,1040449725517078681),(194,11074052148),(195,15369281588),(196,262470492037476332793527386156),(197,105015374389413),(198,81922609283096),(199,138555176222816),(200,9150233644883486949449),(201,8486403062558928650312),(202,1026915284114505781),(204,161631296610310),(205,1433767),(206,11745419399),(207,51682885181459),(208,1368199),(209,1892519),(210,34155881069790816532463647),(211,139104932773974),(212,1044962122311327879),(213,16711950408),(214,6912614447),(215,136347495686231),(216,136904298406012),(217,131956899242141),(218,828759099600830600),(219,1044936280432230564),(221,1044936279761125512),(222,1044936280432230536),(223,1044936280432214152),(226,1769972931565568044),(227,1153060608130220220),(228,118207298977924),(229,68726724927508),(230,9298280541413258748088),(231,127003861770292),(232,16107044924),(233,62128917127199),(234,131954817982561),(235,102266259734690),(240,136905708314808),(241,68726255534125),(242,68723033874452),(243,892973),(244,1031425481684066356),(245,105016045478050),(246,633901471333153050184327495884),(247,69520835587228885514125462),(248,905324690440110213),(249,9445872513900076482761),(250,454900949316952085),(251,8389361717),(256,11953940559863398596612),(258,138555177050236),(259,1044961022732476552),(260,563017030543646797),(261,7181492294),(263,5497787333187180617753),(264,563003284164935709),(269,1085495067304075400),(272,11879702673),(273,16174686383),(274,16174686381),(275,16174686353),(276,882794597205459076),(280,1787960941393371154),(281,1466420),(282,16912310325),(283,12013690932),(286,16175145161),(287,702645114753835061),(288,16106971203),(289,1108011417515778198),(290,8855446018328407760969),(296,10872889396),(297,103916265185332),(298,37782510945688110338949180),(299,131949784858711),(300,846777896961998900),(301,828760198978109492),(302,37783064411067312673112124),(303,846777896022474804),(304,4612194983466309967938),(305,112713432015001),(306,846777896961876020),(307,5838725145),(308,104465954029718),(312,25994598643616003261669396),(313,138548666359832),(314,16175145189),(315,14905532228588062679103),(316,16711622708),(317,1515673),(318,2039993),(320,68725987008559),(321,16711622809),(322,83571004596248),(323,7382474811),(324,8389484597),(325,1459208065542299657),(326,14631420108),(328,860271100101074968),(329,609136020865038153478327918729),(330,15369470004),(331,136347831435351),(332,1842040974185308206),(333,328791911534084101),(336,107),(343,122603130642463),(346,702645113142624280),(347,562979092895604761),(348,20771479608896829021816516559608692782),(349,6789203555527171481652),(350,139100906020916),(351,58280626372639),(352,20771337609740637496645279236191780895),(353,139100905906228),(354,8892402627247341117606),(355,8389042207),(356,125352714993751),(357,25994524856627063637032964),(358,13758529669),(359,68726725288027),(366,33853944789819433645621292),(367,9187442423491420397620),(370,4026925087),(373,1107976771355254809),(376,72544330867513709645332678),(381,8389099567),(382,68725852823612),(383,950348591616016516),(384,56631627030535),(386,14362001468),(387,170159296342062643736652451794299115651116),(388,1459208065542299652),(389,1459221259950268420),(390,140754200363161),(391,9335137994716412035158),(393,5639163528150468646624258305368070),(394,9335137992516650082390),(395,16712081641),(396,138554572144727),(397,8855477605106101403780),(398,1026932878649892996),(400,16710942750),(403,563012082338471996),(405,16712016101),(406,13503521121195059273806),(407,12027664488512367419398),(408,12027736546106405347334),(409,98531217821736868141146180),(410,8264573742268992241689),(411,12028209428465325760518),(414,14429691956),(415,33854018585813373099032620),(417,1080932088410931287),(419,3911007010340835893252),(420,1134975281656963095),(421,1515572),(423,53332153065545),(426,5771608085),(427,16712016073),(431,15638257893),(432,15638241481),(433,16175145191),(434,15638257865),(435,270245116378251269),(440,1567320846489067548),(443,15053020595190753755202),(444,9150490370406702170232),(445,68727664525357),(446,68724644716614),(447,8389378095),(450,15101255881),(452,1134975281656963092),(454,563017030140936269),(456,84122774044758),(459,309516142465402516294041174047),(461,1139543211977056444),(462,8412724226537056411780),(463,262463237929012188375112933380),(464,262470492037476332793326116884),(465,14647012049144898576388),(467,68725987065947),(469,1040455223410811033),(472,14362845270),(473,62128246087753),(475,140752589545632),(489,1751958533391613983),(492,56630687899679),(493,117653515968541),(496,1008862947822985289),(497,55531914272813),(499,2150190462048247420007041680424964),(503,212947752088533837111462404116),(504,950360687451996212),(506,138546787311641),(507,68177841971287),(512,76170813038783647179350103),(516,1139547610292166844),(518,83014805782536),(525,29140078272537),(526,37783101124387834624679942),(527,1139537163924217958),(531,1139547611030364308),(533,8389042221),(534,828753600968630366),(539,309517049676330112222436392991),(540,1139543211977138364),(542,136904097587362),(544,62129319690278),(545,4612235519709502054408),(546,14094114868),(547,563012082338439197),(548,131957436039359),(557,68177841807427),(559,37480722248663321169739820),(580,118209849376915),(581,33854018585804027250196524),(583,1035946125218226310),(588,76166901892176011747467286),(592,436896997912944662),(593,109955995050013),(594,9445818456958974943392),(599,15436906723),(600,62129319780369),(601,4501496501875354517541),(603,1040449724913066146),(607,103366442385460),(611,828760199582089268),(612,131951194325124),(614,1134989028707237940),(616,76169374120717993496444980),(617,968382232652865668),(621,70126220901794980037935240),(622,29139474259987),(624,136905708339353),(625,1139514621251829812),(626,1107986673470439476),(628,1071984270166769830),(629,68177841807390),(630,15089733919008555704326),(632,1107986675148177460),(633,14094147636),(637,1204276),(639,8264650308411063984201),(640,67625804152854),(656,62126568210477),(659,309517049860838085356178350126),(661,901179),(662,119989097659022580941733892),(663,18610672720312785016853349397329739785),(664,131951932645510),(670,309519165997544756919495245870),(673,68725651234869),(674,131955824976004),(675,104465953792135),(676,1139533865389334624),(677,688320654854710392780750913542),(678,117658213859381),(679,125356741525556),(681,9445872508947844579485),(683,1139536064412590180),(684,309518561313305554164122075180),(685,14429659188),(687,8389042224),(690,101166076821556),(695,76473819184907197804101684),(696,1010196854899879905402200621122),(697,2150158270771006118239077379776518),(701,1040427731458900020),(705,14362001471),(706,508967237811183693),(711,57732997090154069860974644),(712,117656133484597),(714,633901773748859185507886874677),(717,8412224261001008832585),(718,860291444220592181),(719,77380587593335931865243849),(721,62129320009773),(723,1548319),(732,9445872508947844579380),(741,17181909044),(742,5756068781163868618805),(754,2150170653798176453410861072367660),(759,846777896962039860),(762,103366442246196),(763,7748335156072899706933),(765,11007107124),(789,8214613602077204696530230297436181),(792,1787965337157812228),(794,1751958533056086060),(795,1823994134176776196),(796,3318039),(800,55616712584317496348827718),(801,3318025),(802,3318029),(803,3318031),(804,56631426015279),(808,6789131486387321766020),(812,3318043),(814,3252517),(817,3252519),(818,15089828501747556081668),(819,3350823),(821,175654130839355399),(822,1783483730447679532),(823,1819512527466643500),(824,1842030525603495980),(829,15503908999),(830,563017031214809165),(831,47833654960135),(832,3318085),(835,3252551),(836,3318087),(838,14942340130748496445506),(839,269902968640626434001976442908),(840,14610298737421724516418),(841,6913040431),(842,307041169708493860410606764060),(843,3318109),(844,2271892346101135253292025345753104),(854,98531513046213137300832328),(866,963850593599782998),(867,68725986926665),(868,1351813),(875,110511791440006),(882,68726724976693),(888,6510313559),(893,684627416702812184),(900,222108462866476),(905,119988581118641326698676228),(916,2211037692068312745356950201974790),(933,7583555601),(941,495452590436966473),(943,1044962122512515238),(944,138548934582325),(945,127008023060575),(951,391853304252145685),(952,1013431975908974737),(955,125908511432852),(958,1071983720276877513),(963,508967238280945737),(977,1116976830361927800),(984,47830836387860),(993,277329399876705093782939549700),(994,138553766846531),(997,15034212557),(999,14647043593583743614985),(1001,68726859505751),(1003,491551),(1005,1116972980930379896),(1007,3557163037),(1044,1139548160853401788),(1047,1012666085185398941849200246788),(1051,463922444504809545),(1053,139105000063037),(1054,8389378110),(1057,463922444504735766),(1062,140754468831380),(1064,8389361724),(1066,140754468921580),(1067,60480052568134),(1075,441403896880578610),(1078,13758963860),(1083,16712007864),(1085,1116976830227611700),(1087,262470492037476332793191841836),(1093,7933005284632488460420),(1095,1761428),(1102,12416393268),(1107,33551491928950896100589612),(1110,725163659088871452),(1112,15033172028),(1114,116010826121366),(1116,62129319952446),(1118,67623522172948),(1122,609139345669368572183893950536),(1123,29140413816852),(1125,1286291),(1128,14899929241),(1130,6789122481387425824901),(1131,7583793169),(1137,563017031214342189),(1138,62128917299273),(1139,62128917241929),(1142,6107619350),(1143,29138736037907),(1144,8389001245),(1145,393247),(1146,10201063448),(1151,62128917127235),(1155,1139514621251829917),(1158,90713266470932),(1159,62128917282889),(1162,68727664943149),(1163,47830836387848),(1164,62128917299217),(1171,9194119188),(1175,1108009218089869510),(1179,6308741171),(1180,83019436843078),(1181,9999425558),(1185,14362091615),(1187,9298280544712867512544),(1188,74355948497792502709264404),(1190,900767759061950487),(1191,9076626829063934615572),(1193,68727664844845),(1197,137455464104083),(1199,463918595274170393),(1200,495452589698629654),(1201,508946894765039624),(1203,1564845),(1206,14430027923),(1207,135254360244374),(1208,9150584977888807780472),(1211,60480052568102),(1213,1107994922089595015),(1216,6788964825709895409737),(1217,116011228922022),(1219,62129320009766),(1220,968382783885197465),(1224,8389509214),(1225,1153045214363574432),(1226,7416419867934143488133),(1228,74357461319966529617059902),(1233,609122116483614184726271287369),(1239,8855401035659521876039),(1242,68727060881502),(1245,8389492828),(1247,463918595878494230),(1248,495452589698654246),(1258,3557023773),(1259,56631627399206),(1261,8389320735),(1269,8389509182),(1270,1135033560404377661),(1271,140754200363223),(1272,136904768676024),(1276,7583809553),(1285,1761413),(1290,6510305342),(1291,123314603042287727034376258),(1292,222108932980789),(1293,499953440211329074),(1294,1010193228270035548701096288322),(1295,76473413554713553729380524),(1299,61029405556799),(1300,25994340227052891329839108),(1308,62129320009798),(1312,14094467093),(1314,68727060865084),(1315,1720341),(1318,8187682863),(1327,7181475876),(1332,59380540940324),(1333,56631426293839),(1335,9150485859658302169097),(1336,55531578957860),(1340,770107),(1343,56631627014151),(1344,8188076111),(1345,1024059),(1349,8389091359),(1350,436889300592959505),(1353,393263),(1362,15301640255),(1363,9076883579334148505775),(1365,118211594494087),(1369,8854941606371163086873),(1371,8560329699926614810760),(1373,454892702778163205),(1376,9224480048822248685746),(1377,6510313503),(1379,68725987065885),(1382,14610298741271156064322),(1383,1761476),(1384,1761301),(1388,55528894341140),(1397,53331616145476),(1402,1067478469435760772),(1407,7248584771),(1411,68725651431484),(1412,68727664902197),(1415,101166210342935),(1417,828750302635163781),(1420,563012082741321776),(1422,139104932864184),(1423,1153060609606951141),(1424,563012082606833717),(1427,130298906689604),(1428,1139547611433148600),(1432,74357424376962982666748038),(1433,508963389319012425),(1435,7932928701997742358663),(1440,68727060865116),(1441,463918595274121235),(1442,53332153073695),(1448,17614177713508382658974751463701684228),(1452,161631296610313),(1453,68725987041367),(1454,563012082338472009),(1456,1720453),(1458,29139004497942),(1460,13490167941),(1461,8389156914),(1463,15033098307),(1467,4899495944),(1470,15369576596),(1473,1062977070777835684),(1475,1108003719927685270),(1480,135254830145734),(1484,9335137996365948010660),(1490,14430085321),(1491,14094147737),(1492,14429692057),(1494,140754468626620),(1496,127008023060630),(1502,8781695141207319584934),(1505,7584145475),(1506,900776556631875651),(1508,15369691337),(1511,828746454143139973),(1512,4161183773),(1515,968378385436033174),(1520,16712007833),(1521,463924093772177430),(1527,8389115957),(1531,1040435979876712614),(1532,563012082606833700),(1536,1324114921872998406),(1543,563000534513369133),(1546,5838725142),(1547,1040455223679312073),(1550,50033617788953),(1552,262472003526792244406432153644),(1562,8854941611871003263001),(1568,1819522976518586421),(1570,21763099804354644795244548),(1571,3910970977696532979718),(1574,262474421489161483201370275844),(1575,14899929235),(1580,262472305979671133941301526556),(1582,67077793480783),(1586,119687567288493311217205314),(1589,13490135173),(1591,68727060881470),(1592,47834258989081),(1595,963883583378350217),(1596,9076766459352000544921),(1597,828750302635253896),(1599,109408991109221),(1605,9335137992515777699993),(1607,968375085223272584),(1610,968375085693083784),(1618,68723637919792),(1620,1842030525804879918),(1621,463922444504735806),(1624,53331481927688),(1626,1035941177416278183),(1628,8389492796),(1636,279807395833728110513388732462),(1641,67077122302031),(1643,56630956449865),(1649,1819512527668027438),(1652,725163654659670032),(1653,62129319927895),(1656,8264848494286016135264),(1660,1324114922074324998),(1661,131398552559686),(1663,828724460756123735),(1667,508963389050642505),(1676,74357793388417197140197542),(1680,62128917159965),(1684,9445872502350774812829),(1685,1130531065322324030),(1686,67077793480751),(1689,125351037165593),(1691,1112516666678870180),(1696,1153054010859167904),(1697,1324114921604702281),(1700,900804048248143944),(1701,53332421566493),(1703,1044962122512343215),(1704,3557138452),(1705,10773348928149528936452),(1707,4161134609),(1719,36876037950913222093062188),(1720,1153060609606852813),(1726,1819516378978697269),(1729,40133852299281),(1733,8560226109437932413063),(1734,508967235126427693),(1736,1842034377115516977),(1737,124807321944214),(1739,140754468757692),(1743,1116958684124225556),(1748,262473816140686350512724017158),(1753,1139547611433074913),(1755,1080925489058750484),(1763,8188207151)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2695591 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8a20dcc5cf09c1 0x8e08d812b0046 0x8a6119889d0bdd 0x1bec095820f082d) (w 0x4ae0e486c50046 0x620e4ca4d02c5 0x89c107c1a306c6 0x214244812a844f)) (q (w 0x2440de436984f6 0x175c13d8c7886db 0xaac1b383468703 0x684095434781a2) (w 0x364c134895b06cf 0xd1a1c1c27d0ba2 0x75a1c3c7dd105a 0xdaa112c2250446))) (q (q (w 0x1ffa1b5c091047a 0xde2094c7ef0252 0xde620184111556 0x258a1c5c1af1a0d) (w 0xe663f786e914de 0x1d3a1d2c6830401 0x151c0da821305ca 0x115c15c42e58342)) (q (w 0x4aa15cc851089e 0xeb663d8139021e 0x10721dac94d0df9 0x108405d43bf8002) (w 0x2ee2f3837d0886 0x11d405d868d1881 0x1d4439d87490dde 0x2ee39f83b30016)))) (q (q (q (w 0x238c5a883bf10fd 0x14ec58443bf8bce 0xdfc2f383b3077e 0x15fc01a835c877f) (w 0xab458480d3049e 0x238c33687cf0c62 0xefc476810114f2 0x2ec4c8837f033e)) (q (w 0x1d2439d873f0bce 0xd600586ef0ea2 0x2c38740bb93b6 0xd405d826706bb) (w 0xb442e38998806b 0x20c07b826904de 0x1a3a041c5d50346 0x2c2417d82d50572))) (q (q (w 0x179c1568851018a 0x250c00587510e92 0x9ec041847f08ea 0xecc08d805f0832) (w 0x276c3f840bb806a 0x2ee05d873f0016 0x106420f89db1049 0x1fc205dc0bb0e8e)) (q (w 0x158c4c88d070016 0x1d443a482608573 0x17c15c847f0016 0xd605d80350236) (w 0x37a05dc085179d 0x31bc4da867d0542 0x9a206fc5e70ac6 0x7ba130c1a1022e))))) (q (q (q (q (w 0x175c201896f170e 0xae6154852083df 0x4aa1bfc08b0271 0xefe5b0841101ba) (w 0x15602780550245 0x5a20dcc32b0371 0xd5c2f0416981de 0x7be08981ee8787)) (q (w 0x5820c2c1850bf5 0xf9609b81350116 0xfa61b2833b09b5 0x44c0c181a31169) (w 0x8e4112418384f6 0xfae13d8381037a 0x32467888c70e45 0xff658983ac87db))) (q (q (w 0x2f821dcc3b91969 0x31fc4b744058656 0x9f41e144078b9e 0x10762018b308827) (w 0x2012210c1a306d1 0x196405803300ca 0x9a4137818b0379 0x10960cd81d68317)) (q (w 0x9fc43b851100c9 0x43c085812a80cb 0xcc122880484ff 0x203a032c0650fc6) (w 0x1943a189db0196 0x15240b3880e80cb 0x1064032880d0197 0x9160c3856480cb)))) (q (q (q (w 0x6f2065c4190195 0x40a219c1a306c6 0x54c1744103854e 0x1d7a0a9c9bf106e) (w 0x4aa221c1a306be 0x13fc3f1444d81c2 0x174459483c31016 0x6ea229c033100a)) (q (w 0x7ac0db418b8316 0x15b44f5445584d6 0x334002446385b2 0x17442094007800e) (w 0x114e13e845288cb 0x179223dcb430f9d 0x185c42b89910c92 0x12162f384ab114e))) (q (q (w 0x16c0eb817f037d 0x3dc4a4405b833a 0x25b41dc8c4e8923 0x1e404283690256) (w 0xee61b18aa686d3 0x88c2548b270b41 0x125e1b185750772 0xa3202dc05b036d)) (q (w 0x127625289931a82 0x1e603c80850255 0x5fc25f423b8476 0x42c06d84e482ff) (w 0x68403b81b481b7 0xe7c31b8d7c893f 0x68408b8086894b 0xb0c0bf40878696)))))) (q (q (q (q (q (w 0x16c46a941178696 0xb0e03287f282ff 0x10de21b8d9106ed 0x325221dc43b10cd) (w 0xe1c39844bb84f6 0x26c39343878e1e 0x2c24599853c897b 0xb4c2d585af07fe)) (q (w 0x1316192817d02a6 0x329458485810eb5 0x54c26285ab0b5e 0x13160cb89c082a7) (w 0x24413d89950759 0x19cc10f43ad82b2 0xc041978c008997 0xc7c67d44db8956))) (q (q (w 0x1386161870089bf 0x44c13d84210315 0xd7c25681a90346 0x13d606b8a288353) (w 0x14ba160c6c70581 0x204264407180e2 0x9ec0f7407780ee 0x18dc67180048103)) (q (w 0x49c07e80f900de 0x12920f7cd510242 0x1bc6a8812101f2 0x3e6090812701fa) (w 0x7c42188c8f1115 0x100c13d81130122 0x7c6159821081fb 0x7c00a801b0255)))) (q (q (q (w 0x6e21582c0802b 0x7e10980670369 0xba416982d70035 0xe7c03881248037) (w 0x7bc21580d3019a 0xab42af82e903fa 0x8e07580228423 0x3ae11e80910435)) (q (w 0x171c21a83bd09dd 0x44c0d18381116a 0x86e1a085d304f6 0x68c1f5848900f1) (w 0x9d40ca42b386c6 0x18c40598d52832b 0x8ac09989368167 0x76411c84248267))) (q (q (w 0x1bba0ecc26d04d2 0x175c20942c18226 0xd0606b810885af 0x4aa159c0150565) (w 0x1c240af40b18162 0x1a5c01882a91952 0x1a5422e846f0d56 0x1fba018c7d91056)) (q (w 0xb6c50a415f8322 0x15b40b141918e9e 0x186c154829f014a 0x11cc3eb88f302be) (w 0x15f43a782db1056 0xa7c0ff848a814b 0x1f5c479861b0552 0x2943a7847305b6))))) (q (q (q (q (w 0x17e40c8803106de 0xc61bc857d028e 0x20c43f781d30e9d 0x27ba018c3790062) (w 0x12343e540a5862e 0x58e13e89f082bf 0x57c18e81918656 0x100c5b082d702bf)) (q (w 0xc400a8acf087a 0x3020e9c0390063 0x2e945e4828d095e 0x8fc07a841d170e) (w 0xe72060c4030b9a 0x3040dc82830786 0x10f4567888f16c2 0x74c01985cf0806))) (q (q (w 0xc600a848d0062 0x1d3a029c05309b1 0x74e41a80f5858e 0x239439f41ff8062) (w 0x10f423082c70e9a 0xd5c4a3423f802a 0x123411f836f8b9e 0x1fc44728832847f)) (q (w 0x10f4230836f047e 0x10da11fc015091a 0x23945f7847105a6 0x7fc018823e86df) (w 0x58e18b81628063 0x5416881d90e11 0xc40b181fe83b3 0x223c5b080c08063)))) (q (q (q (w 0x7fe2e780330806 0x29204dc09b1009 0x25440140a58c3a 0x202c2a28406847f) (w 0x2d840c88095047e 0x2ea4019809b0806 0x22c2052c031014a 0x1f5c3a3423f855a)) (q (w 0x118415681d1136a 0x540c78033087a 0x7fc01880a502c6 0xcc2038804814b) (w 0xc5c40581b91006 0x4342e782830bc2 0x2cda086c40316c2 0x374095849b00f2))) (q (q (w 0x10f44478b610bbe 0x5414185cf0806 0xc4052810d03a3 0x18840a6849c814b) (w 0xc6c086c88f0872 0x20342018a0b1196 0x1d3a1bcc031014a 0x282c2018971055e)) (q (w 0xde4157c8231062 0x294018880d021a 0x1672018c0a503a6 0x5741bf437992ce) (w 0x294018803886ff 0xc8c19485728063 0x2d8425b80c0814b 0x175c201888f081e))))))) (q (q (q (q (q (q (w 0x13b40904323802a 0xcac04a439d80d6 0xc4561439f9b66 0x34413843bd8e9e) (w 0xef61de880c84e3 0x241a0ebc01503ad 0x5427143eb802a 0x107600a86d68827)) (q (w 0xaea17fc01505fd 0x542b742bb802a 0x10c600a8d28884b 0x194221ac0150aa5) (w 0x542dc4437802a 0x117600a84d2887b 0x9420f5c01503d5 0x540b44251802a))) (q (q (w 0xfa600a83e882d3 0x16a112c0150449 0x5422a405b802a 0x5600a80fc88ab) (w 0x282c465831b055d 0xef207ec0390806 0xc442842af821a 0xe41578835055a)) (q (w 0x37403c40fd81fa 0x562eb8014855f 0xd1409b80410369 0xaca020c079028a) (w 0x36403c414584f6 0x176a06cc139026a 0x57c20742b38656 0x3f4447816901de)))) (q (q (q (w 0x3be07e81ff0806 0x15120afc27d03c1 0x200c402840716c2 0x100c0198191012a) (w 0x5a62e7839e812b 0x3f40b480951015 0x7dc0c7409581de 0x3f401880ef012a)) (q (w 0x25606a87268063 0x259c3e58379143d 0x123c468896f12f6 0x100c5d381130102) (w 0xc414181b90066 0xa0c0e680fd0b9e 0x3f40e880fd0062 0xb5c07e40318062))) (q (q (w 0xc607e81630062 0x190206ac8cb0255 0x3be1928563098a 0x3f6411838b0fdd) (w 0x182094c1290e9d 0xdda030c121019a 0x2d6c250835b073a 0x13b40934163864a)) (q (w 0x11a463283770f9e 0x1f3c48b416996b6 0x11f409080cd0d22 0xd7c273419188ee) (w 0x5aa0dcc4ad0346 0x4120b5c35b0f9e 0x34423581270f9e 0x1ffa082cb6501f6))))) (q (q (q (q (w 0x1c320d7c031035e 0x20d401388230252 0x4a60d780310ffe 0x179c428868f0bf9) (w 0x3d607a8128839b 0x18dc33687091aad 0x1c32094c06d0c62 0x74601887ff1b3e)) (q (w 0x3112094c0690251 0xaa414f8129029e 0x1d3c07f87d7024a 0x20ac3ec80271046) (w 0x33406981af069a 0xc43ff80f503a2 0xa5c41a40f58e1a 0xc43ff80f5035f))) (q (q (w 0x746041882281eb 0x11ac0f0c27b0105 0x9bc11d818a83ef 0x9ec2ea83630346) (w 0x8e06e802283ff 0x1ffc3f783d90e9d 0x78441140dd8062 0x1ffc23580f501ba)) (q (w 0x2da421b40dd8062 0x165c6c541e181ce 0x20ec19c86290b32 0x170402e82ff175a) (w 0x2e9c4658b6904c6 0x1f5c41a872f053a 0x3d43a782c713aa 0x1e206ec0dd091a)))) (q (q (q (w 0xc7c221410b8216 0x11fc65588228477 0xc43ff803f05b6 0x74c3f780dd0e9e) (w 0x39c3d1807a807f 0xe40ac8b691196 0x37440680f5007e 0xe464581ae80f7)) (q (w 0x37440680f500f6 0xe601887ff007e 0x1cb439380cf0e3d 0x1c2c06786fc807f) (w 0x1d1c1eb8b4480f7 0x1ee03d870481bb 0x3d601988e51041 0x33c3ea88270209))) (q (q (w 0x16207ac46b01ea 0x1f9c3f6810584fa 0xcc03d803301ea 0x3d627f880480f7) (w 0xfa0d7c80b0fc6 0xcc01880e9158e 0x3a440041d38072 0x74c200883281d3)) (q (w 0x3a401c803308d6 0x33c04a40e98062 0x69c03d803e812b 0x6bc01c80330062) (w 0xe40198031034e 0xcc07a407b81d2 0x1ec40587e30fe6 0x25203dc0390062)))))) (q (q (q (q (q (w 0xc403f80390066 0xcc01f89d50e9a 0x128c018807f0072 0xcc018807f007e) (w 0x1ec03f80650072 0x16ec0f9403f8062 0x206a03dc5db0b6e 0xe204ac70f002e)) (q (w 0xfe01f80e988ca 0x1bfa07ac3570619 0x7ec0c4407f80fe 0x5dc22784571666) (w 0x12ac4c38c6f1632 0x17440af41899682 0x1ef40c487f502bf 0xe401987f70ff2))) (q (q (w 0x69c3f0818f0062 0x62624680390062 0x63c0d7c27d1639 0x20420e9c039091a) (w 0xcc0af81f3948a 0xe4155827d01de 0x5c451c41898312 0x1f944c38b1902ee)) (q (w 0x1fa4068810302be 0xe40c480330fce 0x2acc3fe417183a6 0x5c601f81710062) (w 0x1c14019840503e5 0x62615580390066 0x22e0ae808b07f9 0xc940af8a390591)))) (q (q (q (w 0xc403f80390312 0x1d1a0aec0390356 0x6ae019818993b6 0x5c401f815d03a5) (w 0x95c0d8803882bb 0x5c403f815d0e16 0x576074803f0062 0x1ff203dc35700f5)) (q (w 0x74c01f417184ae 0xecc67581cc807f 0x31bc16d87108363 0xfc01987270e5a) (w 0x200201fc03902ba 0xcc06e415d834e 0x69e23287e681bb 0xcc402803301ba))) (q (q (w 0x374082845281bb 0x10c4110801883a7 0x74c0ae40198656 0x3720e9c0310072) (w 0x1fc4018815d0932 0xd2401c81d3031e 0x74c01c803102ba 0x7ce2f6868c81bb)) (q (w 0x3d206ec0e901b9 0x7ee38780f58c4e 0x11b40fd88e50fe1 0x37427081d30ea2) (w 0x376018803902ba 0x11940e9c9af1869 0x57440580331042 0x7ee01c80dd0062))))) (q (q (q (q (w 0x1d340ab81511689 0xa0c03c83c30276 0x232c5d385bb01ce 0x37440581fb0e16) (w 0xc401c815d007e 0x71c0a6804481bb 0x130c03b8018808b 0x129c6b8840f07f6)) (q (w 0x16dc2dd8855076e 0x10c4159814d033a 0x187c03d80450812 0xfc21385311196) (w 0x6606e8039040a 0x116044807d0255 0xdba03bc0310e81 0x1fe43de807708ce))) (q (q (w 0x6401887e116ba 0xe9c1b7874080ef 0x1fe43f08b5d00ee 0x1de01880190f7a) (w 0x1dc23683210071 0x3ec080816880f7 0x2d74144873b02c6 0x1cfc236801907ae)) (q (w 0x1ee03b807b08da 0x1f9c05580ff0e8d 0xe401987c9103a 0x1ec1d3832700ee) (w 0x18203ec019055a 0x2f1447287e9076a 0x46c03b807b00fa 0x18601c84650032)))) (q (q (q (w 0x1fcc3a180ff0321 0x1843e088070062 0x3fc477816a80ef 0xab403b83cf0e86) (w 0xc9440387c10032 0x18440280310fe6 0x1843f180390066 0x2014192833480ef)) (q (w 0xc43f980390066 0x119403087e300ee 0x74c41040618072 0xc43fe80390066) (w 0xe423280611016 0x1fc23584e080c3 0x64a03bc0610062 0x6401c803311ca))) (q (q (w 0x1dc018806109c2 0x4da03bc03908ca 0x11b446580791272 0x1c2c07382830e9a) (w 0xcc41089af007e 0x138403f80770072 0x1c2c07a803100c2 0x17e401c806100ee)) (q (w 0xb5402b40618032 0x28e4637898705b2 0x57c3fa807782ee 0xcc01887f90fee) (w 0x57c409407b8072 0x51c51c8bc30362 0x1ec0d58325091a 0xe4030803f055a)))))))) (q (q (q (q (q (q (q (w 0x1dc3f2403f8032 0x6ac01f87e902be 0x3a401c801900f6 0xfc0188170807f) (w 0x16440ae40198032 0x1772018c0310072 0x2e6201fc5d104fa 0xfa030cb1f0b7e)) (q (w 0xe400c803f862e 0x3dc0ec8caa80ef 0x19fc06680d30c6e 0xc941c4842908d6) (w 0x1f7423584650fe2 0xcc0c78825105a 0xc400c80770c3a 0x1ee01c827d0ba2))) (q (q (w 0x18dc2e180250705 0x3ec012c1d904da 0x114416880ab01ee 0x1bc45f783a70cfe) (w 0x1f2440e880508d6 0x1f613e85d10066 0x6fa03fc4910241 0x8940eb81810076)) (q (w 0x8e40cd8383082a 0x9b413485c30b92 0x1fc0648be301ee 0x174418b8bef05a2) (w 0x1ec03e82ad04fa 0xe403b80190c46 0x1dc31181670062 0x1ec01c80310032)))) (q (q (q (w 0x1f601981a68077 0x48406980cd07cd 0x11ac3788451074e 0x404012407f8fd2) (w 0x1ee403f80f701f6 0x9f42e884650fd2 0xb4401c803b00fa 0x96018807b17de)) (q (w 0xec01284650fc5 0x6401c80770c46 0xc633283a4804b 0x1dc30e8be10119) (w 0xe400c8317004a 0x961ec87508033 0x363201cc623007d 0x17540dc403b83ba))) (q (q (w 0x1ac02a835a807f 0x1a241c7833280ef 0x239450c816d08de 0x23fc1eb890f11ce) (w 0x1f5415f874c80f7 0x1ee1a681d500f6 0x23943c3839302d9 0xafc3a68563121e)) (q (w 0x1ec1a681d50482 0x334389866c80f7 0xae414f821701a6 0xb6c3eb88f301f2) (w 0x1f04403874300fb 0x1bba03dc07b1016 0x1c1c02f807f857e 0x1ec046c7010113))))) (q (q (q (q (w 0xccc0ad868a80f7 0x37620f88248157 0x32420b82cd08b9 0x121c07b828d0242) (w 0x3a64978b9112de 0x1d1c51483450161 0x48407c806b00de 0x223c50580c9024e)) (q (w 0x2c603d85d701d2 0xbac33d85310e35 0x1f242eb81a3111e 0x1f43a040b18162) (w 0xa8405887bd01d3 0x8bc4bb80b28163 0x197433187cf0332 0x1ac03782870cda))) (q (q (w 0x158c093812107de 0x2b441f740b395a2 0xee2b180b30076 0xf141e780ed1171) (w 0xec09682d91b8e 0x1bc002403b891a 0xea059c12700d6 0x90403d80e900fa)) (q (w 0x15c26b403b8162 0xa8401d405789aa 0xec1a680348077 0x14b41ac40358032) (w 0x1d1201dc16f0d22 0x474018407d8f62 0x1cb40d988208063 0xd43ea8827068e)))) (q (q (q (w 0x1f54108874c8163 0x1ff40058833104e 0x2c600c80350162 0x3a647981ad03dd) (w 0x2c43fe8ad10e9a 0x3b601a87d5104e 0x229c43f817d13d5 0x52c66b837d03ca)) (q (w 0x121207ac103064a 0xec2d98543181e 0x34423d882f18b2 0x3d4348837701a6) (w 0xc940a58cd706fa 0x3b400588331686 0x209c3ea807b091a 0xd600c80b1006a))) (q (q (w 0x6cc37689d50ddd 0xee01a86ff0e0a 0x1c0c29d823b060d 0x32e417d82d5122a) (w 0x17c06285e7148a 0xab438587050e0e 0xd401d800f0e1e 0x282c22e82428077)) (q (w 0x15a058c5d7159e 0x158c2d685b11b8e 0x1ec058870281db 0x15a03dc0350dfe) (w 0x1ec2d184ab0d26 0x1c2c2b187070a56 0x1bba03dc03b006a 0xd7402f82ad02a6)))))) (q (q (q (q (q (w 0x1ec00c803b0e16 0x9c425e4035806a 0xafc3a3403b904a 0x2c640287c900f7) (w 0x13740ba82270d99 0x19c035806f1452 0x3e66c181270242 0x3ee09282cb06b1)) (q (w 0x1aec3488acd0659 0x2ac1e680fb0f9e 0x334520830315d6 0x1d0c2be80f901a6) (w 0x4cc48640ab8806 0x48403380f7041e 0x83a07cc1a3024e 0x5d4123811d924e))) (q (q (w 0x14cc40184a90972 0x20a430581b909ce 0xb6c14e82131a56 0x2ac15f87d711e6) (w 0x2c41b181a30bae 0x1c6c36480d48157 0x19c17586d5044e 0x2ddc3e08a8d0cf6)) (q (w 0x68c2eb80ab05e6 0xafc3a840ab8162 0x2ac40780b18fba 0x1ef405f40ab806a) (w 0x2ac096c7f301ab 0xee3e4803a8157 0x282c2fb83790b29 0xd4310810d0872)))) (q (q (q (w 0xfe43b841338806 0x360c07c86eb08c2 0xe1c4798213148e 0x68c20181330ea2) (w 0x2ac01a803b0bae 0x290403b8da881f3 0x365c18183c1053a 0xee424b85a50b8a)) (q (w 0x10d40fc82230aea 0xbac31087f50e42 0x17543de8801061e 0xec1b181a301f2) (w 0xee15080350156 0xec03bc00b07e9 0xa6c3e1403b8032 0x2f5c3e7840c8157))) (q (q (w 0x92c336822b045e 0xb4416a8a4703ca 0x100c0d1873b018a 0xab43eb82fb0e8e) (w 0x1541ac40f98542 0x8bc25a87cf1b52 0x92c127866d05ba 0x2c241c982fb03ca)) (q (w 0x4ee15688510bce 0xab43eb80f90e81 0x11fc05540f98076 0x1f4c40340ab81fe) (w 0xbdc05541478a4a 0x1a3c2a140ab98e2 0x5ec3a1414d8dca 0x15f40558b6f0512))))) (q (q (q (q (w 0x54e215870882a3 0x31416a813b0c56 0xab442883930512 0x123439d85e71612) (w 0x3e42be80ab02a2 0x30201dc03b006a 0x532055c10d1416 0xa9c04c82fd0902)) (q (w 0x25dc50d82ec8133 0x19d46a9821f0956 0x19b40e28c470cba 0x3e60d68a928183) (w 0xa7c11780b90181 0xa8415f80b31452 0x1ac6a881211b06 0x1be07c812700de))) (q (q (w 0x10bc623846114f1 0x1ef42eb84d90806 0x3e403782f505f2 0x49c6a880f700d6) (w 0x35a037c2a10242 0x4240008a7f02fe 0x2ce32e87cf0246 0xa743a884390e85)) (q (w 0x2cc00180070183 0xd4337866d0c72 0x30417340078076 0x15f403781ad05b2) (w 0xa84003803b006a 0x31c01a857d00de 0x1d42003c7410076 0xd43a18711021a)))) (q (q (q (w 0x1fcc18785568167 0x1c56c80b31002 0x64150834701d2 0xd42be803b00de) (w 0x175c0cb8132800f 0x1f043de87dd09b2 0x1bc00382f505f2 0x1e01d80350afa)) (q (w 0x3ec04e86810615 0x1c416a87091962 0x33406982ef05d2 0x1be15082bf01f2) (w 0x1f3c19483010401 0x2ce33686810c6e 0xa84037829f19c6 0x1be07c80cd01a6))) (q (q (w 0x300426b8353144d 0x1ac05386610332 0x1ac27a812480d7 0xbbc0ed82490b62) (w 0xafc03782a90286 0x3e406680d30542 0x1ac44787bc80d7 0xca4100406b8192)) (q (w 0x1c404e86810c6e 0xbbc16c82d50e12 0x334069806f85d2 0x3e4059866e80e3) (w 0xa84038809d853e 0x292038c0cd01a6 0xd4c3098395087e 0x300409e84d706a2))))))) (q (q (q (q (q (q (w 0x195c092837116b2 0x18c451486ab0cc2 0x34406984ed014e 0xca402940a5819a) (w 0x16b42d885b3014a 0x79c0ed81df0492 0x70c150814305de 0x1c415487d70382)) (q (w 0x15f401d800700d6 0x43438d4053806a 0x14c3e087bd0fba 0x15f400380d100d6) (w 0x33e2003c03b006a 0xb7417a80090cc6 0x40c0f2813b0cda 0x214465c839308c6))) (q (q (w 0x1f5c1aa4053855a 0xa840038053055a 0x1e01a857d0076 0x82c4af80f509d5) (w 0x1ba029c019064a 0xc44df406b813a 0x76c1248a690b66 0x1ac15481e705de)) (q (w 0xc9410580d31686 0x311a018c57d00a6 0x1364081820303ca 0xbe422d876f0eb6) (w 0xc9410580310012 0x6401d8035000e 0x4ca018c089000f 0x1c0201dc1a30ba6)))) (q (q (q (w 0xc6003803b0062 0xb6c11582c117ad 0xab406282910496 0x1c3a01dc01900be) (w 0x1c140d1803b0062 0xc600386ff000e 0x1bfa01dc07f0e01 0xc40648007111e)) (q (w 0x1c00782728063 0x1c046400f8062 0x14e055888e8063 0x3c26780350062) (w 0x1bfc2eb80070e1e 0x2a0c43f4031800e 0x1ae2f38cd30896 0xb6c4ea8099072d))) (q (q (w 0xe4c383805f0dde 0x179c58482ad10a2 0x2144584839300d6 0xc423185e7055a) (w 0x1c007870700be 0xd4029803a8063 0x175c267870700be 0xd600386ff001e)) (q (w 0x1c3c2f388f506f5 0xc60038031006a 0x1ac38481490399 0x214423180f50d1a) (w 0xc940a5837d19ae 0x1c1c02f8035855a 0x3c018800706ba 0xc41ae842b0032))))) (q (q (q (q (w 0x1b7a003c0070032 0x1b6436d86e10efa 0x17540dc8744801f 0x209404d87268063) (w 0x8b4152824a8077 0xb423c854a80a7 0x5e42d889371992 0xc0008abb02e6)) (q (w 0x12e0258126805b 0x482035c4b30499 0xd945de404b8096 0x554024812480df) (w 0xf7409f40498746 0xc4a038c21d1232 0x1fe09081270096 0x1f9c06e87771021))) (q (q (w 0x285a018c5610062 0x28742c340898bda 0x14ac338845f02da 0xf440978586811b) (w 0xc600c8031011a 0x68c3a0806f0e7d 0x1252037c5610e8e 0x19c40b686150112)) (q (w 0xc4037852b0b0a 0x18e4038807f0192 0xc615f8a190c86 0xd9460b8021156d) (w 0xfc3fa87e51006 0xf5421f868c80df 0x183c035858d06e2 0x8bc05c80b50c26)))) (q (q (q (w 0x1fc084821d13f2 0x159c31c8643068e 0xe8a038c04b0242 0x1bc03882db005a) (w 0xec090812700ce 0x158431c80c7068e 0x23c3f2402d8ace 0x3e037800f007e)) (q (w 0x13a2037c1b30e3d 0x1bc1b2833b0346 0xf2c0f9406f8e82 0x162c6a9853700d6) (w 0x1b411780b90b12 0x190c03f8109043a 0x12c09381210c72 0x185c01588bc80d7))) (q (q (w 0x49c03582db0746 0x1aac016865d0242 0x31c338866f0cda 0x14404b402b8062) (w 0xb610e8069024a 0x69402484790281 0xb6c14f82470cda 0xb4037800f0fae)) (q (w 0x286432286590c6e 0xd1c018803b0afa 0x3e01580d3019a 0x11c447841d0fc1) (w 0x1584295866f0c6e 0x32406980cd001e 0x85c549400f8056 0x2ec2007c007001e)))))) (q (q (q (q (q (w 0x1ec3a0873f0262 0x249c55b402b857e 0xd945688c170042 0x863f687fd1016) (w 0x1fc43f1810d0e3d 0xc61c28742805b 0x68c1628d2b1051 0xc43eb82db053a)) (q (w 0xe14407403186c6 0x841a3802d0062 0x167c2ba83ea805b 0x1692018c6210736) (w 0x1f5c109829d1052 0xa342f8874111e6 0xfcc31088c50062 0x1c843f981a30baa))) (q (q (w 0xd8c01687e11002 0xd1c015803b0042 0x1852007c00f000e 0x20743f487f90ec6) (w 0x1c00785290a4a 0x25b402283e8801f 0x1f243dc87bd0676 0x6403b8007001e)) (q (w 0x3c5688d50801f 0x9c15483048043 0x6401080dd001e 0x9e1fa8800801f) (w 0xc8a007c021001e 0x282c555812b1196 0xae15f873e8043 0x354c2558a6b09b5)))) (q (q (q (w 0x1fc084806d045e 0x18e4344865d0cc6 0x12c337866d0c86 0x31c6a88121024e) (w 0x1c20c80f915a2 0x843dc402d857e 0x3c1508403005a 0x2c06a4021800e)) (q (w 0x8615080210032 0x47a016c3f70ff1 0x72431c81290682 0x16c411780ed0e12) (w 0x14c3ef82e90b5a 0xaac20d88c713aa 0x87a018c2a101a2 0x1b416d88f30882))) (q (q (w 0xc09081270212 0x15ac19740038002 0xa024c0571802 0x19bc31c8001188e) (w 0xa8406381c50cea 0x35c33584d88007 0x16c4117863700aa 0x18d432d80031aa6)) (q (w 0x354406382a10cde 0x19bc34480488007 0xa024c1c50cc2 0x275a001cad10832) (w 0x29fc02a8123009a 0xa840638ad90092 0xc56884ab0832 0x1aba001c007001e))))) (q (q (q (q (w 0xea435684830d0e 0x23cc2d485ed09aa 0x6b416c86170c36 0x2b64024404b8ada) (w 0x106402580028093 0xe00780070042 0x122026c361040d 0x33e2024c4ab018e)) (q (w 0x1984342805d066e 0x324053841110da 0x11c02687f50092 0x232c5b480450256) (w 0xb43f080310e42 0x6400580190a92 0xc4005804a8063 0x3c01080030032))) (q (q (w 0xe143de4003800e 0x6422d87b90f82 0xe00380210006 0x3e001882d0161) (w 0x203c3f88385004d 0xe001800f000e 0x5ea007c3611705 0xc14482c70e76)) (q (w 0x9e22885708043 0xc623480a90929 0x2c22022c3850e81 0x10a4280847d0a7a) (w 0x18fc0398009009e 0x10ac174821707a6 0x3fc60e80290abe 0xa2448b8a8b0f62)))) (q (q (q (w 0xcc2014c2ad11ae 0xffc47684230202 0x12622c837308ea 0x105c3a283031641) (w 0x3c03e404b96fa 0x93c299853502ea 0xab402580c90396 0x9da007c0290e7e)) (q (w 0x1cec3a280c50c56 0xe4c4ed85e70512 0x2df415688511972 0xa64ed873f0192) (w 0x19c434586ab0091 0xa2401480c703ca 0x214465c839305f6 0x5d408e4029855a))) (q (q (w 0xadc10987c90faa 0xa406888f1068e 0xc010800f0512 0x7d421d4029800e) (w 0x1cec3a281cd0956 0x105c1818289055a 0x52c4ed80c916fa 0x12606882ad10a2)) (q (w 0x18ac23a81531079 0x34402487b9039a 0x32e41c9814b0512 0x12024c2ad10a2) (w 0x161ba8475029e 0x21fc62680091801 0x8bc0bc8661000a 0x93c0e282dd0b62))))))))) (q (q (q (q (q (q (q (w 0xa2406381e50496 0x32e41c9814b08c6 0x3c02482ad10a2 0x1c00180210052) (w 0xb1c022873e800b 0x8fc0028003000e 0x1bf2001c0210006 0x160038003070a)) (q (w 0x1c04383805f057d 0x1bfc3778003000a 0xc14240058006 0x2002001c0050032) (w 0x972002c2c3062a 0xc08d805f0b06 0x1ff400282ad0ff2 0x51400140078006))) (q (q (w 0x2f44009872c8013 0x28c168831b051a 0x44c45a82690912 0xc13d83ab0346) (w 0x2600380090ba6 0xea007c2db0e8d 0x17c00780c517a2 0x24007c0030236)) (q (w 0xc0a288048013 0x1e00380091016 0x3641c8808511a9 0x564004c00304f6) (w 0xc16183db0e42 0x3145228aa48027 0xc08d805f055a 0x262402082688043)))) (q (q (q (w 0x44c244837f0702 0x3c001827b0346 0x3e00980070afa 0xbc41a283ed026d) (w 0x8ac2e380790892 0x86c1c0848904d2 0x9ec0d181130306 0x4c003857d0006)) (q (w 0x6a2003c00f100a 0xc16188050ba6 0xefa003c00f000e 0x68c0ff8983021e) (w 0x314168800304f6 0x3e001811b00be 0x7fc07b8c150ea1 0x1c0058003001e))) (q (q (w 0x2c18c800f8032 0x1d42009c019000e 0x9ec04586eb0e96 0x1c032800b0042) (w 0x4e00980190006 0xeec63b8d4f0379 0x68c01f84431a32 0x12b41af827b0baa)) (q (w 0x4c00b8419001e 0x4e2007c003000e 0x4e0018135055e 0x1064007818901b9) (w 0x2fa003c019000e 0xa84001811b00be 0x44c2108136801f 0x100c088802304f6))))) (q (q (q (q (w 0x133c0038003001e 0x1c0fb80028043 0x132a010c021099e 0x42c009402387a6) (w 0x1d1a014c00307fa 0x207400387e70036 0x84001811b00be 0x32421b401b855a)) (q (w 0x9542288c6b0742 0xab4001811b00be 0xf240118ce88077 0xec2348495078e) (w 0xba4215823503fa 0x17c0f88b5b0abe 0x64048800b0236 0xc13d8029055a))) (q (q (w 0xc0ab81068047 0x21fc16987508077 0x1f7c1748d2107c6 0xec39887611a96) (w 0x46c02f848d0062 0x37434984ab0006 0x6400588330042 0x26043f4802a8063)) (q (w 0xc13d811b00be 0x1b3410c80348057 0x276c17787490e7e 0xab4045811b00be) (w 0xac161800304f6 0x35ba00dc0030036 0xb542a0844f1842 0x32e442882150432)))) (q (q (q (w 0x46c02f82ef05d2 0x1b343a285e70006 0xab44ed87490e22 0x1c16183ad0116) (w 0x9ec00d80170046 0x9406e40078006 0x64010800b000e 0xdac26f81ec8037)) (q (w 0x18941e0823d01d6 0x123423584950062 0x8401680dd0bb2 0xa408d8095002e) (w 0x2c003801b0fe2 0x5e001827b0032 0xeb439889d50ea1 0x6c3f880170586))) (q (q (w 0x6400580070006 0x1642007c00f000f 0x12c436d4017800e 0x1fcc002808b0ffa) (w 0xc00b827b001e 0x8400387f70fc2 0x2440f0854c801f 0x1c001800f04f6)) (q (w 0x1c00a8002800f 0x884260849e801f 0x39c170831d02c2 0x62c11c87cb081e) (w 0xda40d0897b086e 0x204468896f0176 0x12342018013091e 0x44c2eb827b0042)))))) (q (q (q (q (q (w 0x652009c0070006 0x560da818b12ce 0x84c0d082611016 0x1b740718cf113f2) (w 0x55c09b88f305b6 0x1064004836902b2 0x44c2eb827b0042 0x3c00980070006)) (q (w 0x68400a82608013 0x44c2eb827b0022 0x1c8a008c0070006 0x8e4112401593aa) (w 0xc0d080110702 0x84001848f000e 0xa4c03c4011800e 0xc08985d70042))) (q (q (w 0x540088017800e 0x4600780130012 0x23cc365821d0e59 0x9ec1bf801113aa) (w 0x5400380030226 0x2600780130012 0x9ec09b80c9129d 0x1c00181130bae)) (q (w 0x3c00987428023 0xaac00840158012 0x5400b84bb115a 0x3c00980070006) (w 0x1e2ad80038012 0x27c0c3889d0ac9 0xc12840098006 0x4840d08b0e801f)))) (q (q (q (w 0xa7406484cd05d2 0x1c3c1a58295048a 0x912008c003001e 0x1bfc1a58087031a) (w 0xc008800b001e 0x9140f4844c8027 0xc119834b010e 0xd8469b8454802b)) (q (w 0xd2c11981870622 0x48200bc003052a 0x3240cd82e9161e 0xa54122829d0826) (w 0xc00880130696 0x88c02d87da8027 0x7a420982bd01c2 0xd2c14a824504ea))) (q (q (w 0x1fbc06788310466 0x660018187003a 0xc00c80ad1045 0x188413a80608033) (w 0x3f200dc003030e 0xc00d8831003a 0x1ffc00c880d015a 0xc0098835002a)) (q (w 0x104c10684548027 0x8cc14a824505be 0xcac13c81870ba2 0x4c00a800f0006) (w 0xf437f40118022 0xa5c00840138006 0x8dc070825a8033 0x68400b401b8006))))) (q (q (q (q (w 0xd2c12286fd031a 0x8600181870bf6 0x112c3338d430185 0xd3c1408147004e) (w 0x11ac3e9838d0926 0x632011c5e7091a 0x91414882690342 0x9600180110696)) (q (w 0x2c1c1d787290bf9 0x11c4b085010b5e 0x6344218325137e 0x91407b8705053a) (w 0x94056834b052a 0x8402f80110012 0x2600180150026 0x8623588e50045))) (q (q (w 0x963f087b10e7d 0x6dc0dd81eb0a8d 0x9e00181a10696 0x111c3de80df0e81) (w 0x2b43fb87210ffa 0x9414a802704ea 0x6c09581a1002e 0x3c411981e9030e)) (q (w 0xd2c00a82450192 0x1c9a014c0030022 0xae001834b01de 0xd2c478801f024d) (w 0xa46db802b0006 0x91407880c9004a 0x2b400a81a1002e 0x4ac01382750022)))) (q (q (q (w 0x8cc1a581e90036 0x240018187052a 0x1c00c87fe8013 0x127a008c0090e1a) (w 0x20c41cc82e503d6 0x1f6c192802704ea 0x6c0f487ff053a 0x61c1a58015052a)) (q (w 0x208c119801d0fde 0xc0088009015a 0x4600184f28013 0x96a004c15f0011) (w 0xc12c40158006 0x66001825e802f 0x38200dc00301e1 0xc129401d8006))) (q (q (w 0x9600180f2803f 0x1112013c0030465 0xc43d40298006 0xb600184be8057) (w 0x1342018c003098d 0xc20940358006 0xf600184f08077 0x13ea01fc0030461)) (q (w 0xc15d40418006 0x11e0018164808b 0x992024c0030a9d 0xc049404b8006) (w 0x13e0018424809b 0x1392028c00301c9 0xc2bd40538006 0x16e001858e80ab))))))) (q (q (q (q (q (q (w 0xcf2030c0030879 0xc2e540658006 0x1ae00185f480d3 0x1d2036c00307e1) (w 0xc04f406f8006 0x10e001804280e3 0x73a01bc003006d 0xc1a540738006)) (q (w 0x1de001822880eb 0x45a03cc00301b5 0xc043407b8006 0xe001818480fb) (w 0x27ac15182b1067d 0x20d203fc25d107a 0xfc5b54081831e 0x94095400d801a))) (q (q (w 0x1b2400a4085803a 0x4540294015804a 0x1f400a812b003a 0x762eb802700ea) (w 0x4b2043c27b07c9 0x62044c2a1003a 0x1ac09580250d92 0x9bc0d080848033)) (q (w 0x1a63138068804b 0x10402e83390255 0x3ac635836b0052 0x176005806e8053) (w 0x144001827f010d 0x1bc02e870d0056 0x8f41b6402b8112 0x1f940cd822300a3)))) (q (q (q (w 0x9ec0138981008a 0x1564249405d8012 0x20f44c882d503c6 0x1c0a035c46b0956) (w 0x1ac40b872500ba 0x242358ac700be 0xc03c812a80bb 0x2044035c0730baa)) (q (w 0x14203cc00904f6 0x1543f3405184f6 0x88c02880231a92 0x9c00180450336) (w 0xd45fb402384f6 0xd639380270346 0xd4011806b1041 0x11ac56385f900e2))) (q (q (w 0xa44135402384f6 0x68c2ea802700ea 0x17c02e80230e0a 0x11ac0cd842c8047) (w 0x1341b3403584f6 0x11402d828f04d2 0xc413f803503ae 0x9ec038800300ee)) (q (w 0xac011870d004e 0x99c01b40038112 0x68401d80188047 0xa00cc0750336) (w 0x1a62001c0890046 0x125401080630896 0x2dbc0a38a810de2 0x179c044846b071a))))) (q (q (q (q (w 0x1fc2001c0030043 0x9c2e884651346 0xcc235881b104a 0x2ca2015c00904fa) (w 0x22413e802b0ba2 0x26bc49c826e8057 0x9c2e884650032 0x11ac01588211066)) (q (w 0xc20c827d0066 0x1c32001c0210112 0xd0c418401986ba 0x20642ab881a8043) (w 0x20c06e402b8012 0x1d420c883519fe 0x74403a80588063 0x11ac03a80310016))) (q (q (w 0x33fa005c0890006 0x11ac38180790092 0xb3c05740318012 0x11ac01acc5d148a) (w 0xc429a805f0bce 0xc600580030112 0xd2022c0091a65 0x179c2fc846b0f8a)) (q (w 0xc402280090a6a 0x2e00580030112 0x1f9c1eb8b45006d 0x9f401985d10786) (w 0x224001800b020a 0x15f42fc80688063 0xe001800b0062 0x222005c0890196)))) (q (q (q (w 0x14a018c00307c2 0x1f8a012c027004a 0xcc40284650062 0xc005880d0006) (w 0x223c00f84388007 0x2400e87f48017 0x10640d7802a803f 0x24001881b003e)) (q (w 0x7c00482c88063 0x1c2a018c031003f 0x1bfa01ac7fd000e 0x117401e4005800a) (w 0x282c567800b0bae 0xd43108061000a 0xad2002c48d00de 0x19400386ef05b6))) (q (q (w 0xc002800b8026 0xd6160803c800b 0x11e403f820910fd 0x27ac41e8a4d075e) (w 0x254c54182db11e6 0x2b0201ec0310bce 0x454244804f0346 0x1ec025812b0816)) (q (w 0x9c2eb807500fa 0x3433640458012 0x23cc545803d149a 0x3601885e712a6) (w 0x48407b804f0c11 0x1ec01380170192 0x200431083b100ea 0x1600e80050006)))))) (q (q (q (q (q (w 0x143fc800d0e81 0x84c2194005803a 0x3dc09282ed00ce 0x68c13582d104de) (w 0xf601380750baa 0x1ff402285a7006d 0x1d3201bc0051066 0x144138037001a)) (q (w 0x140078284800b 0x2bd41f98028801b 0x188420b884d0086 0xa6004807104f6) (w 0x1d3c01489db00dd 0x14006870d0006 0xa60118004801b 0xffc0cf803f0b69))) (q (q (w 0x52c43f8c210cda 0x1d1c255820908c6 0x1cec3a4803d1506 0x142f3895304ce) (w 0xe400680290062 0x95c010400d8006 0x6bc010c00d000a 0x276c00240298006)) (q (w 0x840018029040a 0x4a002c00d0e9a 0x1f5c01a4007800e 0x1d4022829d0076) (w 0x1e00386ff0bae 0x1e003800b00dd 0x15a005c9ed1489 0x12ac34985a30a56)))) (q (q (q (w 0x5a006c0050ac6 0x3dc174829d1276 0x68c5fb826f05a2 0x1c00687f70baa) (w 0x9c00e87f90fea 0x32003c00900ea 0x10642ec802b07ee 0x8c00c400d800e)) (q (w 0x12c05e812b00e6 0xb44174829d002e 0x1d40d18bf704de 0x3742ea80270bb2) (w 0x360038419001a 0xbc0504013803e 0xf7c184828b0002 0x20f4171858d016e))) (q (q (w 0x149c34186a10c8e 0x29c414c866f0b5e 0x12345fc8a5f0972 0x276c15882a30006) (w 0x3429a85e71a5a 0xb2000c005000e 0x317414e800102ea 0x14d44dd8aff1972)) (q (w 0x179c00280750026 0x5d45fc4001801a 0x4420b806d0606 0x1f92006c0050036) (w 0x99c00c40118b36 0x1c000874f001e 0x3c4ed8006801f 0x202007c0010e9e))))) (q (q (w 0x4001848d163a 0x2042000c00f04fa 0xcc00380050022 0x12001c009001e) (w 0x34005800118de 0x46402382d10006 0x1194012804104fe 0x1c20c8005002a)) (w 0x174413e8033004e 0x85f9001e 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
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
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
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
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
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
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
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
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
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
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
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
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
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
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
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
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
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
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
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
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h16 h20 h28 h32 h44 h52 h58 h59 h63 h64 h79 h91 h96 h106 h108 h110 h122 h127 h188
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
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
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u154 := (R Z3564 u207 207)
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
  have good : Claims4 f s2695591 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4131,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 Z1140 21),(R u57 Z2080 57),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z179,Z1434,(R u63 Z2402 63),Z3639⟩,⟨Z521,(R u101 (R u65 Z1704 65) 101),Z2682,Z3931⟩,⟨Z921,(R u101 Z1895 101),Z2863,Z4012⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4150,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1214,Z2188,Z3304⟩,⟨(R Z326 u5 5),(R u32 Z1503 32),(R (R Z2484 u108 108) u110 110),Z3696⟩,⟨(R (R (R (R Z588 u16 16) u28 28) u44 44) u140 140),Z1770,Z2700,Z3951⟩,⟨(R u91 Z970 91),Z1958,Z2907,Z4036⟩⟩,⟨⟨(R u65 Z69 65),Z1293,(R u101 Z2313 101),Z3352⟩,⟨(R u65 Z440 65),Z1543,Z2583,Z3825⟩,⟨(R Z643 u5 5),Z1808,Z2770,(R Z3971 u79 79)⟩,⟨(R u21 Z1044 21),Z2011,(R u121 Z2940 121),Z4085⟩⟩,⟨⟨(R u65 Z129 65),(R u91 Z1369 91),Z2382,Z3500⟩,⟨(R u106 Z495 106),(R (R (R Z1603 u79 79) u96 96) u127 127),Z2636,Z3911⟩,⟨(R (R Z827 u79 79) u96 96),Z1848,Z2806,Z3992⟩,⟨(R u21 Z1080 21),Z2034,(R (R Z3102 u108 108) u122 122),Z4104⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4136,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u85 Z1157 85),(R u121 Z2102 121),(R (R Z3207 u110 110) u122 122)⟩,⟨Z183,(R u21 Z1455 21),(R (R Z2432 u79 79) u127 127),Z3649⟩,⟨(R Z538 u27 27),(R Z1734 u42 42),Z2686,Z3935⟩,⟨Z925,(R u37 Z1906 37),(R (R (R Z2881 u52 52) u64 64) u184 184),(R Z4020 u20 20)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4155,(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z1232 u96 96),(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R Z3315 u96 96) u127 127)⟩,⟨(R (R Z378 u16 16) u136 136),(R u32 Z1511 32),Z2488,Z3747⟩,⟨Z592,Z1775,(R u37 (R u21 Z2720 21) 37),Z3955⟩,⟨Z981,(R u37 Z1969 37),(R u57 Z2923 57),Z4041⟩⟩,⟨⟨(R u1 Z89 1),(R (R (R Z1310 u28 28) u58 58) u154 154),(R Z2325 u110 110),Z3412⟩,⟨Z459,(R Z1547 u96 96),(R Z2591 u122 122),Z3895⟩,⟨Z690,Z1814,Z2778,(R Z3975 u79 79)⟩,⟨(R u85 Z1061 85),Z2020,(R u121 Z2944 121),Z4089⟩⟩,⟨⟨Z146,(R u91 Z1388 91),Z2387,Z3517⟩,⟨Z499,(R (R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64) u160 160),Z2643,Z3915⟩,⟨(R u21 (R u1 Z847 1) 21),(R Z1868 u108 108),(R u63 Z2815 63),Z3998⟩,⟨(R u85 Z1103 85),Z2046,(R u57 Z3111 57),Z4108⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4141,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1170 85),(R (R (R (R u106 Z2166 106) u108 108) u110 110) u122 122),(R u63 Z3227 63)⟩,⟨Z187,(R u85 Z1482 85),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3665⟩,⟨Z547,(R u106 Z1752 106),Z2690,(R Z3940 u79 79)⟩,⟨Z932,(R u37 Z1911 37),Z2888,(R Z4025 u20 20)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4162,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z1256 u27 27),(R Z2220 u108 108),Z3321⟩,⟨Z406,(R u32 Z1515 32),Z2541,Z3756⟩,⟨Z612,Z1788,(R u101 (R u85 Z2746 85) 101),Z3959⟩,⟨Z1023,(R u37 Z1974 37),(R u57 Z2927 57),Z4045⟩⟩,⟨⟨(R u1 Z99 1),Z1325,Z2343,Z3427⟩,⟨Z471,Z1553,Z2606,(R Z3900 u20 20)⟩,⟨(R Z723 u110 110),Z1822,Z2793,(R Z3979 u79 79)⟩,⟨(R u85 Z1068 85),Z2025,(R u121 (R u91 Z3029 91) 121),Z4093⟩⟩,⟨⟨Z159,(R u91 Z1392 91),Z2391,Z3525⟩,⟨(R u106 Z504 106),Z1659,Z2674,Z3920⟩,⟨(R u85 (R u65 Z873 65) 85),(R u37 Z1875 37),Z2829,Z4002⟩,⟨(R u85 Z1108 85),Z2052,(R u121 Z3137 121),Z4112⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4145,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u32 Z1196 32),Z2170,(R (R (R u63 (R Z3234 u59 59) 63) u64 64) u191 191)⟩,⟨Z284,(R u85 Z1493 85),Z2470,Z3689⟩,⟨(R Z560 u79 79),(R u106 Z1756 106),Z2694,Z3944⟩,⟨(R (R Z957 u20 20) u27 27),(R u101 Z1934 101),Z2899,(R Z4029 u20 20)⟩⟩,⟨⟨(R u65 Z64 65),(R u121 (R u91 Z1274 91) 121),(R u37 Z2278 37),Z3326⟩,⟨(R u1 Z421 1),Z1520,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3820⟩,⟨(R Z616 u108 108),Z1798,Z2766,(R Z3964 u79 79)⟩,⟨Z1038,(R u101 Z1995 101),(R u121 Z2936 121),Z4079⟩⟩,⟨⟨(R u65 Z116 65),(R Z1337 u122 122),(R Z2351 u42 42),Z3447⟩,⟨Z486,(R u63 (R u32 Z1562 32) 63),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3906⟩,⟨Z816,(R (R (R Z1842 u44 44) u52 52) u164 164),Z2798,Z3984⟩,⟨Z1076,Z2029,Z3052,Z4097⟩⟩,⟨⟨Z175,(R u91 Z1424 91),(R u63 Z2398 63),Z3551⟩,⟨Z513,(R u37 (R u1 Z1678 1) 37),Z2678,Z3926⟩,⟨Z903,(R u101 Z1889 101),Z2851,Z4007⟩,⟨Z1129,Z2057,Z3158,Z4127⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4133,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u21 Z1142 21),(R u121 (R u106 Z2093 106) 121),Z3186⟩,⟨Z180,Z1440,Z2404,Z3641⟩,⟨Z525,Z1712,Z2683,Z3932⟩,⟨Z922,(R u101 Z1898 101),Z2869,Z4013⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4151,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1215,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3307⟩,⟨(R (R Z352 u69 69) u79 79),(R u32 Z1504 32),(R Z2485 u110 110),Z3742⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z1771,(R u37 (R u21 Z2710 21) 37),Z3952⟩,⟨(R u91 Z971 91),(R u37 Z1959 37),Z2908,Z4037⟩⟩,⟨⟨(R u65 Z70 65),Z1294,(R u101 Z2316 101),Z3357⟩,⟨(R u65 Z441 65),Z1544,Z2586,Z3854⟩,⟨(R (R Z665 u69 69) u79 79),Z1810,Z2771,(R Z3972 u79 79)⟩,⟨(R u21 Z1046 21),Z2016,(R u121 Z2941 121),Z4086⟩⟩,⟨⟨(R u65 Z130 65),(R u91 Z1372 91),Z2383,Z3501⟩,⟨Z496,(R u32 Z1608 32),Z2639,Z3912⟩,⟨Z830,(R Z1865 u108 108),(R u63 Z2811 63),Z3993⟩,⟨(R u21 Z1081 21),Z2042,(R (R Z3104 u108 108) u122 122),Z4105⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4137,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u85 Z1159 85),(R u121 Z2106 121),(R (R Z3209 u110 110) u122 122)⟩,⟨Z184,(R u85 Z1475 85),(R (R Z2434 u79 79) u127 127),Z3651⟩,⟨(R u91 Z541 91),(R Z1737 u42 42),Z2687,Z3936⟩,⟨Z927,(R u37 Z1907 37),(R (R (R Z2884 u52 52) u64 64) u184 184),(R Z4021 u20 20)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4156,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1235,(R Z2217 u108 108),Z3317⟩,⟨Z402,(R u32 Z1512 32),(R u57 Z2490 57),Z3749⟩,⟨Z596,Z1782,(R u101 (R u85 Z2736 85) 101),Z3956⟩,⟨(R u91 Z982 91),(R u37 Z1970 37),(R u57 Z2924 57),Z4042⟩⟩,⟨⟨(R u1 Z90 1),(R (R (R Z1311 u28 28) u58 58) u154 154),Z2332,Z3417⟩,⟨Z460,(R Z1549 u96 96),(R Z2592 u122 122),Z3896⟩,⟨Z698,Z1817,Z2790,(R Z3976 u79 79)⟩,⟨(R u85 Z1062 85),Z2021,(R (R u121 Z2945 121) u122 122),Z4090⟩⟩,⟨⟨Z150,(R u91 Z1389 91),(R u63 Z2388 63),Z3519⟩,⟨(R u106 Z500 106),(R (R (R u32 (R Z1630 u16 16) 32) u64 64) u160 160),Z2644,Z3916⟩,⟨(R u21 (R u1 Z849 1) 21),(R Z1869 u108 108),(R u63 Z2823 63),Z3999⟩,⟨(R u85 Z1104 85),Z2048,(R u57 Z3112 57),Z4109⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4142,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1182,(R (R (R u106 Z2167 106) u108 108) u122 122),(R u63 Z3231 63)⟩,⟨Z188,(R u85 Z1487 85),(R (R (R (R Z2458 u16 16) u44 44) u64 64) u176 176),Z3666⟩,⟨(R u91 Z548 91),(R u106 Z1753 106),Z2691,Z3941⟩,⟨Z933,(R u37 Z1913 37),Z2889,(R Z4026 u20 20)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4163,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u121 (R u91 Z1265 91) 121),(R Z2221 u108 108),Z3322⟩,⟨(R u1 Z408 1),(R u32 Z1516 32),Z2548,Z3810⟩,⟨(R Z613 u108 108),Z1791,Z2753,(R Z3961 u79 79)⟩,⟨Z1029,(R Z1983 u167 167),(R u57 Z2928 57),Z4046⟩⟩,⟨⟨(R u1 Z102 1),Z1326,Z2344,Z3428⟩,⟨Z473,(R u32 Z1556 32),Z2613,Z3901⟩,⟨Z743,Z1825,Z2794,(R Z3981 u20 20)⟩,⟨(R u85 Z1069 85),Z2026,(R u121 Z3039 121),Z4094⟩⟩,⟨⟨(R Z164 u20 20),(R u91 Z1393 91),(R u63 Z2392 63),Z3545⟩,⟨(R u106 Z505 106),(R u37 (R u1 Z1666 1) 37),Z2675,Z3921⟩,⟨(R u85 (R u65 Z875 65) 85),(R u37 Z1879 37),Z2838,Z4003⟩,⟨(R u85 Z1109 85),Z2054,(R u121 Z3138 121),Z4124⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4146,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u32 Z1197 32),Z2181,(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191)⟩,⟨Z288,Z1496,Z2471,Z3690⟩,⟨Z565,(R u106 Z1758 106),Z2696,Z3947⟩,⟨(R u91 Z967 91),(R u101 Z1937 101),Z2900,(R Z4030 u20 20)⟩⟩,⟨⟨(R u65 Z65 65),(R u121 (R u91 Z1277 91) 121),(R u37 Z2281 37),Z3327⟩,⟨(R Z429 u137 137),Z1532,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3821⟩,⟨(R Z617 u108 108),Z1799,Z2767,(R Z3967 u79 79)⟩,⟨Z1039,(R u101 Z1996 101),(R u121 Z2937 121),Z4080⟩⟩,⟨⟨(R u65 Z117 65),(R Z1338 u122 122),(R Z2352 u42 42),Z3488⟩,⟨Z488,(R u63 (R u32 Z1563 32) 63),(R (R (R Z2619 u52 52) u59 59) u179 179),Z3908⟩,⟨Z818,(R (R (R Z1843 u44 44) u52 52) u164 164),Z2802,Z3989⟩,⟨(R u21 Z1077 21),Z2030,(R (R Z3099 u108 108) u122 122),Z4098⟩⟩,⟨⟨Z176,(R u91 Z1428 91),(R u63 Z2399 63),Z3557⟩,⟨Z516,(R u101 (R u65 Z1692 65) 101),Z2679,Z3927⟩,⟨(R Z904 u20 20),(R u101 Z1890 101),(R Z2856 u127 127),Z4008⟩,⟨(R u21 Z1130 21),Z2060,(R (R (R Z3179 u58 58) u64 64) u190 190),Z4128⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4134,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u21 Z1144 21),(R u121 (R u106 Z2096 106) 121),Z3193⟩,⟨Z181,(R Z1446 u96 96),Z2409,Z3644⟩,⟨Z530,Z1724,Z2684,Z3933⟩,⟨Z923,(R u101 (R Z1904 u69 69) 101),Z2875,Z4014⟩⟩,⟨⟨⟨Z35,Z4152,Z35,Z35⟩,Z1221,(R (R (R Z2193 u44 44) u59 59) u171 171),(R (R Z3313 u96 96) u127 127)⟩,⟨Z353,Z1506,(R Z2486 u108 108),Z3743⟩,⟨(R (R (R (R Z590 u16 16) u28 28) u44 44) u140 140),Z1773,(R u37 (R u21 Z2716 21) 37),Z3953⟩,⟨Z972,(R u37 Z1960 37),Z2910,Z4038⟩⟩,⟨⟨(R u65 Z71 65),Z1296,(R u101 Z2320 101),Z3378⟩,⟨(R u65 Z447 65),Z1545,(R Z2588 u122 122),Z3866⟩,⟨(R (R Z670 u69 69) u79 79),Z1811,Z2776,(R Z3973 u79 79)⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2017,(R u121 Z2942 121),Z4087⟩⟩,⟨⟨Z139,(R u91 Z1375 91),(R u63 Z2385 63),Z3505⟩,⟨Z497,(R (R u32 (R (R Z1627 u16 16) u28 28) 32) u160 160),Z2641,Z3913⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z1866 u108 108),Z2812,Z3994⟩,⟨(R u21 Z1083 21),Z2043,Z3105,Z4106⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4138,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u85 Z1166 85),(R u106 Z2152 106),(R (R Z3210 u110 110) u122 122)⟩,⟨Z185,(R u85 Z1478 85),Z2435,Z3661⟩,⟨Z542,(R u106 Z1749 106),Z2688,Z3937⟩,⟨Z929,(R u37 Z1908 37),(R (R (R Z2885 u52 52) u64 64) u184 184),(R Z4022 u20 20)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4158,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u57 Z1242 57),(R Z2218 u108 108),Z3318⟩,⟨Z404,(R u32 Z1513 32),(R u121 Z2516 121),Z3752⟩,⟨Z597,Z1785,(R u101 (R u85 Z2742 85) 101),Z3957⟩,⟨Z1018,(R u37 Z1971 37),(R u57 Z2925 57),Z4043⟩⟩,⟨⟨(R u1 Z91 1),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2333,Z3420⟩,⟨Z462,(R Z1550 u96 96),(R Z2593 u122 122),(R Z3897 u79 79)⟩,⟨Z709,Z1818,Z2791,(R Z3977 u79 79)⟩,⟨(R u85 Z1065 85),Z2022,(R u121 Z3027 121),Z4091⟩⟩,⟨⟨Z152,(R u91 Z1390 91),Z2389,Z3521⟩,⟨(R u106 Z501 106),(R (R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64) u160 160),Z2645,Z3918⟩,⟨(R u85 (R u65 Z862 65) 85),(R Z1870 u108 108),(R u63 Z2824 63),Z4000⟩,⟨(R u85 Z1106 85),Z2049,(R u63 (R u57 Z3117 57) 63),Z4110⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4143,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u32 Z1190 32),(R (R (R u106 Z2168 106) u110 110) u122 122),(R (R (R u63 (R Z3232 u59 59) 63) u64 64) u191 191)⟩,⟨Z191,(R u85 Z1488 85),(R (R (R (R Z2460 u16 16) u44 44) u64 64) u176 176),Z3668⟩,⟨(R u91 Z554 91),Z1754,Z2692,Z3942⟩,⟨Z934,(R Z1931 u166 166),Z2893,(R Z4027 u20 20)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4165,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u121 Z1268 121),Z2222,Z3323⟩,⟨(R u1 Z417 1),Z1518,Z2560,Z3816⟩,⟨(R Z614 u108 108),Z1796,Z2764,(R Z3962 u79 79)⟩,⟨Z1036,(R u101 Z1985 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4047⟩⟩,⟨⟨(R u1 Z103 1),Z1328,Z2345,Z3441⟩,⟨(R Z481 u42 42),(R u63 (R u32 Z1557 32) 63),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3904⟩,⟨(R (R Z745 u16 16) u143 143),Z1831,Z2796,(R Z3982 u20 20)⟩,⟨(R u85 Z1073 85),Z2027,(R u121 (R u91 Z3040 91) 121),Z4095⟩⟩,⟨⟨Z172,(R u91 Z1422 91),(R u63 Z2394 63),Z3546⟩,⟨Z506,(R u37 (R u1 Z1672 1) 37),Z2676,(R Z3922 u20 20)⟩,⟨Z883,(R u37 Z1882 37),Z2839,Z4004⟩,⟨(R u85 Z1111 85),Z2055,(R u121 Z3150 121),Z4125⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4148,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u32 Z1202 32),Z2183,Z3301⟩,⟨Z291,Z1500,(R (R Z2482 u108 108) u110 110),Z3692⟩,⟨Z567,Z1761,Z2697,Z3948⟩,⟨Z968,(R u101 Z1938 101),Z2905,(R Z4031 u20 20)⟩⟩,⟨⟨(R u65 Z67 65),(R u121 Z1280 121),(R u37 Z2284 37),Z3328⟩,⟨(R u65 Z434 65),Z1533,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3823⟩,⟨(R Z639 u5 5),Z1800,Z2768,(R Z3968 u79 79)⟩,⟨Z1040,(R u101 Z1998 101),(R u121 Z2938 121),Z4083⟩⟩,⟨⟨(R u65 Z118 65),(R Z1339 u122 122),(R Z2354 u42 42),Z3491⟩,⟨(R u106 Z489 106),(R u63 Z1569 63),Z2626,Z3909⟩,⟨Z821,(R (R (R Z1844 u44 44) u52 52) u164 164),Z2803,Z3990⟩,⟨(R u21 Z1078 21),Z2031,(R Z3100 u122 122),Z4099⟩⟩,⟨⟨Z177,(R u91 Z1429 91),Z2400,Z3613⟩,⟨Z517,(R u101 (R u65 Z1698 65) 101),Z2680,Z3928⟩,⟨(R Z906 u20 20),(R u101 Z1891 101),Z2859,Z4009⟩,⟨(R u21 Z1131 21),Z2064,(R (R (R Z3180 u58 58) u64 64) u190 190),Z4129⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4135,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1156 85),(R u121 (R u106 Z2100 106) 121),(R (R Z3205 u110 110) u122 122)⟩,⟨Z182,(R u21 Z1449 21),Z2413,Z3645⟩,⟨(R Z533 u27 27),Z1728,Z2685,Z3934⟩,⟨Z924,Z1905,(R (R (R Z2880 u52 52) u64 64) u184 184),(R Z4017 u20 20)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4154,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1227,(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R Z3314 u96 96) u127 127)⟩,⟨(R (R Z374 u16 16) u136 136),Z1507,(R (R Z2487 u108 108) u110 110),Z3746⟩,⟨(R (R (R (R Z591 u16 16) u28 28) u44 44) u140 140),Z1774,(R u37 (R u21 Z2719 21) 37),Z3954⟩,⟨(R u91 Z980 91),(R u37 Z1961 37),Z2911,Z4040⟩⟩,⟨⟨Z88,Z1305,(R u101 Z2322 101),Z3388⟩,⟨Z455,Z1546,(R Z2589 u122 122),Z3868⟩,⟨Z671,Z1813,Z2777,(R Z3974 u79 79)⟩,⟨(R u85 Z1060 85),Z2019,(R u121 Z2943 121),Z4088⟩⟩,⟨⟨Z141,(R u91 Z1384 91),Z2386,Z3506⟩,⟨(R u106 Z498 106),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),Z2642,Z3914⟩,⟨(R u21 (R u1 Z842 1) 21),Z1867,(R u63 Z2814 63),Z3997⟩,⟨(R u21 Z1085 21),Z2045,(R u63 (R u57 Z3106 57) 63),Z4107⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4139,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1168 85),(R (R (R (R u106 Z2164 106) u108 108) u110 110) u122 122),(R u63 Z3226 63)⟩,⟨Z186,(R u85 Z1481 85),Z2437,Z3663⟩,⟨(R u91 Z546 91),Z1750,Z2689,Z3938⟩,⟨Z930,(R u37 Z1910 37),Z2887,(R Z4024 u20 20)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4159,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u57 Z1245 57),(R Z2219 u108 108),Z3319⟩,⟨Z405,(R u32 Z1514 32),Z2537,Z3753⟩,⟨Z603,Z1787,(R u101 (R u85 Z2745 85) 101),Z3958⟩,⟨Z1019,(R u37 Z1972 37),(R u57 Z2926 57),Z4044⟩⟩,⟨⟨(R u1 Z92 1),(R (R (R Z1314 u28 28) u58 58) u154 154),Z2339,Z3424⟩,⟨Z470,(R Z1552 u96 96),Z2594,Z3899⟩,⟨(R Z719 u110 110),Z1819,Z2792,(R Z3978 u79 79)⟩,⟨(R u85 Z1066 85),Z2023,(R u121 Z3028 121),Z4092⟩⟩,⟨⟨Z156,(R u91 Z1391 91),(R u63 Z2390 63),Z3524⟩,⟨(R u106 Z503 106),(R (R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64) u160 160),Z2646,(R Z3919 u79 79)⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 Z1873 37),(R u63 Z2826 63),Z4001⟩,⟨(R u85 Z1107 85),Z2051,(R u63 (R u57 Z3118 57) 63),Z4111⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4144,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u32 Z1191 32),(R (R (R (R u106 Z2169 106) u108 108) u110 110) u122 122),(R (R (R u63 (R Z3233 u59 59) 63) u64 64) u191 191)⟩,⟨(R Z272 u5 5),(R u85 Z1490 85),(R (R (R (R Z2461 u16 16) u44 44) u64 64) u176 176),Z3670⟩,⟨(R u91 Z558 91),(R u106 Z1755 106),Z2693,(R Z3943 u20 20)⟩,⟨Z936,(R u101 Z1932 101),Z2896,(R Z4028 u20 20)⟩⟩,⟨⟨(R u65 Z63 65),(R u121 Z1271 121),Z2276,Z3325⟩,⟨(R u1 Z420 1),Z1519,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3817⟩,⟨(R Z615 u108 108),Z1797,Z2765,(R (R Z3963 u20 20) u79 79)⟩,⟨Z1037,(R u101 Z1986 101),(R u121 Z2935 121),Z4048⟩⟩,⟨⟨(R u1 Z104 1),(R Z1336 u122 122),Z2349,Z3445⟩,⟨(R Z484 u42 42),(R u32 Z1561 32),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3905⟩,⟨Z814,(R (R (R Z1839 u44 44) u52 52) u164 164),Z2797,Z3983⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2028,(R u121 (R u91 Z3041 91) 121),Z4096⟩⟩,⟨⟨Z173,(R u91 Z1423 91),Z2395,Z3547⟩,⟨Z512,(R u37 (R u1 Z1677 1) 37),Z2677,Z3923⟩,⟨Z901,(R u37 (R Z1888 u5 5) 37),Z2842,Z4006⟩,⟨Z1128,Z2056,(R Z3155 u127 127),Z4126⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4149,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1205 u20 20),Z2185,Z3302⟩,⟨(R Z295 u69 69),(R u32 Z1501 32),(R (R Z2483 u108 108) u110 110),Z3694⟩,⟨(R (R (R Z586 u16 16) u28 28) u140 140),Z1765,Z2699,Z3949⟩,⟨Z969,(R Z1957 u110 110),Z2906,(R Z4032 u20 20)⟩⟩,⟨⟨(R u65 Z68 65),Z1288,(R Z2299 u173 173),Z3351⟩,⟨(R u65 Z437 65),Z1536,Z2579,Z3824⟩,⟨(R Z642 u5 5),Z1801,Z2769,(R Z3969 u79 79)⟩,⟨Z1041,(R u101 Z2000 101),(R u121 Z2939 121),Z4084⟩⟩,⟨⟨(R u65 Z128 65),(R Z1340 u122 122),(R Z2355 u42 42),Z3495⟩,⟨(R u106 Z492 106),(R u63 Z1573 63),Z2630,Z3910⟩,⟨(R (R Z824 u79 79) u96 96),Z1845,Z2804,Z3991⟩,⟨(R u21 Z1079 21),Z2033,(R (R Z3101 u108 108) u122 122),Z4100⟩⟩,⟨⟨Z178,(R u91 Z1430 91),(R u63 Z2401 63),Z3632⟩,⟨Z519,(R u101 (R u65 Z1703 65) 101),Z2681,Z3930⟩,⟨Z920,(R u101 Z1894 101),Z2862,Z4010⟩,⟨(R u21 Z1133 21),(R u57 Z2076 57),(R (R (R Z3181 u58 58) u64 64) u190 190),Z4130⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
