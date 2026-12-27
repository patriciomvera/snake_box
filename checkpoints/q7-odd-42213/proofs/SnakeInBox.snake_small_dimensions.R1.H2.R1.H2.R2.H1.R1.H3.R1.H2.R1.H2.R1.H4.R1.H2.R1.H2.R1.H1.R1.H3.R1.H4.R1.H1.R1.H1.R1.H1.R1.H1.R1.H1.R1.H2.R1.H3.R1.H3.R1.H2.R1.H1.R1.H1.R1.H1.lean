import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s2753631 : Store4 := (node (node (node (node (node (lf 57349) (lf 32988906012692) (lf 68725987057755) (lf 3195179)) (node (lf 7674638247921714299016) (lf 8523358271) (lf 1013431976446263456) (lf 3195235)) (node (lf 55528357404677) (lf 14564335813) (lf 1648378493358686254) (lf 125357211287616)) (node (lf 4094009381) (lf 6107603027) (lf 68727664902204) (lf 4094009381))) (node (node (lf 9463472261) (lf 4161159206) (lf 139103322218701) (lf 3326269)) (node (lf 5704425477) (lf 35738221944865) (lf 486445941139210276) (lf 3309935)) (node (lf 2751782919) (lf 5436448837) (lf 130857723101360) (lf 138552827412566)) (node (lf 3154436111) (lf 50583239802948) (lf 69827176415294) (lf 3154436111))) (node (node (lf 11208302727) (lf 4228341811) (lf 123710025195735) (lf 3260743)) (node (lf 14429642887) (lf 55531042021381) (lf 495453140528185382) (lf 1376296)) (node (lf 57727112241189) (lf 7449747535) (lf 2056371) (lf 139654889193596)) (node (lf 35737416605737) (lf 47834259308566) (lf 3350935) (lf 35737416605737))) (node (node (lf 11342585993) (lf 11658900736126696767532) (lf 1843297) (lf 3195219)) (node (lf 999903581619568782) (lf 1468229558850871302) (lf 59930162339885) (lf 125355600674856)) (node (lf 828759099802173604) (lf 53331750395921) (lf 8523849851) (lf 828759099802173604)) (node (lf 11879686289) (lf 16711885013) (lf 3195163) (lf 11879686289)))) (node (node (node (lf 1106053) (lf 103916265447573) (lf 68725987057741) (lf 3326251)) (node (lf 3422724115) (lf 11732696719620923932718) (lf 194620404039779) (lf 3228009)) (node (lf 10773348927599370608644) (lf 114362498449544) (lf 16040911023) (lf 139650862661696)) (node (lf 12685025453) (lf 12470404365078758055954) (lf 139104127525053) (lf 12685025453))) (node (node (lf 11074183301) (lf 106115288703145) (lf 1135028616763703500) (lf 3277119)) (node (lf 117110136283283) (lf 35738154827808) (lf 1062975421309026468) (lf 3219847)) (node (lf 6912598055) (lf 7315497029) (lf 1007699) (lf 136354475212896)) (node (lf 4058562945784431820814) (lf 121510599237781) (lf 1148555360443547838) (lf 4058562945784431820814))) (node (node (lf 13356032135) (lf 12819341499) (lf 140202833862871) (lf 3195211)) (node (lf 2214764553) (lf 15369609413) (lf 1071983720075411622) (lf 1753174)) (node (lf 26940786647049) (lf 6375989263) (lf 1126035161941164210) (lf 26940786647049)) (node (lf 11215908654132681343016) (lf 9076798002144061571222) (lf 3178765) (lf 11215908654132681343016))) (node (node (lf 1215997189231337478) (lf 139101174472891) (lf 53332622934096) (lf 3342675)) (node (lf 6510092321) (lf 13893165191) (lf 16980484325) (lf 139649252048936)) (node (lf 828759099802157192) (lf 1712335) (lf 8523833403) (lf 828759099802157192)) (node (lf 12953460881) (lf 6376104027) (lf 3293473) (lf 12953460881)))) (node (node (node (lf 2483101701) (lf 846777897163571348) (lf 12839492374438441861196) (lf 3260721)) (node (lf 3025491222364862709779) (lf 140200686117039) (lf 59930162520133) (lf 3244397)) (node (lf 125906229469349) (lf 647245) (lf 140203773452495) (lf 126458065109076)) (node (lf 12684992653) (lf 14698602707) (lf 1139548160517701820) (lf 12684992653))) (node (node (lf 4764803079) (lf 105565532881064) (lf 53332690001999) (lf 3178821)) (node (lf 188435) (lf 106115288670369) (lf 61029942616135) (lf 105562780467216)) (node (lf 127005338443943) (lf 14027432133) (lf 679987) (lf 136354743648356)) (node (lf 12819226791) (lf 972894631594852500) (lf 3162371) (lf 12819226791))) (node (node (lf 1140924421) (lf 35738222026805) (lf 17114603743) (lf 3342667)) (node (lf 2147647496) (lf 125908377247941) (lf 57731273498665) (lf 2031736)) (node (lf 468400752277372936) (lf 14966972615) (lf 17114783975) (lf 468400752277372936)) (node (lf 11879702697) (lf 123709622509781) (lf 3162383) (lf 11879702697))) (node (node (lf 11745239183) (lf 139101174472877) (lf 123710025212121) (lf 3342685)) (node (lf 15101075617) (lf 127008023109831) (lf 16980484269) (lf 125356405981236)) (node (lf 163831125229612) (lf 1712333) (lf 16980598971) (lf 163831125229612)) (node (lf 3557187603) (lf 6376087635) (lf 3260709) (lf 3557187603)))) (node (node (node (lf 2483200005) (lf 4228276263) (lf 139103322218715) (lf 3195197)) (node (lf 3556941843) (lf 1581121) (lf 59930162274341) (lf 3162479)) (node (lf 810742502202318980) (lf 1695949) (lf 15906513073) (lf 123159664394326)) (node (lf 4228259887) (lf 51132995625029) (lf 69827243532351) (lf 4228259887))) (node (node (lf 4764917767) (lf 1531963) (lf 69825364418639) (lf 3293509)) (node (lf 712727) (lf 869299194036617376) (lf 61029808136231) (lf 126453501706256)) (node (lf 126455515504774) (lf 15906480325) (lf 2023635) (lf 138553901154406)) (node (lf 1450033) (lf 52232641470535) (lf 3252619) (lf 1450033))) (node (node (lf 9731907719) (lf 68723839311925) (lf 140202699579599) (lf 3260753)) (node (lf 12819112091) (lf 56630687948871) (lf 1621361843598311464) (lf 105564391079976)) (node (lf 97318121808009) (lf 16040714383) (lf 16712122584) (lf 97318121808009)) (node (lf 106114751766697) (lf 136904298930391) (lf 3178773) (lf 106114751766697))) (node (node (lf 44533509398537) (lf 1564735) (lf 1013431976714764496) (lf 3277151)) (node (lf 29139809902597) (lf 14027382981) (lf 1957999) (lf 139650057355316)) (node (lf 1417261) (lf 15101206673) (lf 2072701) (lf 1417261)) (node (lf 12148170899) (lf 14832853147) (lf 3227943) (lf 12148170899))))) (node (node (node (node (lf 155653) (lf 29140413874196) (lf 68725718605909) (lf 3244331)) (node (lf 7674638256168252850316) (lf 69823350956079) (lf 1013430876934635680) (lf 3228003)) (node (lf 55528894275589) (lf 14564335753) (lf 1648386740299874350) (lf 126456722931776)) (node (lf 7315234853) (lf 5704933395) (lf 68727664771132) (lf 7315234853))) (node (node (lf 10000343173) (lf 4161159190) (lf 139103053717709) (lf 3162431)) (node (lf 5704687637) (lf 35738289143856) (lf 129757741859012) (lf 3342703)) (node (lf 6912548903) (lf 6241787981) (lf 15973613744) (lf 139652339056726)) (node (lf 7449468967) (lf 50583239802900) (lf 69826371108926) (lf 7449468967))) (node (node (lf 13355786375) (lf 4228341787) (lf 140202833862875) (lf 3293511)) (node (lf 2214780949) (lf 1459212463857246212) (lf 131407143297191) (lf 1474612)) (node (lf 26940786663433) (lf 6375989319) (lf 1859795) (lf 26940786663433)) (node (lf 26941055115281) (lf 51682885550102) (lf 3178761) (lf 26941055115281))) (node (node (lf 1207006484530069517) (lf 11658900734477227950124) (lf 53332690051153) (lf 3227987)) (node (lf 1318945) (lf 1468229559387742214) (lf 1639378441399468076) (lf 126455112319016)) (node (lf 792726454291169416) (lf 1513254010252525584) (lf 8389615707) (lf 792726454291169416)) (node (lf 106114751733905) (lf 16711950553) (lf 3244315) (lf 106114751733905)))) (node (node (node (lf 1204359) (lf 101716973625493) (lf 68725718556749) (lf 3178801)) (node (lf 5570207763) (lf 12953575611) (lf 15504023779) (lf 3342697)) (node (lf 99517413531813) (lf 118760544960648) (lf 17114718415) (lf 117661971955796)) (node (lf 15906250925) (lf 14430150867) (lf 139105000063196) (lf 15906250925))) (node (node (lf 13221798021) (lf 136902151184565) (lf 1826911) (lf 3309887)) (node (lf 117110136283269) (lf 106115691421881) (lf 129757741613220) (lf 3309947)) (node (lf 6912532487) (lf 7315628109) (lf 1007667) (lf 138553498501216)) (node (lf 11879702695) (lf 121510330671253) (lf 1148555359906676926) (lf 11879702695))) (node (node (lf 1122313) (lf 12685107355) (lf 15101321431) (lf 3244363)) (node (lf 2147663892) (lf 15369674949) (lf 1108012517094375590) (lf 1835104)) (node (lf 216195324652584968) (lf 7449731087) (lf 17114800375) (lf 216195324652584968)) (node (lf 11215841098488869093392) (lf 9076770979996205891734) (lf 3195149) (lf 11215841098488869093392))) (node (node (lf 1216014783430647814) (lf 139100906021045) (lf 53332622934048) (lf 3178845)) (node (lf 53330676293649) (lf 15503909063) (lf 15906676941) (lf 105565196386356)) (node (lf 385069) (lf 15101206735) (lf 13946306041455445753914) (lf 385069)) (node (lf 1466419) (lf 6241869907) (lf 3326241) (lf 1466419)))) (node (node (node (lf 4630585349) (lf 828761849185206420) (lf 12839492372788973043788) (lf 3309873)) (node (lf 10134659219) (lf 17114341567) (lf 59930162520101) (lf 3260781)) (node (lf 125905424130181) (lf 745549) (lf 140203773452463) (lf 136353669906516)) (node (lf 15906349229) (lf 14430134419) (lf 139104060407996) (lf 15906349229))) (node (node (lf 1543626759) (lf 136352328261812) (lf 69825498701911) (lf 3195205)) (node (lf 5838659603) (lf 869299194305118384) (lf 57731273252903) (lf 116557896908816)) (node (lf 127004935774343) (lf 14832771277) (lf 67076786634802) (lf 138553766936676)) (node (lf 16040452263) (lf 990909030104334484) (lf 3187075) (lf 16040452263))) (node (node (lf 2751537157) (lf 68723839311931) (lf 140202699612375) (lf 3178833)) (node (lf 155037179535378) (lf 125908377182341) (lf 66527500754985) (lf 2064508)) (node (lf 468400752277356552) (lf 16040714439) (lf 17114783959) (lf 468400752277356552)) (node (lf 106114751783057) (lf 14564384981) (lf 3211535) (lf 106114751783057))) (node (node (lf 13892722831) (lf 139100905971885) (lf 123710025212065) (lf 3162463)) (node (lf 1351717) (lf 118211393151111) (lf 15906480301) (lf 126455917625396)) (node (lf 1433773) (lf 15101206733) (lf 17114816731) (lf 1433773)) (node (lf 483379) (lf 8255168603) (lf 3309861) (lf 483379)))) (node (node (node (lf 4630683653) (lf 4228276247) (lf 139103053766869) (lf 3244349)) (node (lf 5704425491) (lf 35738356260913) (lf 486445941139456068) (lf 3211631)) (node (lf 1026915284316102788) (lf 1794255) (lf 15973843152) (lf 125358687682646)) (node (lf 3288719375) (lf 51132995624981) (lf 69826438225983) (lf 3288719375))) (node (node (lf 4765048839) (lf 4228358203) (lf 12913153249393756520526) (lf 3342661)) (node (lf 5838659603) (lf 869298094524989600) (lf 495453140528414790) (lf 136349106503696)) (node (lf 1384489) (lf 15906611405) (lf 2023603) (lf 139653412798566)) (node (lf 35737416622121) (lf 52232641372183) (lf 3260675) (lf 35737416622121))) (node (node (lf 11342520455) (lf 68723839311917) (lf 14967038159) (lf 3293521)) (node (lf 12819112087) (lf 47834057990151) (lf 1941613) (lf 116559507521576)) (node (lf 101716168319113) (lf 8781650092566125265038) (lf 16712122552) (lf 101716168319113)) (node (lf 11879686313) (lf 16711885015) (lf 3195157) (lf 11879686313))) (node (node (lf 1771031555610981269512) (lf 4362592315) (lf 8302034753247350751392) (lf 3293535)) (node (lf 55528894308389) (lf 14564253893) (lf 69826438291535) (lf 116561118134336)) (node (lf 3288703013) (lf 1712273) (lf 68727732019293) (lf 3288703013)) (node (lf 1482805) (lf 9224371956933029675162) (lf 3309863) (lf 1482805))))) (node (node (node (node (lf 155655) (lf 32988905898004) (lf 53332555767885) (lf 3260715)) (node (lf 7674638256168252850312) (lf 8523341883) (lf 1859683) (lf 3342691)) (node (lf 10773132750418941878276) (lf 118761216065732) (lf 17114718439) (lf 136352327729216)) (node (lf 7315365933) (lf 6107619411) (lf 563017030879117372) (lf 7315365933))) (node (node (lf 11074084997) (lf 3355754518) (lf 1008927827197329612) (lf 3211583)) (node (lf 46732801122309) (lf 35738289143840) (lf 129757741858980) (lf 3252619)) (node (lf 56627600613383) (lf 7315529805) (lf 15839396016) (lf 125359358771296)) (node (lf 4228243471) (lf 46734747664404) (lf 1148555360443678942) (lf 4228243471))) (node (node (lf 13355835527) (lf 8254906427) (lf 15101321435) (lf 3342663)) (node (lf 1543675913) (lf 1459221259950268420) (lf 1108016365720846534) (lf 1572928)) (node (lf 57727649128487) (lf 7449731143) (lf 1859763) (lf 57727649128487)) (node (lf 35737416605713) (lf 9076798002144061571270) (lf 3227913) (lf 35737416605713))) (node (node (lf 1207006484530044932) (lf 11658900736126696718380) (lf 53332690051105) (lf 3277139)) (node (lf 4362346513) (lf 14430101703) (lf 1639370194458083372) (lf 136350717116456)) (node (lf 828755251310133384) (lf 1513262256791076880) (lf 8389615675) (lf 828755251310133384)) (node (lf 12953460905) (lf 1117015867454570708) (lf 3277083) (lf 12953460905)))) (node (node (node (lf 9798992004) (lf 103915996881045) (lf 12839366271999406669900) (lf 3211569)) (node (lf 1812127763) (lf 140200686117051) (lf 15436906723) (lf 3178861)) (node (lf 95119098552453) (lf 118761216065672) (lf 17114718383) (lf 123159530176596)) (node (lf 12684992677) (lf 14698586323) (lf 139105000063164) (lf 12684992677))) (node (node (lf 1543577607) (lf 136901614280873) (lf 53332690034775) (lf 3326271)) (node (lf 98966046916740) (lf 106115691389089) (lf 1892455) (lf 1179664)) (node (lf 10847144907794660253702) (lf 6241755149) (lf 811091) (lf 139653010145376)) (node (lf 12819243183) (lf 990910679573217476) (lf 1148553160883421374) (lf 12819243183))) (node (node (lf 1140924423) (lf 9224227824150620029082) (lf 140202833862863) (lf 3260747)) (node (lf 1476558856) (lf 14295801989) (lf 1108016365720617126) (lf 1867876)) (node (lf 468400752277372964) (lf 4058707078566841466894) (lf 16712130791) (lf 468400752277372964)) (node (lf 11215908654132681342992) (lf 9076798002144061472918) (lf 3244301) (lf 11215908654132681342992))) (node (node (lf 9731956871) (lf 106115557138605) (lf 53332622835744) (lf 3277149)) (node (lf 1297089473536073744) (lf 14430036103) (lf 15906676909) (lf 116560312827956)) (node (lf 483373) (lf 14027448465) (lf 17114833147) (lf 483373)) (node (lf 434227) (lf 8255152219) (lf 3178789) (lf 434227)))) (node (node (node (lf 1409392645) (lf 846776247694688404) (lf 12839492374438441812044) (lf 3326257)) (node (lf 7748434236364146507923) (lf 17114325179) (lf 59930430971973) (lf 3309933)) (node (lf 125906229502117) (lf 745551) (lf 1144045712428351662) (lf 138552693194836)) (node (lf 1433647) (lf 14698569875) (lf 2089087) (lf 1433647))) (node (node (lf 2617368583) (lf 136351858458792) (lf 69825498701903) (lf 3227973)) (node (lf 188423) (lf 869299194305118368) (lf 61029808365607) (lf 117657408552976)) (node (lf 95668787273862) (lf 15906513101) (lf 2056439) (lf 139653278580836)) (node (lf 16040583343) (lf 990910679573102740) (lf 3195139) (lf 16040583343))) (node (node (lf 2751602697) (lf 68723570860085) (lf 14967070935) (lf 3211601)) (node (lf 155037179789339) (lf 1026937276964839556) (lf 66527500738601) (lf 2080894)) (node (lf 101716168335525) (lf 13893165199) (lf 16577781975) (lf 101716168335525)) (node (lf 12953460911) (lf 136903762043093) (lf 3244303) (lf 12953460911))) (node (node (lf 13892706439) (lf 864795044787683500) (lf 123710025179345) (lf 3211615)) (node (lf 29140078370853) (lf 127008023044231) (lf 139104127590573) (lf 136351522422836)) (node (lf 1532079) (lf 14027432081) (lf 17114816699) (lf 1532079)) (node (lf 417811) (lf 14967087323) (lf 3326245) (lf 417811)))) (node (node (node (lf 4630814725) (lf 3422871575) (lf 123709890928845) (lf 3277117)) (node (lf 46732801122323) (lf 35738356260897) (lf 486445941139456036) (lf 3244399)) (node (lf 1368103) (lf 14631420108) (lf 15973843120) (lf 126458199326806)) (node (lf 7449485359) (lf 46734814781461) (lf 69827176546398) (lf 7449485359))) (node (node (lf 9597689991) (lf 4094124083) (lf 12913288357932669026382) (lf 3211591)) (node (lf 5838659591) (lf 1613893) (lf 495453140528414758) (lf 138548129792016)) (node (lf 26940786663461) (lf 5436465223) (lf 2056419) (lf 138555109113976)) (node (lf 26941189333009) (lf 51682885648454) (lf 3293443) (lf 26941189333009))) (node (node (lf 9731907717) (lf 68723570810925) (lf 17114587351) (lf 3342673)) (node (lf 12819112079) (lf 56630687883271) (lf 68726792429645) (lf 117659019165736)) (node (lf 101716705222793) (lf 1712209) (lf 16711876792) (lf 101716705222793)) (node (lf 106114751766673) (lf 15101272277) (lf 3227925) (lf 106114751766673))) (node (node (lf 2951623176328392572936) (lf 69823350956091) (lf 1013431976714764448) (lf 3318163)) (node (lf 55528088969221) (lf 14564335815) (lf 69826438291503) (lf 117660629778496)) (node (lf 4094042157) (lf 1728595) (lf 68726792364093) (lf 4094042157)) (node (lf 33538661720085) (lf 1810525) (lf 3326247) (lf 33538661720085))))) (node (node (node (node (lf 141838207991812) (lf 103916265447589) (lf 68725987057749) (lf 3309867)) (node (lf 1543675923) (lf 8523341871) (lf 6913040483) (lf 3211625)) (node (lf 10773348923201055662084) (lf 972891882010476680) (lf 16040911055) (lf 138551351017536)) (node (lf 11879686309) (lf 5839151123) (lf 68726725247036) (lf 11879686309))) (node (node (lf 13221568645) (lf 4161060886) (lf 1135030266232520908) (lf 3244351)) (node (lf 10182981059645083369476) (lf 35738289045536) (lf 125909249589412) (lf 3187075)) (node (lf 3154436103) (lf 6241755205) (lf 1007715) (lf 126458870415456)) (node (lf 7449600047) (lf 50583239688212) (lf 1148555360443678910) (lf 7449600047))) (node (node (lf 13355901063) (lf 4501284810151336230938) (lf 123710025162959) (lf 3162443)) (node (lf 2214780937) (lf 14295867589) (lf 1108016365720846502) (lf 1736788)) (node (lf 57727112241161) (lf 7449862223) (lf 1728691) (lf 57727112241161)) (node (lf 35737416572945) (lf 8191327264458147414166) (lf 3326217) (lf 35737416572945))) (node (node (lf 112161729912964) (lf 106115557187765) (lf 53332555735073) (lf 3293523)) (node (lf 6509830161) (lf 15503843527) (lf 1639378441399271468) (lf 138549740404776)) (node (lf 828759099802173576) (lf 15101206735) (lf 8523833435) (lf 828759099802173576)) (node (lf 11879653521) (lf 1794139) (lf 3326235) (lf 11879653521)))) (node (node (node (lf 1409359877) (lf 846777897163571364) (lf 12839492374438441861204) (lf 3244337)) (node (lf 5570224147) (lf 12953575599) (lf 1876069) (lf 3195245)) (node (lf 125905692598437) (lf 118761216049288) (lf 16040714415) (lf 125358553464916)) (node (lf 15906218149) (lf 14295916691) (lf 139104999932092) (lf 15906218149))) (node (node (lf 2617319431) (lf 136902151184553) (lf 69825498701915) (lf 3350935)) (node (lf 1237015) (lf 106115557171361) (lf 57731273482279) (lf 98965710602256)) (node (lf 96218610196615) (lf 3984911095072614285324) (lf 811059) (lf 126459138850916)) (node (lf 16040468655) (lf 990910679573217428) (lf 9408965512754617893054) (lf 16040468655))) (node (node (lf 2751537159) (lf 1548349) (lf 15101321423) (lf 3293515)) (node (lf 2147663880) (lf 15369543813) (lf 66527500755045) (lf 1884262)) (node (lf 468396903785332744) (lf 14027448519) (lf 16712130775) (lf 468396903785332744)) (node (lf 106114751783081) (lf 9076798001593970114710) (lf 3260685) (lf 106114751783081))) (node (node (lf 113809185431687) (lf 139101174472885) (lf 53332488618016) (lf 3293533)) (node (lf 12953329809) (lf 15503777927) (lf 16980484301) (lf 123157382692916)) (node (lf 483375) (lf 15101206733) (lf 16980599003) (lf 483375)) (node (lf 3959857203) (lf 6241869851) (lf 3227941) (lf 3959857203)))) (node (node (node (lf 2483134469) (lf 846777897163456660) (lf 123709890978005) (lf 3178813)) (node (lf 1220629) (lf 17114325167) (lf 57731139018789) (lf 3342701)) (node (lf 125906229436549) (lf 181425459019852) (lf 16040960209) (lf 139652204838996)) (node (lf 3288719399) (lf 1744981) (lf 69827243663423) (lf 3288719399))) (node (node (lf 2617434119) (lf 136352328261800) (lf 69825364451415) (lf 3260741)) (node (lf 5838659591) (lf 869299194305052832) (lf 56631493189671) (lf 123154966773776)) (node (lf 126455112851590) (lf 14832738501) (lf 2023651) (lf 136354877866086)) (node (lf 8781505959783715618958) (lf 1761367) (lf 3227907) (lf 8781505959783715618958))) (node (node (lf 9740061023700435124228) (lf 35738221977645) (lf 17114587355) (lf 3244369)) (node (lf 14698373275) (lf 1630279) (lf 1621353597059760168) (lf 98967321215016)) (node (lf 101716705222823) (lf 16040845519) (lf 2039929) (lf 101716705222823)) (node (lf 11879702673) (lf 15101272279) (lf 3326223) (lf 11879702673))) (node (node (lf 13892968591) (lf 1135012671898730668) (lf 123710025113761) (lf 3244383)) (node (lf 55528357437477) (lf 1035945575865442438) (lf 1135037413527748780) (lf 138550545711156)) (node (lf 12483674284) (lf 1843409) (lf 16846119099) (lf 12483674284)) (node (lf 12550840499) (lf 16846135515) (lf 3211559) (lf 12550840499)))) (node (node (node (lf 2508919334607006007301) (lf 4228177943) (lf 139103322218709) (lf 3309885)) (node (lf 3556941829) (lf 35738356162593) (lf 468429893160960036) (lf 3285391)) (node (lf 3154452519) (lf 1679437) (lf 130857723101360) (lf 136353804124246)) (node (lf 4228243495) (lf 51132995510293) (lf 69827176546366) (lf 4228243495))) (node (node (lf 10134560903) (lf 8254890043) (lf 12913288357382577635406) (lf 3227975)) (node (lf 14429642899) (lf 55531042086981) (lf 468430992672604198) (lf 139647641436176)) (node (lf 22542605918217) (lf 6376005711) (lf 2056403) (lf 139654620758136)) (node (lf 35737416622097) (lf 51682885648406) (lf 3326211) (lf 35737416622097))) (node (node (lf 11342520453) (lf 11658630518499585720364) (lf 17114587343) (lf 3162451)) (node (lf 999887088542466190) (lf 1468220762757849094) (lf 68726792429613) (lf 123156577386536)) (node (lf 6789194545579406164104) (lf 53331750412305) (lf 2056315) (lf 6789194545579406164104)) (node (lf 12953460909) (lf 136904298930389) (lf 3277077) (lf 12953460909))) (node (node (lf 2951695233922430500872) (lf 4362592303) (lf 1013431976714698912) (lf 3342687)) (node (lf 55528894341157) (lf 14027382921) (lf 1648386740300070958) (lf 123158187999296)) (node (lf 7315267629) (lf 5839167571) (lf 68727664902236) (lf 7315267629)) (node (lf 32988906012708) (lf 53332555817045) (lf 3162411) (lf 32988906012708))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1d0e16c84310779 0x16823a2c0a30195 0xdfc1df47478ac2 0x15fc29483a08e93) (w 0xa3414881768e97 0x1d3629485a0851b 0x7b43a7c0a30401 0x12fc29782248ea3)) (q (w 0xa1c08f82208ea7 0x17b4301810702e2 0x16c42db85b30b72 0x15142634755800e) (w 0x2e406547578a76 0x19c03780808eb3 0x14fc2d2406f863a 0x14ac11140818a72))) (q (q (w 0x1d76222831c8eb7 0x14c41df475f889e 0x1d8e0f682228ec3 0xe8a3b2c56d0b15) (w 0x154c1e4476786fe 0xf1c29c83cc8ed3 0x1dae22382e5078f 0x2ac3b6c2cd0761)) (q (w 0x1bdc27486f08edf 0x1cac07887068ee3 0xa2c14781768ee7 0x1c141f086fa8eeb) (w 0x1de62b6858e8eef 0x1d923bdc50d036d 0x1aa4324477d89d2 0x19b434f86928eff)))) (q (q (q (w 0x1e061bb84788d27 0x15623c1c29702ed 0x11743b447858a9a 0x1e2617583ca8f0f) (w 0xeb23c5c5290b39 0x15b42c6478d858e 0x117417683cc8f1f 0xbb41e343cd8aa6)) (q (w 0x1e4e14085a08f23 0x1c923cac22d0ab9 0x1aa42f04797899e 0x1e6629d82108bc3) (w 0x8820ecc1d902ed 0xed20d0c1a50342 0x79415d41a5858e 0x1e760f682028f37))) (q (q (w 0x16323cfc4e90b25 0x19f432747a18a82 0x1e8e0b883170c0e 0x9c43d2c50d02ed) (w 0x79415947a784d2 0x1eae176800c8f53 0x163a3d6c50d0a39 0x170430447af84de)) (q (w 0xa34159460982e2 0x127a3d8c26f0216 0x15c40bb47b38a5e 0x1ede0c381768f6b) (w 0x156a3dcc54b0ab5 0x7940b447bb845a 0x1efe26d85928f7b 0x16823e0c37f0749))))) (q (q (q (q (w 0x13a428d47c38ace 0x1f1e21084788f8b 0xe923e4c4e90a39 0x181c0b847cb8a62) (w 0x1f361a985148c0f 0xc723e7c3390a35 0x120c1a883f5066e 0x79415c47d18902)) (q (w 0x13c40ed85248fa7 0x59e0f281668fab 0x8023ebc0fb0409 0xfdc2a447d983da) (w 0xd74025830e87ef 0x1f761fe85828fb7 0xa9a3efc5610b05 0xa0411047e18502))) (q (q (w 0x1f9616584a68fc7 0xc3a2a4c5770a91 0x160a3f3c2c706e2 0x9e411047e98a56) (w 0x1fb621983bc8fd7 0x1fbe18b877f0d35 0x14ac3c947f18a02 0x1fd621987e30fe7)) (q (w 0x16da3fbc56d0b49 0x1c30187f98d4a 0x9ac13981768ff7 0x1c3fc864a8ffb) (w 0x136c2c047f9862e 0x20060f681fe8fff 0x1272401c6a50c95 0x7b411048058a4e)))) (q (q (q (w 0x16fe2e085be900f 0xe9a04ac1f90129 0x136c2bf45c1812e 0xe84296849a9013) (w 0xe8415e84a29017 0x203e07d814c901b 0x882408c281100d 0x3cc10148138a56)) (q (w 0x205e12c8582902b 0x148a40cc45d0b49 0x3a4235481b85fa 0x207e27584a2903b) (w 0xada410c0a30745 0x13cc18e4823849e 0x2096291851d069e 0x209e291818b0a35))) (q (q (w 0x13da1eac3d50ab1 0x4d2414c51b104e 0x156c40d81ab02ae 0x130c2a680490ab2) (w 0x130e2ba817682af 0x10cc40dc0b90785 0x20b622a83c89057 0x15fa417c35d08dd)) (q (w 0x202425248318ac2 0x20d612c87509067 0x16de2dc85b7000d 0xaca2dcc5310745) (w 0x80a41bc1b10356 0x15406745b98b72 0x20ee05782269073 0x1a8a2a4c3910a91)))))) (q (q (q (q (q (w 0x2bc065483d8c12 0x2106194857e907f 0x167a421c13102ed 0x28c3ce484584f2) (w 0x1fee3fd8170908f 0x802424c55f0afd 0x964051884b8a56 0x180c0b84817902e)) (q (w 0x213629782208c07 0x213e1d185290afd 0x126a428c52b0afd 0x38c06848538a4e) (w 0x192e325831690ab 0x160a42bc26702ed 0x216e1d088598a52 0x80a42ec4e90949))) (q (q (w 0x28c101485f8f96 0x218e117855a90c3 0x852432c0a30d85 0x13d4252486783d6) (w 0x21ae2a6855a90d3 0x1682436c0e90d89 0x16c4003486f8a56 0x2e41e045b18b66)) (q (w 0x101c05187668b67 0x21ce1bf85b290e3 0x21d62b984570b5d 0x33a43bc42b08d5) (w 0x15b42d34879816a 0x21f613c822690f7 0x20f243fc37f0781 0x16840d3850104fa)))) (q (q (q (w 0x7b411248818b3a 0x221602580ce9107 0x892443c0490269 0xb5c444c3c10a62) (w 0xb4c253488b8172 0x223e219846a911b 0x1ffa448c09f01a1 0x1fa4100489384b2)) (q (w 0x225e05c8888912b 0x147a3c3c0af0f0d 0xf842ac48998372 0x22760f582129137) (w 0x19d244fc4070b05 0x10fc3bfc3170efe 0x215e13688569143 0x11fa451c4db0b0d))) (q (q (w 0x812452c3fd01c6 0x11ea453c0fb0146 0xaf41da48a98896 0x22b6297849c9157) (w 0xcd428e48af8406 0x14b425d48b18a46 0x77414648b38782 0x83a45ac2b50576)) (q (w 0x62c2c68541030e 0x22e60388084916f 0x22ee2a6848b0995 0x22f61c884410789) (w 0xaea45fc4510b51 0x1aa431948c183be 0x1e8a461c6550c67 0xc3a462c4fb09fa))))) (q (q (q (q (w 0xf8c2ae48c786ee 0x230613688c09193 0x1084465c36f0905 0xaec0ef8774919b) (w 0x111c24048cf856a 0x7743ba48d186d6 0x6da469c2b50576 0x13a42c641b780e2)) (q (w 0x1ede0d687b691ab 0x1eda46bc0430995 0xaec108821703ee 0x236629e85a68f6f) (w 0x120a46dc5050b49 0xddc29148dd866a 0x16fe2df800691bf 0x212470c5550995))) (q (q (w 0x121c25e48e380da 0x239e24384be91cb 0xc32474c4c30b4d 0x1dd415c48eb86ee) (w 0x107c1d748ed81e2 0x9c4134817691df 0x23ce24584c491e3 0x130a47ac5610b3d)) (q (w 0x23de2d685a90a1a 0x157c11182790b51 0x200c31a48f98a56 0x16a231ac2c5062e) (w 0x200e2618177052a 0x1ede13787b70569 0x16ae2d585350b59 0xf522d6c3d70ed5)))) (q (q (q (w 0x3041e643d58a9e 0x1dae13988b6879b 0x1a45bc0ef11a5 0x16d400345bd8b7a) (w 0x1e2dd80068b6b 0x5c22ddc5ff02e1 0x18140b845ff8c02 0x1806323831682e3)) (q (w 0xc5a302c649062d 0x193c18b46478c9a 0xc5e32883168c93 0xe22326c6670711) (w 0x19941c4464f8cc6 0x198e33483888ca3 0xe22330c6610711 0x1a0c24443898cbe))) (q (q (w 0x199634284888cbf 0x15aa244c6810911 0x1a9c311456b8d56 0x174635385d08c47) (w 0x1a62333c6a70ce5 0x1a9c2dd46698d4e 0x180635386008b77 0x172a1c4c6a70711)) (q (w 0x1aa42ed45cb8d52 0x186635486188bb7 0x16d2339c6a90d1d 0x1aa42ff45b58d52) (w 0x181635486048bff 0x1222330c6a90cc1 0x1a942e244898d52 0x177635285dc8b8b))))))) (q (q (q (q (q (q (w 0x17e22f7c6a50bdd 0x1a9431f45f98d4a 0x1a0635286888c7f 0x197a327c6a50c9d) (w 0x1a7c2f8465f8d4a 0x18de34f86368be3 0x18422e7c69f0b9d 0x1a7c32046118d3e)) (q (w 0x196634f86588c83 0x5c2003c69f000d 0x1a7c32341718d3e 0x17a633e85e88c8f) (w 0x190a31cc67d0c71 0x19f432d46438cfa 0x19be33e866e8cb7 0x16f233dc67d0cf5))) (q (q (w 0x19f432445bd8cfa 0x193633e864c8c93 0x175a316c62f0c59 0x18bc2fa45d78c5e) (w 0x179e31785e68beb 0x171a2fec62f0bf9 0x18bc31045c78c5e 0x17ae31785ea8c43)) (q (w 0x1ec230ac62f0c29 0x24037462f8452 0x19f607d88ae80df 0x7fa341c50b0639) (w 0xc72342c0fb0f66 0x7bc3fd4689889a 0x80407c868f83e2 0xb2c1874699840a)))) (q (q (q (w 0x110c344469f86ee 0x1a9e0c9858e8d4b 0x1b0a354c5050a39 0xdac23c46ab84b2) (w 0x1ece27c859e8f63 0xec2457c1eb0445 0xa410748d387a6 0x1274293857e91f7)) (q (w 0xe0c1c087f891fb 0x22b6456822291ff 0x802480c42b079d 0x15b42d449038f96) (w 0x7740e98176920b 0x241e05885b683bb 0xa140a680f70c0d 0x1f0a484c287043e))) (q (q (w 0x87c06647c3885e 0x234069490b82a2 0x3340a18226811b 0x243e09188e4921b) (w 0x2446067821f02a1 0x163a489c0b10ff1 0x7cc3fd49158abe 0x48404d87fa922f)) (q (w 0x54448580f701fa 0x16f4484490b82a6 0x32c029804f0162 0x30c11149099222) (w 0x85248dc3a31233 0x22be04b80c3115e 0xe8a48ec329074d 0x91c06983ff0702))))) (q (q (q (q (w 0x181c2f282650ad2 0x8742de80070c3e 0x47c45780cd0162 0x3cc07b80fd0242) (w 0x15e40fd815302a2 0x26c05a85be8bcb 0x22be06880cf0142 0x247e058809b0195)) (q (w 0x22bc029804f0b7d 0x7d41114921923e 0x20fa492c0b11247 0x10bc235483f81c6) (w 0x1174482492787fe 0x154c48249298aa6 0x1efe1fe87be9257 0x88a496c3fd08d5))) (q (q (w 0x15c42c7492f8a62 0x24ce0b8861c9263 0x1b4006493584c6 0x24e6149892a926f) (w 0x1c2ef493b88ba 0x3249ec0a7016a 0x3f4161493f8182 0x24d24a0c49b093a)) (q (w 0x48c25f4943830a 0x1e324a3c487128b 0x115418e49498846 0x484112494b88b6) (w 0x2840908916929b 0x249448682270446 0x253e495873a921b 0x254607182b710d9)))) (q (q (q (w 0x251c39d845d129d 0x238a4a3c2d705d6 0xff41d148e380b2 0x1b541498950929f) (w 0xa4c15b495190da 0x241e05a890692a7 0x29c0664955844a 0x3f44aa821b03ea)) (q (w 0x1cea2eec5dd029e 0xf144a382eb0526 0x1e424a3c38b07a6 0x255e00687918182) (w 0xeb41d782cd0152 0x11ba4acc38b07a6 0x185c12f495b880e 0x257e11f895d8b76))) (q (q (w 0x484050809b0b6d 0x159411283a30c06 0x25724b0c52b0a52 0x24344b085830476) (w 0x180c2ee822092c3 0x159424e8149027a 0x18a24b1c52b0a4e 0x8ec4b2c28902e2)) (q (w 0x161c4af857e92cf 0x25a61e983ae92bf 0x1f7c2c185631141 0x181c11d859e92d7) (w 0xb0a4b6c6491142 0x25be0a984a100a6 0x160a4b8c1f30a65 0x154c2d749738aca)))))) (q (q (q (q (q (w 0x24fe05f893e92eb 0x243430682850bfd 0x167a486c17f039a 0x168a4bbc199033a) (w 0x1eca4bcc199033a 0x25443d9c2790abe 0xdec15b858d0a42 0x39c43686ad04de)) (q (w 0x25ee26d81b901c6 0x33c0a780370b61 0x154050809b0932 0xe041b183a30742) (w 0x1a3434a86010cb6 0x11ac192833f09ce 0x25ec369497d88de 0x246a4bdc17f12fa))) (q (q (w 0x148248dc52b0a52 0x13c44bec59f09f2 0x254413c87751236 0x1ab4137837b056e) (w 0x25fe07180e710da 0x24aa4c0c921062d 0x260e3c784f1051a 0x85a32ec9210cb9)) (q (w 0xdc0a74921846e 0x26024c2c04f019e 0x260c36a4987924e 0xcfc215826f130e) (w 0x261e0e386c49307 0x261c32ec65d06c5 0x11bc235833f1306 0x202c15f81b912fe)))) (q (q (q (w 0x18324bdc6d312f6 0x260e0e684e70ce6 0x139a4c3c17f064a 0xc944c4c6010d1a) (w 0x14c0a7498b82fe 0x16343d98520931b 0x2544356837b056e 0x1ece13780e701c6)) (q (w 0x1ecc2788775056d 0x1ece43680e304de 0x5fc4c449518da6 0x65c4098976931f) (w 0x14042ce48138332 0x264e29384871323 0x7344cac5bb0c15 0x266600d84a0932f))) (q (q (w 0x194a4a8c1b912a1 0x8824cdc3630c02 0x126c250852f027a 0x267e1428996933b) (w 0xc84250899d02f6 0x204c4c389a19336 0xbac1e249a38532 0x10bc4d149a58aaa)) (q (w 0x5fc27349a3867e 0x1cec2aa894689cf 0x250424389530e2e 0x1954319867309ce) (w 0x251e0dc826f06c6 0x5ec0cc86110399 0x10fc250899d0cf2 0x251c1898321064a))))) (q (q (q (q (w 0x19e614c833f0856 0x19e407789390d7d 0x18ea33cc9a30856 0x6c49cc2c30b7e) (w 0x128407e87f8928f 0x21c05a8989128e 0x1e3c36a49a3885e 0x26a613784db134f)) (q (w 0x26ae2d885d9014d 0x26a44a384a101fa 0x33c04380b51346 0x1540e1836101a2) (w 0x11ac19f81fb0cf2 0xf4c1e4467988de 0x267c4ce49a98716 0x5ec09e89770fc6))) (q (q (w 0x126c250852f0a4e 0x267e4cd8321064a 0xd8406889a3019d 0x267c0e1c0550386) (w 0x8924cfc33f085e 0x3424d1c0cf0286 0x14c25089ad8036 0x2c405a85b501fa)) (q (w 0x139c4a0852f1346 0xd8c32a86330ce6 0x16d433a843e935f 0x268c05880b51363) (w 0x126c250852f01fa 0x26bc1898321064a 0x154c4d449b3867e 0x1bec38480af136b)))) (q (q (q (w 0x26cc02a81c7019e 0x11bc4bd8679133e 0x19e64a8846b0856 0x1c0a433c0f310cd) (w 0x1fdc27c8505121e 0x26824cfc7090aa6 0x204c217833f0386 0xcfc217898b0532)) (q (w 0x2686280859e8387 0xa044ce8321135d 0x262c0e18707038e 0x12fa0e1c33f085e) (w 0x1ce40a1898b8a5e 0xb5c17580cf1346 0xf4c4d483c5015e 0x70c3a085530716))) (q (q (w 0x11ac21586790e2a 0x70e4bd895108de 0x13740e68615062d 0x10d42bf897702fa) (w 0x18562b087df085e 0x19e60cc8197044d 0x65c0e6495192c2 0x12642da814f0c1a)) (q (w 0x2c405a83a70582 0x5fc4a880c70186 0x246c0cc895e92a3 0x25442c3857f02fa) (w 0x246e07380e903f6 0x30c05a801f0b6d 0x18c2488493018e 0x8f42e585330446)))))))) (q (q (q (q (q (q (q (w 0x265c492860d0c1e 0x7e0bf8967039a 0x2d400380fd029d 0x2494113861d018e) (w 0x5bc0cc819704be 0x25ac2b183f1003e 0x18e0bf84dd1142 0x4f42e5c1990441)) (q (w 0x23f40be852b12c6 0xe224a8c5870afe 0x160c00f8967124a 0x7344cb860b0aca) (w 0x186a00fc4dd02fe 0x160c07e825f0b6e 0x31c05a852b029e 0x65c49282270442))) (q (q (w 0x7c4b0c16f0332 0x25440bf8063062a 0x3a4073891b0c2a 0xcfc4c0406383f6) (w 0x15fc26e842f08de 0xa6c4be49518ac2 0x14ca14dc5610372 0x25b40f98501090e)) (q (w 0x194432486a10f46 0x34406780870c8e 0x254414d861500aa 0x25dc0be84db09ba) (w 0x15843ef842f0afe 0xa6e237833f06ba 0x196c2bf84dd06c5 0x7344cb86130aca)))) (q (q (q (w 0x161a4a8c33f0c2b 0x25b626f896382fa 0x97c30e865906c5 0x11bc19f897b92d6) (w 0x137415f880a92fb 0x25440b7897c9303 0x25464c0846f12da 0x25f6303865b06c5)) (q (w 0x267619f896b04a6 0x11ba4d9c25312e5 0x25b44a881bb133a 0x87429949519302) (w 0xe8424c8491029e 0x22844af85630702 0x1540e381bd019e 0xcfc4b6898112a2))) (q (q (w 0x25b430a495188de 0x25ea30ac46f067e 0x254a4bdc33f03f6 0x25ec237495381de) (w 0xc84429857e92f7 0x5bc4bd498189ba 0x11bc4c0896d0c2a 0xcfc4be461580c6)) (q (w 0x25ee4d9846f1302 0x25ea461c8c306c5 0x18c4b686150376 0x25ee24985328c2b) (w 0x26d439d85551351 0xfc4450497d8d8e 0x8f44be84870a66 0x2bc21585650b06))))) (q (q (q (q (w 0x185c12f896a933b 0x33c0fd899d0b76 0x185402a81c7037a 0xcfc14d89511302) (w 0x25b40fd806308de 0x8ec4cb40638386 0x6f63ef874712f2 0x248214dc45d0e11)) (q (w 0xc5400f461581e6 0x257c309865b06c6 0x258200fc96d039a 0x39c074801f12da) (w 0x39c0de891b1302 0x18c235846901d2 0x7e0fd81c312da 0x2392031c039097d))) (q (q (w 0x268a0dec19d032e 0x18340f985b5016a 0x1ce20e1c1cd132e 0x1c1a48dc5ab0a0a) (w 0x2840684951933e 0x121c24e496180a6 0xe9c15f88fe92db 0xd1c25d499d8746)) (q (w 0x14c4d6499f8686 0x33c04385be935b 0x26d60a480fd01a2 0x18a4dbc26f0da5) (w 0xa4c36a4063806e 0x22b24dcc9b7056e 0x5b40bf817b0512 0x19e4313860f039a)))) (q (q (q (w 0x38c4dc886c915b 0x14bc4c3849c9373 0x33c4d186790292 0x26f619082c29377) (w 0x1d024dfc32509cd 0xbac47049c188ba 0x141429148e18e76 0x2716243849a9387)) (q (w 0x26324ccc0fd1331 0x1a3434b85b1136a 0xc541898362931b 0xc9c19584a0938f) (w 0x272e04d84129393 0x192c32385b70cda 0xfac0458388939b 0x5fc4c1439b8736))) (q (q (w 0x25a61c589689307 0x2d44e7c0b10b69 0x734067860d13a3 0x274e0bd814901fa) (w 0x14bc4d689131345 0x27244c7849d0942 0xcb40324913930a 0x174c2e4806b00fa)) (q (w 0x2d405885b50b62 0x52407e89d3019e 0xfa421a891302f6 0x126a196c46508c6) (w 0x1774297839f121a 0x5240668227044a 0x5ec0e6860f027a 0x3f40e6860d13a2)))))) (q (q (q (q (q (w 0x18cc16145c982f6 0xb0a2e9c5010d36 0x1776209866d0c6e 0x26641cf85d3062a) (w 0x174e1128143019a 0x174c063821f029d 0x14bc29385a10b3a 0x260c4b6849d0942)) (q (w 0x204c07385c91392 0x1a741a085008b93 0x149c4d685b70b3a 0x127425089850162) (w 0x261c4e989bb12da 0xe7c24d45d39026 0x26fc4c9860f9282 0x26d44c6863b0d46))) (q (q (w 0x1f0a486c323027a 0x24340a78913043e 0x33c06880b50162 0x11b42e9805506be) (w 0x11940fd85c88ba7 0x13c43ba45c9803e 0xcb6409832c921b 0x9bc10a85410b1d)) (q (w 0xcb44bc85d29283 0x263a196c5c9003e 0x1a6c4d045c98656 0x149c3d1860504fa) (w 0x174e4e4849d12da 0x1f8c04b82371139 0x3cc0a4813d01a2 0xfa421a85c90ba6)))) (q (q (q (w 0x3a414c801f0276 0x227619681c10376 0x139c4bcc6090d2d 0x261e1ff80a69307) (w 0xd0430785270b39 0x177c31d89870f46 0x9f44c181710c12 0x21c490824f054a)) (q (w 0x3f406780d1012e 0x4ec0fd80f30292 0xc8c0e081bb0532 0x1f0a307c0e908da) (w 0x263e4c185c904fa 0x12744b685271101 0x260c24e4881931e 0x168c2ce827d0a4e))) (q (q (w 0x183c19188810682 0x3a400f889d08da 0xcb619681c10376 0x251a307c3e91141) (w 0x27441124881873e 0x265c0e681f30c1a 0xcb40dc89b8913b 0x264e195849a931f)) (q (w 0x261c18b84051355 0x2d42df80070bbe 0x26d606780d10162 0x27044dcc5050b55) (w 0x25424ddc7410e72 0x13e448749518536 0x270414989bb0b56 0x25444a089bf8e82))))) (q (q (q (q (w 0x3cc0a480d1012e 0xe7c2ee494187fa 0x7d4440849e8bbb 0x26144d180cb0a5e) (w 0x188413249519392 0x139c4c18697048e 0x26641f783ed02fe 0x3444e489b51226)) (q (w 0x53c10e821f032e 0x2204250426592a2 0x26142db869109ce 0x3444a880b11392) (w 0x139c349841287df 0xc541f789611332 0x27240fd80d104ca 0xa240b681c284cb))) (q (q (w 0x127429782210332 0x1c4c6862909ce 0x99402980550286 0x26144e489510162) (w 0x7c196898f1282 0x99617584c48387 0x121c03143ef8a0a 0x176c4c386048d23)) (q (w 0x183a2edc3630caa 0x139c250460f9392 0x195431986730586 0x11b42ed83630136) (w 0x14c06589c90c1e 0x19bc4e545db819e 0x12842738695131a 0x50c2ed83150bba)))) (q (q (q (w 0x261406780cb00a6 0xdec18445db9392 0x183e39d86bf05d6 0x93c152827b0c05) (w 0x2d404b85b7042e 0x3f406780d10162 0x7040dd80f30292 0x24e41cf80d08ce7)) (q (w 0x181c13d82210286 0x139c250849d0a5e 0x6ec2df85bd0d2e 0x11b2349c9c90382) (w 0x104c18a83e9135e 0x128427386950cde 0x2c43498961135a 0x19cc4c289c90bb6))) (q (q (w 0x7c09d81fb046e 0x71c0748299065a 0x23c06641c38386 0x124c29983890736) (w 0x265c120823b0b02 0x11940e687470c16 0x25dc200840701ce 0x2642196c17b0ac2)) (q (w 0x73403e846306be 0x19a42e7861100ca 0xcc34885d90bbe 0x34404389ab014e) (w 0x52407e832d019e 0x25dc204840702f6 0x137c25040338ac2 0x182c31881cd0586))))))) (q (q (q (q (q (q (w 0x11b41a0859c865b 0x5f42c0439b886a 0xa143a3446389be 0x25dc0738465132e) (w 0x87c4d044938ac2 0x1540a780cf0246 0x1814305869b039a 0xcc249839b0c02)) (q (w 0x25dc200840903f6 0x24f2019c56108c6 0x124e06780d1010e 0xa92273c14901fa) (w 0x1e8c2be85db84fa 0x3a41cd84e70ba6 0x102420381fb0066 0x158423189770802))) (q (q (w 0xb8e171834c8067 0x2d42df8645062e 0x66c33c81bd124a 0x119444e8199033a) (w 0x100420480e708ce 0x66e07e813d02f6 0x16021a6c57b12f5 0x66c24944e790a6)) (q (w 0x3f40a4840703f6 0x124e4d486c68337 0xa9427382410699 0x102416185bb04a6) (w 0x177c1c48637080e 0x34404380a70bb2 0x66c07481bb019e 0x7ec0bd814901fa)))) (q (q (q (w 0x26aa053c4070802 0x154c2494149810e 0x14bc13d82208337 0x34424f86070286) (w 0x6ec0a489390b7a 0xa92120c0b10382 0x53c250821f0afa 0x25441208053135a)) (q (w 0x10240fd80e9130a 0x7c0e180a7080e 0x14bc2e5832c8483 0x16c4068849f0286) (w 0x50e05881491272 0x91c30685e101a5 0x5fc2be8997039a 0x65c10e821f0a4e))) (q (q (w 0x26b40a7849f0942 0x50e058814300a6 0x1214470845d12f9 0x5244d6849f0587) (w 0x53c068811d0246 0x2544057814300aa 0x100420481fb130a 0x20142314143880e)) (q (w 0xb0c299432d89be 0x7342b2860d0cc2 0x65c091821d132e 0x31c058814f023a) (w 0x13fc171421d815e 0x19a4090812300d2 0x182c11286050ba2 0x73431f81f30c1a))))) (q (q (q (q (w 0x87433c88ad132e 0x39c2338465065a 0xcc05382410286 0x70c20384090802) (w 0x3200fc6cd003e 0x13c408d40338152 0x29e027887880d3 0x46e04d808f0745)) (q (w 0x16ba0a1c17f12c5 0x14c0a941c38a0a 0x271c23640fd81fa 0x10fc23641cd87d2) (w 0x73420983110646 0x187c33386590cde 0x87613186170c3a 0x9061c583d30f11))) (q (q (w 0x2c4161c13f0449 0x18c42de896f03ea 0x96c07e85bb0c0e 0x1772171c4090afa) (w 0x18cc0658655039a 0x12844e4896f043e 0x3f407b8185029a 0xa0402a82e3043a)) (q (w 0x7ec053891104fe 0x73615482a70476 0x128410f839f0195 0x98c07b8185029a) (w 0x247c05380070c3a 0x8ec07e81cd080e 0x7c0fd82a9054e 0x34401b8148839b)))) (q (q (q (w 0x320a4c151019e 0x8ec12f421d8156 0x187407b834d09ce 0x24e40038651029a) (w 0x29c058821b043e 0x10ac3a3400781fa 0x1c3c383c70daa 0x3406582ed015e)) (q (w 0x1dbc1d780970152 0x7ec36383d30716 0x1e204840107fa 0x15bc054806f0019) (w 0x1dbc4a483af09e2 0x7a41c585930b1e 0x1b1c36983d306f6 0x15436289b70d5a))) (q (q (w 0x3f40fd81490096 0x192c48a839a80df 0x7c003806e8437 0x1852003c1cd07fa) (w 0x1be0688153012e 0x1b4c3bc821b0da9 0x247c05385b7136e 0x10141ff86c512c2)) (q (w 0xff40e68007080e 0x2140548936800f 0x7a41c5876f075e 0x1ab436383d306f6) (w 0xe2c01983ae839b 0x1b1c1e9805d00b2 0x39c43681cd0d5a 0x1c1fe803381c6)))))) (q (q (q (q (q (w 0xadc13c85a080b3 0x163c2af89b70daa 0x1b4c3bc86ad03d2 0x17607180e7136e) (w 0x119402c840710da 0x1b1a003c3fd000e 0x1c235842b12b2 0x73621583c680b3)) (q (w 0x25aa037c13b00dd 0x202a10dc06f049e 0x73210fc321064a 0x19720e6c0af05ae) (w 0x11ac10f833f00aa 0x1ac03d42e388de 0x195c08f806506c6 0xdc2db85cd0baa))) (q (q (w 0x54c0a8811b01ee 0xcfc1718961019e 0x7c237846b043e 0x16602c807b800e) (w 0x10d42d040338066 0xb8e11d82228237 0x16dc0c2861b04be 0x14a41c1857f0b06)) (q (w 0x32406383a30a62 0x3f407481fb009e 0x88c11d890a85db 0xe9c42d85310186) (w 0x47c4af84990742 0xbb40a980f702a2 0xcb607481fb05db 0x48c30784351339)))) (q (q (q (w 0xe9c29882bd044a 0x13c06480c70746 0x26dc36987790096 0x7a435f40c781ce) (w 0x1794142890a869b 0x31c0a8811f069a 0x1b4c4bf877900ba 0x3a407e832d136e)) (q (w 0x164019886d01ce 0x2482019c007003e 0x66c05780cb012e 0x67c0a680f30daa) (w 0x93c12d85ff0506 0x4ec15482a71366 0x7c362846b0856 0xcfc4c083630caa))) (q (q (w 0x154003846f08d6 0x11ac19f821a80b3 0x7c02c846f1302 0xc844614059800e) (w 0x67c4a1405d937a 0x31e11d814d0942 0x271c21f82831269 0x185c30e86670cb2)) (q (w 0xcfc06380f704c6 0x1bc02a805d0476 0x7ec15482a7049e 0x11bc235833f01fa) (w 0xb9449f83c680df 0x106c1e9831d0ede 0x1bec383838b0846 0x7c235842b00de))))) (q (q (q (q (w 0xce02c80070066 0x1f7c2c18563087d 0x16d411d892480b3 0x3f447e84df04be) (w 0x273c113406f8c32 0x3dc09f825f0476 0xa6407e81fb00de 0x199c02c8619009e)) (q (w 0x1541b186550ca6 0x11bc4c0846b067e 0x1be0fd814880b3 0x26ea02cc0fd00b2) (w 0x121c08e88e11256 0x14cc1128279090a 0xfcc06580890446 0x18144e7842f07e2))) (q (q (w 0xd8c32a842b0b6a 0x24244d840c7867e 0x89411080c50162 0x126c250852f027e) (w 0x13c0638313064a 0x3f419f805500ba 0x31e2b4859e80bb 0x16402e80fd00dd)) (q (w 0x7c019846f08d6 0xcdc2134033800e 0x13c43c740598762 0x7ac108405d84e6) (w 0xce03d803280df 0x2fc006407b90da 0x1da43b783cd01fb 0xe2c36a845d07a6)))) (q (q (q (w 0x1c0fd82ed0d8e 0x7e00f803301d2 0x7c4df893b0da9 0x13e4422401f80f6) (w 0xdec0f48521056e 0x15842bf84db0d5a 0x1ab40f487b28293 0x39c07181490da6)) (q (w 0x93c3ef89b68293 0xcc03d801f0292 0x1d2a003c6cd000e 0x139200fc321064a) (w 0xc94019c6490d2a 0x526351850080f7 0x1fea0cdc4d50d99 0x66c003421b84b6))) (q (q (w 0x98e229831c800f 0xbb615b890d0a49 0x176a196c5630b05 0x704303434d84a6) (w 0xa0c15343cd8376 0x1e00386c888c7 0x1312233c45f0639 0xbac28283cf0a86)) (q (w 0x128602a81508927 0xa92003c0070da1 0x16ba273c25304f6 0xe041d044ff8a7a) (w 0x15f63f982228af7 0x23a22e5c28d11ed 0x17360ef81d5051a 0x15fa2e8c487093d))))))))) (q (q (q (q (q (q (q (q (w 0x3bc15b45d3864a 0x3bc17645d583d2 0x12fa176c1e906f6 0x121c268890f068a) (w 0x141445845d98246 0x26922edc5050b9a 0x5da2eec3d30716 0x15c426584c50366)) (q (w 0x164c2c784f10a7a 0x1786283831c8bbf 0xc322f2c2790565 0x24b42c9460f85d6) (w 0x186618d84268c2b 0x11aa31bc5710b19 0x6d44014653867e 0x195602e892b0fee))) (q (q (w 0x133232bc2810e8d 0x13c42c646598a12 0x131a32ec1770ffa 0x198628285a50a7a) (w 0x55c2d2853d0989 0x23da330c6610a0a 0x10bc3244667852e 0x10bc3254669886a)) (q (w 0x13e42d14673886a 0x1da60f982208d27 0x11ba3c3c40708d5 0x7540bb478986c2) (w 0x17414641d583be 0x1fce2a7855a8f67 0x202e05782d7079d 0x21161e785430995)))) (q (q (q (w 0x1dba429c2e50639 0x2a410e48798716 0x15f6140857c843b 0x9e18680270609) (w 0xec2186c2d50609 0x23ec10848818152 0x20ee41d83c6913b 0xf6c456c54f0ab1)) (q (w 0x32003c0071187 0x15842ce43938726 0x5dc14a85a691c3 0x23a60f081d70986) (w 0x1d9247dc50b1051 0x169a47ec4ef0846 0x148a484c50d052e 0x1c36448e991d2))) (q (q (w 0x242e2a58558800f 0x83a488c3ab0429 0x14ec2c6889d00d2 0x96c15440698a6a) (w 0x244e24a83a0913b 0x6f613f81bd054d 0x5da48ac3f10a65 0x11b248fc1db03a2)) (q (w 0x18e434a4921933e 0x6c49bc4e5058a 0x15ea49cc3a3030a 0xafc3a5493d892a) (w 0x194c237494189ba 0x9fc09482208ca7 0x254609582249287 0x181c30185bd120e))))) (q (q (q (q (w 0x12ec09582de92b3 0xd0419e84ba85bf 0x71415449219242 0x257e0c18104838b) (w 0xe9a1f7c55307dd 0x131a4b1c2c10142 0x152c0abc4c502ae 0x25be12c858092d7)) (q (w 0x19a4bdc3e10ab9 0x8604180850042 0x19e22783670901 0x162a4bec35105ed) (w 0x14142e6497f89d2 0x93c3ee45cd8aa2 0x235e02088d68fbb 0xb124c0c4eb0a49))) (q (q (w 0x12924c1c5b10c62 0x24024c2c4ed022a 0x122c252490186fa 0x263624584a2930f) (w 0x55a4c7c38b0795 0xeb24c8c54d0916 0x14924ccc3dd0596 0x50c154499f86ee)) (q (w 0x4a448b49a184b6 0x245e1138223124a 0xf5c4d1c3770901 0xfa41f883a2934b) (w 0x1e6e114879a935b 0x32a4d7c1230449 0x14342d549b181d2 0xddc1eb8478936b)))) (q (q (q (w 0x70e2a881c29377 0x236a4dec2e70989 0x8fc4b848db8aa2 0x271e0f68532937f) (w 0x16aa132c55504c9 0xf2a4e5c50b089a 0x63c08c43cb8aaa 0x4441148216939f)) (q (w 0x274e16583b093a3 0x16aa469c2cb11a5 0xc324eac50b08be 0xf5c277830d804e) (w 0x24224ebc99f06ee 0xa0415149d98ada 0x2776051875893b7 0xa924efc22b0421))) (q (q (w 0xf7c47749e18502 0x16602c83ae93c7 0xf224f2c1c7054d 0xf1a4f3c3c5008e) (w 0x1562179c0c105e6 0x19821ecc54f07b2 0x14144b546618a9a 0x163410384a492d7)) (q (w 0x27a605c8222840f 0x195a3fac1230fe9 0xf4c4a449eb8866 0x23742c949ed8716) (w 0x27be225879091bb 0x14924f8c4491349 0x44410949f383ca 0x27de0d7851a93eb)))))) (q (q (q (q (q (w 0x18da4fcc05501a1 0x6b4290463789d2 0x27f61c789d293f7 0x162a4ffc48b094d) (w 0xbac2664a018a7e 0xa041114a038aaa 0x281e07489dc940b 0x156a504c407102d)) (q (w 0xda42914a0b8456 0x3443ed846e941b 0xda416583048fb7 0x3cc2554a0f85ca) (w 0x284e287851c9423 0xf22416c3911059 0x150c25143918722 0x129c4e784a2942b))) (q (q (w 0x12aa50bc543139f 0x10ac23d4a1989da 0x16461fe85909437 0x23ea50ec2590549) (w 0x89247dc31906d6 0xbd41c94a1f8ec2 0xe4e2aa83c70792 0x288608881f7041d)) (q (w 0x13120e7c1cf03b1 0x155412041d98aa2 0x14142a884cc8483 0xa1414387a29447) (w 0xae0158118944b 0x1294513c4a3031a 0x27405285be9453 0x28b6203885a9457)))) (q (q (q (w 0x2561c780a90129 0xd9c1b7c36f0639 0x1d863b08222945f 0x9240bb4a318172) (w 0x28ce2c7858b0326 0x1e32347c68f0401 0x2534083478d883a 0x180c2de85ef017a)) (q (w 0x60c2c34a358c0e 0xf0251bc25d03fe 0x28e605e82250076 0x1d2251dc33d05c1) (w 0xf4c43c4a3d8866 0x16462c883a090f3 0xfba3c5c78b077d 0x13bc3c74a3f8916))) (q (q (w 0x154c22489049483 0x291605c87489487 0x21ea469c38b11a5 0x29262828a478aa2) (w 0x16bc525c53f079d 0x1584219859c8b5f 0x293e05c8a3c949b 0x288232cc1310cb1)) (q (w 0xeca510c22904ce 0x142c5064a518596 0x4cc17784ca941b 0xbbe1f0890a8267) (w 0xe8a529c3e30ab1 0x25c4554a55880e 0x295e19184129157 0x120a52cc4331039))))) (q (q (q (q (w 0x1fb252dc37707ba 0x29761cd833d0a52 0xaa252fc35d08d9 0xdcc2924a6181d2) (w 0x108446e4a6389de 0xe2c1e888ee91bb 0x27be1eb89ee91df 0x156a532c54b1415)) (q (w 0xf7434f4a678aa2 0x239e26788e68d3f 0x254a348c4cf0d21 0x15340ab495383d2) (w 0x29a62a585a882af 0x124a507c3d3141d 0x133c4b644938aa6 0x2506205894092db))) (q (q (w 0x27922edc5510bb5 0x134448749e581ca 0x186618c8618921f 0x132626485370999) (w 0x7a10fc323043d 0x154c32a401f8816 0x134c26a872e899b 0x29ae07d879c8cab)) (q (w 0x29b61ff8405062d 0x8ec04380630ff5 0x53410181ff0332 0x48c0f68807044a) (w 0x5340be81fe94df 0x29be09181ed14de 0x7b4537800f0405 0x1a742814a6f829e)))) (q (q (q (w 0x29ce081820294e3 0x13c40f0c1e10a49 0x235429e84a494eb 0x1a5632d869494ef) (w 0x215253cc7670df9 0x2cc1e04a7b8096 0xddc23f4a7d870e 0x8ec11e822094ff)) (q (w 0x213642684bc9503 0x332541c19d0332 0x15b40e14a858172 0x13c41398592950f) (w 0xddc1ee847884e7 0x2a2e05983be9513 0x2a3630286750879 0x8741d982fb075d))) (q (q (w 0x2ec0fa8224951f 0x102c42083a09523 0x160c00d821a9527 0x42210dc3a30742) (w 0x2e450f4a9582f6 0x154c22483ce952f 0xfc61f886509533 0x712328c25b0b05)) (q (w 0x10c1e34a9b81ca 0xbac45e4a9d807e 0x10dc2ce48bd8aaa 0x1d6c2cf4a9f8ace) (w 0x2a8e32282e09543 0x2a9621b84390f45 0xeca3a7c1ef0e9d 0xc8c23543b38a86))))))) (q (q (q (q (q (q (w 0x17ec096432388da 0x191c3364aa78b7a 0x1c6c07d86dc9553 0x15c2d885c29557) (w 0x41c2de85f2955b 0x2ac62a587f6955f 0x2ace2a5854d0e75 0x2ad627783710a35)) (q (w 0x89455bc52f0979 0x4a414388069573 0x2af627485249577 0x21ea55fc0fb0405) (w 0x28c3634ac18f4e 0x1322562c2011587 0x19ac2064ac79086 0x62c15b46018c02))) (q (q (w 0x68c403418b8326 0x100c51287a311ea 0x2b2612e82550816 0x2b2e0b9817504e9) (w 0x282a0cec19d0a01 0x7b44f44acd8a9a 0x2b3e219874693d3 0x128a568c27913d1)) (q (w 0x18fc1704ad38602 0x48c1104ad58c96 0x2b66091815095af 0x11ba56bc1ed15ad) (w 0x48c54b4adb81ce 0x203e091880e95bb 0x1f6256fc59b044d 0x15442d34ae184aa)))) (q (q (q (w 0x2b9616b84c895c7 0x522551c5bf1545 0x3cc2524ae78c12 0x131408e888a95d3) (w 0xac251488b898e 0xe1c2994aeb894a 0x197e32f853295db 0x2bbe21980b90af9)) (q (w 0x882578c0e9054d 0x24bc2d94af390de 0x17fa57ac0b9125f 0x89a57bc5f70302) (w 0x2bee4738af98776 0x2bf60c081850939 0x182257fc1b915e1 0x203a580c25104ae))) (q (q (w 0x262c3f1480f89a2 0x100c2bf4b038246 0x262c1104b058ac6 0x2bec56e498b8246) (w 0x14ec1074afb8246 0x2c260918226960f 0xa045818af915e5 0xf744754af98246)) (q (w 0x2c3607981fe9617 0x2312587c5610b01 0x3ec0ff48c58802 0x2c4e12c88009623) (w 0xe8258ac43308d1 0x2644ac4b1786fe 0x241c3014b19813e 0x2c7612782009637))))) (q (q (q (q (w 0x126a58fc5bf0cc5 0x1fe224fc49f12be 0x7bc0ff495f8132 0x10d427d859c9643) (w 0x2c96201857a9647 0x49609282dd11cd 0x31a473c439062d 0xf5c4544b2784fa)) (q (w 0x180c09085b69153 0x158c1f4857e9653 0x2cc05b85be9657 0x159412a8580965b) (w 0x2cc615e87c0965f 0x222250ec0e91439 0x222605c8031005e 0x17da06ac24301a9))) (q (q (w 0x181a121c12d0bfe 0x21fa13ec28304fa 0xdfc5494b338d22 0x2cde08e8226966b) (w 0x1e8a59cc5270979 0x10b43d14b3b8802 0x1e262048788967b 0x7fa59fc0bd0b6d)) (q (w 0x7b41518807027a 0x3ec2438a6e827b 0x11602280de94df 0x2d0613c811d100d) (w 0x5425a1c0f30f39 0xb845a2c0310076 0x2d2600e8152968f 0x2cb42df82dd0781)))) (q (q (q (w 0xb141f4857a9697 0xe825a6c63b062e 0x14ca4c9c2bf1326 0xd1447043ed87da) (w 0x2d4621c83bd169f 0x1042599c2dd1665 0xbda5a9c6470cda 0xc24042835500da)) (q (w 0xc241bb83e480db 0xc5417040858616 0x2cb432286710822 0x21402580cd016e) (w 0xef21aac3b705ae 0x2d141e043e59476 0xcb2208cb2d0b7e 0x87c237432d8806))) (q (q (w 0x28ee26f8580843f 0x1fe25a2c2bf0741 0x222456a81231522 0x2a144d683270582) (w 0x16cc1a183a3074a 0x2d5605c874906fe 0x16dc13f828114e1 0x29c60928afb121e)) (q (w 0x26c05083431545 0x89c14f815096af 0x2d5c0538121009e 0x2d54050809b14e2) (w 0x1d241bf85b30686 0x9fc48b4a718172 0x29c653886c096b3 0x29b25adc26f0d89)))))) (q (q (q (q (q (w 0x119421880cb165a 0x3325aec37f0746 0xec0a74b5f809e 0x2d8605b804f0782) (w 0x7cc5b1c6250511 0x8942da81a70b36 0x48c0928afb121e 0x26c05080b90e92)) (q (w 0x2a945b14b6596aa 0x3dc0cc89930bfe 0x89c29781f302a2 0x48451c804f16c2) (w 0x16cc5aa8b6516ae 0x29c405c874906fe 0x7d406a809081ef 0xc5c2f385bf124a))) (q (q (w 0x26b419382c11112 0xd0c1d183a5150a 0x2e43a4837f0b66 0x3561498a868123) (w 0x10dc5128afd1475 0x3de07b86c082a3 0x18d24c9c5650b01 0xf04066834300a6)) (q (w 0xe944d683270172 0x291407b837f0746 0x16fc54a8b6094e3 0x14ca208c5f50822) (w 0x48455145f5896e 0x2a1e1408af9044e 0xd0c1f4843d0d8a 0x104433f8a450782)))) (q (q (q (w 0x29c4050809b0172 0x2a961bf81fb01ee 0x2a925abc2810b3d 0x28404d841114da) (w 0xd0c0fd80f714e2 0x29141bf80b90782 0x25fc2b686d4954b 0xf041a18a8696cb)) (q (w 0xc4c5a64a8786fe 0xd0c3628a87087a 0x104433f8a450782 0x29c4050809b0172) (w 0x2a1e1bf81fb01ee 0x97c0c0817d02a5 0x2a545a34b4d8aca 0x16c42f882dd16c2))) (q (q (w 0x104432286170c3a 0x11bc19082c48be3 0x18ec54386c501d2 0x29c4050809b0822) (w 0x2a941d081fb01ee 0x219c5b0461d86fe 0x166c55b48679472 0x2a8c0918227044a)) (q (w 0x102c543c9b710ce 0xd0c1f4843d062e 0x7ec208867f0782 0x28404d809706fe) (w 0x10f44188a86952b 0xd0c16283130652 0x104433f863b0782 0x2a541bf83a103f6))))) (q (q (q (q (w 0x2a1e050809b012e 0x7cc25e81a70511 0x48c11382250a5e 0x219c2da8aa30c4a) (w 0x219e14c83c1136e 0x15fc2c380c91699 0xc84194886708de 0xf0404b82c50be2)) (q (w 0xa640fd84110c76 0x2a1c2198a6d0742 0xf041a184110c3a 0x29c4050809b0172) (w 0x3dc0fd837f148a 0x104600989828193 0x3341a180130c69 0x4c06845f18782))) (q (q (w 0xe8c5ae84650c3b 0x17c231dc37f074a 0xe941938749135a 0x2e4433c37f0746) (w 0x89a07bc0f7136f 0xa045508a718972 0x16d45518675087a 0x5ac1444a878686)) (q (w 0x16f4312861f04be 0x324360461f8b6a 0x24ce49982608193 0xc9c4d680b90be1) (w 0x2d541bf83a3074a 0x2cd418b45f1948a 0x2a5621b84390ac2 0x17c606488650be1)))) (q (q (q (w 0x18ea552c0e908dd 0x81255bca4510ca 0x3da5a3c25701fe 0x3242f886d70146) (w 0x3de12d8a3a8193 0x1544289829710f5 0x2d361bb83049477 0x154428284510fed)) (q (w 0x2d760d388e496ab 0x264a349c6930991 0x4c5a4499384a6 0x3c00c81529693) (w 0x3d412b820482a7 0x7b407a875496cf 0x8ec2d0475581f6 0x122c0ec4b698ad2))) (q (q (w 0x100c3254b6b8a0a 0x13a42554b6d8816 0x2c8612a8b2096df 0xe8c1d283271305) (w 0x29407c879c96e3 0x916122853296e7 0x23525bac8510441 0x288c39c4b7784de)) (q (w 0x1fdc12487a496f3 0x128c0c6853711ee 0x15b446a84e916de 0x2b8e2828ae28f4b) (w 0x1392473c43711cd 0x131a5bdc5870652 0x2df62a8848b0a0a 0x17ca260c1230981)))))))) (q (q (q (q (q (q (q (w 0x14f42514b7f8c72 0x2e0e29b84a29703 0x2e162a885130fed 0x53a491c0bb1245) (w 0x2a442df801d0026 0x2e2600d8aa2970f 0x4740918b7d0e71 0x2e3609182e09717)) (q (w 0x13e429787eb0b55 0x2e3e09184c1097e 0x1bac37c80d50de5 0x25c62b2897081ab) (w 0x97a5c8c27f0c0d 0x14ac2c04b9395fa 0x17c609d85f0972b 0x26c15f8b4b062d))) (q (q (w 0xdfc4b183a30742 0x2e662868856972f 0x160c08289890939 0x7cc1448b9302d6) (w 0x18b4310852b0a5e 0xc5c51c82270bde 0xafc56a803b0c96 0x2841d08b970b66)) (q (w 0x10c421680b90c76 0x4160fd85f106fe 0x245c303821916b9 0x185c5c9858509be) (w 0x14cc2d885bd03e6 0x86605c848705ba 0x89c07182790fa5 0x2a8c444803b019e)))) (q (q (q (w 0x7ec11486d30432 0x26c2d989630172 0xfcc362837f0746 0x16cc15f8343151a) (w 0x3241bf81050742 0xdfc43283a2820b 0x20843754105820a 0x18860f68a388433)) (q (w 0x1b2a316cb990565 0x14ec2e5464b81e2 0x4444e8821304da 0x25c114842b0d9a) (w 0xe8c08286d50192 0x13b4146426d86fe 0xe8c13688648fa7 0x43c50c426d86fe))) (q (q (w 0x73c14782b89313 0x286651089d110ae 0x23e410a824f0b09 0x12ac29b854509b6) (w 0xe8415e8111094e 0x1c1c21580970172 0x8642f886d90e12 0x414136870106fe)) (q (w 0x1ba082c37f0746 0x2e2406a8a3904de 0x2e41d083c1172e 0x1be04d809706fe) (w 0x1bc1148b9701a9 0x10b41d180a30192 0x10ac082837f0862 0x192c3db886480df))))) (q (q (q (q (w 0x3244328229012e 0x1be082806f0ece 0x1b0c13789d10d99 0xe8c06480970146) (w 0x1be082806f06fe 0x84431781f7039d 0x1ea2082c26f042e 0x1b120e7c26f0f66)) (q (w 0x2424401406f80de 0x9b614b89b48433 0x2f433c45858ffa 0x9fc49182a70b6e) (w 0x26cc4d086068c5f 0x14ac58684aa8f53 0x1ea247cc58309b6 0x9642c3462f8c5e))) (q (q (w 0x161c14e875a8f53 0xc41e0475b966a 0x26c59680cf0b7e 0x10c418b837f01d2) (w 0xdfc1d0801b085a 0xe84194875a93a3 0x14ac0ff475b86fe 0x27441908aa49443)) (q (w 0x27463b3837f0742 0x2d645514aa580de 0x19444d988890436 0xc2210dc37f0782) (w 0xaf4067804b145e 0x2c362d982d70172 0xc225accb590c05 0xb5c15e8a2f00c2)))) (q (q (q (w 0x2c3407286bd0b66 0x2c361bf83a10e56 0x124425b86090cc9 0x248c548853304fe) (w 0x19ec31740898112 0x2e421e875b0cee 0xe8418983110036 0xd0c2d9449186fe)) (q (w 0x2a8a3adc37f0c5f 0xa74113803b122e 0xf04044821b019e 0x2cac19686510172) (w 0x2a943ad8a8d07e6 0x1d9c1bf83a10036 0x1bc248806f1366 0x2c32044c767154a))) (q (q (w 0x2a940378a8d07ce 0x17c437385b30686 0x2a1a10dc37f0112 0x129c245873905ba) (w 0xc4c15f87330222 0x26c2d980b90436 0xaf400d80890dce 0x17c41bf87670742)) (q (w 0x4b210dcaa500de 0x95c3034491896e 0x28c37b465184a2 0x86c1d180890eb7) (w 0x28c377408986fe 0x245e51085828437 0x21f445f4aa58932 0x2a8c2a8803b10fb)))))) (q (q (q (q (q (w 0x2a6c35648bf8d9e 0x2145ac806115fa 0x2ccc29985b703e6 0xfcc36588bf090e) (w 0x2e416b8343151a 0xedc1cb856d0b66 0x258c06480890aae 0xafc15e83a30136)) (q (w 0x1bc4e8837f0742 0x2d2c45f406f8daa 0x10ac3d286cc810b 0xdfc1d082bd0112) (w 0x1bc2037c06f0daa 0x22244e640898146 0xfa405c80a1019e 0x10c42028465080e))) (q (q (w 0x16143bc42bf80de 0xafe15f863a87e7 0xdfc2c2c62f1519 0x1b4c037840b07d2) (w 0x28404d80848c5f 0x10f4193867f074a 0x21cc05c834316a6 0x1bc1f4837f0d96)) (q (w 0xafc317856d0af2 0x21608889fe80df 0x26da026c04d019d 0x124429940918122) (w 0x1be03786d4857f 0x163429281af0ff9 0x12462778371156a 0x1482233c45708cd)))) (q (q (q (w 0x9ac3fe891f0a1a 0x13bc2c5858d0666 0x119c1f9462f8ada 0x2d0452448bf8c5e) (w 0x745b849b79446 0x1be0378a44939b 0x2aba4e8c45111b5 0x4b254dc01d04ae)) (q (w 0x2a444918aaf833e 0x2cae527806e961b 0x89c0a889f50d99 0x28e401d81eb0a5e) (w 0x16cc04d80a10b7e 0x25c064837f0172 0x158459a8439152a 0x27d6361809100de))) (q (q (w 0x854252824f0ffd 0x54438081110916 0x1c0c11381eb0a5e 0x16fc5a5803b1472) (w 0x16cc04b809b0142 0xdfc11480910172 0x2a542b08b350872 0x3244fa86c300de)) (q (w 0x192c3db86d282a3 0x54404886c5012e 0x219404841519656 0xafa0a8c15103d7) (w 0x88c1128599050e 0x7ac11486c4857f 0x32652280c902a2 0x52609685fd0291))))) (q (q (q (q (w 0x89c25c81a30076 0x10e41bf83c11542 0x5462f8806f0502 0xd1425c81a30291) (w 0x17c414085a315e6 0x1d241bf83bd0072 0x2842df414980de 0x5ec15447b78136)) (q (w 0x54605c81508fff 0x5224fac1a70a01 0x7fa064c0c902a2 0x67415141498306) (w 0x25dc15141518b3e 0x25fc2748b80952b 0x8040c081069657 0x14cc25b82e09667))) (q (q (w 0x88c2fd85990c86 0x10e41dd82bf044a 0x7b403785f110e6 0x2914064837f0c42) (w 0x3260ea82b680df 0x69c15fc18512b9 0x1886203888e8be3 0x33a087c10f10d1)) (q (w 0x1424263486981ca 0x2d2e16b85b29683 0x16aa5a9c06f0da1 0x1482316c1e50c5a) (w 0x16240e88b598a1e 0x115c18e4b5d8ffa 0x2e2601d8aa29703 0x1eea5c9c8c916a5)))) (q (q (q (w 0x28f43654b978a96 0x2e4e5c98b998172 0x2d4c5c987b90da9 0x2e6e07487589727) (w 0x2e5e5cc8b970da9 0x2e7605c8a3d0da9 0x29a25cfc0e70d59 0x112534c42b0526)) (q (w 0x38c3ac4045808e 0x2e4c1168b52808f 0x199c4014b538d86 0x2d761b58b5c8ccf) (w 0x2e4e28885510fed 0x2e8627582c90955 0x16325d1c48b10b9 0x9bc486c2b3121a))) (q (q (w 0x156c36281e50a6a 0x2b4c2924ba5845a 0x1064210831c95a7 0xad427a8774974f) (w 0x7b450244f58b1a 0x2a561418a949753 0xc2c187834f05ed 0x2eae27c84c8869f)) (q (w 0x129a5d6c01d1205 0xd0c5c44baf8a6e 0xdfc1e08749044a 0x2ece0d581389763) (w 0x259a5dac11d0449 0x2ee61128bb7833e 0x25e42724bbb93d2 0xf961f2846892f3))))))) (q (q (q (q (q (q (w 0x14925dec24f0ea1 0x2e45d44bbf86e2 0x268e1f189a29783 0x2f0e02582d70611) (w 0x1d443a2829d13d1 0x17944f44bc58172 0x2d4c0f28751049e 0x9e407182b48bcb)) (q (w 0x88c3ac824f178f 0x2f260f680b90ea2 0x1fe25e5ca691489 0x2eaa3fcc2dd05b2) (w 0x741d24bab85ae 0x18d25e6c20316e2 0xe8c0018bcf880a 0x2f3a5e6cbcd074a))) (q (q (w 0x2a6c43040018002 0x119a54dc0a30402 0x15b446d8505156a 0x2e4613d8b90979f) (w 0x2f464bf853d10b9 0x273648189cd0409 0x24ca411c2791045 0x2f5611d8bd38302)) (q (w 0xb52036c06100d9 0x56c0ae885d14c6 0xddc4758027060a 0x18ee31d8a4482b7) (w 0x2b442d44bd78146 0x15b42a587490856 0xff45de858e97b3 0x208629a837f1042)))) (q (q (q (w 0x28c5e44bbd8ab6 0x179446486fe9793 0x11f22f2cb5317ae 0x1d24215894f008e) (w 0x2e4051837f07c6 0x17941178bd70dfe 0x2bdc09645e596a6 0x1d5607c875495ef)) (q (w 0x1d9c12783fd0f3d 0x121c07d849c8ecf 0x169c1ab890497b7 0x23540344bdd8ada) (w 0x27e607389f897bf 0x211a41cc0e71071 0x2ba44234be181f6 0xf8c36f4ae989d2))) (q (q (w 0x211c09f80cc97c7 0x28c05c81ed044a 0x11f420c831c97cb 0x93c078806711ba) (w 0xf8c522842b0ea2 0x1bba46ecbe50dbe 0x293c46e8a531416 0x9c401548dd8bca)) (q (w 0xae46a84a3094a 0x2f7a5f3cadd0de5 0x23725efc22b04de 0x9bc03448219042) (w 0x2e9c23e40698456 0x1d7e466875f00ce 0x1bbc5f4c0f107c6 0x11c27a406980d2))))) (q (q (q (q (w 0x8ac13789df012e 0x14d40348be90dde 0x293c46e85e50a76 0x3d44b340699042) (w 0x88c3a88847023e 0x13d605c81ed044a 0x1ba42f2c0b917b1 0x15b453487489043)) (q (w 0x1a605c80690daa 0x1b1246ec0b91105 0x141c264406980d2 0x29a6278828c93bf) (w 0x8bc52784f51041 0x15b45e544f58ab6 0x282c52784f50df2 0x13445f144f58d8a))) (q (q (w 0x2f941f186ee9043 0x8bc505855917c6 0x211a5e5c4f50ab6 0x1d425ecc8dd0282) (w 0x1bfa3b3c0a30ece 0x13d42ac8bcb07c6 0x13a40f28ad289eb 0x2ace5278ab295a7)) (q (w 0x8bc3798be10dc5 0x2acc39388c90456 0x268a5e5c4f50a9a 0x293c21586df01e2) (w 0x152c11786e9148a 0x152c52786e897c7 0x2fa45d28ab697d3 0x1a427a8bcb09a2)))) (q (q (q (w 0x2fae46486ee97d3 0x2fa44108bbd174a 0x2f2c2688be30aba 0x1b8a410c4f500d2) (w 0x8ac11786f317ca 0x153455987271192 0x1bc43b8802a9567 0x14dc29a857917b2)) (q (w 0x271a015c22f0456 0x27a41128599095e 0x1b5c05c81ed0e92 0x8ac117802b0dd2) (w 0xae559854b06fe 0x14d45ef8ab717d5 0x12be0158bd90276 0x2f222cccad30ab9))) (q (q (w 0x1a427a88210056 0x1b845bb86d68ee3 0x2e9437849c78a6a 0x1dc429b89c70b32) (w 0x1a4410802b095e 0x148a015c6c509ea 0x29a428e40698a0e 0x12be2e685051492)) (q (w 0x45e1678117094d 0xe8c1f28a2b0c89 0x135436043e586fe 0xda429244f58d9a) (w 0x15bc0ea82c9063a 0x14243e445998946 0x1b0426a88f10d9a 0x18dc29e85988b9b)))))) (q (q (q (q (q (w 0x291a2ccc4e911aa 0x144c26346458a26 0x23c40ea87ac8a27 0x195427488d504d2) (w 0x135439a47718ada 0x1eb625786e90b32 0x1dc639d87710dc5 0x2032370c5990dc1)) (q (w 0x1e7c46a83fd0a7a 0x1efc33e47c989d2 0x7ec11a467d8746 0x203601586d08f7f) (w 0x23c4138828d0c89 0x208609188dc8c8b 0x2dc246ec3771579 0x166439249c783e2))) (q (q (w 0x1bc2cc819a9457 0x3263ba80c88337 0x9a436781d50b99 0x1bc09d84d30336) (w 0x2d0446f87268337 0x7dc0bb8837036a 0x85c108810b0a8a 0x79415980970f32)) (q (w 0x18744c145cd8452 0x133c3b8461d8f82 0x1cd23b8c6e10f5a 0x3c446747998b32) (w 0x1f023d6c2350dbe 0x125e037879d092e 0x237c53f8507174d 0x125c37986ef01e2)))) (q (q (q (w 0x21940cd87ad03ca 0x133c522842b0866 0xddc3ea47ad80de 0x79407882b70eea) (w 0x1e6a370c6e11456 0x10cc36085cd008e 0x1b843d6806f099e 0x173652284330336)) (q (w 0x1dc411481cf0da9 0x66c2e681eb00de 0x7aa015c02b101a 0x752015c02b04de) (w 0x28c24b419b8c6e 0x7ae17389de839f 0x15440bb88430a25 0x1a61b48068892f))) (q (q (w 0x1b12289c4ef0a49 0x8c4435402b8056 0x1b865e7873e8b9b 0x15c40ab850902ed) (w 0x163a3b8c4f10a7a 0xac0748771125a 0xac21980e90c2a 0x15bc173831c8c2b)) (q (w 0x13bc4a7858f0bbe 0x177c4a785928bbf 0x153452986150436 0x10642f0421b86fe) (w 0x86e10d86d08bbf 0x178601582990b99 0x5da10dc21b0dc2 0x75c45c4615852a))))) (q (q (q (q (w 0x178445386f48dc3 0x173439845e1849e 0xac14c821b0bc2 0x173628389bc8437) (w 0x19f22f0c1ab0a39 0x1cd439d80a309a2 0x13445ed477186fe 0x1eb611887b88f37)) (q (w 0x1dc601582990ee2 0x1dc23eac2311191 0x1eb437c47718436 0x1dc601582990ee2) (w 0x2b5a33ec0a30cf9 0x8c42ad480d8502 0x22e63cd86ce906f 0x14d4366858d09b6))) (q (q (w 0x86c0158299106e 0x1fd63fa802a925b 0x1fd44a7c23117d5 0xa643b8892d0de6) (w 0x146a3b8c21b0056 0x6cc2f0450f8a1e 0x1f5e12787d68bc3 0x1cd43fac0fb1001)) (q (w 0xac14c88370a96 0x2034397492d849e 0x86c015892d114e 0x253a3b8c771049e) (w 0x1dc43d686f9149e 0x19f23b8c02b0532 0x1cdc3eb84d106fe 0x1dc437a87310436)))) (q (q (q (w 0x86e3b886f50146 0x129418081870a49 0x28a446a467d95d6 0x1bd627485350a6e) (w 0x20da33ec67d0945 0x86c01582990dea 0x2bac0c384a48437 0x86e10d86d0830f)) (q (w 0xaa3b8c11d1755 0x1f523d6c6d7140e 0x1b7a3eac02b0532 0x86c37287d50f5a) (w 0x1b9614a87828437 0x11e23c1c54d14a5 0x19421b3c367089e 0x41d247ad8b7a))) (q (q (w 0x2baa000cbcd0746 0x33a3eac58b0a7a 0x3d40ff404f809e 0x20de1eb88bc8faf) (w 0x1332082c2290209 0x134c56c44cd88ba 0x21162aa8844914f 0x275a316c2290c59)) (q (w 0x4a454148bd91ba 0x253e1148a18925b 0x31a002c0051619 0x8ec30f49bd850a) (w 0x104601884108c3f 0x28ca4ebc22d1191 0xaa482c905170a 0x286636589df9736)))))))))) (q (q (q (q (w 0x2864514c3e31215 0xa5432e4a198daa 0xa5e2b682971457 0x1b2a103c4e9040d) (w 0x291e05c8a3d0f06 0xa04534cb090d9d 0x291e52380b90056 0x2a0e222841908f1)) (q (w 0x291e3608a471431 0x281e37c8a070e59 0x277c37785e50e59 0x277e51486d48bcb) (w 0x11c3af45e58bca 0x28f45e086ef07c6 0x11e2f2802b0172 0x28f411688c90d95))) (q (q (w 0x291c0238a190172 0x179613c8ad6808f 0x2922023c0470da1 0x28662b68a3b1456) (w 0x80a126c0d70499 0x6ac09a4a3b81f2 0xc22034c1eb00d2 0x2e743654885910a)) (q (w 0x21a602a8868947b 0x1ff422b84250ef1 0x1742b684910432 0x86c1cb854b13b2) (w 0x16aa10dc6d1147a 0x147421281ad07ea 0x14344bf84e90922 0x10962b688d50ffa)))) (q (w 0x1b043c180b914d1 0xac10d86d50502 0x1b3c091887c8923 0x14762a5856d0172) (w 0x11d451981ad0a45 0x2924282878508e2 0x1b0428e856d11b6 0x86e368821b0922))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,2028481147936755663327796568408084),(2,1324114371378741267),(3,1026920227353051177),(15,68725181653069),(16,62871669684270893737582734),(19,118761216065669),(21,139094060081216),(25,4021840617514677665836),(34,999908529421893767),(35,1139476682261569556),(38,17593662578695),(39,22542136033287),(44,76170591758970140204089492),(46,140204712566957),(49,468430992672219143),(51,123709555335328),(52,127007485919366),(54,569517103277352646072947966097),(55,66527433515093),(61,4021840617514879008812),(64,140203706269907),(66,1040457421158785193),(68,1026919677798555669),(70,155037179535383),(72,5839167508),(74,959366236768223379),(83,2751725575),(99,69826370846779),(100,869298094659174560),(106,76472749255711231345950772),(123,563017030409134125),(126,118207634522244),(130,9408978994412616229012),(135,1139536614974136489),(139,125909249466501),(141,572024229395554366),(146,4464575992130506661895),(153,1108012517094137991),(158,292768064666509353),(161,68725651152941),(164,490925348289396781),(168,906210496653136089734894305340),(169,468400752277233669),(171,136905171460322),(173,626465972489218372897659625641),(179,869295894495019144),(184,220455974060076),(195,8707894651362471190696),(197,1067459227310989472),(205,1139536612759666865),(206,1648378493358686257),(208,3355828239),(210,990910679573176468),(219,8781505959783715618961),(222,3837386693622905561120),(225,1148555359436914878),(226,292766964148076561),(230,972895723387936791),(231,544991086088200245),(234,12953534641),(236,1148548762367180998),(238,106115355779217),(240,129756332138641),(245,15503843494),(259,9335178527113125241013),(268,1148555360443547820),(269,1139503072755245141),(270,117110136283270),(271,31435797989182994966487072),(288,127008023158934),(289,30829748429675369062522886),(290,441397847687389234),(294,9224358429639392583858),(305,1148540514956067020),(306,130857387704535),(310,17114579119),(313,139102986346669),(318,1819524072808636460),(326,140200686117036),(331,140204712648885),(333,1004420927289540672),(351,4021678471983831351342),(353,225202523840102409),(367,807170154911494033511581073447),(369,33539064479766),(374,139101174464657),(375,17114800341),(377,999917878962151559),(390,8412688191693260423366),(395,224306412503116),(401,53332622811168),(406,68725584339004),(422,572025876515348512),(423,8486475169086804394118),(426,2765580996633547393457523366125921245591666692),(435,123709823844559),(439,123709689569486),(452,14351972260597132320786),(456,9076798003793396162710),(457,8523395679932774531204),(461,572024229395554336),(473,1022438075987951764),(483,999917878962077846),(485,8523368657784919343254),(486,1819489987478298665),(490,16711868629),(492,16711950551),(498,252569087933745495694482251782),(502,441403896880578610),(503,140203236540631),(504,14757823148216879308818),(505,1148557008100360373),(507,9076816019291618558130),(520,3689691127350883926025),(530,9408979014206711562421),(561,571992890025566240),(563,17114587340),(580,216060880781411),(585,1148544913472413846),(587,9408879933363091505321),(591,722988418740655753939327975428),(592,468400752277372945),(599,140204712976577),(608,495453140528185385),(609,140204578291884),(612,130857387475110),(614,140204712845493),(627,68723839295520),(634,125355600846953),(639,9408947493957323702462),(647,129756332417199),(649,139102181236912),(676,9076816018191838306482),(693,14905536733288342437946),(701,50583642480708),(702,69825297129494),(706,38084705520614419699744844),(712,76473782525615021933346884),(716,139103590424764),(725,140203706269886),(726,123709488226454),(727,631423777755100336306609701014),(728,213856219611140),(729,5839142982),(730,216055242866692),(731,218254266122244),(732,414377898519330836),(733,213858904293420),(734,222652312633348),(735,224851335888900),(736,81919790981188),(738,3252489),(739,3350793),(740,4575283473772683313201),(741,1148553159809441964),(742,135255434215631),(743,3285261),(744,468430992873914404),(745,563017029805285453),(746,106115624304785),(747,3350799),(748,56631627472937),(749,140203236368577),(750,127008492937429),(751,9335128988616668979404),(752,15839125671),(754,105010273099817),(755,3350811),(756,3318049),(757,3350817),(759,3252517),(760,33551713172779043142451252),(762,4501469469831491633191),(764,3252519),(766,3350823),(767,216057927548972),(768,3542193746401240399948),(769,217707194990636),(770,216060075294796),(771,222105241501740),(772,224854020571180),(775,1040450275608494216),(776,3285297),(778,140200551760044),(780,138553499295951),(782,247614305129941456860207005702),(783,311980235037594164794558038020),(784,4686035998007800537120),(785,3187007),(790,9408839382824771821737),(791,1148557006959190185),(793,3219781),(794,3689754181594427990020),(795,139103590383803),(796,3318085),(797,53332153114644),(799,3252551),(800,3285319),(801,3318087),(802,1148557008704118973),(803,220458121805900),(804,222657145061452),(805,12953329760),(806,14942268070955837972498),(807,14647120165776485146642),(808,1819489987679658030),(809,53332488609824),(810,1035953266741813289),(811,69827377741889),(812,1108012515215138985),(813,3318097),(814,1139548157161939118),(815,14647264289761727758386),(816,140204444541150),(817,15052948535398095282194),(818,224307217989731),(819,140204243140780),(820,1824027674583752780),(823,3318109),(825,1783495277937418316),(828,3288719382),(829,3318111),(830,8707894651364954243240),(832,3252585),(833,140203773345996),(834,3837377668281373466665),(836,1148541615004664012),(839,18135842856281024290144260),(840,544992186538844167),(841,8523287566048020906046),(842,2990417),(844,18135842856281025699545094),(847,125909182619784),(850,140202833862860),(851,1139548160584810669),(852,140203572125872),(853,98964435640381),(880,936844940499099784),(882,17114325164),(890,1139546510780170408),(929,463924093772251215),(930,46732801212438),(931,69827377741886),(932,51682885672982),(933,563009333223923780),(934,69825297276990),(935,46733271195701),(936,5704745013),(937,468430990793293846),(938,38385534833790349327089670),(939,130857387319462),(940,5838733332),(941,1135006070466060309),(942,123710025089228),(943,139103322177696),(944,51682885484566),(945,4161183766),(946,140204713017564),(947,1139536605645283381),(948,4161232934),(949,1139511872942645421),(950,972894631594459269),(951,972894631594729605),(952,127001042673703),(953,1134995625105686592),(954,12953575596),(955,977386680309416000),(956,140204712886460),(957,9408695258289840373902),(958,140204712960220),(959,192970331111500),(960,123709958095064),(961,16711999713),(962,16711999704),(963,563003286044188704),(964,563003284902903825),(965,572017632124526614),(966,1013428677710069965),(967,140204713017532),(968,122060287959175),(969,69827176415297),(970,136903694655657),(971,8412724170455587283040),(972,9372085506265666535524),(973,486445391383273513),(974,3557064724),(975,139103590645948),(976,139104060145843),(977,3320765255823988736044),(978,1148557008570138820),(979,1148557009240989885),(980,563009333223759925),(981,118210855846020),(982,19647295310230786880356356),(983,1139548159443738805),(984,1013431976714764495),(985,1148557006153965749),(986,139105066664108),(987,224855832305670),(988,17114800312),(989,136905707921577),(990,869295894495002760),(991,136351858360373),(992,47834460618772),(993,69825498669118),(994,139104194699472),(995,9335065933273479381197),(996,1139536612423278674),(997,46733808001044),(998,1144045712428294318),(999,130855844028613),(1000,8302007725051375820960),(1001,1148548212476879039),(1002,76473265985273359236432040),(1003,270245118056177705),(1004,4026966036),(1005,7969876198701979140116),(1006,121508719468666),(1007,69827377725500),(1008,69823350833184),(1009,69823350849574),(1010,125909249728676),(1011,118761551667336),(1012,68725651243059),(1013,12818202662),(1014,572010484829143110),(1015,201766424133708),(1016,4095636601008770613294),(1017,16711868600),(1018,55529364168745),(1019,1148557009711120606),(1020,31133160660864922755940356),(1021,2140029502323630850052),(1022,139100905971886),(1023,292766964148117536),(1024,4026966052),(1025,1148553159809286316),(1026,554002134774620196),(1027,4161183782),(1028,130300517498972),(1029,9076798001593969074199),(1030,572013781887393833),(1031,463926290513526825),(1032,69823350874150),(1033,8523227183),(1034,90713266470932),(1035,563000536660975669),(1036,1148555360443678935),(1037,6308945990),(1038,53332622934081),(1039,125909249663172),(1040,56630687735849),(1041,869291495843684413),(1042,1071976571437711533),(1043,15973613741),(1044,1135037963283595468),(1045,69825498636358),(1046,1108005919353659542),(1047,114905475416096),(1048,69827377856604),(1049,8449626689443103457372),(1050,68725181521973),(1051,127008694296791),(1052,53329065590801),(1053,8191327264457340993574),(1054,201764276387884),(1055,10805764116),(1056,563017029805252677),(1057,1040433780048076967),(1058,8523395679381877997718),(1059,5704687652),(1060,137997098778716),(1061,67623992074260),(1062,495453140528119846),(1063,563009333223923732),(1064,68726725247027),(1065,119861197504711),(1066,10804690952),(1067,106115557138606),(1068,68725651431484),(1069,563000536661000252),(1070,139103590695076),(1071,382843355278901268),(1072,46732801359908),(1073,136905708019881),(1074,12080291861),(1075,450407797197291540),(1076,35736879546385),(1077,16711999672),(1078,12885696545),(1079,69825297104947),(1080,563003285574426677),(1081,5839167558),(1082,1148553160883396798),(1083,122602056810528),(1084,118211795656837),(1085,1148557009711120574),(1087,47834460635158),(1088,7969952822025031950483),(1089,3557081110),(1090,936857587297812502),(1091,109413085282471),(1092,5838544903),(1093,1108016365720846423),(1094,1031448573777313925),(1095,572010485164728352),(1096,29139205685253),(1097,1067421839351357493),(1098,563000534983155732),(1099,5839044646),(1100,130857723101233),(1101,16712122581),(1102,562985690770808864),(1103,563017030140862524),(1104,4649007398023202455628),(1105,130300517253180),(1106,1013431975908450337),(1107,544992182982221832),(1108,1013430876867526816),(1109,990910679572062229),(1110,16711876823),(1111,224855832395784),(1112,15973589168),(1113,4058752127208035762198),(1114,9408708775686396182673),(1115,106115490054289),(1116,1035887294701543465),(1117,1121523316177813670),(1118,9335065929424920166576),(1119,1148557007965823145),(1120,869295895300382880),(1121,2040023),(1122,2576175538225075449395465706487852),(1123,123709555245192),(1124,16711950520),(1125,1013430876934611104),(1126,1139534415280054432),(1127,106115490054304),(1128,1013428677844263072),(1129,125908511531156),(1130,139105000005820),(1131,1108012517093875847),(1132,1148553160883462334),(1133,140204511650014),(1134,139103590686896),(1135,15973753008),(1136,69827377872990),(1137,936845490254913671),(1138,495453140528439334),(1139,1837538473331581004),(1140,1148553160883306641),(1141,123709555261576),(1142,1013416031379914924),(1143,1139534415213011092),(1144,139101174472878),(1145,1108016365720871110),(1146,69827377872958),(1147,1148553159809417388),(1148,69218234859624297375694901),(1149,1148556458747240655),(1150,140204712829133),(1151,3136320334185749331972),(1152,9076766467046702309459),(1153,382843355748802580),(1154,77078356178969069197443292),(1155,26642407428),(1156,140204511772847),(1157,17114800344),(1158,9335178507319365796016),(1159,60480052568105),(1160,66801010733996155004666020),(1161,4021863141561068068946),(1162,549493036985049138),(1163,563000534983155748),(1164,34088216174613),(1165,9408974506756511072358),(1166,490942942623146004),(1167,12483698857),(1168,3837386691975785865248),(1169,5838979091),(1170,507923),(1171,572010485097603104),(1172,140204712845502),(1173,1148557008100319422),(1174,57181517258799),(1175,47833453936662),(1176,139102986404027),(1177,4575080794195117850668),(1178,4575067281746565644332),(1179,4021840609817492029444),(1180,269901155104287026273338302525),(1181,140204712845505),(1182,4021863141561068118101),(1183,14429642884),(1184,68726255427661),(1185,56629211316271),(1186,468430992672604201),(1187,3099395315889445421062),(1188,1139529467276443853),(1189,14967038156),(1190,27490542338055),(1191,8449478080004202168468),(1192,56628204453895),(1193,140200686092433),(1194,218256413868036),(1195,999917878961651844),(1196,31131979902594524645572612),(1197,563003285440167968),(1198,2361457992901419450412),(1199,27203708975707365268570116),(1200,46731995906053),(1201,55531511914501),(1202,4648867771589467684908),(1203,4648867771589669011500),(1204,120960709206164),(1205,140204444541154),(1206,544994935452770340),(1207,563017030878896181),(1208,68726054076475),(1209,68725651243067),(1210,9408965508355497582782),(1211,69827176046639),(1212,4021840609816753848364),(1213,16711852216),(1214,1035950524204638342),(1215,139105000005852),(1216,125908041703600),(1217,3689691126247949647876),(1218,125909249466541),(1219,129757876101284),(1220,125907236135081),(1221,468430990793490473),(1222,129757876101316),(1223,9076770979996407218326),(1224,136905171460325),(1225,68726725025851),(1226,167679415926828),(1227,2361444477154332344336),(1228,1031448024491663570),(1229,405368501919383568),(1230,30528771529027799841030148),(1231,15839535280),(1232,563000535318634528),(1233,136904298971296),(1234,123709958054048),(1235,139104060145790),(1236,1108007568553975958),(1237,3099287203109908037636),(1238,52232909922324),(1239,56628204609558),(1240,53330676203540),(1241,68725651284027),(1242,140202632265903),(1243,1148557008704159797),(1244,140203236507838),(1245,123709958095063),(1246,8523726907),(1247,53881573187643),(1248,1135029716073300092),(1249,140203236393136),(1250,486445941273698372),(1251,247613700556247612757293187076),(1252,468429892825489444),(1253,140202833731774),(1254,247613700556279139054196506630),(1255,8449626707038980866180),(1256,140204511650017),(1257,1031443076219551892),(1258,17114456254),(1259,136904298635433),(1260,140204713099439),(1261,69823350931504),(1262,47834460495904),(1263,16711950462),(1264,69823350931488),(1265,9335174021313602404500),(1266,35738288988177),(1267,9076798002144061571207),(1268,5838979125),(1269,572025878663061569),(1270,139102651064525),(1271,15101255815),(1272,140202833797280),(1273,129756332302505),(1274,1648378493358686271),(1275,129756332171439),(1276,53329065574417),(1277,1071986467646464175),(1278,1031443076219043987),(1279,127008962543780),(1280,139104060408019),(1281,130857387614374),(1282,69823350849558),(1283,76775054497591182471372865),(1284,563003285440045109),(1285,136905708019893),(1286,17114456240),(1287,125908511531215),(1288,129757741613093),(1289,129756265054383),(1290,129757741736132),(1291,8449559153044570308740),(1292,140204712976565),(1293,8302025743848535490655),(1294,563003284097843253),(1295,51682885287958),(1296,67623992074276),(1297,140203236311206),(1298,4685878361574743728172),(1299,71335072983966311997833381),(1300,17114800353),(1301,9408979025749368807598),(1302,563003285440069692),(1303,15101280465),(1304,6308945982),(1305,1139548159443722414),(1306,2028456379463271964571826162647044),(1307,563000534513369133),(1308,47834259144711),(1309,238718270792957957),(1311,140203236565207),(1312,140204712763580),(1313,1148557008301646014),(1314,6308946005),(1316,140204712976574),(1317,9261373532570748764310),(1318,572025879535558743),(1319,69825498636373),(1320,1031445275242807444),(1321,16712122593),(1322,563003285440184340),(1323,12839492372788973043793),(1324,572010485164728385),(1325,123709823819936),(1326,4685909891720273322016),(1327,114905475432480),(1328,53330676514864),(1329,139103322087600),(1330,140204444229813),(1331,140204444541112),(1333,55528894308372),(1334,1837521980522930254),(1335,3837386693622100205606),(1336,499956188252192790),(1337,454892702778163205),(1338,139102180974737),(1339,1139540463466283172),(1340,7896071205259382882324),(1341,10805649428),(1342,5839044627),(1343,123709958095008),(1344,4094124070),(1345,1139534415481471184),(1346,5838635016),(1347,1947346557761475254684861759275012),(1348,123709958095061),(1349,51682885648403),(1350,4649011904371877331020),(1351,8117526774614909689990),(1352,5838782483),(1353,563017029335531597),(1354,572024227247915055),(1355,6308945958),(1356,9408852905719624155286),(1357,2028451431028214260841664210944006),(1358,999917878961578119),(1359,69826371084375),(1360,69826370846742),(1361,3763487110841554223108),(1362,37782953708079374922121269),(1363,30829305680793252013326340),(1364,191870819483724),(1365,8412679160296561352741),(1366,1475820599486753849348),(1367,10847144917140509089798),(1368,1148557009912447198),(1370,16980492493),(1372,495453140527923222),(1373,69825901010991),(1375,454892702778335252),(1376,9408979023550479843517),(1377,14227513365),(1378,116552259510322),(1379,8781690619463803961513),(1380,38388006877664403509452853),(1381,105565801316527),(1382,136904701386933),(1383,572025878663061566),(1384,12818505781),(1386,3763541157889266212870),(1387,56629010014249),(1389,53332488618001),(1390,56631157776425),(1391,572018181947047958),(1392,68723436593172),(1393,140204511649982),(1394,130857387212871),(1395,4095636594410358423596),(1396,1139536614973415477),(1398,549493036447842323),(1399,69825498636353),(1400,53330676531248),(1401,69825297104934),(1402,5839044670),(1403,252558206272996199300352745478),(1404,4685941425714160476201),(1405,4464575992130506833961),(1406,468429893160902701),(1407,97313289150526),(1408,1842007985816510510),(1409,4685941425713019625513),(1410,68726725238869),(1411,1112492474403037348),(1413,123709353934984),(1415,69827377856572),(1416,454896551270432809),(1417,68723839246372),(1418,572010485164728400),(1419,50583374045252),(1420,31131979916107522685370389),(1421,261234070107906052),(1422,103907406004244),(1423,27204004159657834113449988),(1424,68723436593188),(1425,572024229798355023),(1426,68725584339012),(1427,69826370871355),(1428,17531121683047830522052612),(1429,139103590645956),(1430,224855966539780),(1431,68726724976693),(1432,108307734503444),(1433,722987208043732520057752944644),(1434,563017029469773901),(1435,11207688214),(1436,554003234286264358),(1437,309514329703916443748513726508),(1438,240189082819664412155060797484),(1439,1787976882365546500),(1440,1108012517094187174),(1441,11073396756),(1442,454914145604223053),(1443,454899300049461268),(1444,468412297619251205),(1445,13355376722),(1446,123709555261636),(1447,572025878461669447),(1448,572025877991931983),(1449,761165517469425716),(1450,140204712976609),(1451,69827176546369),(1452,1062963875161702575),(1453,139100905971776),(1454,76472860120867794385805481),(1455,22541464928263),(1456,3837314625581896466439),(1457,14462814842529937571886),(1458,139103590645886),(1459,292763115857453076),(1460,69825297096763),(1461,140203236565190),(1462,1783494178157273166),(1463,139103590449316),(1464,30226281806164425760096260),(1465,46732801286149),(1466,563009333223735334),(1468,9408974493560760926310),(1469,110016861721360227189096492),(1470,140203236565158),(1471,2662693),(1472,140202699505868),(1473,135805525598404),(1475,123616502370214268184608774),(1476,3763487110842963607556),(1477,9408974510600371904551),(1478,12027628455864977121286),(1479,9408839333890665005097),(1480,222105711403052),(1481,1148557008704356559),(1482,68726724984883),(1483,9187487454541032120405),(1484,123153825849429),(1485,53332152950804),(1487,9664471073),(1488,15369609380),(1489,139103724937380),(1491,139103322218702),(1492,69823350874134),(1494,3136216737647807332357),(1495,135805055565988),(1496,30830818516475327010717700),(1497,126455716831366),(1498,11207589910),(1499,4648867771589668995111),(1500,38083524784862568810643478),(1501,311987186397950437611635310614),(1503,15839371440),(1504,69824827367477),(1505,114362363207689),(1506,47834460594229),(1507,869298094524063777),(1512,139103590645924),(1513,4575080794195117850661),(1514,4575080795294830805029),(1515,53332153114677),(1518,1148557009710866622),(1520,55531041890345),(1523,8486312973522205835305)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753631,get4 s2753631 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753631 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x89a023c865008d 0x28405c85b31712 0x11a238c92306fe 0x11a23ac21b172e) (w 0x1b4410d847513ae 0x1b7c2698726808f 0x11d626986ce8437 0x134c39d44918d82)) (q (w 0xa74425451d8dd2 0x11b42ce85a30146 0x10cc3f6833d068a 0xffc56a433d86fe) (w 0xefc01c83e5080a 0x10cc3f6833d06fe 0x1dc42d143e586fe 0x212e21987ed15e6))) (q (q (w 0x15bc2e6c5cd0639 0x13a42c8487d8a6a 0x14ac05180008b23 0xcf42588a9f0b3a) (w 0x1bc1bf84330fda 0x1ff4286851a8003 0x15b421288d506ee 0xa04425433d89d2)) (q (w 0x11c27a806e884b 0x61c35486d48963 0x61e258848b09d2 0x17844bf85351681) (w 0x1f241d087fd07fa 0x13a424584a3057a 0x61e258837f030e 0x21c01c83211305)))) (q (q (q (w 0x10ac1df83bd08d2 0xe8400d82bd0f4a 0x14743be83fd0746 0x1bc1bf81870436) (w 0x61e258848f008e 0x1b2c015837f0849 0x11c0378491030e 0x10642108682830f)) (q (w 0x14741bb877d0a36 0x177c2c5421b89d2 0xb241bb887d0a36 0x1bc10d848b0946) (w 0x61c25884e9008e 0x122c51389868437 0x38c12580e0884b 0xaa40bb835704f2))) (q (q (w 0x6bc28a83590546 0x237428d81b90312 0x1654274842506ee 0x27dc46e40e1849e) (w 0x1f2407087fd06ee 0x12c427481870436 0x11c2070c02b06fe 0x2e443381878872)) (q (w 0x209424b421b948a 0x76422b824b923e 0x292428288db052a 0x3840158a070ada) (w 0x5dc27886a886b3 0x29244ec8295123e 0x14dc070802b140e 0x2d5436a435986b2))))) (q (q (q (q (w 0x133c39d435986b2 0x133c37944718e6a 0x1e5c39344918de2 0x1b340e78046892f) (w 0x11c03783590922 0xef459688e6839f 0xc9c160835510fe 0x28c3e083a3057a)) (q (w 0xd562ab837f072e 0xa0451881870121 0x12b401581cf06b3 0x133c1f287268963) (w 0x73c03784b10922 0x1c921f2c0470056 0x12441f2872f0002 0xac0e7806f0962))) (q (q (w 0x133c1aa4001808e 0x12c424881cf0af2 0x4230804700de 0x29fc215886e86ab) (w 0x2a6c4e680e3053a 0xff405b80b30c3a 0x1f041d18867064e 0x4ec1bf83550112)) (q (w 0x1bc258849101c2 0x4023802b039e 0x6e441785248003 0x1d9c00040898552) (w 0x222455140018d86 0x2e42d980cf0862 0x26c05080e9148a 0xac39680b386fe)))) (q (q (q (w 0x20e7c091095a 0x22fa0e7c1cf1432 0x133c4c1435587fa 0x11bc01880b30642) (w 0x3a405c85b3019e 0xe8400d806f0136 0xd54059c37f0746 0x1bc0e78471092e)) (q (w 0x407080470056 0xa040c38a44839f 0x73c2568358830f 0x133c36641cf8056) (w 0x1bc0e783558d9e 0x276436a41cf808e 0xaf429b85910ffa 0x44442e853d16de))) (q (q (w 0x3840e7800106fe 0x24c40bb41cf9732 0x2d2c56343598ffa 0x3841ac81750a12) (w 0xdfc1d183fd04e6 0x18bc35243e58002 0x12c636a856d11b6 0x12c425681870055)) (q (w 0x40e783e501c2 0xae023806f06aa 0x14f446a8b5d0639 0x2f4442e84190842) (w 0x40e7802b0222 0xd1456a400181c2 0x814081868e8057 0x1e0c3864047968e)))))) (q (q (q (q (q (w 0x1e14274867c81c3 0x108c18e41878916 0x3521f2c41b039f 0x1de206ac42b0866) (w 0x142429144b18c8a 0xbb617681e911e2 0xb4c44680290769 0x15b4353876485a7)) (q (w 0x1afc1bd82ec89eb 0xbb617686ac8b23 0x1f922efc1bb08c5 0xf743af45e18916) (w 0x6b60d681768c3b 0x1b52317c22f10d5 0x19f61fe86cb14b2 0x122c089c1131119))) (q (q (w 0x1a3e20f86c68d07 0x25220c6c18d02ed 0x2412353c4ef1402 0x1aa62b6855108a2) (w 0x802378c1bf15e1 0x222457b41ef83de 0x2a143ec8287050a 0x7b43ce8223044a)) (q (w 0x2b9457a475f8172 0x2cdc05c8aa109f2 0x1a3c35447678172 0x405c89b10dde) (w 0x1e5e37586f90d53 0x1bac3d2c2810ecd 0x4ec256875f0f93 0x47402581648ebf)))) (q (q (q (w 0x1e740798225150a 0x1d7c3cb80b903da 0x2a9a3afc5570466 0x8ec1214797870e) (w 0x1f640cf88890302 0x1e744f48225150a 0x1e2a3f6c0b903da 0x20ac50f87718ee2)) (q (w 0x187437780d5104b 0x2e425680cb01c6 0x35600086ed0532 0x12b409d87ed0ebe) (w 0xc741498bdc8c3b 0x1544258841b0846 0x1fb4376861d0df2 0x12b4000813b0ebe))) (q (q (w 0x1e7416187ec8963 0x15f2161c0b903da 0x1be41ee83791436 0x26c435486ef0d1e) (w 0x1bb405c80cb01c6 0x35437543798002 0x3562568a850586 0x35437c86451169)) (q (w 0x15435783790dd6 0x32c07182c30dae 0x155c2588235150a 0x1e5a06ac0b9095a) (w 0x28c450f83bf050e 0x1ffc10242c38172 0x2e4412437984ae 0x35436844b18866))))) (q (q (q (q (w 0x18762a6889a81ab 0x35606a80010d8e 0x894322c03b0785 0xb4418e46a9817a) (w 0x1abe07482a485a3 0x1e2c1a280311545 0x26404f80c50786 0x2dc02746ef8866)) (q (w 0xd141c2899a809f 0xf0c41c83bf0f16 0x2ea4362475f8866 0x1b1a3cbc7c90172) (w 0x1b2c347847d07ba 0x20ac1e180e30856 0x2a9c017803b019e 0x2e411280010276))) (q (q (w 0x1a3e4f4828703da 0x1b0407d80f51469 0x1f260f6824f03fe 0x1f2415a84b10c95) (w 0x27a413c8287050a 0x27c256868f046a 0x3563cb80d50132 0x2e450f86450585)) (q (w 0x35606a86c28587 0x12c43c283df0d95 0x35600086c701aa 0x1b52322c889154d) (w 0x2b44524468f81aa 0x117c558468f8d1e 0x115c22f81ce8f2f 0x292446d89091466)))) (q (q (q (w 0x1bb40e7c5510ada 0x1a3c06a86f90002 0x1f261c283be8ddb 0xe1c54547ff886e) (w 0xa1c08f8806904b 0x2f605e894c905f 0x3ec34288ab0409 0x15c427880c89097)) (q (w 0x274a064c58f0b26 0x217627482cb142a 0x219e10281f1128d 0x136c4b681fd0195) (w 0x93c46a878f0d9a 0x3cc0b1487d8ada 0x21f406781ff0096 0x2e40f28225023a))) (q (q (w 0x1c43bd487d83da 0xadc35688f10ef7 0x47443e80e301ce 0xa4c0f681e5044a) (w 0x7b44d7487d8172 0x223443e86c0911b 0x16aa43ec0b90d9e 0xf9422b87790f4e)) (q (w 0xa4c4ea88fd063a 0x163c06b82748f4f 0x14e420d83fb09ea 0x119c4ea85a9063a) (w 0x148213ac56d11fa 0x142c3c7818906d2 0x106c0bb831d09e2 0x9b413a8a33052a))))))) (q (q (q (q (q (q (w 0x15b40fd887d08ce 0x23f423344f591fa 0x73c27a487d91b6 0x10962748424839f) (w 0x22ae2818b870d45 0x22d60f282290565 0x1afc473c0b91071 0x9bc45a85d50dd2)) (q (w 0x42c10746bf8df2 0x2bec37449058452 0xa3c32e8541120a 0x1afc13c87750516) (w 0x12a2145c6f904de 0xa2c3cc428f9222 0x2412145c6f904de 0x22d448687750a82))) (q (q (w 0x12a613781e50452 0x1ba405c88390b21 0x1be4254828b0e76 0xa544ea428b8f4e) (w 0x2b0214ac65d063a 0x1e5a146c271051a 0x15bc16845918a16 0x2d62168c97f1656)) (q (w 0x15be13488f103aa 0x236a35fc8210e5d 0x117c13647978886 0x20e614989d48f33) (w 0x43c48f8a1302ed 0x43e274853d0ae2 0xb422b8c5f90d39 0x33a087c97f021e)))) (q (q (q (w 0x2e44f48235178e 0x24e04980ac846b 0xd62168c44d1725 0x48c537427384e6) (w 0xb9c03a835a86b3 0x1e6430a406980d2 0x21f4367407593aa 0x106c14a444d8ada)) (q (w 0x1bcc23383f304da 0xfca14ac8fd0ada 0x275418e841b08ae 0xa2c3844297852e) (w 0x5cc0eb80208517 0xd6437686ce8bf3 0x1e9c375461589aa 0x1b0430a869d8516))) (q (q (w 0xa5e47e82968c2b 0x1854145c1fb0516 0x1bbc11a87028c2b 0x29ac588824f01aa) (w 0x13542ab81ed06b2 0x2e43af40d583f6 0x8d6219832308da 0x1b3a377c6ed17cd)) (q (w 0xd7456e80e705da 0x9bc06483fd08d2 0x10cc11a80e30dde 0xbb4436823485db) (w 0x1b3430a86c101aa 0xd6436040d58d96 0x8d636a844d099e 0x15b44ea87991455))))) (q (q (q (q (w 0x1ba414b86d685db 0x1764455849a86b3 0x121c0928123121e 0x9e413f8a49052a) (w 0x136c12786af09aa 0xd6436a87650ef2 0x1b5417683e4824b 0x8d409282958d86)) (q (w 0x1b3406a8aef01aa 0x109427a40d58d96 0x1a7436a84e90f1e 0x9c43ea41258516) (w 0x8d63cf84e904de 0x21b4236835d0a35 0x157c2ce84f9046a 0x49421984e912fe))) (q (q (w 0xa2e2b783e4846b 0x167427c819b0a41 0x13a414588d50abe 0x644010419b8866) (w 0x66c43640218106 0xff4235846906ba 0x3540928433046a 0xaa41ae88988107)) (q (w 0x167427c80e908da 0x64652f8520824b 0x25fc2af84e90249 0x2d94219879f049e) (w 0x2261278088824b 0xf9436785e513a9 0x7ec21286c10daa 0x296427489a7024a)))) (q (q (q (w 0x4920cdc12507fa 0x8211ac19b052a 0x1ff403b836d03ae 0x3ac36183e50d5a) (w 0x108c1fe888f01c6 0x4542fc817680ef 0x1ab4147836d00e6 0x38c07586c307ca)) (q (w 0x18dc29e8541111e 0x66c11a807711aa 0x20c09283fd0846 0x1ce36580d509d2) (w 0x2ae203bcb5b0d85 0x118403940838246 0x356554841280e7 0x3ec58888670d09))) (q (q (w 0x66e0298b2c824b 0x11b2029c0531121 0x2e41df41d794ba 0x10cc36a4235870a) (w 0xa3e4fa859c8517 0x2b5214ac5290e9a 0xe61de83bf0072 0xbb616b83bb1109)) (q (w 0x1c221acc0bb167d 0x2220e7c433039e 0x15b43be88d507fa 0x9e413a408989d2) (w 0x9d60fd87a713d2 0xeee04f80990b7d 0x25c36281050d85 0x1ab2082c0b90196)))))) (q (q (q (q (q (w 0x1b1414982b703c6 0x41407180e700ee 0x295a03bc07304ea 0x11b423583bf070a) (w 0x22cc1dc85f4820b 0x10c4216856b0a06 0x16f434d866b020a 0x222455385b50b62)) (q (w 0x27c04c827f04f6 0x26c44f480cf044a 0x4ec00085790172 0x1dc0f6859500e6) (w 0x22fa082c07701d2 0x9e44ea86c307ca 0x222400789ab124a 0x41405c89b1019e))) (q (q (w 0x3a4000807300ee 0x27c3f6407780ee 0xec1a284b91546 0x4143c586d4820b) (w 0xf0c41280730276 0x15c409641058172 0x1e2c1a284b9052a 0xefc039813b0daa)) (q (w 0x78e05c83c30076 0xb841dcc6430bf5 0x287c0cf81e2877b 0xa2c05c80771462) (w 0xb2c184407780ee 0xc41c389aa83c7 0x32c1df83c3001e 0x41450f428b819e)))) (q (q (q (w 0x13e454f41058172 0xc8c1ae80d50a46 0x10cc0eb846d08d6 0x42bc81e50daa) (w 0x41206ac7a700e6 0x35437581cf04ea 0xcd419884a281ab 0x12b45778470839f)) (q (w 0x35404486cc83af 0x128a13ac077099e 0x19f416580970766 0x13a423080b91362) (w 0x9d403b80d503ae 0x89432280ce84eb 0x1d8c04f809904fe 0x1bcc05c81ed0fda))) (q (q (w 0x4ec06a86ed04ea 0x12a438040d580e6 0x4441658b6e84eb 0x133c03982750613) (w 0xc240eb427580ee 0xa5c13a807700e6 0x12a438141d781aa 0x141de85b28613)) (q (w 0x222421889ab070e 0x32c067828b001e 0x1cc09d80010172 0x1606a81d703f6) (w 0x35650f84b30785 0x75e38184cf0e01 0x1e9c23884330209 0x1de03b849103ae))))) (q (q (q (q (w 0x4164f9837b0d59 0x1ac40f3837b00d9 0x13a407382cb020a 0x38c03983b700ee) (w 0x1b413a830880db 0x1b52036c00500e6 0x1bb414b80738962 0xdec474406d80da)) (q (w 0x14074806c80ef 0x1b607886d8800b 0x4161ee841f0d4d 0x9d618780430609) (w 0x1b2a145c0f114b5 0x107c1454005800a 0x2a0c1b3831c8517 0x107c082837707ba))) (q (q (w 0x166c1e14005800a 0x41605c8af51166 0x4ca14bcafd1269 0x9ca099c5430a72) (w 0x6bc0b1417582ea 0x210c0bb88d70eae 0x14ec0fc81f7001a 0xc264ca81ca84e7)) (q (w 0x1682187c1fb0dd9 0xf12191c569050a 0x23ca198c44907ae 0x47c59443358a0e) (w 0x111420b847a86cf 0x27c1b38954877b 0x2392209c1ed0132 0x221c26244238252)))) (q (q (q (w 0x99c0ea4425898e 0x230446788ed04cf 0x113620c8780888b 0x1ec223dc02d01a1) (w 0xf5c4684491888e 0x13d62a183c48937 0x113229dc5530fed 0x154c198444d8882)) (q (w 0x112c07889a48663 0x126c41f85ac8ad7 0x144417881d88adf 0x33c00780ca8a23) (w 0x4ac16e88968ae3 0x406080849c8b37 0x180a2cec1c11139 0x26722ecc9a11366))) (q (q (w 0x258c06580d1005a 0x2dac0248b7c8bcb 0x17d612e87d68093 0xc5a2fcc1810299) (w 0x4c47f46158802 0x3441d383a3005a 0xc425f46458196 0xc634880cf005e)) (q (w 0x1fea335c679054d 0x15c406781f3005e 0x24943358223044e 0x19f603786fc8cf3) (w 0x2382342c4f91499 0x224c25546918856 0x81410080f30a56 0x14386469d84b2)))))))) (q (q (q (q (q (q (q (w 0x1c36e46a78002 0x1ac622c82628d5f 0x1802355c6ab0fbd 0x1dfc21d46018656) (w 0x1b661408aa08daf 0xe8a375c56d11a9 0x1bbe04e86ed8706 0xe8a379c41d1195)) (q (w 0xb7c25e475790b2 0x1d7e11788c885bf 0x1d9604d80a10b79 0x15cc2ba824b03b1) (w 0x76646d85050a7a 0x9240b9829104ed 0x9de5c882a68497 0x2c42148c0990b69))) (q (q (w 0x101c3a045758fd2 0xbc617883348eff 0xcd64e982cb142d 0x11a23c0c0970f39) (w 0x7b45da443f887e 0x6140bf82a88f1f 0x1e7e13c87628f33 0x22023d3c329128d)) (q (w 0x9541b347b1871e 0x17d404c809f0fab 0x7b4112879d1002 0xf041a18ad48faf) (w 0x1340e547e9877e 0x17fc2de860d016e 0xaa415281990c0e 0x11ac19f8362809b)))) (q (q (q (w 0x2ee411140b788de 0xe4622083908c1b 0x11ba220c2eb1699 0x2efa41fc407003e) (w 0x105c18e484389e6 0x21f60da817690cf 0xe4a1bac3750a25 0x240564393927e)) (q (w 0x220620288fe8a27 0x207a23ec44b08f9 0x64c43e481f8592 0x64e12485250a46) (w 0x11f446886f310cd 0x3bc15c447d87a2 0x152c46c815690cf 0x21f60f9836682af))) (q (q (w 0x2572442c3db1215 0x2382443c285050e 0xb5c41d489389f2 0x225e1b889809077) (w 0x2632178c55505e1 0xd9c112489989d6 0x221a1c1c5310706 0x3a44ad48878502)) (q (w 0x1f400a80d0913b 0x18c4a8401580a2 0x2ad435888da80c7 0x18d203ec56d0a0a) (w 0x1c401046b18036 0x21da010c1d301de 0x116429d407187fa 0xa3c2d041d38a16))))) (q (q (q (q (w 0x15fc2f888e0851f 0x15843a387df0476 0x21de2a985ca8be3 0x278217ac2f50795) (w 0xba40f143cb81d2 0x30417a41e380b6 0x22ae20e831c85eb 0x144a2f8c6570be1)) (q (w 0x5f4153400b8016 0x3a414086790796 0x19e60be86788a27 0x16a451981b50fed) (w 0x105c45541b58ada 0xa4604f82909157 0x62612481890359 0x224404f80110f39))) (q (q (w 0x2da40d3883c835b 0x10dc54f8747051e 0x1a34271428f8ac2 0xc4c20744e38b76) (w 0xe541fb440f882a 0x1b6c00086dc872b 0x1c4c000871e87ef 0xe3400583b0882b)) (q (w 0x66419287a29123 0x26cc15482a50b0e 0x8ec15f48b39342 0xee455742bf8b06) (w 0x1436343b985c2 0x1fba45fc001116b 0x1f7c2c081510656 0x15842c183e90ac2)))) (q (q (q (w 0x54647a8747068e 0x2e457a84b3044d 0x232e06182a48fdf 0x20f60ce88131079) (w 0x1602467c0b9044d 0xa8e12d82a302fe 0x23463a381a711c1 0x1ef23c6c3dd0f19)) (q (w 0xf5c22047bd845e 0x64e0c481928883 0x19aa1dcc03b0771 0x133c018466b84fe) (w 0x23561bb89c28063 0xc9c066841110fd 0x10463e0837f0746 0x8943ce81410fd9))) (q (q (w 0x2e403780a303da 0xe7c47c87a891af 0x1d021cfc259057a 0xe845b687070f4a) (w 0x21fc16b82db16d6 0x2cb4114837f0002 0x25c05087b70426 0x4ec26b86810d16)) (q (w 0x261413984ad091e 0xaf4037848b022e 0xaf43e08111010a 0x10e43024213810a) (w 0xb6e46b86f884e7 0x291459a843704e5 0x9ce00086f70ac2 0x76416b842b1035)))))) (q (q (q (q (q (w 0x84c25682db16d6 0x9cc05187ec83b3 0x135c343821303b2 0x12b4037848f0276) (w 0xe8435883a283b3 0x1184325847e8427 0x10dc10983fd04e7 0x1a216dc37f0856)) (q (w 0x1a2e1bb8507089e 0x1b4a358c2c91131 0x1e9436246f78002 0xf9c01c82db0df3) (w 0x158459a84ad06ee 0x1a23e0c37f16a2 0xe4215831d0a0e 0x158459a84ad06ee))) (q (q (w 0xa3a034c37f16a2 0x1a41968b05030a 0x1ac437b8b510f82 0x764256848f06fe) (w 0x2c1449c857a80d3 0xdfc1898403065a 0x764345831c851f 0x131c0d5842483b3)) (q (w 0x1ac40ec44258a3e 0x15ee2b9879683b3 0xe8c2958a390f6d 0x10f42058a930cfe) (w 0x291443f8343151a 0x43a0837f08c2 0xf9c2bd843d8172 0x10f2034c06903b2)))) (q (q (q (w 0x1dcc4a741d987ce 0xa0404b875b0e0e 0x134c37387ef0122 0x403784610e72) (w 0xb743db467f80d2 0x1a2e38183170122 0x1bc14087ef0435 0x10e416d868b0437)) (q (w 0x1584522887f166a 0xddc0ec80b90cfe 0x7661f38069091e 0x89433fc52b1525) (w 0x1bc38184b30d16 0x2e443f834306fe 0x284208468b948a 0x12cc16e8a91150e))) (q (q (w 0x2e443f8a4500de 0x123c23086cf05bb 0x2192208c3e700d2 0x24436082790c5a) (w 0x1a2c36784d30fde 0xf9c034806f0822 0x436981d90886 0x1b54506831c83b3)) (q (w 0x17620ecc89703b2 0x394340866b16da 0xb741a186b909ae 0x1bc05c8a450b66) (w 0x1184345828f06fe 0x123c37b828f00d2 0x7660ec81e503ce 0x26c112867f0ff1))))) (q (q (q (q (w 0x21fc04884b30142 0x2e41bf806f051e 0x123c0ec82dd8dc6 0x237a0ecc6f700d2) (w 0xddc0f282db1126 0xf9c10d868a87cf 0x123c147806905ba 0x1bdc5a88561166a)) (q (w 0x1bc23a81d906fe 0xd54037406980d2 0x24f414741d980d2 0x86e0378403160a) (w 0x1b9a147c9131061 0x20a216ec73309aa 0x9e43b343558f9e 0x1a44369418b8316))) (q (q (w 0x62c27b833b04e6 0xddc29280690002 0x237c27c864b03b2 0xa3a0c5c46103ca) (w 0x10ac16d827307fa 0x15845a88b350072 0x1bc0c582dd0436 0x1a41bb837f0002)) (q (w 0x76201cc1d9095a 0x131a01cc0390df2 0x154429e84c30356 0x236c2158a448317) (w 0x14144e188270316 0xe403483770e6a 0x62c4e8406983b2 0x7641bb85051386)))) (q (q (q (w 0x1d0410d843c8357 0x6ae00080390356 0xdfc23085851489 0xe43a089410436) (w 0x209a01cc0690002 0x7640d580390a0a 0xdac1ad403986ee 0x2c3c0c1880080d3)) (q (w 0xb2418e41ab84ba 0x76622082f1106e 0x9ce38884d30db5 0xa3e2b183e90b05) (w 0xb6e38d80010e1d 0x1bf216ec17b0939 0xd6e38286fb0072 0x109211ec23d05c5))) (q (q (w 0x1554262811105f2 0xb8e4c689870916 0x2ec217cc0b90fd1 0x14388436b8966) (w 0xd0c5a743e78002 0xd0419f88e08823 0x109600286d28683 0xcdc186443d8d8e)) (q (w 0x48c3a94441860a 0x91449244c589a6 0x16ec2d881f30116 0x640c1849f0bda) (w 0x22e24385d1138a 0x9161c684171331 0x1e2a24fc0e70d79 0x41421984d78972))))))) (q (q (q (q (q (q (w 0x12cc1dc41058172 0x2ec548892310fe 0x9e451840bb80de 0x1984282842b02ae) (w 0x55e28281568967 0x158e2b984570b51 0x1eb22c2c0510395 0x1a8c0ce462d835a)) (q (w 0x2c9c08d812d0bfa 0x17f649a823f1502 0x20f233fc4090afd 0x158447a82530236) (w 0x5f42fe817d0502 0x204c28980b50c5a 0xf2c14089250fc2 0x133c4e243cb81d2))) (q (q (w 0x32c0cd80d08a27 0x137c57e8b0e8337 0x18b621988d08bfb 0x2d5a345c2931371) (w 0x1af627c86918ac2 0x267a371c8430639 0xcdc19d88c702ba 0xcee3b28606866f)) (q (w 0x150c50b80250fc9 0x1be62038b168dcf 0x2c120f0c4ed03c1 0x1d4e34b831709ca) (w 0x2c3a3adc42b0cc1 0xafc41847738f32 0x22cc23742bf8ac2 0x6d40e983e48f2f)))) (q (q (q (w 0x10242e98468836b 0x7a41bd88e28ba7 0x1f0630487528f6f 0x14b4112880b097d) (w 0x16ea1bec53106fa 0x158c18e47cf84fe 0x20e42a885db0fd3 0x41450f47ef8526)) (q (w 0x13ac28f40d581aa 0x6d62a981b4820b 0x48c269883b1605 0x13d4132480b8502) (w 0x106020813884cb 0x13d605c8adf152d 0x99e15a82670571 0x13bc2c981890a41))) (q (q (w 0x148642b86c28313 0x12ea2c9ca490e39 0x11cc0c4481b8686 0xb4446d831d08ee) (w 0x15b4524857b0a0a 0x9be13786c28313 0x2562168c3271081 0x2a444d544778162)) (q (w 0x20f624589849077 0x91a0dbc509036d 0x21062b481f3050a 0x155417583d704c9) (w 0x215e0fa887c84cb 0x8ac460877504cd 0x8bc3f942678d86 0x21f602a899690cb))))) (q (q (q (q (w 0x59c3de81b10319 0xaec12481930606 0x8bc0f2855d0572 0xadc3e9852482cf) (w 0x1ad20c6c1e906f6 0x59c36e818d13f2 0x2aec4aa86028493 0x20cc245871d0246)) (q (w 0x3e412487230ac2 0x93c12a80f31556 0x28c3ec88470bea 0x7b40b386dd080e) (w 0x2aac423424990e2 0x7b458e80010b32 0x59c05182490da6 0x12c409187108493))) (q (q (w 0xade21980b9143e 0x26bc38842b98e16 0xa4c05c81570607 0x1c5c0f681670db6) (w 0x92438586db0572 0x2084374424982ce 0x273a3dec7230e76 0xb2c4e987e50052)) (q (w 0x187435f47d387c2 0x226c29b85390fa6 0x208413346bf83f6 0x99c124861d0d9e) (w 0x1fd2410c1670d82 0x203c40381b91046 0x1c6c36e871d0246 0x14dc29c87d31042)))) (q (q (q (w 0x7ec124861d1136 0x21f20b3c26702ce 0x53c0bf882f1502 0x13443cd880f0fea) (w 0x1cba124c12301f6 0x230c0b3426797c2 0x25f402188c682cf 0xc723cdc3770fa2)) (q (w 0xddc24183f500ce 0x1b1a3e8c9a307c6 0x2e43e8841d0e92 0xddc24189a30856) (w 0x1b2c1ec86c907c6 0x29ac38d416782ce 0xe5c051800107ee 0x2e418143f79186))) (q (q (w 0x1b6c38581ed0d1e 0x1afc38d430383f6 0x1b04461861d1172 0xabc29a858d09b6) (w 0xfdc181897b1136 0xabc2ad43039186 0x7ec18186f50b32 0x1b7443886da855f)) (q (w 0x28343f443038dbe 0xab443882b70e2e 0xab644d82b1112e 0x38c15689dd0e19) (w 0x1ad2156ca531136 0x1c6405189f901de 0xc0c15682b18e16 0x294c2ac83db0da6)))))) (q (q (q (q (q (w 0x153c36442ad9136 0x21c415b871687ef 0xade2a583f70c96 0x1b4c15b806d0605) (w 0x14dc29c854f0fa6 0x1b60fd8299055a 0x192c43882b90e2d 0xc0c15882ad82ce)) (q (w 0x23243dc87f30da6 0x59c157806d12f6 0x2aac423870a80db 0x1c440ab87168563) (w 0xadc2ca82ac856f 0x27a411282790246 0x38c0f680b913ba 0x1b415786d30562))) (q (q (w 0xab636088c302ce 0x1b3436082490d9d 0x187417787bd0532 0x1b603682ad07aa) (w 0x1b2436388710c95 0x926117886512f6 0x1b24156c0010d8d 0x8bc4bd8865055f)) (q (w 0x1b40b382490da6 0x38c31086ca80db 0x1b1c11586d31192 0x299436a822b12f6) (w 0x1c5c447870c845f 0x8bc3d7800107fa 0x23245328a0b0a6a 0x38c361822b12f6)))) (q (q (q (w 0x1b220b3c16700da 0x1b0c11581670fe6 0x3140a7406d80da 0x2c405a87550f3a) (w 0x48c403888d050a 0x4a449681a882cf 0x8ae14381a109fa 0x6a2117c1ad120d)) (q (w 0x68427e81291026 0x2b8414441a1850e 0x19243fc862b013e 0x14a41c282d90ba6) (w 0x27a41df88250786 0x7b405c82250252 0x92612a89728353 0x2f4a158c0fb0fad))) (q (q (w 0x894111823d033e 0xae61948936856f 0xe9c00e8499126d 0x69216cc79d109e) (w 0xba418241a5883a 0xe1632985e48607 0x2bb205bc83f016d 0x28c2dc41f183e2)) (q (w 0x136c15e8a108a9f 0x1b2401c86c68ab7 0x6961ee81a48b1b 0x16e638e80390e21) (w 0x8122f2c65d0d85 0x974587861d8306 0xd8c34a84e48c43 0xff45284325864a))))) (q (q (q (q (w 0x194e011800c86c7 0x1c621f3c3e70e39 0x1024462465d8d4e 0x1a9e04f895e8d2b) (w 0x25ba35fc2510e9d 0x438c46f58a56 0x1d5612d86088e9f 0x15d237ac6f50401)) (q (w 0x1b0a3d7c84b07fa 0x9643d74007800e 0x1f4650480068f7b 0x1eea3e9cbd70e59) (w 0xf6c3c247bb8a9a 0x7e40548214901f 0x208e12c87d89043 0x299a216c42d0f91))) (q (q (w 0x55a3e4c6c3045a 0x1f2436a89e904f2 0x299c36a47c98daa 0x2bc08e88449097) (w 0x1c32422cba91022 0x215c113474f8e9e 0x9743ea48578446 0x1f52432c1ff0fab)) (q (w 0x1b5204ec09d014a 0x20144b7475b8eb6 0x9e51780268fab 0x1bf2402c3470dad) (w 0x233a43ec6fb0002 0x1a4427c84c7023a 0x1b4c4b586d50502 0xf8c37f87190e9e)))) (q (q (q (w 0xf6c24587850a9a 0x25843fd44c78f0a 0xd342ef8925014e 0x1dc35b45df8502) (w 0x2e42a6850510d2 0x2cdc26440778e32 0x2d5c16b828109f2 0x1dc36a856110e6)) (q (w 0x1c6405c86d30dbe 0x18145b68b4480ef 0x10dc26c86870d02 0xdfc36986570872) (w 0x4ec5a9822d1096 0x1c643a7872500ee 0x1b0c25685570dfe 0x288a03bc80f098e))) (q (q (w 0x1e0c03b44c7823a 0xa040ab86d480ef 0x1dc07044c984f2 0x1b0c566878507c2) (w 0x3863dd86c280ef 0x1dc2828aff0a45 0x21a4359837b00e6 0xf6c38580b90992)) (q (w 0x1ddc07080770db6 0x1ce3c2855700da 0x38625884b30da9 0x1ce3c283e100e5) (w 0x1e1436183db0d5d 0x14243da44b380ee 0x122c4c8883d040e 0x4435822d0966))))))))) (q (q (q (q (q (q (q (q (w 0x1b22103c0730d86 0x2072259c78507b6 0x1b4c2038a4f0eb6 0x12cc03b8073040e) (w 0xf6c07086fc80e7 0x1dc3c2806d00e6 0xf841ed870a80e7 0x64c17e865880ef)) (q (w 0x3862b687791466 0x3841fa85910639 0x55c3308231156a 0x1534036886b0a0a) (w 0x38636a807303f6 0x7ec34783e30e31 0xbec45d415780e6 0x13a45d1898d02aa))) (q (q (w 0x1cc0fd886b030e 0x2a9c0cb87e082ab 0x2ea43f18925016a 0x18bc37e80e90502) (w 0x218455f8a731556 0x1c6c05181ed095a 0x55403981fb0d1e 0x1dc07083db02ae)) (q (w 0x1e1403981fb0d1e 0x5565f0807281c3 0x9640abc06d0eed 0x1b4c0f6855703fe) (w 0x55403980fb01c2 0xee411141558f0a 0x12b41e083bf0686 0x55405c807303da)))) (q (q (q (w 0x7b425980b9044a 0x27ac0ab418780e6 0xdfc38686db0f92 0x155c0aa81870966) (w 0x1e1436983e107c6 0x1a143e4415581c2 0x1c3438786db1322 0x1e1436983e107c6)) (q (w 0x1bfa0abc15501c2 0x1b7c3a8825910c6 0xf8c2a6815710e2 0x1cc07087850da6) (w 0x2cc44ff41578966 0x211c43880f30e4a 0x1b4c1f180730146 0x12cc0aa80e10f0a))) (q (q (w 0xbec5da88ba830f 0x2e403981ed040f 0xf840c3870f0966 0x27fa118c1550f0a) (w 0x1cc0f68231102a 0x1e141f081870e1e 0x2194112423182aa 0x38436980f303da)) (q (w 0x26425980b902ae 0x3860398231013e 0x1c3c070820713fd 0x7b425980b9030e) (w 0x5543c283e100e6 0x386483876280e7 0x16020aac0990195 0x180a0a4c25d0292))))) (q (q (q (q (w 0x8b436141578826 0x237c2278514830f 0x2b2c4be8b0b02ba 0x107c1d7858f0016) (w 0x231c27782d4840f 0x2402d858b12fe 0xd443cd82f708e6 0x14dc29c820702b6)) (q (w 0x1cc45685590a6a 0x56e1f187951192 0xd5429281af0f99 0x23ac3ae82c90672) (w 0xf8c039805b118e 0x28a4036815b06ee 0x267c19c875c82b7 0x25f4475830502ba))) (q (q (w 0x23241bb807302b6 0x237a0adc3e307b2 0xd441ab88eb02ba 0x56e1f188c902b6) (w 0x6bc0b984f7133d 0xddc18688290f9a 0x2e45d486c282bb 0x81e3ca86c282e7)) (q (w 0xddc0ae833708f1 0x8b61f180730aba 0x14dc1fe80f31065 0x8b45298479040a) (w 0x1b4c2b0825906ee 0x277c1f1815b1452 0xfdc2ac422d8146 0x8b6116800107c6)))) (q (q (q (w 0x11e41ec83fd14f1 0x56c051822d06ee 0xf8c10383e30ebe 0x1bec4eb8172840f) (w 0xf6438541738ebe 0x5ce4ef820702e6 0x1e541fe86ab0d89 0xf8c4ef875f1512)) (q (w 0x2a22103c15b02e6 0x5cc10386d3083e 0x9ec3e7415b82b6 0x81e26686c282e7) (w 0x2eda022c04505ed 0x1254109422d946e 0x84e1bf8b350afe 0x84c295836b0449))) (q (q (w 0x18ec05d887f0036 0x2ee203806f0df2 0x84e094812b0675 0x9f207ec0fd078d) (w 0xdcc3e342318ee6 0x14344fd85a684fb 0xc3622e866685ab 0x1b0a19bc2591129)) (q (w 0x100423541f983f2 0x25bc0bd8a208677 0xd4612b87990552 0x1b0a085c10b0d85) (w 0x844361420f841e 0x85610a86c28423 0x2b210bc2170d85 0x2a436140ad83f6)))))) (q (q (q (q (q (w 0x82610486c28153 0x1b0a055c0ab0d85 0x8a4361420b8416 0x7de0fb86c28453) (w 0x1b0a135c26b0d85 0x45436141118222 0x8ce0fd8232822b 0x1b0a08cc1fb0231)) (q (w 0x1dac361420d841a 0xdae3fe86c286af 0x1b0a02ec05d0d85 0x87436143b98ede) (w 0xf6e3d986c2843b 0x285a04ac0950d85 0x21e436143f783f6 0x11ce54786c2889f))) (q (q (w 0x1b0a24acb070d85 0x21436143f387e6 0x12ce50c86c2810b 0x1b0a08bc1170d85) (w 0x12a4361433d867a 0x5d60ba86c28953 0x24a222c4450d85 0x1ec4361409383f6)) (q (w 0x13364c286c28993 0x2a26cc1fb1121 0xb8c361400b83f6 0x13de0fd86e685c7) (w 0xcd2284c8210d85 0x20f436141fb83f6 0xb043e58a72866b 0x4c008885e8583)))) (q (q (q (w 0xe3c099800c8a9b 0x1c4c03987108267 0x157605a8b5e8ab3 0x15842cf88050e8d) (w 0x18be48380cc8b23 0x19660528bad0409 0x2c6a330c9ad0dad 0x199e0f68225105e)) (q (w 0x199a340c09f1475 0x3e407a8807050a 0x1564000871c81eb 0x183e1eb860e81f3) (w 0x1d52010c0210a41 0x1144544466784a6 0x1a1e2258a888d0b 0x105c18e80bf0b59))) (q (q (w 0x194a347c687083a 0xc1e1d58307153a 0xe2c183876d0019 0x1a1c1eb89ef05ca) (w 0xc7422383770d1e 0xb963438417083a 0xc1e20c842110a5 0xf0c3c584b90e21)) (q (w 0x10cc05c8a1f0962 0x1dc41e143ab8e16 0x7dc1264419943e 0x1efc18f831d0aee) (w 0xad4512850703aa 0x93c0c2851b0a4a 0xff4418858309b6 0x10ac21c843708fe))))) (q (q (q (q (w 0x9e437d80f10832 0x155c05c87670f4a 0xab438a856106ee 0x48c27a8ab883ab) (w 0x2e43888273049b 0x1c2c09d81d50276 0xb720eac3ab0e1a 0x15ac386417f82fe)) (q (w 0x166415681d5000e 0x2a5c38541d584de 0x21ec2d585530856 0x1c44091890f09f2) (w 0x75438b83db1492 0x1b6c13785990e1e 0x114c2d241d58952 0x1662139c5530ae6))) (q (q (w 0xb4416c42ad84de 0xad62b08407074e 0xb46427891d05b1 0x5216cc58d0da1) (w 0x560e5806b06c2 0xec4014818f0231 0x14dc29c8baf0946 0x1ae19584e48053)) (q (w 0x2c1216ec1110955 0x28b2189c313126e 0x101c19b8259073e 0x68c0d38806863f) (w 0xe7e375871a834f 0x2c8459780fb00d5 0x2643d3406b82da 0x218424e879d0ba2)))) (q (q (q (w 0xeae0f68487099e 0x1121edc0f10889 0x1ab2022c46f01c6 0xdec365842195b6) (w 0xb2c182835d06ee 0x1e044e9443787fa 0x1ac40798427071a 0x1430c82f70bc2)) (q (w 0x10e62308437076e 0x20c426d8b430955 0x1b4c469809707fa 0x11161658a0f07ca) (w 0x38c073818d0d59 0x93c22286d50fb6 0x1b4c34e88950d8a 0x283c1fe82cb07ca))) (q (q (w 0x10e436488d3012e 0x10e620f865c831b 0x148a222c18d0d95 0x46418e815906a6) (w 0x2ebc2518025031e 0x9141bb82cb0a6e 0x1732012c69f083a 0x215424041198916)) (q (w 0x27f404b804b06ee 0x9408c897d001a 0x111434f8245083a 0x13dc4e94025886e) (w 0x94165805f0046 0x1b2a011c4450d3e 0x634011802585ca 0x8c1ea86d08047))))))) (q (q (q (q (q (q (w 0x8e01186d08233 0xb2c0ad80291135 0xa43e286188053 0xd3c17b82ff06a6) (w 0x10dc08c802300e6 0x1a7c21340238596 0x7ec2a1805b103e 0x2c26c89d310ba)) (q (w 0x2616580230012 0x150c1c782d30159 0xb2c00483ad076a 0x341b481e28013) (w 0xb2c1c7831d07ee 0xc741b483028017 0x24264800c8047 0xdc413a40298596))) (q (q (w 0x150c1dc40238046 0x8c01440ad822e 0x8e00480ad0596 0xc6c1ae80450d95) (w 0x9d41fc83fd048a 0x3429b89e70916 0xeb41fa84c9015a 0x8c1c682cb0012)) (q (w 0x34407180de8053 0xc2c025803f007a 0xfd44e980970052 0x341c683ad07f2) (w 0x2426480ad0046 0xaec43640298596 0x1464365846f01c6 0x1f94251820b041a)))) (q (q (q (w 0xff413a835d0052 0xe3400689d3075a 0x13240568023048a 0x2e7a004c2cb0012) (w 0x154356402386f6 0x294404b86c101a2 0x108401183fd071a 0xdc418e835d06f6)) (q (w 0x1e04528402386d2 0xa6079883107fa 0x12c4390403d8bc2 0x136c2748133007a) (w 0x2dac4c686830daa 0xbf41e982cb010a 0x44201ec0230012 0xa626d80230052))) (q (q (w 0x25c35c86210d29 0xff423683b301ce 0x1b2458a8433149a 0xf4c01484a31642) (w 0xf4165837b06ba 0x8c08880f30012 0x172c28b8b828053 0x6a435c40458b56)) (q (w 0x114215846d01ce 0x1b144c4835d0526 0x25c1b140458d92 0x11412c869d122e) (w 0xf4c01e82cb06f6 0x8c08880f30012 0x11b2014c0290daa 0xf62d2842b173e))))) (q (q (q (q (w 0x2e7c04b87590d91 0x1b52022c3d314a2 0xf402283fd1062 0x12ac29e84db0a2e) (w 0xd740148baf0fca 0xa600482cb06f6 0x127c00280e70d69 0x35c4da8176807b)) (q (w 0x1d042b986e507f6 0x43c390831d0866 0x11bc23683fd0856 0x26241b4837106ba) (w 0xa401e82cb0046 0x8e00483d306f6 0x1b2a014c38d0639 0xdc41b480290046))) (q (q (w 0x1b2a011c00907ba 0xc72014c00907ba 0x11629e8573103e 0x15627681150955) (w 0x1e2c20884b90fe1 0x10242008a971056 0x10cc5678831050e 0xf4c36440858172)) (q (w 0x136c04240ad8012 0x1ce2042c029015a 0x2a5c415878b0972 0x10cc04280b90962) (w 0x21601484e9015a 0x2a5c41584d70585 0x35e04f84330172 0xb743ce813b0d92)))) (q (q (q (w 0x3cc014800907a6 0x37e16580850956 0x48c0a78bc3097d 0x1b7438e84d3021f) (w 0x2e4269824c8233 0x1e2c090802a8267 0x287c2e9882b085a 0x10cc09987390ac2)) (q (w 0x46400286c10172 0x12ac24280f301be 0xb2c04284a3131a 0xa4011800907a6) (w 0xb2c08786ce8057 0x20ea042c6c10046 0x13c2b880cf028e 0x37e05c80e91362))) (q (q (w 0x254c0f488970041 0x1ae43eb80df0e06 0x147436088e709a6 0xe5c05c80850da6) (w 0x1401580290046 0xbe433f87388043 0x16cc112842d096e 0x14b4293852f0172)) (q (w 0x121451c84a309b6 0xb2c010852f0a5a 0xbb2010c0050052 0x14c442885b308ca) (w 0x21605c8a97044a 0x37e37484670431 0x21406f81230d9d 0x14f427686d309b6)))))) (q (q (q (q (q (w 0x2ebc5d087e50956 0x8c165802101e6 0x86002802b0052 0x136c5be811d0109) (w 0x844c686d30daa 0xac01480230596 0x14dc27f4021800a 0x8601080ac8047)) (q (w 0xa60798b130221 0x216285845f0045 0xb2c01089890dc9 0x14dc5d087e9010a) (w 0xb2c01089890dca 0x7fc014822c810b 0xa608881ed01e6 0x4444418763087a))) (q (q (w 0x25c1d983fd0172 0x21407981110f3a 0x84165802b072e 0xac36a4085815a) (w 0xe340054085810a 0x95c1488b628017 0xa439c89590256 0x4745be8a5107fa)) (q (w 0x220c0ff819f0476 0x25c04c809f13d2 0x1b5407980050f3a 0x44400581ed0056) (w 0x207c01081130fca 0x2e05680b9010a 0x1b42010c8a30955 0x2600483e10016)))) (q (q (q (w 0x1bd2005c50f06d5 0x13c1dd402984b2 0x8c415240858336 0x37e11a87f0815b) (w 0xcea087c6670389 0x69c2cf4113885e 0x51e12881ee8233 0x1d4a0a7c17b1001)) (q (w 0x18f416f4159867e 0x31c2cf85ff0a4e 0x63e27e88f4831b 0x8f4113812712b9) (w 0x49c403419b816a 0xdc3b14127850e 0xc843224037900e 0x170410a41c5874e))) (q (q (w 0x1ea45528a2c83c7 0xb7a0f7c40704b2 0x18f434d81fb8a06 0x29605282c08417) (w 0x2e43a484310175 0x233418e40bb8dee 0x8361eb844d0936 0x163210cc3970b19)) (q (w 0x1b420a422d8ad6 0x8b6145856b045a 0xc32118c037154d 0xa1c08c42358aa6) (w 0x8f6203884e8233 0x91605880b50b61 0x93638b80010e45 0x1b02145c4e914ed))))) (q (q (q (q (w 0x774433415b82b6 0x199c4bb846283bb 0x44c3248317015a 0x2b62b080eb0f12) (w 0x1f02089c1690d81 0x79436041699526 0x44608886c083cb 0x1bda15dc0190295)) (q (w 0xac38642c18df2 0x594360402b8e5a 0x144429e88da82cb 0x117434542c388b2) (w 0xb4e16b84c68597 0x8c13c8af5044e 0x154428280b91116 0xbb607d87d485bb))) (q (q (w 0x2062063c23b018d 0x2b9a17cc56d0aa6 0x21bc5ab82fd868e 0x102c2c842ff8a56) (w 0xddc3e243038806 0x28b412781e2861b 0x874363431b880e 0xbce22d82f28643)) (q (w 0x1eda07cc3e701f1 0xf74379433b81de 0xd4e59a86f6869f 0x22f219ec0090679) (w 0x13f4211436385ca 0x86e10d86f686d3 0x2a1b8c5611529 0x2842a6400b8b12)))) (q (q (q (w 0xc62438030871b 0x1b020edc1db0d81 0x42c360410d821a 0x8a611486c08217) (w 0x1b020f3c1e70d81 0x18436041d183a2 0x16e02d86c080c3 0x1b02097c12f0d81)) (q (w 0x17c36041318262 0x61e0c386c080bf 0x1b020b0c1610d81 0x58c360415f82be) (w 0x4de09d813682c7 0x8da09ac13b0269 0x2c40aa413b8276 0x144c2e483a682ab))) (q (q (w 0xa92045c4cf0116 0x214211bc2a70cf2 0x444253438f89b6 0x69c09484bc875b) (w 0x4d60d881348767 0x7fc092853116c1 0xf3403585d8824b 0x1a6404c85bd0b6e)) (q (w 0x21402780530d2e 0x25dc184405384b2 0x7cc0d182fe80d7 0x1e5a042c223044e) (w 0x6c6237833f051e 0xc40de85b70bb1 0x6c60d8846a83ff 0x20ac2e9834501bd)))))))) (q (q (q (q (q (q (q (w 0x1584219862d149a 0x2d5c07b808481bf 0xc72042c5610502 0x19e03383bd0de6) (w 0x27c06680110405 0x3de29889c6819b 0x88e1d283270589 0x16f2147c3770c1d)) (q (w 0xf2217fc7650dda 0x252c17dc3cf05f6 0x12ac25282c90a6e 0xb2625582cf127e) (w 0x5da159c2290565 0x1ea2167c1db03a2 0x112c3854309880e 0x16cc25b8882864f))) (q (q (w 0x3e21a2c52d0172 0xed61db830f000a 0x1c321dec4d50f79 0xf3e04b80a311a6) (w 0x1c921eac2790385 0x1cc39484d516d6 0x14bc3f5897487c3 0x48c260894509f2)) (q (w 0xebc3ee821087eb 0xfc021898e8423 0x44c5d98164807f 0x7400d879c8087) (w 0xf041a183be82cb 0xf345c88768877f 0xa0c0c741c18382 0x137c07f849c831f)))) (q (q (q (w 0x1bfc165872687ef 0x2424b42cb8e5a 0xa362a9828c87f3 0xfee0f282930565) (w 0x162c1b5833305a9 0xb562b684ef1482 0xa36375828d0d89 0x57a201c9c10d15)) (q (w 0x179409783a9007e 0x15040fb800d0b1e 0x125410b820f0156 0x79413782290a12) (w 0x2ae091884c807f 0x1492097c22d0df5 0x62a0afc4ed03b6 0x14144e1818b904e))) (q (q (w 0x2bc0408a98842f 0x2ac11382d709f2 0xea62248123171e 0x107620b844308fd) (w 0x1202210c78f02c5 0xd3c1bb841d0d12 0x19f437d434f87ba 0x96420381b0883b)) (q (w 0x108e1bc84768363 0x1afc3a281ad1286 0x7b40d887390146 0x2840ff82b88363) (w 0x109e5928b050136 0x214221bc0550469 0x6fc0cb8221064a 0x1d4c304827f054e))))) (q (q (q (q (w 0x20fc4d0846f067e 0x3a420389b308d6 0x6fe1f583ec832f 0x153c11e855b074d) (w 0x89a192c4070146 0x1fa2109c0c30426 0x13e44ba43ed9396 0x7b451b82d0887b)) (q (w 0x16f40dc827685a3 0x12c01680b10226 0x344065837901e6 0x3a405181ad108e) (w 0xb4213bc5570466 0x9dc3624379880e 0x8be11780ca84ef 0x41a13bc2770d95))) (q (q (w 0x60c24c82c516fe 0x196410289030816 0x28c12c88170052 0x110e1bb88a8820f) (w 0x1b4a222c1d3174d 0x11244dd8445020e 0xa213bc6c504ee 0x1b1a014cae112f2)) (q (w 0x1a8c0fd427784ee 0x24843288b010c86 0x11a0fdc487037a 0x22438d81fb037a) (w 0x1d1406886d3005a 0x1c7407480a31412 0x11e2ca806f0e32 0xc243a183290c69)))) (q (q (q (w 0x1bdc1bf821b0582 0x1bdc1cf86d283f7 0x1b221cfc24f04b2 0x7ee1cf865903f6) (w 0x41e32e81070e55 0x1cba0fdc4cf03f5 0x3e439c81ef063e 0x9dc023810703f6)) (q (w 0x1b4a023c2770432 0x21f437f81d7064a 0x155c023835b083a 0x144a023c6c704ee) (w 0x228207cc5c90732 0x7c4d081c5084e 0xbea0fdc787067e 0xeb408b800d0182))) (q (q (w 0x3062a2854703f2 0xe1208bc2070da5 0xe0407c808b073a 0xa5c13d89bf15e2) (w 0x3a44908031037a 0x6c189408b890e 0xcfc45081c5164a 0x22743c3883f1342)) (q (w 0x1bc2ca80e901f3 0x7fc3674219880e 0x3a44b183850136 0x45e08b84070432) (w 0x32c0e58051120d 0x16ec3b2860b01a2 0x9ec0bf86070c06 0x1742028c2a50552)))))) (q (q (q (q (q (w 0x32c48380130022 0x181c301876501a2 0xc4028825b04a6 0x1b2a0bfc487037a) (w 0xc6a08bc047022e 0x44421b80c1057a 0x45c36240c18aa6 0xc40de8050822f)) (q (w 0x22438d808b090e 0x146074806f0da6 0x14420381fb1139 0x107438e871901d2) (w 0x1bc0238595022e 0xaf42a281e280a3 0x136c044c4ab094a 0x45e02382068117))) (q (q (w 0x5fc11a815f0d99 0x38c36986c50d9e 0x14408b837713e2 0x1462ab805105b2) (w 0x57e22e80c10d95 0x125c074840701f1 0x3e61db859502be 0x1b4c07c84cf0d9d)) (q (w 0x3e60238051040e 0x3062ca829b0181 0x57e203885914a9 0x1bfc38380c103ad) (w 0x144023820701f2 0xfb406d882c8183 0x8d40ed88430852 0x11242a989bb13e2)))) (q (q (q (w 0x306060811707ae 0x8642d82bd0041 0x2ea07cc4cf0e35 0x3e438e40bb8436) (w 0x3e208bc4970176 0x3e600083e7067a 0x1b4c24781970d95 0x14402380f9022e)) (q (w 0x30416c86c50182 0x22a023c6c70aae 0x158c3714051849e 0x154c5068293046a) (w 0x1b22045c04703ca 0x1b1c051808b0122 0x26d44588b808117 0x2834290824b0a1a))) (q (q (w 0x7941fd809184de 0x180a023c0470116 0x1f4383408b845e 0x2704057849280fb) (w 0x4742ca82f91106 0x20d402385051406 0x28c1bc807c8183 0x30602380c10dfe)) (q (w 0x2ad44db82e71701 0x14142a886d30fee 0x282408340f9808e 0x1bf207cc0c101f2) (w 0x30407c86ff17ae 0x85c288836e8183 0x15ec22488db0a7a 0x209c37285a681f3))))) (q (q (q (q (w 0x14142a88377042e 0xc72060c0470182 0x41e28282730586 0x30606087ef008d) (w 0x74c16a82730639 0x2e4403c82a6822f 0xd7c18b8649115e 0x1b4a03cc36101d2)) (q (w 0x5fe2a88505022e 0x74457884c307a9 0x136c28f81b903b6 0x10ac19f88a1160a) (w 0x2274235883f06ba 0x101c282859501d2 0x1b140bf83b7032f 0x5fe36580470182))) (q (q (w 0x11c06084b30da5 0x11c05d81968183 0x2ec37e40c18182 0xb7205dc17f0182) (w 0x2ec38c8a450856 0x11c3f7804702fe 0x11c07c858c8177 0x16a2023c6c70176)) (q (w 0x9e405782d71496 0x154c56b888d171e 0x14fc16b83f48177 0x3062a983c9078e) (w 0x1e720bfc88d015e 0x159444f4197827e 0x10f20ebc25503a3 0x48c113808304f2)))) (q (q (q (w 0xb5c29f833083b7 0x2bc22484c503b6 0x1522060c4490182 0xf5c06041db83ee) (w 0x164c36940c189a6 0x1954524873283c7 0x4120fbc04709aa 0x24a439c41cf839e)) (q (w 0x3a45b3808a83f7 0x9fc13d80470146 0x7dc51f81fa842f 0x98a0fdc04709a6) (w 0x154c49581d305aa 0x2e2c2fc89348433 0x85c10c800714c2 0x9ec023827903f6))) (q (q (w 0x25e20fdc3b704fe 0xc2451685f50652 0x7be12c81ed03de 0x85e2038b7b1459) (w 0x20fc235815908dd 0x18243468217053a 0x101c13f827b02e6 0x2984247825b02b3)) (q (w 0x7ec0f783b7000e 0x5ce023827b04fe 0x13540ac825b14c1 0x7ee37b86c882b3) (w 0x123c003421982e6 0x92e03786c88437 0x11c10c815902e6 0x1b2449486d282b3))))))) (q (q (q (q (q (w 0xb420b9c2790dee 0x98e20382198146 0x28b42c381530571 0x97a13bc4070eae) (w 0x42608485ef0c36 0x9dc11d8bb7029a 0x2d240a983a684bf 0x7d4043822482a7)) (q (w 0x98c10d825e810f 0x18aa0fac40702a6 0x534090828905fe 0x101c0a985870306) (w 0x10fa0c1c16b02da 0x97e1628311003e 0x8f4090809b0c3d 0x60c0c08185029a))) (q (q (w 0x98c0fa840702a6 0x161c00d82b88243 0x536203815f145a 0xe9a084c4d50211) (w 0x60e203823d0572 0x8941d082b910a1 0x52c0c180c50706 0x98c2038bb70212)) (q (w 0x48426a814d0476 0x74009814a8213 0xe9c00782ba8027 0x4244ae811f0026) (w 0x98c203814d0476 0xa22007c12109aa 0xca416286310c46 0x101c2ca8a2d0b0e)))) (q (q (q (w 0x97a009c04709aa 0x189431586330cf6 0x614582874b0512 0xedc20385950026) (w 0x5ac0b6804709aa 0x57c00d8a2c8027 0x8f400d874a8213 0x3c0098109030a)) (q (w 0x11c2ca83b70242 0x3e0b9840702b2 0x11a421581c30d9d 0x157c05e8983003e) (w 0xae4548857f10a2 0x9e42ca814d176e 0x1bc26a84d3080e 0x11c31d82c10036))) (q (q (w 0xb8429580bc8027 0xb141df83c106a6 0x189c319864106b2 0x5ac14486250c52) (w 0x135400d801302da 0xdfc31d82c109a6 0x5cc00786c900de 0x3e023859502b2)) (q (w 0x1c9c282802307dd 0x3e00786ca803f 0x28fc16b88730e31 0x1354393872507c2) (w 0x160a011c04709a6 0x235205ec2a9114a 0xddc2828ae30316 0x14940ef86c48213))))) (q (q (q (w 0x1ce208fc4f306e6 0x45436641218182 0x52e2ab813b041e 0x9640a5890f0d9d) (w 0xdcc14c80bd049e 0x157c2b9831d0242 0x16a427c85050a82 0x290c22488f70b56)) (q (w 0x1b2402389cb0aa6 0x47c47b40bd84f2 0x154c2d48573063a 0x272c01c86c90892) (w 0x3c01c80bd023f 0x11432a400f84f2 0x154c22480f90b52 0x16e2022c9cb008e))) (q (w 0x11c26980450212 0x2f60078af0808b 0x13e416b80af0b5d 0x48c055898b044e) (w 0x2f400f80ab8aa6 0x7e22e800f008e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16979255381),(2,139102516093015),(3,1026874047126208553),(4,1876181),(5,9335047911177784369204),(7,9408794307239032119344),(9,42373442546001751009387348321798447148),(10,3390080791251400998552736499807782449195302917),(15,42373686157773708394444648528457769008),(16,8449347444823514849340),(17,77077286096607280269885525),(18,14430150752),(19,1013429777422925957),(20,309515235771033296773925142548),(21,9371977436912543334484),(24,544992186538917895),(25,4021840617514677665836),(27,4161183751),(28,123703179010133),(30,64685390310944585299009569),(31,76472491149949824915636264),(32,126455515504777),(33,8486331026406911295528),(34,9408852904069013905513),(35,140201960611880),(36,140203236565127),(38,1764730585858829741031511661101060),(39,47831507533831),(40,69217054195936639607873588),(41,2535516621670294603472449621532704),(42,125907236134964),(44,76170591758970140204089492),(45,9195020328),(46,140204712501300),(47,9195003944),(48,9731907624),(49,468430992672440327),(51,1013428677710053536),(52,8781663611061588770958),(53,38387896039554180803002384),(54,2040001),(55,66527433515093),(56,122610378350624),(57,2040039),(58,17114456236),(59,136903760986196),(60,29319771922438528115769361),(61,4021840617514879008812),(62,9408879927316179812416),(64,140203706269907),(65,495453140527947798),(66,4686036000757518966806),(67,2550308883),(68,71335072812815776356147252),(69,2140061028622279114772),(70,155037179535383),(72,1148524020536574004),(73,83023128199221),(74,959351393092788276),(78,37782068084198409412861973),(82,55531041890309),(83,2751725575),(84,117107988783156),(85,631416523351488244923574501417),(86,4686035998007196393489),(89,4464548965584940474433),(91,101554380970547025157554192),(93,77077212323132438330384425),(94,77076842964908749667967024),(96,9408852905713650688041),(99,69826370838587),(100,1139531664957341856),(102,29140413759493),(106,4685936918816468164630),(107,4685909891718393954325),(111,572025878998687831),(112,218257219297284),(122,571986292485963813),(123,30226281675577079130800132),(124,140203236532439),(126,8191327264457341583492),(128,3984965149814423920645),(130,1071982619355881648),(131,140203236450508),(133,95118829191208),(134,95118829854760),(135,123617277034373528068292625),(136,125905154768936),(137,828759099466383400),(138,125905692565556),(139,9408979023553499947060),(140,69827176079407),(141,572024229395554366),(143,9408852891969755193408),(146,2109620688964945342835172097466404),(147,69822545518599),(151,1139534415010627648),(152,127005338427432),(153,572023680042459177),(154,105014568730665),(155,126455045472297),(157,136352328261673),(158,292768064666509353),(161,68725651152941),(163,35738087759892),(164,563017027187785773),(166,4612136431722143645740),(167,32988906004525),(168,4686036000755103023164),(169,3837337145229770563589),(170,3557031955),(171,2140061028622279188501),(173,16711950376),(174,628949710770138119617751187660),(176,828759099600830504),(177,792724804889280552),(178,4630945797),(179,572014334193344553),(180,2535603288052326241976796079046700),(184,220455974060076),(185,140196054736959),(186,139102986395700),(191,631416523388494323061677793321),(195,136901613223976),(196,1148557008704381089),(198,2576138397908276654113774499119148),(199,572025879065534511),(200,8781713125361339580448),(201,13960208573),(203,238713322856415241),(205,2361462498150314246151),(206,1648378493358686257),(208,69825900986415),(210,123709353992340),(211,7449518127),(212,311998672632244966467196944437),(213,69827377405997),(214,3557031941),(216,76170812574891441861861408),(218,1148557008100319445),(219,8523251542751781896337),(222,3837386693622905561120),(223,53882311630898),(224,1819489986874253350),(225,1148555359436914878),(226,3394583760066339667988),(230,972895723387936791),(231,1071982620563841200),(232,563003285440004155),(233,140204712845519),(234,9335007370529028603956),(235,563003285439995957),(236,127008962781399),(237,9076816018191838306356),(238,869299194170900625),(240,125908041441425),(241,9408803352374055583830),(242,12953460776),(243,11879456808),(245,15503843494),(247,309514329408709981878064889897),(248,549493036447866899),(251,77077433670597804372729961),(252,12013690932),(253,14362312789),(255,20771641863224014104114126605875560452),(259,140204712845364),(260,103916265185332),(261,970583075800442688314964295726),(262,139103322169504),(263,846777896962129972),(264,4381527900320891116878976013778996),(265,31132976080824297559695381),(266,846774597487591476),(267,110016861721362977041907756),(268,68725651447861),(269,454916894450155561),(270,117107988676660),(271,31435797989182994966487072),(273,97926681156481205154250756),(276,106115287646248),(277,572014334193319983),(278,16980385985),(279,218256615145492),(280,252558508319983662220550750212),(281,136352328261685),(282,17114521772),(283,35738288914454),(288,127008023158934),(289,30829748429675369062522886),(290,26105536516),(292,68725651234869),(293,117655865196629),(294,1144053407936053374),(306,1071983720008499415),(307,8486529150702231920681),(309,139100906020916),(310,17114579119),(311,139101174472756),(313,140203706245335),(314,118761216049287),(318,1139534415682797773),(325,139103590383780),(326,1148557008570081344),(327,127008694263944),(328,216057591799814),(330,13503588675189469765710),(333,1004420927289540672),(337,563017027993190445),(342,139103590424628),(343,16980295892),(344,563005482315620374),(345,7121298999746991915048),(346,38388006895678800341073940),(347,4575080794194580906006),(348,490947339595644932),(351,38388006873149258003284014),(352,53332153114692),(356,1062975420570943652),(357,8265109688217842221120),(359,12483698728),(360,563000536660877332),(361,140203235270695),(364,136354543091924),(365,1139536064413335652),(366,140203236507735),(367,98531513050719486512644174),(369,8781713155606768705588),(370,15101255893),(374,37782916828106973918961705),(375,17114800341),(376,127008962699471),(377,118761685901447),(378,1040450275608510599),(382,4095636603756207259692),(383,1824008432324231172),(385,38388006891179600975142974),(387,1139534415615680711),(390,139104194699489),(391,139103723774005),(395,224306412503116),(400,81922609545268),(401,8523595835),(403,1013432525932642388),(406,68725584339004),(410,127008962355252),(411,563000535318700052),(413,12953198727),(414,140204712960052),(416,69827377635407),(418,56631493320757),(422,572025876515348512),(423,140202833780896),(424,562985691106353184),(426,1135037963283595461),(427,1139511872674177076),(433,1139534415212888240),(435,2140020493476518051844),(436,572014334193737775),(437,139100905914420),(440,572025876515356719),(442,139101979672721),(446,74357129228999522687541286),(450,3726679202636423757844),(452,14351972260597132320786),(454,46732801024005),(455,130300517253171),(456,9076811514592278274198),(457,1040453574210543748),(458,9076816019291618295955),(461,572024229395554336),(468,77077323003596880587767849),(469,4464575992128224919558),(473,468430992672464943),(474,1139477233024032821),(476,972894631594336308),(477,224853684822022),(478,534854476883409767271974215721),(479,47834259382294),(485,572013234279161896),(486,1819489987478298665),(487,8449617710279448502293),(492,16711950551),(493,123708011642932),(498,139103053717710),(499,1139537163924217958),(504,14757823148216879308818),(505,1148557008100360244),(507,4612154448320548741165),(508,8486511197329034125408),(513,77078319199895483877146748),(519,1567320846489067604),(520,69827377619015),(521,14646976032443782733845),(522,1139547059529613432),(524,1040401339219894294),(528,6493992579054998716438),(529,17115128945972093891309668744850210820),(530,117106310848599),(534,53332421566486),(540,9335047914476721348704),(544,8412710711890688999622),(545,123709823836320),(550,1139534415481471191),(551,118211795263540),(568,9371981942711529709673),(569,8117526774614909304884),(570,126451958226985),(571,31131979902594524645613572),(573,17593729712135),(574,123709488275616),(580,216060880781411),(584,1013430876934693071),(592,468400752277372945),(599,140204712976577),(601,140204712976436),(614,125909249400884),(625,4575283477618826264620),(627,68723839295520),(656,106115557081140),(669,1148557009174118615),(684,116556286443604),(686,2751627271),(693,15101255873),(695,123709488226324),(696,2147663877),(698,4612140932571314167849),(702,69825297129494),(706,91880170278820815613009925),(710,123709421158521),(712,38388006891177951707627582),(716,139103590424764),(717,6912925703),(718,562985690569449504),(725,140203706269886),(726,123709488226454),(728,213856219611140),(730,216055242866692),(731,218254266122244),(733,213858904293420),(734,222652312633348),(735,224851335888900),(738,3252489),(739,3350793),(741,1148553159809441964),(743,3285261),(745,563017030140936269),(746,106115624304785),(747,3350799),(748,14610384306913283522592),(749,140203236368577),(750,127008492937429),(751,38388006841624609092345888),(755,3350811),(756,3318049),(757,3350817),(760,572025878461775924),(762,562979093835259945),(766,4686036001857030864941),(767,216057927548972),(768,4021822604766240997454),(769,217707194990636),(770,216060075294796),(771,222105241501740),(772,224854020571180),(774,4648867770489419169814),(776,3285297),(778,15053106167432971141196),(782,490925348289355796),(784,572025875709927444),(791,218254400356356),(795,139103590383803),(796,3318085),(797,53332153114644),(799,3252551),(803,220458121805900),(805,12953329760),(806,14942268070955837972498),(807,14647120165776485146642),(808,1819489987679658030),(810,1035953266741813289),(811,69827377741889),(813,3318097),(814,1139533865389334624),(815,14647264289761727758386),(816,29017724939481407440912404),(817,15052948535398095282194),(818,224307217989731),(820,1824027674583752780),(821,35737282281494),(823,3318109),(825,1783495277937418316),(829,3318111),(832,29140413915141),(834,140202833838293),(841,8523287566048020906046),(850,140202833862860),(851,3320765255823652986886),(852,51682885386247),(862,131400163369025),(863,46733606740021),(876,69826370871318),(880,936844940499099784),(882,17114325164),(885,140204712960188),(887,50583239565331),(888,436884902143975441),(891,8322211925),(931,69827377741886),(934,69825297276990),(936,5704745013),(940,5838733332),(944,51682885484566),(945,4161183766),(946,222656809050118),(954,12953575596),(957,9408695258289840373905),(958,140204712960220),(959,9372080965826292457557),(963,563003286044188704),(964,563003284902903825),(966,123709354033357),(968,122060287959175),(969,69827176415297),(974,3557064724),(975,12818227222),(976,139104060145843),(977,3320765255823988736044),(978,127002116546625),(981,118210855846020),(982,19647295310230786880356356),(983,534854476883333206077973372969),(988,17114800312),(993,69825498669118),(1000,68913383840948738905874473),(1001,9371954865036054929461),(1004,4026966036),(1007,69827377725500),(1008,69823350833184),(1009,69823350849574),(1011,118761551667336),(1012,1148553158735790270),(1014,459414994304696340),(1015,17114652865),(1016,4095636601008770613294),(1017,16711868600),(1018,55529364168745),(1019,1148557009711120606),(1020,31133160660864922755940356),(1023,69825095983126),(1024,4026966052),(1025,1148553159809286316),(1027,4161183782),(1028,130300517498972),(1029,549710667369640007405794762793),(1030,572013781887393833),(1032,69823350874150),(1033,8523227183),(1037,4058752127208774164559),(1038,53332622934081),(1039,15369781453),(1041,68723839246356),(1042,6308945939),(1044,1135037963283595468),(1045,69825498636358),(1047,69822545518633),(1048,69827377856604),(1051,127008694296791),(1052,17114456257),(1056,69823015378970),(1057,13758759085),(1058,69823657405496341939363893),(1059,5704687652),(1060,137997098778716),(1064,68726725247027),(1065,119861197504711),(1067,279247368904425476),(1072,46732801359908),(1082,1148553160883396798),(1083,1148539965200146604),(1088,29319882602904070756810756),(1089,3557081110),(1090,17114800343),(1091,571991791386394668),(1092,5838544903),(1101,16712122581),(1102,563003285440168001),(1103,563017030140862524),(1107,544992182982221832),(1109,123709890928846),(1111,224855832395784),(1114,139096341798996),(1115,106115490054289),(1119,16979533911),(1121,2040023),(1124,16711950520),(1125,292768064666263573),(1127,5838979110),(1129,125908511531156),(1134,139103590686896),(1136,69827377872990),(1139,53332152754193),(1140,1148553160883306641),(1143,1139534415213011092),(1144,139101174472878),(1146,69827377872958),(1149,1148556458747240655),(1150,140204712829133),(1152,9076766467046702309459),(1155,26642407428),(1157,17114800344),(1162,549493036985049138),(1164,34088216174613),(1165,9408974506756511072358),(1168,3837386691975785865248),(1170,507923),(1171,572010485097603104),(1173,1148557008100319422),(1174,57181517258799),(1175,47833453936662),(1177,4575080794195117850668),(1178,4575067281746565644332),(1181,140204712845505),(1184,68726255427661),(1185,56629211316271),(1189,14967038156),(1193,140200686092433),(1195,999917878961651844),(1196,31131979902594524645572612),(1200,46731995906053),(1201,55531511914501),(1202,4648867771589467684908),(1203,4648867771589669011500),(1204,120960709206164),(1208,68726054076475),(1212,4021840609816753848364),(1221,468430990793490473),(1222,129757876101316),(1225,68726725025851),(1230,30528771529027799841030148),(1231,15839535280),(1232,563000535318634528),(1234,123709958054048),(1236,1108007568553975958),(1237,3099287203109908037636),(1238,52232909922324),(1240,53330676203540),(1241,68725651284027),(1244,140203236507838),(1245,123709958095063),(1246,8523726907),(1247,53881573187643),(1248,1135029716073300092),(1252,468429892825489444),(1253,140202833731774),(1261,69823350931504),(1263,16711950462),(1265,9335174021313602404500),(1266,35738288988177),(1267,9076798002144061571207),(1268,5838979125),(1270,139102651064525),(1272,140202833797280),(1282,69823350849558),(1294,563003284097843253),(1307,563000534513369133),(1308,47834259144711),(1311,140203236565207),(1316,140204712976574),(1319,69825498636373),(1322,563003285440184340),(1328,53330676514864),(1329,139103322087600),(1333,55528894308372),(1334,1837521980522930254),(1336,499956188252192790),(1337,454892702778163205),(1338,139102180974737),(1341,10805649428),(1342,5839044627),(1344,4094124070),(1346,5838635016),(1348,123709958095061),(1352,5838782483),(1353,563017029335531597),(1355,6308945958),(1360,69826370846742),(1363,30829305680793252013326340),(1366,1475820599486753849348),(1372,495453140527923222),(1373,69825901010991),(1377,14227513365),(1378,116552259510322),(1380,38388006877664403509452853),(1387,56629010014249),(1392,68723436593172),(1395,4095636594410358423596),(1396,1139536614973415477),(1399,69825498636353),(1400,53330676531248),(1401,69825297104934),(1402,5839044670),(1404,4685941425714160476201),(1408,1842007985816510510),(1409,4685941425713019625513),(1410,68726725238869),(1420,31131979916107522685370389),(1423,27204004159657834113449988),(1425,572024229798355023),(1431,68726724976693),(1433,722987208043732520057752944644),(1436,554003234286264358),(1437,309514329703916443748513726508),(1438,240189082819664412155060797484),(1451,69827176546369),(1464,30226281806164425760096260),(1465,46732801286149),(1466,563009333223735334),(1468,9408974493560760926310),(1470,140203236565158),(1477,9408974510600371904551),(1478,12027628455864977121286),(1482,68726724984883),(1485,53332152950804),(1488,15369609380),(1489,139103724937380),(1491,139103322218702),(1492,69823350874134),(1501,311987186397950437611635310614),(1504,69824827367477),(1506,47834460594229),(1512,139103590645924),(1513,4575080794195117850661),(1514,4575080795294830805029),(1520,55531041890345)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753631 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x117449580ab1235 0x1bbc1b34109808e 0x486203880703ae 0x16a429e84cd000d) (w 0x154c023870310ee 0x54c09089b90297 0x165405582cb080e 0x7c084804700de)) (q (w 0x484165401f801e 0x7a055cb7315ae 0x12409a401f88ba 0x2f4365404996fa) (w 0x1ce449d8702817b 0x1f209ac04715ae 0x4d428287f70806 0x1c1a03ec5950aa6))) (q (q (w 0x11c003828d0526 0x5660248006826b 0x1174037807d0269 0x4d6149870280fb) (w 0x48c062837d14a9 0x56409a40c5914e 0x1f42a9806f018a 0xa6a062c047001e)) (q (w 0x54c42b80c50526 0x165403e84070156 0x2f4023801f001e 0x7e03786c90d96) (w 0x1bc364807d0211 0x2ae0f685f480fb 0x3162c181850afd 0x42636481c30295)))) (q (q (q (w 0x48c37286c908ba 0x314295855f0442 0x3c03e84070156 0x1bc05e801f02f2) (w 0xc7200fc6cb008e 0x154c4e585a90ae6 0x38c4f840ab8892 0x163400f800f054e)) (q (w 0x1414132414b803e 0x11c1d4811f026a 0x52c3648449001e 0x7da00fc01f00de) (w 0x2a4c4bc411f947e 0x11d400f413590a2 0x12bc369414b808e 0x20043ce8701013a))) (q (q (w 0x201c08e814116fa 0x11c00f84d5001e 0x41a04ec14b017a 0x1c28282e309d6) (w 0x882083c047076e 0x2df408e898d071e 0xa4c41c87e88283 0xaf40a087010bb6)) (q (w 0x1b2437b82c1080e 0x52c2a8809d020e 0x13540078023017a 0x1c6a007c047003e) (w 0x52c07c809d8092 0x13540078039008a 0x1df2007c047003e 0x2da00fc92b00e2))))) (q (q (q (q (w 0x196c34682170542 0x101c4d986070b76 0x11424787d0808b 0xa7c00f81b080e3) (w 0x11c0078ad704f2 0x14341b5401f8d9e 0x2de2a986eb022e 0x16f43b280b11361)) (q (w 0x2f45c581c0817b 0x2dc07480a712c2 0x7e023800f003e 0x11c133845d0175) (w 0x1bc023801f000e 0x1f200fc6cb0496 0x7e365801f02e6 0x4840cc81ef12c9))) (q (q (w 0x101c0a18b7303ae 0x71c0dd80708177 0x1c6203814300de 0x4d2090c047001e) (w 0x4d6295853103e6 0x8844b2896703a1 0x50c091892d026a 0x484367821b080e)) (q (w 0x11c00785950176 0x7e00f86cb00de 0x50c0e381bb0089 0x11d40234045880e) (w 0x6c15c8b748243 0x1b2431d82c10026 0x6e090801e8027 0xbc443a81cf0639)))) (q (q (q (w 0x6e4023848b0092 0x6c2828551001e 0x13bc1508190803f 0x9e4215831d027a) (w 0x292408b853b04e6 0x14142a881b903a6 0x1ccc5f08006822f 0x6c007801f022e)) (q (w 0x12ca00fc04700de 0x1b4c02482db17c2 0x6c256801f03c6 0x16aa00fc04700de) (w 0x1b2413c8a491382 0x14142ca801f00fa 0x7e365806f0036 0x11a418e835d0209))) (q (q (w 0x42203ec42b08a6 0xb8c03e84db1092 0x12b40dc82f10092 0x1b24203801b0a0a) (w 0x7c2ca80bb00e2 0x1c0378047001e 0x3c02385950176 0x7e365801f00de)) (q (w 0x78a024c62f0c05 0x41a038c4ad013a 0x1c408f8279100e 0x51426a801b0dee) (w 0x1c6023800f003e 0x1f6403819912cd 0x53403e81070025 0x1c42038143008a)))))) (q (q (q (q (q (w 0x51426a801b0b2a 0x8c023800f003e 0x304367400f803e 0x3c07c8047001e) (w 0x14a007c00f0b1a 0x3a4530859d0376 0x3e00786c68027 0x26c200dc0fb0249)) (q (w 0x3a40f689430846 0x3a40d687d904a2 0x8e0888162803f 0x17c021810d0469) (w 0xf1405f82330f56 0x155c1e989a913ce 0x10e007838b0aa6 0x214c2b9879f0b51))) (q (q (w 0x26a442183c5015e 0x10c0f285cb07a6 0x10e007838b0aa6 0x10e02185dd001d) (w 0x162022c9071105 0x87423981f9072a 0x279c1e2848d0f56 0x154c1e98009089e)) (q (w 0x3c023c1b50716 0xb9400785dd0086 0x5fc3674043801e 0x177400486550086) (w 0x10e007804307a6 0x10c00785dd008d 0x10e22e800f05ca 0x17c1998093075d)))) (q (q (q (w 0xbac120830b060a 0x11e16383d30716 0x14e3ce8bd30fb1 0x1661a680ad00d5) (w 0x168a02fc36d0639 0x24ca035c287034e 0x2f541014071818e 0x122c574407d8402)) (q (w 0x1134248831c8127 0x2b6225809d84fa 0x180a05dc77f0e2d 0x241c05fc25504ba) (w 0x16b41c8831c8183 0x15ac38240c787ae 0xf4420f80ac81f3 0x298c4298362815b))) (q (q (w 0x1102082c3d7089a 0x1afc4ac4107860e 0x44a084c1ed124a 0x1b42020c1610082) (w 0x7b45dd410d9186 0x7c44ac41138172 0xddc1ee8066822f 0xa607d802880cf)) (q (w 0x20ac066842d0ff1 0x10cc41281ed0172 0x4862048b3a823f 0x1b22092c7d30e2d) (w 0x10cc06a410d821a 0x58c370813881ab 0x1b1403686d0826b 0x4f60868bc10273))))) (q (q (q (q (w 0x1b520a0cb9b0219 0x5020a1c6d105de 0x4e40a1870d1586 0x2f0436a413d827a) (w 0x43436883df1216 0x2f1409e86c70272 0x1cd2086c10d0272 0x9d417b41398012)) (q (w 0x35c3f6413d860a 0x5bc0968a8081af 0x185c2da82610bee 0x60415b82450162) (w 0x180c12180448283 0x50e01b8242808b 0x178a0a2c8cb0401 0x10bc3b180d3120e))) (q (q (w 0x15a41918285048e 0x80404c88010032 0x1dd40ee401983da 0x34e45b826904e2) (w 0x1b220a5c3e70e71 0x3820a6c6d3000a 0x92451b860312ca 0x8b437e40e183da)) (q (w 0x126570804882a7 0x1c82097c12f0e29 0x23bc38b415382a6 0x8020acc0970146) (w 0x17c53a415f972a 0x175406487750836 0x4c40db405f81de 0x17c06988f10556)))) (q (q (q (w 0x1c7202fc1e506ea 0x1c82064c73b0086 0x1b4a069c7410086 0xc5414a40ef876a) (w 0x1642098c64f07e2 0xa1419184dd07d2 0x11f20b1cb2f0492 0x5ae23086c50c96)) (q (w 0x5b659786010491 0x5be38480430df9 0x1cb20b9c0430da9 0x26fa0bcc7190086) (w 0x5fe49287c3163e 0x2761e8841f0139 0x2c620c1c2550031 0x1eb40a2418583da))) (q (q (w 0x8ac1408a05006e 0x62e04c809f03da 0x6460f6894308ed 0x5620ccc1730d91) (w 0x57a0acc10d0086 0x1b2a0afc25d0c3a 0x56608680d302b2 0x6063ec81810f39)) (q (w 0x53e12b814f13b5 0x26fa0d3c48707ed 0x119424483a70c9a 0x59404f85f70bf6) (w 0xdc553812d035a 0x642178925100e 0x502096c323050a 0x1f64539807d006e))))))) (q (q (q (q (q (q (w 0x201a0d8c1ed0f3a 0x11ec06541b58462 0x54e0a98718836f 0x1cb20ddc12f0e19) (w 0x34c0a98043045a 0xa040a188108387 0x22e0a3808a839f 0x22c14e8143100d)) (q (w 0x14a045c1470fb2 0x1b32096c1b1025a 0x4b409381410206 0x1e743ec80f31746) (w 0x17c01e412783da 0x7ac1f289690dfa 0x220c08e802f019e 0xa143018045120e))) (q (q (w 0x27c04b810d036a 0xf636781270132 0x1ac21585dd0d91 0x49a01ec6cf007a) (w 0x1b4c367803d1586 0x1c0c2b58726807b 0x17744f6894a80bf 0x4b60b586ca824f)) (q (w 0x294380822d0e49 0x24c15b80b50282 0x4b40dd8751108e 0x1c1a049c05f03da) (w 0x54c049872b0ad6 0xf60868199007a 0x11ac04b83fd12d1 0x1774057842b0196)))) (q (q (q (w 0x269435b40938482 0x3cc0b081e70d6a 0x38c07280c30f3a 0x1ac409842b054e) (w 0x51408e8251039e 0xa044088ba90466 0xa64086855703da 0x2ab2035c03d0796)) (q (w 0x6dc0aa827f0de2 0x1c5c05180d10116 0x10c07481ad0126 0x1b2408680c9021a) (w 0xa3c53d820c8117 0x43406986cb02b2 0x3c0c4834e8127 0x22c36580930e46))) (q (q (w 0xf403580c901a6 0x11c18e403d821a 0x11e2ee845b08aa 0x211408e842b0d25) (w 0xf2035c2811022 0x1b1a01ec10d01de 0x1b3c0c080a3008e 0xc3c364403d807a)) (q (w 0x43401e808b8296 0x3cc5d1403d8da6 0xc8c4808b708127 0xadc49980af0162) (w 0x157410080930e1e 0xbac2aa8a6b0f3a 0x49c0f68681105e 0xf436781271586))))) (q (q (q (q (w 0xf4175806a807b 0x5cc086403d8d9e 0x116c1f2403d807a 0x25c56185dd12d2) (w 0x1b4c01e86cf0302 0x2a1201ec10d0116 0x1ae05c8883032e 0x1b4a045c14d0219)) (q (w 0x9e44f2403d807a 0x14c03e817e8127 0x62057c1ed0fb2 0x40c057818503fa) (w 0x121c03183ab01fe 0x4340f681a1099e 0x2436a83970d9a 0x6601e810d0086))) (q (q (w 0x1b3405288811339 0x46c2cc84b50a66 0x1c42b48a81006e 0x604029807d049e) (w 0x1b1c5618ac50d8a 0x6401e81ed0342 0x6608680430daa 0x1b22029c0090e35)) (q (w 0x6608688bf0032 0x53c15282510321 0x1b5403ec2811752 0x43402180e9035a) (w 0x1f2057c03d0032 0x6401e80e9035a 0x95c12881848033 0x61203ec1ed1286)))) (q (q (q (w 0xa94400817b04f6 0x3a400f807d0552 0x93200fc1ed1286 0x64045807d801e) (w 0x1c9200cc10d015e 0x19d414585b5014a 0xb3c4d6843b020a 0x2c427d82390646)) (q (w 0xadc0388bd3016a 0x6040d0824f01e6 0xedc0f68751108e 0x9601281bb0146) (w 0x28c07b8b3310c1 0xbfc047822280e3 0x17b42f985b10c72 0x4ba038c0a300e2))) (q (q (w 0x19740a98039000a 0x9608680250117 0x43401284d302cd 0x940e1816e804b) (w 0x96086808b076e 0xc5c2b389150f25 0x13ec25a8365065e 0x206a045c81103da)) (q (w 0x2d5c0c685a30a4e 0x3940d6408f8502 0x103c04784e30116 0x19bc0b28a73002e) (w 0x194458085bd0cb6 0x8ac4928037028e 0x53c0c5879d0fb2 0x941db81ed0502)))))) (q (q (q (q (q (w 0x2961e787248117 0x22e01e80190115 0xb7c21d863f0ced 0x149c2b384bb0686) (w 0x13f4141859f0b46 0xe0421d874c815f 0x7427d867b074a 0x211c084808f0c0e)) (q (w 0x28c0578281029e 0xedc045801d8d7e 0x22e01e8019004a 0x23e08688b50d91) (w 0x197404780390039 0x64012810d0116 0xfe4386401d807a 0x22c05686c68117))) (q (q (w 0x43400e8019095a 0xb4038408f807a 0x28c06580d1071a 0x15bc5d38482805b) (w 0x38c36583d706ee 0x6404780a3005a 0xf4086801d099e 0x1b24002858c803b)) (q (w 0x64086801d0cba 0x744068024803b 0x1c5a00ec03d0032 0x96021872d05ca) (w 0xddc23c88fd0d49 0x1421c83dd0e46 0x434012807d0cba 0xe5c00786d4805b)))) (q (q (q (w 0x43400c801d005a 0x11c36440198da6 0xbc441401d8d9e 0x2b840228049120e) (w 0x197a016c7d9017e 0xb40018a730262 0x2fc2ff81710d36 0x1f640f6862115c2)) (q (w 0x188415a85610232 0x4c4299403d8032 0x220c08e84cb090a 0x155417580b50d36) (w 0x1142ff81710c06 0x46400e87110e16 0x15840f681ab0306 0x26404f80a30032))) (q (q (w 0x11200ec0d7007a 0x43201bc965006e 0x11600e803d8332 0x1aa4067846501c1) (w 0x220c0cf8aa71112 0x27a405c809f0132 0x7402281ed0fda 0x3c38b401d8032)) (q (w 0x9ec04c804c80e3 0x287412c87ed035a 0x11400e80e906a2 0x15c024401d8032) (w 0x133c2438a7300c6 0x4340d581ed0342 0xcec1bd8134808b 0x1bec35981e500c2))))) (q (q (q (q (w 0xad402286cd0012 0x8bc07980e301ce 0x16ec301879d0b86 0x7b40d084ad030a) (w 0x2562022c1830356 0x133c2438a730766 0x2c436480430272 0x1f640c08ae10c1a)) (q (w 0x136086804503da 0xeec4b884010cc5 0xecc031818501c2 0x4e4238848707ee) (w 0x264364804311a6 0x12b40268097013e 0xe5c086804503da 0x1c5c05d8218809b))) (q (q (w 0x15e4022804d001e 0x7c00c801d021a 0x174c08f4045803a 0x1d62026c5610866) (w 0x10c423284090d4e 0x33421681a901c2 0x220c094812b03da 0x1852026c04d0172)) (q (w 0x13400c40618812 0x7400f801d008a 0x7e08c802c803b 0x19a016c15f0ac2) (w 0x1c438c804581e2 0x9c1c94025804a 0xf5c175844b004f 0x3c3968723106e)))) (q (q (q (w 0x3240b78025072e 0x15840d6801e809b 0x74026801902be 0x17c38e401f821a) (w 0xd241a588e080c7 0xb44564834100fe 0x14cc07681c90262 0x1a8c33285e90c16)) (q (w 0x5c40018011002e 0x182430386030b76 0x1e7408c802d14e6 0x57c2b081ed0fb2) (w 0x7c086804d15c2 0x1bea001c01d0032 0x11c38640118ad6 0x9a00bc7270e32))) (q (q (w 0x20dc17583d7064e 0x1b24031801705ca 0xe00180a3003a 0x124483804b0841) (w 0xac0f2872514e6 0x2b8430181ed0dfe 0x5e086879d01e6 0x5a008c2e50021)) (q (w 0x165400881ed0342 0x110c365401782be 0x180c1fe822f01c6 0x57c0f681a105a2) (w 0x5e364801715c2 0x10c0b7856b0e59 0x5e08686c9002e 0x61200fc02502dd)))))))) (q (q (q (q (q (q (q (w 0x2940d3836902c6 0x7c36480110116 0xc25680170146 0xe00e8019021a) (w 0x33c07180670d95 0x1b1c4418243005e 0x2e40d58285050e 0x463f680a313d2)) (q (w 0x1940e4807f01d9 0x19c42e786110bd6 0xcac19f840d0cda 0x44c01b858102da) (w 0xfac29483c30292 0x38451c803b019e 0x67c553802f006a 0x27a405c80111106))) (q (q (w 0x28c04f809903da 0xc00e80190fda 0xa1406681168023 0x2e41a28abb0356) (w 0x5e2b081ed13d2 0x7e0af81130fb1 0xa24206831102d9 0xa441dd86250ce2)) (q (w 0x3840df801f0146 0x334441812b0252 0x7b44f480b9068a 0x640018011002e) (w 0x7942914003803a 0xc7420b8a888023 0x2436a88fb08a2 0x1c42bc8097034a)))) (q (q (q (w 0x1b5200bc10d0072 0x5c19b83fd0d0a 0x1b2c086803900e2 0x64001801d1782) (w 0x1b1c17286c8802f 0x7436580170146 0xe00c80031046 0x2454488fb1155)) (q (w 0xef4029401788a2 0x761ee82e5021a 0xc00e80450df9 0xa200ec2e50032) (w 0x102c0af820506e2 0x1b1c12c80a3066e 0x1bec2b5870a803f 0x4fc07a401f803e))) (q (q (w 0x9e42380258092 0x28c0af8b730232 0xc00e8561003e 0x20bc013401d8032) (w 0x7e051815f16e6 0x1a0415880c10fe9 0x2441786cd03da 0x20bc012879c804f)) (q (w 0x960f686810356 0x9200fc01f0e19 0x7c0c186030826 0xc013882f0356) (w 0x55a00ec019003a 0x1ac41781ab050a 0x64001801d13d2 0x44a00fc03d003b))))) (q (q (q (q (w 0xef43d7802584ba 0xe403883dd09aa 0x243664027821a 0x43401c8071004e) (w 0x15d4195801a804f 0x9c00c402985da 0x9e00e801f0006 0x96408684d50051)) (q (w 0x96400987248053 0xc00c80290012 0x4e1cb8027003e 0x3ec2ba89c90035) (w 0x64012810d09aa 0xe5c00f801d0006 0xe00486cd0026 0xc086800f0249))) (q (q (w 0xe00e801f004e 0x214c22d82f301f9 0xec420d83e5059a 0x4e1c583d312d2) (w 0x4a00cc1af0a29 0xc0ed401393da 0x76001803e8037 0x7e001811117a1)) (q (w 0x96001826b0c6d 0x2bc2013c00307b5 0x3a4151811b00b2 0x37a014c5610502) (w 0x2e32015c0b901aa 0xe1c5488a7d077e 0x180c05c863f0b6e 0x139c2b8804f0b3a)))) (q (q (q (w 0x144418402d8cd6 0x882010c0030042 0xbe2958b390b2e 0x29b201ac0090d8d) (w 0xd74025846f115e 0x13e408e85230046 0x8fc4de8a810736 0x204c0be8029126a)) (q (w 0xa043f082a50372 0x664001803501d2 0x3c57787168047 0x2cc52780ba806f) (w 0x600780370002 0x26f4091839b0339 0xa941e681c1047e 0x1a8407482810fc2))) (q (q (w 0x29c4b080bd0332 0x401180e9006a 0x161445740018012 0x19a453685b70c26) (w 0x8fc191839b0ce6 0x5f42038405126a 0x184c0e540238006 0x10d40e280790eca)) (q (w 0x2d4011846b08de 0xa94492881302fa 0xa043f08927046e 0x10bc03d402381d2) (w 0xde1cd846b08de 0x101c36982ad0d89 0xf60018001006a 0x2a4c1d385311231)))))) (q (q (q (q (q (w 0x1f0c08d80330652 0x3144188887006e 0x123c3698561113e 0xce001803d006a) (w 0xcc15680010d89 0x2400786d50006 0xc40480888003 0x158408887df049e)) (q (w 0x96c2ef40338006 0xb2201bc0e90fbe 0x2dc38f403d8a86 0x2438986f70e7a) (w 0x4368403f8006 0x1b9403a87e88003 0x10e001881f099a 0xcf43648aef0499))) (q (q (w 0x2437d87151186 0x1b22023c00300da 0x402386f71186 0x1b542038032808f) (w 0xc01a81870f72 0x1b5420380368067 0x1ad201bc0350066 0x14f40f085a90126)) (q (w 0x10ac13680431006 0xd444e878706ba 0x22142a5803301d2 0xc040c94033806e) (w 0x16a408a8055042a 0x9b429e85451006 0xe8c21580970086 0x242c019837f103a)))) (q (q (q (w 0xd420380370a96 0x403686c50006 0xc1074001808e 0xd600180a88067) (w 0x7e201bc0030411 0xc08a40478006 0x12e001826e8093 0xd5a026c0030a41)) (q (w 0xc02e40518006 0x156001820680a7 0xee202cc0031269 0xc4d5405d8006) (w 0x1e001800680c7 0x113a032c0030129 0xc1f940678006 0x1e6001817480d7))) (q (q (w 0x17c203dc003110d 0xc171407d8006 0x22600182be80ff 0xcd2045c0030641) (w 0xc0ea408f8006 0x2e001800a8127 0x61a04ac0030335 0xc08840978006)) (q (w 0x27e00182288133 0xaca051c0030215 0xc04840a58006 0xe00182108123) (w 0xa8c29881f302d1 0xa043f1818f0822 0x134c2b081231606 0x6c0ca8176814f))))) (q (q (q (q (w 0x94c12d82fc8037 0x2a60a8874711ea 0xc74205801b0f45 0xd1c4188b051326) (w 0xa8c32b84db09d6 0xa0447a84f900fe 0xbc42b0808f0916 0x4365401b8aaa)) (q (w 0xa2c0058ba680ff 0x2641bb86d3003e 0x159c1f485a08017 0x2e005807e803f) (w 0x2436383030041 0x26400582810002 0x36c055400b876e 0x154c5d089a5018e))) (q (q (w 0x2c0b9873f0892 0x2e04c807f07b2 0x2bcc21583d71015 0x5da010c1230502) (w 0xc3446e8051035e 0x8439e8025804a 0x8614c83d90276 0x840ec80250e71)) (q (w 0x8614c83d90276 0x1cfa028c02501a5 0xedc0108051007e 0x8614c83d90276) (w 0x1b1c00d80a70d9d 0x2c0108009091e 0x1fc1ec86d100fe 0xf200dc1730017)))) (q (q (q (w 0x8d4021804909da 0x2c00d873f0aa6 0x1982005c07f07b2 0x89c29880c31526) (w 0x242c6401b8fc6 0x1b4a010c00b00fe 0x56c368403d855e 0x1b4201fc07f0042)) (q (w 0x233c36440218042 0x1cc36782810246 0x8601f800b0042 0x844ef800905b1) (w 0x582005c07f0016 0x79400880410366 0x7641bb86c5013e 0x4603f800b0132))) (q (q (w 0x168411381cd1315 0x92010c123005e 0xf642b587070276 0xff43258482804b) (w 0x1b141eb83770112 0xf5c2698021050e 0x5ba010c1d900be 0x401280210ad6)) (q (w 0x441db800b00fe 0x400580f88003 0xb62000c07f07b2 0x4362800900da) (w 0x2812000c07f0016 0x94c42085e7011a 0x263d1831703e6 0x1ca2005c0710e25))))))) (q (q (q (q (q (q (w 0x3c391401182f2 0xf4c4ab40218e3e 0xa4369402580ce 0x92017c001000e) (w 0x4c4f680351296 0x191a012c02f0027 0x182c2eb85bf002a 0x1c1c4866307e2)) (q (w 0xf2a00ac00101d2 0xe6c00a89bf090e 0x5f402c85690646 0x249440987c3016a) (w 0x565788237054a 0x52012c0250d8d 0x9438d82810052 0x1b14000800701d2))) (q (q (w 0x101410f40158d96 0x40038022804b 0x16da00ac0150d96 0x31403d8673012a) (w 0x258c2b087df1282 0x8c03d89248047 0x8e2b087df018a 0x29200ac0150d89)) (q (w 0x1dd2014c04b03ca 0x7600e80290146 0x1c52017c0130da5 0xbe00a802f0126) (w 0x2c8c03e85fd0241 0xc8c267848706d2 0x1e4417a842b0d9e 0xfe00086cd0ac2)))) (q (q (q (w 0x22c00680470005 0x158403383d3007e 0xbc363809f0716 0x1f9c4a5402f802a) (w 0xfe1e9805b0f22 0x3402380350005 0xe2c03383d3007e 0x1c3400e872b0ac2)) (q (w 0x1c00a809f005e 0x1d1a001c6cb0002 0x227c01180c500f6 0x1b4c3668561080e) (w 0xca00ec0010532 0x1dd405184f10f42 0x8e025809f0052 0x1b2c00a8003003a))) (q (q (w 0x1b2c00080068007 0xe36886c90006 0x1b2400180970fe5 0x71c2504015800e) (w 0xe4618002803b 0x400180150e31 0x36174800c8007 0x2e4219857d0d89)) (q (w 0x8c36940158006 0x1cf409987388047 0x1406a87368053 0x2e420c80b90052) (w 0xc00a80230866 0x8c01580028047 0x1c4c45f86d28047 0xac01180030dee))))) (q (q (q (q (w 0xe00a806d0006 0x1b644978a710109 0x1b2a00ac0b90502 0x41c4dd40038006) (w 0x404e83d706ee 0xa600086cc8047 0xb3c2238ba700f1 0xa9a015c1050046)) (q (w 0x118440981a30036 0x195c1a382810006 0x2be200dc56116ae 0x8c369402f89a6) (w 0x7fa011c0030896 0x121c05089710426 0x2a43308381003e 0x118400d89410012))) (q (q (w 0x23d43a383470006 0xa449285610546 0xb9436340098502 0x260018009003f) (w 0xc54196825315cd 0x250400d82a30b22 0xa4001846111ea 0x133c00f85610502)) (q (w 0xa400180230012 0xc2b586c48013 0xf6436886c90012 0x52a004c6c90006) (w 0x89c57a84b90f4a 0xedc05c82811542 0xa400a80088037 0x5636280090036)))) (q (q (q (w 0x9c00a401b813e 0x56368801b0006 0x1a6c27081010b69 0x7cc3f8850115ce) (w 0xd0c01d81a30a5e 0x1d8450287ff044e 0xa044928af50db2 0xa426a80b9005e)) (q (w 0x1b1200ac0150012 0x543638003008a 0x1b4400480030072 0x107c01b858e802b) (w 0x1af4414401b93c6 0x14e43c6801b0da6 0x23241bb889b0a6a 0x6e0008003002a))) (q (q (w 0x6c00483b70079 0xd5400c899e803f 0x57418c813d0672 0xf8c1bb801f0af2) (w 0x1cc00483b70b2a 0x400d8003002a 0xc03686c48007 0x15439f4003802a)) (q (w 0xc7422b806a8013 0x23f4029807507ca 0xc0098723002b 0x4e212800301a6) (w 0x16d200cc0030415 0xffc1c289630136 0xc449080190c0a 0x440748025037a)))))) (q (q (q (q (q (w 0xc01484cf090e 0x2c37b81fb0056 0xc009800f0e82 0x1c7c004873c8027) (w 0x1cfa004c0030026 0xc1db8415002a 0x26009873d0012 0x1b44009c0030331)) (q (w 0x18408787a2802b 0x268459e40198802 0x24843c4801908d6 0x133c24384e7037a) (w 0x1842ec401981d6 0x6402b85c70b8a 0x24840de80cf0ae2 0x166c05c848701d2))) (q (q (w 0x5c36a4019899e 0x15e400c86cb0006 0x24267806f0016 0x1b4400180150052) (w 0x5600186d48013 0x10ac54b82d30785 0x1b3c00bc0b905ba 0x1b4400980150012)) (q (w 0x25c3dc80148013 0x292004c6c50012 0x240f280910526 0x3a40164009802a) (w 0x400480070172 0x6600e80088027 0x474091801316f1 0x18c53e808705ae)))) (q (q (q (w 0x3a44d8804f0ae2 0x400480070172 0x1b3c27c80828037 0xdec0f480170a46) (w 0x2e436686ad09aa 0x2400386c511ce 0x1c002801b0002 0x1b2c0008009002a)) (q (w 0x5417786d0800b 0x1740064005800a 0x364040806900ca 0x272c28580db01ba) (w 0xf742288a891156 0x160028015069e 0xdec47484f91571 0x2e409180190d66))) (q (q (w 0x242c26886fb00ee 0x1564387806d0a96 0x1400580710e2e 0x1600480010006) (w 0x42005c3b7000d 0x240008003000e 0x361cb8004800f 0x1cd426a806f0331)) (q (w 0x400180050012 0x1b42008c0030e7e 0x460068011001e 0x2e000800b0011) (w 0xc00583d90e59 0x2214008400b8022 0x4c365400b8016 0x2e002800b03f6))))) (q (q (q (w 0x1b12009c8e70011 0x277c008400b8016 0x1cc2005c0030016 0x40068735001e) (w 0x15ac00340018006 0x13440378021000f 0xc002806d0002 0x6004800d0016)) (q (w 0x1b400080070e3d 0x1dec02640058016 0xa4c4a981e9026e 0x12b400986bb0676) (w 0x1b400280010e7e 0xe00180090016 0xedc00182d90e51 0x2c0368001000a))) (q (w 0x1fbc39b4001801a 0x1b40008015001e 0xb001a 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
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
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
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
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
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
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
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
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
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
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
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
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h14 h15 h27 h28 h36 h44 h58 h59 h64 h76 h78 h79 h91 h116 h120 h122 h128 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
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
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3941 u14 14) u78 78)
  have u81 := (R (R Z3942 u14 14) u78 78)
  have u33 := (R (R Z3947 u14 14) u78 78)
  have u97 := (R (R Z3948 u14 14) u78 78)
  have u100 := (R (R (R Z3949 u14 14) u36 36) u78 78)
  have u53 := (R (R Z3955 u14 14) u78 78)
  have u117 := (R (R Z3956 u14 14) u78 78)
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2753631 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z1311 u28 28) u58 58) u154 154),Z2332,Z3519⟩,⟨Z402,(R u27 Z1560 27),(R Z2486 u128 128),Z3767⟩,⟨Z902,(R u100 Z1855 100),(R (R Z2829 u53 53) u56 56),Z4071⟩,⟨(R u21 Z1081 21),(R u57 Z2070 57),(R (R (R Z3180 u58 58) u64 64) u190 190),(R u21 Z1081 21)⟩⟩,⟨⟨(R u65 Z62 65),(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),Z2369,Z3604⟩,⟨(R u12 Z474 12),Z1620,(R (R Z2567 u58 58) u178 178),Z3824⟩,⟨(R u27 Z944 27),(R u37 Z1906 37),(R (R u120 Z2909 120) u128 128),Z4131⟩,⟨(R u21 Z1141 21),(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R (R Z3234 u59 59) u64 64) u191 191),(R u21 Z1141 21)⟩⟩,⟨⟨(R u65 Z117 65),(R u21 Z1458 21),Z2409,Z3647⟩,⟨(R u79 Z556 79),Z1732,(R (R Z2619 u59 59) u179 179),(R (R Z3943 u14 14) u78 78)⟩,⟨Z993,(R u37 Z1961 37),(R u121 Z2941 121),Z4167⟩,⟨Z1193,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3328,Z1193⟩⟩,⟨⟨(R u100 Z186 100),(R Z1524 u14 14),Z2435,Z3699⟩,⟨(R u79 Z774 79),(R (R Z1788 u33 33) u36 36),Z2772,Z4026⟩,⟨(R Z1037 u116 116),Z2026,(R u57 Z3106 57),(R Z1037 u116 116)⟩,⟨(R u120 Z1224 120),(R u100 Z2263 100),Z3443,(R u120 Z1224 120)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z1326,Z2343,Z3525⟩,⟨(R u1 Z414 1),(R Z1577 u15 15),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3795⟩,⟨(R Z908 u17 17),(R (R u100 Z1867 100) u116 116),(R u120 Z2839 120),Z4078⟩,⟨(R u85 Z1104 85),(R Z2086 u33 33),Z3204,(R u85 Z1104 85)⟩⟩,⟨⟨(R u65 Z69 65),Z1431,(R Z2380 u78 78),Z3610⟩,⟨Z495,(R (R (R Z1632 u28 28) u64 64) u160 160),(R Z2592 u122 122),Z3868⟩,⟨(R u27 Z954 27),(R u37 Z1911 37),(R u57 Z2924 57),Z4138⟩,⟨(R Z1154 u151 151),Z2156,(R Z3260 u128 128),(R Z1154 u151 151)⟩⟩,⟨⟨(R u65 Z130 65),(R u85 Z1475 85),Z2414,Z3663⟩,⟨(R u12 Z576 12),(R u100 Z1750 100),(R Z2643 u116 116),(R (R Z3951 u14 14) u78 78)⟩,⟨Z1001,(R u37 Z1973 37),(R (R u121 Z2945 121) u122 122),Z1001⟩,⟨(R Z1204 u56 56),Z2219,Z3372,(R Z1204 u56 56)⟩⟩,⟨⟨(R (R Z321 u5 5) u15 15),Z1530,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3706⟩,⟨(R u12 Z796 12),(R u100 Z1798 100),(R u120 Z2790 120),Z4033⟩,⟨(R Z1041 u116 116),(R u120 (R u100 Z2043 100) 120),(R u57 Z3118 57),(R Z1041 u116 116)⟩,⟨(R u120 Z1228 120),(R u37 Z2278 37),Z3473,(R u120 Z1228 120)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z1337 u122 122),(R Z2353 u14 14),Z3548⟩,⟨(R Z429 u137 137),Z1588,Z2547,Z3813⟩,⟨Z924,(R u37 Z1873 37),Z2849,Z4117⟩,⟨(R u85 Z1110 85),(R u121 Z2102 121),(R Z3209 u122 122),(R u85 Z1110 85)⟩⟩,⟨⟨(R u1 Z92 1),(R (R Z1441 u76 76) u91 91),Z2387,Z3632⟩,⟨(R u27 (R u12 Z515 12) 27),Z1649,Z2600,Z3903⟩,⟨Z969,(R u101 Z1932 101),(R u57 Z2928 57),Z4145⟩,⟨(R u85 Z1166 85),(R Z2167 u122 122),Z3317,(R u85 Z1166 85)⟩⟩,⟨⟨(R u12 Z152 12),Z1501,(R u79 Z2418 79),Z3670⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),Z1755,Z2651,(R (R Z3958 u14 14) u78 78)⟩,⟨(R (R Z1014 u28 28) u148 148),(R u101 Z1995 101),(R u121 Z3036 121),(R (R Z1014 u28 28) u148 148)⟩,⟨(R u120 Z1215 120),Z2250,Z3382,(R u120 Z1215 120)⟩⟩,⟨⟨(R u79 Z334 79),Z1541,Z2462,Z3749⟩,⟨(R u79 Z813 79),Z1808,(R u120 Z2794 120),Z4042⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u120 (R u100 Z2049 100) 120),(R u121 Z3138 121),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R u57 Z1245 57),(R u37 Z2287 37),Z3493,(R u57 Z1245 57)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u27 Z1352 27),Z2358,Z3599⟩,⟨(R u12 Z462 12),Z1606,Z2560,Z3818⟩,⟨(R Z930 u81 81),(R u101 Z1889 101),(R u120 Z2901 120),Z4124⟩,⟨(R u21 Z1131 21),Z2122,Z3227,(R u21 Z1131 21)⟩⟩,⟨⟨(R u1 Z103 1),Z1447,Z2399,Z3639⟩,⟨(R u27 (R u12 Z522 12) 27),(R Z1657 u128 128),Z2613,Z3911⟩,⟨(R (R Z988 u81 81) u91 91),(R u101 Z1937 101),(R u121 Z2937 121),Z4152⟩,⟨Z1182,Z2181,Z3322,Z1182⟩⟩,⟨⟨(R u100 Z174 100),Z1513,Z2425,Z3692⟩,⟨(R u79 Z753 79),Z1782,(R (R Z2672 u36 36) u56 56),Z4019⟩,⟨Z1027,(R u101 Z2000 101),(R (R (R Z3099 u116 116) u122 122) u128 128),Z1027⟩,⟨Z1219,Z2255,Z3412,Z1219⟩⟩,⟨⟨Z372,Z1553,(R Z2482 u128 128),Z3754⟩,⟨Z897,(R u100 Z1845 100),Z2806,Z4049⟩,⟨Z1076,(R u100 Z2055 100),Z3158,Z1076⟩,⟨(R u121 Z1271 121),(R u101 Z2311 101),Z3501,(R u121 Z1271 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2335,Z3521⟩,⟨Z403,Z1562,(R Z2487 u128 128),Z3769⟩,⟨Z903,(R u100 Z1862 100),(R (R Z2830 u53 53) u56 56),Z4072⟩,⟨(R u21 Z1083 21),(R u57 Z2074 57),(R (R (R Z3181 u58 58) u64 64) u190 190),(R u21 Z1083 21)⟩⟩,⟨⟨(R u65 Z63 65),(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),Z2372,Z3606⟩,⟨(R u12 Z475 12),(R (R (R Z1628 u28 28) u64 64) u160 160),(R (R Z2588 u116 116) u122 122),Z3825⟩,⟨(R u27 Z945 27),(R u37 Z1907 37),(R (R u120 (R Z2910 u116 116) 120) u128 128),Z4132⟩,⟨(R u21 Z1142 21),(R (R (R Z2140 u44 44) u58 58) u170 170),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u21 Z1142 21)⟩⟩,⟨⟨(R u65 Z118 65),(R u21 Z1461 21),Z2411,Z3649⟩,⟨(R u12 Z566 12),(R (R Z1734 u33 33) u36 36),Z2639,(R (R Z3944 u14 14) u78 78)⟩,⟨Z995,(R u37 Z1969 37),(R u121 Z2942 121),Z995⟩,⟨Z1194,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3351,Z1194⟩⟩,⟨⟨(R (R Z271 u5 5) u14 14),(R Z1525 u14 14),Z2437,Z3701⟩,⟨Z777,(R (R Z1789 u33 33) u36 36),(R (R Z2775 u53 53) u56 56),Z4027⟩,⟨(R Z1038 u116 116),(R (R Z2034 u36 36) u56 56),(R u57 Z3111 57),(R Z1038 u116 116)⟩,⟨Z1225,(R u100 Z2266 100),Z3445,Z1225⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1328,Z2346,Z3545⟩,⟨(R u1 Z415 1),(R u79 Z1582 79),(R u121 Z2516 121),Z3800⟩,⟨Z920,(R (R u100 Z1868 100) u116 116),(R u120 Z2840 120),Z4114⟩,⟨(R u85 Z1106 85),(R u121 Z2093 121),(R (R Z3205 u122 122) u128 128),(R u85 Z1106 85)⟩⟩,⟨⟨(R u65 Z71 65),Z1433,Z2382,Z3611⟩,⟨Z505,Z1633,(R (R Z2593 u116 116) u122 122),Z3871⟩,⟨(R u27 Z956 27),(R u37 Z1913 37),(R u57 Z2925 57),Z4139⟩,⟨(R u85 Z1156 85),Z2161,(R Z3261 u128 128),(R u85 Z1156 85)⟩⟩,⟨⟨Z141,(R u85 Z1481 85),(R u79 Z2415 79),Z3665⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),(R u100 Z1752 100),(R Z2644 u116 116),(R (R Z3952 u14 14) u78 78)⟩,⟨(R (R Z1010 u28 28) u148 148),(R u37 Z1974 37),(R u121 Z3026 121),(R (R Z1010 u28 28) u148 148)⟩,⟨(R Z1205 u56 56),Z2220,Z3373,(R Z1205 u56 56)⟩⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z1533,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3742⟩,⟨Z797,(R u100 Z1799 100),(R u120 Z2791 120),Z4035⟩,⟨(R u21 Z1044 21),(R u120 Z2045 120),(R Z3129 u53 53),(R u21 Z1044 21)⟩,⟨Z1235,(R u37 Z2281 37),Z3475,Z1235⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z1338 u122 122),(R Z2354 u14 14),Z3550⟩,⟨(R u65 Z434 65),(R u79 Z1589 79),Z2548,Z3814⟩,⟨Z925,(R u37 Z1875 37),Z2850,Z4121⟩,⟨(R u85 Z1111 85),(R u121 Z2106 121),(R (R Z3210 u122 122) u128 128),(R u85 Z1111 85)⟩⟩,⟨⟨(R u1 Z99 1),(R (R Z1443 u76 76) u91 91),Z2388,Z3633⟩,⟨(R u12 Z516 12),(R Z1654 u128 128),Z2604,Z3907⟩,⟨Z972,(R u101 Z1933 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4146⟩,⟨(R u85 Z1168 85),(R Z2168 u122 122),Z3318,(R u85 Z1168 85)⟩⟩,⟨⟨(R u12 Z155 12),Z1504,Z2420,Z3689⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),Z1758,Z2656,(R (R Z3959 u14 14) u78 78)⟩,⟨(R (R Z1015 u28 28) u148 148),(R u101 Z1996 101),(R u121 Z3037 121),(R (R Z1015 u28 28) u148 148)⟩,⟨Z1216,(R u100 Z2251 100),Z3384,Z1216⟩⟩,⟨⟨(R u79 Z335 79),Z1544,Z2465,Z3750⟩,⟨Z883,Z1809,(R u120 Z2795 120),Z4043⟩,⟨(R u85 Z1060 85),(R u120 Z2051 120),(R u121 Z3143 121),(R u85 Z1060 85)⟩,⟨(R u57 (R u27 Z1248 27) 57),(R u37 Z2290 37),Z3495,(R u57 (R u27 Z1248 27) 57)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u27 Z1353 27),Z2361,Z3601⟩,⟨(R u12 Z463 12),Z1608,(R (R Z2562 u58 58) u178 178),Z3820⟩,⟨(R Z932 u81 81),(R u101 Z1895 101),(R (R u120 (R Z2906 u116 116) 120) u128 128),Z4125⟩,⟨(R u21 Z1132 21),Z2124,Z3231,(R u21 Z1132 21)⟩⟩,⟨⟨(R u1 Z104 1),(R u21 Z1449 21),(R Z2404 u15 15),Z3641⟩,⟨(R u27 Z528 27),(R Z1658 u128 128),(R (R Z2615 u59 59) u179 179),Z3915⟩,⟨Z989,(R u101 Z1939 101),(R u121 Z2938 121),Z4153⟩,⟨Z1187,Z2188,Z3323,Z1187⟩⟩,⟨⟨(R u100 Z177 100),Z1515,(R u79 Z2426 79),Z3694⟩,⟨(R u79 Z756 79),Z1783,Z2753,Z4023⟩,⟨Z1029,Z2009,(R (R (R Z3100 u116 116) u122 122) u128 128),Z1029⟩,⟨(R u120 Z1221 120),(R u100 Z2257 100),Z3413,(R u120 Z1221 120)⟩⟩,⟨⟨(R Z374 u136 136),(R u27 Z1554 27),Z2483,Z3755⟩,⟨Z898,(R u100 Z1846 100),Z2823,Z4068⟩,⟨(R u21 Z1077 21),(R u120 (R u100 Z2056 100) 120),Z3166,(R u21 Z1077 21)⟩,⟨Z1288,Z2325,Z3505,Z1288⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z1314 u28 28) u58 58) u154 154),Z2340,Z3522⟩,⟨Z404,(R u27 Z1566 27),Z2488,Z3774⟩,⟨(R Z904 u17 17),(R (R u100 Z1865 100) u116 116),(R u120 Z2837 120),Z4076⟩,⟨(R u21 Z1085 21),(R u57 Z2076 57),(R (R Z3183 u58 58) u190 190),(R u21 Z1085 21)⟩⟩,⟨⟨(R u65 Z64 65),(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),(R Z2377 u78 78),Z3608⟩,⟨Z479,(R (R (R Z1629 u28 28) u64 64) u160 160),(R (R Z2589 u116 116) u122 122),Z3854⟩,⟨Z946,(R u37 Z1908 37),(R (R u120 (R Z2911 u116 116) 120) u128 128),Z4133⟩,⟨(R u21 Z1143 21),(R (R (R Z2141 u44 44) u58 58) u170 170),(R Z3258 u128 128),(R u21 Z1143 21)⟩⟩,⟨⟨(R u65 Z127 65),(R u21 Z1462 21),(R u79 Z2412 79),Z3651⟩,⟨(R u12 Z567 12),(R (R Z1735 u33 33) u36 36),(R Z2641 u116 116),(R (R Z3946 u14 14) u78 78)⟩,⟨Z996,(R u37 Z1970 37),(R u121 Z2943 121),Z996⟩,⟨Z1196,Z2217,Z3353,Z1196⟩⟩,⟨⟨(R (R Z272 u5 5) u14 14),(R Z1526 u14 14),Z2439,Z3703⟩,⟨(R u12 Z794 12),(R u100 Z1796 100),(R (R Z2776 u53 53) u56 56),Z4031⟩,⟨(R Z1039 u116 116),(R (R Z2036 u36 36) u56 56),(R u57 Z3112 57),(R Z1039 u116 116)⟩,⟨(R u120 Z1226 120),(R Z2272 u76 76),Z3446,(R u120 Z1226 120)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1331,(R Z2351 u14 14),Z3546⟩,⟨(R u1 Z417 1),Z1583,(R (R (R Z2537 u81 81) u97 97) u117 117),Z3810⟩,⟨Z921,(R (R u100 Z1869 100) u116 116),(R u120 Z2841 120),Z4115⟩,⟨(R u85 Z1107 85),(R u121 Z2096 121),(R (R Z3206 u122 122) u128 128),(R u85 Z1107 85)⟩⟩,⟨⟨(R u1 Z90 1),Z1435,Z2383,Z3612⟩,⟨(R (R Z506 u76 76) u78 78),Z1638,Z2594,(R (R Z3896 u14 14) u78 78)⟩,⟨(R Z959 u17 17),(R u37 Z1914 37),(R u57 Z2926 57),Z4140⟩,⟨(R u85 Z1157 85),(R Z2164 u122 122),(R Z3262 u128 128),(R u85 Z1157 85)⟩⟩,⟨⟨(R u12 Z146 12),Z1496,Z2416,Z3666⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R u100 Z1753 100),(R Z2645 u116 116),(R (R Z3953 u14 14) u78 78)⟩,⟨(R (R Z1011 u28 28) u148 148),(R Z1983 u167 167),(R u121 Z3027 121),(R (R Z1011 u28 28) u148 148)⟩,⟨(R Z1206 u56 56),Z2221,Z3375,(R Z1206 u56 56)⟩⟩,⟨⟨(R u79 Z331 79),Z1537,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3746⟩,⟨(R (R Z801 u14 14) u15 15),(R u100 Z1800 100),(R u120 Z2792 120),Z4039⟩,⟨(R u21 Z1046 21),(R u120 Z2047 120),(R u121 Z3132 121),(R u21 Z1046 21)⟩,⟨(R u57 (R u27 Z1239 27) 57),(R u37 Z2284 37),Z3488,(R u57 (R u27 Z1239 27) 57)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z1339 u122 122),(R Z2355 u14 14),Z3551⟩,⟨Z455,(R u79 Z1595 79),Z2553,Z3816⟩,⟨Z927,(R u37 Z1879 37),(R Z2858 u117 117),Z4122⟩,⟨Z1129,(R u121 Z2109 121),Z3211,Z1129⟩⟩,⟨⟨(R u1 Z100 1),(R (R Z1444 u76 76) u91 91),Z2390,Z3635⟩,⟨(R u27 (R u12 Z520 12) 27),(R Z1655 u128 128),Z2607,Z3908⟩,⟨(R (R Z983 u81 81) u91 91),(R u101 Z1934 101),(R u121 Z2935 121),Z4147⟩,⟨(R u85 Z1170 85),(R Z2169 u122 122),Z3319,(R u85 Z1170 85)⟩⟩,⟨⟨(R u12 Z158 12),Z1507,(R u79 Z2421 79),Z3690⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R Z1763 u97 97),Z2662,(R (R Z3960 u14 14) u78 78)⟩,⟨Z1017,(R u101 Z1997 101),(R u121 Z3039 121),Z1017⟩,⟨(R u120 Z1217 120),Z2252,Z3385,(R u120 Z1217 120)⟩⟩,⟨⟨(R u79 Z344 79),(R Z1547 u78 78),Z2466,Z3752⟩,⟨Z894,Z1811,Z2797,Z4047⟩,⟨(R u85 Z1066 85),(R u120 Z2053 120),(R u121 Z3144 121),(R u85 Z1066 85)⟩,⟨(R u57 (R u27 Z1251 27) 57),(R u101 Z2304 101),Z3496,(R u57 (R u27 Z1251 27) 57)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u27 Z1355 27),Z2366,Z3602⟩,⟨Z469,Z1609,(R (R Z2563 u58 58) u178 178),Z3821⟩,⟨Z936,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R u120 (R Z2907 u116 116) 120) u128 128),Z4126⟩,⟨(R u21 Z1133 21),Z2126,(R (R (R Z3232 u59 59) u64 64) u191 191),(R u21 Z1133 21)⟩⟩,⟨⟨(R u65 Z115 65),(R u21 Z1452 21),(R Z2406 u15 15),Z3644⟩,⟨(R u27 Z532 27),Z1712,(R (R Z2616 u59 59) u179 179),Z3916⟩,⟨Z990,(R u37 Z1959 37),(R u121 Z2939 121),Z4165⟩,⟨Z1188,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3325,Z1188⟩⟩,⟨⟨(R u100 Z180 100),Z1518,(R u79 Z2427 79),Z3696⟩,⟨(R u79 Z758 79),Z1785,Z2770,Z4024⟩,⟨Z1032,Z2011,(R (R (R Z3104 u116 116) u122 122) u128 128),Z1032⟩,⟨Z1222,(R u100 Z2260 100),Z3415,Z1222⟩⟩,⟨⟨(R Z375 u136 136),Z1557,(R Z2484 u128 128),Z3756⟩,⟨Z899,(R u100 Z1849 100),Z2824,Z4069⟩,⟨(R u21 Z1078 21),Z2064,Z3178,(R u21 Z1078 21)⟩,⟨Z1305,Z2329,Z3506,Z1305⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1325,Z2341,Z3524⟩,⟨(R u1 Z408 1),(R u27 Z1571 27),(R u57 Z2490 57),Z3794⟩,⟨(R Z906 u17 17),(R u100 Z1866 100),(R u120 Z2838 120),Z4077⟩,⟨(R u85 Z1103 85),(R u57 Z2080 57),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u85 Z1103 85)⟩⟩,⟨⟨(R u65 Z65 65),(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),(R Z2379 u78 78),Z3609⟩,⟨(R Z484 u14 14),(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R Z2591 u116 116) u122 122),Z3866⟩,⟨(R u27 Z953 27),(R u37 Z1910 37),(R u57 Z2923 57),Z4134⟩,⟨(R u21 Z1144 21),(R (R (R Z2143 u44 44) u58 58) u170 170),(R Z3259 u128 128),(R u21 Z1144 21)⟩⟩,⟨⟨(R u65 Z129 65),(R Z1470 u157 157),Z2413,Z3661⟩,⟨(R u12 Z570 12),(R u100 Z1749 100),(R Z2642 u116 116),(R (R Z3950 u14 14) u78 78)⟩,⟨Z999,(R u37 Z1972 37),(R u121 Z2944 121),Z999⟩,⟨Z1199,Z2218,Z3359,Z1199⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z1527,Z2450,Z3704⟩,⟨(R u12 Z795 12),(R u100 Z1797 100),(R (R Z2777 u53 53) u56 56),Z4032⟩,⟨(R Z1040 u116 116),(R u100 Z2042 100),(R u57 Z3117 57),(R Z1040 u116 116)⟩,⟨(R u120 Z1227 120),Z2276,Z3449,(R u120 Z1227 120)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z1336 u122 122),(R Z2352 u14 14),Z3547⟩,⟨(R u1 Z421 1),(R u79 Z1587 79),Z2541,Z3811⟩,⟨Z922,(R (R u100 Z1870 100) u116 116),(R u120 Z2842 120),Z4116⟩,⟨(R u85 Z1109 85),(R u121 Z2100 121),(R (R Z3207 u122 122) u128 128),(R u85 Z1109 85)⟩⟩,⟨⟨(R u1 Z91 1),Z1438,Z2385,Z3613⟩,⟨Z512,Z1644,Z2598,Z3901⟩,⟨Z968,(R Z1931 u166 166),(R u57 Z2927 57),Z4141⟩,⟨(R u85 Z1159 85),(R Z2166 u122 122),Z3263,(R u85 Z1159 85)⟩⟩,⟨⟨(R u12 Z149 12),Z1500,(R u79 Z2417 79),Z3668⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),(R u100 Z1754 100),Z2649,(R (R Z3954 u14 14) u78 78)⟩,⟨(R (R Z1013 u28 28) u148 148),(R u101 Z1985 101),(R u121 Z3028 121),(R (R Z1013 u28 28) u148 148)⟩,⟨Z1213,Z2222,Z3376,Z1213⟩⟩,⟨⟨Z333,Z1539,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3747⟩,⟨(R u79 Z811 79),(R u100 Z1801 100),(R u120 Z2793 120),Z4041⟩,⟨(R u21 Z1050 21),(R u100 Z2048 100),(R u121 Z3137 121),(R u21 Z1050 21)⟩,⟨(R u57 Z1242 57),(R u37 Z2285 37),Z3491,(R u57 Z1242 57)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z1340 u122 122),Z2356,Z3598⟩,⟨Z459,(R u79 Z1599 79),Z2557,Z3817⟩,⟨Z929,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u120 Z2888 120),Z4123⟩,⟨(R u21 Z1130 21),Z2117,Z3226,(R u21 Z1130 21)⟩⟩,⟨⟨(R u1 Z102 1),(R (R Z1445 u76 76) u91 91),Z2394,Z3637⟩,⟨(R u12 Z521 12),(R Z1656 u128 128),Z2610,Z3909⟩,⟨(R (R Z986 u81 81) u91 91),(R u101 Z1936 101),(R u121 Z2936 121),Z4151⟩,⟨Z1180,Z2170,Z3321,Z1180⟩⟩,⟨⟨(R Z164 u36 36),Z1511,(R u79 Z2424 79),Z3691⟩,⟨(R u79 Z660 79),Z1765,(R (R Z2670 u36 36) u56 56),Z4017⟩,⟨Z1020,(R u101 Z1998 101),Z3052,Z1020⟩,⟨(R u120 Z1218 120),(R u100 Z2254 100),Z3390,(R u120 Z1218 120)⟩⟩,⟨⟨(R u79 Z346 79),(R Z1550 u78 78),Z2470,Z3753⟩,⟨Z896,(R Z1817 u97 97),(R Z2804 u117 117),Z4048⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u120 (R u100 Z2054 100) 120),(R u121 Z3150 121),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨(R u121 Z1268 121),(R u101 Z2310 101),Z3500,(R u121 Z1268 121)⟩⟩⟩,⟨⟨⟨(R Z61 u130 130),(R u27 Z1358 27),Z2367,Z3603⟩,⟨(R u12 Z473 12),Z1614,(R (R Z2565 u58 58) u178 178),Z3823⟩,⟨(R u27 Z941 27),Z1905,(R u120 (R Z2908 u116 116) 120),Z4130⟩,⟨(R u21 Z1140 21),Z2135,(R (R (R Z3233 u59 59) u64 64) u191 191),(R u21 Z1140 21)⟩⟩,⟨⟨(R u65 Z116 65),(R u21 Z1456 21),(R Z2408 u15 15),Z3645⟩,⟨(R u79 Z551 79),Z1729,(R (R Z2618 u59 59) u179 179),Z3917⟩,⟨Z992,(R u37 Z1960 37),(R u121 Z2940 121),Z4166⟩,⟨Z1190,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3327,Z1190⟩⟩,⟨⟨(R u100 Z183 100),(R Z1521 u14 14),(R u79 Z2428 79),Z3697⟩,⟨(R u79 Z772 79),(R (R Z1787 u33 33) u36 36),Z2771,Z4025⟩,⟨Z1036,Z2020,Z3105,Z1036⟩,⟨(R u120 Z1223 120),Z2261,Z3417,(R u120 Z1223 120)⟩⟩,⟨⟨(R Z376 u136 136),(R u27 Z1558 27),(R Z2485 u128 128),Z3757⟩,⟨Z901,(R u100 Z1851 100),(R (R Z2828 u53 53) u56 56),Z4070⟩,⟨(R u21 Z1080 21),(R u57 Z2067 57),(R (R (R Z3179 u58 58) u64 64) u190 190),(R u21 Z1080 21)⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),Z2330,Z3517,(R (R (R Z1310 u28 28) u58 58) u154 154)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
