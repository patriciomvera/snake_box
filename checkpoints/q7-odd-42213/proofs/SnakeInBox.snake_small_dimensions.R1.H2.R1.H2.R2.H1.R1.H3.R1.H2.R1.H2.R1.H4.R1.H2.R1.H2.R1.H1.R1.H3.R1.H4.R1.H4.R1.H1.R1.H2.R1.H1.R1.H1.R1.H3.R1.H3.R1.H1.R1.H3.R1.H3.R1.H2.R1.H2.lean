import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s2506950 : Store4 := (node (node (node (node (node (lf 57349) (lf 12819226767) (lf 8191327264458147414166) (lf 69826371108926)) (node (lf 92918464454789) (lf 1432213954964701238) (lf 17114587355) (lf 3211583)) (node (lf 12282159239) (lf 5369282628) (lf 9076843046387410583718) (lf 139647641436176)) (node (lf 56628003282983) (lf 5436448785) (lf 141303419363565) (lf 17047249022))) (node (node (lf 2483101701) (lf 16174686383) (lf 6376087579) (lf 3227907)) (node (lf 44533509529617) (lf 1515697) (lf 123710025179345) (lf 3244363)) (node (lf 1269907) (lf 1794243) (lf 7584194661) (lf 1335348)) (node (lf 127005338427527) (lf 1080978823360118928) (lf 1007667) (lf 15772418144))) (node (node (lf 2617319431) (lf 29140480991253) (lf 6241820749) (lf 3293463)) (node (lf 12013707411) (lf 55531042086981) (lf 59930162520133) (lf 3342687)) (node (lf 122058542629006) (lf 13758931085) (lf 69826572574799) (lf 123156577386536)) (node (lf 6789194545579406164104) (lf 1744981) (lf 2056371) (lf 6789194545579406164104))) (node (node (lf 1122313) (lf 7010591510958326464662) (lf 69825364451415) (lf 3309863)) (node (lf 14295408773) (lf 6912794631) (lf 9003074085041038983332) (lf 3252619)) (node (lf 29139809902597) (lf 14966989007) (lf 131407143362735) (lf 13087719478)) (node (lf 1433647) (lf 9003002018649834291348) (lf 8523833435) (lf 1433647)))) (node (node (node (lf 1106053) (lf 1450033) (lf 9076798001593970114710) (lf 9445881521099733975230)) (node (lf 13758505101) (lf 1564855) (lf 17114587343) (lf 3326271)) (node (lf 963870385950048390) (lf 5369266184) (lf 128108608659625) (lf 12214255640)) (node (lf 56628540203047) (lf 7583965201) (lf 141303419347177) (lf 126458065109076))) (node (node (lf 4630683653) (lf 132503030800529) (lf 14832853147) (lf 3318163)) (node (lf 936845489248256140) (lf 140750240546992) (lf 141302345441489) (lf 3178833)) (node (lf 14832328853) (lf 5436448837) (lf 7584194605) (lf 14362632278)) (node (lf 1384489) (lf 5839167571) (lf 67076786634802) (lf 15772450916))) (node (node (lf 4765048839) (lf 3557064724) (lf 14832853205) (lf 3211553)) (node (lf 1220629) (lf 117111747289221) (lf 59380406698052) (lf 3309923)) (node (lf 158336117121040) (lf 8707854109071898083468) (lf 69826438094895) (lf 131952670539816)) (node (lf 8560118009301034123400) (lf 50583239802900) (lf 9224480056518695862450) (lf 8560118009301034123400))) (node (node (lf 2751537159) (lf 9076653869361651826838) (lf 12913288357382577635406) (lf 3244331)) (node (lf 47830433718291) (lf 12027736550504854511622) (lf 56631493189671) (lf 10939924496)) (node (lf 55528894341157) (lf 16040714439) (lf 9372026984762365821102) (lf 125356540198966)) (node (lf 4228243495) (lf 52232641372183) (lf 8255283293) (lf 4228243495)))) (node (node (node (lf 1204359) (lf 26941055115281) (lf 15034163412) (lf 141304358904033)) (node (lf 9731956871) (lf 2089151) (lf 53332690051105) (lf 3227973)) (node (lf 18143619751945) (lf 181425459019852) (lf 128108541542568) (lf 15033171992)) (node (lf 88859811120685952352403462) (lf 123709085573265) (lf 9445818464107210014928) (lf 123159664394326))) (node (node (lf 13221568645) (lf 3691421747) (lf 9224371956933029675162) (lf 3178773)) (node (lf 1543675923) (lf 1859779) (lf 1153045214564942032) (lf 3277139)) (node (lf 14832279693) (lf 7315497029) (lf 13429734148748914294828) (lf 1925283)) (node (lf 26940786647049) (lf 5839151123) (lf 2007251) (lf 131956831289446))) (node (node (lf 13355786375) (lf 30239992635415) (lf 14832804045) (lf 3178789)) (node (lf 29138736029701) (lf 1026932878448541828) (lf 125909316706469) (lf 3309933)) (node (lf 811043) (lf 7449747535) (lf 140203907735783) (lf 14227767348)) (node (lf 483375) (lf 134705007239381) (lf 17114783927) (lf 483375))) (node (node (lf 1677795333) (lf 4228341811) (lf 123710025162959) (lf 3178801)) (node (lf 47832446984211) (lf 127008023044231) (lf 56631426072614) (lf 13087408144)) (node (lf 88255274414894044026257412) (lf 8781650092566125265038) (lf 62129856946225) (lf 139650191573046)) (node (lf 7449600047) (lf 51682885550102) (lf 884828) (lf 7449600047)))) (node (node (node (lf 1597587) (lf 11216124826914795126800) (lf 8255152219) (lf 141304291786976)) (node (lf 13892968591) (lf 17114325167) (lf 53332622934048) (lf 3211591)) (node (lf 17593863929864) (lf 1925325) (lf 1958123) (lf 16107044888)) (node (lf 100616656707719) (lf 132505178579089) (lf 9445818464106941382832) (lf 131955757547606))) (node (node (lf 13221666949) (lf 3691405331) (lf 6241869909) (lf 3162391)) (node (lf 5570224147) (lf 5167947781) (lf 6913040483) (lf 3211615)) (node (lf 14966546575) (lf 15906513101) (lf 1957999) (lf 100066832859176)) (node (lf 26391030824968) (lf 14295916691) (lf 2023635) (lf 139654083887216))) (node (node (lf 11208417415) (lf 30239925518358) (lf 69825498701915) (lf 3326245)) (node (lf 10182836929063844724740) (lf 6912860231) (lf 9003074085041039229092) (lf 3244399)) (node (lf 1859747) (lf 7449862223) (lf 140203907735727) (lf 15435874356)) (node (lf 15704899746) (lf 8117540287063797563540) (lf 2056315) (lf 15704899746))) (node (node (lf 2751602697) (lf 1564735) (lf 15101321423) (lf 3326257)) (node (lf 10256777044238822162438) (lf 5436399685) (lf 131407143297191) (lf 125353990062096)) (node (lf 125355399856260) (lf 5436465169) (lf 62129789829168) (lf 15302418532)) (node (lf 16040468655) (lf 119311441649815) (lf 69826438225983) (lf 16040468655))))) (node (node (node (node (lf 155653) (lf 16040583343) (lf 9076798002144061571222) (lf 140204578824383)) (node (lf 79174032212100) (lf 1432213954964701230) (lf 140202699579599) (lf 3244351)) (node (lf 14429642887) (lf 43985163288584) (lf 9076870068535266164902) (lf 1335320)) (node (lf 30239321546759) (lf 62128917192781) (lf 132507192107217) (lf 117661971955796))) (node (node (lf 4630585349) (lf 132503030849681) (lf 4501428942933745877018) (lf 3252619)) (node (lf 2951623176328392572936) (lf 2105529) (lf 123709890961617) (lf 3260747)) (node (lf 1794203) (lf 1925339) (lf 62129722662989) (lf 12215148598)) (node (lf 127005875298439) (lf 1080987069898670224) (lf 811091) (lf 131956428636256))) (node (node (lf 4764803079) (lf 3557179428) (lf 12839366271999406669900) (lf 3244315)) (node (lf 10403111059) (lf 55531042021381) (lf 59930162520101) (lf 3162467)) (node (lf 122058542596238) (lf 15906611405) (lf 69826572574767) (lf 125355600674856)) (node (lf 8560118009301034123428) (lf 51132995624981) (lf 1859795) (lf 8560118009301034123428))) (node (node (lf 1140924423) (lf 9076653869361651925158) (lf 69825364418639) (lf 3326247)) (node (lf 116558232961156) (lf 56630687948871) (lf 1892455) (lf 3187075)) (node (lf 55528894308389) (lf 16040730831) (lf 140203773255855) (lf 116560447045686)) (node (lf 3288719399) (lf 1761367) (lf 8523833403) (lf 3288719399)))) (node (node (node (lf 1204357) (lf 26941189333009) (lf 123709622509781) (lf 9445881521099197104318)) (node (lf 13758472325) (lf 17114325175) (lf 9371954918371161194702) (lf 3350935)) (node (lf 18143619768341) (lf 647245) (lf 132506789404841) (lf 1597464)) (node (lf 56628540137479) (lf 62128917192721) (lf 132507057856721) (lf 15772319828))) (node (node (lf 4630814725) (lf 16174686353) (lf 16846151899) (lf 3326211)) (node (lf 936845489248256136) (lf 1614019) (lf 9445746397716005191888) (lf 3211601)) (node (lf 1269901) (lf 6241787981) (lf 62129722466349) (lf 15033720928)) (node (lf 26940786663461) (lf 6107603027) (lf 2023669) (lf 131956697071716))) (node (node (lf 9597689991) (lf 1499191) (lf 123709890928845) (lf 3244321)) (node (lf 29138736029715) (lf 125907840311429) (lf 59380406698020) (lf 3342691)) (node (lf 303139) (lf 1695823) (lf 13503521126143398363182) (lf 139649252048936)) (node (lf 8560118009301034107016) (lf 46734747664404) (lf 16443547861) (lf 8560118009301034107016))) (node (node (lf 13745036271621) (lf 9076653868811560468630) (lf 123710025195735) (lf 3260715)) (node (lf 30238247673863) (lf 127008023109831) (lf 61029808136231) (lf 92368640737296)) (node (lf 55528894275589) (lf 13893165199) (lf 9372022478413690945710) (lf 126456051843126)) (node (lf 3154436111) (lf 51682885648454) (lf 8188166236) (lf 3154436111)))) (node (node (node (lf 1335431) (lf 62125695672361) (lf 1794139) (lf 17249067249)) (node (lf 11745239183) (lf 12819292335) (lf 53332689952801) (lf 3293509)) (node (lf 17593863946260) (lf 1695949) (lf 131957033582760) (lf 15301640216)) (node (lf 100617059377319) (lf 132505178595473) (lf 9445818464107210014896) (lf 125358687682646))) (node (node (lf 11074117765) (lf 3959857203) (lf 1810525) (lf 3227925)) (node (lf 3422724115) (lf 1613893) (lf 1153045214564909264) (lf 3342675)) (node (lf 120956615032972) (lf 7315628109) (lf 132507057823949) (lf 16107462768)) (node (lf 26391030841380) (lf 12470404365078758055954) (lf 2007219) (lf 139653412798566))) (node (node (lf 10134610055) (lf 34638307581975) (lf 1008927827197329612) (lf 3195173)) (node (lf 46730922074117) (lf 1026937276495052932) (lf 128108474179749) (lf 3342701)) (node (lf 1351843) (lf 6375989319) (lf 132507192058063) (lf 14362001460)) (node (lf 1342104577880981538) (lf 121510599237781) (lf 16577781975) (lf 1342104577880981538))) (node (node (lf 2751537157) (lf 4228341787) (lf 140202833862871) (lf 3211569)) (node (lf 47832446984199) (lf 963883583311200390) (lf 60480052314150) (lf 116557896908816)) (node (lf 125905424130181) (lf 1712209) (lf 62129856716849) (lf 14228676692)) (node (lf 4058562945784431820814) (lf 119311441748119) (lf 2089087) (lf 4058562945784431820814)))) (node (node (node (lf 873787397950718084) (lf 11879702697) (lf 6241869851) (lf 3162371)) (node (lf 927837190414786694) (lf 1564857) (lf 53332622835744) (lf 3227975)) (node (lf 1269787) (lf 1695939) (lf 1925347) (lf 17046683672)) (node (lf 127005875314855) (lf 132506252353681) (lf 9445818463007429755056) (lf 139652339056726))) (node (node (lf 13221798021) (lf 92484965266054652776169490) (lf 53332555767885) (lf 3211543)) (node (lf 3025491222364862709779) (lf 6778691653) (lf 1594330349893869602) (lf 3277151)) (node (lf 104463940632718) (lf 14027432077) (lf 69826572574823) (lf 13087604776)) (node (lf 128104984289447) (lf 14698602707) (lf 2023603) (lf 128104984289447))) (node (node (lf 13355901063) (lf 34088551759894) (lf 53332690001999) (lf 3162407)) (node (lf 10182981044251920580612) (lf 5302181895) (lf 8707908163813707907236) (lf 3285391)) (node (lf 1351717) (lf 7449731087) (lf 132507191861423) (lf 1925172)) (node (lf 3288703013) (lf 9003002018649834406036) (lf 1040507) (lf 3288703013))) (node (node (lf 2751668233) (lf 69823216705591) (lf 17114603743) (lf 3227955)) (node (lf 12282159251) (lf 4765294601) (lf 9076870068535266394310) (lf 126453501706256)) (node (lf 1368103) (lf 62128917192783) (lf 508967238280806448) (lf 15436636262)) (node (lf 12819226791) (lf 135804250415255) (lf 69827176546398) (lf 12819226791))))) (node (node (node (node (lf 155655) (lf 16040452239) (lf 9076770979996205891734) (lf 9445881521099734106334)) (node (lf 92368171745412) (lf 1432213954964668462) (lf 14967038159) (lf 3277119)) (node (lf 14429905047) (lf 4698177544) (lf 9076870067985174806694) (lf 11274616856)) (node (lf 56628540153895) (lf 7584096337) (lf 132507192074449) (lf 123159530176596))) (node (node (lf 1409392645) (lf 11879653521) (lf 14967087323) (lf 3260675)) (node (lf 792713258540826760) (lf 2105521) (lf 141302345474265) (lf 3293515)) (node (lf 14698111123) (lf 1053962173398220994) (lf 62129722662957) (lf 1597603)) (node (lf 6715398561535624495238) (lf 1080987069898653840) (lf 811059) (lf 139653010145376))) (node (node (lf 2617434119) (lf 3557179412) (lf 123709890978005) (lf 3277083)) (node (lf 12013723795) (lf 11953940565911115702276) (lf 55531981545509) (lf 3195235)) (node (lf 53328528744465) (lf 14832738445) (lf 69826438291535) (lf 126455112319016)) (node (lf 8560081976655523119240) (lf 51132995510293) (lf 1859763) (lf 8560081976655523119240))) (node (node (lf 22541666164743) (lf 9076653869361651925142) (lf 12913153249393756520526) (lf 3162411)) (node (lf 1237015) (lf 47834057990151) (lf 61029808365639) (lf 3219847)) (node (lf 55528088969221) (lf 14027448463) (lf 9372026984762366017710) (lf 117659958689846)) (node (lf 4228259887) (lf 52232641470535) (lf 17114816731) (lf 4228259887)))) (node (node (node (lf 1335429) (lf 62125695688745) (lf 14564376788) (lf 9445881518900173848766)) (node (lf 112159850864772) (lf 1564847) (lf 1843297) (lf 3178821)) (node (lf 13745439023113) (lf 745549) (lf 132506789388457) (lf 14227767320)) (node (lf 88858040197222780681601030) (lf 101553901350691461298487312) (lf 132507057856689) (lf 131955623329876))) (node (node (lf 10000343173) (lf 1080961229026295952) (lf 14967070875) (lf 3350935)) (node (lf 936845489248239752) (lf 1630403) (lf 1013431976714764496) (lf 3162451)) (node (lf 14832328845) (lf 7315529805) (lf 7315693645) (lf 15302156388)) (node (lf 22542605918217) (lf 5704933395) (lf 2056437) (lf 139653278580836))) (node (node (lf 10134560903) (lf 34638307680295) (lf 15101305045) (lf 3293473)) (node (lf 46730922074131) (lf 125908377182341) (lf 55531914428452) (lf 3178861)) (node (lf 319523) (lf 5436465223) (lf 13503584177088541343790) (lf 12214255668)) (node (lf 385069) (lf 50583239688212) (lf 17114783975) (lf 385069))) (node (node (lf 1140924421) (lf 12416639145) (lf 140202833862875) (lf 3309867)) (node (lf 47830433718279) (lf 118211393151111) (lf 60480052543558) (lf 9664102416)) (node (lf 88253503491431971867082756) (lf 16040845519) (lf 1974385) (lf 15772074038)) (node (lf 7449468967) (lf 51682885648406) (lf 999532) (lf 7449468967)))) (node (node (node (lf 1597575) (lf 62125695639569) (lf 6376104027) (lf 17249067233)) (node (lf 13892722831) (lf 140200551833775) (lf 53332555735073) (lf 3342661)) (node (lf 13745371906056) (lf 1679555) (lf 131957033566376) (lf 15435874328)) (node (lf 96218610196615) (lf 132506252353741) (lf 8892402629997261095088) (lf 126458199326806))) (node (node (lf 13221601413) (lf 3557187603) (lf 53332555817045) (lf 3277077)) (node (lf 5570207763) (lf 5704884293) (lf 1153045214430691536) (lf 3178845)) (node (lf 10403111055) (lf 14027432133) (lf 131957302051020) (lf 17046986878)) (node (lf 22542538801160) (lf 14430150867) (lf 2056439) (lf 16108052592))) (node (node (lf 11208351879) (lf 34088551858214) (lf 1826911) (lf 3227941)) (node (lf 46732801155093) (lf 1630279) (lf 130307497435301) (lf 3162479)) (node (lf 1368227) (lf 7449731143) (lf 132507192058031) (lf 15033172020)) (node (lf 1433763) (lf 119311307415701) (lf 16577781943) (lf 1433763))) (node (node (lf 22541666230281) (lf 8254906427) (lf 15101321431) (lf 3244337)) (node (lf 10256632912558071889926) (lf 1035941177349128326) (lf 131407277777095) (lf 117657408552976)) (node (lf 92370051022980) (lf 6510223439) (lf 62129722499121) (lf 14362894422)) (node (lf 11879702695) (lf 122610110881991) (lf 69827243663455) (lf 11879702695)))) (node (node (node (lf 1089541) (lf 97318524493969) (lf 6376087635) (lf 3187075)) (node (lf 1187857) (lf 1564849) (lf 53332488618016) (lf 3162443)) (node (lf 155037179535378) (lf 1794255) (lf 2056427) (lf 11275624488)) (node (lf 127004935774343) (lf 1080987069898670284) (lf 1007715) (lf 125359358771296))) (node (node (lf 1105927) (lf 12282388627) (lf 6510321749) (lf 3227927)) (node (lf 10134659219) (lf 5704818693) (lf 15504023779) (lf 3293535)) (node (lf 122056126677134) (lf 14832738501) (lf 62129856897103) (lf 116559507521576)) (node (lf 101716168319113) (lf 14430134419) (lf 2056419) (lf 101716168319113))) (node (node (lf 13356032135) (lf 101717107957927) (lf 69825498701911) (lf 3211559)) (node (lf 10182981059645083369476) (lf 6912925767) (lf 9003056068993060733092) (lf 3309935)) (node (lf 29140078370853) (lf 4058707078566841466894) (lf 140203773452495) (lf 16107044916)) (node (lf 7315267629) (lf 9002984002601856041108) (lf 1007707) (lf 7315267629))) (node (node (lf 79790579942186610048679940) (lf 69823216672815) (lf 140202699612375) (lf 3309875)) (node (lf 14429642899) (lf 5436399625) (lf 9076870068535266394278) (lf 15771762704)) (node (lf 30239724216359) (lf 6510223437) (lf 62129789599792) (lf 1925315)) (node (lf 11745419407) (lf 122609976533143) (lf 69827176546366) (lf 11745419407))))) (node (node (node (node (lf 1161947396767268868) (lf 8781505959783715618958) (lf 9076798002144061472918) (lf 9445881521099734106302)) (node (lf 9731940485) (lf 12819292335) (lf 17114587351) (lf 3309887)) (node (lf 118209782145159) (lf 5369282568) (lf 132506789404901) (lf 426008)) (node (lf 56627600613383) (lf 6510223377) (lf 141303419363537) (lf 125358553464916))) (node (node (lf 2483200005) (lf 16174686377) (lf 16846135515) (lf 3293443)) (node (lf 936828446616682632) (lf 17248493745) (lf 141302345474257) (lf 3342667)) (node (lf 1269909) (lf 1679437) (lf 7584194637) (lf 14228414548)) (node (lf 8486285992611741450374) (lf 1728595) (lf 679987) (lf 126459138850916))) (node (node (lf 4764917767) (lf 29140413874196) (lf 15101305051) (lf 3178785)) (node (lf 7748434236364146507923) (lf 125908377247941) (lf 59930162274341) (lf 3228003)) (node (lf 158331889188880) (lf 15906480269) (lf 69826438291503) (lf 15771959336)) (node (lf 8560118005452542083208) (lf 50583239802948) (lf 1728691) (lf 8560118005452542083208))) (node (node (lf 1677795335) (lf 9076626847213796245654) (lf 12913288357932669026382) (lf 3195179)) (node (lf 30238247673875) (lf 56630687883271) (lf 61029808365607) (lf 9663873040)) (node (lf 29140078338053) (lf 14966972615) (lf 8855513644349823500462) (lf 123157516910646)) (node (lf 7449485359) (lf 52232641470487) (lf 139654822969562) (lf 7449485359)))) (node (node (node (lf 1597573) (lf 62125695688721) (lf 15034163414) (lf 9408965512754617893054)) (node (lf 1171471) (lf 17114325167) (lf 53332690051153) (lf 3195205)) (node (lf 18143619768329) (lf 745551) (lf 131957033582820) (lf 14362001432)) (node (lf 88859811084653856798556166) (lf 132506252353743) (lf 132506789224625) (lf 139652204838996))) (node (node (lf 11074084997) (lf 1466419) (lf 16846119067) (lf 3211529)) (node (lf 1204243) (lf 1728707) (lf 1153045214564942040) (lf 3227987)) (node (lf 1810587) (lf 6241755205) (lf 7315693613) (lf 15436374118)) (node (lf 26940786663433) (lf 6107619411) (lf 2007267) (lf 15772467302))) (node (node (lf 11208302727) (lf 34638307680279) (lf 15101305037) (lf 3326241)) (node (lf 46732801122323) (lf 954875284410613892) (lf 59380406452260) (lf 3244397)) (node (lf 417827) (lf 6376005711) (lf 13503584176538181550126) (lf 1597492)) (node (lf 483373) (lf 121510599237829) (lf 17114783959) (lf 483373))) (node (node (lf 22541666164741) (lf 12416630952) (lf 15101321435) (lf 3326251)) (node (lf 47832447000599) (lf 127007486173319) (lf 60480052543526) (lf 100065222246416)) (node (lf 88255274378863047984037892) (lf 16040714383) (lf 62129856946257) (lf 131953610063926)) (node (lf 4228243471) (lf 47834259308566) (lf 999516) (lf 4228243471)))) (node (node (node (lf 1335443) (lf 11215841098488869093392) (lf 6241869907) (lf 17248952545)) (node (lf 11745222791) (lf 17114325175) (lf 53332622934096) (lf 3162439)) (node (lf 17593863946248) (lf 1794253) (lf 1941739) (lf 1925144)) (node (lf 127005338443943) (lf 123709085556881) (lf 9445818464107209818288) (lf 15772336214))) (node (node (lf 11074183301) (lf 3959873587) (lf 6510321755) (lf 3293461)) (node (lf 3422740499) (lf 6778626117) (lf 1859683) (lf 3293533)) (node (lf 14966546583) (lf 14832771277) (lf 130307833233612) (lf 11274715176)) (node (lf 26391030841352) (lf 14698586323) (lf 2023651) (lf 17047576702))) (node (node (lf 13355835527) (lf 34088551858198) (lf 53332690034775) (lf 3309861)) (node (lf 46732801122309) (lf 5839118407) (lf 9003074085041039229124) (lf 3211631)) (node (lf 1466531) (lf 5302181903) (lf 140203907735759) (lf 15301640244)) (node (lf 1925295) (lf 9003002018649834406084) (lf 16577650871) (lf 1925295))) (node (node (lf 1677860873) (lf 549473243359494170) (lf 140202833862863) (lf 3309873)) (node (lf 10256777027746147745798) (lf 1035945575395639430) (lf 131407277777063) (lf 123154966773776)) (node (lf 125355601207458) (lf 7583965263) (lf 62129789829200) (lf 15033983072)) (node (lf 12819243183) (lf 135804653084887) (lf 69827243532351) (lf 12819243183)))) (node (node (node (lf 1409359877) (lf 11879702673) (lf 8255168603) (lf 3195139)) (node (lf 26940249612297) (lf 2105535) (lf 123710025212121) (lf 3195211)) (node (lf 155037179789339) (lf 1925327) (lf 1941613) (lf 426019)) (node (lf 127005875364007) (lf 1008921229322190992) (lf 1007699) (lf 126458870415456))) (node (node (lf 1543577607) (lf 100067571941522) (lf 6510321741) (lf 3277079)) (node (lf 10403094675) (lf 6778560517) (lf 1876069) (lf 3318163)) (node (lf 122058542629014) (lf 15906480325) (lf 62129856897071) (lf 117659019165736)) (node (lf 128105521160329) (lf 14698569875) (lf 2056403) (lf 128105521160329))) (node (node (lf 7305658333200028598407) (lf 100617327796375) (lf 69825498701903) (lf 3227943)) (node (lf 14295408787) (lf 5839052807) (lf 9003074083391570215076) (lf 3342703)) (node (lf 55528357437477) (lf 14027448519) (lf 140203773452463) (lf 17046683700)) (node (lf 7315234853) (lf 9003002017000365523092) (lf 1007675) (lf 7315234853))) (node (node (lf 92918464454791) (lf 1432179320012849198) (lf 14967070935) (lf 3162431)) (node (lf 118209782145171) (lf 5436383241) (lf 8781695141208057757862) (lf 131951059927056)) (node (lf 25841275035655) (lf 7583965261) (lf 62129655382064) (lf 16107724912)) (node (lf 16040452263) (lf 9076798002144061571270) (lf 69827176415294) (lf 16040452263))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x9a23ddc2dd07d5 0x17fa130c2610b76 0xea41f642698bb6 0x17ac2cf83c68f7b) (w 0x1f0614781d88f7f 0x12d23e1c59f0bfd 0x35412247c58c2a 0xffa3e4c2310f8f)) (q (w 0x9623e5c5cf0906 0xfc23e6c4f10b4a 0x16bc27047cf85ba 0x5f412a44db89b6) (w 0x19a40b781d304fa 0x188430e86230ca2 0x13f2270c0070c36 0x44a3e8c5bb0b8a))) (q (q (w 0x14ec2fe47d381de 0x16e42df86048fab 0x1f662d082568faf 0x1f6e23c846f0649) (w 0xf623eec5a707d9 0x95a1ecc3e10b62 0xea41e443e18462 0x1f862e784028fbf)) (q (w 0x101a3f1c5db0bdd 0x762200c4010b72 0x12e42764407851a 0x1f9e372869e8fcb) (w 0x1fa623d8615095d 0x9823f5c2910c11 0x168c26647ed852e 0x174414b82648fdf)))) (q (q (q (w 0x1c2413687048fe3 0x1fd62eb82648fe7 0x91a3fbc5db0bf5 0x167c2fd47f98462) (w 0x17f23fec3eb0ff7 0x18ec07a47ff8bb6 0x200e31d80f69003 0x2016010801f0ff1)) (q (w 0x7ae0f781eb04a9 0x1a920f7c6290c81 0x74c188866d0d7e 0x19060cc82668c53) (w 0xd5e1ab835b0ff9 0xd6e0e9862d0cdd 0x982337c5d104c9 0x50a3fec2890332))) (q (q (w 0x169426648078522 0x18f6370863c9013 0x31a405c4550935 0x64c130480d8242) (w 0x20462908712901f 0x1012409c28904c9 0x12e426648158b8e 0x54c0aa81c6902f)) (q (w 0x206e2f085fe9033 0x74a40ec5a70795 0x14ec300466d8cda 0x2086091813c903f) (w 0x10c2411c3690ad5 0x13b21dfc3bf024a 0x201a412c4b90a76 0x175c133480788f6))))) (q (q (q (q (w 0x209e0aa81570e46 0x122a414c5210be1 0x50c09d8367085a 0x20ae2d382448917) (w 0x152c18887e70dad 0x20be1598300905b 0x1882418c0790dcd 0x1c33488338dc2)) (q (w 0x20de29a84d6906b 0x1a8241cc43307bd 0x20ce18880071066 0x183a41dc51f0bd9) (w 0x8c4121483d8b82 0x210637086a0907f 0xfaa421c59d0995 0x8c412a484588ba))) (q (q (w 0x212604480a6908f 0x1322315c62d0c55 0x422316c3c70b46 0x58c0d940c38186) (w 0x21361d483ea9097 0x1332427c5db0bd5 0x14843b7485182c6 0xe1424e48538ed2)) (q (w 0x215e07783f090ab 0xaa242cc5290bd9 0xaec1e3485b880e 0x188c310800690bb) (w 0x91c2d383c88c43 0x166419c85368c47 0x1d408b485f8b26 0x218e03d830490c3)))) (q (q (q (w 0x17aa432c2bb0ead 0x67c0ec48678662 0x65c0ec486982aa 0x21b61c2830690d7) (w 0x3543fc486f80f6 0x20d641a81d290e3 0x1372439c3850e91 0xc0243ac15b0566)) (q (w 0x19a40e94877870a 0x21e62d282548cd3 0x21ee1e4859f0bd5 0xc4243ec59d0991) (w 0x167c2f746a18d42 0x10c2440c3c710ff 0x179424088838246 0x221e06a8246910b))) (q (q (w 0x222603d80770dd5 0xf1a445c5a10bfd 0x186c003488d8876 0x48409f461b8c3a) (w 0x223e14586068c3b 0x762448c0e507e1 0x120430748938a3a 0x1d437a48958bca)) (q (w 0x22660758116912f 0x96a44dc1230649 0x8c412c489d84f2 0x32421983da913f) (w 0x228e2d382589143 0x17aa452c2cd09b9 0xa5c30748a78a42 0x22ae06881189153)))))) (q (q (q (q (q (w 0x17ba456c1630369 0xb341ec48af8b42 0x22ce07281429163 0x22d612280c907bd) (w 0x1d2a45bc07b1159 0x172245cc73f08ba 0x203245dc3b9047a 0x30c0a1480d81be)) (q (w 0xed420140c38282 0xc443f386b8917b 0x26a45fc4690fcf 0xdac44d48c183fa) (w 0xab43ed8143027e 0x137419f84d89137 0x230e15983d8867f 0x132a462c3b507b9))) (q (q (w 0x164a463c2470b4a 0x6da464c5990672 0x168c27648cb80f6 0xc1a467c3ef119b) (w 0x24c05548d18712 0x235629d85fa91a7 0x8b246bc55f03b1 0xffa46cc2a903f2)) (q (w 0x11ac1ff48db88e2 0x11cc30448dd8776 0x182246fc5d70516 0xacc26f48e188f6) (w 0x239625c84ee91c7 0x15a2347c6e50d1d 0x151c31448e786d2 0x168c27848e98a8a)))) (q (q (q (w 0x23b625e84fc91d7 0x23be154828703b1 0x23bc478c22103b1 0x23d62ce84ec91e7) (w 0x1f6e3a7875b0fb5 0x12ca47bc4750965 0x17b247cc38f08e2 0xb5428248fb8a42)) (q (w 0x9e413448fd8a72 0x240621983d891ff 0xaa2481c3890611 0x24c10341f583ea) (w 0x12e416e84f0920b 0x242629c84ec920f 0x1f8a485c8eb07dd 0x243e1ed890d8866))) (q (q (w 0x24462e8828b04c5 0x237a45ec40b1179 0x23ac1f548df8c2a 0x1e22489c2dd11d7) (w 0x1e6248ac78d0a76 0xb741f7491785ba 0x7de0fb81d89233 0xc1a48dc0510a01)) (q (w 0x247e282891d85aa 0x144a490c53b0fed 0x16f430349238a0a 0xc22492c5cd0a0a) (w 0x18ac00349278566 0x24a62e684fc8c57 0x12f428385d30a01 0x24b603c83089257))))) (q (q (q (q (w 0x98a497c3890afd 0x99a143c28703ea 0xb7427949318346 0x24d604981429267) (w 0x76249bc0910155 0x147c2cb4939852a 0x24f622a88fe9277 0x24fe0bd827904c1)) (q (w 0x183a4a0c53b0af1 0x7f40a149438a72 0x251e1498261128b 0x1c624a4c4b909e1) (w 0xdc24a5c6e7042a 0x224c303494d812a 0x1ec410a86fa929f 0x254e0fc889292a3))) (q (q (w 0x224a4aac4bd09f5 0x255e30686090ab2 0x176412b82790c11 0x210434849598b42) (w 0x1f044ab48418622 0x182c2da860c92b7 0x183602a88c08c17 0x179a11fc157047d)) (q (w 0x14642b545e78a3a 0x159e28c85668ad7 0xbd22b2c5190ac9 0xab417942f5855a) (w 0xb3e15582ce85e7 0xb4a168c2ab05a1 0x5540d242d38556 0x69e0aa81a6834b)))) (q (q (q (w 0x15a217bc2ad05ed 0x145c29a45698a32 0x14de28b85368a6b 0x5e20bac15302e9) (w 0x54c0bb417982a6 0x208e28c882282ef 0x239a0fbc15303ed 0x5340c648c18a32)) (q (w 0x6460a68190831b 0x8ea0a6c14d031d 0x52c0b6418f829e 0x5be0a5816e82db) (w 0x1ff20b8c14b02e1 0x172c452423b8202 0xd5e23183568ffb 0x1a270c14b09c1))) (q (q (w 0x187c00346278c4e 0x1e31280068c3f 0x74a312c66503a5 0x19ac0e946658cce) (w 0x199e33d818e83a7 0xc420c7c67d031d 0x1a7c188466b8d3a 0x19f635183108cf7)) (q (w 0xc4234ec6a50621 0x1abc1d943118d4e 0x1a8e35883b28d3f 0xeca352c6b30765) (w 0x1b1c25d43b38d5a 0x1ab636584ba8d4f 0x12ea357c6c50975 0x1b0c25d46b18d92))))))) (q (q (q (q (q (q (w 0x19fe371867e8977 0x196a31cc6e30c71 0x1b8c34b465b8dc6 0x1ace37186d48d2f) (w 0x19aa312c6e30c49 0x1b8c1d9466b8dc6 0x12ee37184ba8767 0x187a329c6e50ca5)) (q (w 0x1b94332461f8dca 0x19ee372867a8ccb 0x18ca357c6e50d5d 0x1b8432a46338dc2) (w 0x197e370865e8cab 0x1a6a348c6e10d21 0x1b84333469b8dc2 0x1a7e370869e8ccf))) (q (q (w 0x1a353c6e10d4d 0x1b6c0e940078db6 0x19f636d867c83a7 0x193231bc6bf0c6d) (w 0x1afc349464d8d7e 0x1ade35f86b68d27 0x189a35ec6bf0d79 0x1afc34e46278d7e)) (q (w 0x1a2634586888d3b 0x198a32cc68b0cb1 0x1a2c32746638d16 0x19e634586788c9f) (w 0x6a345c77d0035 0xabc00d431b8636 0xaae155801a855f 0x6a156c2ad0035)))) (q (q (q (w 0xc5400d42b18562 0xc86190801a862b 0x6a35fc73b0035 0x1dcc00d46c38ef2) (w 0x1b1e3c0801a8d8b 0x6a364c77f0035 0x1d8400d46cb8eea 0x1b6e3bd801a8dab)) (q (w 0x6a370c70b0035 0x1d3c00d46e38eee 0x6e378801a8dcb 0xc9200cc0190649) (w 0x3c19246f18e4a 0x5600a8324801f 0x1a2a192c7310de1 0x564158468b8e62))) (q (q (w 0x8ee136823a8563 0x1ac2356c1510d59 0x54425d46b182a2 0x1abe0a886ae8977) (w 0x1afa0a8c1510d4d 0x1cb436146a78e3a 0x1b0e39386c48d7f 0x1b22362c7350d8d)) (q (w 0x1ca436546c78e66 0x1b2e39186d48d93 0x1b8236ac72f0db5 0x1cac37146db8e06) (w 0x1b8e39086e48dc3 0x98200dc6e90035 0x169412346e590d2 0x1bc60b188c68dd3))))) (q (q (q (q (w 0x17c4385c51f09bd 0xf641ee84330b86 0x202412147258b96 0x8cc41a473b82c6) (w 0x9140b0874f846a 0x175428047618492 0x9123bac19b0ee7 0xb743ac47778462)) (q (w 0xec416f86208ef3 0x1d623bdc3ed07e2 0x13f23bec75d0a76 0x254c305477f8336) (w 0x121c14882a90c12 0x58c12147818b9e 0x229615983de90d3 0x231e47d85a110d1))) (q (q (w 0x20ce1d683ab1065 0x1272473c3850611 0x207412249538706 0x25762d08244903b) (w 0x61c41a495f8bde 0x87c0ec48358302 0x258e073862092c3 0x206a4b2c07b0231)) (q (w 0xe0c188496788b2 0x148c2bb496986f6 0x25b60c288e492d7 0x25be003863f01f1) (w 0x25c629c84550c09 0xc424b9c6b10b51 0x8e412b49758a82 0x16a24bcc0e712ef)))) (q (q (q (w 0x116424c497b8982 0x744142497d886a 0xa443b841d18502 0x169c12b42818512) (w 0x25fe243860e850b 0x50a4c0c4350931 0x61427849838122 0x261e03d81b8930b)) (q (w 0x9524c4c0870159 0xaec184498b8b42 0x60c12c498d80f6 0x3c00a86c4931f) (w 0x147c2bb49918f6e 0x265608189829327 0x258a4cbc4110801 0x1ec08b496381d6))) (q (q (w 0x20e606488389333 0x13224cdc53b0aed 0xa24154499d8a42 0x26862ed88fa933f) (w 0xe142be49a38f0e 0x269e21e8854934b 0x17ba4d4c2370b51 0x173c30749ab8bbe)) (q (w 0x14fc0c084ee935b 0x7940f385fc935f 0x26ce29c85969363 0x32408c49b58bfa) (w 0x26e615d862c936f 0x26ee2eb81050809 0x7940f1898b1361 0x86431286709317)))))) (q (q (q (q (q (w 0x26fe33586a8937b 0x270630d863101b9 0x24160cf82931209 0x96a4e1c6790621) (w 0x9524e2c1e503c6 0xb0431649c783ca 0x21f42f549c98a5a 0x1f824e5c52d0652)) (q (w 0x11c27849cd874e 0x79c0f188e4939f 0x274e25c84ca93a3 0x27561a9835909d9) (w 0x273a4ebc07b0369 0x9e412a49cf808a 0x276e2a8859893b3 0x17f24eec4b90991))) (q (q (w 0x2d41d949df84fe 0x9aa1e1c3c3082e 0x13224f0c5d7020a 0x154430549e38666) (w 0x279e25c89ce93cb 0xc1a4f4c3b507bd 0xd442fd49eb80f6 0x17b24f6c45f0936)) (q (w 0x9ec13449ef8a5e 0x17a426185a893e3 0x21f643e85ec93e7 0x27024fac375060d) (w 0xec15549f78162 0x27ee1c3830893f3 0x27be297884313dd 0x6d24fec19f04d5)))) (q (q (q (w 0xdf418849ff804e 0x6400a86be9403 0x7742f84a03801e 0x281e0f488ca940b) (w 0x6e2504c2b313d1 0x126a505c16500de 0x54c4fc4a0d86ea 0x283e22a840093f3)) (q (w 0x18b2508c6130c11 0x283a509c329065a 0x1b642a54a0f85aa 0x285e22f85fe942b) (w 0x2866380822b0f71 0x17f250dc2911421 0xe4c0544a1d8bc6 0xbac1b84a1f812a))) (q (q (w 0x121404a83930aa6 0xca419687be9443 0x1a7436885309447 0x289e36f854a944b) (w 0x17ba514c43d0931 0x67c27e4a2b8bba 0x543644a2d8aaa 0x28be3cb8019001e)) (q (w 0x1022518c5bd0c1d 0xeac1e34a33876a 0x256e309895a946b 0x184c11087c1129d) (w 0x28de15f8304929f 0x10024d9c51f1365 0x21c0544a3985aa 0x28f600a89f89477))))) (q (q (q (q (w 0xcf451fc00f05a1 0x1a72520c3db07ba 0x1a82521c45f08b2 0x2642522c45f08b2) (w 0x1e3a4c8c7b70032 0x4143f84a47890e 0x292e290857e9493 0x126a526c35f0739)) (q (w 0x1a641744a4f870e 0x39416a840894a3 0x295612785a894a7 0x18b621e85210c59) (w 0xffa52bc5dd0bd5 0x7fc0d24a59890a 0x6ca52dc50109f6 0x80c2b34a5d830a))) (q (q (w 0xef61de82ae94bf 0x298611180930151 0x126a4fdc07713f5 0xdd41808a6386a6) (w 0x299e033811694cb 0x29a615b852d0991 0x962535c6930da1 0x189c4b18a6d8316)) (q (w 0x13b2537c66d0cd2 0x1532538c351069a 0x11f41ff4a738dae 0x29de07e86be94eb) (w 0xf320b6c1df02d9 0xbd253cc2c301a6 0x29f627a8a7b86d2 0x16c1b383fd05e5)))) (q (q (q (w 0x1c31f80f487fb 0x293e0a28a4e94ff 0x29a540c0e504c1 0x14842bc4a838262) (w 0x24c62ea8930950b 0xaec543c52110f9 0x17342a8894e9513 0x2a2e15d8304929f)) (q (w 0x246a546c51f09b5 0xe1424d404f809e 0x2a3e22a84969237 0x1014201836705e9) (w 0x2a4e16c84ec9523 0xb741804a958a7a 0x9840bd88ea952f 0x9a43e7827901ca))) (q (q (w 0x10f43f148eb85ba 0x2a6e1c284969533 0x1a9a54ec4bd09b1 0x101254fc0fb0202) (w 0x1640d34aa1876a 0x2a964b0885a9547 0x17ea553c0d50791 0x3b43154aa98a82)) (q (w 0x1a84188877b01d2 0xd5e1ab835c9557 0x1a821aec54105ae 0x270c10b4aad8caa) (w 0x182c0fc81d8955f 0x240a558c85b0522 0x1dc4684ab380ee 0x2ad60838aa091a3)))))))) (q (q (q (q (q (q (q (w 0x4ca55bc2bb0799 0x115c24c4137826e 0x10741e44ab9886e 0x3bc1f74abb882a) (w 0xf5c01c83da957b 0x2afe2ac860a8073 0x2b0630582050285 0xd22561c39b0961)) (q (w 0x15443024ac58732 0xdcc2564ac78b9a 0x2b2e23b860a9593 0xd940a14acd8aae) (w 0x2b462e98404959f 0x182a569c55d0a09 0x12243054ad588f6 0xd9c2024ad78aae))) (q (q (w 0xcf41ee4ad98806 0x16c2014adb87b6 0x8a40e24add87fe 0x40c2044adf80c2) (w 0x2b8e03b811695c3 0x297e3028a5f0c11 0x1022572c17b04b5 0x155c3054ae785da)) (q (w 0x16d42df8adc8aaf 0x2bae29d87fe95d3 0x462576c47b0961 0xee41ed407580ea) (w 0xd841b1860a95df 0x2bce1c4857c95e3 0x136a57ac0890159 0xbd41ff4af782b6)))) (q (q (q (w 0x2bee0d284fc95f3 0x100a57ec43d078d 0x9aa57fc3bb08fe 0xdcc2584b01852e) (w 0x9aa582c4551607 0x7b42a64b078bae 0x22a62e888a89613 0x994585c22f0489)) (q (w 0x2c3e2398604961b 0x20f4580c5d11601 0x13c4276817b0a72 0x2c463ee8258907b) (w 0x5400780190d85 0xbc41de4b138f16 0xef62e984010806 0x7620fcc1f90ad1))) (q (q (w 0x17541314b158436 0x2c662e684fa962f 0x13f427f85d305e5 0xccc20a83109637) (w 0x15442e68502963b 0x9ec13e8628963f 0x2c8e01d81749643 0x13b427881ed0319)) (q (w 0x2c9e25e8774964b 0x2ca6183810f0935 0x18aa3c0c6150f01 0x2202595c0cf01ae) (w 0x6436d4881887a 0x2cb638b800f002a 0x2cbe07787dd04ad 0x17b4013862b1639))))) (q (q (q (q (w 0x2cc612185ef048a 0x29d23a7c74f0489 0x125a53ac5cf0776 0x2cd61f58b3385f2) (w 0x8c411a802b14fd 0x29fe1e282450492 0x17c2593c509164d 0xdbc2b34b3783be)) (q (w 0x2cdc1214b39840a 0xa1e2e08286966f 0x3cc12c804907dd 0x190608386409677) (w 0xfb2476c19f11d9 0xdbc2b447fb8ff6 0xc0259ec143040a 0x19f43514b3f8662))) (q (q (w 0x14e422a860a9683 0x2d162df84089687 0x16fc2014b478c1e 0x176c22e85fa9693) (w 0x13fc1af8b1a9697 0x2d3e1d585a8969b 0x2d4627e836905e5 0x53c38f814b0485)) (q (w 0x53e29c85768297 0xf7a38fcb510ee9 0x32446147758b7e 0x2d4e1b084b49187) (w 0x50a5aac5e10b51 0x17544764b578202 0xfc447e87fa91db 0x98413180e50b8a)))) (q (q (q (w 0x257a5acc45d0baa 0xd0c29a4b5b887a 0x2d7e0a2885496bb 0x246a5b0c5cb07b5) (w 0xd1c29a4b6388aa 0x2ad62eb8ab496cb 0x2722320c5d70c81 0x76c4f749c98882)) (q (w 0xd76231835c93df 0xe8e1d283130745 0xe9627f85b70a05 0x272a27fc32b1425) (w 0x110451145038656 0xd761bb835c9397 0x284e21a843b0621 0x28f2511c4b910a1))) (q (q (w 0x1ec4184a3d8032 0x2d9e0b1883e9063 0x6d25b4c16b048d 0x2b0a5b5c18700ca) (w 0x61412c4b6d8c22 0x2dc61b9830696df 0x2dce1d880e907dd 0x10342574b7585ba)) (q (w 0x17ec315897496ef 0x52c2cf83af0762 0x79443c84ee92eb 0x134c168487983ce) (w 0x13b25bccadb0076 0x2df625c8b7b85ba 0xfac18083a71149 0x2dfe0778114914b)))))) (q (q (q (q (q (w 0xf22501c7a91405 0x1040c64b818b46 0x2e1607483ec9707 0x2e1e33d86b908cd) (w 0x168c15b85230991 0x3c411c82589713 0x110443383c69717 0x186c31880d8971b)) (q (w 0x76c0b840d98296 0x2e460778b10971f 0x12741c283870dfd 0x157c3074b938866) (w 0x148442188fa972b 0x2e5e290899a9087 0x141446bc51911ad 0x135a5cdc5cd1733))) (q (q (w 0xc225aec3cf16ba 0x2aac03881150052 0x52c07783f105ae 0x3c00c801a973b) (w 0x12ba5cfc6fd002a 0x10f424b4b5396a6 0x173c23984089743 0xe5422784b09747)) (q (w 0xa241368260974b 0x105c20e8496974f 0x78c0f6857c9753 0x2aa62cf8aa89757) (w 0x24425d6c29111c1 0x1a8a5d7c26d0336 0x8040ec4bb1883a 0x3da100c13f027a)))) (q (q (q (w 0x2ece12b8255008a 0x2ed602c805d0801 0x2c23a80fd0779 0x11842fd4bb7802e) (w 0x1f642fe4bb98bc2 0x118423186289777 0x8cc3e34bbd8296 0xe5c1c8800e977f)) (q (w 0x16bc2e183de9783 0x126c19584989787 0x23a60a588e8978b 0x20d23b0c14b0ec1) (w 0x52c30d48358296 0x1e0a580068c37 0x20ca30fc14b0c3d 0x52c31548338296))) (q (q (w 0x18860a586208c57 0x19b2313c14b0c4d 0x52c1ad466d8296 0x19a60a5866886b7) (w 0x1992312c14b0c49 0x52c0e946658296 0x1dee0a5877a83a7 0x18a24b7c14b12dd)) (q (w 0x52c4de46298296 0x27060a589c0937b 0x258a4fbc14b13ed 0x52c53749638296) (w 0x2aae0a58aaa94df 0x29fa590c14b1641 0x52c3a74a7f8296 0x2cc60a58b308e9f))))) (q (q (q (q (w 0x18a20a5c14b1655 0x37c3534b2b86ea 0x189c330814c978f 0x2f2e313866c9793) (w 0x1b625e6c2e109e1 0x142427e4bcf8c42 0x195a5e8c4bd0336 0x2f560b78bd38c4e)) (q (w 0x636334865f0319 0x6400780150dc1 0x18ac1884bd78f42 0xdd416b830097b3) (w 0x2f760c2890697b7 0x2f7e12c85a509dd 0x9f44234be1830a 0x58c1234be38312))) (q (q (w 0x72401781c297cb 0x21ae0aa886a97cf 0x2fa633586b50885 0x9c5ea441b8836) (w 0x15da5f5c243048a 0x2fb62a085fb069e 0x2fbe23182d707d5 0xb7416f814b0d59)) (q (w 0x200630f880097e3 0x14025f9c1690485 0x2fd62e9819d05e2 0x1a8206cc0b101b1) (w 0x152a5fbc45b08ae 0x24e43074bf983ce 0x2ff615a8bd897f7 0x2ffe11880ef04ad)))) (q (q (q (w 0x1412600c19b0a09 0x5ec2824c03834a 0x301e14587b6980b 0xf22604c5d517a1) (w 0x11741344c0b887a 0x1bf411587b4981b 0xbca607c387070a 0x17543bf4c1180a2)) (q (w 0x304e28384fc8eff 0x13ea60ac1630371 0x2dfa60bc4fd00ba 0x6ec0d24c1980f6) (w 0x2b861788ae09837 0x95260ec2f30a09 0x61412a4c1f89ce 0x308e0c281b69843))) (q (q (w 0x1272610c2311841 0x56c4714c25828a 0x146c28b81b90612 0xb740828a2e984f) (w 0x1db41598261060a 0x56c0bd818509be 0xc7c18c81b9036e 0x1e428d85170646)) (q (w 0x2e7c3a3829d0412 0xc64191831f0456 0x297652e876c9853 0x452614c2a11851) (w 0x30b60728c2b81aa 0x6143b6826b165a 0xc6403c81b702f6 0x1db2617c323063e))))))) (q (q (q (q (q (q (w 0x30c60bd818504c6 0x172c3ad8c2f0f15 0x2e7c61485ab0b66 0xc7c18c82090456) (w 0x30a63a3829d0646 0x10f430784551535 0x13ca617cbd70c32 0x1edc29d857d05fa)) (q (w 0x146428e8c2f0c2a 0x1ed4191831f0632 0x172c618878b036e 0xa7410485ab0b66) (w 0xa9c3d48c290e8e 0x13642718512985f 0x1ec5964c3182b6 0x1d1c191831f0632))) (q (q (w 0x30cc61881b89867 0x146c28b8209185e 0x30be3a387a91852 0x1db43de80ef0e2d) (w 0x173c2e884550f2e 0x1f8c3db86070c16 0x146428e843d1863 0x146456a4c358f16)) (q (w 0x14742198c30986f 0x17ea618c78b0a32 0x14ec2ed857d160a 0x1e846188c370f6e) (w 0x14ec4d24b05986a 0xa741048b04986b 0x30bc3d48c290f6a 0x145c28984d8960b)))) (q (q (q (w 0x297261bc5cb0a36 0x146428e86070ba2 0x12c42898b5c94bb 0x15f422a83730966) (w 0x1ed42e5851b0bf6 0x30d45eb4b5d8bb6 0x29743db853b16ba 0x8245828c3702b6)) (q (w 0xa74191831f0632 0x1ea461487b509c6 0x18a252ecc2f0e8e 0x58c3ad4b058a52) (w 0x98c551826496bb 0x30a62fc825a9547 0x58c1048c330371 0x29763ad874714ba))) (q (q (w 0x1e84617c61515a9 0x1464290857f0716 0xc7c1128b9f0412 0x89c3da83190646) (w 0x15fa619c29d14ba 0x2f5c5f5838b0a52 0x1f3c07880f308f6 0x1e5c3b6875b0462)) (q (w 0x182c2e785d108aa 0xc8c18f83190c0e 0xe2e28e85190352 0x147461ac5cf12fd) (w 0xa941c54c378a32 0xc7c1128b9f0412 0x89c3da83190646 0xe2e619829d14ba))))) (q (q (q (q (w 0x8945cf820915e5 0x14ec18c8323063e 0x1edc52e82270f6a 0x175c2e4438b8716) (w 0x297628d851d076a 0x181a579cb5d0371 0x26c0614c338b9a 0xc7c0eb81a5044a)) (q (w 0x1640a140c3853a 0x11540618c3980aa 0x30ee16a83a48187 0x174c3cb845d1721) (w 0x14641d284fb02f6 0x89437e4c3d8a36 0x27ac183874700ee 0x31064658746987f))) (q (q (w 0x175427e817b0336 0x2702621c51b0a32 0x311655e8b7f0762 0x280c3cb81630576) (w 0xacc58d84db05e2 0x5ec0c1815b0056 0x1ec46581b9060a 0xe2437e82250e8e)) (q (w 0x30fc1b985910f6a 0xc641048c430eda 0x146c28b8323063e 0xb5428c838b0f5e) (w 0x3bc0618b109887 0x17542e9876d0f2e 0x310c1d284fb02f6 0xa741c587af0a36)))) (q (q (q (w 0xc7c1918b2d0a32 0x115461c40c38632 0x5ec0dd8b11034a 0x1db4077829d03ae) (w 0x53403d89269873 0xc4433083df0702 0x1e2c3158627089a 0x35406580d104fa)) (q (w 0x2dfa621c0c917fe 0xe2c3ad8c4300ee 0x2c4402485b90b56 0xfc416b83ed075e) (w 0x9c4ba4c4381de 0x309c5bf81b906fe 0x1d1c28a87b500f6 0x310c37e82250456))) (q (q (w 0x2c441f883ed0092 0x1ebc61987b70412 0x147428c829d0716 0x309a4bac5ab01de) (w 0x145403d844d1606 0xc7c1918b2d081a 0x89411587470632 0x11542d583e30412)) (q (w 0x2cb4061876d12ea 0x310e18c831f0646 0x1134258858f0741 0x310c18c831f081a) (w 0x30e4282897508aa 0x1ebc3b6851b07c6 0x2cb406185190716 0x25d618c831f0646)))))) (q (q (q (q (q (w 0x6ee0bd81bb1881 0x25d451785d30a0a 0xe2c3d7851b0412 0xc8c59680c30a32) (w 0x6ea4bac319063e 0x174c20741bb8412 0x146c4ba81bb0a0a 0x30c28c838b0f5e)) (q (w 0xc6418f8323165a 0x102c622879692eb 0xaec0c181630f16 0x282c43181b70372) (w 0x2e7c3a38a0300ee 0x82411582270a0e 0x1ebc191831f0632 0x1f243c54a0b8716))) (q (q (w 0xacc26f85cb0eb6 0x1ec0dc830502b6 0x1bf411287470a2a 0x1e8450587b50712) (w 0x25d416a8c3f181e 0x1db428d85170412 0xc7c1918b2d0186 0x172c61849758632)) (q (w 0xc140ad82b309be 0x145425a807b0372 0xe2437e82250e8e 0x146c28b82090f6a) (w 0xa7461f837312ea 0xc7c1918b2d0186 0x1dc5794a0b8632 0x141c5cf87471406)))) (q (q (q (w 0x824505822b044e 0x2cb4061838b0f5e 0xb5418c831f0646 0xd6c2938a269417) (w 0x1edc48684b49863 0x310e03d8c269883 0xe8411287470a2a 0x16ac62083730b1e)) (q (w 0xc641048c390a0a 0x1ebc619851b063e 0x147428c829d0716 0x14145da8c1a8b1f) (w 0x163c51785d308ea 0x1ebc28d81d71416 0x2cb406185190716 0x25d418c831f0646))) (q (q (w 0xb546078c3e8b1f 0x146c28c85d30a0a 0x2e724bac38b0f5e 0xebc6078497087e) (w 0x1edc22e80ef07da 0xa741c587af1866 0x25d43cb851d0a32 0x1db42c78bd70376)) (q (w 0xc6418f8323165a 0xb54448458f8186 0x22462ea850504d6 0x9ac3ad8c2d0f15) (w 0xacc26f85b30b96 0x1ec0dc830502b6 0xb5428b82090a2a 0x175428d81bb0a0a))))) (q (q (q (q (w 0x146414e838b0f5e 0x20c4579429d8e8e 0xa7411585071406 0xe2c3d782090e8e) (w 0xc6418f8323165a 0x30fa14ec58f0186 0x89c5cf87b50712 0x141416a829d044a)) (q (w 0xc8c59680c30376 0x146c28c8319063e 0xe2c3d7858f0baa 0x169c55e40c3854a) (w 0xa7607781bb84b2 0xa9626c8b2309ad 0x16a2191c51b0a2e 0x5442d4438b8762))) (q (q (w 0x20c607883ec8b1f 0xf1a4bac0590349 0xbc457d4a0b9066 0x2bee40083ee95e7) (w 0x1dfa5cec44d0961 0x2af23bfc51b0a32 0x30025cfc0ef050a 0x2ed628d85190baa)) (q (w 0x300616c8a710601 0x146428e84730c1d 0x306e23d860e981f 0x2c3a616c3af07d5) (w 0x30e628c851d0b9e 0x98a61fc10504c1 0x8d441a4c418b66 0x4142004c458466)))) (q (q (q (w 0x31262e584d8988f 0x242a401c61f1005 0x244a485c2e701e6 0x19543344c4b830a) (w 0x177421c85ea989b 0x314622a87ba989f 0x2a02629c0cf1001 0xd6c36f4a8184f2)) (q (w 0x315e0ad824298ab 0x274a62cc53f0c51 0x17b262dc52102c6 0x2ca41f84c5d8bb6) (w 0x72a62fc38505ba 0x189c3304c6182b6 0x23a2632cb2518c7 0x30c1544c67886e))) (q (q (w 0x31ae1448c3e98d3 0xe14636c45d092d 0x31c606a881c98df 0x18a2639c5dd0c51) (w 0xbd2291c5250a46 0xa44619452580ae 0x31d628c86130a3a 0x223a63bc2bb0795)) (q (w 0x223e28c851d0ba2 0x1e5c63cc0ef0f9d 0x181c30585cf08aa 0x1ebc28c851d0522) (w 0x184c447876d18ea 0x1d1c5b3875a98eb 0x164c28387a90a16 0x1ed428b85190186))))))))) (q (q (q (q (q (q (q (q (w 0x5ec456875a98f7 0x31ec3b685d50a0a 0x1ec28387a90a36 0x165c1b989eb05aa) (w 0x30c2c9850b0e8e 0x31ee3da85170a32 0x1e5c23a840b0801 0x1c5a63ec0e501de)) (q (w 0x1c44b14c7b98f6 0x95c2758a45060e 0x8c442387ff0f86 0x3440658a6e98ff) (w 0x9ec1228bf31903 0x29a45f185a918fe 0x12e43ad82310bb6 0x1edc1b9850d0f52))) (q (q (w 0x164c3d787a118ea 0x30c28b85190b2e 0x9ec4bc861e9907 0x86401589bd0ce6) (w 0xc2417081db10f2 0x1ec4f581b7036a 0x2746418747030a 0xdcc18f8319073e)) (q (w 0x146406187af0b2e 0x1ed463a87b70a2e 0xe7e136899e8633 0x14c24cfc0c30eda) (w 0x172c3668c2703ba 0x10f4197878b0cd6 0x176c3f185ed086e 0x27ac25f830905b2)))) (q (q (q (w 0x267c3a3851100f6 0x31d43db87a10632 0x14642cb83730b26 0x1ebc06185170f6a) (w 0x267e0ad84de8633 0x16a40038bb10bf5 0x9642ed80cb09d6 0xafc3c58c7d022a)) (q (w 0xb8416a84b90576 0x19a2613c23105ba 0x84413d816112c6 0x30840da825910f2) (w 0x14343a381851846 0x1d6c1188c270f52 0x31d43db83070612 0x1dc3d783730b26))) (q (q (w 0x14642cb839b0dfa 0xffa108c0c30a2e 0x102c1da8c69127a 0x9b43d482bb0f16) (w 0x145c28c85930a1a 0x5d249ec5d70186 0x137c1ee8c27806e 0x145c2e5840b076a)) (q (w 0x8d41224c698a36 0xaf408a896f18fb 0x1444634878b01aa 0xb741598797127a) (w 0xc1c18482d505c2 0x1dc108876d0eb6 0x1ebc18c839b0dfa 0x164c2cb837318f6))))) (q (q (q (q (w 0x1edc06185170a32 0x84638b87b518ea 0x1e2a18cc45d10ad 0x136c2e5815b10e2) (w 0x1bf628d851709ae 0x215e118810d0489 0x2c6c0bd8259060e 0x14643ad823117ea)) (q (w 0xb541b9851b063e 0xc643cb85d315e6 0x146c0eb8c3d05aa 0x145c28c80c30b2a) (w 0x24f663a87b70496 0x125a579c45d18f1 0x29143508c3d886e 0x31e6073811298d3))) (q (q (w 0x2fcc31488e91525 0x29a45d48c7f04f6 0x2f8c11884b90b52 0x315c0e24a938bb6) (w 0x18442b825902f6 0x1ea437e82b30612 0xdcc3ad82311526 0x145c28c80c30b2a)) (q (w 0x24f43d78c750f6e 0x136c5ae87a88dfb 0xc240da82b302b6 0x1bf43a3818500f6) (w 0x16541b9893d0f5e 0x1bf628b85190186 0x13ec49ec07b1239 0x14643bf85d50e8e)))) (q (q (q (w 0x1174475477f8a36 0x2d76065824891d7 0x31ee15f84c70c42 0xc24266806118c1) (w 0x23a40bd88e498c3 0x90c117823304c6 0x12e42978c61098e 0x8bc62b4c618186)) (q (w 0x1ea42e58a5d09b2 0x10f421f878b18c2 0x1d6c3f185ed086e 0x9b447587970bae) (w 0xa242ed851b0a2e 0x31a252ec77f0f5e 0x58c15b89d318f6 0xb64170807b0612))) (q (q (w 0x1ed463a87b713d6 0x16cc1518aa298c3 0x1d6c63087a90646 0x1e5c2eb828903ae) (w 0x29743a389eb05ba 0x16541b9877f0f5e 0x1edc28b85190186 0x1e8437e876d18ea)) (q (w 0x16a2191c7b50c2e 0x32c11a81150172 0x2e618482bf0c42 0x1c431080cb18f9) (w 0xb8416c8c690172 0x1ebc25c8a690bb6 0x197c63440b98f6e 0x13b40338545164a)))))) (q (q (q (q (q (w 0x12e453480b9060e 0x1a7a05cc7b70f5e 0x9c412285a90196 0x9a42fd86a111d2) (w 0x123c21b843d0a5e 0x2e41ba87e30bda 0x176c3b6826d11d6 0x1ebc25c8a690352)) (q (w 0x18ac35240b98f6e 0x1ddc3f180cb086e 0x1334440816b0d4b 0x2a4c57982e105f2) (w 0x12e42ed82310b52 0x1ddc06886a48dfb 0x1bf44a4818b0f92 0x176c11885a915e6))) (q (q (w 0x1ebc3db80b90972 0x13340b684c88173 0x1ea405c875a82db 0x1e8463a850b0a1a) (w 0x315c3ad40b98c2e 0x1bf60658bd88d4b 0x90c122843702c2 0xdf41ba82e10fc6)) (q (w 0x137c1598309060a 0x2a8c11785b30d4a 0x75c47587970bae 0x1d1c03d851b0a2e) (w 0x75e14484e30eb6 0xad415e88330791 0x1edc15181d68a2f 0x1ed430b87a118ea)))) (q (q (q (w 0x3ac07384e083af 0x6d412c815d02c2 0x8c4610818504f6 0x144425f81d70eda) (w 0x1ec63a87b709c6 0x1d6c3da80b90e8e 0x1446119824283af 0x1a6c17446a5937a)) (q (w 0xadc22e8a45008e 0x293c4f589ed022e 0x1a941c3814513f6 0x58c0dc89b113de) (w 0x75c3d785070f52 0x31d43db85db0eb6 0x1d1c03d86170f42 0x2e63da83230172))) (q (q (w 0x17ea0ebc23704a9 0x842191c45f0a8a 0x27da05cc7170172 0x1a5416242118052) (w 0xaec40e46a58c56 0x102c256477f81aa 0x27bc5e547b588ea 0x2a4e22687b494bb)) (q (w 0xaec51ac4391469 0xebc23083ea9547 0x1b3262bc2dd15e7 0x8d44b74c618c4a) (w 0x31d65f487e298d3 0x20324dfc9bf0719 0x20361dc823d01f6 0x31ee0c382e71291))))) (q (q (q (q (w 0xdf4184832f0939 0x320e326814898ff 0x6ac4e94c858cda 0x14ec4a081ab91ca) (w 0x18a45df875a990f 0x310a645c4391913 0x322c2f74c438b96 0x15042a185db0e2e)) (q (w 0x15bc2f64c8d8172 0x324603d8114991f 0x17aa649c35313d5 0x27aa64ac5270882) (w 0x10545f44c9785ba 0x275a64dc7e31933 0x32342fd49d7830a 0x149c05c85290bb6))) (q (q (w 0x323605c85db0bda 0x150c3f184151911 0x2e42bf857d0a52 0x322a644cc8d0e2e) (w 0x1ffc29487e3140e 0x17b438b80b90ade 0x15f2503c5db1912 0x281a644c34f0a82)) (q (w 0x176c6468c89192a 0x310c3d44a078172 0x2e438b85210ade 0x176c2fd85ed1917) (w 0x326a646c78b0e8e 0x281c6468c890a4e 0x2fa264ac0b90e8e 0x15fc20a8c9b8656)))) (q (q (q (w 0x32346448c950bd6 0x1d1c05c85db140e 0x16a41f289ea940f 0x9c42328c970d62) (w 0x1a7433d86290d72 0x84c10687e3082a 0x1ffc29085270aea 0x176c50385710bf6)) (q (w 0x324c05c87470e2e 0x176c2b885750bf6 0x1d1c50387170172 0x322603d8308940f) (w 0x6da503ca0718b9 0x60c3104c8d83d2 0x15c46454c938cd2 0x32562ed80b90bf6))) (q (q (w 0x1e2c05c8c8b1349 0x24f42044c8b9532 0x9ec3b685d7020a 0x15c42ba86290ffe) (w 0x1e5c1da8c8b041a 0x115422c845f08ba 0x149c54c878b192a 0x17b405c87170a52)) (q (w 0x24f63a38a070bb6 0x306a503c0ef0f79 0x185461c4c1b852e 0x32562e78c0e9917) (w 0x9e40c28c330f5d 0x1db40778b2f1622 0x185461c888f0f2e 0x1c5c3a385190a3a))))))) (q (q (q (q (q (q (w 0x1eba64bc93d0f6e 0x1e8264ec25b030a 0x18543054c97992e 0x1edc28c8279193f) (w 0x1e8464b8455127a 0x177420a85ea9943 0x17340778c9c9947 0x18143cb8c9d8eda)) (q (w 0x328430a8c39111e 0x24f43db85190a3a 0x1d1c38b8c9708aa 0x42c3ef488f8f42) (w 0x30d43cb4c398f7a 0x10f45148c39192f 0x91a61cc5190a3a 0x6e408781110fba))) (q (q (w 0x1ea41c28c429943 0x1e2c3ad8ca102c6 0x223c13c8c439872 0x2e43a3893d0f6e) (w 0x10dc4b44ca18e2e 0x1a2465084990936 0x223c49e824b03a2 0x2e6c3d74ca18172)) (q (w 0x2c4416a817b030a 0x146c39880ef07e2 0x3294650876c994b 0x1d1c38b893d0f6e) (w 0x146428e8279192e 0x310a650c93d0f6e 0x3284597876d0516 0x1d1c49e87b7111e)))) (q (q (q (w 0x18aa621c7170172 0x246a650c0e901da 0x310e44780b91886 0x30da4bfc28b12fd) (w 0x329e3cb8c378522 0x310e49e87b71886 0x15fc0f881df0cd9 0x169411b896909de)) (q (w 0x2e2c12c86270c56 0x61403780650366 0x1ebc22b80ef1846 0x17442e687970eda) (w 0x147413c860f0b9e 0x1c5c49e87b70a32 0x115405c888f0e8e 0x174464e4ca99886))) (q (q (w 0x146428e82910c1e 0xa443074c9d88aa 0x3274655c7970b9e 0x147462184551952) (w 0x1c5c49e87b70a32 0xb941f84c438e8e 0x58408580cb0c42 0x126c3ad8243048a)) (q (w 0x149c2ba84370622 0x9d413885ed0bde 0x1a0434186890cca 0x24f43db8ca503a2) (w 0x84c106888f0e2e 0x325c05c87471886 0x1edc28c851d04f2 0x103c1ed41d1927a))))) (q (q (q (q (w 0x1ea412285cb0192 0x223c24680b90a42 0x167c1d385ed0866 0x1e2c1f183ed0fba) (w 0x2cbc3b6828b1872 0x1c5c24b893d0f6e 0x1d820e8c88f03a2 0x8340e880ed0216)) (q (w 0x1c5c621875b0426 0x31ca0e8c0b90e8e 0x15d424a85eb0bbe 0x223c0e8838306f6) (w 0x1d1c6218213041a 0x177c2f641d18172 0x15d4172c62904eb 0x126c5e2843706f6))) (q (q (w 0x83444781d10932 0x2e43a38c430426 0x74649e87b7194e 0x8dc2f7843f0c51) (w 0x3bc0c282590b42 0x17442e6876d0f5e 0x115c64e82790c1e 0x1edc28c851d08b6)) (q (w 0x74422a8cab08aa 0x223c621820d0426 0x14743a3893d0f6e 0x74605c87170a32) (w 0x306a1bdc5430cd1 0x1d1e2e885190a3a 0x2ed4130805b05e5 0x1eda18fc31f0336)))) (q (q (q (w 0x1ebc490888f8e8e 0x1e840e8826d063e 0x1ea249ec3e30172 0x1974284867b1712) (w 0x2aa43d7814d074a 0x6a405c851911aa 0x2aa62cf817b03a2 0x1edc5cd87cf0f5d)) (q (w 0x12416a83af1552 0xfc41f6817b03d2 0x1db4554c0ef1622 0x146c3988279127a) (w 0x9a46034c1b8e2e 0x1db249ecc1b127a 0x1c5c60d893d165e 0x2f4447d87a8927b))) (q (q (w 0x235460dc7af180f 0x176c05c81d10a32 0x175c13c8c0f0f6e 0x303e49e87970f42) (w 0x303c3d08269111d 0x10e42948b20911f 0x176c3f185ed0882 0x172c01c4c0f8172)) (q (w 0x1f8c47d84330f52 0x2edc56e868b0bb6 0x303c3c583b50816 0x15042e984750172) (w 0x176c46a85fb0f5e 0x2e449e87970f42 0x32543db888f0eda 0x24f43cb87a104f2)))))) (q (q (q (q (q (w 0x12e415d899c8d17 0x2ede64587b6911f 0x24f43cb87a104d2 0xe14594468b8d16) (w 0x7445da82d507e2 0x24f605c868b0e2e 0x3945dac17b174d 0x14ec2ce87fb09de)) (q (w 0x74449e87af11aa 0x7742bb4c0f8172 0x174c6034c398afa 0x248460787af0f2e) (w 0x2e40e885190bb6 0x303e62f87ae980f 0x9b438b8797063e 0x74434580b904f2))) (q (q (w 0x1edc2e8860f090e 0x146428e8279180e 0x1e5c49e8c0e863f 0x25fc05c868b0e2e) (w 0xc7c13487b70ba2 0x2cba18fc5190a3a 0x1c5c28d87311552 0x2c82398c31f0eda)) (q (w 0x10dc21f893d90b2 0x17ec2a08385092e 0x1db405c868b0bb6 0x30d43db431f863e) (w 0x146428e8279063e 0x1eda18fc7310f2e 0x1e5c18f8269186e 0xb7c310431f8e62)))) (q (q (q (w 0x1cc60768a668d17 0x12724bfc2df060d 0x1040dd4a678876 0x2152554c0ef0086) (w 0x199432e4c078866 0xa4430a82a8981f 0xc7c06184610f6e 0x30de2938be8986b)) (q (w 0x17b4015852902dd 0xc4432c824911f6 0xc7c0d485db08c6 0x35463881d10172) (w 0x17b43f1852717d2 0x1d1c3db85db08c6 0xc7c0e8826d186a 0x2e438b87970f42))) (q (q (w 0xcac2bb47478eb6 0x24f461ac5270bd6 0x176c23184610bf2 0x1c5c5ff80b9063e) (w 0x24f464f87b6927b 0x1d1c3b68bff04f2 0x1e8418f84550a32 0x1d1e3ad87170f2e)) (q (w 0x24f61a783530601 0x175c13c81051619 0x306a586c1d104da 0x146406a8b0d15d6) (w 0x176c3ad81d10e2e 0x2c363a385d70172 0x53260dc1051179 0x1f2438b4c0f981e))))) (q (q (q (q (w 0x10cc0648b609887 0x23ec2f782450f52 0x310c3b647a98172 0x306a586c75b161a) (w 0xc7c22a8b618bae 0x1ea260dc78b0f42 0xed460d876d0462 0x176c586878b0816)) (q (w 0x2edc3ad87470f42 0xaa23a3c7a10e8e 0x30d4590876d04da 0x117c2fc861910b2) (w 0x30c2f985db08b2 0x2e418f81d10ada 0x2cc23c5c279091a 0x62c22d87770196))) (q (q (w 0x1e5c077823104b2 0x1ebc2e8876d0b9e 0x115413c860f0b9a 0x1edc28c851d063e) (w 0x1d1c38b875b0f16 0x199421f8b368f43 0x177c14186810cf6 0x115c12c81e90f42)) (q (w 0x1e5c11880ef08b6 0x183c2e885cf0eda 0x147413c878b0f6e 0x1d1c18f84550a32) (w 0x247a3c5c75b0e2e 0x211c12b817b10ae 0xe141cf876d0462 0x18643cb87af0ba6)))) (q (q (q (w 0x14642f9845d15d6 0x7442b680c30a36 0x1d6c3c5848d063e 0x2e638b87470172) (w 0x30e28c851d1151 0x30c3b68bff1955 0x1d6c3c580b90f6e 0x115438b85190a3a)) (q (w 0x18340a140b9863e 0x7461d48b8c8187 0x1f5218fc3891755 0x38445845198bc6) (w 0x14760bd84f28a37 0x165a38bc44d07b1 0xaec39d47478736 0x1db62ce84ee8eb7))) (q (q (w 0xc1a3c5c53b11aa 0x16ac282479780f2 0x1ea622a8c4a8f43 0x12723d7c4371655) (w 0x15f23dbc43f06fa 0x3cc31047d583e2 0x22c60c5890a90af 0x242e0f481f109dd)) (q (w 0x247e5d980070c7d 0x2142586c43d0bdd 0x1ba60b182bb0dd2 0x1fba428c2bd0799) (w 0x35c31047ef8576 0x19407681149657 0x2ede02481b69767 0x306e1ac834f0af9)))))))) (q (q (q (q (q (q (q (w 0xfac06cc04701b1 0x6e2621c3a90f7a 0xb9c1f74c738056 0xf1a645cca10c56) (w 0x16a24f1c2c113c6 0xd543fb4c958832 0x32761d48c76992f 0x2eda5b6c47b16d9)) (q (w 0x328431583ef00ca 0x329621c8a2a976f 0x13fc3158aa30621 0x3340698353131a) (w 0x63e138818e89ff 0x6d40dc81e30321 0x44c6508a12994f 0xea41e4849108b6))) (q (q (w 0x32ae02481b49953 0x32b6076806507de 0xfbc32e810d194d 0xea465684ff0c3e) (w 0x17b2657c0cd01a6 0x152c50e818f13e6 0x5244d882150cda 0x27aa0c7c15f0bb6)) (q (w 0x45a658c353069e 0x2edc36b81b1031e 0x19ec34e864f1942 0xea423084630622) (w 0x63e65780cd01a6 0x63c1e384c7109d 0x63e4e48caf0752 0x19945de86810505)))) (q (q (q (w 0x6dc0af81e513c6 0x32b412d85a5046e 0x13fc0c18b3b00ca 0x1ef41d48abd193a) (w 0x7340c8415f81de 0x329c5c78171036e 0x329a4f1c2dd09ff 0xd3c1884caf8cc6)) (q (w 0x32ce1f48ca113d6 0x2edc3158b8f1959 0x195c27f4bb78cb2 0x32d630f86270cba) (w 0x183a65bc2b50621 0x2e3c0db4cb9829e 0x32dc1e34b8f836a 0xfbc17d8114996f))) (q (q (w 0x124401181189977 0xea41e583c91952 0xea465d83ca9953 0xc4416f862a9977) (w 0x32fe00c86e2997b 0xcbc21c82d71555 0xea41f583c90796 0x330e16b83109983)) (q (w 0x21941e34cc58872 0xea425f89c9198a 0x2eb42e08b0090cb 0x1fdc3af86150ba2) (w 0x2e3c27f817b09d6 0x4343a6875510ca 0x197432b8cc101aa 0x394650861f0c4e))))) (q (q (q (q (w 0x1ef407680e901de 0xf2a432c3a907d6 0x2194660c0d3057a 0x32cc65d48658752) (w 0xf241e5832f1576 0x2632659c8650752 0x32845518311069e 0x1aec0c78466998f)) (q (w 0x2a8c188867d1916 0x272466383ef06a6 0x35406683a902be 0x11541e08b7682bf) (w 0x744188418f8eaa 0x1aee23084630bb6 0x2bc40078015197d 0x1034259818f066e))) (q (q (w 0x104c230875f0c2a 0x1d5422a83e30782 0x32c4188418f8172 0x32c418584669963) (w 0x1d7c14886c1031e 0x3340af8bb70d76 0x21941d48cb301aa 0x57c1d48cc082bf)) (q (w 0x63e1d48c0a82bf 0x3284188834d0935 0xfac0c780d30216 0x2232432c7bd0752) (w 0x260443282c18582 0xea43de818f0216 0x189c32e865713c6 0x63c069810d0c3e)))) (q (q (q (w 0x1ef407680e901de 0x330a0c7c3a907d6 0xac12448659942 0x10d421d8865111b) (w 0x63c06a83c90796 0x63e1d487bd07d6 0x12441e384c70be1 0x32840328cad022e)) (q (w 0xea45fb83110c42 0x334069845708b6 0xea4160818f1952 0x260619885f08583) (w 0x2edc1888a13078e 0x32a406980cd0582 0x63c22b845b0752 0x35465442c182be))) (q (q (w 0x57e0af818f0582 0xaf4197843910c9 0xf241e587bd07d6 0x57c1d4873701aa) (w 0x1a9c02a826a831f 0x2c943a281210baa 0xac443822f0b4a 0x3943318ca1003a)) (q (w 0xb06077873901da 0x1d2c4f1c61516ed 0x50c160831108c6 0xfa439c8289027e) (w 0x2aec65d80e501de 0xf043a0818f08aa 0xf2c197843307c6 0x57c39b80d50792)))))) (q (q (q (q (q (w 0x1a2413f418f8752 0xb061aa81f10622 0x3541e4843d031d 0x63e1d4815f0e6e) (w 0x13fa5dbc6590d59 0x19ac35086510cbe 0x16a41288b8e9953 0x194433184fe84a3)) (q (w 0x32a227fc4bb0d5a 0x2dc27f85a90832 0x106412844ff996a 0x189c18886ad0cae) (w 0xb7427f80f10c56 0xcbc1d482d705f6 0xfac3de82bd008e 0xac0da42518752))) (q (q (w 0xaf416b8bd88833 0xf2412883ca89ff 0x31ca128cc9d0752 0x24fc40f4c738046) (w 0x68c280481f8f16 0x27fe00f89fe927f 0x327600f80270371 0x15da654c65d194d)) (q (w 0x2002656c34d06aa 0x1ef41d483eb008e 0xfac01480d89963 0x63c1d487bd078e) (w 0x35c62940d984a2 0x17862f0831098a7 0x206a659c1dd0371 0x57427084ff04f6)))) (q (q (q (w 0x8c407887f902c6 0xcbc3de83eb008e 0x206e1d483c90796 0xad427f8bf116a9) (w 0x2d5606783a90576 0x206e3fc81611035 0x32d617d82dd194d 0x138265fc0d71001)) (q (w 0x33060b1823102ba 0x922661c18f0e0d 0x31f46584cc782c2 0xfac0238c53198e) (w 0x17a629c7bd0752 0x33041214cb18122 0x3c440d80d713e2 0x11c6618c530462))) (q (q (w 0x63c1d487bd07d6 0x6dc0f6857a9037 0x12f458c457b841a 0x26a629c5070aa2) (w 0xe3c1cd8395002a 0x332605c84b10286 0xf2c197843909fd 0xea41f580470792)) (q (w 0x1a743584ccb8f7a 0x333e16b82dd199b 0x31f46654cd18b52 0x17441354ccb84a2) (w 0x84c106866899a7 0x110421c86a099ab 0x2c40c78cbe99af 0xea41f580471996))))) (q (q (q (q (w 0x2c44004cbf8f7a 0xc4433181909997 0x330a66cc2d705ba 0x1ac464a4cbf997e) (w 0xf2c0b1832f09fe 0xea411887f90792 0x5843fc4cdb85ba 0x189c66d4cdd81ae)) (q (w 0x177465b4cdb99ba 0x8c45f885a919ae 0x18ac3ad82d70752 0x3cc66d8cdd0c42) (w 0x63c6214cb781e2 0xea41f58cb704a2 0x2bb2621ccbf0f7a 0x1d543af8aed8c2a))) (q (q (w 0x310c01483c70866 0x1ef41f58cb704a2 0xdcc1d48cbf1036 0x310c00f80290612) (w 0x1ef41f58cb704a2 0xf1a128c3a9197e 0x31f427f481b9666 0x10ec509814b0796)) (q (w 0x206c16b83a9086a 0xea43de83eb008e 0x10f4128443b84a2 0x94421d80d884a3) (w 0x94602a81a681b3 0x13fa21dc03f060d 0x32aa40dc2b505be 0xfc0da4a138086)))) (q (q (q (w 0x284e50983ef008a 0x5d2599c3310afd 0xc42019c4df0066 0x18aa4b4c9691666) (w 0x91c1618b1d046a 0x58c1e483cb0de2 0x310e1a98afa9667 0x91c59982c3046a)) (q (w 0xb0e0b183a90796 0xfba599c0f10175 0x306c2984c7d81e2 0x8d427f8afa9957) (w 0xf2422082450752 0x13fe1d483cb1576 0x6dc106820b0719 0x1a4355817f060e))) (q (q (w 0x1aae33d862905be 0xd4c1a7843b07dd 0x57411986ab0877 0x10f427f82451426) (w 0xea455d83c90882 0x32d41f744ff998e 0x284c30f865d1002 0x33c06b83a90482)) (q (w 0x18846218cd68d57 0x33c06b83a91426 0x90435583c715f7 0x16a2355c4ff0752) (w 0xfbc40d8bf1083e 0xea406780d71002 0x12f42a88c12883f 0xa2c30448018b9a))))))) (q (q (q (q (q (q (w 0x1aac20f4bf18ba2 0x10ec5c3441f89fe 0x1f8c65289810752 0x36427f83c5083e) (w 0x21b4298443b831e 0x1a7416f80690da2 0x116c22b85f10662 0x107c509815d0876)) (q (w 0x63c06c84ff078a 0x3d41f7441f8752 0x1c188863f06a6 0x33c06b83a90296) (w 0xb7c034830481eb 0x105422080f50877 0x63c27f841f078e 0x217220fc3a901b2))) (q (q (w 0x58c50982c315f6 0x3640c783a9083e 0x107e0c284f28587 0x18841e2893d19ad) (w 0x8c459d8777019e 0xc4227fccdd0752 0x32ac2f8463f9302 0x8c4121815d0362)) (q (w 0xd4c1a783070616 0x13fc1e38ca50c7e 0x3643bb814b0da6 0xb0c1d482311676) (w 0x366161823110d2 0x6c62fa853b12e5 0x1d643bc8539083d 0x141c26b42c38c16)))) (q (q (q (w 0x17d6078897689ff 0x1d7c3ac88010eb9 0x147c4cf463f8eae 0x16944ec860a8d57) (w 0x61420f84f10a72 0x13fe25e84fe92e7 0x7623e0c0b90f81 0x2e420341d98172)) (q (w 0x1b9605c86e4880f 0x217a42dc0b910b5 0x2e441b485f8172 0x226e05c889a906f) (w 0x7da477c0b911dd 0x2e449c41f78172 0x3e05c800e9273 0x524b0c0b912c1))) (q (q (w 0x2e400c40158172 0x25de05c8a408033 0x28fa4adc0b912b5 0x2e447849818172) (w 0x253e05c894e91e3 0x2a92479c0b911e5 0x2e4558499f8172 0x290605c8b14947f)) (q (w 0x802552c0b91781 0x2e451e42018172 0x2ac605c8bfa947b 0xc0205cc0b910d5) (w 0xb7420f432b8656 0x93612685a890d7 0x1cd439988010e5d 0x15fa57dc1550e5a))))) (q (q (q (q (w 0x2c562bb854f041a 0x3cc5e0c2df07dd 0x304e2208b8697f7 0x1c1a4d4c5df1351) (w 0x3660d480d902be 0x9820afc00f0dc5 0xea442e4c438202 0x7b40f487fe9957)) (q (w 0x32de2f4897a996b 0x2e1a4bdc97b109d 0x16842f64cbf9642 0x3c00c86ca998f) (w 0x3640c7870499b7 0xe7e113839e831f 0xaa266fc50b163d 0x1fcc30a8ce19482))) (q (q (w 0x2442671c7030e22 0x28fc2e08ce582aa 0x9b42e8861511c2 0x1f7c06a874d0eaa) (w 0x63c06c828119c6 0x1d7c553871a99c7 0x170467281d8954f 0x185415486090436)) (q (w 0x1d5413685d10516 0x2cea672c0d50e9a 0x1f041544b3b8462 0x44440d830699cf) (w 0x15640ec4ce9819a 0x33ae14886130c16 0x7842ef83311609 0x33b60ec85ef0be2)))) (q (q (q (w 0x1c0c57e8ceb0e32 0x124c6744cef8752 0x1c84675875d10aa 0x115c67780d515fa) (w 0x2bf622a83a908b6 0x8c459d8b3717d5 0x2a9c38380d919c6 0x115438380cf0752)) (q (w 0x32ac1d48aa715fa 0x57e00a815e9957 0x11546754ce38032 0x33b2677c72119d3) (w 0xd4c677875d194a 0x35439083c7157a 0x115457e8cab19ca 0x1f7c1d48aa7031e))) (q (q (w 0x2bf60318306954f 0x192c334820f028d 0x32ae104857c841f 0x339600780190d4d) (w 0x2afa676c7c119c1 0x3543844cf18532 0x273c5924cf38e9a 0x33de2d0824299eb)) (q (w 0x53267cc4c717d5 0x3543aa4cfb89d2 0x33dc2f74cfd8e22 0x2b0614c8ac099ff) (w 0x340638c80d50eb9 0x2e562e682991729 0x2af2681c5390c15 0x22c66d4d058752)))))) (q (q (q (q (q (w 0x13cc3cf4cdb8d96 0xd64131817b0336 0x17445c3829706a6 0x1fc607287f09a0f) (w 0x304e20a843d1825 0x34166828353154e 0x18546764d098e0e 0x342e04980a499db)) (q (w 0x33b2686c43d154d 0x36439b8d0f84da 0x1d54684874d0e42 0x2c2c6834d099a1a) (w 0x34143b3841504da 0x1104684871119fa 0x2a9c21e80d90e82 0x34260778cba9a0f))) (q (q (w 0xcbc360814b0795 0x52e20a8b8708ce 0x11541f183c113c5 0x119e6838aa70866) (w 0x131c0ef865102dd 0x168401585ed0c36 0x3a463882450492 0x1b0606c80d501da)) (q (w 0x278e3818d0f0e11 0x341e3918ced0e71 0xc2418080430295 0x2e1c1a78a7f127a) (w 0xd4c1f78441082a 0x33ec2d4414b970e 0x33ee14981d894ff 0x1eca592c4b91649)))) (q (q (q (w 0x9840bd819b09e6 0xd641f7828101ca 0x2a9c1d48c1306a6 0x119c3a5877104da) (w 0x2c9c3d94c1381b2 0x1d7c59d814a9a1b 0x10f422084150752 0x119c6098d05154e)) (q (w 0x119e136874c8297 0x2c92553ca070e0d 0x2cd41e34b258cba 0x2cd60a5843d0752) (w 0x17a609c5590b2d 0x1bb202fc195012e 0x341c3b341958122 0x341e4f187109a0b))) (q (q (w 0x34143aa87211a1d 0x63c2338b3501b2 0x802553c14b154e 0x3a440d42018242) (w 0x108e2ee84229a0b 0xaec3cf8b270f39 0xf2c1f582d505ba 0x1c4467e8a070ece)) (q (w 0x3643a0814b0752 0x3544f14d0f966a 0x10e46828d0693c7 0x1ef41e583c9166a) (w 0x63c4f183a90296 0xea41f58aa71a1e 0x2b040ec49e38296 0x1ef430a80e508f6))))) (q (q (q (q (w 0x52c4f18a070e06 0x5467249e39a1e 0x64c39a81d8954f 0x1ef40728b35974e) (w 0x52c38d8a070ee2 0x52e4f180d90e96 0x5324f1c53f0af9 0x2e2c2fa8a0783d2)) (q (w 0x32841a6831099cb 0x34c24d897d178a 0x1ef4383845d0216 0xea40a5884508ba) (w 0x1ef468287069a0f 0x10d41e5884508ba 0x52c1d48d070792 0x3416078881a886b))) (q (q (w 0x1aea683c19b162d 0x2fec3154d0f9942 0x98a688c0cd01a6 0x2f043154d138b8a) (w 0xea406680d31a1e 0x2f060a587070d76 0x1d5c16e85090eb1 0xfbc371852117ce)) (q (w 0x185c07280fb0eba 0x86c0c9885b174e 0x1c842ed81d90bda 0x2f04684874d0476) (w 0x330c1d487550e0e 0x342221ac14b086a 0x119c35d87071a22 0x52c66183a9086a)))) (q (q (q (w 0x17dc13e8a7e886b 0x1ac2233c25704b2 0x9c465b85a909ca 0x1aee2ed85fb04ea) (w 0xea41f582c10bf5 0xd5434e86bb1a0a 0x10e41e583eb0bf6 0x9a43ef87bd0882)) (q (w 0xb060a583a90bb6 0x1f8a3efc0610381 0x32840e883eb198a 0x34c1d485db0f7a) (w 0x52c21a82c10e0e 0xf2c00f83048583 0xaf45fe4435857a 0x334069862a94ff))) (q (q (w 0x2f9e2a185fc9783 0xb7c1f7803f0609 0x176c21c8cd097fb 0x23045e84cb78752) (w 0x3d25e8c5d5164e 0x2ff41e580d50882 0x52c23082c10752 0x90a07ac3a9078e)) (q (w 0x185c4794bfd83be 0x206c11a8cb691e7 0x251c0ec481b8576 0xfbc0728d0f0e06) (w 0x118422a82bd1036 0x251e1d485db03a2 0x3d265bc5430af1 0x1f8c0a582c1128e)))))))))) (w 0x32ea07ac26d0296 0x3d43848cf30d82 0x7ac18f0582 0x0))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,220453289377796),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,657604719426961424),(25,73753182891143743201935501),(28,9003002018649834406021),(39,9076843046387410083975),(47,7305698876042572267655),(58,184665178586120209),(92,15503532199),(97,8191282214715092287632),(108,5839167529),(122,52232641486902),(155,1004423673317326988),(165,8456429653),(166,10847144907794660253702),(167,131399223705680),(168,218259904036963),(175,981897982155833396),(182,88255311515560969450618884),(183,10773348923201055662084),(184,10773348927599370608644),(186,11275640964),(187,15302197413),(188,15302172804),(198,17531416839961858464342022),(200,10847144912193109417990),(202,78624141508624),(210,819750800968704134),(211,1035923583082487942),(213,4058770141607484596265),(216,1000293939306824141793743487026),(221,3210048751038498021398),(232,67076048461901),(233,220455974060076),(235,34088820334630),(236,1425570),(245,30239925592079),(247,3318039),(250,1153025970560950439),(251,12819243173),(252,1144046262788145329),(256,122056663548051),(263,119687825367244666030006296),(264,3099363781346339233798),(285,12282306695),(287,12215279762),(294,4501446951832817950759),(296,1035923583082487951),(304,855785096552431766),(308,8523595838),(314,884795),(320,12818825270),(322,45633893752854),(323,9445863504498040168623),(334,391851654179504153),(338,9003074085041039229096),(341,887298196832829572),(342,896305396087570564),(343,950348591616016516),(344,124804368744580),(352,5839167540),(353,5192928277476289010412361116713001),(359,116561924366468),(360,125358017388676),(361,125358554259588),(370,3984902086773780627500),(377,117661570228358),(378,126457663250566),(379,126458200121478),(392,224306412503116),(394,923326993851793540),(396,4685909891719534927897),(397,932334193106534532),(399,62125561405457),(400,986377388634980484),(401,572024229798355023),(402,119860593524899),(405,51132458647620),(415,9003056068993060806820),(427,38387453479846891496267846),(429,224854020571180),(430,69826572378191),(445,14610393325660497461292),(453,549493036447842323),(463,140753663090857),(465,131956429430928),(466,1071984270166769830),(473,14351972260597132320786),(478,69823657410009289765077124),(479,1126021967399051411),(481,1751951388109856789),(492,990910679573102740),(496,34088551882774),(510,14966907031),(512,999917878962077846),(515,1564834),(524,310770916827136005),(525,3542193743102302847003),(527,495452588557656105),(529,423388948615282714),(538,46734747680773),(541,47833319546887),(563,48851704946348715154568486831868002310),(581,76775054650753708889129102),(605,213861857525859),(621,1062977070777794724),(624,21103522817663573781386730943262277636),(639,9003096605238333579460),(641,6778658893),(648,3959857188),(651,3394583758416468148230),(652,572019281995743291),(653,1031445275444158597),(654,91816603738182),(657,34156176249234388490338350),(658,126457663250575),(666,16108069068),(667,15906668748),(683,9445881516150320914622),(690,1144046262788341934),(691,1080995317645164718),(692,1144046262788145326),(693,1144045712428351662),(701,4169450593401734242312),(711,14647264289761727758386),(752,1837538475210555468),(755,17047707866),(762,47832917008403),(773,1153061708313116862),(774,113260906021007),(781,213856219611140),(782,122058542596243),(783,216055242866692),(784,218254266122244),(785,414377898519330836),(786,213858904293420),(787,222652312633348),(788,3320765255823988736044),(789,224851335888900),(790,508962289740324932),(793,3252501),(795,3318037),(796,3186967),(798,3252503),(799,6124886547604116897844),(800,7932928714643804070023),(806,3318049),(807,3350817),(809,3219749),(810,3252517),(812,3350821),(813,3186983),(815,3252519),(817,3350823),(818,216057927548972),(819,14646976032994075500562),(820,217707194990636),(821,213861052039244),(822,222105241501740),(823,9408695262688423854230),(828,3350833),(829,216060075294796),(830,220458121805900),(831,3187007),(836,3350847),(837,1787976885586771972),(839,3219781),(840,3252549),(841,3318085),(843,3187015),(845,3252551),(846,222657145061452),(847,14647120165776485146642),(848,217709342736460),(849,14757800630218742456338),(850,30226244885681618611650564),(851,756685010740740136),(853,9003042556542897201189),(854,224307217989731),(855,216060880781411),(856,222108194734179),(857,3187055),(859,3318109),(861,8194407945058441562540216217493563),(862,3318111),(863,1026900988382969956),(865,954843394345042004),(866,1143994578694602878),(867,1080944183911415920),(868,963850593599782998),(869,819735405523927094),(874,1035908187637710950),(877,80273342496792),(880,1008886589873487968),(881,80273342496820),(882,1040435979876753558),(884,454910295165706260),(888,486444288650321940),(894,222852783928994738480156295172),(901,9003042556542897651821),(907,1013428677709955220),(911,4990047236500344315675665480597638),(914,8449581680389629706388),(920,47830903496711),(925,55529901039657),(931,77380144857966263972266129),(935,1955562061586669551620),(941,55531041890345),(944,1955562061588078952454),(950,67627347927078),(953,8560329705973257527462),(954,9261364524271848161428),(955,3691421716),(956,126449676247092),(957,1787980734951243780),(958,1080990362929848372),(959,55531041890329),(960,1148541614467514530),(965,572019281996005414),(971,43985163067409),(976,9039976579837755703462),(980,1004359347591372841),(983,29319882584885822614781996),(986,1013430876867567824),(987,6510190624),(989,56631157776466),(990,51682885672982),(991,59379802611780),(992,17114325154),(993,69825297276990),(994,1148541614803321040),(995,46732801359897),(996,46732935602201),(997,9408812373322977894598),(998,463909248217432086),(999,56631157776406),(1000,1071984270166614182),(1001,391843406298685460),(1002,508950742586228783),(1003,1153061708313116883),(1004,67624126308374),(1005,123710025072692),(1006,51682885394454),(1007,6789194545579406163977),(1008,9408839395470833500310),(1009,1040476),(1010,60480052568134),(1011,192970331111500),(1012,140202833838296),(1013,1153061709118619870),(1014,1148519072331514006),(1015,55531042136100),(1016,1148519072331612183),(1017,101708449775640),(1018,7932955736791659724950),(1019,8523726942),(1020,30240126828564),(1021,572017632124526614),(1022,8560320698775009263749),(1023,8523726910),(1024,1148550411634647206),(1025,3172948079714691497988),(1026,30240126607365),(1027,140202833264782),(1028,55529901023268),(1029,122602056712224),(1030,14295687315),(1031,7010591510958125162646),(1032,125351909761048),(1033,1107986675685277846),(1034,9076770979995400429718),(1035,56631627382820),(1036,1044936279962443912),(1037,2576096303715110282218168576942133),(1038,46733808017428),(1039,55617339886213690410459230),(1040,122060488753294),(1041,1144045712428294318),(1042,572019281996062790),(1043,968375085894385718),(1044,7584129116),(1045,5570469908),(1046,33854018585810625662386222),(1047,13221101638),(1048,423386199232012307),(1049,3136320334185749331972),(1050,31131979875570177766735876),(1051,73753330478608783041462468),(1052,9002970490152766119957),(1053,1941626),(1054,5172623582532897940802930366758982),(1055,3691421732),(1056,178676679950412),(1057,7584129060),(1058,572010484829143110),(1059,34088551882790),(1060,936861432166858888),(1061,454892702644117542),(1062,51682885673030),(1063,8523710556),(1064,50583239294981),(1065,1080989267109191734),(1066,62128917282848),(1067,14647106637931078631428),(1068,8188207149),(1069,140749837828258),(1070,55531511914578),(1071,9445818464106941546672),(1072,184665178586136593),(1073,38487470710809),(1074,27204041017110587913723908),(1075,67076383940677),(1076,55528894382121),(1077,495452589698506793),(1078,62128917102600),(1079,508960088904769561),(1080,382836208453320729),(1081,1080956276055875624),(1082,9003056068993059692581),(1083,62128917102660),(1084,463901001477644326),(1085,59379802611732),(1086,7248584772),(1087,753747),(1088,6510256196),(1089,1126021967399051474),(1090,140202498285778),(1091,382835108740366361),(1092,92368640614409),(1093,69825297104947),(1094,37936708091909),(1095,62129320009813),(1096,4827785482278566801817606686490711),(1097,16845750434),(1098,1148553160883396798),(1099,7895855029175781105673),(1100,247715573369208839),(1101,1013422079700615318),(1102,105007051751446),(1103,30240126844950),(1104,9002984002601855197205),(1105,45633423851542),(1106,604181237950323938583386914886),(1107,67077793423452),(1108,1148555359906676919),(1109,238708374114467845),(1110,454892702174330888),(1111,753715),(1112,56630687752199),(1113,122058542530583),(1114,73752592523266994364391474),(1115,454892702174330905),(1116,9371909852130196578344),(1117,75566940623001156706558099),(1118,9076811516241478590614),(1119,4649007398023202455628),(1120,1144046262788087982),(1121,990910679572062229),(1122,9002984003701568995476),(1123,62129185398825),(1124,9445818464106941358256),(1125,26391030841369),(1126,60480052420678),(1127,495452589698629654),(1128,62127104794641),(1129,936845491261546632),(1130,572024230469492830),(1131,140203773452450),(1132,77380107968956424661565584),(1133,74357239914028594649227462),(1134,9076811514592278274246),(1135,1148555359034204343),(1136,9445881521099733999806),(1137,9003074083391569952837),(1138,60480052568102),(1139,62128917086216),(1140,38387490413869084560539692),(1141,6789226047682825166935),(1142,8781695141208258961583),(1143,1153022671958966434),(1144,16174686370),(1145,1085491217603944610),(1146,67627347927110),(1147,1153045214162247888),(1148,9445818456959042117839),(1149,8188207205),(1150,9076838540034976899143),(1151,12818833502),(1152,972894630654935133),(1153,62126970511368),(1154,8781690611216795689105),(1155,56631627538470),(1156,131398552535110),(1157,56631426015279),(1158,1810559),(1159,9002984002601855647871),(1160,1148519072331612326),(1161,56631157776422),(1162,8855473099851636269140),(1163,1080981565830127687),(1164,56630687973398),(1165,62128917299232),(1166,13355319304),(1167,212944427136656475319624056836),(1168,69826572509278),(1169,609139043659283615057878253734),(1170,77380661366797577248817318),(1171,13221101576),(1172,9408911461862038323366),(1173,8892371100950437871782),(1174,43985028849681),(1175,62129655119889),(1176,8523224525002509566087),(1177,60480052453414),(1178,999903582626168977),(1179,936845489248206983),(1180,140200551833762),(1181,9445818464105330507885),(1182,6375989316),(1183,74357498236005667501957255),(1184,572019282331623472),(1185,9408965512753543889007),(1186,999903582626308246),(1188,56631627399206),(1189,1080943078694789144),(1190,8781650092566125265041),(1191,1148550411634221218),(1192,8855473062466562695209),(1193,508960090381459488),(1194,9076870068535266418886),(1195,77380661402831873436532898),(1196,77380661402821421431185430),(1197,1148553161084747938),(1198,8254824468),(1199,6174449684),(1200,11879596177),(1201,1787959290313760772),(1202,22542136057876),(1203,69825498669118),(1204,123314603001751481291939888),(1205,508967237811044429),(1206,495452590638030889),(1207,3173083187703512612868),(1208,9445881521099733065823),(1209,77380661294669605875671081),(1210,819750800968704151),(1211,604183655986736918782690312340),(1212,34088551653395),(1213,38387896233232606830305330),(1214,572010485097603104),(1215,47834124582919),(1216,1026940575633998021),(1217,999903580948406407),(1218,463924642386993193),(1219,26391030824985),(1220,936845489248206981),(1221,69822679752751),(1222,454910296977645593),(1223,247725470047715335),(1224,1144034165945630846),(1225,130299712094288),(1226,999917327528108167),(1227,8265141262350884061334),(1228,22542136057878),(1229,572019282331623504),(1230,62129185767492),(1231,140749837713553),(1232,8523751525),(1233,1026937271796768852),(1234,62129789739056),(1235,62128917225504),(1236,53881573171255),(1237,753723),(1238,9408965508355497582782),(1239,508963389318750249),(1240,69827176046639),(1241,9445818447610508075117),(1242,633898146602546530435076145214),(1243,81915763957768),(1244,59380406648917),(1245,972895731106496695),(1246,4132331908230449299472),(1247,33853465129440271045066768),(1248,3099287203109908037636),(1249,167681563672652),(1250,30239858483222),(1251,247725470584791078),(1252,6778691661),(1253,5704917069),(1254,9408839395470833008723),(1255,56631425687559),(1256,56631627227183),(1257,59380540940324),(1258,56631426277455),(1259,463901000940683289),(1260,105007051849766),(1261,77380661380308928101482672),(1262,59380540940356),(1263,96114288681857373186736174),(1264,968378385771675814),(1265,508963388110798895),(1266,9445881516150925017278),(1267,56631627014151),(1268,9003002018100078477460),(1269,43985163067417),(1270,572024229395554336),(1271,6778396717),(1272,69825297080375),(1273,4021845122763840700453),(1274,53331616120840),(1275,3099287204209620992004),(1276,108312969494662),(1277,53330877554705),(1278,74357461157846294518423702),(1279,22542538678277),(1280,1837521980321570894),(1281,1026940575633997924),(1282,6174416941),(1283,10847144917140509089798),(1284,9003002018100078084165),(1285,27808430148951558582222852),(1286,53332622827552),(1287,972895727079120967),(1288,9408965512754819219646),(1289,391858250309730311),(1290,14610325770565971460142),(1291,572024229395554366),(1292,1144011620587798544),(1293,1148555360443703518),(1294,69826370846779),(1295,1085481321462112396),(1296,1085494518219399313),(1297,463926291520200745),(1298,33853944789827131569438764),(1299,15053047628335000698926),(1300,53332622876704),(1301,753755),(1302,74357830281905344559374511),(1303,981902380337037398),(1304,9408947493957323702462),(1305,9076798001594171441302),(1306,6107603012),(1307,55530034888709),(1308,999917878961684551),(1309,936845489248256133),(1310,981897982156251301),(1311,1153061707239063714),(1312,11879653538),(1313,1824027674583752780),(1314,1783495277937418316),(1315,1004420928631717972),(1316,1148536114828992690),(1317,62129185620016),(1318,1080987069898653895),(1319,53332622385169),(1320,14462706768234515324934),(1321,9076798001593969074199),(1322,4501446951832817950743),(1323,7248511067),(1324,9076770979996205965510),(1325,609136625549358428175966994566),(1326,30527516988283608685920260),(1327,633902378359595187678180262094),(1328,1085481871150817420),(1329,436893149622231072),(1330,53331616104480),(1331,436895898468458528),(1332,6778798157),(1333,2990405),(1334,463901001544548359),(1335,2089231806845254059076751080964100),(1336,56631426162767),(1337,14462814868921438027822),(1338,1148538315999994054),(1339,8412683654553561759844),(1340,454914145603756037),(1341,131407076188294),(1342,131407277514886),(1343,3320796782121629925382),(1344,828762947890700311),(1345,8154397711225463095432),(1346,62129789771824),(1347,7584129092),(1348,7584129109),(1349,55531042029576),(1350,1044961020786016365),(1351,122602056810576),(1352,74357424381469331744276614),(1353,123709488275664),(1354,62129319985231),(1355,56630687957060),(1356,8523620437),(1357,62128917299292),(1358,9003074085041173471396),(1359,824251100920053800),(1360,9076770979996407218326),(1361,6778740821),(1362,1013429776952729733),(1363,981897982156013608),(1364,391843405828792327),(1365,28413077566733106960080900),(1366,161084493905996),(1367,222852783928976735628062687248),(1368,77078245480485829779841186),(1369,62126970576913),(1370,7969961830873688367239),(1371,55531511914516),(1372,53332421566496),(1373,52232909922324),(1374,391858252256043033),(1375,9445881516150320775343),(1376,1153061707238989974),(1377,9445818456959444811921),(1378,72846488485888829802291340),(1379,9445881521099398504670),(1380,1013431976714764369),(1381,9445881514501254799550),(1382,9445881516150522241214),(1383,999914030134444182),(1384,8523368657784919343254),(1385,77078097838972647616594086),(1386,1153061708313141438),(1387,1153061708514320574),(1388,9076770979996205965462),(1389,9002984002601856114836),(1390,9076798002144061571207),(1391,72846340682231216505757705),(1392,9076838537839242788999),(1393,17593863946257),(1394,91813382119446),(1395,74357129229057803783684231),(1396,1130525566757953671),(1397,69826572509246),(1398,140202833838288),(1399,9003002018649833898131),(1400,1153061706366836926),(1401,69825095983174),(1402,936861434247258248),(1403,1062977070777794597),(1404,609136020754362200886062203014),(1405,734156016010969188),(1406,43985162870791),(1407,1108005919353659542),(1408,1148518522240155798),(1409,1153045214564941905),(1410,34156176199688195385278510),(1411,7932955736241568268438),(1412,13503584177088541343783),(1413,12012920852),(1414,8188076117),(1415,77380661420849021799112919),(1416,423386197419933718),(1417,981901280825409620),(1418,906210194089666827543739220009),(1419,8523251547150365376678),(1420,9408911461862038323398),(1421,71939646596776409689276550),(1422,1837528577726980174),(1423,9408924972660920205478),(1424,38386715538020300621275180),(1425,13221822629),(1426,118478530806414892184436742),(1427,1040457421293019305),(1428,3579091732649788776471),(1429,14647097629632178044934),(1430,119860593524760),(1431,423386197889835033),(1432,36875742730930105991970822),(1433,26297162090371741957390355),(1434,1144014922008674430),(1435,50581092057133),(1436,131957436235919),(1437,391858251249393671),(1438,9372026984761560383638),(1439,59928753053766),(1440,27204004159657838140555282),(1441,1153061705090981983),(1442,9261373532570748764310),(1443,631423777755100336306609701014),(1444,9261373532570816012438),(1445,69826371133527),(1446,71939646596776409890603142),(1447,549493036716564530),(1448,609136625549358436973200851078),(1449,1153045214430691535),(1450,2576081446922891215255984782090246),(1451,999903583162974343),(1452,571985728915503451014106456151),(1453,53332018634772),(1454,29139474259987),(1455,508960090381033489),(1456,1013431976379195575),(1457,122603130593312),(1458,16108069005),(1459,55529028624425),(1460,454892702778163205),(1461,463893304023654407),(1462,1148550411231920273),(1463,463901001544704022),(1464,14026326024),(1465,47833453633555),(1466,56630687506451),(1467,9445746397716005175508),(1468,604185167070210948325298184340),(1469,60480052543575),(1470,60480052568151),(1471,391843405828882440),(1472,54432000286740),(1473,10846928735012546469897),(1474,423386199231766547),(1475,4649011904371877331020),(1476,62129185644621),(1477,47832447107091),(1478,67075914219597),(1479,88255274414892394825711620),(1480,423386197419933721),(1481,1080985416268259360),(1482,1148555359436914863),(1483,572019281996062800),(1484,77078097838972647012352162),(1485,9408879933363896762530),(1486,1153045214564884688),(1487,391851654649405465),(1488,53332622876752),(1489,9408852905719624155286),(1490,1153054010859307213),(1491,100616656699542),(1492,53332421533776),(1493,62127776063527),(1494,1153061709118619873),(1495,1148544910854865065),(1496,14757823148216879308818),(1497,391835709247488007),(1498,100616656568359),(1499,161085299392611),(1500,69826371084375),(1501,572017629976780822),(1502,38386900045993434027507756),(1503,46733204037657),(1504,1842018978516606982),(1505,1022438075987951764),(1506,53332622811168),(1507,7859069662060277170216),(1508,30829305680793252013326340),(1509,2140029502323630850052),(1510,56631425810439),(1511,201761591705604),(1512,76775645023141753464930473),(1513,161079661477892),(1514,30224768984008543076139012),(1515,1008926177124515936),(1516,3320765255821304053764),(1517,53332153065540),(1518,463926292795285545),(1519,495452587550883862),(1520,495452587550908438),(1521,572013781216305199),(1522,454892702778335252),(1523,572024230469156911),(1524,3542193746401240399948),(1525,30225101070441715888963590),(1526,572024230469533775),(1527,69824827506767),(1528,1153061709118423223),(1529,55528894382125),(1530,8560329705974398263431),(1531,1783478785128718412),(1532,13503521126143398363185),(1533,47834259185671),(1534,59926940893229),(1535,391847256133115929),(1536,56631426146372),(1537,4990062091780815668180820811907206),(1538,9076870067985174806567),(1539,121503618965536),(1540,1071983720276615337),(1541,53332018872340),(1542,69825498636350),(1543,30829748429675369062522886),(1544,117661570228361),(1545,77380661380311125580972207),(1546,454892702644117512),(1547,9076870068535266394247),(1548,391843406902665236),(1549,62128782958640),(1550,609138438938087858917432672390),(1551,4095641109555126394930),(1552,463904850171043881),(1553,463901001410486280),(1554,436899746758729745),(1555,11275640981),(1556,4685972946511357853718),(1557,382835107062530056),(1558,51683154124870),(1559,140203706294462),(1560,274855635713426033815390109740),(1561,9445881521099197178046),(1562,67077793497165),(1563,34156176226718040426446926),(1564,62129789599789),(1565,1071984270166507591),(1566,53332622925904),(1567,968378385838825638),(1568,9076901570639759335590),(1569,855785096552431751),(1570,31131795439656287464644612),(1571,999917878962077879),(1572,8707908163813708046500),(1573,463922444504588329),(1574,161082346160172),(1575,7248502869),(1576,122602459422802),(1577,1148550411634647238),(1578,201764276387884),(1579,69825901322327),(1580,279808000370424894123485380652),(1581,508963389520125993),(1582,1040492),(1583,4169428084752600719385),(1584,200664764760108),(1585,162179173105668),(1586,255045269358156281734655688708),(1587,314470321470447075264389660716),(1588,25993897608793307228454916),(1589,118209849516198),(1590,572010485164728400),(1591,572019281593335895),(1592,46733808017433),(1593,37936372719621),(1594,4685905389770114711628),(1595,55531042127892),(1596,247715573369307155),(1597,463926292795170823),(1598,391858252256043027),(1599,53331481591816),(1600,2089231806845364757556692634509333),(1601,222657547345936),(1602,3542036096222341898256),(1603,4685981960860659916841),(1604,43985028849689),(1605,123616465476733266517180420),(1606,283753167957860360),(1607,67077793505361),(1608,22541666271252),(1609,143617668984422448746939432964),(1610,441403896880578610),(1611,69825297244231),(1612,3542202755249762582604),(1613,3542193746401240424526),(1614,26391030702085),(1615,1148548761964495038),(1616,1842020078028251140),(1617,7248535643),(1618,745557),(1619,88859811120683203371794438),(1620,118478493701241618152095750),(1621,97314363261008),(1622,62129655373895),(1623,123616428434603792144596998),(1624,7305658333200229924999),(1625,490917101146767368),(1626,8523210791),(1627,572019282331172911),(1628,631424986976067842365536960592),(1630,27204041026120539034501124),(1631,237713202851774116047855476780),(1632,2576009637333004807194080471728132),(1635,884787),(1636,5192893613644031880426393366282390),(1637,1992356458997481521156),(1638,3763586205431351590988),(1639,3689794720588882346055),(1641,9408695262138332397718),(1642,1783487578738401321),(1643,217709544120398),(1644,222855504012169952133688647686),(1645,65894058047291064350457910),(1646,382836208453361669),(1647,9408924972108949561510),(1648,1153025970560901282),(1649,119860593524788),(1650,88859811269309687924940806),(1651,1153061704688861346),(1652,140203907104863),(1653,140203907596450),(1654,1148541612387016866),(1655,140203906555956),(1656,1153061708514443439),(1658,88859848212345678522023959),(1659,8254824484),(1660,2210953498543565441169770309369862),(1661,12819292322),(1662,123151745458197),(1663,6174449700),(1664,131948912222229),(1665,1153061707239112815),(1667,8523251547150365376681),(1669,792729751416569992),(1670,76775239046128054444212326),(1673,9076820505846466666662)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2506950,get4 s2506950 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2506950 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x33c06b862119ad 0x9fa0c7c3cb078e 0x19ec34e86810d76 0x7c42ed81d10872) (w 0x11c3fb8355031e 0x1ef43f183a907d6 0x3d4160814b04d2 0xe7e30b839e81eb)) (q (w 0x1aee332868104fd 0x206a360c65f0d41 0x176c0e8818f0872 0xb040a583a917de) (w 0x1ef41d483eb008e 0x16a45f986ac831f 0x7a42fb827b0cca 0x96412b865d0cc6))) (q (q (w 0xea41f482dd08ce 0xcac18841d18462 0x10d4078862b14fe 0x2cec06c81d107de) (w 0x118416080f50752 0x3660c7814b08c6 0x52c230846314fd 0xf240678b3b078e)) (q (w 0xb0407a83a901b2 0x63c5aa884c831f 0x8c406c83c70792 0xb040a583a91676) (w 0x290447740d981ea 0x52e5a8850081eb 0x239a0c7c8c109f9 0x250a0e8c01f0052)))) (q (q (q (w 0x155427e42c188aa 0x10d619683008753 0x2fda233c53b11e9 0x26c465b47bd8c42) (w 0x21362938b049037 0x2306223844f0031 0x23d60cb856909f5 0x217a4a1cbab1791)) (q (w 0x57a4a3c1d90ab2 0x4520afc4471182 0x14e41d24b0580ce 0x209616e882496a3) (w 0xbca546c2b31519 0x2ce43074b558aba 0xac40e4bf38286 0x16ac2db84dc903b))) (q (q (w 0x32ee0bd8258996f 0x330e22084390c51 0x14c2662c26d0fd9 0xda46084c6198c2) (w 0x33ce149826a99a3 0x3d2682c3950969 0x11ec25740f584da 0x343e09181329a13)) (q (w 0x2f62688c65f17ed 0x2f2a68ac2e705c6 0xb545a84bcb8316 0x2f44101826096a3) (w 0x2aa68bc19b1812 0x8740ec4d19812a 0x3136626816e9a37 0x9ac2e283a903b1))))) (q (q (q (q (w 0xc1a68ec5d519f6 0x5846604d1f870e 0xd9c1af84b09983 0x348e02b82f29a43) (w 0x1d2430c14510c1 0x197c66a4075828a 0x982692cca70372 0x1642804d2783fe)) (q (w 0x206452081c89a53 0x34ae2af84fc9033 0x24420c7c18f0a01 0x34aa696c72304da) (w 0x34ae2e681d90172 0x2d42111c22311a5 0x33ec0a148d382f6 0x2a762838a9c96a3))) (q (q (w 0x45a697ccfb0dc9 0x25b43ac406580ca 0x646631819092db 0x28ea631c19f19e5) (w 0x1a44364cf3954a 0x34c62ae88a890db 0x90a62cc53d18b1 0x17546314d3382ba)) (q (w 0x25c1028c1c98c7 0x18545d64c1d8132 0x28b62ea8a2c975b 0x2cca558c5d11561) (w 0x7f460e4b338472 0x21e60c48878983b 0x3362002c00519c9 0x184c4a34cd985be)))) (q (q (q (w 0x2cce1d88b32928f 0x33961bf807317b1 0x9aa69ac0770231 0x76269bc5b50b82) (w 0xc1249accfb126a 0x153a672c30119ca 0x48c09f4c5598aa 0x34ee0b082469a73)) (q (w 0x24a269ec1010d89 0x5540ac87350aa2 0x34fe07683ec9253 0x32426a0c5550b31) (w 0x5541334c9181ca 0x8cc1234d4382ae 0x67c0ec4d259a4a 0x351e0b08ca69a8b))) (q (q (w 0x11e46a4c0950285 0x77c0ed857e9a97 0x66c2ea871e9a9b 0x12f40b987fc8e3f) (w 0x354602d871e9a9f 0x452027c04f0e3d 0xafc40447df8fbe 0x1a82404c16b16d2)) (q (w 0xfb43bd83af1712 0x354e19a82d09713 0x9126aac07f1961 0x171458b4d578466) (w 0xb5429c82790a0a 0xfb41f887fb0f86 0x30ec5cf4d598baa 0x2b940778bbb0a72)))))) (q (q (q (q (q (w 0xec45e44ae581de 0x356e46987fa9877 0x1b8a6aec3191622 0xe445894d5f81be) (w 0xfb413e8c3a9627 0x30ee0778b2f1622 0x357622e80ef1ab9 0x35861b1820703b1)) (q (w 0x9646b1c04907e1 0xb541824d6581e6 0x35a603b83089acf 0xc9400a80190555) (w 0xf7a6b5c2cd058e 0x3c4c08019055e 0x32f24c0c325002a 0x32f61848307056e))) (q (q (w 0x1fec3bd83551429 0x58c6534a1587e2 0x32a630f8ca89adb 0xb126b7c1110611) (w 0xca41824d718d1a 0x19607680649ae7 0x1fec1f681f10f85 0x358c61d4a15942a)) (q (w 0x2f2261dc0ef1622 0x35d659d8d6383d2 0x2bf265dc2311975 0xebc1f64afd8712) (w 0x36a6bcc4611aef 0x35ee30d86318c62 0x15fc2be852b06f5 0xdee3508cd506fe)))) (q (q (q (w 0x14ae6bd80270485 0xfb2418c3b11061 0x35f66bd8ccb0762 0x35fe13e817d108d) (w 0x1f0c30088fd07d5 0x263e079898e91fb 0x95c2ff83e70361 0x189c13d85e3143a)) (q (w 0x6c6118898f1982 0x9226c0c0c907b1 0x230e0b1873b1186 0x1dda513c35b144d) (w 0x238a295c2310a56 0x8c45b748e38a3e 0x14141b382f296df 0x360e009815502b2))) (q (q (w 0x36162dc85c704c5 0x2dba6c3c5a307d5 0x3bc4304d8981de 0x36361d783109b17) (w 0x56419283b70b91 0x78c4de4d8f82ae 0x364e03b8d1e9b23 0xf5a6cac395154d)) (q (w 0x309c1ef4d978b7e 0x11b45634d9989be 0x59415f84cc9b37 0x2b5e1488ad6899b) (w 0x962147c28f1595 0x168c5bd4d9d9792 0x115429c8d9f8f76 0x368e5a188ce9b43))))) (q (q (q (q (w 0xa760c282dd0539 0x34b2147c563051d 0x340a2b1c15702aa 0x3bc5cf88cf04f2) (w 0xe3c23c84b29a07 0x340c22a83f09a5b 0x9ec3364d0381de 0x369e50986269b4b)) (q (w 0x10b609d842d0285 0x35ea6d4c2dd1149 0x167c3dd4dab9062 0x6143c54dad91aa) (w 0x30a66148b909b5f 0x239a5f0c53b17c1 0x32826d8c073057e 0x1bc4554db380de))) (q (q (w 0x14f417187e480df 0x2d5e0488b569b6b 0x152a6dbc3b107dd 0x1f0c6dcc5fb03e2) (w 0x84c5904dbb8b3e 0x239c01581b9194e 0xec43e1862b00e6 0x1a7433083111b5a)) (q (w 0x136c25e85128f87 0xacc28f815b09be 0x1e4496857f0372 0x186c346492d842a) (w 0x22760bd889c9b7b 0x35ea5c4c2d71711 0x34343b841d183a2 0x215e07888569a1b)))) (q (q (q (w 0x241c33d81ed14e5 0x8c1624a7396fa 0x2fda6dfc3070602 0xcbc6e0cdbf0d22) (w 0x36da6e1c49d0602 0xadc5fb862110ae 0xb744588301057e 0x2fec02088a29b6f)) (q (w 0x187c1d88c7c9147 0xc1c011807d0c5e 0x1f616e88b10602 0x340a317c5bd0a09) (w 0x32c3154c7d85ba 0x36dc6e14dc581a2 0xf942764dc385ba 0x2c242784dc78b46))) (q (q (w 0xb542794dc79b8e 0x34f607d8d3c9b93 0x133e0108023099d 0x1a526e5c2dd10c5) (w 0xac3524dcd9942 0x232c0dc837f030e 0x2dd403d8dcb13d6 0xedc442418785ba)) (q (w 0x373e080826a910b 0x9326e8c7791a05 0x2462126cbbb0bee 0x76c4a04285850a) (w 0x28de0388a369283 0x374e07682e707e1 0x31925c2c3b11709 0x13ca632c2dd16ea))))))) (q (q (q (q (q (q (w 0x233a6eac8cf04a6 0x3bc5cf87cf0bf2 0x2e265c483f09baf 0x35ea6e7c1a31b9d) (w 0x18943384dd98162 0x37761b485669bb7 0x34dc20481ff09f2 0x1744304860b0b7e)) (q (w 0x18b615d862c9bbf 0x30cc2de8a2d03b1 0x378614586130aa2 0x378e1da840b07fd) (w 0x12c22a9c55312a9 0x16c41ff4de58c2e 0x37a61da84109bcf 0xf226f5c4010812))) (q (q (w 0x21342f6482b9056 0x324e0be8c929bdb 0x37be3108cd71af5 0x2b3e23c8acf0959) (w 0x14c26f8c4b709b1 0xd3c6c34df38662 0x258c12c4a7194e2 0x8c406580d11926)) (q (w 0x28fe23d8a3e9b0f 0xbd20fac1fb03e9 0x294c1834df595ba 0x8c46344a53822e) (w 0x464122803f00e2 0x173c5d64c698226 0xa4c4a2826a9bef 0x55c0ac85c88527)))) (q (q (q (w 0x37e602e826a928b 0x27f667d89fd03b1 0x37ee3a880d90ea5 0x2fc2620c5ab1881) (w 0x3643614dfd88da 0x380606c87269bff 0x1ec45681e30371 0x54c3ef48ad82c6)) (q (w 0x14e449147df82aa 0x5546a2492385aa 0xffc2e185049c07 0x5417a4e058ba6) (w 0x16ac6f34e0786be 0x117c2a086009bcf 0xd8c2c3839c9c13 0x22122c3c60f0c12))) (q (q (w 0xfe417b48858892 0x15741758b189c17 0x14a42908bea9c1b 0x45c00f81129c1f) (w 0x1fd614487f49c23 0x384e629805d1001 0x38566b5844b07ad 0xfb26becdab1af9)) (q (w 0x19a420b815114aa 0x27c42a081f1109a 0x176c3fb826911aa 0xf9c12b4a558a52) (w 0x54433682371352 0x1a8434e8be715d6 0x295423184151642 0x295629483330bb6))))) (q (q (q (q (w 0x36ae15682af07fd 0x1d8a70bc46317d1 0x24b270cc76501b2 0xe0c4b54e1b8712) (w 0x25ae22e8dac8707 0x36b62ef85dd1099 0x25c6467897107e1 0x15dc1808a8d0e59)) (q (w 0x2a360a983850c5a 0x5640aa80130295 0x387622684ac8297 0xfaa70fc44d07ad) (w 0xcaa710c3af082a 0x15d46df432b865e 0x1f9c2324e238a42 0x363e2f28d8e8fcf))) (q (q (w 0x38961ec84330be1 0x31260ac81531891 0x3892713c2530f9d 0xc02712c2b3098e) (w 0x35c48f4e2985b2 0x18a248fc231019e 0xdbc5a34e2b86a6 0xdbe0a185cf06d6)) (q (w 0x13ca595c0cf1655 0xf225a3c18b05c2 0x38be0678e2d875a 0x38c6200836b05e9) (w 0x38ce24b845507fd 0x233a71ac35f05e9 0x2a0629d8aeb1502 0xb64276859d0645)))) (q (q (q (w 0x54c19f4e378a8a 0x136429a833f82b2 0x5540ab89e09c73 0x264e4c984de93c3) (w 0x141428a85390b96 0xacc39785d50296 0x21bc64482d505ba 0x15b413686db0d4e)) (q (w 0xe140ac815502a6 0x3439480d90d86 0x1cd20a5c013002e 0x2c5c48886d512d6) (w 0x4c0068157002e 0x52c4f0872902aa 0xfc20a5c28913c2 0x52c36549e185ae))) (q (q (w 0x52e009800d002e 0x2e242d182bf1339 0x54c71c4e3b87da 0x238c58a4e3982b2) (w 0x1a9c03987c30612 0x1dec36e8e390a12 0xb7c21f86a10d3a 0xebc1f8849705ae)) (q (w 0x15b43e783ed0e5e 0x172c1c2815902a6 0x5c00680d90d86 0x1dee71d872d0026) (w 0x7443e1c7770dc5 0x3bc07980f101b2 0x4c00680170ef6 0x9ec31241d18296)))))) (q (q (q (q (q (w 0x238e3bb814a8ef7 0x324088892713d1 0x249c4718720924f 0x1b6c48d84970866) (w 0x1b241c286c30b96 0x4c00b800d03a2 0xb5441784de83a3 0xe145d081d0905f)) (q (w 0x27c0d4821683a3 0x19cc58d83070a2a 0x1994397834b06aa 0x14e413a8c590c52) (w 0x15fc2bb89ef03ce 0x15b421f84370a42 0x1afc1c2815902aa 0x238e009800d002e))) (q (q (w 0x1c8258dcddb042d 0x238c24b4ddb8eee 0x7461c281d11236 0x19ec2ec843f114d) (w 0xa442e686d70c1e 0x52c6db872f0a9e 0xd6429c8ca308aa 0x15fc2bb81e703a2)) (q (w 0x238e2f98521070a 0x1ec03b8679042d 0x124421f8a530622 0x29a445f4db788aa) (w 0x1b6c6db88a70b3a 0x238c36483b50b9e 0x4c00680170be6 0x7441ac89ef1946)))) (q (q (q (w 0xe142bf857703ce 0x36dc36d48e38a42 0x1b2439783b50ba6 0x1cd422e884f0a76) (w 0x4c006801711c6 0x7441ac89ef1946 0xe142bf857703ce 0x3400b86bf0a42)) (q (w 0x149c45f48e38026 0x25142ec81d10bda 0x5c00686c9076a 0x36de47185cb0026) (w 0xd2c1ac8d6b1325 0x264e2e5815902a6 0x17cc6db84370bdd 0x25142f289930bb2))) (q (q (w 0x3436485cf076a 0x238c2e58013002e 0x137a4c9c38503a2 0x147c04a8db79ad6) (w 0x5140a185eb0036 0x4c00680170922 0x172c22a815902a6 0x127445087d29c73)) (q (w 0x25142ec85e51c72 0x147c6db4e3b8b96 0x1cbc6dbc5770aba 0xedc30789190a72) (w 0x3bc71d85bf074e 0x5c36d840f0212 0x5640a98013001a 0x11541258385091a))))) (q (q (q (q (w 0xa441f188e30b96 0x38ee0a5899303a2 0x363e18e83171b1d 0x5640a985391b6d) (w 0x221471c4db78b96 0x370c55e81090b3e 0x173436a870305ba 0x4c00680171c76)) (q (w 0x238c1e0824b070a 0x264c148814b07c6 0x21342bb499383a2 0x14ec3ff827b04fa) (w 0x4c00680170daa 0x20bc2824dc38e6a 0xc7418b85690a6a 0x370c2e989450bce))) (q (q (w 0x117422f86c9076a 0x172c4c9873508b2 0x3400b856d11c6 0x5640aa81530026) (w 0x7440a5838503aa 0x20be13d8a1c8bcf 0x15dc13d827d0a45 0x35437445238bfa)) (q (w 0x5c31686be8dd3 0x179c3938013001a 0x179c21e87268c5b 0x9ec13e884c91c7) (w 0x2bac22c845f109e 0x174c2e786d50e6a 0x2516009800d002e 0xeb40348a7f0601)))) (q (q (q (w 0x14144d486a705aa 0x14e442684fd0a12 0x17f45f3872f02a2 0x149c3508b2115d6) (w 0x5c42785db0a52 0x5640aa8013001a 0x149c3df4993897e 0x264c45f47bf856a)) (q (w 0xffa4c9c7bf01b2 0x16c43078a7d0822 0x147c14884df0b5a 0x15dc54687350566) (w 0xd641a9845f127a 0xe14246815902a6 0x1b2431681d108aa 0x342f3872701b2))) (q (q (w 0x1c0a50ec013002e 0x28744c98abb0222 0x36424e86c9128a 0xe14009800d002e) (w 0x179c39381d10296 0x38020a5c8e30c5a 0x328c45f48e38bce 0x10446f34945909e)) (q (w 0x10f44a2851f09be 0x1154246815902a6 0xacc47186c90c5a 0xd4c16a8309056a) (w 0x52c2f38727060e 0xe140098017001a 0x10dc52b414b83a2 0x179e21e887a83a3)))))))) (q (q (q (q (q (q (q (w 0x23da316c4731179 0x12ba471c3ff1c6a 0x11142574945866e 0x31dc2d1899c9327) (w 0xe5c0564a1d8576 0xebc2308d3e94af 0x35406584430c4e 0x336253ec6b701a2)) (q (w 0xc143ff8bb903d2 0x1ec2ba856f036e 0x2f4435386db1912 0xacc29381d50ada) (w 0x5640a985cb09be 0x1b2c06c86c30a3e 0x4c00b800d0e6a 0xb741368a80951b))) (q (q (w 0x1b2c54686d50a26 0x1cb428f8c4914aa 0x15b447d85ef0bda 0x1b0c39a85db02aa) (w 0x4c00b800d01b2 0x27ac2b988ce94ab 0x1a9c0728c5b030e 0x340c36585631602)) (q (w 0x5540ab870305ba 0x3400b80130dc6 0x52c3958a550c2a 0x348669082f2951b) (w 0x1cb42e58d8f1b6d 0x141429c85770a42 0xf8c30a844d1a42 0x1cac546872f0b9a)))) (q (q (q (w 0x29541e080130296 0x2e720acc15502b2 0x5641b98a8d88f6 0x52c3958a550c2a) (w 0x112c222832482b3 0x5660ac8e0094ab 0x1a9a69fc7c90dc5 0x1b2c2b18b011922)) (q (w 0x55c38180d51bb6 0x3400986e302aa 0x238a2b1c727002e 0x238e30a84730b9e) (w 0x238c1758a550fd1 0x11cc6f183b50816 0x56436485630b9e 0x1cac0098017001a))) (q (q (w 0x2a2435f45638296 0x5c0068d3e9923 0x16d44414d8f8026 0xb541c88de31ad6) (w 0xacc55983010036 0x102c23a85cb07ae 0x2a4c1b9844d076a 0x5c00681590d92)) (q (w 0x52e0a5872b0026 0x176c0a588fb0d7d 0x1cd43818d8f0d86 0x158c0098017001a) (w 0x414144826a8297 0x363e36585638bae 0x1b240aa81570296 0x4c00b800d02b2))))) (q (q (q (q (w 0x56608289348297 0x14ec0bd85050da9 0x1b2c5dd825b0a72 0xac420480e5020a) (w 0x2eee0a582af055a 0xabc1568b630811 0x149c2f54b638296 0x370e21985ee9b6f)) (q (w 0x2e823dfc4410f7d 0x2d7c10b4ba1870a 0x144c3398b1d0352 0x77426b866506b6) (w 0x148c2bb8a030a3e 0xac42b68385134a 0xc5418d82ab0642 0x116436a853b0296))) (q (q (w 0x9ec2d5852388be 0x175c36585f704fa 0x85a6edc5d30db6 0x27ac1838e0180ee) (w 0x32fc33283530ce6 0x15dc2be833303ba 0x105429d827d04f6 0xdfc1bb87e69c73)) (q (w 0x1b8a71cc4151c72 0x1f9c55d8e3b81aa 0x38f61f1837f06ee 0x38fe06680d30c4d) (w 0x2aec5c08a9508c9 0x77433686bd1c7e 0x38e471e85770afa 0x2f5c20586c3168e)))) (q (q (q (w 0xc8418d83e31bb6 0x9f413d814b062a 0x174c36a853b0db6 0x13b26edc5d70d96) (w 0xf345c0811505f6 0x387c3614e3d9c76 0x148c5eb8e391c7a 0xc6c1f182af0556)) (q (w 0x9ec2d583150642 0x1b5429d86db04fa 0x17dc2eb86cb0ba6 0xab46ed840101ca) (w 0x1b5449084550296 0x117c58e45238ba6 0x258a6edca4f16be 0x61403d8c890832))) (q (q (w 0x19cc6ed821717c2 0x774334866506b6 0x14ec1c289a50aee 0x38f471c89208833) (w 0x378c20486c301ca 0x14ec20c8bd708ea 0xc6c1f182af055a 0x148c0a583150642)) (q (w 0x2f8613e827b0db6 0x324247ac8f50a01 0xac42b688f50a12 0x17cc0a5831b055a) (w 0x1ec71d811491eb 0x1b0c07288f50d4e 0x2f5c23a8de30812 0xc8418d82af055a)))))) (q (q (q (q (q (w 0x1b6c291814b062a 0xf142088e3291eb 0x17aa648c48d0782 0x17dc22c845f109a) (w 0x172c4938433092e 0x45408b8c910d86 0x148c0a582af055a 0x9ec36d88e7070a)) (q (w 0xac27045f784fa 0x39c46581b50426 0x17dc127825301d6 0x1ec47384bf04f6) (w 0x1a5c174424f8db6 0xb1428f868d195a 0x34940ad802b09be 0x172c24b810b065e))) (q (q (w 0x115437183c116c6 0x11c20284090822 0xab415582b101ca 0x12fc0a583e3055e) (w 0xe1424686db00f6 0x10cc547840889c3 0x1b0c2e58927020a 0x138408a81171922)) (q (w 0x21bc473824f0d96 0x52c15782ad070a 0x93e36d807b0a46 0x138620585cb07b9) (w 0x3242708e3b0d85 0x39423a84088bef 0x93c5eb85f7022a 0xaac28486a700f6)))) (q (q (q (w 0xc8418d82af055a 0x148c36d814b062a 0x7fc2b4424f89c6 0x2d8a2fbc50109f6) (w 0x8c412c80e50216 0x1b2c47a87c30dc6 0x1a5e0bd85230db6 0x148c2fb824f0a29)) (q (w 0x52c156831b0be6 0x66c3e1c56d0562 0x41440746978d2e 0x15a413c87c304da) (w 0x148c15686970a0a 0x52c18d85f30562 0x376c10b47c38ada 0x774332835b0ce6))) (q (q (w 0x23d41c289a50aee 0x15a40f085390352 0x1b6c13d86970a0a 0xab418d85f30a46) (w 0x1b2c2b682b10296 0x17dc12785150f86 0xc6c15682b10ada 0x93e29185f30296)) (q (w 0x229a34bc4550fed 0x41436547c38bb6 0x1fdc22a840917c2 0x148c0a582af055a) (w 0x93e12786d50a76 0x280a291c07b1855 0x24c0ec480f8e16 0x174c57586d491eb))))) (q (q (q (q (w 0x11541344a8f849e 0x93c5478bbb049e 0x93c24386c4849f 0x172c60383de951f) (w 0x10440a582af0556 0x3941ff81130192 0xabc1568a8f0812 0x93c36285cf0296)) (q (w 0xf042084b63891a 0xab4547848d07fe 0x1b142e7814b055e 0x1aac2f84bbb849e) (w 0x249c3bb46ab907e 0xe1437186ab0866 0x1b2c5dd86c30b96 0xaac1588b63020a))) (q (q (w 0xabc1568a8f0812 0x93c36285cf0296 0xc54190831b165a 0x34fc36146ab8296) (w 0x1b2c36d840b16c7 0xffc3558bd7020a 0x1024190831b062a 0x52c15782ad151e)) (q (w 0x1aae12786c50b9e 0x13242d18e3b18ed 0x102c36185210576 0xabc1568a8f07fe) (w 0x93c36285cf0296 0x176447d44c98db6 0x15dc29c82910c1e 0x14842648bd7070a)))) (q (q (q (w 0x93c3628a8f0b9e 0x52c18a83210636 0x2402127c6ab0d7e 0x148437844c98192) (w 0x21640b48cf68d57 0x240629a84de8de3 0x8943534a8f82ea 0x454030807b015a)) (q (w 0x6c148813f01ca 0x125c5af86c508aa 0x4a409880c918de 0xe141eb83dd0866) (w 0x15b45eb839d081e 0x36436182af0556 0xc5418d824f145e 0x4a636d814b0642))) (q (q (w 0x3d4098c7770d95 0x203a5ddc6a70c2a 0x92447d85ed02b6 0x3245dd86c50bb6) (w 0xaac158844d07be 0x28bc06c86c3055e 0xc8418a831b049e 0x203e37181290296)) (q (w 0x3243558a8f1405 0x15b4371844d07be 0x1b0c15782ab0562 0xc6c1278a2f01b2) (w 0x4a40a58321062a 0x2cea094c80f0352 0x5341bf83771b1a 0x145429c81a90aee))))))) (q (q (q (q (q (q (w 0x15b436a85010a0a 0x1b8c2d582ad0562 0x1b0c2e586bf0a42 0xc6c1278a2f01b2) (w 0x5ec0a58321062a 0x2dd451b8a6e8d57 0xd6c32f86ab05ba 0x2ffc12c81e90cd2)) (q (w 0x1b6c37880ef0462 0x172c35f852104ea 0x36436181290dc6 0xc5418d824f145e) (w 0x374a355c14b0642 0xadc6328c591946 0x27745be84b9146e 0x148413a82dd18b6))) (q (q (w 0x13ec0cd8514901f 0x22dc3534a8f8a0a 0xfaa5ddc17b0336 0x15a25f0c3af1946) (w 0x2c6c2b681e1175e 0x2eec28085150352 0x14e42bb85790712 0x1b2c40786d5151e)) (q (w 0x148437882750d56 0x16cc2e586e30d7e 0x15b436d81290b56 0x36436182ad0562) (w 0xc5418d824f145e 0x125a094c14b0642 0xfba127c38508ae 0x84408c46ab8b3e)))) (q (q (q (w 0x15043fb4211822e 0x12d25d7cc1b101f 0x14025ddc6170736 0x301e28384bd196e) (w 0x270262cc0cb0c3d 0x21a263bc5f517fe 0x344441848af915e 0x1fbc1e34c91800a)) (q (w 0x1c40338c64878f 0x154e17585528fdf 0x2925bccb7907b9 0xfc265bc0ad06ca) (w 0x40c3624cf788b6 0x9b43204d1181fa 0x56c3fc8771184e 0xdc362875f0192))) (q (q (w 0x3243af8247045e 0x19063c780df02b6 0x101421283671ad5 0x309e2e983b5077a) (w 0x174c27d836d07fd 0x34fe48d87b89a4b 0xed41ee803b1a21 0x36363c785cb0c82)) (q (w 0x376e2b68a190b29 0x387e1b4836d0801 0x38ce38083931bb5 0x283e1808a0f092d) (w 0x376c70f84491479 0x283c1b983850f72 0xacc56d871b13f6 0x36345bc843309aa))))) (q (q (q (q (w 0x19041da83dd07b6 0x1e92507c78f0b96 0xed41ed8a0f089a 0x283e320878f0b96) (w 0xdf420980af17b1 0x1b14033807106ea 0xbc41828301147a 0x174c20482d505d6)) (q (w 0x2aa01dc03b0566 0x8a46ed8823040a 0xdcc1c2874b0f72 0xc14180806100f6) (w 0x1e944fd870105aa 0x208e41f875e840b 0x208c3b84adb82b6 0x56c10284090bae))) (q (q (w 0xb1c01d84d50566 0x1c6c507840b0f4a 0x38ca01dc78f076a 0x9243af420586da) (w 0x1ee469f88e70222 0x8bc121875e9047 0x81451e842b0b92 0xec22a83f71046)) (q (w 0x172c1da815b13f6 0xacc20587a50e36 0x1e3c26a82c709a2 0x1704063403b941e) (w 0x4ea063c3bf024a 0x4bc20389910132 0x49639a844903b2 0x8160338045022d)))) (q (q (q (w 0x19042e5812513d1 0x27a4228878f0076 0x1e3c01d86410b96 0x49620381428077) (w 0x264424283f7812a 0x51438084510892 0x102c3d2871b0e6a 0xec26989e9141e)) (q (w 0x1346320878f0b96 0x1d2c28688550f71 0x175c3d9877113ae 0x1e9438d815b0ba6) (w 0x27a42198a0f0816 0x1e3c2e5803b09a6 0x1a9226ac4d10c82 0xc1408b80290162))) (q (q (w 0xb5403d896516d6 0x115428684090e96 0x215424c837d0f72 0x12fc1da815b093a) (w 0x283c20587a50e36 0xec26989e90866 0x1344320878f0b96 0x1ec52944d389aa)) (q (w 0x1d2c1c284550c83 0x141c28487b91a7e 0x1a9426987b28d4b 0xed401d84d109aa) (w 0x283c20587a50e36 0x2dbc3a5403b8f1e 0x4140b987710ebe 0x134601d80e51a22)))))) (q (q (q (q (q (w 0x34343af8cbb0a01 0xfe41fd80e50a12 0x1ecc25e8a0f0076 0x34a452d44d389a2) (w 0x1864137899e89ab 0x141c35281450e02 0x1c6c1da873509aa 0x134c08284bd0f4a)) (q (w 0xfec1fc84d10f66 0x1e3c507840b0076 0x1144224800e8077 0x174c17588da89a3) (w 0xee01d817689a7 0x2e9a352c44b1a09 0x41459a4823820a 0xbe44058a5291b7))) (q (q (w 0x236c01d42fb85f6 0x202e03388988077 0xec44ccadb0ee1 0x236e13c83e08077) (w 0x20623b9c4bd0ee5 0x1b1240cc26d0336 0x33ec02d8d07018a 0x264639a826d164e)) (q (w 0x341c3d982e718c9 0x7412581a904da 0x56c12185a5045e 0x33fc58e85ec85cf) (w 0x1d2c509862b141f 0x1f741f7835305ce 0x90c2d085a7046a 0x1d7c072879b02b6)))) (q (q (q (w 0xec00e873519f6 0x322c1a98a0e85cf 0x8d43ee80d107de 0x90c12485a10b4e) (w 0x5d44c887b3141f 0x3943af82e702f2 0x5e601d879b02b6 0x1ecc0da810d141d)) (q (w 0x16e413589fd02f6 0x8bc06485cb07be 0x33ec0bb8b230866 0x1cd467f82430492) (w 0x2cd43a5815b0ebe 0xec3c781790f36 0x5de5a685988077 0xee38d803b1131))) (q (q (w 0x35aa0bcc3290589 0x11241ed42e788fe 0x26460ed82489133 0x338a4fec61113b5) (w 0xd862128361066e 0x338a212c44519c5 0x2b52507c3970722 0x23643034a138a72)) (q (w 0xb5440a826a91b3 0x205627784ed02f6 0x1664464839319c5 0x2241cc8a60947b) (w 0x156e51e855b19c6 0xef408180fd1b55 0xe3c1ca8ce2877b 0x41c07f86e2947b))))) (q (q (q (q (w 0x2e940af84ae94b7 0x11ac51e4adb91f2 0x12ca591c4af096a 0x1e5c3764b3586e6) (w 0x1a8428f8be08f2f 0x15141b986210b22 0x2df44f584cd0a72 0x1c1c3bc8b7514d2)) (q (w 0x1d5c63d87590972 0x321a266c7590e6e 0x13343ae8b798a42 0x13363ac87370eae) (w 0x213c2bb84331605 0x1de471181869607 0x1a4458187590e0e 0x2ee422a84630d42))) (q (q (w 0x1d743be8c351242 0x2c0e3ac80d90bb6 0xdcc1cd87790f2d 0x12dc29c8b7a8f2f) (w 0x1d442e58591054a 0x1f6c2584ba781b2 0x147c299884f0866 0x12fc5818797174e)) (q (w 0x13363ac8737099a 0x166c581c51f18b9 0x1c1a5d3c4cd044e 0x1de4376830700ee) (w 0x2e9e5d383730736 0x3382632caeb0eb1 0x13a41264c878e42 0x375c3fd8bdf07ca)))) (q (q (q (w 0x9b4383874d01de 0x2f7e48684b0849b 0x319413c824d190d 0x1d645d3875d0efa) (w 0x5ec54044cd899a 0x1d343bc8a8189e6 0x17f42f685291642 0x30d45dc892108c6)) (q (w 0x176c3be875d0eb2 0x185c3be8759049a 0x388c2f6424d899a 0x36425f8779030e) (w 0x248423186a10d22 0x176c3ac8c351772 0x1cdc5bc87570e0e 0x185c3ae877d049a))) (q (q (w 0x1d320c3c759099a 0x11541a9841f16c2 0x133620a85ee849b 0x1d4c246824d0fce) (w 0x1cdc49085db186a 0xf244ff8a6e849b 0x328c20a80e70a52 0x168c3f382590e0e)) (q (w 0x9ec27783530b4a 0x12340c2841f04fa 0x24842ed8c350ffe 0xdac29244ef8e6e) (w 0x9ac14982508a4b 0x50c29284090b8e 0x13bc3a685d7020a 0x1df43ff82790ea6))))))))) (q (q (q (q (q (q (q (q (w 0x1d743ac892108aa 0x1d640c3824d0ea2 0x1092126c75d0efa 0x102c59188f90d4a) (w 0xd4c3f342518c2e 0x12c41b989eb0527 0x17bc21984390882 0x185c24687f708aa)) (q (w 0x28f2212c7370bb6 0x11d409f84b10246 0x1cdc03d811501ca 0xb8418244ef84f2) (w 0x9a2591c3c51782 0xc4459184ef0fce 0x123421984390882 0x17bc39b807b0ea6))) (q (q (w 0x185c38384250a8a 0x93412887510bb6 0x9363ac81870ea6 0x17ba212c90503b1) (w 0x784277c5f11b5a 0x121c4ad4b2383b2 0x31961c28576974f 0x217a643c0fd0635)) (q (w 0x50242fc1d90aaa 0x7642ad80930246 0x1bb22adc7210456 0x338a2adc55b028a) (w 0xe646714cbb8246 0x3416390840699c3 0x15fa686c8f110b5 0x25844774d118426)))) (q (q (q (w 0x173c3908ba69a53 0x34fe06c87530ebe 0x36362e58e1519c5 0x304201842b0b91) (w 0x3142e440bd817a 0xf6c1ee8427184e 0x174c2e583b5017a 0x174c2a940bd897a)) (q (w 0x3162248ce28183 0xf3c6b5847f018d 0xf7a063c3b507aa 0x176c2f5843301be) (w 0x154e2e584d70a3e 0x1722613c00b0179 0xbc42158ab5047e 0x8fe2e983b515ba))) (q (q (w 0x8fc37184490071 0x172c1da8721184e 0x11441eb423f897a 0x8fc6718d6b0857) (w 0x296211fc5cb076a 0x174c1da823f05d6 0x125c1a98b22847f 0x39408a89270866)) (q (w 0x239c17d83850e42 0x1cdc43785d300f6 0x102c3aa875d076a 0xce46cc42fb8e0e) (w 0x296625e85cb0152 0x8240fc8c051195 0x384371809114b2 0x10cc04483df01be))))) (q (q (q (q (w 0x1214243849719c6 0xbec204845508fe 0x239c37682d50566 0x1cdc03d892d10de) (w 0x12f42e985cb076a 0x102c3aa83850e0e 0x15a252cc75d047e 0x13ec0cb836d090e)) (q (w 0x12f42e983f50a02 0x2e427e43f58a12 0x1d741c285770a72 0xbac06384d70a3e) (w 0x3f41da85d30812 0x1b8c205875507ea 0x12f411f8bf51a9e 0x2e652c85090b96))) (q (q (w 0x154c063c0fd018d 0xed4695875f0182 0x141c5fa8d4f0dc6 0x8fe39084bd0172) (w 0x8fc05e8d6b0aa5 0xed4695875f0182 0x141c5fa8d4f0dc6 0x2f639084bd0172)) (q (w 0x137467180c7184d 0x1c8415281750a66 0x141c06084bd0b96 0x2e00580bd0172) (w 0x1ec0da88750609 0x18fc629817b05aa 0x12f427184bf0ebe 0xf7a063c5070ada)))) (q (q (q (w 0x5d42198037806e 0x13fc26e851f109e 0x8fe28384bd0b96 0x1a6c0ed898b0cd1) (w 0x6dc0da874d105e 0x5ec0d1853905d2 0x322449584fb069a 0xf4178807b060a)) (q (w 0x8fc15982cd0dc6 0x174c27183b507c6 0x31c0058507097a 0x172c05c80bd0e6e) (w 0x102205cc7070017 0x188205ec1050bae 0x294c063c07100ce 0x13fe082813e87eb))) (q (q (w 0xbca2a9c8f50281 0x28f231fcc531c26 0x20465b4875888e 0xbec18d8225010e) (w 0x10241e8810301fa 0xc7422983b507fe 0x1c841ce8a4d0746 0xbee2e9833706c2)) (q (w 0x96412b865d140d 0x57e269815e8747 0x4144ba826f03e9 0x13ec20087570a12) (w 0xd8c1af885d1c0a 0xeec1da8ce30ea2 0x128c0af83a70b86 0x10cc2e982fb094e)))))) (q (q (q (q (q (w 0x1d420afc33706c2 0x57c3a980d9089a 0x7d61a58b2282bf 0x1c840af82fb873a) (w 0x57e3ae83370866 0x1d5c25e87a11c35 0x240c2bf817b098e 0x85403c81b70372)) (q (w 0x2921e8c75d0e6e 0x21d40af47a192c2 0x21d63098ac690bb 0x1c844bacb9503b1) (w 0x114c213890d0ebe 0x109e1b0833710ba 0xe4c3768c250e0d 0x21743aa843306e6))) (q (q (w 0xcdc21380c502be 0x16c048813c818b 0x1f8c3af415f9c6a 0x10440af8a75084f) (w 0xe4c67184290892 0xcdc1b081450dda 0xdcc062849d091a 0x2b6a0afc7070866)) (q (w 0x57c3aa84a70946 0x1f5c3e5415f86c2 0x338c7038363084e 0xd8421984a7088e) (w 0x109a062c0c5066e 0xc7422983b50f96 0x10cc062839d149a 0xbea062c15f066e)))) (q (q (q (w 0x57c3ae80c50946 0x31619b84330e42 0x1c8422481f519c5 0x3643a883370866) (w 0x1d520afc0c50ea6 0x111451e41f5889a 0x16142ad870685f7 0x127414886130c16)) (q (w 0x57c3ae82fb0eaa 0x1d441b0843306e6 0x57e062875301b2 0x57c3af8c6d03e9) (w 0x3143a980d90ea2 0x462062c43306e6 0x9603580a3004a 0x2672035c6911b7d))) (q (q (w 0x273c53640a38972 0x11fc2428ce282bf 0xbee07e86e283eb 0x102219bc455188d) (w 0x9da12fc5c704be 0x9c1e54361846e 0x302214c171057a 0x36e42ff40c18a0e)) (q (w 0x17ec1aa830088a7 0xba2251c45f06ea 0x129e18083090086 0x156e22f8375092d) (w 0x7622c2c0811311 0x31425745ff8e42 0x34c50547cb8966 0x2176246840e8faf))))) (q (q (q (q (w 0x107620e80b51681 0x16542cd86130ad5 0x26262e7895a8b2b 0x9e403b89950dd9) (w 0x27044fb8979022e 0x50a4cac455007a 0x1bb4048899d9a0a 0x464089807701ca)) (q (w 0xb5465886ec93ef 0xa4072830513f6 0x27dc4ca8e1100e2 0xdcc49b499588aa) (w 0x2654527849b0dda 0x89c24684110782 0x49249bc70710ba 0x115439081030122))) (q (q (w 0x23fc3af499590ba 0x9b40838cc504c2 0x23fc49b874c91ff 0x217642e807f132a) (w 0x1dc01e821113f5 0x1bb420888ff8782 0x2176246870710ba 0xd8c2c382071125)) (q (w 0x29419d839d0f82 0x14c20445878156 0x89403f858700ae 0x246c22a88ff0dda) (w 0x12342e78721076a 0x104442e875d0e0e 0xa444c14053891a 0x51437684870206)))) (q (q (q (w 0x100402b899c8b0f 0x24de1788ad090bb 0xed44caca990ea1 0x76c4c589bc93ef) (w 0x1d644eb8c231b5e 0x27c452789f7126e 0x1ec081840108aa 0x8941cc80aa937b)) (q (w 0x35540bd878b0eba 0x293c376809100fe 0x24dc22a81f50eb2 0x1cdc4fb81030802) (w 0x7d4410478b937a 0x1bb4055839919c6 0x11544ce4821949e 0x89c410805b00ae))) (q (q (w 0x16c028805705da 0x20bc5d584189043 0xe1411d874d09e6 0xb54410875d0efa) (w 0x2aa11dc2f10eb2 0xe1c3ae86ed0456 0x1ec183886f06e6 0x15c16a823b0e6e)) (q (w 0x3fc133423b80a2 0x1d1a20cc5d7047a 0x10123a3c22b0c2e 0xf642d582b31ace) (w 0x1f2a410c3b507b6 0x2b24cec4730c2a 0x3846af49bd8456 0x282e22881f493ef))))))) (q (q (q (q (q (q (w 0xbea52cc44b19c5 0x8a43ae42fb8206 0x29b60568737070a 0xb54030807b0602) (w 0x1bb417d84051042 0xcd41a082c913f6 0x1d541ec82b30b56 0x7d41da83db0e0e)) (q (w 0x29b2410ca0b08ea 0xc0443186ed06e6 0xbec018803513f6 0x16ac6f3840305aa) (w 0xed4159890d07b6 0xd641087070eaa 0xd601a890d07b1 0xd2505c90b0bf9))) (q (q (w 0x2b241804a6d889a 0x379c15982d514eb 0xd453683db07b2 0x1e2a01ac821076a) (w 0x1c1c01a89f70476 0x101411d89f68f17 0xed43c5874d0bae 0x8ee3aa8707006a)) (q (w 0x1f9a352c6170d49 0x24844538a95082a 0xc9c1f186a50eba 0x24dc3ac84b9091a) (w 0x8ec6c685db0eae 0x27dc18b83b50626 0x40c4fb423b806a 0x220a11dc0350476)))) (q (q (q (w 0x2086671878b8892 0x40c2008ae905da 0xd41da89f703ea 0x40c20040358476) (w 0x76211dc30105aa 0x50a02fc10300be 0x1c840ec8093051a 0x89409a80a49107)) (q (w 0x220c17d80870266 0x17e390805f13ee 0x112467182251a31 0x27ec376805f018a) (w 0xc0416a830900c2 0x102c3aa8c890e6e 0x343a536c0350e0e 0xd7c02f4ab58892))) (q (q (w 0x338c04a80a7018a 0x1dc3768061156a 0xbb402f4ac78e0e 0x4f4090812d0dc6) (w 0x21c17d8061012a 0x4b638380770dda 0x48c4f485ad0861 0x2b1c0968ce30892)) (q (w 0x4b653682b3076a 0x2441768cbb0279 0xf4c4fb805f0206 0x18403b86ed025a) (w 0x338a096c0350e0e 0x10242da878b07ee 0x51407282d50dda 0x4b408c8115060e))))) (q (q (q (q (w 0x1d5438383b50e42 0x19a2096c0350816 0x50c4b1827903ae 0x25401581db10f2) (w 0x338c0c289d71846 0x16d42e9878b0eb2 0x39405e84090e9a 0x1d408a82d50dda)) (q (w 0x4b439b807b13d6 0x1d5438383b514da 0x492096c0350816 0x29a092c09507f6) (w 0xbec08a808700c2 0x29840ec40a781ca 0xbb4371808703af 0x29c09e84090242))) (q (q (w 0xed43908095024a 0x4f21e9c0350e0e 0x338c09188f5014e 0xdcc383872107a6) (w 0xe1c37683850eba 0xd42058755025a 0x2ad465b8ce2814f 0x2040648225010e)) (q (w 0x2b8a096c0a705f6 0x287c30c413d828a 0x2ad44cf8ce312c2 0x1bb4096826f010e) (w 0xfe405e82fb027a 0x1c1c1da872101ca 0x1d5405380c90be6 0x32ea096c0350816)))) (q (q (q (w 0xf4e0a1813f012a 0x1bb41fbc721080e 0x102c3aa812d027a 0x8421fdc707006a) (w 0xe1c4fd8307008e 0x9e44b386a0943f 0xc1c31983d306ea 0x434000804701ba)) (q (w 0x4944104a6d8162 0xc1416a84090b6a 0x287c3768a6d0422 0xfec086810b18fe) (w 0xf0439080a7025a 0x102c3aa8707076a 0xd5442640a7806a 0x27c43fb83070eba))) (q (q (w 0x124424a84370732 0x1f8c2f680a90e9a 0x78404981590bb6 0x1c8408b81d912c2) (w 0x23d405241258112 0x2243908d1b025b 0xfee08c87068423 0x23ec28f8ac50eb9)) (q (w 0x1b8c16485db0bda 0x22422881330242 0x2c178875713ee 0x1e82410c0a70e0e) (w 0x208417a805700a2 0x29c04483130e42 0x1ec02f87369043 0x220c072812500c2)))))) (q (q (q (q (q (w 0xd420587550e0e 0x17e41080a708a2 0x10cc2d58a0913f5 0xfec064849d14a6) (w 0x1bb40a28077070e 0x1d5438383b500be 0x27a202fc0350816 0x29e15982ff136e)) (q (w 0x1c84092c08903ad 0xfee04880a883af 0x1d62410c39903ad 0x23ec49087570172) (w 0x7d4410875d0bb6 0x17c22a8a4f0dda 0x1c1c01a840b0eaa 0x1d5c29c896c806b))) (q (q (w 0x16b42e5860f172a 0xc404089e90e6e 0x56437180a50e9a 0x4cc0ec81210126) (w 0x1c842e78291090e 0x17e4fb80350ebe 0x1d7c0fac40b1339 0x258402f4821806a)) (q (w 0xd43af85870e42 0x17e38388210eaa 0x22404382fb07ed 0xd43af848700be) (w 0x20843aa81450dda 0x179452f405f8e0e 0x220e1488cb887ef 0x184c3ae83850a42)))) (q (q (q (w 0xd2c1fa86a092db 0xed405783bf19c6 0xd43af85cf0e0e 0x22fc1a58ce2815f) (w 0xefe3af88851236 0xfd62e582cd13d1 0x1b8c1fa896d0ead 0x184c3ae8385015e)) (q (w 0x1d7c02f85cf0fd6 0x27dc4108755006a 0xd41f183be815f 0x1d743098556877f) (w 0x1d5402f8291077e 0x1d7c2f28ce31042 0x1cda057c0af006a 0x39402c80531332))) (q (q (w 0xefe38380350ebe 0x1bb41b989610155 0x1cdc03d88ff14a6 0x17402b805100a6) (w 0x2bc56e83bf0812 0x17c2e783b50e42 0x1d5401a875f0e0e 0xdcc42440af9042)) (q (w 0x1ec47f8a530dda 0x15c02880530e6e 0x2b741df840900ba 0x1d7c38385cf076a) (w 0x16b443a4053806a 0x27ac431875d014e 0x17c01a875f10de 0x17638388210eaa))))) (q (q (q (q (w 0x79c4f78359155d 0xc1c2bf857700ee 0x1d741c285211236 0x173c390805d12b6) (w 0x1d5402f80350ebe 0x1c1c00587571042 0x17630989e48017 0xc4c16a800b05e9)) (q (w 0x1cdc10886ec8017 0x45c4cc813d00c2 0x2c204870701ca 0x173c1da80af00a6) (w 0x1d5401a875f00be 0x10fc21b84871042 0xd43af88210eaa 0x2214671400b8866))) (q (q (w 0x29e0818ae680a7 0x2962057c0c70d41 0x1e40a34211888a 0x155e0688c58877f) (w 0x174430785c104c5 0x1fae1a68a7084c7 0x21261d783b119c9 0x22ac06880210ff1)) (q (w 0x141425e85149157 0xb540db817b074a 0x6a464483050ae6 0xcc1a448ff80f6) (w 0xd2644481148067 0x19aa4b6cbe117d1 0x5e428f868d17c2 0xacc0ad802b09b6)))) (q (q (q (w 0x37cc5358178933b 0x26de01581df098e 0xfc41f585a319e9 0x2e14248811693cb) (w 0x36436449f781d2 0x1e6c06c878e9413 0x16042c184aa943f 0x1b1e09486c68b03)) (q (w 0x24fe2ea82f1127d 0x1e62399c14b0e65 0xac6534a5981b2 0x197434682c50002) (w 0x373a535c67b0cd6 0x41c4984a6d8baa 0x29c606c873e9263 0x180c1354aaf8e7a))) (q (q (w 0x5d426f45c98b92 0x12f42ea8b988c07 0x2b1639986c70346 0x185469b88d70c0d) (w 0x68c02d85d50516 0x103c3638ac50e66 0x2b163638ac505e2 0xd1c1a0833b0065)) (q (w 0xa9c1034345868a 0x9840ec855f0c0e 0x1ccc2ea828b1a6e 0x2b1e02b805b0346) (w 0x2b4a215c5c70855 0xbbe0d185d505de 0x108e1d584390845 0x2b26222844b154d)))))))) (q (q (q (q (q (q (w 0x2b46077887f07d9 0x1a0c14182731665 0x281c24e865f0222 0x17d40f48b7505fa) (w 0x9ce418845d1716 0x133e15f84cf0611 0x1f92341c5a717f5 0x31da4a4c9491612)) (q (w 0x1f4c12d8e110092 0x18b2569c0ef173e 0x1ebc24d462d8b9e 0x9623d7cbc50932) (w 0x1cda56dc257140e 0x1d5c2b98c091196 0x1140238a8b060e 0x46406680d312de))) (q (q (w 0x15ce29c824b01b2 0x232a545cc8f060d 0x5ec39b8c4f0ae2 0x2a3c2828bd10fce) (w 0xe9c2e18c63171a 0x15b408280bd0b8e 0x115429c85d7091a 0x1df42b9811695c7)) (q (w 0x1f5c1e645738ada 0x1d7c3f388d48faf 0x1d5408a80e51746 0xf2c2cf83a7082e) (w 0x1c1c1e08dfb01b2 0xbf41bf82d905aa 0x1882573c38505f2 0x2b9c66b80cd01a6)))) (q (q (q (w 0x1c1c1bf82f90fae 0x183a069c2d905c2 0x1f5e2ec859d1212 0x189c42782b90869) (w 0x151c474866d0656 0x8dc60f89a88573 0xa1423082b907ce 0x22c416e82690bea)) (q (w 0x1eec1d782b8850b 0xa1413d85f91062 0xc02142c2dd1162 0xd741a88531057e) (w 0xc2c61844358d3a 0xd6c369866d086a 0xd442678dbe886b 0x10d4427832b0d3a))) (q (q (w 0x9f433686930c4e 0x3cc1f382b904d2 0x2cfa15cc3b101b2 0xf9e195884f065a) (w 0x10d613481f10fed 0x1cca0a5c14b15f5 0x184c56b44cf9252 0xa3e30a828e8beb)) (q (w 0x2d82484c05b1c15 0x17946fe492988ea 0x1fd608287f495af 0x1e2a270c3b509c1) (w 0x12241b7478b876e 0x2b9e1758d2486df 0x13fa1dec5d30779 0xb5c67b44ff8512))))) (q (q (q (q (w 0xf1e15d83c695f7 0x3582547c5d5151d 0x172c6cc436586ca 0x1fbe03d87ee9613) (w 0xbda40ac5d71029 0x6a470d42f791c6 0x89c13681c291c7 0x18442f28d9a9647)) (q (w 0x2cfe2238de49667 0x255e2e8893912ad 0x13f24fec94f13f9 0x22762e6860b113a) (w 0x4845b0c00f0d8d 0x33342d44b8d8246 0xc4423084529733 0x20fa2f0c5e10dbe))) (q (q (w 0x213a5d1cc5d03be 0x19ac35a884d0886 0x2fd65f4884e97a3 0x1e1a5fdc5dd0999) (w 0x3ac5e04c0581b2 0x299a604c119022e 0x2f0463c4a6786fa 0x302403880670c56)) (q (w 0x307e29089b89813 0x2b724e3c9c70365 0x2bba612c5cf08e6 0x251447b4aef81be) (w 0x175c3b5494588ea 0x30c655d87e6984f 0x50c1b882030ac9 0x12b2101c10305da)))) (q (q (q (w 0x325a176c39108e2 0xcbc6db456586a6 0xd441a787f698b3 0x7a40f884f298db) (w 0xc1c0bc830498ef 0x31e62408d3882f3 0x379a4c9c46f1325 0x111c2184c8f9bea)) (q (w 0x13ac3fd4c978246 0x2364143822c9973 0x1822116c28b0552 0x18aa143c5e50902) (w 0x15c10348d982c2 0x68628381a1074a 0x276a451c03f1145 0x2f426a49db8c26))) (q (q (w 0xeec2e9847f0812 0x145e28b83cc89ab 0x110621c8441137d 0x32ee0898db30231) (w 0x31721a3c3470a6d 0x10dc3f145378a5e 0x333622e8434998b 0xbec672c9611475)) (q (w 0xa4467183d3012a 0x114422486ed090e 0x1c8402f8145018a 0x17e01a875f0e0e) (w 0x256a1e9c29100b9 0xd43af85cf0e42 0x1d7c24388550eba 0x17e005805f006a)))))) (q (q (q (q (q (w 0xb0624b82c10af9 0x270206ec0dd1765 0x1d407680e9193a 0x1cdc376886101b2) (w 0x1c843838a4112c2 0x371a430c2090ea6 0x17644544a418b46 0xcc442b85eb0e9a)) (q (w 0xdf418383010046 0x1b5c36c867b087e 0x1d7c22b845b08aa 0x7840ec433188ba) (w 0x284267bc72119eb 0x14e4279817b1a6e 0xa5c48c80e508aa 0xb7455e874d0ba2))) (q (q (w 0x284622e875f0e0e 0x22a42a6851d1a6d 0xa5c67b8a110662 0x2af448c874d01ca) (w 0x115438382dd0eba 0xcc622e875f08b6 0x19ec063837d060d 0xcc452086d70db2)) (q (w 0xb7422e845b08ae 0x1f8a198c70716ea 0x15344b2851d892a 0x197c36e802913ca) (w 0x1a8434e8aab060a 0x1fac1be87ef03da 0xebc59480ef09da 0x1eec1f889130b46)))) (q (q (q (w 0xcc616e87070662 0x3641f3854518e9 0x168c16e84ed075e 0x31c6b9830693cb) (w 0x153436b86d90cf6 0x19746818b828a9b 0x27ac01180670c3e 0x15341a88c01060e)) (q (w 0x1d744f2875f0c22 0x7b41d883af0eaa 0x168c16e84f109da 0x284602f875493cb) (w 0x290602f88210ea9 0xb5c2f889f71979 0x1ec1c2886f1b62 0x29043a9852103a2))) (q (q (w 0x2eb20e8ca890ea2 0x27de2e688fb0bb2 0x1d644fb89a10ebd 0x74638381d10eaa) (w 0x6ae29081ab1509 0xb745ba8be117b1 0x185458749f798f6 0x17c45387550bb2)) (q (w 0x27dc3a985cf0016 0x1c1c44782b70ea2 0x5945bc875f13ba 0x14f429c852113a6) (w 0x1d62005c1d10356 0x59629c855116fa 0x18445998a3d1519 0x2f3a0d5c00b0eba))))) (q (q (q (q (w 0x2dd463d8949146e 0x1d7c0d587590ef2 0x2c3ae82510ea6 0xc342818cbc8357) (w 0xc224fbc62b0bc2 0x25ea281c2b70a06 0x45423080b317d2 0x27dc6508b850762)) (q (w 0x27ac64482df057e 0x1ec28185e10bb6 0x25ee16b89f4857f 0x1bb43af821116d9) (w 0xdd41bc8c6d0eaa 0xfac1d786a10696 0x1d5423081aa86f3 0xde41a78bf70d42))) (q (q (w 0xc1c6fd800b0eba 0xf8c43182b700f6 0x18cc06e86208357 0x3645b98a370356) (w 0x6ae16483d881bb 0x323a1bccc510961 0x1cc431549f58b62 0x159c449860e8e63)) (q (w 0xc442988c4e8acf 0x15bc62e49f78da6 0x11742ed8b4b08a6 0x126c4f6869d0dba) (w 0x10dc22e85db09c6 0x2a72520c7e3087e 0x21842124a8d8b96 0x2d2c29c83e30e42)))) (q (q (w 0x29040a286ed0ebe 0x27ac39b44258ebe 0x66c3e8826a9483 0xfc40728a410a16) (w 0x159463682790a72 0x118c2ea82690fee 0x2c3e1cf875c9483 0x165c41684131479)) (q (w 0x23c43f1851f0666 0x14e4344827f04ea 0x114c21a87f70dbe 0x1d7430b85db0e42) (w 0x16f3 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,10847144930335655264275),(3,220453289377796),(5,62129185390633),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,657604719426961424),(18,2951623180726640427013),(25,4949492320208892375097999659401384),(26,118211795214388),(27,73752592523266994365309061),(28,9003002018649834406021),(29,139649050722388),(39,609136625549358436972127133833),(41,1148535016793931828),(46,1148550411634589886),(47,118211794968628),(50,391835709717291015),(53,14647165200672978731078),(55,238713322386694149),(58,436871705521192977),(62,31133049948863736154619920),(81,62129320009796),(83,9076798001593970188423),(87,3320765255821773914121),(92,1040457422434115636),(94,999917328870719671),(96,1085494519158989007),(97,8191282214715092287632),(98,14832771124),(99,218254735982601),(105,4169428078154658406452),(108,712789),(110,3726634154543307628569),(122,140749770662050),(146,1085481873164222609),(148,80273342496881),(150,792722604590989448),(152,6715272442052010745876),(155,1004423673317326988),(158,53327991848977),(165,89618654216292),(166,10847144907794660253702),(167,131399223705680),(168,218259904036963),(172,999917327058485393),(175,463924641380319239),(178,9408924976500485840948),(182,88255311515560969450618884),(183,10773348923201055662084),(184,10773348927599370608644),(186,11275640964),(187,5192893617573409778599405383106694),(188,11953940565910712549380),(195,8560325201819108827188),(198,17531416839961858464342022),(199,628947897750361596845895303334),(200,30829600855720029130375172),(202,78624141508624),(208,596759038545247553771170816135),(210,819750800968704134),(211,1035923583082487942),(213,8117540287063461625989),(216,21103786592985056144139077716493352964),(221,3210048751038498021398),(232,508962839764303913),(233,220455974060076),(235,1085481873164083252),(236,1425570),(245,30239925592079),(247,3318039),(250,1148541614467751988),(251,12819243173),(252,1144046262788145329),(256,122056663548051),(257,5152326320067807220812740979441799),(258,21442624430087),(263,119687825367244666030006296),(264,1013431426489106484),(273,1085481871150817416),(278,633902378211994182701259489424),(285,8191327264453113282628),(287,596756922851204205277697343615),(294,8560325201821860618292),(295,508960090381574231),(296,1085491219684565044),(303,74357129229051205103542439),(304,855785096552431766),(305,77077802650515278864507046),(308,8523595838),(313,16118755645998668210913997091632128006),(314,884795),(320,12818825270),(322,4685972950911551987756),(323,1153061708849963198),(327,140202833731759),(329,3542202753600629342279),(334,463918594066292761),(338,9003074085041039229096),(341,887298196832829572),(342,896305396087570564),(343,950348591616016516),(344,124804368744580),(348,21103746003407049088184862992465494039),(351,172882053656833600739450766498611484499993),(352,5172633493306766826251792895574064),(353,5192928277476289010412361116713001),(359,116561924366468),(360,125358017388676),(361,125358554259588),(370,3984902086773780627500),(371,8449613206687674122437),(374,8302025743849005637777),(375,9408879933364500881543),(377,117661570228358),(378,126457663250566),(379,77077507516135193789915270),(381,118207634505780),(392,224306412503116),(394,923326993851793540),(396,4685909891719534927897),(397,932334193106534532),(399,62125561405457),(400,986377388634980484),(401,572024229798355023),(402,119860593524899),(405,6241755206),(408,504459789624598580),(411,972895730301067359),(415,1099005867796832419),(418,9003042556543501664397),(419,15906668685),(420,756683903913345044),(427,38387453479846891496267846),(429,224854020571180),(430,69826572378191),(432,549473243359535130),(434,7711671372398875426978),(439,1148536116372553878),(444,77379554481075710623146066),(445,119688342123799251673104425),(449,508967237811183693),(453,549493036447842323),(463,132506252140713),(465,118478493705750165850341382),(466,1071984270166769830),(468,74357830281905344559308966),(473,14351972260597132320786),(478,8523395679932774629508),(479,1297059234885861385),(481,1751951388109856789),(483,55531511914532),(488,594283158466537169531852718097),(489,140203907670238),(492,990910679573102740),(496,34088551882774),(499,8523456582),(506,8449599695888791535749),(507,633902378211994207992644591822),(509,936845489248239751),(510,14966907031),(512,999917878962077846),(515,1564834),(524,968375087236694163),(525,3542193743102302847003),(526,28715161434176124608938005),(527,495452588557656105),(529,51683154108442),(530,76775312765503070368333849),(531,17046405172),(532,88255274563533723457126437),(533,9002984002601520496819),(534,120409275154574),(538,8523595823),(541,47833319546887),(544,33853465142953269151776784),(553,110621398517234025747955790),(563,572024780225306694),(581,76775054650753708889129102),(593,572024229395554372),(595,12027736550504988786756),(605,213861857525859),(612,972894630654484501),(614,8188059739),(615,127558852305022),(616,121510330744965),(617,8523409190731657134287),(618,70126220951344472684806312),(621,1062977070777794724),(624,8449622213886928781460),(631,62128581623854),(639,122060220588186),(641,6778626056),(648,3959857188),(651,414377900196921350),(652,572019281995743291),(653,1031445275444158597),(654,69825498587169),(657,382835108136296470),(658,15436669071),(661,3099300731501378945030),(666,16108069068),(667,8523653165),(678,2555860942179922658157415312334866),(681,999903581753786513),(683,1769943792292634630),(685,69825498677327),(689,118209782366374),(690,8523472967),(691,5172623587974540044265836049186978),(692,1144046262788145326),(693,1144045712428351662),(697,3711995428394484138304366845304840),(701,4169450593401734242312),(704,72846599242925462586622168),(706,936845490858893445),(707,77076953708423584493608985),(711,14647264289761727758386),(714,596758434119235748101247860910),(740,42374132442593672587594867169939472534),(752,123315119578146137243762764),(755,59380138156052),(762,17114734799),(763,628947897750361596845895565510),(767,1425460),(769,73753182891143743201935492),(773,1153061708313116862),(774,113260906021007),(781,213856219611140),(782,122058542596243),(783,216055242866692),(784,218254266122244),(785,414377898519330836),(786,213858904293420),(787,222652312633348),(788,3320765255823988736044),(789,224851335888900),(790,1148541614467752086),(791,9261373541367915528358),(792,14315051716762860142596),(793,3252501),(795,3318037),(796,3186967),(798,3252503),(799,9408924972111030304974),(800,609133602644441458769637146649),(806,3318049),(807,3350817),(809,3219749),(810,3252517),(812,3350821),(813,3186983),(815,3252519),(817,3350823),(818,216057927548972),(819,14646976032994075500562),(820,217707194990636),(821,213861052039244),(822,222105241501740),(823,9408695262688423854230),(828,3350833),(829,216060075294796),(830,220458121805900),(831,3187007),(833,47832447213575),(836,3350847),(837,1787976885586771972),(839,3219781),(840,3252549),(841,3318085),(843,14966317166),(845,3252551),(846,222657145061452),(847,14647120165776485146642),(848,217709342736460),(849,14757800630218742456338),(850,1085491219751674061),(851,756685010740740136),(853,67625804152854),(854,224307217989731),(855,216060880781411),(856,222108194734179),(857,3187055),(859,3318109),(861,283758665985802284),(862,3318111),(863,1026900988382969956),(864,162184005533772),(865,954843394345042004),(866,1143994578694602878),(867,131951194325124),(868,963850593599782998),(869,819735405523927094),(874,1035908187637710950),(877,80273342496792),(880,1008886589873487968),(881,80273342496820),(882,1040435979876753558),(884,454910295165706265),(888,62129185398829),(894,222852783928994738480156295172),(901,9003042556542897651821),(907,1013428677709955220),(911,70126220951341721758015622),(914,8449581680389629706388),(920,15089828483055858368516),(921,1966243),(925,55529901039657),(931,1085498367919530129),(935,1955562061586669551620),(941,55531041890345),(944,1955562061588078952454),(950,67627347927078),(953,8560329707622524969126),(954,9261364524271848161428),(955,3691421716),(956,126449676247092),(957,14352138881137014849580),(958,1080990362929848372),(959,55531041890329),(960,1148541614467514530),(965,137453853434069),(971,72846267147480135132151849),(976,729662863757639816),(980,1004359347591372841),(983,3579091720553550413856),(986,1013430876867567824),(987,6510190624),(989,56631157776466),(990,29319956398883712532529156),(991,7583998029),(992,17114325154),(993,69826572492892),(994,1148541614803321040),(995,46732801359897),(996,46732935602201),(997,1153045214564909108),(998,463909248217432086),(999,56631157776406),(1000,1071984270166614182),(1001,391843406298685460),(1002,508950742586228783),(1003,77078097798420454123036742),(1004,67624126308374),(1005,123710025072692),(1006,51682885394454),(1007,55617081717384836699832340),(1008,9408839395470833500310),(1009,1040476),(1010,60480052568134),(1011,3542202753600629358668),(1012,140202833838296),(1013,56630687965263),(1014,1148519072331514006),(1015,3800470679780029833225),(1016,1148519072331612183),(1017,101708449775640),(1018,118209849516210),(1019,8523726942),(1020,30240126828564),(1021,572017632124526614),(1022,8560320698775009263749),(1023,8523726910),(1024,1148550411634647206),(1025,3172948079714691497988),(1026,30240126607365),(1027,140202833264782),(1028,55528894136325),(1029,30238717452295),(1030,14295687315),(1031,69826572435535),(1032,125351909761048),(1033,1107986675685277846),(1034,534855083744675554286755438690),(1035,56631627382820),(1036,1044962119425269896),(1037,572024230469533743),(1038,382835107867820037),(1039,55617339886213690410459230),(1040,123709488275508),(1041,118209782292646),(1042,572019281996062807),(1043,968375085894385718),(1044,7584129116),(1045,50583239565332),(1046,33854018585810625662386222),(1047,69826370822199),(1048,51682885427219),(1049,3136320334185749331972),(1050,31131979875570177766735876),(1051,73753330478608783041462468),(1052,9002970490152766119957),(1053,1941626),(1054,5172623582532897940802930366758982),(1055,3691421732),(1056,178676679950412),(1057,7584129060),(1058,572010484829143110),(1059,34088551882790),(1060,279800746077583395805943111686),(1061,454892702644117542),(1062,4169455102501000265774),(1063,8523710556),(1064,50583239294981),(1065,1080989267109191734),(1066,62128917282848),(1067,1787976884513071108),(1068,8188207149),(1069,140749837828258),(1070,8191327264454120366132),(1071,77380144830941917630300322),(1072,117659623235636),(1073,38487470710809),(1074,27204041017110587913723908),(1075,67076383940677),(1076,55528894382121),(1077,495452589698506793),(1078,508960088904769543),(1079,508960088904769561),(1080,382836208453320729),(1081,1080956276055875624),(1082,1148555360108077278),(1083,62128917102660),(1084,56628540219439),(1085,59379802611732),(1086,7248584772),(1087,753747),(1088,6510256196),(1089,77078245480477026371338320),(1090,17114554581),(1091,382835108740366361),(1092,92368640614409),(1093,69825297104947),(1094,37936708091909),(1095,62129320009813),(1096,4827785482278566801817606686490711),(1097,16845750434),(1098,1148553160883396798),(1099,7895855029175781105673),(1100,9002997515050207035540),(1101,1013422079700615318),(1102,5192928279894509769247105644683286),(1103,30240126844950),(1104,9002984002601855197205),(1105,47832446869511),(1106,604181237950323938583386914886),(1107,67077793423452),(1108,1148555359906676919),(1109,247727118711201797),(1110,454892702577008665),(1111,55531511652393),(1112,56630687752199),(1113,122058542530583),(1114,73752592523266994364391474),(1115,454892702174330905),(1116,9371909852130196578344),(1117,75566940623001156706558099),(1118,9076811516241478590614),(1119,4649007398023202455628),(1120,123709890871443),(1121,8117540287056481525801),(1122,9002984003701568995476),(1123,62129185398825),(1124,9445818464106941358256),(1125,26391030841369),(1126,60480052420678),(1127,495452589698629654),(1128,62127104794641),(1129,1044962114592628775),(1130,572024230469492830),(1131,140203773452450),(1132,15089675365617135403014),(1133,105007051874326),(1134,9076811514592278274246),(1135,1148555359034204343),(1136,9445881521099733999806),(1137,9003092097782495125521),(1138,60480052568102),(1139,62128917086216),(1140,38387490413869084560539692),(1141,6789226047682825166935),(1142,8781695141208258961583),(1143,1153022671958966434),(1144,16174686370),(1145,1085491217603944610),(1146,10872823951),(1147,1153045214162247888),(1148,9445818456959042117839),(1149,8188207205),(1150,609136323133165828765366542398),(1151,4990067045656777078623250455797785),(1152,73753330465096333415448740),(1153,62126970511368),(1154,8781690611216795689105),(1155,56631627538470),(1156,126458401448087),(1157,56631426015279),(1158,1810559),(1159,9002984002601855647871),(1160,1148519072331612326),(1161,56631157776422),(1162,8855473099851636269140),(1163,1080981565830127687),(1164,56630687973398),(1165,62128917299232),(1166,13355319304),(1167,212951378718396210410770571270),(1168,69826572509278),(1169,609139043474784617235405987911),(1170,77380661366797577248817318),(1171,604181238024403641153798479893),(1172,123709488275639),(1173,8892371100950437871782),(1174,604187283169807904525403889681),(1175,62129655119889),(1176,8523364137141049639047),(1177,60480052453414),(1178,999899733463056529),(1179,8523368657784918950023),(1180,140200551833762),(1181,9445818464105330507885),(1182,6375989316),(1183,8560329705974398378119),(1184,4685981960860659458085),(1185,279805279438555332391464910852),(1186,1153045214162247885),(1187,9408924972660718698658),(1188,110621361578704934185582662),(1189,1080943078694789144),(1190,8781650092566125265041),(1191,1148550411634221218),(1192,8855473062466562695209),(1193,508960090381459488),(1194,9076870068535266418886),(1195,9445881516150320717986),(1196,77380661402821421431185430),(1197,1148553161084747938),(1198,8254824468),(1199,6174449684),(1200,11879596177),(1201,1787959290313760772),(1202,22542136057876),(1203,69825498669118),(1204,123314603001751481291939888),(1205,572019281996030039),(1206,267424066136799147540685094982),(1207,3173083187703512612868),(1208,633902378359595112352035946518),(1209,77380661294669605875671081),(1210,1148555359436914850),(1211,604183655986736918782690312340),(1212,34088551653395),(1213,53332153065480),(1214,572010485097603104),(1215,47834124582919),(1216,604183656060532902276514807956),(1217,999903580948406407),(1218,463924642386993193),(1219,26391030824985),(1220,1148550411030552738),(1221,69822679752751),(1222,454910296977645593),(1223,391843407506776071),(1224,29140346839060),(1225,1153045214363582677),(1226,116556756164660),(1227,8265141262350884061334),(1228,22542136057878),(1229,572019282331623504),(1230,315820087682466624633307141506049692442661),(1231,140749837713553),(1232,8523751525),(1233,1026937271796768852),(1234,62129789739056),(1235,62128917225504),(1236,53881573171255),(1237,753723),(1238,9408965508355497582782),(1239,508963389318750249),(1240,69827176046639),(1241,9445818447610508075117),(1242,633898146602546530435076145214),(1243,4132561611055247695909),(1244,59380406648917),(1245,972895731106496695),(1246,1085481869137510536),(1247,33853465129440271045066768),(1248,3099287203109908037636),(1249,167681563672652),(1250,30239858483222),(1251,2029367053930694230052),(1252,6778691661),(1253,5704917069),(1254,9408839395470833008723),(1255,56631425687559),(1256,56631627227183),(1257,59380540940324),(1258,56631426277455),(1259,463901000940683289),(1260,105007051849766),(1261,9408924972660920287408),(1262,59380540940356),(1263,96114288681857373186736174),(1264,51682885623830),(1265,508963388110798895),(1266,33853723410882199613243417),(1267,56631627014151),(1268,9003002018100078477460),(1269,43985163067417),(1270,572024229395554336),(1271,6778396717),(1272,69825297080375),(1273,4021845122763840700453),(1274,74357977846845786507894990),(1275,123314566121771383975936044),(1276,108312969494662),(1277,53330877554705),(1278,77077913376038260135559330),(1279,22542538678277),(1280,1837521980321570894),(1281,1026940575633997924),(1282,6174416941),(1283,10847144917140509089798),(1284,963850593599782997),(1285,4686022494356817854511),(1286,53332622827552),(1287,1013429776952729652),(1288,123159732461620),(1289,1153061707440439407),(1290,38387527302855832113430532),(1291,572024229395554366),(1292,1144011620587798544),(1293,1148555360443703518),(1294,62129185660948),(1295,139652339761278),(1296,1085494518219399313),(1297,463926291520200745),(1298,33853944789827131569438764),(1299,33854018585804027250196524),(1300,53332622876704),(1301,753755),(1302,8892375605650314944687),(1303,981902380337037398),(1304,9408947493957323702462),(1305,9076798001594171441302),(1306,6107603012),(1307,55530035027973),(1308,999917878961684551),(1309,936845489248256133),(1310,1085491219885858868),(1311,1153061707440390306),(1312,596756921153716373300646936601),(1313,1824027674583752780),(1314,1783495277937418316),(1315,1004420928631717972),(1316,1148536114828992690),(1317,62129185620016),(1318,1080987069898653895),(1319,53332622385169),(1320,14462706768234515324934),(1321,609133602644441458769033109512),(1322,1013431426489106595),(1323,8301958167859664355464),(1324,131955757547605),(1325,968374535333118004),(1326,30527516988283608685920260),(1327,633902378359595187678180262094),(1328,1085481871150817420),(1329,436893149622231072),(1330,53331616104480),(1331,53332018831392),(1332,6778798157),(1333,16949685410072639938180678445359767560),(1334,1040435979809603719),(1335,2089231806845254059076751080964100),(1336,117659019157544),(1337,311994743623349231121865490508),(1338,8302034753247349620804),(1339,8412683654553561759844),(1340,454914145603756037),(1341,131407076188294),(1342,8214690355266556165292223898001429),(1343,3320796782121629925382),(1344,455617247499249272407791951942),(1345,8154397711225463095432),(1346,62129789771824),(1347,7584129092),(1348,7584129109),(1349,549501284395827208),(1350,8892393620049025999012),(1351,72544330867513709645316279),(1352,74357424381469331744276614),(1353,123709488275664),(1354,62129319985231),(1355,56630687957060),(1356,8523620437),(1357,62128917299292),(1358,9003096605238333579428),(1359,824251100920053800),(1360,9076770979996407218326),(1361,6778740821),(1362,1013429776952729733),(1363,981897982156013608),(1364,391843405828792327),(1365,28413077566733106960080900),(1366,161084493905996),(1367,117661972627496),(1368,9408965508355497320610),(1369,62126970576913),(1370,120410818642060),(1371,55531511914516),(1372,53332421566496),(1373,52232909922324),(1374,391858252256043033),(1375,9445881516150320775343),(1376,1153061707238989974),(1377,9445818456959444811921),(1378,631421964108148023626810146948),(1379,9408920468509389414535),(1380,8302030245798761267240),(1381,9445881514501254799550),(1382,9445881516150522241214),(1383,8302025743848468627606),(1384,423388948346626073),(1385,3210111805282712813593),(1386,1153061708313141438),(1387,1153061707440677047),(1388,9076770979996205965462),(1389,88859811125191751070040070),(1390,9076798002144061571207),(1391,72846340682231216505757705),(1392,9076838537839242788999),(1393,1557188344796157855250729861544904859733393729788748136473),(1394,70126220505415531538866201),(1395,70126220951342823417462991),(1396,1130525566757953671),(1397,69826572509246),(1398,140202833838288),(1399,1098999269854716051),(1400,1153061706366836926),(1401,69825095983174),(1402,936861434247258248),(1403,1062977070777794597),(1404,609136020754362200886062203014),(1405,53332153065494),(1406,62127104729095),(1407,1108005919353659542),(1408,1148518522240155798),(1409,1941631),(1410,13745371906055),(1411,7932955736241568268438),(1412,584376917884791657619460227240),(1413,12012920852),(1414,8188076117),(1415,1013410532814618676),(1416,423386197419933718),(1417,68010121088617062100770900),(1418,906210194089666827543739220009),(1419,8523251547150365376678),(1420,9408911461862038323398),(1421,2140043014223769698320),(1422,1837528577726980174),(1423,9408924972660920205478),(1424,38386715538020300621275180),(1425,8892375579258210533540),(1426,118478530806414892184436742),(1427,1040457421293019305),(1428,3579091732649788776471),(1429,1787975784867209222),(1430,119860593524760),(1431,423386197889835033),(1432,36875742730930105991970822),(1433,1148550411634614491),(1434,1153045214564909137),(1435,50581092057133),(1436,131957436235919),(1437,391858251249393671),(1438,9372026984761560383638),(1439,1085491220154376400),(1440,27204004159657838140555282),(1441,1153061705090981983),(1442,9261373532570748764310),(1443,60480052191239),(1444,9261373532570816012438),(1445,69826371133527),(1446,71939646596776409890603142),(1447,549493036716564530),(1448,999899733463056526),(1449,1153045214430691535),(1450,9408915964910768808070),(1451,999903583162998919),(1452,571985728915503451014106456151),(1453,53332018634772),(1454,29139474259987),(1455,508960090381033489),(1456,8855419053362740609158),(1457,7822077086474583859225),(1458,16108069005),(1459,55529028624425),(1460,454892702778163205),(1461,463893304023654407),(1462,1148550411231920273),(1463,463901001746030614),(1464,14026326024),(1465,47833453633555),(1466,56630687506451),(1467,9445746397716005175508),(1468,4563856631445290840359859711819828),(1469,60480052543575),(1470,60480052568151),(1471,391843405828882440),(1472,54432000286740),(1473,10846928735012546469897),(1474,51682885181459),(1475,4649011904371877331020),(1476,4169419075903608242180),(1477,47832447107091),(1478,1080977173958058118),(1479,88255274414892394825711620),(1480,423386197419933721),(1481,1080985416268259360),(1482,1148555359436914863),(1483,572019281996062800),(1484,302088200883787143912926838834),(1485,9408879933363896762530),(1486,1153045214564884688),(1487,391851654649405465),(1488,62128917299285),(1489,69822679785517),(1490,1153054010859307213),(1491,1148553161084690594),(1492,53332421533776),(1493,62127776063527),(1494,140204511772897),(1495,69826572312624),(1496,14757823148216879308818),(1497,391835709247488007),(1498,100616656568359),(1499,161085299392611),(1500,69826371084375),(1501,1085491220020134033),(1502,38386900045993434027507756),(1503,46733204037657),(1504,1842018978516606982),(1505,1022438075987951764),(1506,53332622811168),(1507,7859069662060277170216),(1508,30829305680793252013326340),(1509,255033179546521786635035754500),(1510,56631425810439),(1512,2576145823130181102813050780991534),(1513,161079661477892),(1514,30224768984008543076139012),(1515,1008926177124515936),(1517,53332153065540),(1518,463926292795285545),(1519,1153045214564843647),(1520,59379735519302),(1521,572013781216305199),(1522,454892702778335252),(1523,572024230469156911),(1524,3542193746401240399948),(1525,30225101070441715888963590),(1526,572024230469533775),(1527,69824827506767),(1528,1153061709118423223),(1529,631424986976148929156377723030),(1530,38387379701879445448671308),(1531,1783478785128718412),(1532,13503521126143398363185),(1533,778331),(1534,59926940893229),(1535,391847256133115929),(1536,56631426146372),(1537,4990062091780815668180820811907206),(1538,125358553464919),(1539,72846304058976641062584484),(1540,1842018980529963033),(1541,53332018872340),(1542,69825498636350),(1543,30829748429675369062522886),(1544,117661570228361),(1545,77380661380311125580972207),(1546,454892702644117512),(1547,9076870068535266394247),(1548,391843406902665236),(1549,62128782958640),(1550,9076838540038198648975),(1551,62129185718357),(1552,463904850171043881),(1553,463901001410486280),(1554,9408852906269715611783),(1555,1112515566226948150),(1556,38387490341792246518718486),(1557,382835107062530056),(1558,51683154124870),(1559,140203706294462),(1560,29017724939481407440912404),(1561,9445881521099197178046),(1562,67077793497165),(1563,34156176226718040426446926),(1564,62129789599789),(1565,314467601055266492132563820548),(1566,53332622925904),(1567,968378385838825638),(1568,1103486374659940518),(1569,855785096552431751),(1570,31131795439656287464644612),(1571,999917878962077879),(1572,1062977070777933987),(1573,463922444504588329),(1574,30225285519868054475153412),(1575,7248502869),(1577,1148550411634647238),(1578,38085258954455229361668140),(1579,69825901322327),(1580,67077793226821),(1581,508963389520125993),(1582,1040492),(1583,4169428084752600719385),(1584,33853944789819433645621292),(1585,1040432131183337622),(1586,62129789829217),(1587,314470321470447075264389660716),(1588,387338707159687188),(1589,118209849516198),(1590,8523489359),(1591,572019281593335895),(1592,46733808017433),(1593,37936372719621),(1595,56629546967087),(1596,140202430939286),(1598,9445881440274957656089),(1599,53331481591816),(1600,2089231806845364757556692634509333),(1601,222657547345936),(1602,3542036096222341898256),(1603,7933032285888549273732),(1604,43985028849689),(1605,123616465476733266517180420),(1606,283753167957860360),(1608,30831187460378296322424851),(1609,17531453724441157293981700),(1610,441403896880578610),(1611,1126023616800710866),(1612,3542202755249762582604),(1613,3542193746401240424526),(1614,26391030702085),(1615,1148548761964495038),(1616,1842020078028251140),(1617,7248535643),(1618,745557),(1619,88859811120683203371794438),(1620,252556090025577527100190015492),(1621,97314363261008),(1622,62129655373895),(1623,123616428434603792144596998),(1624,7305658333200229924999),(1625,490917101146767368),(1626,8523210791),(1627,932341889620869256),(1628,38387195225429858958237718),(1629,15089828488004130512916),(1630,250091091976681944363867111428),(1631,237713202851774116047855476780),(1632,314454301432251563378183651334),(1633,3431477246563149266988),(1634,8523620443),(1635,884787),(1636,5192893613644031880426393366282390),(1637,1992356458997481521156),(1638,69825498636335),(1639,3689794720588882346055),(1640,131406002446473),(1641,9408695262138332397718),(1642,1783487578738401321),(1643,217709544120398),(1644,27204041017110589860069415),(1645,65894058047291064350457910),(1646,382836208453361669),(1647,9408924972108949561510),(1648,8892312543159561363508),(1649,119860593524788),(1650,936837792666861701),(1651,1153061704688861346),(1652,140203907104863),(1653,140203907596450),(1654,1148541612387016866),(1655,140203906555956),(1656,1153061708514443439),(1657,8302016714654820188293),(1658,1327151),(1660,2210953498543565441169770309369862),(1661,12819292322),(1662,123151745458197),(1663,6174449700),(1664,131948912222229),(1665,77380660758732454125559833),(1667,8523251547150365376681),(1668,1153061707440685272),(1669,792729751416569992),(1670,140753663099042),(1672,508966136889843753),(1673,9076820505846466666662),(1674,31133160660864922755940356),(1675,628946084029577244935070228630),(1678,72846340961463739385921686),(1679,53331011706888),(1680,9445746396616090771590),(1681,117661570228367),(1683,8818399452329718177942),(1684,1153022671958851729),(1686,1153054010859258063),(1687,1040432681274589334),(1688,9408965504507206820023),(1689,29140413947945),(1690,17593863929873),(1691,1130507972356915350),(1692,122060489080982),(1693,238718270792957957),(1694,1144014920800567422),(1695,132499607560244),(1696,77380144830941916288123055),(1697,1107986675685154966),(1698,127005875298466),(1699,727939572700690847966047551493),(1700,999912929481638033),(1701,1013423728363749521),(1702,62127776047141),(1704,574474002033391393438696808599),(1705,125358352932996),(1707,3959857172),(1708,571983915489803958286568579094),(1709,574473998380395573308752715798),(1710,70126220505421030774726681),(1713,30829932870091758138081284),(1714,423386197420032007),(1716,43985028718609),(1717,1031444175731146949),(1718,727939574434689301093657149446),(1719,360325355799781397),(1720,14315123807345938309124),(1722,16949421718934404128692279803545534468),(1723,51683154124822),(1724,69825095983126),(1725,3099161102320341663748),(1726,28412966872728175315566596),(1727,571987392802971689),(1728,990910679573102613),(1729,9076870067984973611171),(1730,950363987329343654),(1731,982941922646356913473246666773),(1732,3800421122591875735577),(1733,3579060193706555678737),(1735,64986330592854370226831414),(1736,4132331908230315040784),(1737,53331011772433),(1738,72846082648514208631947304),(1739,9261364524272049627332),(1742,2068941968090061800866585428148228),(1743,60480052510807),(1744,131406605639767),(1745,633902376145341804362129260566),(1746,14905541203348301398060),(1747,122406949338767741249798148),(1748,604181237950323943531659059280),(1749,609133602681357510002217107588),(1750,554004883889045550),(1754,508963389520404559),(1757,110621398472192531379150926),(1758,178671847522308),(1759,11953940565911384195142),(1760,247617327813474943094565208134),(1761,1810554),(1762,1842001386330562566),(1764,109408789782566),(1765,463918594938707993),(1766,1463717709329129476),(1768,633902377621081325858699247641),(1769,463922444504342535),(1770,4058747614811174461495),(1771,4685936913317299150873),(1772,3099161103420054618116),(1774,1080995317645107374),(1775,633902377990552206066352316566),(1776,9408924972660920082594),(1777,9076811516241478590662),(1778,1085491220154384592),(1779,1103503968993730758),(1780,123159866695891),(1781,9076807012641851097238),(1782,4501514510226281676846),(1783,28110403106213564138962948),(1784,9003074085041038721123),(1785,13429734148748914237484),(1787,140204511600855),(1788,74356280566225577106915463),(1789,14363033652),(1791,954843394345042007),(1792,91880170278820815613141001),(1793,15503646887),(1795,1035947775090065607),(1796,572019281593229374),(1798,9408884439714182652111),(1799,34156176033039613593534470),(1800,17593863946245),(1803,314465787703457599178593173580),(1804,117661972742198),(1806,1013431976446304464),(1808,51133398310982),(1809,97927160843884165482463281),(1810,7969952787933795229733),(1811,3800452665382124576807),(1812,56630218186820),(1813,28715308972093318854197292),(1814,50583239294995),(1815,50583239565331),(1816,69521425955105631666036870),(1818,126457864577158),(1819,69825901371471),(1823,1824004580007124998)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2506950 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xedc3ab82b3047d 0xdcc51e82bf1912 0x1d7406c875109c6 0x9a211fc7370eaa) (w 0x8fc258845516f2 0x1d543ae84e30c2e 0x1d543ae8a41161e 0x3643a8844d0496)) (q (w 0x13c40c423f8eaa 0x13e2ea84bd0a12 0xf8c02788fb0ead 0x109411f875f0bb6) (w 0x2cc333404f8ebe 0x1a845cc811504e2 0x17f461a83e507d2 0x141429c87f71772))) (q (q (w 0x12f42ed84e305aa 0x2bcc53540b38eae 0xafe03d886307ce 0x23fc0158bd3171d) (w 0x15b45c287f70a72 0x1ec0da84e303a2 0x2e3c64186568ccf 0xfa408b811513fe)) (q (w 0xb7c059817b0cce 0x1d5c2e588e3057e 0x13c39b807b03a2 0x1754271824b06ba) (w 0x8fc2b680d90ea2 0x1d4a027c75f084a 0x2ce0cd804f1046 0x141c39081051a39)))) (q (q (q (w 0x14cc15241d18eae 0x135405e8ce30b62 0x115425e85070182 0x1d5c0e884f90fee) (w 0xcdc3fb41d18a72 0x1d54208886f05aa 0x41459e423f806a 0x1ffc3fb827908aa)) (q (w 0x13c3a9853903a2 0xca0e8c0b30ebe 0x313c671851f089e 0xdcc1bb87e70826) (w 0x16cc43189eb0566 0x14142b182d505d6 0x1d4c39b84bd0baa 0x313c3f34033891a))) (q (q (w 0xafe1bb8575054b 0x147c05e85b109bd 0x32242bb82d50566 0x6d40ad82bf060e) (w 0x1154019817b1196 0x12f411f87f7091a 0x1d5c3df873700f6 0xce3a980350ea2)) (q (w 0x313c16a856f13d5 0x176c39b87e715c6 0x1d4c01a87510f7e 0x2cc0e880330a82) (w 0x8fe246875f009e 0x52215fc3c50fc5 0xb5417c864f07a2 0x46c2118a8b0622))))) (q (q (q (q (w 0x9e40828475027e 0x12342b9823f04d2 0x15043df85db00f6 0x1d7439b803311fe) (w 0xd43a881d10baa 0x2cc3af804f0ea6 0x8fe54c87548067 0x1d4c01a87510066)) (q (w 0x27da019c75f009e 0xaf40b8865918da 0x27ac18281db056a 0x5ec16a81b5036e) (w 0x15b428384fd09f6 0x12f40e8807b0066 0xd43a885d50eae 0x1cdc3af804f0ea6))) (q (q (w 0x2841c640338166 0x12408b81b70926 0x1aa422982e9008e 0x1a8433586dd0d36) (w 0x2a8c431834d0d3a 0x176c15d807b131a 0x1d4400584e31392 0x1cdc0198753006a)) (q (w 0xce3af804f0166 0x26fa027c39b0959 0xcc38340b398da 0x5c60cd87ed0067) (w 0x2e6c2af83fd0c1d 0x341c2e085c503b2 0xcc2ea87211272 0x81a0b8c1710336)))) (q (q (q (w 0x9b40b841d18abe 0x14140cf85fe82e3 0x16f438380dd05aa 0x1d742a886130c0e) (w 0x1cdc01985d50016 0x378206ec75302e2 0xdfc4ce41db8a0e 0x27ac43181b506ee)) (q (w 0xb540bd80d900f6 0xcc2ea8b1909fa 0x1d5c3ae84bd0e6e 0x5c43a9870701ba) (w 0xcde30a8ad685f3 0xcc0ed8ac705e5 0x179445d438d8e42 0x13743fe8d6b0dc6))) (q (q (w 0x5ec0d181b502b6 0x157403d838d0ee6 0x12f439b85d505f2 0x172c390803303b6) (w 0x1c1c06e87571bf6 0x3ec2e442f982e2 0x1754371823d0772 0xee601985cb097a)) (q (w 0x35ac671842b14d9 0x442e58033158a 0x442408b568023 0x1bb427b855d0772) (w 0x76c3ae82f911c6 0x37ec2e587210066 0x5c439b80dd0eae 0x1b8c44988ba8023)))))) (q (q (q (q (q (w 0x44282819f0346 0x172c39084bd0baa 0x4606e87571bf6 0x5ec0da815b1201) (w 0x12f4189855d0a0a 0x1d5c166807b0b96 0x103c2df8bac8773 0x2b21e8c3d907be)) (q (w 0x24921e8c3d1005a 0x1d540bd85390c2a 0x82443088cb0af2 0x147c1a1833907a2) (w 0x2e6a1a1c7071bf6 0x12f40ad81b502f6 0x2d941a1805287a3 0xb341dc83d109be))) (q (q (w 0x1ec25e85d50022 0x1c1c3ae88e30dda 0x172c390803303b6 0x1cdc06e87571bf6) (w 0x327c3aa401182e2 0x13d41c6886f06ce 0x1cdc17c801105aa 0x76c3ae870702e2)) (q (w 0x1c8401980dd0eae 0x14e2af85fe8023 0x2c3ae82511421 0x2e639b80b90eae) (w 0x18546ef83f91669 0x21bc4f5875508e6 0x443ae870705aa 0x3760b887370066)))) (q (q (q (w 0x1854128c1051bbd 0xbe6019801108e6 0xbe42088487188d 0xcc00880b901ba) (w 0x13e430740b982e2 0x17405c40dd8812 0x17cc69f40b98066 0xcc24380b882e3)) (q (w 0x4601982970022 0xb543bc8de30ea5 0x78c0f384f28067 0xbe615980a28173) (w 0x1c5a1a1c5d11079 0xcb42f543678192 0x1d42196c43f092e 0x2e0a1c6c05f087a))) (q (q (w 0x2c5be890703da 0x17444ad8dbf0eba 0xc1c3af865f0d22 0x1154247845d17ee) (w 0xcac06c824b0e42 0xee600887590ef2 0x1d4c1dc891b0661 0xee61c680110eb2)) (q (w 0xf4600883310eb1 0x25404882f5132d 0x1d4c02f81050286 0xe1c1c286ed07a2) (w 0xee424c849d08aa 0xee6144848d0022 0x50c208885d1c61 0x17c144848d0022))))) (q (q (q (q (w 0x121c2134423820a 0xe1419844258846 0x1d4c0088759092e 0x31646e04427884a) (w 0x1d7c2e887d7114e 0x124c22e83d10602 0x3643bc842708aa 0x1d6414484250ea6)) (q (w 0x1c1a1e8c3b90022 0x1244008875918be 0x2052212c3b907a2 0x235429d859d0822) (w 0x41421184870ebe 0x1234212875300be 0x124400887590512 0x1d4a1dcc3b907a2))) (q (q (w 0xf441dc838d0662 0x1e82198c0110eb2 0xe7c3aa438d8e42 0x84425843b98662) (w 0x37ec30b847b0bea 0x1d54008879707c6 0x8461dc87370662 0x2f7c22a89e50f75)) (q (w 0x8443af87970ada 0xee439b87590e0e 0x4419887550c2e 0xeec2178c968423) (w 0x41409f8bdf147a 0x1d5430b828908ea 0xee619882110ea6 0xee469f88210ea1)))) (q (q (q (w 0xcc43aa82110ea6 0x1d4c2058b348423 0x39439b891913d6 0x5ec488826b04da) (w 0x170427684f30b46 0x182c5f880330a72 0x443ac85d10516 0x144a019c3310eaa)) (q (w 0x61c27980e5176a 0x1df43a98779119e 0x443ac8211006a 0xca0c3c3310eaa) (w 0x61c3af847b0c2a 0xce38383310eaa 0x1df43af828b185d 0x84419887550a72))) (q (q (w 0x34a411641878022 0x30fa116c61519da 0x8b43af8aeb04f2 0x1d5439084f302f6) (w 0x37ec2eb875d0662 0x443ac80330422 0x10e43f343b9830e 0x18543af87e31242)) (q (w 0xb643df80d90552 0xee4069857d0412 0xcc3a883310eaa 0x8443ae81870eb2) (w 0x1ffc3af40d38022 0x61c06982790516 0x1bb45528ce481a7 0x16b459c8a5b11c6))))))) (q (q (q (q (q (q (w 0x11ec46f860b1bbe 0x1d7c145861515ae 0x9b439b8513049a 0x37ec447875701a6) (w 0x1d6439080330ea2 0x8443ae83310eaa 0x26543af40118022 0xce3aa875102e2)) (q (w 0x1d42069ca430fed 0x1a45c74171847e 0x1d3432a86210306 0x9ec1b041878022) (w 0x2fec24b42118bc6 0x125a11fc385087a 0x177c332424d917e 0x12740a38b0d0c92))) (q (q (w 0x8344378385087a 0x93460d8353042a 0x10f424b80d9047e 0x14a4688423f870a) (w 0x1efc1c2823f049b 0x1d44019875d02e2 0x153a019c7370eaa 0x1a4436e8dbf05ba)) (q (w 0x116c22b8bf70d3a 0xb5c4378706847f 0x8fc24b843705ca 0xf042bf857703ce) (w 0x36f211fc385049a 0x36fc45180731062 0xcc616b897b08b6 0x239c25e82b30c05)))) (q (q (q (w 0x36fc00e80730ef2 0x10dc3508691030e 0xcc43ab8831092e 0x443a68737070a) (w 0x26940f8825a86c3 0x26a4426820d02fa 0x36fc1f28ccf07d2 0xd8422b8bf70d22)) (q (w 0xf0411f851f0662 0x172c00887370e9a 0x17c211fc3850eae 0x8fe11f843f0a4e) (w 0x17d4148863f0585 0x1d4c008874d08aa 0x314c3bc42c38c26 0x17d431f436185aa))) (q (q (w 0x168c4c287590773 0x1d74161836107d6 0x4439b874d047e 0x1d5c02f87530ebe) (w 0x30640648976847f 0x16b42df8707081e 0x17d414882871866 0x184c019805f0ea6)) (q (w 0x4439b874d0eaa 0x5945ee87590b9a 0x8fc25f800b0eba 0x1d54019805f0ea6) (w 0x1d7c00887370e9a 0x5962b2882c8017 0xe142a0824d1641 0xae429b8330847f))))) (q (q (q (q (w 0x2fbc16b837507e2 0xcb411f8c4b105a 0x2d2c662826913e2 0x176c3a9845d199a) (w 0x1d543a6800b006a 0xcc1e080110e6e 0x1d346ae87068017 0x27c10b40338022)) (q (w 0xae61c98ce0847f 0x31720b8c03502e1 0x9f41ae82c3909a 0x1d741348cc504f6) (w 0xcc6008874d08ba 0xca1b0ce271225 0xd8400587590a16 0x443a682690662))) (q (q (w 0x1d540b8875308ba 0x1c1c07789e08067 0x1d54008874d08b6 0x125410b857c82e3) (w 0x5141418ad1039e 0x18ac5038e1109d6 0xc4433886610d0e 0xebc196866b0d3a)) (q (w 0xfb40f480490b3e 0x2c44597883107e2 0x5c4019800b0352 0x1d343aa870701de) (w 0x36b42d443318022 0x13ac27481e90aee 0x145c5823916e6 0x198445189c10762)))) (q (q (q (w 0x2b4c08b81131c22 0x10fc248848f0d3a 0x5c400581a9087a 0x443a6870701de) (w 0xcc63aa833108ae 0x9640f48dad0be1 0x5c42f785a10fb2 0x443a6870701de)) (q (w 0x9cc5b943318662 0x45c4518e110c56 0x2c0d48a0101de 0x1d543838ab902e2) (w 0x2b420b8c0110e9a 0x1d5438381710926 0x125a0b8c0110e9a 0x1d7c390817119d2))) (q (q (w 0xcc43ae87550066 0xae40eb8ce282e3 0x1d540a286ed0bea 0xcc3af88850e0e) (w 0x27045ba8c9083af 0x45c0898e111146 0x10f421f875103ae 0x3bc198875d02e2)) (q (w 0x6a4008874d0e0e 0x32420b8c7550016 0x215c31583b11232 0xcc677875e83af) (w 0xbec30e86e284e7 0xa4411285850573 0x5142c383730dda 0x10f45148487092e)))))) (q (q (q (q (q (w 0x2c3aa805f0ea2 0x5c43a980330ebe 0x269c3a843318e0e 0x5c43a9875500be) (w 0x5c415c875286c3 0xe3215cc33108aa 0xae4040808711ea 0x1bb41b085870522)) (q (w 0x1d7c005872116be 0x1d4421e87070066 0x1d540b8875300be 0x1d7413983308017) (w 0x142c4ed400b8016 0x37443a64033844e 0xc2202fc7590022 0x7d4005417180e2))) (q (q (w 0x11dc25841f58ebe 0x9bc6734273871e 0x253c5998a3d0066 0x2c30b872100be) (w 0x1d7c00881f50ea6 0xcc69f87508067 0x11d46f2800a8067 0xebc0b241f58016)) (q (w 0x1fdc3e78435064e 0x11543ed83ed07e2 0x7d43a980ef0962 0x1d3400586170ada) (w 0x2a0b2c0330022 0xafc08a41f58fb6 0xad415e86a112c6 0xae6008874d00ee)))) (q (q (q (w 0x3241ef85ad192d 0xd41db875316fe 0xacc2b282b90ea2 0x1dc0fa8309060e) (w 0xe5451e86ed0826 0x2c0b283730736 0x59601980110e9a 0xca0fac0eb1609)) (q (w 0x1c1c0b284330fc6 0x5963f4800a8067 0x11343e242b9818a 0x2c3a980d90ea2) (w 0x127c5ce42b98572 0x2c06c8751094a 0x2c57682b90ea6 0x198c56d42bf8ebe))) (q (q (w 0x15f43768311042a 0x179429c8a0f186a 0xb5c1d786090c16 0x1f741f6827905be) (w 0xdcc0058b2f07e2 0x3bc019875d12b2 0x182a198c0110e9a 0x1c8413c836191ae)) (q (w 0x2eac11b8dec871b 0xdcc1c6825b04ae 0x17c2e680ef12b2 0x1284008874d0eba) (w 0x1c1c01982bf0952 0x1d7c3a982b90016 0x228c0388d9c871b 0x27ac18389c50b4e))))) (q (q (q (q (w 0xb5c60d83ef16e6 0x142439b43d181de 0x12f415984d711c6 0x1bb43ab8ab30b96) (w 0x328c50788a70a3e 0xf441c68413082a 0x138c2e689590662 0xdcc25484a100be)) (q (w 0xae438380ef057e 0x1d343a980d90ea2 0xcc3ae800b0022 0xf142f7405f8ebe) (w 0x1ec64482b9822a 0x1424029889c857f 0x1d4415f8737097a 0x11cc4ac87cb0816))) (q (q (w 0x443a6875f0b9e 0x14e1b9800b00be 0x1d440298a890ead 0x1d7c23987cb0816) (w 0xcc3ae800b00be 0x1d7c00586150e0e 0x3140b2875e80a7 0x1dc15c8ab2818b)) (q (w 0x256420587510e0e 0x2c23980c50952 0x1d743af805f0b9e 0x596008874d0066) (w 0x1bb4507839107ed 0x14c06284a902ca 0x173c00584730066 0x12c2029c75f00be)))) (q (q (q (w 0x1d344ac80531b86 0x17c23985cf0022 0x2c30a875f0016 0xa443af40538ebe) (w 0x283c02b809a818b 0x113c56084b10286 0x1794204836919c6 0x314304860b0b7e)) (q (w 0x17c2e7800b08e6 0x185402980e50ebe 0x2c6a029c00b0ebe 0x17e2bb857d03ba) (w 0x142404dc9a10ead 0x31602980330eba 0x232c53f8571189d 0x5ec062873711fe))) (q (q (w 0x10242e184fb0a0a 0x14e407280eb01ce 0x443a685d30a82 0xd43a880330eba) (w 0xf14427416580a6 0x23fc15f81150ade 0x174c29c85db00f6 0xd43a880330eba)) (q (w 0x25543ab42b980a6 0xae439b89a1018a 0x14e4019875d02ca 0x11d438380530ba6) (w 0x3bc38340c58016 0xc9c5e883af07da 0x123422a87db13e2 0x2c06c85410a86)))))))) (q (q (q (q (q (q (q (w 0x3143a980110e9a 0x59602980330eba 0x35aa15cc0ef1851 0x1e2c1ef8a0f129a) (w 0x238c06486ed089a 0x16e428487371832 0x5ec28283a50b6a 0x172c25e87070572)) (q (w 0x2c06c87510a72 0x1d340b280c50ea6 0xcc3ae80530022 0xcc3ae80530136) (w 0xcc4d0875c8137 0xd2c15240c580a6 0x5cc26c85f70a3e 0x61c32541658a12))) (q (q (w 0x454066c149019a 0x1cdc03d88e3022e 0x39400e85c302ca 0x10046f383bd07fe) (w 0x30d42f9848d0e42 0x1d5c2e980d90bb6 0x1d743fb8455018a 0xf046fd87070066)) (q (w 0x596029809b0016 0x25404985691805 0xfcc47181430dda 0x14c00885f30b62) (w 0x12f42e980330eba 0xe2406641878352 0x39415f8117022a 0x2400e81870812)))) (q (q (q (w 0x174c13c85db091a 0x1ec0b280c50eae 0x11541e08dfb0e0e 0x2c019875d0fee) (w 0x336029809b0ffe 0x16c40c388e30329 0x33417d84090286 0x3143ab85d304f2)) (q (w 0xcc3ae87f708aa 0x26c3ff83c11bf6 0x1f8a066c16500a6 0xd2c3f381658872) (w 0x33439b85090bee 0x174c0628757097a 0x12341e080d91bf6 0x2c2ed8c350be6))) (q (q (w 0x14c019875d0fee 0x14a45fa40c58136 0x1d4c5de8bb908c6 0x314066c751006a) (w 0x30d413d827d0fee 0x443a6809b0ffe 0xcc3ae800b091a 0x33204dc0530bb6)) (q (w 0x30d4062c00b091a 0x1ffc13e827b0bb6 0xcc3be875d0fee 0x336008874d00a6) (w 0x44a0c3c16500a5 0x38fc10b8115013e 0x62c332866d0ce6 0x107c279852904a6))))) (q (q (q (q (w 0x1f9c2b28bed1836 0x33406c8707030e 0x30d413d827d0fee 0x26c3ac877d0ffe) (w 0x2c24680110e9a 0x14c2ed80330eba 0x1d4c5cf87068137 0x443a6809b05aa)) (q (w 0x12345fd87e6819b 0xcc3ae85410016 0x14c1f383e304d2 0x336066809b05aa) (w 0x150c2948cc30fc5 0xcc3ae80530a82 0x1d4a0c3c05318ba 0x1d445e88035185a))) (q (q (w 0x2c24683e7030e 0x15042a1809b05aa 0x9ec019875d00a6 0x443a680cd0bf2) (w 0x3143fb403580a6 0x31602980330eba 0x1ffc13d827d02ca 0x443a685db186a)) (q (w 0xd4019875d00a6 0x1c1c03d8e00819b 0xc1c29486650ce6 0x1f9c6368bed1836) (w 0x1fdc06280d9019a 0x1ffc61a827b04fa 0x443a685db006a 0x1d74029800b091a)))) (q (q (q (w 0x2e04d82d50066 0x308a008c17d138d 0xce104822b112e 0x76201ac32f10cd) (w 0x4340da40538e52 0x31623a88bc8137 0x3362e685e50c11 0x342a0b2c683131d)) (q (w 0x4ea0c3c1d912c2 0xa96396819591ea 0x1afa15cc72d11e9 0x2e4215fc80d0202) (w 0x7644b0820702f6 0x22143d642fb8e5a 0x14e41b68b4b1406 0x1da4389845505f6))) (q (q (w 0xa9415c8141057e 0xafe044812b010e 0xbee23784791405 0xafc3c9810314ed) (w 0xae40a082fb0f3a 0x4ac0438089054a 0x121423f8a02854b 0x1cb420382a48573)) (q (w 0x1641b280aa854b 0x652026c6bf009a 0xa9460240598256 0x4ae04482b90f26) (w 0x4844b0804d1405 0x2240a081430246 0x1cb4203812b010e 0x2e82026c72d11ea)))))) (q (q (q (q (q (w 0x24dc363412b88aa 0xa9623388d4832b 0x1b1a15cc44b0355 0x2d6a15fc0e101be) (w 0xa8442f42fb81aa 0xd963bb87648663 0x3ac660809b0ff1 0x211c5b7827b01ce)) (q (w 0x11bc64b409b830a 0x9a41968b2086db 0x7ca1c6c5db1746 0x7ac2a3818910f2) (w 0x22ac4b141eb84fa 0x3454068877683e7 0xfc42cf83af065a 0xf4607783ed170a))) (q (q (w 0x12ba1f9c3a71815 0x10cc45743f7889a 0x1096317860e8847 0xf8412c81e91795) (w 0x121405e44278462 0xe2e11a838a885f 0x119e08380ff0d8d 0x23da24fc47312ad)) (q (w 0x30ac3c744a18c2e 0x35431144a58e36 0x147c1598af68953 0x1e5406c8788895b) (w 0x135e639883489ab 0x1fda27ac5cb13d1 0x92227bc45f0a92 0x153e62e854983be)))) (q (q (q (w 0x9a22b4c43f18cd 0xb1c29a45738d76 0x15e602d81428a6b 0x2faa2c2c0d10df9) (w 0xe722c3c2450196 0xd4c45f439d86c6 0xb2e165800e8b63 0x1e42066c46d0199)) (q (w 0x32c398446d81b2 0xcec1ce45b981a2 0x172608189368677 0x32ea211c4231185) (w 0xdd418885ff8b72 0x126424d8bc5086e 0x65623381948c07 0x2aaa311c2891885))) (q (q (w 0x22c09b462f86ba 0xdb40078ba5089e 0x113c223800e8117 0x198622b8d76826f) (w 0x6aa333c9e11555 0xfc20d5c00f09a2 0xef2079c0f305be 0x21641724683890e)) (q (w 0x1aa6022891e85cb 0x952376c61f14a1 0x1aa611882570d52 0x9da37ec55d1595) (w 0xd64513882d0842 0xede1db88988e0f 0x148443e8e251085 0x1c8615d873c8e2f))))) (q (q (q (q (w 0x1cb604982990281 0x111c398c01516c1 0x1cc239bc44f1182 0x21c1d047318032) (w 0x260048b8d0266 0x21321d0c4571879 0x2fc155474d8a82 0x2fe1eb80390862)) (q (w 0x30623a8c17b163d 0x9640be86691b0e 0x35c20bec23101de 0x2ff42f647538cd6) (w 0x8c4699817c8eab 0x1ddc6c3866882fb 0x1e4a3abc2311a66 0x222468f475988ea))) (q (q (w 0x2224184475d8dd6 0x1a946968aa68ebf 0x35ac1eb46a59326 0x14842938dbe8ef3) (w 0xbe617c87428efb 0x256a3c5c8290e85 0x1d243cbc5cf0e3a 0x1f161158af48f43)) (q (w 0x18723d0c4870f41 0x1876148848701fa 0x1d0c3078521029d 0xb244f483f50b5a) (w 0x10cc21e873d01c2 0xfd43c5414f8b9e 0x2a3c5c45101c2 0x1f6639e87cb8f92)))) (q (q (q (w 0xa44243814f0f16 0x1e841c2861d0d4e 0x37a420047db8e96 0x50c02b8dea902b) (w 0x1f6c14884870206 0x1f6e3a585cf091a 0xffc208812f13d1 0x293430785ad0b7e)) (q (w 0x2a4016803106c6 0x21c0a08961196e 0x1c7409e86eb012a 0x39424185cf091a) (w 0xdbc081861d0d4e 0x1e84553856d0522 0x50444287d88283 0x506382874b0fb6))) (q (q (w 0x1f521b1c3e10015 0x3bc38247a1938a 0xd8c3d084ee8fab 0x116c3a483850faa) (w 0x115467581410e7e 0x24ea1b1c74b0e3a 0x8ac0ec85f10ab2 0xe1c3a486eb0c26)) (q (w 0xd8c24b8373070a 0x9ba1b1c74b0e3a 0x1c743098d0d0496 0x2b6c16b86c089df) (w 0x3bc62f83f10fba 0x3cc27787490e0a 0x10fc21b81410e7e 0x75a277c74b06c6))))))) (q (q (q (q (q (q (w 0x3bc70881171146 0x12445fb83110e0a 0x10dc21f84ef08b6 0x5060a0873f06c6) (w 0x24437580250e09 0x1a9c54f8143011e 0x16e40894025803a 0x203401287051942)) (q (w 0x123c145845b0622 0x2c21f84150922 0x1ce422a843d0e7a 0x15c0a786a6804b) (w 0xdbc0a18749154e 0x18744ad8885017a 0xa2c2e8871d020a 0x15e21e873d076a))) (q (q (w 0x115424780250e7e 0x17642f640258e72 0x15642cb86070a3e 0x8ac309871d03b2) (w 0x23e1b983850e92 0x764150855f1209 0x267c3f98c5f0e8a 0x1d120a7c7390e3a)) (q (w 0x1b9409385b31b52 0x199a093c13b1026 0x39454f8705003a 0xa8c0a787488277) (w 0x2a40938aa70732 0x24d410f80930912 0x174438e81d900b2 0x23c44287390516)))) (q (q (q (w 0x1cf4219828b0ba2 0x10dc21f813b087a 0x1c12047c739004a 0x9404786eb149e) (w 0x256c4398056804b 0x1c74012873f090e 0x1f82012c7390ba2 0x1cf420880d507e6)) (q (w 0x1bac04886a70f16 0x2c3828aa716be 0x50c1b78c790e92 0x121c082895b0c3a) (w 0xa2c2e8848d0e3a 0x29c402bc0250e72 0x49e2448d48811f 0x5141b981250dd5))) (q (q (w 0x11545538499092e 0x49638e895b0bea 0x2244b088f50151 0x2a7c4c1413b8e3a) (w 0x103c1ec80e10d4e 0x125c22a813b066a 0xa2c2468451070a 0x16fc1ee413b901a)) (q (w 0xc4307814f8b5a 0x28ec052840f073a 0x258454f80e1010e 0x2a9c2448095024e) (w 0x1d245af86eb0276 0x1cf43828885024a 0xa2c0128057011e 0x12340a087390ba2))))) (q (q (q (q (w 0x2a7a012c74b0e3a 0x76449a809319e6 0x11ec56b871d12c2 0x1d2c01287410c2a) (w 0xda405e873e80af 0x12c439e873701b2 0x2c24206408f973a 0xb5429080bd0e86)) (q (w 0xce444483070aee 0x1cdc5538d09066a 0x15c047837315e2 0x16f42df860b0a72) (w 0x185456b88e108f6 0x8b412587f30516 0x1c742b6874b0ba2 0x45202bc0250e82))) (q (q (w 0xaa2047c07101a2 0x2bc439b412584de 0x11ec30a84b30fd2 0x32ac092413b8522) (w 0x1854148860b0a72 0x15c012874108f6 0xa3c0ec40578e96 0x15c1b984b10e6e)) (q (w 0x1d0430a871d08f6 0x15e2b6874b004a 0x1d1425882dd16e1 0xa442fa805d1592) (w 0x1d243a5861508f6 0x1d04205873f00ae 0x50601287051112 0x2b240ebc5ad0ee9)))) (q (q (q (w 0xc41488acd1866 0x2a40258085005a 0x1d1c2838347015a 0xe6c30a855113fa) (w 0x15c3a481410456 0x943a0871d0e96 0x2b345648b6c8097 0xb7468187390516)) (q (w 0x1c140a0804b0e8a 0x1d0430a840b0e7e 0x15c3a4874b004a 0x943a086150d4a) (w 0x12e02b87490e96 0x36439f84730f2d 0x943a0804b0e7a 0x9602b87490e96))) (q (q (w 0x2ad2025c0fd0d4d 0x1a9a02bc317011a 0x2fa43e1408d901a 0x9457587448283) (w 0x1c740ac421f8e92 0x121405e82d50eba 0x28ec042428f876a 0xce62928e350156)) (q (w 0xe6470384070859 0xce4028805b0156 0x1c74292875d0456 0x16c19c434785aa) (w 0x269429282090286 0x9e415284550eba 0xb54276859d0bfa 0x1d141a387490a76)))))) (q (q (q (q (q (w 0x2a6401242a5804a 0xd1e3f180248673 0xa6c0c3810500b1 0x22e4317429b84de) (w 0x184038829b0e7e 0xe1430c8307133e 0x17cc246871d0ada 0x9416a832b0eba)) (q (w 0x2ca214dc347086e 0x33341f8882d18da 0x17cc39f88b91696 0x19ec36b845286c7) (w 0x1621cec375091e 0x61c20380870096 0xe7418380610e3a 0x10dc14d836305e2))) (q (q (w 0x1d741a3832b0bb6 0xb5401282a509c6 0xb2455a89808097 0x134404389e907ea) (w 0xa960708bc68537 0x5b21b1c5df0715 0x5b65518a79155a 0x28321cecb75015d)) (q (w 0x121455343dd88b6 0x10b621b849887e7 0x762268c5a70ea9 0x13be0448a610e3a) (w 0x113409b88c101c5 0x4de14b828681c7 0x394144846f1a71 0x118461a83108b73)))) (q (q (q (w 0x144433684350a86 0x189c32b89a102de 0x216407680e91942 0x19240a4462f8bb6) (w 0x15f433d83890ccf 0x150c4d88461186a 0x1a962ed835d086a 0x9a41f483e71779)) (q (w 0x1b060e9868504fe 0x1b0413a82331c1d 0x18bc03881190d4a 0x3bc2ed835d10b2) (w 0x18bc06880ed01d2 0x18be012835d0016 0x1a962a189b10af9 0x216411989a10b0d))) (q (q (w 0xb746eb46c18bb6 0x1d761cb8b128e8f 0xc223bacbe90bdd 0xfba3c5c03506fe) (w 0x31dc4248b99016e 0x2a1417e82ff0c42 0x2f9c352837b186a 0xd742ed85431362)) (q (w 0xd74161807300d2 0x215c342827e8587 0xbf4126866903a6 0xfac134843507da) (w 0x1cc16183af08c2 0xf0c05a86308587 0x18c610a81b886f7 0x3432237c46f145d))))) (q (q (q (q (w 0xd643f347978c2e 0x1f562ed85fd04d2 0x1e0c3b287cb0e1d 0x1f6e4b181148fb3) (w 0xce4a780330f29 0x1fa606b881d0491 0x67c3ca48198f06 0x16943a78cd3139e)) (q (w 0x76412281e1045e 0x35440c80e50e52 0x20663ec87830516 0x12d45a9839508dd) (w 0x2434237c61716ee 0x1d8240ec799081a 0xdcc3528307008e 0x1ec206890d096a))) (q (q (w 0x1cfc2ed878301aa 0x20743ec872901ea 0x248225ac819143e 0xd1452b48199862) (w 0x141451786f51822 0x171c12e836d11c6 0x6a42b685c10b66 0xb9212ec4bd0baa)) (q (w 0x5ec0db8571189e 0x34bc153825d04d6 0x9e429c8543159e 0x175461882690fee) (w 0x12d448688190f2a 0x123403d852301ca 0x1efc20687d90e52 0x153c2ed8a1d0f26)))) (q (q (q (w 0x2c9a12ec78301aa 0x142425e8d171aa2 0xa9c40c8794854f 0x123412e873f04da) (w 0x1e4c3df856d0fb2 0x17cc3c180d5143a 0xaf4033874e84bb 0x159418086a5060e)) (q (w 0x176c2a7825d18da 0x287a12ec78301aa 0x10342b6825d0276 0x136a09dc00b0e1e) (w 0xc1c2d7817b1246 0xacc0ad851f0afa 0x24bc1c488e3036e 0x85403c89030c62))) (q (q (w 0x92212ec1a90ada 0x3ec36442a782ba 0x113c51740fb8202 0x11bc1458ad7159a) (w 0x185c206881d143e 0x4ee3ec813b0f32 0xd160ec82a11825 0x9cc517847b1749)) (q (w 0x185c09d844d15ae 0xa8449d8c5c84e7 0x11543fb85390543 0x23cc5d2839506db) (w 0x10363cd86170e52 0x185c226836d1bc9 0x1ca447982730f36 0x1dd21b6c7990276))))))))) (q (q (q (q (q (q (q (q (w 0x28bc2b280350826 0xdcc1c789eb1912 0x1e6c2ed840d06da 0x3d4387873f04e6) (w 0x185c1e08729091a 0x14a07ac13b0f32 0x185c1548273851a 0x2cc2146c799044e)) (q (w 0x176c3ff82690a8a 0x1e6c23d8cea86db 0x9540758bc906da 0x9c118872907c2) (w 0x7843bb80cb107e 0x3d43b2800b00a6 0x2afa1b6c7990e1e 0xcc2206c61708f6))) (q (q (w 0x29bc3ca850b151a 0x2e8c62e827b0a3e 0x7841b6840d0f36 0x56c01380cb00a6) (w 0x1ca4139883f0eee 0x8c43cc86170276 0x1cfc387828d0016 0x3432139c0f50eca)) (q (w 0x1e6430b872904de 0xa3613981a901ea 0xdb622484510e61 0x29ba206c27b1981) (w 0x103413d824701a2 0x61411888471afe 0x34ea227c0eb01ce 0x2a1c38c446f81a2)))) (q (q (q (w 0x172c3bc44b58e26 0x28ca282c40b076a 0x39406245718b9e 0x2c446ad83f0818b) (w 0x3bc57285f90c63 0x1de659087fe8eeb 0x1e343938a471311 0x11f430247d98f1e)) (q (w 0x256a23ec5cf0bca 0x1816393878f148e 0xc8c21f84371449 0x20662ed85ef0bda) (w 0x5740d981dd18b9 0x18845e286a0903b 0x2ba410c0d10216 0xc0421c83ad06ee))) (q (q (w 0x2be1e683cb060a 0xf2e310864b0291 0x1e6221cc15d1965 0xccc298482391c6) (w 0x10f409d87909053 0x7c4423483d8782 0x1484626484383da 0x17bc59b85f10bbe)) (q (w 0x74c34282829093 0x834421857c90af 0x9d40b1882890bb 0x14a414c1cf0a22) (w 0x28ba42fc7990ab2 0x2324240caf10902 0x1202430c60b0b32 0x88c02944818732))))) (q (q (q (q (w 0x120411382a9037e 0x115452786f510c2 0x9cc3c882910c16 0x184c0d4822710be) (w 0x492111c70f0f32 0x1bd2092c6130522 0x1ca40194273949e 0x1c3c092873f0eca)) (q (w 0xd12019c7990446 0x1ca424088ef1076 0x1e44139828b0c26 0x2afc22a82210e1e) (w 0x14c2ac86070bb2 0xa2c3cc861301ea 0x1d3a019c0330ba2 0x5740b085a5135e))) (q (q (w 0x278a029c249048a 0x16c6fc40f5841a 0x1594275882c824b 0x10dc5c883190ff6) (w 0x3034427827d087e 0x30ea110c0ef08ba 0x3bc5c883191972 0x9ce068822388ba)) (q (w 0xfaa18cc5b71461 0x116c29e82e3119a 0x1206556816e868b 0xaa22acc0cb0c41) (w 0x13c1a442a18542 0xc0403b80b2809f 0x3241ec82b3060a 0x1d2c16a83e7009e)))) (q (q (q (w 0x104c599846b11ba 0x174c2b68705091a 0xed420584d31592 0x102c30b84aa8167) (w 0x2a9c23a85b7872a 0xed42698ac90166 0x2a4a059c0e50816 0x16dc5534729871e)) (q (w 0x16de23a87291592 0x3241ed85ab13e9 0xc74222846b009e 0xed407280b30b6e) (w 0x29d2027c7050816 0x1134059c3d70566 0x100420182d50b56 0x11d4027840b076a))) (q (q (w 0x2fc159823a809f 0xed42d585b507ae 0x2fc56e82a4817f 0x1ed41b983970e62) (w 0x102c1da871d0692 0x2fe23a80c91592 0x22f416a85ab0165 0x11d405f80e50802)) (q (w 0x1c14564840b076a 0x1c5c3a140b3809e 0x2b2405983db0b96 0x13c3a4840b076a) (w 0xf642e582f88167 0x80c64340bf87b6 0x17cc13c8d4b012a 0x11c438e8025043e)))))) (q (q (q (q (q (w 0x113405f42038722 0x134c3a2804f0e92 0x2fe1da840b0166 0xd24072889b0801) (w 0x2540168a828477 0x8ec17683910406 0x11c4189821f04f2 0x134c02787050192)) (q (w 0x2fc05983b50816 0x13e3088acc805b 0x9fa059c5cb0e85 0xebc34483ed01de) (w 0x2f4205fc82d0bc2 0x1fdc05f862f1aee 0x326416e82d7004a 0x31742ed85ef0666))) (q (q (w 0xf042468705004a 0x2fe016873f05ae 0x17bc199848d1931 0x912101c0250bb6) (w 0x114c00586dd14fa 0x2a10fc025091a 0x9c4101821f0d82 0x31742ed85ef0666)) (q (w 0xb5c1e08705004a 0xb439f82df05ba 0x2fc64c84348407 0x17bc19982d70406) (w 0x1cfc0128c5d0bb6 0x2fe1e0848d005a 0x9424683c11c2d 0x9fc33f86b48407)))) (q (q (q (w 0x10d41f880ef0886 0x1c1462e83330406 0x2fc71083c1091a 0x1cfc01285db0bde) (w 0xd745f4421f805a 0x3174199848d0782 0x942ed85ef1c42 0x165a11dc02d0e7e)) (q (w 0x23c42dc834b1b2a 0xfc429c873917d2 0x80c10f87f713e2 0x388411d87490c2e) (w 0xccc28f871d017e 0x9462e85db0bde 0xf04246802d0e7e 0x9a45fd8202817f))) (q (q (w 0x31742f78333017e 0xb439f80250bb6 0x9fc288800a805b 0x281c4738b910056) (w 0x2aac32f80c70d02 0x31bc21b86a10cf6 0xcb41348b85199a 0xb43a0845d0bb6)) (q (w 0x2fc662882c817f 0x33345a582dd05be 0x159422e85db065a 0x91205fc02d0e82) (w 0xdd459442039042 0xebc076800b0406 0x2fc42283f10b4e 0xb43a0845d170a))))) (q (q (q (q (w 0x80e021862a817f 0x13ba05fc0bf0049 0x17cc012421f8732 0x2fe05f87048477) (w 0xc441ad871d19e9 0x10dc2ed89ed087e 0xfd401e808c854b 0x34406587430c56)) (q (w 0x153c29787390192 0x10dc18882a51746 0x31742f78433087e 0x176c4f680bf0e7e) (w 0x236012802d0e82 0x17f2152c4590859 0x11fc1f942ed9086 0xe4c025837085f3))) (q (q (w 0xb43a08aa7012a 0x12e05f873f05f2 0xbe402581230aa5 0x7c43a68749043e) (w 0x1fdc134853904f2 0x31742f784370922 0x1c7404681450dd6 0x942ed80bf0e7e)) (q (w 0x154a025c02d0e82 0xa3c39c408d880e 0x46c0918211154e 0x1d0410f82f9011a) (w 0x1c7405f873f005a 0xe140598926811b 0x2343a489a11236 0x2fc39f8a4f0dd6)))) (q (q (q (w 0x1d040128233048a 0x27cc0b7408d805a 0x117c522841d0caa 0x10cc21f80d1011a) (w 0x8cc28885ef048a 0xf0402581cf04ea 0x176c05f802d0e82 0xb60058705004a)) (q (w 0x12e527845514a5 0x2abc238838f1bc9 0x2dc1a4408d805a 0xc4453f85a91782) (w 0xad417084e51066 0x104c1848307057a 0xe541cd8aa71112 0x2ce016873d06e6))) (q (q (w 0x23405984751bc9 0x176c3fb85450e0a 0xb44908749155e 0x2cc54c87408167) (w 0x2ce012802d0e7a 0x2de3148cc31455 0x153c2a18541177e 0x2c06a87f70f7e)) (q (w 0x2fe016873d0e0a 0x46e62e8529016d 0x1d2411d80bf0e95 0xb419c873c817f) (w 0x36423a873e83e3 0x30a10fc02d0e7a 0x14e427d84fd07f2 0xe6c13487f704f2))))))) (q (q (q (q (q (q (w 0x9430b84af0962 0x30410f85d3097a 0x7c43a080d90e7e 0xb439e80bf0a0e) (w 0x15da059c0b30e8a 0x23b40ec40bf86ee 0x87e06a82488187 0x317410f84ad015d)) (q (w 0x1d243df823b0e96 0xb439e870501aa 0x30e38e80c2815f 0x7ec0fe88b3113d) (w 0x2c0618739034a 0x115460b84fd02f6 0x30e2e984bd0166 0x1d2405787bf0525))) (q (q (w 0x2cc38280d51576 0x762057c02d0e7a 0xf8c38e80af0aaa 0x2be00580c303e2) (w 0x1c2a061c71d1a89 0xbac62e86a70596 0x221c05e815b05e2 0x8bc2d985c70fe6)) (q (w 0x48c061856304c2 0x115414484ff0242 0x1cf4005824b097a 0x940598105005a) (w 0x1ce411b811a8187 0x2cc3ff83590186 0x943df85db17ce 0x1cf405785070e92)))) (q (q (q (w 0x2d3c33d411b805a 0x1140a6865d0d5e 0xd6408d825504ae 0x1efc2ed87ff17ce) (w 0x1d2427180b3097e 0xb439e80af0a0e 0x2be0618739004a 0x1dda08dc0d50d51)) (q (w 0x3540fa414d9656 0x2e8c334814d0e0a 0x2c39c802d0e7a 0x1ce4057827b04fa) (w 0x3192057c0250186 0x14ec22c845f109a 0x77433240c38e8a 0xdfc35c857d0aee))) (q (q (w 0x14ec1f187e708ca 0x1c1406a800a83f7 0xb439e80b31576 0x2cc06181fb046f) (w 0x2ea061c0af0e8a 0x94c005811f1656 0x19a40c686210c8a 0x77402085fd03a6)) (q (w 0x16942ce85a30aee 0x306c2798307057a 0xd4c49e89d506ee 0xb439e80c3061e) (w 0x2bc3a2853b0166 0x2ee28c87448083 0x9c400587c70e09 0x2ee016873d0176))))) (q (q (q (q (w 0x30e3528bab0ed9 0x47e3a2853b070a 0x1f9a061c53b0185 0x30c1a7837f046e) (w 0x10408f874507c6 0x10605980af0176 0xc241a982b50fcd 0x2a9c4448413060e)) (q (w 0x37941b983950736 0x2cc22a8705011a 0x1cf4020874907c6 0x2a643a0848d005a) (w 0x1db2020c02d0e7a 0x92057c9b103c6 0xb439e8a710082 0xeac15a8aac804b))) (q (q (w 0xf241e6802b02de 0xf82020c0d50952 0xd1a059c847008a 0x1cf2012c0250866) (w 0x943a1802d1512 0x47e25186a08177 0x1d2430b84751749 0x7760f887410176)) (q (w 0x2cfc56183730ebd 0x1c840468aa708d6 0x185c0128743005a 0x1d0438280bb0e92) (w 0x5b2046c1dd03e2 0x14b426180d50696 0x26e41e383cd154e 0x7740468433088e)))) (q (q (q (w 0xb4390873d0e0a 0x7c43a080250e86 0x4ea012c02d155e 0xaec389402d81b2) (w 0x2ee13e82ec811b 0x9720b6c0e10535 0x7760d4892d0b56 0x1ae35089bf00d5)) (q (w 0x31b42a2846306ad 0x7c61f38a4283c7 0x2f320fdc8a10bdd 0x8d40b08053106a) (w 0x91412485a50466 0xc0400f820280a7 0x3ac30d42038612 0x2e8c6d2423781ce))) (q (q (w 0x10f43b1423b84fa 0x95613a866c84a7 0x9c627e8b550a01 0x26920e5c1cb0049) (w 0xa3e3c7878d122a 0x97449785210f39 0xb745404293842a 0x7ec3bb429b8a76)) (q (w 0x71e0e3802483f7 0x314c54e8b030f49 0x56c16a82dd0f3e 0x1e7a165c1630f3a) (w 0x1e9402e861312e6 0x6b44238279081a 0x3c430d868d02f2 0xb2c1f583ef08aa)))))) (q (q (q (q (q (w 0x5840b1879d0b96 0xbb6118898f0f0a 0x18fc4a7835f0b31 0x141c3098c530aa2) (w 0x211c20687a505f3 0x26140bc879f035a 0x172c30d82cb0d1a 0xbb43ce85a30762)) (q (w 0x263c41f816102c6 0x1cac1f180d90f0a 0x16f443a41ad8462 0xf4a165c4831c1a) (w 0x1cac17c42ed890e 0x2bc45eb431d85da 0x1cac4a788c913b6 0x173414886070bca))) (q (q (w 0x1c42196c6130aa2 0xbcc492817b116e 0x181c2e08a6d0016 0x2a19cc0250b9a) (w 0x17d419c8767035a 0x184c2a88291004a 0xbb43c8831d0f3a 0x6ea0d6c32d0a16)) (q (w 0x13ec27e82d502f6 0xb543a841bb81de 0xc6413c8b9f04b6 0x17342a880ef0376) (w 0x121423f8bd68377 0xbb61ac8a2684b7 0x266a18cc385172d 0x9c6ec431d8a4e)))) (q (q (q (w 0x1eca19cc0b3065b 0x28e3dc87ad0146 0x4521a3c0d51055 0x1a8428b80c7139e) (w 0x2aec54a83ad056a 0xd265c083c9079a 0x94c3b183470015 0x1aa4059851684a7)) (q (w 0x11ac2388324869f 0xb4422587b486a7 0x32241b9835785a6 0x102c250435f8566) (w 0x26fc0508c088727 0xb3c51a83270622 0x1b5461183930d86 0xd3416a835f1256))) (q (q (w 0x1ec644830506e6 0xacc01281290d8e 0x28624682ab02aa 0x1dd44278bb91935) (w 0x2a34283814b0a3e 0x52e393872f097e 0x52c35f8b670015 0x3646448305069a)) (q (w 0x94363829d00f6 0x123415589f90566 0xdcc6b4414b8d92 0x185c5dd84ab0036) (w 0x312428f85eb0866 0xacc1a982cf0816 0xd3636385db0556 0xcd42b586170b21))))) (q (q (q (q (w 0x1b141a683130a66 0xd3636382ab03aa 0x184419e83350961 0x378a1afc4730d8e) (w 0xb3c1da840b05ee 0xbde2e7847306be 0x174c27e84330b01 0x554362834d109e)) (q (w 0xac426c851f0d8e 0xb3c205835313f2 0xbda167c2ab067e 0xaac0aa86c71002) (w 0x2c63886c285ef 0xacc17b82cf0b96 0x1c8a167c2ab0e06 0x143438180a10ac6))) (q (q (w 0x5540ab86c7059e 0x354c1ab40a18556 0x185c66440a18142 0x2b94318827908aa) (w 0x1d1c084872f0a16 0x1b2c0ea86c701de 0x1b2c381814b0d92 0xaac050833d062e)) (q (w 0x198c6b6800a8213 0x218c6e582d70bc2 0x10ec125870300f6 0x4a4084839f004a) (w 0xb1c35f83270566 0x1b1c15580a10d92 0x42457687348213 0x426155833d066a)))) (q (q (q (w 0xf3c52a84770965 0x1b1c30b82ab15da 0x89c28681c4859f 0x1c0c365814b0106) (w 0xe6c19282d115ae 0x5544fc82cf071e 0x185c08480a10556 0xb7418142cf8d8e)) (q (w 0x2d3438186d500ee 0xacc1588c490b06 0x28436482ab02aa 0x6c08482d106e6) (w 0x1b5217bc6c70736 0x141c01287031b96 0xb4417b83178a1a 0x1b2415582b30d8e))) (q (q (w 0x1b1a17bc1090142 0xc5e15582b3062e 0xb5416e87730e5d 0x940a5872310c6) (w 0xc5c15581550566 0x45a0a5c0a10d92 0x2743ff823b1906 0x184041853901de)) (q (w 0x2c0e285990d96 0x27e40a582271646 0x185c24682ab02aa 0x28436483170d8e) (w 0xb3c36282ab0e06 0x37fc08482d105ee 0x2a04ec0a10d92 0x2b7c18240a19446)))))))) (q (q (q (q (q (w 0xb5400d8863004a 0xac4363850113f6 0xaac0aa89f90566 0x2a084c09d0dc2) (w 0x42428580250e76 0x1b2415986c70ba6 0x394548414b8d7e 0xed406483d50fbe)) (q (w 0x4e409a8408859f 0x6fc05482cf0266 0xcf41da82ab0f8a 0x8a418982f50682) (w 0x2fec21640a98d8e 0x39c013862a826b 0xa9408b81190622 0xc1418482e10a3a))) (q (q (w 0x1b2c36280ad00c2 0xb4c05485d70b9e 0x354c4ee852d102e 0xb441a084b91802) (w 0xacc4fd801b0452 0x27437086bf0daa 0x8a42ca86c7004a 0x354c4fd83130036)) (q (w 0xaac0ea86c705a2 0x1b844ee851f004a 0x1afc36a82b3013a 0xacc0a586d50142) (w 0xaac38186c90d7e 0x2a638182aa8143 0xd044fd89bd0035 0x6a41688d53010a)))) (q (q (q (w 0x27437082b30d8e 0x357436541398152 0x337c285871f0d8a 0x18418282dd0e5e) (w 0xaac0aa82b1015a 0x1b1c09c8025044e 0x27ec00d83411aa6 0x27437080a90566)) (q (w 0xf8c168831305e6 0x334c39140a18142 0x5540ab80e501de 0xacc44086c28153) (w 0x1b2209cc09d0dc2 0x17542e986cb0442 0x2a3426781090a3e 0x27e409486c70a0e))) (q (q (w 0x1b8405082ab0272 0x273c08b4109813a 0x80c31580c7092a 0x10fc21b83110d42) (w 0x17b42ce85f11802 0x1b5428f80cb01a2 0x27437087030212 0x52e00582ab0566)) (q (w 0x18ac18884371455 0xdf400580cb01a2 0x218c64482d905c2 0x52c624850d004a) (w 0x1b1c38181090daa 0x27437081390566 0x2592084c2ab0142 0xc2209ccc89092a))))) (q (q (w 0x7140308119092a 0x4e4012850d0452 0x5544fc86c712be 0x28415589fb0036) (w 0x2c04e86e10566 0x27615581090e06 0x2862e784871b55 0x4da07dc10501f5)) (q (w 0x11d412d41098ba2 0x4e62dd825e826f 0x28fa0a5c0e10355 0x15540d041ab8c2a) (w 0x6fe6a181d88343 0x10aa0eac611093d 0x2218b66 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,10847144930335655264275),(3,220453289377796),(4,72543666685635768194596997),(5,52),(7,119860593524869),(8,247725470450524196),(10,119860593524871),(12,119860593524883),(13,657604719426961424),(18,1376296),(22,123709421158485),(25,140202094755926),(26,8187912261),(27,73752592523266994365309061),(28,9003002018649834406021),(29,139649050722388),(32,247615816287224993892413014041),(37,4990005140187388196233125818408968),(38,125354057506916),(39,1148550411231813822),(41,4169428060559989088276),(43,986405426315788420),(44,855772999709761677),(46,1148550411634589886),(47,34156213048129349400985616),(50,391835709717291015),(53,2271877492634384626566694634569744),(55,238713322386694149),(58,436871705521192977),(62,31133049948863736154619920),(69,5192915901400552931151704545722501),(70,125350030385176),(71,29138736037893),(77,4685936895723972141081),(78,108311694327940),(80,77076990962235442539315332),(81,9372026979814160187460),(83,9076798001593970188423),(84,9408695251137108058135),(87,572017632728195119),(89,34088551882759),(91,3136297815086893219884),(92,56629546852399),(93,572024226576769071),(94,999917328870719671),(95,62129789829199),(96,1085494519158989007),(97,572019281995890735),(98,1108009217821417495),(99,218254735982601),(102,9445881510652964200638),(105,1824027675456184396),(108,712789),(110,42374213577181429352227435052864430230),(113,123709890871445),(121,51682885427207),(122,508963388110790697),(125,100615448461398),(132,140754602909879),(141,3173222820734921252885),(143,119688342164335497415589956),(146,9076694405056833142919),(147,1148531717184864401),(148,80273342496881),(149,122603130593365),(150,792722604590989448),(152,6715272442052010745876),(154,6510305312),(155,122609976574048),(156,8191322751510859112615),(157,123709421158486),(158,53327991848977),(160,314470925859565401035781029964),(165,981903480318443653),(166,1787975785001689094),(167,1130522268021588116),(168,218259904036963),(172,999917327058485393),(175,463924641380319239),(178,47832447131655),(182,9002979499001959817349),(183,10773348923201055662084),(184,43985028718597),(186,11275640964),(187,5192893617573409778599405383106694),(188,11953940565910712549380),(190,3209994707843976339481),(195,89070173782152),(198,17531416839961858464342022),(199,628947897750361596845895303334),(200,30829600855720029130375172),(202,594281042293027106009832898692),(208,72846304058972241673969799),(210,819750800968704134),(211,1035923583082487942),(213,140202833543330),(214,1148550411634606176),(216,21103786592985056144139077716493352964),(221,631422266376505425373113540633),(223,1107986675685245078),(227,8560118003803140194344),(229,8560118009300698333224),(232,77077544251975361669415054),(233,220455974060076),(234,9408924968811555643554),(235,1130524467044843668),(236,1425570),(237,9408924972111030050978),(238,8855468541823028633617),(241,572013783364001862),(245,572013781216280623),(247,3318039),(248,1824027674583752774),(249,14646962521644095184919),(250,30238247649287),(251,12819243173),(252,1144046262788145329),(253,73752444949314399721938997),(256,122056663548051),(257,1842016232623218706),(258,21442624430087),(263,119687825367244666030006296),(264,69822948237338),(271,46732801245209),(272,972894631259308211),(273,38386973832958182785490948),(278,77078097879504492963487906),(283,1751930493294796804),(285,1819524072674353205),(287,91880170278820815613206537),(294,62127776047145),(295,508960090381574231),(296,77380661375799829842084023),(297,954863183070674969),(298,222108596944940),(302,1108011409998159889),(304,855785096552431766),(305,77077802650515278864507046),(308,8523595838),(312,631423777533779945867128914054),(313,314466089639593440526574231573),(314,884795),(320,12818825270),(322,4685972950911551987756),(323,1153061708849963198),(326,123709420339286),(327,76775645018628802216624176),(329,9076806952710480142353),(333,6789226047683496304727),(334,463918594066292761),(336,77380144857950868460667007),(339,29140078370836),(342,896305396087570564),(343,950348591616016516),(344,124804368744580),(348,8302007727800557142149),(351,131955690741894),(352,5172633493306766826251792895574064),(353,4685981949312767434761),(357,9408924972660920344783),(370,36876406948845091201581102),(371,8449613206687674122437),(374,33854018585813373099032620),(375,9408879933364500881543),(377,117661570228358),(378,126457663250566),(380,9408924972111030304930),(381,53332018634777),(392,224306412503116),(394,923326993851793540),(396,572019281996062817),(397,932334193106534532),(398,572019281995890765),(399,62125561405457),(400,986377388634980484),(401,572024229798355023),(402,119860593524899),(405,6241755206),(406,3099219650765100589062),(408,77380144830941917630374050),(411,140202833830071),(412,207992666979528472166138044437),(413,1080995317242536077),(417,631416522429119541329473060934),(418,508963389251969103),(419,50583239565337),(420,34155954861285006192615444),(423,227806962269929492498805596184),(425,1013432526134935715),(429,224854020571180),(430,69826572378191),(432,9445881510652762636450),(433,441400596197974035),(434,963870381587210260),(435,1013428677709955093),(438,131956228137166),(439,1148536116372553878),(444,77379554481075710623146066),(445,28110698524368806397255684),(449,508967237811183693),(453,549493036447866899),(454,38386973864502624180953141),(462,31133160660866022603169801),(464,53332421566544),(465,118478493705750165850341382),(466,1071984270166769830),(468,74357830281905344559308966),(473,14351972260597132320786),(475,1098998720098902164),(476,1148550411634647254),(478,8523395679932774629508),(479,1297059234885861385),(481,1751951388109856789),(485,3541923490836615577604),(488,31133418946813198321754137),(489,140203907670238),(492,990910679573102740),(494,53332153065504),(496,34088551882774),(499,8523456582),(506,8449599695888791535749),(507,1153045214564909269),(509,936845489248239751),(510,14966907031),(512,999917878962077846),(515,1564834),(518,314455812589526081664652034054),(524,968375087236694163),(525,3542193743102302847003),(527,495452588557656105),(529,972894624278814761),(530,631423777755140872551546732710),(531,255033179546553311831286497284),(532,88255274563533723457126437),(535,968389382498730167),(538,8523595823),(540,490921499461754888),(541,47833319546887),(544,33853465142953269151776784),(551,314467901847722229605935030295),(553,110621398517234025747955790),(563,1080982120351064196),(566,123159664394325),(567,238718270792998917),(574,1153061708313092311),(576,247615211566051757398566412292),(581,76775054650753708889129102),(593,572024229395554372),(594,9371900821838244265992),(595,12027736550504988786756),(596,414377898519330841),(602,131956696711192),(605,213861857525859),(612,972894630654484501),(614,8188059739),(615,127558852305022),(616,67075779764269),(617,8523409190731657134287),(618,126458200227942),(619,255036504203215198506912636946),(621,1062977070777794724),(624,8449622213886928781460),(634,8449599695888791928980),(635,69825498570799),(639,122060220588186),(641,6778626056),(642,69219305198682468769243342),(648,3959857188),(651,414377900196921350),(653,1031445275444158597),(657,382835108136296470),(658,15436669071),(661,3099300731501378945030),(666,1080994218066485445),(667,8523653165),(676,59926940852244),(678,2555860942179922658157415312334866),(679,69822545502228),(683,1769943792292634630),(684,14646953499050939301892),(685,69825498677327),(689,118209782366374),(690,8523472967),(691,5172623587974540044265836049186978),(692,38387490413872933992087596),(696,9408839394920943370390),(697,4685896364976660398124),(700,999908531435061383),(701,4169450593401734242312),(706,27203708975707365537128454),(707,30225101070441715889020934),(711,14647264289761727758386),(728,4649007398023202439239),(740,1040450275608510599),(755,59380138156052),(762,17114734799),(763,628947897750361596845895565510),(767,15089828494601804316697),(769,29319919505382922273423385),(770,9076883569987023781972),(773,1153061708313116862),(774,113260906021007),(781,213856219611140),(782,17114521747),(783,216055242866692),(784,218254266122244),(785,101167352037511),(786,213858904293420),(787,222652312633348),(788,3320765255823988736044),(789,224851335888900),(790,1148541614467752086),(793,3252501),(795,3318037),(796,3186967),(798,3252503),(799,9408924972111030304974),(800,609133602644441458769637146649),(806,3318049),(807,3350817),(809,3219749),(810,3252517),(812,3350821),(813,3186983),(815,3252519),(816,53332421566486),(818,216057927548972),(819,215510721765392),(820,217707194990636),(821,213861052039244),(822,222105241501740),(823,9408695262688423854230),(828,3350833),(829,216060075294796),(830,220458121805900),(833,9408879927867479441540),(837,1787976885586771972),(839,3219781),(840,3252549),(841,3318085),(843,14966317166),(845,3252551),(846,222657145061452),(847,14647120165776485146642),(848,217709342736460),(849,14757800630218742456338),(850,572024230469304367),(853,67625804152854),(854,224307217989731),(856,222108194734179),(857,3187055),(859,3318109),(861,283758665985802284),(862,3318111),(863,1026900988382969956),(864,38387564002666652413140998),(865,954843394345042004),(866,1143994578694602878),(867,131951194325124),(868,963850593599782998),(869,819735405523927094),(874,1035908187637710950),(877,80273342496792),(880,1008886589873487968),(881,80273342496820),(882,1040435979876753558),(884,454910295165706265),(886,30830781591473526803578884),(888,62129185398829),(894,9445881510652964102334),(899,20272998840449095883848815497691119660),(907,972894627433422949),(914,8449581680389629706388),(918,1148539962515472529),(920,131956026753228),(921,1966243),(923,131956496638158),(925,55529901039657),(935,1955562061586669551620),(937,30226466282644251840389124),(938,67073766473773),(939,2140070039669958844441),(940,1026944425064693846),(941,55531041890345),(942,8302016734450324480084),(944,1955562061588078952454),(950,67627347927078),(953,8560329707622524969126),(955,3691421716),(956,38387453461827544915828780),(957,14352138881137014849580),(958,11953999126450703827014),(959,55531041890329),(960,1148541614467514530),(965,67077793226760),(971,132506252148898),(976,4169324483266855952406),(980,1004359347591372841),(983,3579091720553550413856),(987,6510190624),(989,56631157776466),(990,29319956398883712532529156),(991,7583998029),(992,17114325154),(993,69826572492892),(996,46732935602201),(997,5704704025),(998,463909248217432086),(999,56631157776406),(1000,1071984270166614182),(1001,391843406298685460),(1002,4685905389770248912958),(1003,77078097798420454123036742),(1004,968390476573835348),(1005,14646962506250126950404),(1006,51682885394454),(1008,9408839395470833500310),(1009,1040476),(1010,60480052568134),(1011,3542202753600629358668),(1012,5704687621),(1013,56630687965263),(1014,1148519072331514006),(1015,3800470679780029833225),(1016,1148519072331612183),(1017,101708449775640),(1018,118209849516210),(1019,8523726942),(1020,30240126828564),(1022,8560320698775009263749),(1023,8523726910),(1025,3172948079714691497988),(1026,30240126607365),(1027,140202833264782),(1028,55528894136325),(1029,30238717452295),(1030,14295687315),(1031,69826572435535),(1032,125351909761048),(1033,1107986675685277846),(1034,8265141262350816952470),(1035,56631627382820),(1036,4685977454512052117548),(1037,572024230469533743),(1038,571986292754423846),(1039,55617339886213690410459230),(1040,16118796218247631296296920847959080966),(1041,73753330465089728425566225),(1042,572019281996062807),(1043,968375085894385718),(1044,13429734139950069620777),(1047,69826370822199),(1048,51682885427219),(1049,3136320334185749331972),(1050,31131979875570177766735876),(1051,73753330478608783041462468),(1052,9002970490152766119957),(1053,1941626),(1054,117653986000981),(1055,3691421732),(1056,178676679950412),(1057,61026586763311),(1058,572010484829143110),(1059,34088551882790),(1060,279802256127927155684253409284),(1061,454892702644117542),(1062,4169455102501000265774),(1063,8523710556),(1064,50583239294981),(1065,1080989267109191734),(1066,62128917282848),(1067,567488191557648428),(1068,8188207149),(1069,140749837828258),(1070,4169324478868675223593),(1073,38487470710809),(1074,27204041017110587913723908),(1076,55528894382121),(1077,495452589698506793),(1078,508960088904769543),(1079,508960088904769561),(1080,382836208453320729),(1082,1148555360108077278),(1083,62128917102660),(1084,56628540219439),(1085,59379802611732),(1087,753747),(1088,6510256196),(1089,77078245480477026371338320),(1090,17114554581),(1093,69825297104947),(1094,37936708091909),(1096,4827785482278566801817606686490711),(1097,16845750434),(1098,1148553160883396798),(1103,30240126844950),(1106,604181237950323938583386914886),(1108,1148555359906676919),(1109,247727118711201797),(1110,454892702577008665),(1111,55531511652393),(1112,56630687752199),(1114,73752592523266994364391474),(1115,454892702174330905),(1118,9076811516241478590614),(1119,4649007398023202455628),(1122,9002984003701568995476),(1123,62129185398825),(1124,9445818464106941358256),(1125,26391030841369),(1127,495452589698629654),(1128,62127104794641),(1129,1044962114592628775),(1130,572024230469492830),(1131,140203773452450),(1132,15089675365617135403014),(1133,105007051874326),(1137,9003092097782495125521),(1138,60480052568102),(1139,62128917086216),(1140,38387490413869084560539692),(1141,6789226047682825166935),(1144,16174686370),(1145,1085491217603944610),(1148,9445818456959042117839),(1149,8188207205),(1150,609136323133165828765366542398),(1153,62126970511368),(1156,126458401448087),(1157,56631426015279),(1158,1810559),(1159,9002984002601855647871),(1160,1148519072331612326),(1161,56631157776422),(1162,8855473099851636269140),(1163,1080981565830127687),(1164,56630687973398),(1165,62128917299232),(1166,13355319304),(1167,212951378718396210410770571270),(1168,69826572509278),(1171,604181238024403641153798479893),(1172,123709488275639),(1175,62129655119889),(1176,8523364137141049639047),(1177,60480052453414),(1178,999899733463056529),(1180,140200551833762),(1182,6375989316),(1183,8560329705974398378119),(1184,4685981960860659458085),(1185,279805279438555332391464910852),(1186,1153045214162247885),(1187,9408924972660718698658),(1188,110621361578704934185582662),(1189,1080943078694789144),(1192,8855473062466562695209),(1193,508960090381459488),(1197,1148553161084747938),(1198,8254824468),(1199,6174449684),(1200,11879596177),(1201,1787959290313760772),(1202,22542136057876),(1203,69825498669118),(1204,123314603001751481291939888),(1205,572019281996030039),(1206,267424066136799147540685094982),(1207,3173083187703512612868),(1208,633902378359595112352035946518),(1209,77380661294669605875671081),(1210,1148555359436914850),(1212,34088551653395),(1213,53332153065480),(1214,572010485097603104),(1215,47834124582919),(1216,604183656060532902276514807956),(1218,463924642386993193),(1219,26391030824985),(1220,1148550411030552738),(1221,69822679752751),(1224,29140346839060),(1225,1153045214363582677),(1227,8265141262350884061334),(1228,22542136057878),(1231,140749837713553),(1232,8523751525),(1233,1026937271796768852),(1234,62129789739056),(1235,62128917225504),(1236,53881573171255),(1237,753723),(1238,9408965508355497582782),(1239,508963389318750249),(1240,69827176046639),(1241,9445818447610508075117),(1242,633898146602546530435076145214),(1243,4132561611055247695909),(1244,59380406648917),(1245,972895731106496695),(1249,167681563672652),(1253,5704917069),(1254,9408839395470833008723),(1255,56631425687559),(1256,56631627227183),(1257,59380540940324),(1258,56631426277455),(1259,463901000940683289),(1260,105007051849766),(1261,9408924972660920287408),(1263,96114288681857373186736174),(1267,56631627014151),(1268,9003002018100078477460),(1269,43985163067417),(1270,572024229395554336),(1271,6778396717),(1272,69825297080375),(1273,4021845122763840700453),(1275,123314566121771383975936044),(1277,53330877554705),(1282,6174416941),(1284,963850593599782997),(1285,4686022494356817854511),(1289,1153061707440439407),(1290,38387527302855832113430532),(1291,572024229395554366),(1292,1144011620587798544),(1293,1148555360443703518),(1295,139652339761278),(1296,1085494518219399313),(1298,33853944789827131569438764),(1299,33854018585804027250196524),(1302,8892375605650314944687),(1307,55530035027973),(1308,999917878961684551),(1309,936845489248256133),(1313,1824027674583752780),(1314,1783495277937418316),(1315,1004420928631717972),(1316,1148536114828992690),(1317,62129185620016),(1319,53332622385169),(1321,609133602644441458769033109512),(1324,131955757547605),(1326,30527516988283608685920260),(1327,633902378359595187678180262094),(1329,436893149622231072),(1330,53331616104480),(1331,53332018831392),(1332,6778798157),(1334,1040435979809603719),(1335,2089231806845254059076751080964100),(1337,311994743623349231121865490508),(1341,131407076188294),(1342,8214690355266556165292223898001429),(1346,62129789771824),(1348,7584129109),(1349,549501284395827208),(1350,8892393620049025999012),(1351,72544330867513709645316279),(1352,74357424381469331744276614),(1353,123709488275664),(1354,62129319985231),(1355,56630687957060),(1356,8523620437),(1357,62128917299292),(1360,9076770979996407218326),(1364,391843405828792327),(1365,28413077566733106960080900),(1368,9408965508355497320610),(1369,62126970576913),(1371,55531511914516),(1374,391858252256043033),(1377,9445818456959444811921),(1386,1153061708313141438),(1388,9076770979996205965462),(1389,88859811125191751070040070),(1392,9076838537839242788999),(1395,70126220951342823417462991),(1396,1130525566757953671),(1397,69826572509246),(1398,140202833838288),(1399,1098999269854716051),(1404,609136020754362200886062203014),(1405,53332153065494),(1406,62127104729095),(1407,1108005919353659542),(1408,1148518522240155798),(1409,1941631),(1411,7932955736241568268438),(1413,12012920852),(1414,8188076117),(1418,906210194089666827543739220009),(1419,8523251547150365376678),(1422,1837528577726980174),(1426,118478530806414892184436742),(1429,1787975784867209222),(1430,119860593524760),(1432,36875742730930105991970822),(1433,1148550411634614491),(1435,50581092057133),(1436,131957436235919),(1437,391858251249393671),(1440,27204004159657838140555282),(1441,1153061705090981983),(1442,9261373532570748764310),(1443,60480052191239),(1444,9261373532570816012438),(1445,69826371133527),(1448,999899733463056526),(1452,571985728915503451014106456151),(1454,29139474259987),(1457,7822077086474583859225),(1459,55529028624425),(1460,454892702778163205),(1461,463893304023654407),(1462,1148550411231920273),(1463,463901001746030614),(1465,47833453633555),(1466,56630687506451),(1467,9445746397716005175508),(1469,60480052543575),(1472,54432000286740),(1474,51682885181459),(1475,4649011904371877331020),(1476,4169419075903608242180),(1477,47832447107091),(1481,1080985416268259360),(1482,1148555359436914863),(1484,302088200883787143912926838834),(1488,62128917299285),(1489,69822679785517),(1490,1153054010859307213),(1491,1148553161084690594),(1492,53332421533776),(1493,62127776063527),(1494,140204511772897),(1495,69826572312624),(1496,14757823148216879308818),(1497,391835709247488007),(1499,161085299392611),(1500,69826371084375),(1502,38386900045993434027507756),(1503,46733204037657),(1505,1022438075987951764),(1508,30829305680793252013326340),(1514,30224768984008543076139012),(1515,1008926177124515936),(1517,53332153065540),(1520,59379735519302),(1521,572013781216305199),(1522,454892702778335252),(1523,572024230469156911),(1524,3542193746401240399948),(1528,1153061709118423223),(1529,631424986976148929156377723030),(1531,1783478785128718412),(1532,13503521126143398363185),(1533,778331),(1535,391847256133115929),(1536,56631426146372),(1539,72846304058976641062584484),(1541,53332018872340),(1543,30829748429675369062522886),(1546,454892702644117512),(1548,391843406902665236),(1550,9076838540038198648975),(1551,62129185718357),(1552,463904850171043881),(1553,463901001410486280),(1554,9408852906269715611783),(1555,1112515566226948150),(1560,29017724939481407440912404),(1561,9445881521099197178046),(1562,67077793497165),(1563,34156176226718040426446926),(1564,62129789599789),(1566,53332622925904),(1567,968378385838825638),(1568,1103486374659940518),(1570,31131795439656287464644612),(1574,30225285519868054475153412),(1577,1148550411634647238),(1578,38085258954455229361668140),(1579,69825901322327),(1581,508963389520125993),(1582,1040492),(1583,4169428084752600719385),(1584,33853944789819433645621292),(1585,1040432131183337622),(1586,62129789829217),(1588,387338707159687188),(1589,118209849516198),(1590,8523489359),(1591,572019281593335895),(1595,56629546967087),(1598,9445881440274957656089),(1599,53331481591816),(1600,2089231806845364757556692634509333),(1601,222657547345936),(1602,3542036096222341898256),(1604,43985028849689),(1605,123616465476733266517180420),(1606,283753167957860360),(1609,17531453724441157293981700),(1610,441403896880578610),(1614,26391030702085),(1617,7248535643),(1618,745557),(1619,88859811120683203371794438),(1620,252556090025577527100190015492),(1622,62129655373895),(1623,123616428434603792144596998),(1624,7305658333200229924999),(1626,8523210791),(1627,932341889620869256),(1630,250091091976681944363867111428),(1631,237713202851774116047855476780),(1633,3431477246563149266988),(1635,884787),(1637,1992356458997481521156),(1638,69825498636335),(1640,131406002446473),(1642,1783487578738401321),(1643,217709544120398),(1644,27204041017110589860069415),(1645,65894058047291064350457910),(1646,382836208453361669),(1656,1153061708514443439),(1658,1327151),(1660,2210953498543565441169770309369862),(1661,12819292322),(1662,123151745458197),(1663,6174449700),(1664,131948912222229),(1665,77380660758732454125559833),(1670,140753663099042),(1673,9076820505846466666662),(1678,72846340961463739385921686),(1679,53331011706888),(1680,9445746396616090771590),(1681,117661570228367),(1683,8818399452329718177942),(1687,1040432681274589334),(1688,9408965504507206820023),(1689,29140413947945),(1690,17593863929873),(1691,1130507972356915350),(1694,1144014920800567422),(1696,77380144830941916288123055),(1699,727939572700690847966047551493),(1701,1013423728363749521),(1702,62127776047141),(1707,3959857172),(1708,571983915489803958286568579094),(1713,30829932870091758138081284),(1714,423386197420032007),(1717,1031444175731146949),(1719,360325355799781397),(1722,16949421718934404128692279803545534468),(1724,69825095983126),(1725,3099161102320341663748),(1726,28412966872728175315566596),(1727,571987392802971689),(1728,990910679573102613),(1729,9076870067984973611171),(1730,950363987329343654),(1731,982941922646356913473246666773),(1732,3800421122591875735577),(1733,3579060193706555678737),(1735,64986330592854370226831414),(1736,4132331908230315040784),(1737,53331011772433),(1739,9261364524272049627332),(1743,60480052510807),(1744,131406605639767),(1745,633902376145341804362129260566),(1747,122406949338767741249798148),(1754,508963389520404559),(1757,110621398472192531379150926),(1759,11953940565911384195142),(1760,247617327813474943094565208134),(1761,1810554),(1762,1842001386330562566),(1764,109408789782566),(1765,463918594938707993),(1766,1463717709329129476),(1769,463922444504342535),(1770,4058747614811174461495),(1774,1080995317645107374),(1776,9408924972660920082594),(1777,9076811516241478590662),(1783,28110403106213564138962948),(1784,9003074085041038721123),(1785,13429734148748914237484),(1787,140204511600855),(1793,15503646887),(1796,572019281593229374),(1799,34156176033039613593534470),(1804,117661972742198),(1806,1013431976446304464),(1808,51133398310982),(1809,97927160843884165482463281),(1812,56630218186820),(1813,28715308972093318854197292),(1814,50583239294995),(1815,50583239565331),(1818,126457864577158),(1819,69825901371471),(1823,1824004580007124998)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2506950 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2ba02cc40700b1 0x173413840af83ce 0x3762e680dc8453 0x78a12dc43d0881) (w 0x149c71141e385c6 0x9c6151833084bf 0x92152c0d5123d 0x894012421b8436)) (q (w 0x89e1138024844b 0x92155c50d0049 0x142c01242cf8a12 0x9b6136802485a3) (w 0x9210ec21d0049 0x1fc01240818102 0x64e0c9802480ff 0x920cbc1970049))) (q (q (w 0x66c012419d833a 0x5ce0b980248337 0x920dec1bd0049 0x70c01241998332) (w 0x7060e080248387 0x920e4c1c90049 0x6a40d24025838a 0x69e0d481a6834b)) (q (w 0x14520bac1a902e9 0x6a428941c58352 0x2160d4808485a7 0x238a0d4c1a904dd) (w 0x15b40ee426f8ada 0xb8e54c813683bb 0x1b1436d809b0015 0x1b2a050c6d50142)))) (q (q (q (w 0xabc15680a11376 0x10440d487968143 0x141c15580a10d8e 0xb8c36240a18d8e) (w 0xab405080bd090e 0x2863618315055e 0x138420580e307ad 0x10e462e42e38b96)) (q (w 0x121c362881905ef 0xabc1568129017a 0x1ec37182e317ae 0xc54157809d0db6) (w 0xaac25f831b0642 0x28436385070daa 0xc5e24385708627 0xc5c362844f0db5))) (q (q (w 0xab444f8d3301ca 0x1b2c0508231030a 0xaac28386d50626 0x1b0a050c00b0d8e) (w 0x172c5b143138f92 0xac44eb815b09ba 0x5d426e4321813a 0x11d420885cb0663)) (q (w 0x175c07d80bd080a 0xac436d83210d96 0xf8c15782ad013a 0x1a5c05e43218142) (w 0x1b1429c81ff034a 0x314c2e9850109f6 0xabc15686c70562 0xc8436a41a58142))))) (q (q (q (q (w 0x56c67f41a5834a 0x27400584dd03ff 0x147c2f843218562 0x2c21e81ff09b6) (w 0x9b413241ff813a 0x1b2c11785d701f6 0xf7c06487f9048e 0xabc20383210866)) (q (w 0x172c26e815b07c6 0x7fc361809d0016 0x1b2a050c0a10562 0x2f436d82e30626) (w 0x2c05086e1026e 0xabc156809d034a 0x722050c31b062a 0x66c2804137844e))) (q (q (w 0x7fe2a38a0a834b 0xb8e15585cb09b9 0x35ea189c19303b1 0x20e41244315816a) (w 0x290c229431b99fe 0x10cc2d088b48643 0x137c28f85f10bda 0xc6e2e5831b02b6)) (q (w 0x69215dc2bb1101 0x1ba436d41a58baa 0x5540ab8d8e867b 0x1afc05082450462) (w 0x55e36d80d5067a 0x20a19ecb0309b5 0x9430b83531586 0x10cc21e82270dc2)))) (q (q (q (w 0x14cc0aa80d510f6 0x2840a984db0a3e 0x1b1c0ab82ab013a 0xab427d40258db6) (w 0xac43638551099e 0x1dfc36d40838d8a 0x2972012c0250d7e 0x22b460a8511008a)) (q (w 0x55e03d8163116e 0x55c156c31b0d7d 0x2744b289990196 0x1b0c03783b50562) (w 0x98219fc6db004a 0xa241a0c19b04da 0x258c4f386cb0daa 0x1b6c18886a10c56))) (q (q (w 0x298c183434d81ca 0x32c09a834d06ea 0xcfc08c811718fe 0x286a1a9c16b0db6) (w 0x27a40eb86c50b56 0x126c219845508be 0x4d43508375093a 0x1b1c06480cb018e)) (q (w 0x9436186db013a 0xd7e4ae85ec86af 0xd321c9ca65098e 0xe4c1228135046a) (w 0x1b6c19f83570226 0x1b121a9c35302d6 0x294c0638a451436 0x32c4f481d70b56)))))) (q (q (q (q (q (w 0x10cc22a82490192 0x274363849d0936 0xd4c01286c3076a 0x45a1abc6db0f6e) (w 0x34406580c7069a 0xcfc21b82490d42 0xdd436d87b706a6 0x1edc1a98cff06ae)) (q (w 0xb8c0a980a0869b 0x1b1c19f834d0d7e 0x9436182b1013a 0xac404e82ac8143) (w 0xab601286c3076a 0x6e40da89ef1b21 0x58c288807b067f 0x1b6c05081450252))) (q (q (w 0x9b43fa434d855a 0x1fe412386cb045e 0x704413831286a7 0x4c4125826d020a) (w 0x51400d822b00c2 0xd341a9815b0d8e 0x982098c6db0142 0xa2441383138626)) (q (w 0x1ddc365826d06a7 0xd34098811501ca 0x4141a941318db6 0x1fda1a9c24b04da) (w 0x1f8c1abc5390922 0xb442e9808309fa 0x1a8a041c2b10d8e 0x26a400385ef082e)))) (q (q (q (w 0x12e4213818b0bbe 0x20fc0b480830daa 0x32c068802507c6 0xd4c365889f02f6) (w 0xd3405081310216 0xfda003c6db055a 0x20e205861708ea 0x9436180070dc2)) (q (w 0x9b415440078d8e 0xa24050c227004b 0x1ddc12486cb02c6 0x2ffc36541318d8e) (w 0x1b2436d82790512 0x163426f42ad800e 0x5d6113833102ea 0x162c62e8aed0d89))) (q (q (w 0x56c26e84df0a3e 0x4c435f85cb0492 0x1b1c30b82b1013a 0x31744d987f6869b) (w 0x2db456186c508aa 0x1b1c30b839b0456 0x82460a82268457 0x1fdc29c82a08727)) (q (w 0x2bb425886c508aa 0x2ee21cfc6c70c2e 0x78436b86c50a96 0x76465e8557175a) (w 0xb7416b82df0b56 0xe541838981064a 0xe4c1cf8373071e 0x8ac00d805700ee))))) (q (q (q (q (w 0x1b2409486bf055a 0x75c06580d1000e 0xd34363809d0192 0xde436a401b8db6) (w 0x137426f8c070b16 0xe9c157815302aa 0x348400d85cb07be 0xac404e86c70c2e)) (q (w 0xd3406480070d92 0x172c26f401b889a 0x109c6ba889e8253 0x9b436580ef17fe) (w 0x1afc45782270552 0x177c28f81df0252 0x17bc2f8815b0b3e 0x257c06880cb19fe))) (q (q (w 0xac404e86c7055a 0x54e00386c90db6 0xe9c15780a91231 0x18fc20783d70daa) (w 0x1b6c04e86c70b96 0x2a600d80070d92 0x2742078d810261 0x2a435f801b000e)) (q (w 0x54c21982ad0bea 0x1fe2054c6c70c26 0x1994340827f1b0e 0x369c34341318cd2) (w 0x1d5413f80d10b4e 0x33340988ba30a9e 0x176c22e8269170a 0x144436d80a90d8a)))) (q (q (q (w 0x6c37080070d92 0x3b43ee87548263 0x9fc34085570cca 0x33342ed80d10446) (w 0x1aea0a9c45d04d2 0x54c3fc81558a9e 0x9a466685110262 0x1b8405486c508ba)) (q (w 0x1b6c00386c90036 0x1d3c07687dc8263 0x103c1ec4153848a 0x1f8c21981530192) (w 0xb8c35f816902d6 0x3334158809d0d8e 0x1b2405486c508ba 0x1b6c00d86e1000e))) (q (q (w 0x1624150415382b6 0xcc409481750b16 0x54c0b186bf0b96 0x14e413c813102b6) (w 0x1b1422e8b4b04d2 0xac404e86c70152 0x1c364801b0dc2 0x1b0c0038a088037)) (q (w 0x276005801b8036 0x25241d78c8b0dbd 0x4c65ba82dd14e6 0x12416e808f1791) (w 0x454010824682a7 0x106404e402181a2 0x4da0b5c02f037a 0x9b43f6413784da))))))) (q (q (q (q (q (q (w 0x38b431341758336 0x1a9431441bd9c7e 0x176c21f845f091e 0x66c13689108457) (w 0xab623a87828543 0x9b4179805b0dc9 0x166a157c1a519f6 0xac611386170556)) (q (w 0xfea048c091034d 0x14f405f42e392c2 0x1a541bb8dbe817f 0x19c063862b0d42) (w 0xb8c04e42f380e2 0x13a444f4325901a 0xd362d180ef157a 0x4a21bcc1dd0f59))) (q (q (w 0xacc3d6883b1786 0xb746e58c5b0d56 0xe4e1e0803b0f72 0x406887610d81) (w 0xf1e1d785a8873f 0x99c13c85c511f9 0x66c6ac80e504c2 0x10dc1c643cf8baa)) (q (w 0x914013816e87ab 0x194c33282330a22 0xfb60b981c287d7 0xfbe222844b1659) (w 0x41e0cc810704c1 0x8d462280451951 0x58c5f28809022a 0x27aa1f9c8b700f6)))) (q (q (q (w 0x132c65485750092 0x22dc03d85a5188a 0x84c1f980d10196 0x1e8c4348163130e) (w 0x10c02381148427 0x9614580248087 0xb1e22882c707b1 0x14e42d289d91359)) (q (w 0xfde0c2841f130a 0xb3c25e81730ff9 0x101616688c487f3 0x100420ec5250285) (w 0x9840fb81c8883f 0xc4e49c831283ef 0x1ffa05fc0bf0d41 0xa1616e82851baa))) (q (q (w 0x7260cd82d10391 0x83454281ed1095 0xac01487f88857 0x11067078576885b) (w 0x1484378827510ad 0x144446c8310888b 0x15da223c84d0a4e 0xb12227c24d18aa)) (q (w 0x1a84000843b0d22 0x111e2908527088e 0xcae293832b0bd5 0x7dc0e34477997e) (w 0x7de5ba80c6838f 0x1f943fb890b1c55 0x176c25c88e90bfa 0x14bc0b484ca8907))))) (q (q (q (q (w 0x128622e8dd2893f 0x265a255c5cf174d 0x41a256c2f50ae2 0x2f52257c28b04da) (w 0x1ea44b944b3857a 0x65c1d444c385ba 0x56c0e143a985a2 0x11cc6128af88997)) (q (w 0x1fac09844cf8b9e 0x1fbc5348a37060e 0xd8226fc4b905ba 0xda426743618e66) (w 0xed42058de30c16 0x112c01b44cf88e6 0x16fc41b84dd0662 0x1cc201bc5cb0b7a))) (q (q (w 0x2eb2225c6fd019a 0x13862e682a10b82 0x272272c86b0e29 0x3e00c8015001e) (w 0x276c4648015871e 0x154459982d1044e 0x23c40d482a88033 0x154402e84731b06)) (q (w 0x25c2277c0190b9a 0x4c00d44fb81ca 0x3a280c017001a 0x102c4a2899311f2) (w 0x24604980908a13 0x2aaa285c26d11e5 0x1eec2d383af08de 0x65c0d081768a1b)))) (q (q (q (w 0x5de25e82d10aaa 0x6c13580e10115 0x25c2de85c50b86 0x67c1038c1d0132) (w 0x140440681d90aaa 0x76200dc2890baa 0x292045c22702ee 0x15f410480ab0676)) (q (w 0x1c2204bc5391672 0x2fca04cc76704a6 0x2962e88487052e 0x171c1b481250959) (w 0xa5c20188a90802 0x942092c5d1090e 0x80a0bbc487052e 0x2fca0d0c0cf078a))) (q (q (w 0x121c2e787330f82 0x2ba453d83fe8407 0x173c304860b0b7e 0x9ae159888084a3) (w 0x347a19dc4171929 0x1dc22a80e51472 0x57a1e2ca4f027a 0x2a5424044178b3a)) (q (w 0x9242d085a510b2 0x1efc3f48ca5048a 0x13c143800e8493 0x4c04e42878c22) (w 0x632006c017001a 0x284c6ea401383da 0x62c3e6401784f2 0x2cac70780be8903)))))) (q (q (q (q (q (w 0x8c46528777019e 0x2fc20b8b0c817f 0x170409244178462 0x26413687f5020a) (w 0xa4420e44ad8822 0xd261a48ba08a27 0x105e38c87bf082d 0x2e041ba89d5092d)) (q (w 0x2cdc20b80d50082 0x106118843d0576 0x10420bc7c90e21 0x1f2c38a40418016) (w 0x10625680410a2b 0x1044148848704a1 0x10602084ad8c26 0x14663f9822d0e11))) (q (q (w 0x3543bf82490edd 0x8b2124c61502ee 0x9243b5822d84da 0x2c00685cf0a32) (w 0x1b603689028493 0x2b5429c8b47017d 0x1c6438a87bf0522 0x1e0205fc7c90c2a)) (q (w 0x2fc0054519801a 0x344c480410492 0x239a020c04108e6 0x80a05fc42d100a) (w 0xffa101c5cf1692 0x2b43078e350b7e 0x1c0408087012e 0xa4430e82030206)))) (q (q (q (w 0xf143798225148e 0x1e341c284110e1a 0x1043c285cf0be6 0x5da003c00b095a) (w 0x23ec2c340978c2a 0x176429c8859168e 0x8c46fb829115aa 0x18543c680970ec6)) (q (w 0x173c2f9870d0c0a 0x2c02080070f12 0x35441e8348800f 0x3643cc87950e1e) (w 0x1f243874041800e 0x3640208790815b 0x3640194041800e 0x10600380410ada))) (q (q (w 0x215410b81111321 0x2fdc4b4832f0172 0x19c22b862b0cea 0x317c5b9807703ee) (w 0x2a5c18380230e1a 0xb743c28385068a 0x1d8c136885a8173 0x89c309870d1a06)) (q (w 0x1e0c16e80b90f1a 0x140400380410f12 0x6fc44984fa8083 0x174414582a90436) (w 0x6fe10d81d88173 0x340c3b1826d0171 0xb7430a85010e1a 0x10426a813b01b2))))) (q (q (q (q (w 0xe72003c00b000e 0xd1454b8307006a 0x44a020c2dd070a 0x49c00740b983e6) (w 0x10f443f8c0a83e7 0x6fe0df82a88407 0x29ba124c43315d9 0x1484222827512f2)) (q (w 0x10fc4a943498462 0x9b40cd8c3e873b 0x26e43b444ad8516 0x76227dc43d10a6) (w 0x235c2e684fd032e 0x13ec280c4bd059e 0x1c2568007001a 0x13ec256876689f7))) (q (q (w 0xe144a144ad800e 0x79416044fb817e 0x20fc2ec811b1092 0x8c41f18b0d0406) (w 0x80e21e8385017e 0x2cc1528e2d09f5 0x9e410142c1908e 0x1c2e684e30582)) (q (w 0x1eaa101c43d07c6 0x3410182bb0a02 0x1e72101c4ad000e 0x80c3d18a890a02) (w 0x692101c007001a 0x1e4a15dc2a10b8a 0xb0616780d9183e 0x98415d805b0451)))) (q (q (q (w 0x1714136819b0516 0xb0452c42bb8542 0x10f40038e190576 0x2b2160c20308da) (w 0x2b610182c101b2 0x184c23e82cb001d 0x3542f342038aa2 0x176422a88748583)) (q (w 0x147c21e85eb092e 0x6b44ed859306e6 0x89c309855105a2 0x1c4a056c007015a) (w 0xd82165c7191512 0x185400c84730522 0x6600380ad005a 0x3425e83a903b1))) (q (q (w 0x6600c800a815b 0x154416888c90405 0x32c2101c2270c26 0xbc40ce807f0206) (w 0x15dc0f38216833b 0xb142908a4b0de2 0x1a4434d8677094e 0x79e1c286a10d3a)) (q (w 0x246a178c2df15f9 0x1dda1b0c7b717ee 0x36c3bb43a99afa 0x16319865f000a) (w 0x76422a855f1561 0xaec16787871712 0x39415085c1001a 0x9b40cd828b04c2)))))))) (q (q (q (q (q (q (q (w 0x39408280210f06 0x66c1508261045e 0x1e34003828b04da 0x4b2010c0190e1a) (w 0x89434180870102 0x3420883c50de6 0x643c2870d000e 0x167c24885ee825b)) (q (w 0x2aa459d8d65022e 0x32c44f81e91792 0x1ddc0778bff01a2 0x8c409687830577) (w 0x138c38680210ec6 0x8600c8785000e 0x3782096c0070406 0x841688203801a))) (q (q (w 0x35946b14473800e 0x115406880cb113e 0x6ec3bb80ef17fe 0x11cc3b182310e1a) (w 0x64271812d0f06 0x66003802105a2 0x8a4028805b038d 0x66c25e82cf0ee6)) (q (w 0xa4446b8ad48043 0x1c028c00d0c2a 0x87410340078032 0x157c0cb82990126) (w 0x1e003800a8033 0x4b614a8d271561 0x19bc4d68ddd0271 0x1822096c12d04c2)))) (q (q (q (w 0x9e407282d5168a 0x173c6108b6f12e6 0x71e170886c8377 0x1f82096c5c10259) (w 0x104408281250b7e 0x1832092c12b0132 0xdbc0a18d370122 0x1c3a048c105014a)) (q (w 0x29606c812505f6 0x49614584870121 0x10042df82d507ed 0x104410ec5cf0806) (w 0x394003812b0453 0x1454052800716de 0x2fc401412b814a 0x36414acb6f038e))) (q (q (w 0x10f41a3843d1c5e 0x364052812b0f2a 0x273c4b740a5800e 0x12a42918b8102c2) (w 0x38bc06c87191a02 0x29400387b1087a 0x39424382288257 0x364019812b16de)) (q (w 0x29600380a50f62 0x2942368125000d 0x49420b8766824b 0xa5c04840a5814a) (w 0x4960d485188123 0x4ae5b780e50439 0x1c09280970149 0x7f40d3421d814a))))) (q (q (q (q (w 0x29410e802c834f 0x1a416d8306814b 0x177c58641fd86ee 0x8a635689a8843b) (w 0xa6631089ab0cd1 0x171c06e42db9c5e 0x13e42b140dd8fda 0x100c2df85c70c1e)) (q (w 0x104404c81050802 0x17cc14084870b9a 0x8344d240a5814a 0x211c42b884305f7) (w 0x8746998e2f1926 0x337411885f3087a 0x29420b8007014a 0x121c07289cc814b))) (q (q (w 0x340420885231816 0x1c05287a30e32 0x4142e080dc814b 0x25c09240dd9492) (w 0x21ba052c007014a 0x149c1d58ba10b62 0x1c3c06a82c11816 0x1c06c85f30f22)) (q (w 0x2964052802d014a 0x2042016c00b014a 0x29610a892f04ba 0x27ac2be81c511a5) (w 0x8541c4825d1196 0x85664e8850824b 0xb062088a3910dd 0x4141a3c70d0f0a)))) (q (q (q (w 0xb43c685f3148e 0xfde0168763000e 0xfdc01680970ec5 0x18ac1d38228812f) (w 0x32c1ff88570306 0xb545b383e1113e 0x4ac072885d022a 0xd1c1c2807b10de)) (q (w 0x11bc69985cf0822 0x1c3452380970462 0xb4003878d0f0a 0x6a428c800b0be6) (w 0x25e00380970496 0x10ac2908cad05c9 0x2eac1d08cd88257 0xd8c30d4229870a))) (q (q (w 0xb1434686250976 0x232c0da820d02c2 0x93403d8229116e 0x8a616f82dd070a) (w 0x9d41b1c57b089d 0x25ec16e82290a4e 0xe1403d886f1912 0x1e342f9870d0743)) (q (w 0xb43c180070f0a 0x24c0e843f7812e 0x1bcc0bd896103b2 0x362c13c889f0f12) (w 0x1c345ff80ef1b12 0x1e0c003800d07ee 0x2c04b802d0f0a 0x15602a81a683a3)))))) (q (q (q (q (q (w 0x2fc45bb85d91b85 0x11ec0e88615012e 0xb601681d10ec6 0xb412581a90355) (w 0xb600381d1001a 0x10f44408df30be1 0x69e00684aa812f 0xb42b680d90066)) (q (w 0xfc03d880283a3 0x227c0db8e2f19ba 0x8747178d331926 0xfde21e8cdd0462) (w 0x189432c84290021 0x16842ef86cd0da6 0x10f42f7809710fe 0x131c0088856812f))) (q (q (w 0x22042f885a10bbe 0x962008c43d0bde 0x25a11cc2390162 0x1272008c3f70022) (w 0x6f417f8079028e 0x60c14186870c9a 0x17c40ef81b30372 0x73c21e82151102)) (q (w 0xa1a008c011039a 0x38bc6494097974a 0x6ce21e8847043a 0x215a0dcc2311a65) (w 0x337410e81b303ca 0x19a20dec43d140a 0xa5c04b42158fb6 0x181204bc5d10c22)))) (q (q (q (w 0x17440e8802d0be6 0x1ec4bd850c8507 0x344ad8455050f 0x1e0c0038789005a) (w 0x3c005832703a2 0xa0c38685f50212 0x1e1401686130ba2 0x291c0dd428383a2)) (q (w 0x1c2f986130016 0x1f620ddc02d03a2 0x744016856d0be6 0xbfc261878285ff) (w 0x184c3c482830ec6 0xa0e0e88007005a 0xa0c24383d30059 0x2d9c17c878685ff))) (q (q (w 0xa0c003800b001a 0x1d8c0e882ff005a 0x22dc00542f983a2 0x1704448817b0e1a) (w 0x30cc3c384550b7a 0xbe414581db00ba 0xa0c2a882ff0f06 0x7440168613001a)) (q (w 0xb7400b41db800e 0x2c0dd8c210f06 0x76c003802d0c26 0x7443c4876303a2) (w 0x143422a8ba4802f 0x1e0c16e89eb0fd6 0xc9c005870d03aa 0xa2c19b804f001e))))) (q (q (q (q (w 0x184c0068789002e 0x7440ed8007005a 0x5e1488ad4800f 0x1c027c5510c26) (w 0x236a003c1db005a 0x173c128840301ca 0x1b1a0ddc007076a 0x1c4a03fc07f0102)) (q (w 0xdec27a85a90972 0x1f5c15987770192 0xf042e783e310ee 0x10cc05f8231000e) (w 0x14942bc82f483a3 0x212421989e883ab 0x20fc2e582cd0192 0x62422287130eee))) (q (q (w 0x227c1f080a903b7 0xc5c072810301fa 0x8c405f829103aa 0x1c2438c87110e2a) (w 0x17ba054c0070be6 0x173c16a87d703a2 0x76c36341d18522 0x39407e889f07c2)) (q (w 0x2fc05381d1062e 0x8c438c87110e2a 0x173c2f980a90e12 0x1c22054c007076a) (w 0x2a420586150376 0xbd405e40a9800e 0x1c05484af076a 0x119c070814e83a3)))) (q (q (q (w 0xacc2e082651212 0xb541b48877135a 0x21c65b41db8b9e 0x7440ed80bc8507) (w 0x9b414583b50e22 0x74600380a90e32 0xa2c0e88615099d 0x2a62e780070152)) (q (w 0x3410d82910acd 0x2a6054800a83a3 0x16e17a805b0a25 0x221403f8cdb030d) (w 0x4f437780fd0206 0x3400380e50ece 0xa8c265883e83b7 0xfd40eb850f14be))) (q (q (w 0x1b1c39880e10592 0x5ec07e8103110a 0x3941b681db113e 0x2a40e8805b0812) (w 0x16e2e78007076a 0xa0a040c081030d 0x1bbc03fc22500fe 0xdbc36380e5027a)) (q (w 0x1d9c14080a70c3a 0x1c1da85cf0be6 0x79c0c5862a830f 0x212421f84370622) (w 0x1e843bb883f0196 0xf0409e83e1113e 0x2fc1c28231000e 0x744072836e83a3))))))) (q (q (q (q (q (q (w 0xa441a580a907c6 0x26ac59b866883a3 0xfd406584330c42 0x62c222879d0eee) (w 0x3841f0889f03d2 0xdbc36380e5003a 0x29c0e8879f0c3a 0x17cc0c382310522)) (q (w 0x16c05483b50b9e 0x1fc37f418b800e 0xdbc36380e5027a 0x1e8c30e8291014e) (w 0x2a41da85cf0316 0xa0202dc00700b6 0x102c30a82510376 0x16e00385f300b6))) (q (q (w 0x342e7812d04c9 0x16c145826d020a 0x51469a405b8016 0x211c05984fa80ff) (w 0x640ec40a792f2 0xb5418380770dde 0xe140c381db0812 0xed42e7876f0e12)) (q (w 0x2a6006800700b6 0x19cc48d823f060d 0x31543328359195a 0x292c13a85771086) (w 0x1092096c3850a42 0xf8444f827902f6 0x1574175840901ca 0x61e00383b50b9e)))) (q (q (q (w 0x75a0c5c00d12e9 0x187404e80e10592 0x3ac09e82168377 0x7941f585870ce6) (w 0x14a429085390afa 0xe1411888830c1e 0x6ea0e8c0a704f2 0x6ec4ba41db95c2)) (q (w 0xdb40ddc8850e62 0x173c054818715c2 0x34003805b076a 0x344ba805a8153) (w 0x17940ed873083cb 0x1d9c0c3836d03ca 0x16c1da85cf0152 0x22140a540a9800e))) (q (q (w 0x134c00680070d06 0x2a402d83b50816 0x31c18240a9800e 0x79603081c083b7) (w 0x16c145826d01b9 0x34255800b0152 0x2a64b1889e80b7 0x9d210dc0e107e9)) (q (w 0xa6211fc1cf144a 0x45449380cb0866 0x172c20480e5011e 0xb54126864101ea) (w 0x71c1c2807b0ed2 0x1c243b58c5b10de 0x1d82128c3b50ede 0x71c1c2823910ba))))) (q (q (q (q (w 0x1c6438a8295030a 0x107420442838372 0x2dbc61080e504f2 0x16c00383b50b9e) (w 0x249c21989aa852b 0xf8408a85cb10ae 0x10245b380e50f4e 0x1ec16a864110ba)) (q (w 0x17cc14a886f070a 0x6e400383b50b9e 0x20a44d5429580b6 0x258c43c8a6f0d9e) (w 0x2dbc03d81b701ce 0x11bc14a87b1030a 0x94411881b90506 0x16c2e7800707c6))) (q (q (w 0x10241b781d484a3 0x2dbc61080e504f2 0x173c12887670f3e 0x75602d8007076a) (w 0x75a128c5cb0809 0x7645ca872d025e 0x51436386ef01c2 0x1904570861d0566)) (q (w 0x1dbc38483851912 0x75402d83b50b9e 0x6ea097c00d000e 0x342e783b515c2) (w 0x1c0c3c18706da 0x1d9a097c1d5025e 0x1c0ea812f030e 0x147c6f885a8825f)))) (q (q (q (w 0x9d40ad8161062a 0x14446ab85df0466 0x5dc15180dc830f 0x16c097828b0122) (w 0x215a048c00b034e 0x251439840dd8f42 0x133c06686fd00ba 0x1c241f082790c2a)) (q (w 0x18b4072840b0b9e 0x45202ec0070122 0x218c03d82b306ce 0x394205805b00ba) (w 0x2446f182d50c5a 0x24a400580070b9e 0x16e2438091000e 0x1c6202ecd6b09e9))) (q (q (w 0x1dda048c70d134e 0x1e3a066c49d0342 0x16c3dc812f934e 0x68606a8c6882ef) (w 0x8ac52980670d81 0x10c42ed88590b6a 0x10cc1c283bb0246 0x215448d841508aa)) (q (w 0x19e41e28216834f 0x2bc6328c39163a 0x16c1478789122a 0x246c22f8855070a) (w 0x227a0ddc3e30342 0x264065806709f6 0x3940828113022e 0x6ec27182eb0802)))))) (q (q (q (q (q (w 0x246c22a81a7001e 0x2440bb848d0822 0x1e346808c6882ef 0x2441f18177034f) (w 0x4be02d812e82ef 0xef41e2801d03cd 0x6ec0d0845f09c6 0x215422a8415025e)) (q (w 0x5dc19383e31236 0x34048848d0822 0x2461f18091034e 0x12641c3837504b5) (w 0x16c38d412f8936 0x25f4066831082ef 0x8ec1a740cd94ce 0xd4c38480cd091e))) (q (q (w 0x299c1f1845f1486 0x2442b6812f02ee 0xf8c63440918e1a 0x156405c40cd81aa) (w 0xd4c3b1880b1156 0x16c3c787b7148a 0x1d8a097c091019a 0x12641ba835307aa)) (q (w 0x3343c7812f0936 0x1802048c05b0122 0x5da066c27d1086 0x262097c43d0fc6) (w 0x12ca04cc48d06a6 0x5de71783cd156e 0x26609787c90131 0x19c56d412f8e1a)))) (q (q (q (w 0x1974216830712c6 0x199433484a306aa 0x2e8c3fb8569071a 0x27c406685db086e) (w 0x16c3c784950922 0x3361a987630462 0x9ec0d0c53b014d 0x17e40d041a7905e)) (q (w 0x15f44c5805e8343 0x1f8a02fc1a70342 0x2643c7812f019a 0x31aa048c09100b6) (w 0xb0438d40998336 0x12345d08455020a 0x16c3dc87710122 0x12145a840cd9532))) (q (q (w 0x4be0068105012a 0xe9c26d85071521 0x87c60583fb02b6 0x14cc044839904d6) (w 0x28640978aff001e 0x1d408287ad0e02 0x1c6c20880d50dd2 0x123402d87710bae)) (q (w 0x2a64066856d0122 0x6e442b81b280eb 0x1ee41c2885d1356 0x6ca066c05b19ba) (w 0x15b40dc81bd0022 0x1f8c66e83e3019a 0x4603a8091087a 0x18a203ac54305f5))))) (q (q (q (q (w 0x10dc6ab822b101e 0x1e3c03a854f087e 0x336048805b0022 0x6861c28c890e19) (w 0x1a3443785650cd5 0x9d429082c50e1a 0x11541a341b38d76 0x93408281b304d2)) (q (w 0x6841978029086e 0x1e341c28075019a 0x16c3c78091091a 0x552066c0110ec6) (w 0x5560068cf51aae 0x55450b8cf50c51 0x10fc2ed854f1aae 0x128a0aac00d086e))) (q (q (w 0x5845128693058a 0x20a428888690da2 0x176c0e7823304ea 0x158a0d0c437087e) (w 0x20740d9c22f02f6 0x28942f641bb9a66 0x13dc0f489b11096 0x1d8c04881bb0d76)) (q (w 0x16c008878f0bb6 0x212c64e82c4837b 0x23a45fc81ed094e 0x1b7433686910d36) (w 0x123c5218a450376 0x6f413487ff142e 0x10fc21b81550342 0xf8c066856d0bb6)))) (q (q (q (w 0x1d8c02d878f0122 0x273c07c40cd8022 0xba42ab869882ab 0x75616784d8837b) (w 0x5620f3c48505cd 0x3a10fc00d08fe 0x182a115c391072e 0xb842c2425b9672)) (q (w 0xac162426b85b2 0x3407e82008057 0x341388d0c8403 0x3404380808507) (w 0x48402c81328103 0x2b8202cc00d01be 0x22417140878ba6 0xcfa06fc00d0732))) (q (q (w 0x11c428241338a22 0x9b404c428f88d6 0x2740fc83ec8133 0x24fc20c84fd05d6) (w 0x175c25e819b034a 0x5c615e817083f3 0x8b20fcc2cf03f1 0xa8c697422d801a)) (q (w 0x142a14ac4b1001a 0x33ec6204299801a 0xa8e006826d0336 0x343409184ff0351) (w 0x3467d42bd801a 0x1144224800e8583 0xb8e00689608593 0x17ac1d582b51449))))))))) (q (q (q (q (q (q (q (q (w 0x2c1a15ac3c9079a 0x149405e85c700aa 0x76600681d880ab 0x216a173c00d080d) (w 0x3447842e9801a 0xbd6006899e85d7 0x251a17cc00d1a39 0x3449a42fb801a)) (q (w 0x6ae00681aa85ff 0xef20acc00d02b1 0x346864315801a 0x9c60068270862f) (w 0x22a157c00d055d 0x340df408b801a 0xc960068324837f 0x562006c00d0625))) (q (q (w 0x1540a1431388ea 0xcbe1ba8e2880ab 0x141c1a3ca2d03b1 0x41402a434f897a) (w 0x6da1b3c28906ab 0x942057c181015e 0xb040df40e181c2 0x9462a386ba8303)) (q (w 0xb063c786e90f59 0xda63cf89290ed5 0xaba0dfc2e7037d 0x66c0c784fd0ac2) (w 0x63e25e82cf0baa 0x17fa044c0890649 0x355c13f42af8292 0x9a455580d10eee)))) (q (q (q (w 0x9fe33e8685086a 0x1aea1b7c3e90229 0xdee2308269086a 0x32c6e280c712fd) (w 0x2bec5fb87d30622 0xe3607783850922 0x182c1c8c55f03b1 0x2bec18843978c2a)) (q (w 0x3bc3bb80f31b8a 0x29b415f81d681e7 0x2eb457685c1066a 0x1854145844b0b9a) (w 0x6600c81d883af 0x2c02010c26d0041 0x172c0ea42218442 0xcd628f81d5897a))) (q (q (w 0x66c1688d130349 0xa0a0d2c5d504da 0x762141c2d107f2 0x70a1d5c6171a82) (w 0x348a1ddc26d0336 0x21021b5c48b06d6 0x15fc2be877d0a7a 0x25e23d8096877b)) (q (w 0x201c23d829104b5 0x3754575425b81ca 0x66431143c58a76 0x2040ccc80d013a) (w 0x216413587608793 0xe1407a85db08b2 0x2ce456a43cd85c2 0xf4e3b88281100e))))) (q (q (q (q (w 0x13620f6c1ed09e1 0xb3c25e84dd0a6a 0x17c493891a87ab 0x1ec43d989fb070a) (w 0xed406483df0566 0x8c412287b3121a 0xf562e583d480bf 0x172c1ea805f0f3d)) (q (w 0xf56207883f02b6 0x29c5d1827d1899 0x1eac3d6879d034e 0x20fc01383d5034f) (w 0x317213ec231048a 0x1c5438d8713066a 0xb3c25e8ae6866b 0x172c1da805f059f))) (q (q (w 0x2e8c033858680bf 0x17c3cc879b11ce 0x20fc0ad87250566 0x17e11882450192) (w 0x1e443cf83b5059d 0x1c941db8d6b00be 0x8c412280c90b96 0x20fc0ad833504fa)) (q (w 0x56c0138335034e 0x17e118883f048a 0x2cec35583a703f5 0x9640f48bc90092) (w 0xf8c0778bff081e 0x9c25f85cb00be 0x8c412280cb107e 0x1eb4111879c834f)))) (q (q (q (w 0x91441f802700be 0x47a02fc1a70462 0x10dc4f984c70d3e 0x1f8c62e85db087e) (w 0x1ee208fc83f0462 0x5a408f812d825a 0x91406583c1107e 0x88c09641a78462)) (q (w 0x8c41228027034e 0x4b641f805f02d2 0x4b43d189a10f49 0x56c19a405f80be) (w 0x268402f812d907e 0x17e02f87190e36 0x2a20d3c2730eed 0x88a054c669181e))) (q (q (w 0x9143c1878f004e 0x24411887c9107e 0x1f243c241fb80be 0x1c3a0fdc05f03f6) (w 0x1c4438680d90022 0x2a202fc05f03f6 0x258c32141fb9016 0x9dc22c83e1023a)) (q (w 0x9c2f189f104f6 0x8c412280cb107e 0x4745d18a6e823b 0x20fc12280270196) (w 0x1202111c23103d6 0x383c21b826b01d6 0x29bc13a89ab0a4e 0x8c412280cb017e)))))) (q (q (q (q (q (w 0x210c43c89a481d7 0x20fc6a680ea84b3 0x88c3dc8259070a 0x29bc0ef894081d7) (w 0x20fc12280270196 0x7ac29d882f0462 0x1e92139c23103bf 0x8c407587a303be)) (q (w 0x26840b740eb80be 0x19a432a80bf107e 0x96441783851872 0x1c64388871b0a76) (w 0x3e202fc05f01d6 0x117408a83070086 0x91411a888b018e 0x25a2075c63d070a))) (q (q (w 0x31fc4738145042e 0x1a7407580cb018e 0x1aec33889671c12 0x19a4336835b0c4a) (w 0x4f410b857e81d7 0xe14253896f098e 0x161c30f86990ce6 0x9140658243004e)) (q (w 0x16a45d483b283bf 0x9de0b786510976 0x16a410b8ba91385 0xadc26384c50afe) (w 0x239c1838047027a 0x32c13b81df00ce 0x2efc1218245004e 0xe1407585e30466)))) (q (q (q (w 0x150422f85fa83bf 0x30f421f827e842f 0x85c0ef845d18de 0x77e1c280eb0bc6) (w 0x18ac2c383830621 0x9140658243004e 0x77c2ed86a484fb 0x63c3c941df870a)) (q (w 0x216213fc7950eca 0x77c6a682430b42 0x10c18341df870a 0x18640df404380ce) (w 0x79408c42cf84da 0x1dba0f2c24702b6 0x77e02f81df059e 0x63e0c7826d03f1))) (q (q (w 0x17c0fcc2cf0ee1 0x19c18341df83be 0x116413e438385c2 0x178c11988d50646) (w 0x14ec61c80c301d6 0x1e62075c3850706 0x1dbc13688eb06a6 0x17c0ef81f901d6)) (q (w 0x99c11781e481d7 0x34d437b80e5044a 0x9b40cd85d50226 0x17c167876683bf) (w 0x372409c40eb81d6 0x207c130845502f6 0x14ec14487f5020a 0x2d64082870e83cb))))) (q (q (q (q (w 0x1c443f982890682 0x3ac384819b0e36 0x7e6075871500be 0x1c3c38487f303c9) (w 0x1c4438d81f912d6 0x17e02f80eb0e32 0x1d4075c11d0ead 0x174c092411d80be)) (q (w 0x8a417a87650dde 0xf0430c85db0f16 0x6a408e82530ed6 0x17c03d88e710de) (w 0x41440a80bc823b 0x7962e38a6c817b 0x8bc2d989270489 0x10cc06681d918c6))) (q (q (w 0x41405e84551536 0x92c43782d5070a 0x7e61cf8752819b 0x9a421b86bb0256) (w 0x93403a88e71536 0x176c03d878b070a 0x18a2114c86f0aca 0x8a422c812b03f2)) (q (w 0x93454c878b0aca 0x21bc08e824b0bb6 0x1d403d88e7070a 0x443c7411d80be) (w 0x1c0460a83788257 0x186417482f50412 0xe1402f807b0352 0x33424d41f9823a)))) (q (q (q (w 0xb541c280bd08aa 0xe8205ec05f10de 0x92c05e879b01b2 0x17c08e87b303f2) (w 0x11e02381bc817b 0x3363b78d7f01d5 0xf404e82cd0635 0x1bc1f183b512de)) (q (w 0x180a075c9650196 0x12f4075879908ba 0x266406581570f56 0x81a08ec06f12ca) (w 0x1f8c049819f06ae 0x24e171828903b2 0x203408e81450dfe 0x3341258a990f1a))) (q (q (w 0x17c05e87b10f72 0x248418e83cc817b 0xaa066c38510de 0x1a440da800f064e) (w 0x3354275842f043e 0x9d42bb857f0352 0xec26d851f05ea 0x7741e083b50e02)) (q (w 0x3343cd87ad0256 0xb741598c5b0c32 0x21bc1c288e705aa 0x2f427182d300f6) (w 0x68435d40cd80be 0x1fdc13485470fc6 0x4140dd805508aa 0x1dbc1448a9909c6))))))) (q (q (q (q (q (q (w 0x11741f3850c80ab 0x26c02a8799122e 0x2f406687b91c6e 0x6a417a405580be) (w 0x3aa066c24b017b 0x12f406a8785101a 0x259406581570f3a 0x1e7c03d811700de)) (q (w 0x9041e340eb8ece 0x17fc65486ad0622 0x3ac3c8835d00ca 0x172c13786f7019a) (w 0x32c3c281570f3a 0x1bc4b2811701aa 0x3ae03d85db0f16 0x1e7437b838903b9))) (q (q (w 0x1992066cb67019a 0x52432481d903c2 0x1e8c2ed88591aae 0xc6c0f38158823b) (w 0x84c3ce84bd076a 0x1d9c2ea82930dee 0x5663d1879f019a 0x67e1068c8d17cd)) (q (w 0x3540ddcd571909 0x1ec2ed819f10b2 0x17bc6bc8be8837b 0x1e441ae811d0216) (w 0xa4c0de878502b2 0x3ac06687670baa 0x1e8c2ed878b0f3e 0x315c22340cd80f6)))) (q (q (q (w 0x1e44236835d16ea 0x317413c845506aa 0x26c57589210ece 0x18640cf80cd09c6) (w 0x1543d187a50bb6 0x1c3202ac05f00f6 0x148401540cd8022 0x19b417284a70a22)) (q (w 0x117421e86910d36 0x12745228a4308b2 0x176c1c287b71236 0x292c0ee871281d7) (w 0x1c641c2894b0dce 0x47404980bc823b 0x216430c821701d6 0x1c6c03a87150bb6))) (q (q (w 0x15438c805f0e22 0x172c0c3866c8127 0xc7449087131486 0x1c3c06683c10632) (w 0x14ec4b582d31872 0x1d404984e3038e 0x1c64388871b070a 0x365a02ac05f00aa)) (q (w 0x24f40e882b30b5a 0x1e543b288bf0b9a 0x1edc02d802d0be6 0x10dc219891b08aa) (w 0x1edc1c6405f90aa 0x1d642a84371236 0x24e09e83e91b25 0x24c05ec0190ddd))))) (q (q (q (q (w 0x103c02f80750ed6 0x17e48d805500b6 0x16c3ca80190de9 0x2cdc06e4075828a) (w 0xe1411880a701de 0x2f43b540a79356 0x17cc24880a7017b 0x15402f8075028a)) (q (w 0x10dc21f80f2814f 0x1d405380bd1536 0x17e02f814500aa 0x3c15980fb0441) (w 0x22141a5893d0296 0x17cc3ca88bf0336 0x9b41e4407580b6 0xf6a05ec6fb014f))) (q (q (w 0x4042d985c7057e 0x2f406ec1750542 0x103c01680750126 0x1edc02f805500b6) (w 0x215421b84331236 0xa842e0818a80eb 0x10cc06e409388aa 0xb405e80931536)) (q (w 0x17c02a805b081e 0xaea02fc075028a 0x2e4c06e40758462 0x16c207802d0032) (w 0x1bfa049c76f00aa 0x1d404981450032 0x16c02f87b10f32 0x13244d5401980aa)))) (q (q (q (w 0x21743ab405f9aae 0xe843b24093870a 0x79415f40eb8126 0x53a079c3d907ae) (w 0x157417788a9057e 0x172c079836d0912 0x1e543c98297097a 0x17c075824b0742)) (q (w 0x17cc47382b30846 0x16c207802d0782 0x3ae00c807b00aa 0x19430180cb0f79) (w 0x19603789650f6e 0x9d44d58333047d 0x2d9c077817d0cc2 0x32ba07dc07b12f6))) (q (q (w 0x2aac18882df02c2 0x125421f8437060e 0x19403d897b0922 0x53c698836c823b) (w 0xfa408a80c907b2 0x124c64483070566 0x29b209ec07b08aa 0xf6407982bf0b66)) (q (w 0x28ec04280aa81e7 0x49c04a810105c6 0x22400740858522 0x125c1b980850296) (w 0x3ec3b7811d027a 0x221403281450dfe 0x6407587b10f32 0x15402d840f005a)))))) (q (q (q (q (q (w 0x1f942d285868033 0xb6429e8a951872 0x246c42a8437117e 0x2261c283830f6e) (w 0x20fc6a683490b0d 0x1d941188259017e 0x2240a286f5014e 0x2263cc83850706)) (q (w 0x1041b0810f0d55 0x317c183845703ee 0x1532020c2dd070a 0x1984467890b08b6) (w 0x3bc5ff83d1069a 0x10437f80a70ede 0x22416e8b751b26 0x154016805b0be6))) (q (q (w 0x3e404740418032 0x11a454d40898006 0x224162830d087e 0xd6c31d86b90d2a) (w 0xacc02f80930cca 0x71c47380f505b2 0xe14437824d0846 0x24e03d83c10f32)) (q (w 0x27ac1be8493050d 0x10404982dd00ca 0x103c01685f30032 0xe8a00cc05500b6) (w 0x1ddc077880b0aae 0x32438b40418462 0x16c01081df0f3a 0x1e4401680410ece)))) (q (q (q (w 0x24e3cf87a300b6 0xddc1bf83af170d 0x54c1838abd07e2 0x32c088889f03d2) (w 0x2ae3bb80ef17fe 0x2e2422a839104c5 0x9843ce80e5011e 0x1e4413680210516)) (q (w 0x2ac3b3819b00b6 0x1e8c20785f30126 0x1e7c02a805b0f22 0xa440f940938032) (w 0x32407283b7058e 0x1bdc03d8965022e 0x3ae211879d0b96 0x59423780cb0795))) (q (q (w 0x27aa07ac2311832 0x329a07cc2d706ee 0x2c5416f85270056 0x1a3c03d8c8913d6) (w 0x191c359865b0c92 0xb246b580f28057 0x22140158373010a 0x1e8c1e085f30292)) (q (w 0xa2c37b879d0f3e 0x3ac21180f50ece 0x103c3cf85cd0526 0x1e4404980f9005a) (w 0x643d1805500b6 0xebc19583108057 0x2af46e286ab152a 0x202c07787d3069a))))) (q (q (q (q (w 0x29c016409385ba 0x234437b80930ece 0x1e8c02d879105ba 0xebc42c84768127) (w 0x2af43e786ab152a 0xb740778bff069a 0x169c3f8891881d7 0x1aac54540f3845e)) (q (w 0x9140858111119e 0x1d9c16e826d01e6 0x1e8c02d879101d6 0xb746d187ce81e7) (w 0xac079809281eb 0x1d4a049c01900aa 0x3ce0478919075e 0x12dc042814b0661))) (q (q (w 0x22142e5828b0686 0x143422a80f301ca 0xacc3ce837306fe 0x372c21180f913d6) (w 0x3ac3b3809305a6 0x138c16e88d10dee 0x643d187910056 0x16c207802d0782)) (q (w 0x2fc002401980aa 0x1c5420780dd0e12 0x246c21987b717ee 0x1c3c38c8385093a) (w 0x15401683c100b6 0x15fa015c0190e22 0x26ac59b8527041e 0xbc41d4849117ee)))) (q (q (q (w 0x2fc002864b028e 0x98a002c3850462 0x15dc29c8a8f07fa 0xd0438985c50a42) (w 0x1fcc0cd80210542 0xe1414880050e12 0xb41e087110e32 0x1c5402a805b0e1e)) (q (w 0x1c22002c0190056 0x2e64295822f14da 0x2bbc2f4809d0716 0xf9436b8b150a36) (w 0x19ec219815105be 0x12741b084571b82 0xe143db891b07ba 0x108c38985cb0e2a))) (q (q (w 0x10dc12740218782 0x2c54293867a8057 0x21632386b30c92 0x21418582d71b7d) (w 0x82042c6490d1e 0x17340528291028e 0xac21180850e2a 0xf0402d870f070a)) (q (w 0x1c6420780050be6 0x15402d802d0e22 0x27bc12a40058032 0x1d4c34889d104be) (w 0x8c350869d077a 0x1f40c64021860e 0x27c2788045035e 0x1674355853f140a)))))))) (q (q (q (q (q (q (w 0xcac4d585770afe 0x8421f8527073a 0xd1416e8a97060e 0x1c3c1c2802b000a) (w 0xf0400c87190e22 0x1602a802d00b6 0x45c06580670dd9 0x309a00cc08f0226)) (q (w 0x11c08c40218ba6 0x661bb82fd0032 0x2a2011c2d51541 0x202c45580bb0d82) (w 0x44a015c5db10b2 0x115470e4047818a 0x150c35287f706e6 0xa8c42940558bb6))) (q (q (w 0x11341ed85cb18ba 0x841b480470192 0x12341da840b0056 0x2615c8008808f) (w 0x17245498315057e 0x1ecc269844d08ea 0xed4205804700fb 0x10b40368148808f)) (q (w 0x7d433680a90c9a 0x176c05d8ba31aae 0x12457e8c8280db 0x227c12b8bc90476) (w 0x1b406880cb0216 0x1b611885db0176 0xed4205848d00fa 0x234416a8de280fb)))) (q (q (q (w 0x1934134814908aa 0x216246866d0d76 0xacc1f58ab30ccd 0x154042805f1342) (w 0x1f401085db10b2 0x156205848d008e 0xda402a80990ee1 0x11e023848d00fa)) (q (w 0x9fa02ac29f1881 0xac02fc79b1342 0x17a03ec0470f36 0x11c03e879b00da) (w 0xd4c3b54047891a 0x5bc5db85a880bf 0x25bc11a8b5d075a 0x44c08c806700e2))) (q (q (w 0x176c42c80d51512 0x21604c876280fb 0x11c015805f00fa 0x63c3b8402b800a) (w 0x1e3c54487ad0f92 0x11c015807d8f66 0x330c16d402b800a 0x5c435280430aca)) (q (w 0x176c42c838911a2 0x1fda021c0d51aae 0x26c42a18baf1862 0x10c0a4864907d6) (w 0x216406a87bf1512 0x1b402f80850bb6 0x14246802b008e 0x4ec002804700fa))))) (q (q (q (q (w 0x218a015c005008e 0xf6c15985ab0046 0x1134011c3b507b2 0xcec22140478816) (w 0x8dc6e286b50d5a 0x1f606a82311016 0x1d8c07282ad05fd 0x1e2c37985ef00fa)) (q (w 0x1e1c2ed85d304ba 0x55c023878f0f12 0x32406a80cb01ca 0x12340378965022e) (w 0x355c10a407d80f6 0x20fc0c1840c810b 0x32c085889f04ae 0x24e118846f010a))) (q (q (w 0x1e9c16a8ae70bed 0x16bc2e58863038a 0x10cc1ec83db0566 0x1ec08a80c90bde) (w 0xa3c3ac4099876a 0x11c45e8ad901c6 0x24c010809901ca 0x1ec2ed819f10b2)) (q (w 0x102c21183b500fa 0xc52023c02b000a 0x102c226851b051e 0x108c02387b30f5a) (w 0x11e002802b0816 0x48c39b875d0529 0xa2427f86f31a96 0x1d8c1568125020a)))) (q (q (q (w 0x6f2010c0210f12 0x123401080438086 0x67c42c8093000a 0xcea010c07b0bb6) (w 0x12422181b50482 0x54431086b702f2 0x1ec334866d0d22 0x1e2c42c85ef0196)) (q (w 0x8d42c7409980f6 0x25bc66b883312ba 0x2eac02283770a2e 0x8344c388cb02c2) (w 0x2a243df8125190a 0x1f2406a8d57054e 0x1ecc3c784a50ba6 0x123403e80470042))) (q (q (w 0x86015807b000a 0xacc43180191911 0x9d40ad851f0252 0x1e4c04c84bd0a22) (w 0x35406581570f06 0x1ec0378965022e 0x216464240198f2a 0xf459887f6808f)) (q (w 0x322436485650ade 0x4a415982cd10c6 0x231c0ad8793097a 0x11c119851104ea) (w 0x20340dd80cb1076 0x175409280430f06 0x67c00c80930eca 0x1e5403d85db10b2)))))) (q (w 0x123401580210f36 0xbf463b4019800a 0x46413986bb0186 0x176c42c8aeb1aae) (w 0x43 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(2,16107962421),(3,2089172),(4,4868335444392969354497125470339205),(5,52),(6,1148519072331382824),(7,14631420108),(8,968390474627457077),(9,33549831559837081724575750),(10,1085491219885859020),(11,140754603065569),(12,76775644491647171936296985),(13,5192893615457531263288432372613173),(16,38387564200825035480571924),(17,544758907212885811820090433561),(18,1153061704621752360),(22,17114726612),(25,140202094755926),(26,8187912261),(27,621518443830758473975096442921),(28,9003002018649834406021),(29,139649050722388),(32,30830818381368988665118745),(37,4990005140187388196233125818408968),(38,125354057506916),(39,140203907670241),(40,17114652897),(41,4169428060559989088276),(42,1157559806758150310),(43,986405426315788420),(44,990909026077401233),(45,2089175),(46,69219120722232883017269396),(47,1035946118640746536),(50,3579060192607044108313),(53,2271877492634384626566694634569744),(54,2576145824943791062545743552454681),(55,238713322386694149),(58,30831187460366751316115481),(63,53327991832593),(64,9731874856),(65,132506252402901),(66,136189424285800350985589161988),(67,1040453574143393927),(68,84023517546420924298870789),(69,9445818460258449211432),(70,125350030385176),(71,29138736037893),(72,968390474627194920),(73,2576002209088047944201083468062728),(75,140203907621047),(76,11145210115603674732520111567552451134896455458820),(77,4685936895723972141081),(78,9798992004),(80,1153054008510177320),(81,9372026979814160187460),(82,1107947633491771409),(83,117110270468136),(84,16948833462204113462208488191410880516),(85,2555863413526418621306525767180313),(86,1108018014988312616),(87,572013780679335944),(89,34088551882759),(91,3136297815086893219884),(92,14646962521644095184916),(93,572024226576769071),(94,8486461641239183032336),(96,1085494519158989007),(97,572019281995890735),(99,218254735982601),(102,968390474627194904),(105,1824027675456184396),(108,712789),(111,132504909652103),(112,1031443076353794181),(117,34155954865785855027879961),(121,17115838902118114186581372678432825366),(122,9445881488104787468310),(124,508954591950610457),(131,7932955736791659372584),(132,140754602909879),(141,3173222820734921252885),(142,252569087896829471404836855833),(143,314467298934487565261825548306),(148,8707894651364685938852),(149,9371914379921025933365),(150,628937919020453839891920650264),(151,118211393020049),(152,2555860939762476887834575279169540),(153,33853649430225828876255240),(154,6510305312),(155,8892375579258008961064),(156,8191322751510859112615),(160,314470925859565401035781029964),(165,981903480318443653),(166,1787975785001689094),(169,1764745439023238241396491630592018),(170,84024144933895957916082194),(171,30527332484802530034991108),(175,463924641380319239),(178,47832447131655),(181,64986515060305552884154408),(182,9002979499001959817349),(183,10773348923201055662084),(185,125905155432488),(187,227806658857729833640933883910),(188,11953940565910712549380),(190,3209994707843976339481),(192,140749837885480),(199,9372026980363983577128),(200,30829600855720029130375172),(201,100617059360808),(202,594281042293027106009832898692),(203,127005338427432),(204,959367887981674536),(205,127005875298344),(206,1040449721154461736),(207,4686022496002326732808),(208,314470623480523030689716019241),(210,8892371083906329796648),(211,38386973832958183658029081),(212,12416630825),(213,17114603704),(214,1148550411634606176),(216,21103786592985056144139077716493352964),(217,118209781325863),(220,30240126902313),(223,17181376552),(224,6789194543930004275240),(225,8560118009300832780328),(228,72846303856306410151280680),(229,8560118009300698333224),(233,220455974060076),(234,8707903660213207859240),(235,77077876478043214218698935),(236,174),(237,1787967539536666642),(241,69825901289551),(243,1031446924644491461),(245,572013781216280623),(246,499956190064197679),(247,3318039),(248,1824027674583752774),(250,30238247649287),(251,1787985682753593353),(253,16948833462204113462208488191880798212),(254,62127708905479),(255,572024229798363183),(256,14899929235),(257,1148550411701772471),(258,21442624430087),(264,69822948237338),(269,1031445275377049733),(270,6510256187),(271,120410953146513),(273,4685936918813850640409),(274,11879456808),(275,16174686248),(277,123709689569425),(278,9408947495056700792872),(283,1751930493294796804),(284,30239120072723),(285,1819524072674353205),(287,4132521081956934975547),(292,140202833739869),(296,38387490413854239945572396),(301,9445881515601102118935),(302,1108011409998159889),(304,855785096552431766),(308,8523595838),(309,31133160611322576867893269),(310,12416639016),(311,1099004210743418897),(312,1085495069049127097),(313,4685981958108659228697),(314,884795),(315,11145087458782325215402816682407229950603907186692),(320,12818825270),(321,9445818460257375002664),(322,572013783363805228),(326,123709420339286),(332,132506252140584),(333,6789226047683496304727),(334,463918594066292761),(338,25995041347460474903633926),(339,29140078370836),(341,132506789388328),(343,1012721998336620022627687407632),(344,8892393618949245894696),(346,302091223198345189334385524756),(350,9445818455309976002601),(352,76775202215658957941579801),(353,4685981949312767434761),(356,14832804046),(357,131956696850456),(360,132506789404712),(361,131957033582633),(369,1450129),(370,36876406948845091201581102),(371,191),(372,17181376688),(373,1974449),(374,33854018585813373099032620),(377,2292159900424426170606615120723977),(379,571986292754423816),(380,8892375605647429124246),(381,1148550411701747888),(392,224306412503116),(393,123709488029841),(394,1040453574210543748),(395,17181843640),(399,62125561405457),(400,8215282099975579702837564225994828),(401,572024229798355023),(402,7859249824737807925380),(405,67077793226822),(406,3099219650765100589062),(407,56631359037508),(408,73753035317191153525227561),(410,76774648597150773555822616),(411,140202833830071),(412,207992666979528472166138044437),(413,53882311630898),(414,1044961020786016383),(415,33853649452743827013107720),(416,1040435979809374248),(419,1085495069049110711),(422,3800475183379724541977),(423,132506655170743),(425,14429904936),(426,8486502191233922162729),(429,224854020571180),(430,69826572378191),(431,7248191508),(433,2555863417153749595076360365481992),(434,963870381587210260),(435,1035949974515802153),(437,9371954913422083604630),(439,3505273226206736711688),(445,4685882870120965390380),(449,56630217744391),(457,2832521347843723643699061963116015011678593046),(459,1148544913673797822),(466,1071984270166769830),(469,8892375605650248040624),(476,1148550411634647254),(477,8560329682332280979496),(479,1297059234885861385),(481,1751951388109856789),(482,4685981958110806851639),(487,69822255308792517060386856),(489,633897844149807262387011567670),(492,990910679573102740),(496,34088551882774),(499,8523456582),(501,14499591231038590124072),(503,1013431426489106456),(505,30527369432344319551021076),(512,999917878962077846),(524,968375087236694163),(525,3542193743102302847003),(527,8486502191785355755670),(529,972894624278814761),(531,255033179546553311831286497284),(534,37936842579973),(538,8523595823),(540,490921499461754888),(541,47833319546887),(544,279807697290253114493760585734),(547,18777556445964239044191866937527312402),(553,110621398517234025747955790),(563,1080982120351064196),(577,38387195256956705952972844),(591,55531914305581),(592,4685936918815997894663),(602,131956696711192),(605,213861857525859),(614,8188059739),(616,67075779764269),(617,8523409190731657134287),(618,126458200227942),(619,255036504203215198506912636946),(623,38085295852459622738083865),(624,1148544913673478184),(626,8485997717697851629592),(631,77380661380308377942868150),(641,6778626056),(644,1153054010859249877),(646,255044061059634071796221026329),(648,3959857188),(658,15436669071),(661,3099300731501378945030),(667,8523653165),(676,59926940852244),(678,2555860942179922658157415312334866),(679,69822545502228),(683,1769943792292634630),(685,69825498677327),(690,8523472967),(692,38387490413872933992087596),(697,4685896364976660398124),(762,17114734799),(773,1153061708313116862),(781,213856219611140),(784,218254266122244),(787,222652312633348),(788,3320765255823988736044),(795,3318037),(796,3186967),(806,3318049),(807,3350817),(809,3219749),(810,3252517),(815,3252519),(818,216057927548972),(820,217707194990636),(821,213861052039244),(822,222105241501740),(823,9408695262688423854230),(837,1787976885586771972),(841,3318085),(846,222657145061452),(847,14647120165776485146642),(848,217709342736460),(853,67625804152854),(854,224307217989731),(856,222108194734179),(861,283758665985802284),(862,3318111),(864,38387564002666652413140998),(899,20272998840449095883848815497691119660),(925,55529901039657),(937,30226466282644251840389124),(938,67073766473773),(941,55531041890345),(944,1955562061588078952454),(950,67627347927078),(955,3691421716),(956,38387453461827544915828780),(957,14352138881137014849580),(959,55531041890329),(965,67077793226760),(983,3579091720553550413856),(987,6510190624),(989,56631157776466),(991,7583998029),(993,69826572492892),(996,46732935602201),(997,5704704025),(999,56631157776406),(1000,1071984270166614182),(1002,4685905389770248912958),(1003,77078097798420454123036742),(1009,1040476),(1011,3542202753600629358668),(1013,56630687965263),(1017,101708449775640),(1019,8523726942),(1022,8560320698775009263749),(1023,8523726910),(1027,140202833264782),(1029,30238717452295),(1030,14295687315),(1033,1107986675685277846),(1035,56631627382820),(1037,572024230469533743),(1038,571986292754423846),(1040,16118796218247631296296920847959080966),(1041,73753330465089728425566225),(1042,572019281996062807),(1044,13429734139950069620777),(1047,69826370822199),(1048,51682885427219),(1050,31131979875570177766735876),(1053,1941626),(1055,3691421732),(1057,61026586763311),(1058,572010484829143110),(1059,34088551882790),(1061,454892702644117542),(1063,8523710556),(1067,567488191557648428),(1068,8188207149),(1073,38487470710809),(1074,27204041017110587913723908),(1076,55528894382121),(1080,382836208453320729),(1084,56628540219439),(1090,17114554581),(1094,37936708091909),(1096,4827785482278566801817606686490711),(1098,1148553160883396798),(1103,30240126844950),(1106,604181237950323938583386914886),(1109,247727118711201797),(1110,454892702577008665),(1112,56630687752199),(1115,454892702174330905),(1123,62129185398825),(1125,26391030841369),(1127,495452589698629654),(1128,62127104794641),(1138,60480052568102),(1140,38387490413869084560539692),(1141,6789226047682825166935),(1149,8188207205),(1157,56631426015279),(1159,9002984002601855647871),(1161,56631157776422),(1163,1080981565830127687),(1164,56630687973398),(1166,13355319304),(1168,69826572509278),(1176,8523364137141049639047),(1177,60480052453414),(1182,6375989316),(1183,8560329705974398378119),(1192,8855473062466562695209),(1201,1787959290313760772),(1202,22542136057876),(1206,267424066136799147540685094982),(1213,53332153065480),(1218,463924642386993193),(1219,26391030824985),(1224,29140346839060),(1232,8523751525),(1233,1026937271796768852),(1237,753723),(1239,508963389318750249),(1240,69827176046639),(1242,633898146602546530435076145214),(1243,4132561611055247695909),(1253,5704917069),(1255,56631425687559),(1257,59380540940324),(1258,56631426277455),(1263,96114288681857373186736174),(1267,56631627014151),(1269,43985163067417),(1270,572024229395554336),(1272,69825297080375),(1273,4021845122763840700453),(1275,123314566121771383975936044),(1277,53330877554705),(1290,38387527302855832113430532),(1295,139652339761278),(1296,1085494518219399313),(1299,33854018585804027250196524),(1313,1824027674583752780),(1332,6778798157),(1335,2089231806845254059076751080964100),(1342,8214690355266556165292223898001429),(1350,8892393620049025999012),(1353,123709488275664),(1371,55531511914516),(1374,391858252256043033),(1377,9445818456959444811921),(1386,1153061708313141438),(1397,69826572509246),(1398,140202833838288),(1413,12012920852),(1419,8523251547150365376678),(1426,118478530806414892184436742),(1429,1787975784867209222),(1432,36875742730930105991970822),(1435,50581092057133),(1436,131957436235919),(1440,27204004159657838140555282),(1441,1153061705090981983),(1443,60480052191239),(1445,69826371133527),(1452,571985728915503451014106456151),(1454,29139474259987),(1459,55529028624425),(1460,454892702778163205),(1461,463893304023654407),(1463,463901001746030614),(1466,56630687506451),(1469,60480052543575),(1475,4649011904371877331020),(1476,4169419075903608242180),(1477,47832447107091),(1484,302088200883787143912926838834),(1489,69822679785517),(1490,1153054010859307213),(1494,140204511772897),(1496,14757823148216879308818),(1497,391835709247488007),(1502,38386900045993434027507756),(1503,46733204037657),(1508,30829305680793252013326340),(1517,53332153065540),(1520,59379735519302),(1521,572013781216305199),(1524,3542193746401240399948),(1528,1153061709118423223),(1533,778331),(1535,391847256133115929),(1536,56631426146372),(1543,30829748429675369062522886),(1546,454892702644117512),(1548,391843406902665236),(1552,463904850171043881),(1553,463901001410486280),(1562,67077793497165),(1563,34156176226718040426446926),(1568,1103486374659940518),(1579,69825901322327),(1581,508963389520125993),(1582,1040492),(1584,33853944789819433645621292),(1590,8523489359),(1595,56629546967087),(1598,9445881440274957656089),(1599,53331481591816),(1600,2089231806845364757556692634509333),(1602,3542036096222341898256),(1605,123616465476733266517180420),(1617,7248535643),(1626,8523210791),(1631,237713202851774116047855476780),(1635,884787),(1637,1992356458997481521156),(1638,69825498636335),(1640,131406002446473),(1642,1783487578738401321),(1646,382836208453361669),(1656,1153061708514443439),(1660,2210953498543565441169770309369862),(1662,123151745458197),(1679,53331011706888),(1689,29140413947945),(1691,1130507972356915350),(1694,1144014920800567422),(1699,727939572700690847966047551493),(1707,3959857172),(1714,423386197420032007),(1717,1031444175731146949),(1719,360325355799781397),(1724,69825095983126),(1725,3099161102320341663748),(1727,571987392802971689),(1730,950363987329343654),(1732,3800421122591875735577),(1743,60480052510807),(1744,131406605639767),(1754,508963389520404559),(1757,110621398472192531379150926),(1759,11953940565911384195142),(1762,1842001386330562566),(1765,463918594938707993),(1766,1463717709329129476),(1783,28110403106213564138962948),(1785,13429734148748914237484),(1793,15503646887),(1804,117661972742198),(1808,51133398310982)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2506950 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x9ac63682f3060d 0x176c61a89210fce 0x35429d8c5d0a42 0xf65fd802b8196) (w 0x5ba010c9210042 0x194c31c80438112 0x52412386490c8e 0x31dc1c485a505c2)) (q (w 0x9cc35d80c31216 0x14842ed885915d6 0xf46ab802118ba 0x172c05140219242) (w 0x11341ec83db0566 0x3543c7840b076a 0xdcc48e403d8192 0x11d42058a930802))) (q (q (w 0x9942928138808f 0x9b4082814304c2 0x1ddc3b882810bae 0x138c01e847509c6) (w 0x1424680210f36 0x355c35d40218032 0x1f4266802a80fb 0x26c2ed8859033e)) (q (w 0xae03d8aeb1242 0xa0423a83550ee1 0x1e6c01e84e30eee 0x1424680210056) (w 0x6aa00cc01909c6 0x14400c40218352 0x6402d8795000a 0xaa413683648057)))) (q (q (q (w 0x45403b86f5044a 0x2b5459c880701ca 0x138c02d86150522 0x1f4153805280fb) (w 0x1f60158019000a 0x14e41c182310881 0x9b456a83730eca 0x18540d5829115da)) (q (w 0x32c016844d00b6 0x1bd41158aec8113 0x316c3c985cb1046 0x16c22688850112) (w 0x64016802b00fa 0x17441164019800a 0xa245858b168057 0x188203ec19b04da))) (q (q (w 0x912044c65f1a8e 0x30dc62e409f8b4a 0x28e1ae80d90fc6 0x7408a878b10c9) (w 0x2f40cc807711a2 0x176c2a7826d06f6 0x1ddc6ab87b30ed6 0x153c1bd80a2817b)) (q (w 0x1dc2051cd57091a 0x1ddc05e80a300fa 0x287c0c789a28147 0xf8c05184d51c32) (w 0x232a051c77701b2 0x19a466a8149063e 0x45407480890c96 0x25941538c191766))))) (q (q (q (q (w 0x1234051807b017b 0x31dc35d40a39aae 0x2fe6ab8aeb0a9e 0x287c3b880a70e01) (w 0xb7446883e3017e 0x30e24680a301d6 0x137464284b7135d 0xec3d682b30b96)) (q (w 0x259415382d3143e 0x30c05f8dcb18b6 0x138c16e88d101d6 0x142468d570146) (w 0x28e00c80d907c6 0xc12036c06d0081 0x2fe3a986a10d16 0x35e41bd80ed0d81))) (q (q (w 0x2fa061c5db10b2 0x206a062c0d90f16 0x1b0435086690a4e 0x176c42c8067018e) (w 0x1e2c0a080c481bb 0x36403680c301ba 0xcea036c35d0bb6 0x26453e82330d62)) (q (w 0x34406c85ef018a 0x1e2c0cf835d0196 0xb9204cc5db00f6 0x14840ab8b891946) (w 0x1ec0cf878b0132 0x176c06580d100da 0x2ac020406d86ba 0x2662ee88fa8083)))) (q (q (q (w 0x2fa416b8377060d 0x1c02055c0d90a06 0x18403b81c1044a 0x14842f880990156) (w 0x66c0c7826d0f5a 0x36401d80410ee2 0xd8a030c06d0f66 0x2fc2ef837f0a4e)) (q (w 0x3e403d80d9018a 0xdc42b081d88133 0x218c04a847905aa 0x20ec09482b31ad6) (w 0x26420985dd0456 0x12f42e5826f0e02 0xec06580d10f5a 0xf8c50f87b301b2))) (q (q (w 0x64051806d00c2 0x1844638005091a 0x28c002848d0032 0xf9c17980c480c3) (w 0x176c1ae882518ae 0x287a036c2dd01b2 0x3ac3b883e3014e 0x23440368701091a)) (q (w 0x25b42f8409585ba 0x12e42908db514d2 0x5e2055c2dd01b2 0x1ec1c980c39b9a) (w 0x287c22680ab012a 0x32c03082dd00da 0x123405180c901a2 0x6406c83e3000a)))))) (q (q (q (q (q (w 0x5e30a801680c3 0x10401580510ed5 0x18400285f3091a 0x355c05e40418032) (w 0x84002406d80f6 0x1e9a010c0610082 0x1bec4a8825d182a 0x842e881d700f6)) (q (w 0x1840168041089a 0x9242f74021800a 0x26420985dd0456 0x32c06885f3118e) (w 0x104010848d00da 0x86002801900c2 0x3d2016c02b0ddd 0x17cc14883d301ca))) (q (q (w 0x6401080eb09c6 0x140308615091a 0x18540168225004a 0x1424680eb00c2) (w 0x6401082dd11a2 0xb608680c2804b 0x15d44d584d71265 0x2f8471088590ade)) (q (w 0xdfc2868b870bba 0x946e580f913d6 0x17cc01082dd16ea 0x14246801900c2) (w 0x484043809c8033 0x16a413c813f074e 0x2da4356884701ca 0x303c23a801d011e)))) (q (q (q (w 0x7d405d80a906b6 0x16c3dc87b10462 0x65402a8038803b 0x106420583b5089a) (w 0x843bf878c8043 0x66c0c781810f56 0x8602d876f04da 0x2e8c2ed8d570039)) (q (w 0x16c3dc87b10042 0x134c0048314803b 0x102c1da844d1526 0x7406480d50f1a) (w 0x6400287b108ea 0x766bf80928013 0x1aec13482ed0ffd 0x960f081d88043))) (q (q (w 0x16c3dc80418042 0x355c4b282a7003a 0x15603d805b0f72 0xacc2e5873b0f55) (w 0xed422683d907b6 0x32406a878d0816 0x64002800900aa 0x1ddc03e876e8013)) (q (w 0xe0418140558f62 0x1934030c0350292 0x1ee411d827b177a 0x81422a8755072e) (w 0x2f241f886ab00ce 0x227c13c81e902a6 0x123411880ef17fe 0x15406580d10f62))))) (q (q (q (q (w 0x1f8c2818be880ab 0x118405386ff00ee 0x1ee41e787ab08c6 0x1dbc270826d031e) (w 0x1e343d8848d00aa 0x243cc800501b2 0x1b4c41440558032 0x5940be8dc51356)) (q (w 0xf9c350406d9832 0xdec21a846307d2 0x1443dc407d8cd2 0x454074808900fa) (w 0x1ec45d98d57054e 0x2cc203ec06d00f6 0x261c0db824102fe 0x1ec21a89b108c6))) (q (q (w 0x1b42044c5db0196 0x9d4414833314fa 0x176c03685ef0042 0x22603d82f70112) (w 0x113404481d70f71 0x1e343d8848d00fa 0x154036876f01b2 0x6400280090f32)) (q (w 0xb644e589f68013 0x11c18283090f1a 0x214072842d16d2 0x19340a48077022a) (w 0x19a4336835b0172 0x355c246823103d6 0x11e02d87b90a9e 0x15602383530edd)))) (q (q (q (w 0x3004120833b17d1 0x1eac19984b9102e 0xacc2e587e318ba 0xed422683d907b6) (w 0x32406a878d0816 0x16c3dc848d00aa 0x2400c80050f32 0x18a463b87fe80ab)) (q (w 0x315c1f3854f11d2 0x1f66ab82dd03c6 0x185463e802b0edd 0x26ac59b84828057) (w 0x322c5f480bf0b4e 0x1a8418880d103ee 0x78c62b83e700fa 0x1ee2042cb7505ba))) (q (q (w 0x15406c80850056 0x2400c8005091a 0x15623a83668057 0x11e27180470ede) (w 0x17443d580371759 0x1dbc1f982b30f72 0x36246e5807d0f1a 0xa9c023879901b2)) (q (w 0x1dba01bc4e305a6 0x102c04d8023020a 0x324271805b007a 0xdc06a878d089a) (w 0xca401680f28047 0x2144f584df0fd6 0x1e6448b8d891b96 0xdc06a80d10046))))))) (q (q (q (q (q (q (w 0x64004802b091a 0x102c01c4009800a 0x119c3e1870d0866 0x31046c287130596) (w 0xa240cd818f0682 0x17cc38c87090fe6 0x63c4d087128033 0x17cc3bb80238e12)) (q (w 0xae00487150e32 0xac01bc0510e35 0xae00480050e2a 0x1c34328877b0235) (w 0x56c013833502de 0x1c3c02d871b107e 0x6405d88590056 0x1c6c2ed87190e2a))) (q (q (w 0x14004870f00b6 0x1c3c02d871b1342 0x1c3200cc0090e32 0x642f980d9025a) (w 0x2438c89a10012 0x1c5438c85f30046 0x1c5400280370012 0x38404e40198012)) (q (w 0x102c20f810301fa 0x8c0a6870c8047 0x7ac4178b470cd2 0x115427180050462) (w 0x9e42ed88591242 0x3174290871315d6 0x1c3c02d871b0a76 0x1c22011c0090e32)))) (q (q (q (w 0x1c3c011802786a6 0xa6a015c0190012 0xb741e287090fe6 0xac00480190e32) (w 0xa4412d80f4806f 0x6427180050c2a 0x2401b871b0056 0xa401f8cca8033)) (q (w 0x14f449e8307119e 0xa616e8b8706ee 0xa46cf856f1149 0xacc2e584b48053) (w 0x1ddc06483d907b6 0x1c541da84d307de 0x7f405b402b8816 0x46c11d827b0c4e))) (q (q (w 0x1efc66e8777019e 0x146bf802b0e1a 0x16c38d85db10b2 0x2438c80190e1e) (w 0xac18987088057 0x1c3c2e980a50dce 0x1c5400c8719000a 0x35e45cc402b8012)) (q (w 0x6c41d880f1006f 0x317441f852702c2 0xd7446385db0462 0xaa417186e68073) (w 0x17341488615014a 0x1c240d480390e36 0x1438a80190e32 0x15ca01cc0090056))))) (q (q (q (q (w 0xb0c3c5819f177a 0xda01ec5db10b2 0x10ec6f78ccb0762 0x1c4c25e81290566) (w 0x56c0b0851f0a4e 0x144413a89ab118e 0x176c01e82331aae 0x1c5400c871906ba)) (q (w 0x92c01580d90e1a 0x2bb201bc0090072 0xcdc2ae822b07de 0x1b9c01b871b002e) (w 0x1c6401c85d5014a 0x36438687150032 0x5e00480050056 0xa24490845506a9))) (q (q (w 0x8c02d87090e36 0x6400487190e1e 0x1eea011c01709c6 0x14f42ce85a31662) (w 0x61427289851716 0x138c00c823102ca 0x8c16e80090e32 0x2c4223402b802e)) (q (w 0x2bac62e88cf18ee 0xd7462b807d0a76 0xa201bc2dd01b2 0x17b406484331c42) (w 0x216419580530bde 0x14246847b0fae 0x36438685cb05ba 0x17441448c5b0e26)))) (q (q (q (w 0x5c01180370e36 0xac38487190032 0xe1c02540058012 0x2443ca4009828a) (w 0x2443c140178f3e 0x8e3e480198f0a 0xa63d9805b0f29 0x1dc2015c0330f35)) (q (w 0x24c2019c76500b6 0x70c0b5893f0b8a 0xb44113826d026e 0x9c40df40378336) (w 0x23c50a40398c2e 0x6a430b8316807b 0x11643bc403f800a 0x1edc4f684530a96))) (q (q (w 0x125413b40478bb6 0x20fc3f180d10196 0x2e8c11885db0eee 0x2ec41878dba8097) (w 0x12c02340518d3e 0x2ec5d183eb0dae 0x155c05c404b8bb6 0x11c40586d70db2)) (q (w 0x14e2ed80bb1746 0x114a049c0e7023d 0xf9c1838a4318da 0x2a436f81110092) (w 0x9ec11d835b0eee 0x24c04783e1113e 0x2e8c05d804b00a6 0x5c3b5804b8782)))))) (q (q (q (q (q (w 0x27200bc5db0f3e 0x176c025408f8402 0x10f40fa81768097 0x12c00c80d510e2) (w 0x174c056404b9746 0x14b420a87d48127 0x9d44d5827b13e2 0x26645581fa812b)) (q (w 0x213c188841508a5 0xc1c18284c118da 0x227c02485a907ce 0x32c08580a900a2) (w 0x52403b877701a2 0x19a436f86490132 0x2541ad866503a6 0x5c1e080930f3a))) (q (q (w 0x176c05d8ba30462 0x8c2b6804b0f22 0x2d044f94023800a 0x26ac09a80cb0093) (w 0x8cc6ab851104ea 0x1edc02085db13da 0x24c3b485370782 0x12e3b280910ada)) (q (w 0x20404e80fd00b1 0x1bbc0ce8a210592 0x1d9c048804b028a 0x15b400b80230eca) (w 0x17c3ca4017800a 0x70c01781988047 0xb44113826d026e 0x2adc15a402f8336)))) (q (q (q (w 0x35421e854f0ab6 0x15b4011802f0032 0x1e4200cc24b0bb6 0x5c00c879f006e) (w 0x740294017800a 0x1ec17b876b0033 0x1ec17b80188047 0x79c043808e8033)) (q (w 0x172c164821b0662 0xed406084bd0a0e 0x12e2888020805f 0x1ec17b8163115a) (w 0xbc008876280a3 0x643b280510ed2 0x5c002856d0046 0x55c017879c8023))) (q (q (w 0x45c06a80cb0f0a 0x1d9c00e896500de 0x14008879f0f22 0x4600b807b05ee) (w 0x176c4d88cb5036d 0x26ac10e81a08033 0x1ec00c82f70042 0x147c5468784803b)) (q (w 0x144413a8bbf02b6 0xbdc02880210f3a 0x743cf807b0032 0x14125801d8ada) (w 0x1e22008c0170022 0x1e5430b85090f96 0x1e1c173808a802f 0x4400b87c90c2e))))) (q (q (q (q (w 0x12fc01c4023800a 0x4400b82d10046 0x140088083000a 0x142b6828c802f) (w 0x5e00880170047 0x153c002856d0081 0x14243b180d51aae 0x5c3b280050c2e)) (q (w 0xa6400240178022 0x4200bc0170022 0x16a2008c017007e 0x20a436684bb0786) (w 0x841198d571356 0x6417b85db00a2 0x5c002856d00f6 0x182008c0110496))) (q (q (w 0x118c65f864d00ce 0x8ec313820502a6 0x32c6bc889f007a 0x3bc5ff80bb01a2) (w 0x69c00bc7771746 0x65c0ec40398bb6 0x9e4072836b074a 0x2d2c134803d0a72)) (q (w 0x1dac3b382d108ba 0x17cc002856d0072 0x5a01cc01107c6 0x5e246856d0bb6) (w 0xf62a78d570041 0xe3c1ca8057001d 0x3241d582830736 0xfe113861705a2)))) (q (q (q (w 0x1bbc03b836f060d 0x11341d58ac306e6 0xfc01e843508aa 0x38641688617044e) (w 0x15b401c80170ed6 0x5e00883e3000a 0x64c6c28c41121d 0xe6136828903b2)) (q (w 0x64c3c28b590f11 0x9b414481d90072 0x9401e80c901aa 0xf8c207824b0ada) (w 0xa6400b80050022 0x7200bc005002e 0xf200ec56d00da 0x1b403d80190112))) (q (q (w 0x4400b801d091a 0x1e6a008c0050ada 0x5e1688203006e 0x70a004c0770011) (w 0x24c0ec8271032e 0x89c168805b0076 0x15b401580910782 0x14243e5878e8033)) (q (w 0xcc00c87a50c2e 0x15b4015805b002e 0x1eb40b18132802f 0x4ac1da802f0012) (w 0x15b4015805b0ba6 0x3a00cc01700f6 0xb040608ba5057a 0x16c00884750a12)))))))) (q (q (q (q (q (q (q (w 0x643d280050c2e 0x15b4015805b002e 0x5e0088029000a 0x3643b8803b0775) (w 0xaa200cc7b300ea 0x2ffc13c808b04e2 0x1e9430b82990ee2 0x1ecc16882270032)) (q (w 0x1dac13682e88033 0x1e7c03a82270c26 0x89c1dc82fa803b 0x74002802585a2) (w 0x7600b83e3000a 0x11ec3088cf103b1 0x440028019003a 0x37c04e4019802e))) (q (q (w 0x52c40686fb003b 0x1dac0a28109001e 0x1b403286130bea 0x15b43d9879f0f12) (w 0x58c19f402981b2 0x2740d182f88073 0x12f428387fd1a7a 0x26ac40680390f5a)) (q (w 0x19408e8771028a 0x1e943c7803b00da 0xee06c807b0ada 0xf60d48613062d) (w 0x3c0a583990649 0xee42fa86f9009a 0x15442e68297112a 0x26ac01c8007000a)))) (q (q (q (w 0x1ec032811d028a 0xa401d803d035a 0x5c03683e3081e 0x1400c856d0022) (w 0x1ecc04b876a800f 0x185c175801a8053 0xa40278a1f0ee2 0x142b6806d000e)) (q (w 0x5c00c83e30022 0x461188c80800f 0x8c40f58ba30eee 0x151420d40179aae) (w 0x26ac41782110666 0x5c06a801104ea 0x8c40f58ba30446 0x14b41c180428023))) (q (q (w 0x15a4521884f06fa 0x7bc32a87ff04d2 0x355c33686690d76 0x55408a40198a9e) (w 0x19b433481ef018e 0x2d7412385a503fe 0x6404f81fe8037 0x355c00885db0036)) (q (w 0x7c200cc0070a9e 0x1aec313826905c2 0xd46b7401b8cda 0x9aa014c37d0f6e) (w 0x1ffc3fb8c7708b2 0xd62ed80290a8e 0x26ac21b8049047d 0xee119851104ea))))) (q (q (q (q (w 0x9ac350875303b5 0xc8c29b85ef086e 0xa406580d101aa 0xd401d801b0bb6) (w 0x32c06880d50646 0x4400c85db0052 0x66002856d000e 0x643c883530ecd)) (q (w 0x1f52008c0070022 0x8444f883330842 0x29bc13a89ab04f6 0x2e8c00b80d10196) (w 0x5e246823103d6 0x147c4da83950029 0x151423284131946 0x19b43ff82690d7a))) (q (q (w 0x5624685db0d76 0x151c3ff809f1215 0x153c6ab8617002a 0x1d8a00ac017044e) (w 0x5406a85090532 0x440118617002e 0xca008c007000a 0xac3bb801586a6)) (q (w 0x10dc2f540178ada 0x1edc367826b0a62 0x258c3b684f311ca 0x109c0c488430216) (w 0x8c406580d114de 0xcbc1c18cf88033 0x26ac199803b06ea 0x35400c851104ea)))) (q (q (q (w 0x36fa00cc2310196 0x13b434a831106a2 0x5a40af826b1b8a 0x20fc2ce85dd087e) (w 0x35400c8755166e 0x20c3d280150462 0x16c00b80d50f1e 0x142b680110056)) (q (w 0xb840bc4011800e 0x5e3498627002b 0x367c3e785451041 0x315c5ba845d0942) (w 0x6606c807d010a 0x186c349806702f1 0x4a00dc6510cae 0x2dec2788919008a))) (q (q (w 0x5bc12385a50b4e 0x2234182401385ba 0xd7a011c2dd00e2 0x8c00d80130a92) (w 0xb746ab877709be 0x642b68b7501b2 0xebc4ea854c8027 0x2af43e788cf18ee)) (q (w 0xb740778bff069a 0x7b42a6401b96ea 0x233c2d183af06b2 0x2dd416e87cf1232) (w 0xb42ab8b248047 0x34400d802301da 0xb742b680190026 0x1c002801101b2)))))) (q (q (q (q (q (w 0x1d8404f89ce8023 0x5744c889868027 0x6400981148033 0x215a009c07b015e) (w 0x6e6108c2310f2 0x2034007816d0039 0x6c019812f043e 0x1c0401c87ad0b96)) (q (w 0x6403d807f0256 0x4c6ab802b00b6 0x11d41aa400f8ada 0x1e9400d80330502) (w 0xac02d8d57001e 0x4c00c807b09c6 0x4400380050ada 0x19b445b8016801f))) (q (q (w 0x34406a807b106a 0x1a4c00a40138196 0x20a436686d10c36 0x4c11989ab10d2) (w 0x32c06880d50ada 0x277a009c07b015e 0x1a042d0817909d6 0x37142ab82430d2a)) (q (w 0x10e45b581b513a6 0x35400981cf02ba 0x1ec057809b01a2 0x86416289fa8027) (w 0x21e4338868d18fe 0x2d9c61182370216 0x34406a807b16de 0x9ac1ba89ea802b)))) (q (q (q (w 0x26ac21f84370076 0x1eb200bc0cb01aa 0x5c01c82c900ba 0x24380812f043e) (w 0x1e9400a80330bae 0x16c3c78083076a 0x32403d856d0056 0x90a004c01301aa)) (q (w 0x240ae8439198e 0x1ec0038005001e 0x117404240098022 0x372c194850d01b2) (w 0x3e16e89eb0fd6 0x3184327820b055d 0x26dc36989871aae 0x3642b68be11be6))) (q (q (w 0xfcc5c380190652 0xa744b280190926 0x1fac6e583290a1a 0x4e00782dd13d6) (w 0x4c06881310059 0x1fac194800f0046 0xb746e580d913d6 0x15b400380110012)) (q (w 0xadc1904007800a 0x176c68f83090aca 0x20c3884009870e 0xdc3bb8708801f) (w 0x1400387150e1e 0x36c60782388023 0x51c004801f00c6 0x18dc32686df008e))))) (q (q (q (q (w 0x1c1a009c66d06b6 0x20bc4f889ab087e 0x24c389801304f6 0x2ec11880110ada) (w 0x1c2402d871b0bb6 0x1438a870f006e 0x1c3c00783c1000e 0x232009c007000a)) (q (w 0x18c13c83090116 0x1430b80070166 0x189c11d8846802b 0xe6c37380151792) (w 0x33c06b83ab06e6 0x4c386809119fa 0x4416885db0176 0x16c38d8709044e))) (q (q (w 0x1c38a870f006e 0x2e8c38d4011800a 0xdc003870900b6 0x1c3c38a8011000a) (w 0x10b45ed4011800e 0x27c46b28a271af6 0x36422e8b4b1062 0x4e2ed80bb0462)) (q (w 0x131c3fb83e50601 0x1c4c29c837313e6 0x147c0ea85930b36 0x1f8c41f8c5d02b6) (w 0x1c34002871505a2 0x8c4008800701b2 0x1ddc00987110c2e 0x4400282270ada)))) (q (q (q (w 0x33443e84013800e 0xa240e48b17034a 0xb4438487f30336 0xf8c0098015844e) (w 0x4400280070e2a 0x1c541f180248027 0x5e0088005000e 0x5c38d8ba30025)) (q (w 0xf8c38a8005002a 0x34a008c0070022 0xc2444f84eb06fa 0x10b400f80f7060a) (w 0x7c43fb40038006 0x2d42d484e709d2 0x4e11885db0472 0x4c06d80010005))) (q (q (w 0x2f8c0e9866d0c6a 0x144419c82568003 0x2001c23104f6 0x1ddc00186650c76) (w 0x1c6c5f180cd0782 0x44003870f00b6 0x4e04180048007 0x279c1f3854513ed)) (q (w 0x2cac21382e1168e 0x4c38680cf01ae 0x142b6866906b6 0x1c02d871b17c6) (w 0x2cc152832c802b 0x5413d851104ae 0x1c6c00187110eee 0x8c4003870f00b6))))))) (q (q (q (q (q (w 0x1c01340038022 0xe003870f0006 0x175c07f823d1025 0x5e25c849e802b) (w 0x5cc0e580310679 0x27400b87130556 0x1fcc1448107002a 0x141138ba30e12)) (q (w 0x1c3c02d871b0022 0x282001c003000e 0xa2447587110c2e 0x1414287090fe6) (w 0x5600380110006 0xa4407a80f10a55 0xc00380d91162 0x6600286130022))) (q (q (w 0x5ec30385391265 0x39433782610b82 0x1fcc14485d101ea 0x1c6c30980190e12) (w 0x440018005002a 0xdcc1584015800e 0x1a344758dbf0e22 0x1c243f987130a3e)) (q (w 0xf9c62b8c5d0cd6 0x140f18ba30a6e 0x4406c801505ba 0x1eea00cc003000e) (w 0x167c6f78b7b06b2 0x2cdc3aa81670b3a 0x22c43bb883f01e2 0x1fcc006401b8462)))) (q (q (q (w 0x3d4072801b0e12 0x6438d86130522 0x1c0088005002a 0x134442240038006) (w 0xbc002400d8bb6 0x1c0018715019a 0x51c03c80088023 0x19b432486d7008e)) (q (w 0x58c2888d7f0cca 0x26c465a884a8013 0x2401080158bb6 0x4438981630a22) (w 0x16c38d80050ada 0xc5a004c0070006 0xc002824b0352 0x441a387088023))) (q (q (w 0x1c5438984bd0a0e 0x2438880050c2e 0x1d6c3864019800e 0x1c4400180190026) (w 0x1dda004c0070012 0x9ec11d81ef0002 0x1c6c00180091842 0x6003870f00b6)) (q (w 0x9a2009c1a11355 0xd5422a87f704a2 0xa24271805b0e36 0x15b400080130e12) (w 0x1c6c0048003000a 0x3c003870f00b6 0x1c38780050782 0x4402a87088003))))) (q (q (q (q (w 0x406687110c2e 0x242718003000a 0x1c22000c0070e1e 0x6e4699881d0366) (w 0x1c3c02d871b0002 0xefa000c003000e 0x289c332897b0c92 0x11745a580130f5e)) (q (w 0x1c4a004c0d9199a 0x3e0028007069e 0x3c0b180150095 0x185c38a80110e12) (w 0xc00080090e22 0x2600380050ada 0xf8c246840f0845 0x400380d90e1a))) (q (q (w 0x380c448400f8006 0x1704007871109de 0x181c38984550b7a 0xee430982910c16) (w 0xf8c00285cd0aa2 0x642007c001000e 0x207411a806900e6 0x1d540e682f70372)) (q (w 0x3c38d85db0012 0x2600387150006 0x36466680130cd9 0x1e40578628801f) (w 0x461f3806b047e 0x440b185110905 0x78c1f3869d001e 0x3e16e80d918ae)))) (q (q (w 0x464998b431225 0x34dc5f88da10c0d 0x5ec0c287090ba2 0xa4407a80e50022) (w 0x400380050c26 0x1aa008c0090006 0x5c17b800d00f2 0x315c0f183e7001e)) (q (w 0x1c6a006c2dd01b2 0x4004800d0022 0x142b680070006 0x16) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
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
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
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
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h14 h15 h28 h33 h36 h44 h52 h53 h58 h59 h60 h62 h64 h76 h78 h79 h94 h96 h100 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u96 (R u79 (R u78 Z806 78) 79) 96)
  have u21 := Z1042
  have u85 := Z1043
  have u30 := (R u94 Z1500 94)
  have u93 := (R u96 (R u94 (R u78 Z1529 78) 94) 96)
  have u90 := (R u96 (R u94 (R u78 Z1538 78) 94) 96)
  have u86 := (R u96 (R u94 (R u78 Z1540 78) 94) 96)
  have u126 := (R u96 (R u94 (R u78 Z1542 78) 94) 96)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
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
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2506950 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u85 Z1169 85),Z2218,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z179,(R (R Z1576 u15 15) u32 32),(R u79 Z2424 79),Z3608⟩,⟨(R u79 Z555 79),(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),Z2644,Z3917⟩,⟨Z943,(R u36 Z2024 36),Z2887,Z4102⟩⟩,⟨⟨(R u1 Z38 1),(R u96 Z1217 96),(R u37 Z2291 37),Z3321⟩,⟨Z373,(R u96 (R u94 Z1643 94) 96),Z2466,Z3665⟩,⟨(R u79 (R u78 Z645 78) 79),(R u101 Z1898 101),(R u62 Z2764 62),(R Z3984 u90 90)⟩,⟨Z981,(R Z2060 u100 100),(R u57 Z2925 57),Z4136⟩⟩,⟨⟨(R u1 Z91 1),Z1296,(R u62 Z2346 62),Z3428⟩,⟨(R u65 Z440 65),Z1729,Z2547,Z3757⟩,⟨(R (R u79 Z774 79) u80 80),(R u101 Z1938 101),Z2814,Z4025⟩,⟨Z1036,Z2117,(R u121 Z2941 121),Z1036⟩⟩,⟨⟨Z141,Z1388,Z2394,Z3505⟩,⟨(R u78 Z503 78),(R u36 Z1775 36),Z2593,Z3854⟩,⟨Z897,(R u101 Z1986 101),Z2851,Z4052⟩,⟨Z1129,Z2169,(R u57 Z3117 57),Z1129⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z1182,Z2222,Z3260⟩,⟨(R u78 Z288 78),(R u96 (R u79 Z1585 79) 96),(R u79 Z2428 79),Z3612⟩,⟨(R Z562 u76 76),(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),Z2677,(R Z3924 u76 76)⟩,⟨Z954,(R u36 Z2030 36),Z2896,Z4117⟩⟩,⟨⟨(R u1 Z44 1),Z1227,(R u101 Z2311 101),Z3326⟩,⟨(R Z403 u80 80),(R u96 (R Z1657 u80 80) 96),Z2478,Z3689⟩,⟨(R u78 Z704 78),(R u37 Z1906 37),(R u62 Z2768 62),Z3998⟩,⟨Z989,(R u57 Z2067 57),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4143⟩⟩,⟨⟨(R u1 Z104 1),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R u78 Z2362 78),Z3470⟩,⟨Z459,Z1756,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3773⟩,⟨(R (R (R Z801 u14 14) u15 15) u32 32),Z1957,Z2826,Z4030⟩,⟨Z1040,(R (R (R Z2140 u44 44) u58 58) u170 170),(R u121 Z2945 121),Z1040⟩⟩,⟨⟨(R u36 Z151 36),Z1392,(R Z2408 u15 15),Z3521⟩,⟨Z516,(R Z1791 u33 33),Z2610,Z3899⟩,⟨Z901,(R u101 Z1996 101),Z2856,Z4057⟩,⟨(R u21 Z1140 21),Z2188,(R u62 Z3166 62),(R u21 Z1140 21)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1194,(R (R (R Z2275 u76 76) u100 100) u124 124),Z3298⟩,⟨(R u79 Z331 79),(R u96 (R u79 Z1589 79) 96),Z2439,Z3635⟩,⟨Z576,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R Z2697 u100 100) u124 124),(R Z3931 u76 76)⟩,⟨Z962,Z2046,Z2906,Z4124⟩⟩,⟨⟨(R u65 Z65 65),(R u57 Z1239 57),Z2325,Z3412⟩,⟨(R u1 Z408 1),(R u101 (R u65 Z1704 65) 101),(R Z2485 u80 80),Z3703⟩,⟨(R u78 Z715 78),(R u37 Z1911 37),(R Z2776 u53 53),Z4008⟩,⟨Z1001,(R u57 Z2080 57),(R u121 Z2933 121),Z4150⟩⟩,⟨⟨(R u65 Z118 65),Z1355,(R u78 Z2373 78),Z3488⟩,⟨Z473,(R Z1761 u100 100),Z2577,Z3816⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 Z1961 37),Z2837,(R Z4039 u90 90)⟩,⟨(R u21 Z1050 21),Z2155,(R u121 Z3038 121),(R u21 Z1050 21)⟩⟩,⟨⟨(R u36 Z156 36),(R u21 Z1458 21),Z2413,Z3545⟩,⟨Z528,Z1811,(R (R (R Z2618 u52 52) u59 59) u179 179),Z3905⟩,⟨Z908,Z2009,Z2863,Z4064⟩,⟨(R u21 Z1144 21),(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R (R u62 (R (R Z3184 u30 30) u58 58) 62) u64 64) u190 190),(R u21 Z1144 21)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z1206 u32 32),(R u37 Z2284 37),(R (R Z3311 u124 124) u126 126)⟩,⟨(R u79 Z346 79),(R u79 Z1599 79),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3644⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u101 Z1892 101),(R u101 (R u85 Z2742 85) 101),(R Z3936 u76 76)⟩,⟨Z970,Z2053,Z2910,Z4129⟩⟩,⟨⟨(R u65 Z70 65),(R u57 Z1251 57),(R u62 Z2335 62),Z3422⟩,⟨(R u1 Z421 1),(R u36 Z1725 36),(R u57 Z2490 57),Z3752⟩,⟨(R u79 Z765 79),(R u101 Z1934 101),Z2806,Z4018⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u121 Z2100 121),(R u121 Z2937 121),Z4164⟩⟩,⟨⟨(R u65 Z128 65),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2385,Z3496⟩,⟨(R Z480 u14 14),(R u36 Z1771 36),Z2589,Z3821⟩,⟨(R u85 (R u65 Z875 65) 85),(R u37 Z1972 37),Z2841,(R Z4043 u90 90)⟩,⟨(R (R (R u85 (R Z1075 u69 69) 85) u86 86) u93 93),Z2165,Z3105,(R (R (R u85 (R Z1075 u69 69) 85) u86 86) u93 93)⟩⟩,⟨⟨(R u36 Z160 36),Z1553,(R u79 Z2417 79),Z3551⟩,⟨(R Z538 u15 15),(R u36 Z1819 36),Z2639,Z3910⟩,⟨(R (R Z934 u86 86) u90 90),(R u36 Z2018 36),(R (R (R Z2881 u52 52) u64 64) u184 184),Z4088⟩,⟨(R u85 Z1159 85),Z2205,Z3231,(R u85 Z1159 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u85 Z1170 85),Z2219,Z3252⟩,⟨(R (R Z189 u76 76) u100 100),(R (R Z1577 u15 15) u32 32),Z2425,Z3609⟩,⟨(R u79 Z556 79),(R (R (R u36 Z1840 36) u44 44) u164 164),Z2645,(R Z3921 u76 76)⟩,⟨Z944,Z2025,Z2888,Z4114⟩⟩,⟨⟨(R u1 Z39 1),Z1218,(R Z2299 u173 173),Z3322⟩,⟨(R Z375 u136 136),(R u96 (R u94 Z1645 94) 96),Z2472,Z3666⟩,⟨(R u79 (R u78 Z648 78) 79),(R u101 Z1901 101),Z2765,Z3986⟩,⟨Z982,(R Z2062 u100 100),(R u57 Z2926 57),Z4137⟩⟩,⟨⟨(R u1 Z92 1),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R Z2351 u14 14),Z3445⟩,⟨(R u65 Z443 65),Z1732,Z2548,Z3765⟩,⟨(R (R u79 Z775 79) u80 80),(R u101 Z1939 101),Z2815,Z4026⟩,⟨Z1037,Z2124,(R u121 Z2942 121),Z1037⟩⟩,⟨⟨(R u36 Z148 36),Z1389,Z2399,Z3506⟩,⟨(R (R Z509 u76 76) u90 90),Z1782,Z2594,Z3866⟩,⟨Z898,(R u101 Z1987 101),Z2852,Z4054⟩,⟨(R u21 Z1130 21),Z2170,(R u57 Z3118 57),(R u21 Z1130 21)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1188,Z2250,Z3261⟩,⟨(R u78 Z291 78),(R u96 Z1586 96),Z2429,Z3613⟩,⟨Z566,(R u37 Z1873 37),Z2680,(R Z3927 u76 76)⟩,⟨Z956,Z2031,Z2897,Z4119⟩⟩,⟨⟨(R u1 Z45 1),(R u96 Z1228 96),(R u101 Z2316 101),Z3327⟩,⟨(R Z404 u80 80),(R u101 (R u65 Z1692 65) 101),Z2482,Z3690⟩,⟨(R u94 (R u78 Z705 78) 94),(R u37 Z1907 37),Z2769,Z4000⟩,⟨Z990,(R u57 Z2070 57),(R u121 Z2930 121),Z4144⟩⟩,⟨⟨(R u65 Z115 65),Z1341,Z2366,Z3471⟩,⟨Z462,Z1757,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3774⟩,⟨(R u21 (R u1 Z836 1) 21),Z1958,(R Z2829 u53 53),Z4033⟩,⟨Z1041,(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z2980 121),Z1041⟩⟩,⟨⟨Z152,Z1393,Z2409,Z3522⟩,⟨Z520,Z1808,Z2613,Z3900⟩,⟨Z903,(R u101 Z1997 101),Z2858,Z4058⟩,⟨(R u21 Z1141 21),(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190),(R u21 Z1141 21)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1195,Z2276,(R u96 Z3299 96)⟩,⟨(R u79 Z334 79),(R u79 Z1596 79),Z2444,Z3639⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R u101 Z1889 101),(R (R Z2698 u100 100) u124 124),(R Z3932 u76 76)⟩,⟨Z967,Z2047,Z2907,Z4125⟩⟩,⟨⟨(R u65 Z67 65),(R u57 Z1242 57),Z2329,Z3415⟩,⟨(R u1 Z414 1),Z1712,(R Z2486 u80 80),Z3706⟩,⟨(R (R u78 Z719 78) u80 80),(R u37 Z1913 37),Z2791,Z4010⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R Z2086 u33 33),(R u121 Z2934 121),Z4153⟩⟩,⟨⟨(R u65 Z125 65),Z1358,(R Z2376 u126 126),Z3489⟩,⟨Z474,(R Z1762 u100 100),Z2583,Z3817⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 Z1969 37),Z2838,(R Z4040 u90 90)⟩,⟨(R (R u21 (R Z1059 u5 5) 21) u53 53),Z2156,(R u121 Z3039 121),(R (R u21 (R Z1059 u5 5) 21) u53 53)⟩⟩,⟨⟨(R u36 Z157 36),(R u21 Z1461 21),Z2414,Z3546⟩,⟨Z532,(R Z1813 u100 100),(R (R (R Z2619 u52 52) u59 59) u179 179),Z3907⟩,⟨Z925,Z2011,Z2869,Z4082⟩,⟨(R Z1154 u151 151),Z2200,Z3211,(R Z1154 u151 151)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u96 Z1213 96),(R u37 Z2285 37),Z3317⟩,⟨(R Z349 u69 69),(R u96 (R u94 Z1633 94) 96),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3645⟩,⟨Z618,(R u101 Z1894 101),(R u101 (R u85 Z2745 85) 101),(R Z3939 u76 76)⟩,⟨Z971,Z2057,Z2911,Z4132⟩⟩,⟨⟨(R u65 Z71 65),Z1256,Z2340,Z3424⟩,⟨(R Z429 u137 137),(R u36 Z1726 36),(R (R Z2511 u33 33) u53 53),Z3754⟩,⟨(R (R u79 Z771 79) u80 80),(R u101 Z1935 101),Z2811,Z4021⟩,⟨Z1022,(R u121 Z2102 121),(R u121 Z2938 121),Z1022⟩⟩,⟨⟨(R u65 Z129 65),(R (R (R Z1366 u28 28) u59 59) u155 155),Z2387,Z3498⟩,⟨(R Z481 u14 14),(R u36 Z1772 36),Z2590,Z3823⟩,⟨Z883,(R u37 Z1974 37),Z2842,(R Z4045 u90 90)⟩,⟨(R u21 Z1077 21),Z2166,(R u62 (R u57 Z3106 57) 62),(R u21 Z1077 21)⟩⟩,⟨⟨(R u36 Z161 36),Z1566,(R u79 Z2418 79),Z3557⟩,⟨(R u79 Z550 79),(R u36 Z1822 36),Z2641,Z3911⟩,⟨Z936,Z2019,(R (R Z2882 u52 52) u184 184),Z4090⟩,⟨(R u85 Z1166 85),Z2206,(R (R (R Z3232 u59 59) u64 64) u191 191),(R u85 Z1166 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u85 Z1171 85),Z2220,Z3258⟩,⟨(R (R Z191 u76 76) u100 100),(R (R Z1578 u15 15) u32 32),(R u79 Z2426 79),Z3610⟩,⟨(R u79 Z557 79),(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),Z2646,(R Z3922 u76 76)⟩,⟨Z945,(R u36 Z2028 36),Z2891,Z4115⟩⟩,⟨⟨(R u1 Z40 1),(R u96 Z1225 96),(R u101 Z2304 101),Z3323⟩,⟨(R Z400 u80 80),(R u96 (R u94 Z1647 94) 96),Z2473,Z3668⟩,⟨(R u78 Z651 78),(R u101 (R Z1904 u69 69) 101),Z2766,Z3992⟩,⟨Z983,(R Z2063 u100 100),(R u57 Z2927 57),Z4140⟩⟩,⟨⟨(R u1 Z102 1),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z2356,Z3446⟩,⟨(R u65 Z446 65),(R Z1737 u33 33),Z2551,Z3767⟩,⟨Z795,(R u101 Z1940 101),Z2823,Z4027⟩,⟨Z1038,Z2135,(R u121 Z2943 121),Z1038⟩⟩,⟨⟨Z149,Z1390,(R Z2404 u15 15),Z3517⟩,⟨Z512,Z1783,Z2606,Z3868⟩,⟨Z899,(R u101 Z1988 101),Z2854,Z4055⟩,⟨(R u21 Z1131 21),Z2181,(R u121 Z3143 121),(R u21 Z1131 21)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1189,(R (R (R Z2273 u76 76) u100 100) u124 124),Z3262⟩,⟨(R (R Z296 u69 69) u86 86),(R u96 (R u79 Z1587 79) 96),Z2435,Z3632⟩,⟨Z567,(R u37 Z1875 37),Z2686,(R Z3929 u76 76)⟩,⟨Z957,Z2035,Z2898,Z4120⟩⟩,⟨⟨(R u65 Z63 65),(R Z1231 u86 86),(R u101 Z2317 101),Z3328⟩,⟨(R Z405 u80 80),(R u101 (R u65 Z1698 65) 101),(R Z2483 u80 80),Z3697⟩,⟨(R u78 Z706 78),(R u37 Z1908 37),(R u62 Z2770 62),Z4002⟩,⟨Z992,(R u57 Z2074 57),(R u121 Z2931 121),Z4147⟩⟩,⟨⟨(R u65 Z116 65),Z1352,(R u78 Z2368 78),Z3473⟩,⟨Z463,Z1758,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3810⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1959 37),(R Z2830 u53 53),(R Z4034 u90 90)⟩,⟨(R u21 Z1044 21),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u121 Z3036 121),(R u21 Z1044 21)⟩⟩,⟨⟨(R u36 Z154 36),(R u96 Z1425 96),Z2411,Z3524⟩,⟨Z521,Z1809,(R (R (R Z2615 u52 52) u59 59) u179 179),(R Z3901 u90 90)⟩,⟨Z904,(R u101 Z1998 101),Z2859,Z4060⟩,⟨(R u21 Z1142 21),(R (R (R Z2193 u44 44) u59 59) u171 171),(R (R (R u62 (R (R Z3180 u30 30) u58 58) 62) u64 64) u190 190),(R u21 Z1142 21)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1201,(R u37 Z2278 37),(R u96 Z3300 96)⟩,⟨(R u79 Z335 79),Z1597,Z2450,Z3641⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u101 Z1890 101),(R (R Z2699 u100 100) u124 124),(R Z3933 u76 76)⟩,⟨Z968,Z2051,Z2908,Z4126⟩⟩,⟨⟨(R u65 Z68 65),(R u57 Z1245 57),Z2330,Z3417⟩,⟨(R u1 Z415 1),(R u36 Z1723 36),(R Z2487 u80 80),Z3742⟩,⟨(R u79 Z761 79),(R u101 Z1932 101),(R (R Z2803 u86 86) u126 126),Z4016⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u121 Z2093 121),(R u121 Z2935 121),Z4155⟩⟩,⟨⟨(R u65 Z126 65),(R (R (R Z1363 u28 28) u59 59) u155 155),Z2382,Z3491⟩,⟨Z475,Z1765,Z2586,Z3818⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 Z1970 37),Z2839,(R Z4041 u90 90)⟩,⟨(R u85 Z1065 85),Z2158,(R u121 Z3040 121),(R u85 Z1065 85)⟩⟩,⟨⟨Z158,(R u21 Z1462 21),(R u79 Z2415 79),Z3547⟩,⟨(R Z533 u15 15),(R Z1814 u100 100),Z2626,Z3908⟩,⟨(R (R Z930 u86 86) u90 90),(R u36 Z2016 36),Z2875,Z4084⟩,⟨(R u85 Z1156 85),Z2201,Z3225,(R u85 Z1156 85)⟩⟩⟩,⟨⟨⟨Z35,Z1214,(R u37 Z2287 37),Z3318⟩,⟨Z353,(R u96 (R u94 Z1634 94) 96),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3661⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u101 Z1895 101),(R u101 (R u85 Z2746 85) 101),Z3982⟩,⟨Z972,(R Z2058 u100 100),(R u57 Z2923 57),Z4133⟩⟩,⟨⟨Z88,(R u121 Z1277 121),(R u62 Z2341 62),Z3425⟩,⟨(R u65 Z434 65),(R u36 Z1727 36),(R u121 Z2516 121),Z3755⟩,⟨(R (R u79 Z772 79) u80 80),(R u101 Z1936 101),Z2812,Z4023⟩,⟨Z1029,(R u121 Z2106 121),(R u121 Z2939 121),Z1029⟩⟩,⟨⟨(R u65 Z130 65),Z1369,Z2388,Z3500⟩,⟨(R Z484 u14 14),(R u36 Z1773 36),Z2591,Z3824⟩,⟨Z894,(R Z1983 u167 167),Z2849,(R Z4046 u90 90)⟩,⟨(R u21 Z1080 21),Z2167,(R u62 (R u57 Z3111 57) 62),(R u21 Z1080 21)⟩⟩,⟨⟨Z162,Z1571,Z2420,Z3560⟩,⟨(R u79 Z551 79),(R u36 Z1825 36),Z2642,Z3913⟩,⟨Z941,(R u36 Z2022 36),(R (R (R Z2884 u52 52) u64 64) u184 184),Z4094⟩,⟨(R u85 Z1167 85),Z2214,(R (R (R Z3233 u59 59) u64 64) u191 191),(R u85 Z1167 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z1180,Z2221,Z3259⟩,⟨(R u78 Z284 78),(R u96 Z1584 96),(R u79 Z2427 79),Z3611⟩,⟨Z558,(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),Z2674,(R (R Z3923 u76 76) u90 90)⟩,⟨Z946,(R u36 Z2029 36),Z2893,Z4116⟩⟩,⟨⟨(R u1 Z43 1),(R u96 Z1226 96),(R u101 Z2310 101),Z3325⟩,⟨(R Z401 u80 80),(R u96 Z1650 96),Z2475,Z3670⟩,⟨(R u94 (R u78 Z703 78) 94),Z1905,(R u62 Z2767 62),Z3996⟩,⟨Z985,Z2064,(R u57 Z2928 57),Z4141⟩⟩,⟨⟨(R u1 Z103 1),(R (R (R Z1312 u28 28) u58 58) u154 154),(R u78 Z2359 78),Z3469⟩,⟨Z455,Z1755,Z2560,Z3769⟩,⟨(R (R (R Z798 u14 14) u15 15) u32 32),(R u101 Z1941 101),Z2824,Z4029⟩,⟨Z1039,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z2944 121),Z1039⟩⟩,⟨⟨(R u36 Z150 36),Z1391,(R Z2406 u15 15),Z3519⟩,⟨Z515,Z1785,Z2607,(R Z3895 u76 76)⟩,⟨Z900,(R u101 Z1995 101),Z2855,Z4056⟩,⟨(R u21 Z1133 21),Z2183,(R (R Z3155 u93 93) u126 126),(R u21 Z1133 21)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1192,(R (R (R Z2274 u76 76) u100 100) u124 124),Z3263⟩,⟨Z300,(R u96 Z1588 96),Z2437,Z3633⟩,⟨Z570,(R u37 Z1879 37),(R (R Z2694 u100 100) u124 124),(R Z3930 u76 76)⟩,⟨Z959,Z2045,Z2904,Z4123⟩⟩,⟨⟨(R u65 Z64 65),Z1235,(R u101 Z2322 101),Z3352⟩,⟨Z406,(R u101 (R u65 Z1703 65) 101),(R Z2484 u80 80),Z3701⟩,⟨(R u94 (R u78 Z707 78) 94),(R u37 Z1910 37),(R u62 Z2771 62),Z4004⟩,⟨Z995,(R u57 Z2076 57),(R u121 Z2932 121),Z4149⟩⟩,⟨⟨(R u65 Z117 65),Z1353,(R u78 Z2370 78),Z3475⟩,⟨Z469,(R Z1760 u100 100),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3813⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 Z1960 37),(R Z2832 u53 53),(R Z4037 u90 90)⟩,⟨(R u21 Z1046 21),Z2154,(R u121 Z3037 121),(R u21 Z1046 21)⟩⟩,⟨⟨Z155,(R (R (R Z1444 u76 76) u90 90) u124 124),(R u79 Z2412 79),Z3525⟩,⟨Z522,Z1810,(R (R (R Z2616 u52 52) u59 59) u179 179),Z3902⟩,⟨Z906,(R u101 Z2000 101),Z2862,Z4061⟩,⟨(R u21 Z1143 21),(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R (R u62 (R (R Z3181 u30 30) u58 58) 62) u64 64) u190 190),(R u21 Z1143 21)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1203 u32 32),(R u37 Z2281 37),(R u96 Z3310 96)⟩,⟨(R u79 Z343 79),(R u79 Z1598 79),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3642⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u101 Z1891 101),(R u101 (R u85 Z2736 85) 101),(R Z3935 u76 76)⟩,⟨Z969,Z2052,Z2909,Z4128⟩⟩,⟨⟨(R u65 Z69 65),(R u57 Z1248 57),(R u62 Z2332 62),Z3418⟩,⟨(R u1 Z420 1),(R u36 Z1724 36),Z2488,Z3747⟩,⟨(R u79 Z763 79),(R u101 Z1933 101),(R (R Z2804 u86 86) u126 126),(R Z4017 u90 90)⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u121 Z2096 121),(R u121 Z2936 121),Z4161⟩⟩,⟨⟨(R u65 Z127 65),(R (R (R Z1364 u28 28) u59 59) u155 155),Z2383,Z3495⟩,⟨Z479,(R u36 Z1770 36),Z2588,Z3820⟩,⟨(R u85 (R u65 Z873 65) 85),(R u37 Z1971 37),Z2840,(R Z4042 u90 90)⟩,⟨(R u85 Z1068 85),Z2164,(R u121 Z3041 121),(R u85 Z1068 85)⟩⟩,⟨⟨(R u36 Z159 36),(R (R Z1470 u30 30) u157 157),Z2416,Z3550⟩,⟨(R Z534 u15 15),(R Z1815 u100 100),Z2627,Z3909⟩,⟨(R (R Z931 u86 86) u90 90),(R u36 Z2017 36),(R (R (R Z2880 u52 52) u64 64) u184 184),Z4086⟩,⟨(R u85 Z1157 85),Z2202,Z3227,(R u85 Z1157 85)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u96 Z1216 96),(R u37 Z2290 37),Z3319⟩,⟨Z370,(R u96 (R u94 Z1636 94) 96),Z2462,Z3663⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R u101 Z1896 101),Z2753,(R Z3983 u90 90)⟩,⟨Z980,(R Z2059 u100 100),(R u57 Z2924 57),Z4134⟩⟩,⟨⟨(R u1 Z90 1),(R (R Z1282 u90 90) u93 93),(R u62 Z2343 62),Z3427⟩,⟨(R u65 Z437 65),(R u36 Z1728 36),Z2541,Z3756⟩,⟨(R (R u79 Z773 79) u80 80),(R u101 Z1937 101),Z2813,Z4024⟩,⟨Z1035,(R u121 Z2109 121),(R u121 Z2940 121),Z1035⟩⟩,⟨⟨Z139,Z1381,Z2390,Z3501⟩,⟨(R u78 Z492 78),(R u36 Z1774 36),Z2592,Z3825⟩,⟨Z896,(R u101 Z1985 101),Z2850,(R Z4049 u90 90)⟩,⟨(R u21 Z1083 21),Z2168,(R u62 (R u57 Z3112 57) 62),(R u21 Z1083 21)⟩⟩,⟨⟨Z173,(R (R Z1574 u15 15) u32 32),(R u79 Z2421 79),Z3606⟩,⟨Z554,(R u36 Z1831 36),Z2643,Z3914⟩,⟨Z942,(R u36 Z2023 36),(R (R (R Z2885 u52 52) u64 64) u184 184),Z4096⟩,⟨(R u85 Z1168 85),Z2217,(R (R (R Z3234 u59 59) u64 64) u191 191),(R u85 Z1168 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
