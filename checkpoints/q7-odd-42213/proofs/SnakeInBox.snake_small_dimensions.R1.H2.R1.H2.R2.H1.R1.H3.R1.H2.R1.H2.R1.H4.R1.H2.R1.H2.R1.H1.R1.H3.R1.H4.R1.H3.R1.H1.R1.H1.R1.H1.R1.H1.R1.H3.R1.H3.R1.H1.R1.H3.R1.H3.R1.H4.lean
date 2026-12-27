import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1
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
private def s2749243 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 12080930868) (lf 548869) (lf 548869)) (lf 1417261) (lf 121510599237829) (lf 17249018089)) (node (node (lf 112709673787525) (lf 1597547) (lf 112709673787525) (lf 112709673787525)) (lf 1387137825643986964) (lf 139103322218653) (lf 3326211)) (node (lf 1237129) (lf 1613893) (lf 1612349146650951718) (lf 3547567)) (node (lf 1368227) (lf 14832738445) (lf 110621361574202983892762670) (lf 3342703))) (node (node (node (lf 1409359877) (lf 1925283) (lf 1409359877) (lf 1409359877)) (lf 3288719399) (lf 9076770979996205891734) (lf 9372081034554964132026)) (node (node (lf 7674638256168252850316) (lf 16644735060) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1482921) (lf 1843407) (lf 3277079)) (node (lf 12550627475) (lf 5839118407) (lf 136905372803301) (lf 3342667)) (node (lf 125906229502117) (lf 13893165199) (lf 1657386792662171728) (lf 3391869))) (node (node (node (lf 1105927) (lf 126455112319016) (lf 1105927) (lf 1105927)) (lf 7583703087) (lf 1794259) (lf 2089087)) (node (node (lf 46732801187861) (lf 131956428636256) (lf 46732801187861) (lf 46732801187861)) (lf 139100905971885) (lf 1585320401323032608) (lf 3424553)) (node (lf 8117414157133615939732) (lf 5436383241) (lf 1941613) (lf 3342685)) (node (lf 783718705347707014) (lf 132506252353743) (lf 9445818464107210014896) (lf 98965710602256))) (node (node (node (lf 2751537157) (lf 131953475846196) (lf 2751537157) (lf 2751537157)) (lf 1080961229026328744) (lf 68725718556749) (lf 141304224751857)) (node (node (lf 117108525670533) (lf 139653412798566) (lf 117108525670533) (lf 117108525670533)) (lf 4228259873) (lf 1603340847750594628) (lf 3359031)) (node (lf 6509830161) (lf 1053962173398220994) (lf 139104127590605) (lf 3539301)) (node (lf 15637749897) (lf 5839151123) (lf 2056419) (lf 10469531676)))) (node (node (node (node (lf 1106053) (lf 14227767331) (lf 1106053) (lf 1106053)) (lf 11068532859376786243596) (lf 990910679573217428) (lf 2056315)) (node (node (lf 918828892453707908) (lf 2031811) (lf 918828892453707908) (lf 918828892453707908)) (lf 12685058197) (lf 139103053652125) (lf 3482023)) (node (lf 14563844233) (lf 5704818693) (lf 9076870068535266394310) (lf 3211591)) (node (lf 29140078370853) (lf 5436465223) (lf 140203907735759) (lf 3457393))) (node (node (node (lf 4630683653) (lf 2031779) (lf 4630683653) (lf 4630683653)) (lf 7449468967) (lf 16711885015) (lf 208915598884956)) (node (node (lf 1543675923) (lf 125358687682646) (lf 1543675923) (lf 1543675923)) (lf 16644473000) (lf 2089179) (lf 3440925)) (node (lf 51129505521685) (lf 6912794631) (lf 1080992019110461608) (lf 3391829)) (node (lf 8412526037914533249156) (lf 1712209) (lf 1657386792661942320) (lf 3506557))) (node (node (node (lf 2617434119) (lf 16644374568) (lf 2617434119) (lf 2617434119)) (lf 3288670225) (lf 53332555817045) (lf 210015244632126)) (node (node (lf 10182981059645553156114) (lf 126459138850916) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 1135011022429913260) (lf 17248821465) (lf 3162411)) (node (lf 1564833) (lf 180324605132808) (lf 68727060930637) (lf 3440993)) (node (lf 22542605918217) (lf 123709085556881) (lf 9445818463007429755056) (lf 123154966773776))) (node (node (node (lf 92918464454791) (lf 14227767363) (lf 92918464454791) (lf 92918464454791)) (lf 3557187603) (lf 105181121531399715726917660) (lf 1157564759124410608)) (node (node (lf 5838659603) (lf 2031851) (lf 5838659603) (lf 5838659603)) (lf 175926021586976) (lf 130307766132933) (lf 3506487)) (node (lf 15100813469) (lf 7315529805) (lf 8855504637150434525356) (lf 3457383)) (node (lf 483363) (lf 14698602707) (lf 1859763) (lf 123155772080156)))) (node (node (node (node (lf 1204359) (lf 15033172003) (lf 1204359) (lf 1204359)) (lf 15906250925) (lf 1761367) (lf 8523833435)) (node (node (lf 113811198713999) (lf 17047249022) (lf 113811198713999) (lf 113811198713999)) (lf 4228276247) (lf 9298167940976408625308) (lf 3383707)) (node (lf 972865490509791368) (lf 97926681115943859833552900) (lf 9076870068535266164902) (lf 3457353)) (node (lf 55528088969221) (lf 7449731087) (lf 140203773452463) (lf 3359091))) (node (node (node (lf 11074084997) (lf 17046986878) (lf 11074084997) (lf 11074084997)) (lf 16040468655) (lf 16711950553) (lf 141304224653533)) (node (node (lf 12013756563) (lf 131955757547606) (lf 12013756563) (lf 12013756563)) (lf 12819341499) (lf 2089167) (lf 3178789)) (node (lf 10478164980977407000588) (lf 127008023109831) (lf 893035) (lf 3539285)) (node (lf 2751782919) (lf 6510223437) (lf 132507192107217) (lf 3408255))) (node (node (node (lf 13355786375) (lf 13087703092) (lf 13355786375) (lf 13355786375)) (lf 97318524493969) (lf 51133398294557) (lf 17114816751)) (node (node (lf 117108525670547) (lf 16644866148) (lf 117108525670547) (lf 117108525670547)) (lf 516143) (lf 1859683) (lf 3326251)) (node (lf 1564827) (lf 745551) (lf 110016382146554406048989228) (lf 3539297)) (node (lf 1333091880732508196) (lf 1080978823360118928) (lf 811091) (lf 131951059927056))) (node (node (node (lf 11342520453) (lf 15033172035) (lf 11342520453) (lf 11342520453)) (lf 12148170899) (lf 139103053766869) (lf 1157563659344281824)) (node (node (lf 14429642899) (lf 17047576702) (lf 14429642899) (lf 14429642899)) (lf 565315) (lf 1044961022799544484) (lf 3522875)) (node (lf 15100813469) (lf 14027432133) (lf 62129856897103) (lf 3195245)) (node (lf 1532077) (lf 51132995624981) (lf 16712130791) (lf 15771861020)))) (node (node (node (node (lf 1597587) (lf 15435874339) (lf 1597587) (lf 1597587)) (lf 15906349229) (lf 188022327394326) (lf 16980599003)) (node (node (lf 1187857) (lf 126458065109076) (lf 1187857) (lf 1187857)) (lf 170428463464470) (lf 15101255887) (lf 3293453)) (node (lf 10537361555) (lf 954875284410613892) (lf 128108608659625) (lf 3195211)) (node (lf 88255274378863047984037892) (lf 16040730831) (lf 9372022478413690945710) (lf 3187075))) (node (node (node (lf 11074183301) (lf 116559507521576) (lf 11074183301) (lf 11074183301)) (lf 16040583343) (lf 8255135771) (lf 1153060609606910140)) (node (node (lf 46731190509587) (lf 125359358771296) (lf 46731190509587) (lf 46731190509587)) (lf 103916399665309) (lf 193520556802128) (lf 3227943)) (node (lf 103914386137229) (lf 1035941177349128326) (lf 1941739) (lf 3473751)) (node (lf 6912532487) (lf 6510223377) (lf 141303419347177) (lf 3539327))) (node (node (node (lf 13356032135) (lf 125356405981236) (lf 13356032135) (lf 13356032135)) (lf 132503030833321) (lf 53332555767837) (lf 141304359002337)) (node (node (lf 14295474325) (lf 15772467302) (lf 14295474325) (lf 14295474325)) (lf 8523341871) (lf 8634112179769926238370) (lf 3424565)) (node (lf 855771900466610318) (lf 1794253) (lf 132507057823949) (lf 3391845)) (node (lf 11879653543) (lf 5839167571) (lf 2056439) (lf 10469269532))) (node (node (node (lf 24740957888517) (lf 15435874371) (lf 24740957888517) (lf 24740957888517)) (lf 29140480991253) (lf 139103322218709) (lf 3227907)) (node (node (lf 14429642899) (lf 16913465468) (lf 14429642899) (lf 14429642899)) (lf 1614019) (lf 61029808136231) (lf 3440961)) (node (lf 319523) (lf 14832738501) (lf 69826438291535) (lf 3211631)) (node (lf 1925295) (lf 1531270608053633044) (lf 16577781975) (lf 139648446742556))))) (node (node (node (node (node (lf 548871) (lf 548899) (lf 548871) (lf 548871)) (lf 3288703013) (lf 119311307415701) (lf 17249018073)) (node (node (lf 95118293082253) (lf 16107044931) (lf 95118293082253) (lf 95118293082253)) (lf 1387137825643986964) (lf 139103053717709) (lf 3350935)) (node (lf 1777815) (lf 5704884293) (lf 131407277777123) (lf 3227973)) (node (lf 1466531) (lf 15906480269) (lf 140203907735783) (lf 3375473))) (node (node (node (lf 2483101701) (lf 16107044899) (lf 2483101701) (lf 2483101701)) (lf 4228259887) (lf 136903762043093) (lf 2072701)) (node (node (lf 7674638256168252850312) (lf 138552693194836) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 16711590057) (lf 2089185) (lf 3293467)) (node (lf 1286173) (lf 6912860231) (lf 132506789388457) (lf 3359055)) (node (lf 125906229436549) (lf 1958095) (lf 1657386792662171696) (lf 3416479))) (node (node (node (lf 1543577607) (lf 11275165736) (lf 1543577607) (lf 1543577607)) (lf 3288703017) (lf 2056411) (lf 210015244730478)) (node (node (lf 46732801122309) (lf 16644833376) (lf 46732801122309) (lf 46732801122309)) (lf 139100905971869) (lf 15101305049) (lf 3457321)) (node (lf 8117414157133615939724) (lf 180325276237892) (lf 68727060930661) (lf 3318163)) (node (lf 1035923583082487970) (lf 123709085573265) (lf 8892402629997261095088) (lf 9664225296))) (node (node (node (lf 2751602697) (lf 16644472884) (lf 2751602697) (lf 2751602697)) (lf 1466419) (lf 51132995575837) (lf 141304224751841)) (node (node (lf 117110136348821) (lf 16107044971) (lf 117110136348821) (lf 117110136348821)) (lf 175926021586976) (lf 1603340847750594596) (lf 3408183)) (node (lf 1297089471455658000) (lf 1679437) (lf 139104127590573) (lf 3359079)) (node (lf 8560081976655523119240) (lf 14430150867) (lf 2056403) (lf 13087506460)))) (node (node (node (node (lf 1204357) (lf 14228414548) (lf 1204357) (lf 1204357)) (lf 11879686309) (lf 972894631594852500) (lf 8523849851)) (node (node (lf 9731956871) (lf 16912449603) (lf 9731956871) (lf 9731956871)) (lf 12148056213) (lf 9298167940976811344076) (lf 3514795)) (node (lf 1777813) (lf 6778560517) (lf 9076870068535266394278) (lf 3375433)) (node (lf 55528357437477) (lf 7449747535) (lf 140203907735727) (lf 3482023))) (node (node (node (lf 4630814725) (lf 16912449571) (lf 4630814725) (lf 4630814725)) (lf 7449600047) (lf 136904298930389) (lf 1711436586065690716)) (node (node (lf 1812127763) (lf 126458199326806) (lf 1812127763) (lf 1812127763)) (lf 8254906427) (lf 17114521807) (lf 3490077)) (node (lf 51129505521677) (lf 56630687948871) (lf 1117020816129425576) (lf 3424597)) (node (lf 1368103) (lf 6510223439) (lf 1657386792527724592) (lf 3539325))) (node (node (node (lf 4764917767) (lf 138549740404776) (lf 4764917767) (lf 4764917767)) (lf 7583703081) (lf 68725987057755) (lf 1720444884832075838)) (node (node (lf 10537312403) (lf 15301697636) (lf 10537312403) (lf 10537312403)) (lf 1564735) (lf 17248821457) (lf 3195179)) (node (lf 10403111055) (lf 180325276237832) (lf 68727060930605) (lf 3473761)) (node (lf 26940786663433) (lf 132505178579089) (lf 1007715) (lf 125353990062096))) (node (node (node (lf 11342520455) (lf 14228676692) (lf 11342520455) (lf 11342520455)) (lf 483379) (lf 123709890978005) (lf 1157564759124410592)) (node (node (lf 5838659591) (lf 16912449643) (lf 5838659591) (lf 5838659591)) (lf 175926021586976) (lf 130307497435301) (lf 3522871)) (node (lf 1319057) (lf 7315497029) (lf 9298240007368015970476) (lf 3506535)) (node (lf 10994736881380318609442) (lf 14430134419) (lf 1728691) (lf 125354795368476)))) (node (node (node (node (lf 1335431) (lf 15033720928) (lf 1335431) (lf 1335431)) (lf 12684992677) (lf 188022327492678) (lf 8523833403)) (node (node (lf 11745222791) (lf 117661971955796) (lf 11745222791) (lf 11745222791)) (lf 3422871575) (lf 15101288663) (lf 3178761)) (node (lf 1269787) (lf 125908377247941) (lf 9076870067985174806694) (lf 3490121)) (node (lf 55528894341157) (lf 12322920481182758518798) (lf 131407143362735) (lf 3391859))) (node (node (node (lf 13221568645) (lf 98967321215016) (lf 13221568645) (lf 13221568645)) (lf 12819226791) (lf 1117015867454570708) (lf 141304224653501)) (node (node (lf 7748434236364146507923) (lf 16644751446) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12685107379) (lf 1144037465285902542) (lf 3227941)) (node (lf 10478164982626875768844) (lf 127007486173319) (lf 909419) (lf 3359063)) (node (lf 6912548903) (lf 7583965261) (lf 132507192107185) (lf 3441023))) (node (node (node (lf 13355835527) (lf 116560312827956) (lf 13355835527) (lf 13355835527)) (lf 132503030849705) (lf 68725718605853) (lf 9445881521099734106302)) (node (node (lf 117110136283283) (lf 138553766936676) (lf 117110136283283) (lf 117110136283283)) (lf 1040447) (lf 6913040483) (lf 3457325)) (node (lf 1237135) (lf 12175328519692063703106) (lf 110016824881924623630434348) (lf 3228003)) (node (lf 1333088032240467976) (lf 1080987069898670224) (lf 811059) (lf 16644177936))) (node (node (node (lf 11342585993) (lf 15033983072) (lf 11342585993) (lf 11342585993)) (lf 12550824083) (lf 121510733455517) (lf 3162371)) (node (node (lf 1237127) (lf 16644964464) (lf 1237127) (lf 1237127)) (lf 581699) (lf 1062975421309026468) (lf 3350935)) (node (lf 123705863938193) (lf 14832771277) (lf 62129856897071) (lf 3244397)) (node (lf 1925293) (lf 51132995510293) (lf 16712130775) (lf 131951865233436)))) (node (node (node (node (lf 873787397950718084) (lf 15436374118) (lf 873787397950718084) (lf 873787397950718084)) (lf 15906218125) (lf 14564384967) (lf 16980598971)) (node (node (lf 6493974569610265067656) (lf 14227955796) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 170427658059798) (lf 17114603735) (lf 3178773)) (node (lf 12550643867) (lf 1026932878448541828) (lf 136905372803303) (lf 3244363)) (node (lf 95119098552453) (lf 14027448463) (lf 1974385) (lf 3219847))) (node (node (node (lf 13221666949) (lf 117659019165736) (lf 13221666949) (lf 13221666949)) (lf 16040452239) (lf 1810651) (lf 1153060609606779068)) (node (node (lf 46732801122323) (lf 126458870415456) (lf 46732801122323) (lf 46732801122323)) (lf 139100906021045) (lf 193520556802080) (lf 3309863)) (node (lf 121508719730829) (lf 5436399685) (lf 1958123) (lf 3490135)) (node (lf 88859811084653856798556166) (lf 7583965201) (lf 132507057856721) (lf 85771570872336))) (node (node (node (lf 7305658333200028598407) (lf 126455917625396) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 132503030833297) (lf 68725987057741) (lf 141304358969585)) (node (node (lf 14295408773) (lf 131956831289446) (lf 14295408773) (lf 14295408773)) (lf 17114325179) (lf 1876069) (lf 3473717)) (node (lf 1318945) (lf 1695939) (lf 132507057823917) (lf 3424613)) (node (lf 11342766217) (lf 6107603027) (lf 2023651) (lf 10940022812))) (node (node (node (lf 9887797121270329483268) (lf 15436636262) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1387137825643986964) (lf 123709890928797) (lf 3252619)) (node (node (lf 14429642887) (lf 17047683198) (lf 14429642887) (lf 14429642887)) (lf 1630403) (lf 1612349146651181126) (lf 3473729)) (node (lf 417827) (lf 15906480325) (lf 69826438291503) (lf 3244399)) (node (lf 1532067) (lf 12544200348022960848916) (lf 17249018103) (lf 11274616867))))) (node (node (node (node (node (lf 548883) (lf 1335363) (lf 548883) (lf 548883)) (lf 7315267629) (lf 121510330671253) (lf 16712016089)) (node (node (lf 112710479126669) (lf 16107724912) (lf 112710479126669) (lf 112710479126669)) (lf 169328347742228) (lf 121510330736797) (lf 3416479)) (node (lf 1319061) (lf 6778626117) (lf 128108608413863) (lf 3293509)) (node (lf 1859747) (lf 8707854109071898083468) (lf 132507192058063) (lf 3408241))) (node (node (node (lf 2483134469) (lf 16107462768) (lf 2483134469) (lf 2483134469)) (lf 7449485359) (lf 14564384981) (lf 1711436586065690716)) (node (node (lf 7674638256168252833928) (lf 139652204838996) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 2039989) (lf 17114554583) (lf 3326235)) (node (lf 18143888236565) (lf 6912925767) (lf 136904835899561) (lf 3342673)) (node (lf 6641602578041397330052) (lf 1695887) (lf 13577312605488510795824) (lf 3441021))) (node (node (node (lf 2617319431) (lf 15771959336) (lf 2617319431) (lf 2617319431)) (lf 62125695672361) (lf 1794203) (lf 1720444884832075838)) (node (node (lf 10182836931262867980292) (lf 138553498501216) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 139100905906333) (lf 15101305041) (lf 3506473)) (node (lf 8117414157133615890572) (lf 1477224662940811272) (lf 62129722662989) (lf 3375457)) (node (lf 1384489) (lf 132505178595473) (lf 9445818464107209818288) (lf 116557896908816))) (node (node (node (lf 9740061023700435124228) (lf 138550545711156) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 434227) (lf 68725718556701) (lf 141304224686305)) (node (node (lf 117110136283269) (lf 16108052592) (lf 117110136283269) (lf 117110136283269)) (lf 21475344432) (lf 1603336999258325028) (lf 3424567)) (node (lf 1319069) (lf 5436448837) (lf 130307497500845) (lf 3408231)) (node (lf 385069) (lf 14698586323) (lf 2056371) (lf 116558702215196)))) (node (node (node (node (lf 1335429) (lf 14362001443) (lf 1335429) (lf 1335429)) (lf 12685025453) (lf 990909030104334484) (lf 8389615707)) (node (node (lf 11745239183) (lf 16913031292) (lf 11745239183) (lf 11745239183)) (lf 846776247694688404) (lf 9298167940976811344028) (lf 3522821)) (node (lf 1777825) (lf 55531042086981) (lf 8781695141208057757862) (lf 3408201)) (node (lf 29139809902597) (lf 7449731143) (lf 132507191861423) (lf 3506545))) (node (node (node (lf 78582687194285503361908741) (lf 16912769148) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 11879702695) (lf 15101272277) (lf 208915598770268)) (node (node (lf 12013707411) (lf 14362173526) (lf 12013707411) (lf 12013707411)) (lf 8254873627) (lf 1761487) (lf 3522845)) (node (lf 10477894764999764770828) (lf 56630687883271) (lf 1117024664621465768) (lf 3473749)) (node (lf 3154452519) (lf 7583965263) (lf 132507192107241) (lf 3359103))) (node (node (node (lf 4765048839) (lf 139649252048936) (lf 4765048839) (lf 4765048839)) (lf 62125695639569) (lf 53332555816989) (lf 17249067259)) (node (node (lf 14295408787) (lf 15772450916) (lf 14295408787) (lf 14295408787)) (lf 516155) (lf 15101206689) (lf 3244331)) (node (lf 12819062935) (lf 180325276221448) (lf 68726792429645) (lf 3490145)) (node (lf 26940786647049) (lf 132506252353681) (lf 1007699) (lf 126453501706256))) (node (node (node (lf 9731907717) (lf 14362001475) (lf 9731907717) (lf 9731907717)) (lf 417811) (lf 139103322218715) (lf 1157564759124345056)) (node (node (lf 1252047976952643590) (lf 16913358972) (lf 1252047976952643590) (lf 1252047976952643590)) (lf 21475229728) (lf 1062977070778040516) (lf 3359035)) (node (lf 1843361) (lf 7315628109) (lf 1957999) (lf 3539303)) (node (lf 1433773) (lf 8043744303020015894674) (lf 1126035161941164210) (lf 126454307012636)))) (node (node (node (node (lf 1597575) (lf 15301640227) (lf 1597575) (lf 1597575)) (lf 11611185293) (lf 188022327492630) (lf 114248139091603012690067514)) (node (node (lf 13892706439) (lf 123159530176596) (lf 13892706439) (lf 13892706439)) (lf 4228177943) (lf 17114603739) (lf 3211529)) (node (lf 1270064574820999186) (lf 117111747289221) (lf 132506789404901) (lf 3539273)) (node (lf 55528894275589) (lf 14027448519) (lf 8855513644349823500462) (lf 3252619))) (node (node (node (lf 11074117765) (lf 11274838056) (lf 11074117765) (lf 11074117765)) (lf 11745419407) (lf 1794139) (lf 139104127525053)) (node (node (lf 1220629) (lf 138552827412566) (lf 1220629) (lf 1220629)) (lf 12685107355) (lf 1843297) (lf 3309861)) (node (lf 103914386186381) (lf 127008023044231) (lf 876643) (lf 3408215)) (node (lf 56627600613383) (lf 62128917192781) (lf 132507192074417) (lf 3473791))) (node (node (node (lf 11208417415) (lf 117659824472116) (lf 11208417415) (lf 11208417415)) (lf 132503030849681) (lf 53332555767885) (lf 141304359002361)) (node (node (lf 10537312389) (lf 139653278580836) (lf 10537312389) (lf 10537312389)) (lf 8523341871) (lf 106993846205060452603936802) (lf 3375413)) (node (lf 1564823) (lf 1695949) (lf 110016824868412175078228012) (lf 3342691)) (node (lf 1333091880732508168) (lf 1080987069898653840) (lf 679987) (lf 138548129792016))) (node (node (node (lf 756683911430455428) (lf 15301640259) (lf 756683911430455428) (lf 756683911430455428)) (lf 837768498751226002) (lf 139103053766813) (lf 3187075)) (node (node (lf 1761431) (lf 138554572243056) (lf 1761431) (lf 1761431)) (lf 680003) (lf 1062977070777794724) (lf 3375425)) (node (lf 15100813457) (lf 15906513101) (lf 69826572574799) (lf 3309933)) (node (lf 1433763) (lf 1531274456545771588) (lf 17114783975) (lf 16644276252)))) (node (node (node (node (lf 1089541) (lf 876579) (lf 1089541) (lf 1089541)) (lf 8707709976289488437388) (lf 14430134471) (lf 17114816731)) (node (node (lf 7674566190327676371080) (lf 15772319828) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 170428463366166) (lf 1843415) (lf 3227925)) (node (lf 14698127515) (lf 1026937276495052932) (lf 132506789404841) (lf 3260747)) (node (lf 125906229469349) (lf 1695943) (lf 62129856946225) (lf 3309947))) (node (node (node (lf 13221798021) (lf 123156577386536) (lf 13221798021) (lf 13221798021)) (lf 1450033) (lf 16846135515) (lf 1139548160517701820)) (node (node (lf 29139004465157) (lf 15033262176) (lf 29139004465157) (lf 29139004465157)) (lf 139100906021021) (lf 1585320401323032608) (lf 3375401)) (node (lf 6936696433977169445004) (lf 4765294601) (lf 1925347) (lf 3539287)) (node (lf 127004935774343) (lf 62128917192721) (lf 141303419314353) (lf 9663963152))) (node (node (node (lf 1122313) (lf 12080472116) (lf 1122313) (lf 1122313)) (lf 132503030800529) (lf 53332555702301) (lf 141304358969569)) (node (node (lf 14295670933) (lf 16644882534) (lf 14295670933) (lf 14295670933)) (lf 17114325167) (lf 59930162520101) (lf 3506485)) (node (lf 2214830097) (lf 1794255) (lf 139104396091597) (lf 3457381)) (node (lf 11342749833) (lf 5704933395) (lf 2023635) (lf 92369446043676))) (node (node (node (lf 9887797121271134814221) (lf 876611) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 169328347856932) (lf 139103322218701) (lf 3260675)) (node (node (lf 1237141) (lf 139654889193596) (lf 1237141) (lf 1237141)) (lf 1728707) (lf 1612349146651181094) (lf 3506497)) (node (lf 811043) (lf 13758931085) (lf 110620845065368920025317422) (lf 3285391)) (node (lf 1925307) (lf 1531274456545656852) (lf 16712130793) (lf 11275624488))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 1597603) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 7315234853) (lf 990910679573217476) (lf 1153058410315186392)) (node (node (lf 112711552868493) (lf 2031683) (lf 112711552868493) (lf 112711552868493)) (lf 12685058213) (lf 139103053717661) (lf 3449251)) (node (lf 1220745) (lf 6778691653) (lf 127008828350631) (lf 3342661)) (node (lf 1351717) (lf 1695823) (lf 132507192058031) (lf 3441009))) (node (node (node (lf 2483200005) (lf 2031651) (lf 2483200005) (lf 2483200005)) (lf 4228243495) (lf 136904298930391) (lf 208915598884972)) (node (node (lf 1204243) (lf 123159664394326) (lf 1204243) (lf 1204243)) (lf 2039977) (lf 1794263) (lf 3391773)) (node (lf 51129237069845) (lf 5839052807) (lf 136905372803241) (lf 3375445)) (node (lf 8412490009117514285188) (lf 16040714383) (lf 13577312605488510795824) (lf 3473789))) (node (node (node (lf 4764803079) (lf 131952670539816) (lf 4764803079) (lf 4764803079)) (lf 7583703085) (lf 1810525) (lf 210015244730430)) (node (node (lf 10182981046450943836164) (lf 139653010145376) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 851282596235411612) (lf 15101272273) (lf 3522857)) (node (lf 1319063) (lf 1477224662940811272) (lf 62129722662957) (lf 3408225)) (node (lf 26940786663461) (lf 132506252353741) (lf 9445818464106941382832) (lf 117657408552976))) (node (node (node (lf 9731907719) (lf 139650057355316) (lf 9731907719) (lf 9731907719)) (lf 3959857203) (lf 68725718491165) (lf 141303956250849)) (node (node (lf 1237015) (lf 2031723) (lf 1237015) (lf 1237015)) (lf 21475344416) (lf 1603340847750348836) (lf 3473719)) (node (lf 10805813393) (lf 6241787981) (lf 139104127393965) (lf 3424615)) (node (lf 483373) (lf 14295916691) (lf 1859795) (lf 117658213859356)))) (node (node (node (node (lf 1597573) (lf 14362632278) (lf 1597573) (lf 1597573)) (lf 11879686285) (lf 990910679573102740) (lf 8389615675)) (node (node (lf 13892722831) (lf 17046683715) (lf 13892722831) (lf 13892722831)) (lf 4228276263) (lf 9298167940976811278492) (lf 3547567)) (node (lf 1777801) (lf 55531042021381) (lf 9076843046387410583718) (lf 3424585)) (node (lf 55528894308389) (lf 5302181903) (lf 140203773452495) (lf 3539313))) (node (node (node (lf 9463472261) (lf 17046683683) (lf 9463472261) (lf 9463472261)) (lf 12819243183) (lf 16711885013) (lf 139105067049149)) (node (node (lf 12013723795) (lf 15772336214) (lf 12013723795) (lf 12013723795)) (lf 11585104751532957909018) (lf 2089175) (lf 3244321)) (node (lf 10478164982626875817996) (lf 98531217821735768159698950) (lf 1117024664621449384) (lf 3490133)) (node (lf 56628003282983) (lf 62128917192783) (lf 141303419363565) (lf 3383707))) (node (node (node (lf 11208302727) (lf 12080144436) (lf 11208302727) (lf 11208302727)) (lf 7583703057) (lf 68725718605909) (lf 17249067247)) (node (node (lf 99516339626131) (lf 131956697071716) (lf 99516339626131) (lf 99516339626131)) (lf 8523341883) (lf 9445746396616225063072) (lf 3309867)) (node (lf 1269903) (lf 647245) (lf 68726792429613) (lf 3514795)) (node (lf 10920688686960707141640) (lf 1080987069898670284) (lf 1007667) (lf 15771762704))) (node (node (node (lf 92918464454789) (lf 14362894422) (lf 92918464454789) (lf 92918464454789)) (lf 12550840499) (lf 123709890977949) (lf 1157564758855909600)) (node (node (lf 1237139) (lf 17046683755) (lf 1237139) (lf 1237139)) (lf 1597507) (lf 1062977070778040484) (lf 3391803)) (node (lf 10805813393) (lf 7315496973) (lf 69826572574823) (lf 3178861)) (node (lf 1417379) (lf 1744981) (lf 17114800375) (lf 10469859356)))) (node (node (node (node (lf 1335443) (lf 15302156388) (lf 1335443) (lf 1335443)) (lf 15906218149) (lf 1540278906820018198) (lf 17114833147)) (node (node (lf 13892968591) (lf 125358553464916) (lf 13892968591) (lf 13892968591)) (lf 170428463464486) (lf 1843419) (lf 3326217)) (node (lf 1270064576834265106) (lf 125908377182341) (lf 136904835916005) (lf 3162443)) (node (lf 88253503491431971867082756) (lf 1712335) (lf 9372026984762365821102) (lf 3449251))) (node (node (node (lf 13221601413) (lf 13087604776) (lf 13221601413) (lf 13221601413)) (lf 16040452263) (lf 6241869851) (lf 1153060609606910172)) (node (node (lf 29139004465171) (lf 139652339056726) (lf 29139004465171) (lf 29139004465171)) (lf 9224227824150620029082) (lf 53332555735073) (lf 3211559)) (node (lf 103914654638229) (lf 963883583311200390) (lf 1007723) (lf 3424599)) (node (lf 6912598055) (lf 7584096337) (lf 141303419363537) (lf 3506559))) (node (node (node (lf 13355901063) (lf 123157382692916) (lf 13355901063) (lf 13355901063)) (lf 97318390276241) (lf 68725987057749) (lf 141304359002353)) (node (node (lf 12147990677) (lf 15435915366) (lf 12147990677) (lf 12147990677)) (lf 8523341883) (lf 15504023779) (lf 3391797)) (node (lf 1564815) (lf 1679555) (lf 139104396091621) (lf 3375461)) (node (lf 1333091880732491784) (lf 1728595) (lf 1666398938913718322) (lf 139647641436176))) (node (node (node (lf 1155085) (lf 15302418532) (lf 1155085) (lf 1155085)) (lf 1482805) (lf 123709890928845) (lf 3195139)) (node (node (lf 14429642887) (lf 139654083887216) (lf 14429642887) (lf 14429642887)) (lf 811075) (lf 1892455) (lf 3408193)) (node (lf 303139) (lf 14027432077) (lf 69826572574767) (lf 3342701)) (node (lf 1532079) (lf 1531274456545771540) (lf 17114783959) (lf 138548935098396)))) (node (node (node (node (lf 872488965) (lf 1335403) (lf 872488965) (lf 872488965)) (lf 1433647) (lf 14430036119) (lf 17114816699)) (node (node (lf 7674638247921714299016) (lf 131955623329876) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1396149972701069334) (lf 17114603727) (lf 3162391)) (node (lf 120407060603027) (lf 1630279) (lf 136904835915945) (lf 3293515)) (node (lf 99517413499013) (lf 16040714439) (lf 62129722499121) (lf 3375485))) (node (node (node (lf 7231862348606289805445) (lf 125355600674856) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 3288719401) (lf 14832853147) (lf 1153060608667254972)) (node (node (lf 46731190509573) (lf 15772418144) (lf 46731190509573) (lf 46731190509573)) (lf 103915996946589) (lf 193520556703776) (lf 3408169)) (node (lf 8117288054694580748428) (lf 5436399625) (lf 2056427) (lf 3277149)) (node (lf 127005338427527) (lf 101553901350691461298487312) (lf 9445818464107210014928) (lf 92368640737296))) (node (node (node (lf 2751537159) (lf 15772057652) (lf 2751537159) (lf 2751537159)) (lf 797232803100295312) (lf 68725987057693) (lf 141304358904033)) (node (node (lf 99516339626117) (lf 138553901154406) (lf 99516339626117) (lf 99516339626117)) (lf 139650796044462) (lf 59930162274341) (lf 3522869)) (node (lf 6509830173) (lf 1794243) (lf 139104396091565) (lf 3506533)) (node (lf 15637815465) (lf 6107619411) (lf 2023603) (lf 98966515908636))) (node (node (node (lf 86321394720901) (lf 1925187) (lf 86321394720901) (lf 86321394720901)) (lf 169328347856916) (lf 123709890863261) (lf 3293443)) (node (lf 1319063) (lf 1859779) (lf 1612345298024710182) (lf 3522881)) (node (lf 1351843) (lf 15906611405) (lf 110621361578709332567638062) (lf 3309935)) (node (lf 1053944579064430754) (lf 121510330785989) (lf 16712130777) (lf 12080021539))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x104a30ac5370c29 0xcac20948ff864a 0x19c036801a9203 0x24163cb87489207) (w 0x1052483c60b0c8d 0x1734323490987b2 0x24363d187589217 0x1ebc399490f8f0a)) (q (w 0xa6a489c70b1223 0x1da437484ff0ba6 0x1ce439d86890d16 0xc94344c1b30832) (w 0x245e3d786e0922b 0x1d1c48cc7a30f41 0xa5a48ec6251237 0x7ac16c891f835a))) (q (q (w 0x19ec35886cd0332 0x1c33986790cea 0x248e2b786449243 0x10242ab803b0635) (w 0xf9430c8637080e 0x191c2e78298924b 0x1a2c3d986e9124f 0x24a639b873b0d0e)) (q (w 0x1ac3e982491091 0x125c1b0492b80ce 0x175420a492d8942 0x18dc2f18408925f) (w 0x24ce30b86369263 0x1eb249ac3d907ed 0x24e63cf89378f5e 0x24ee08c80cf0279)))) (q (q (q (w 0x24f607780f30035 0x24ca49fc9190f09 0x219443389418caa 0x1e8c353494390c6) (w 0x251606e84088d4f 0x251e39987af0e4d 0x4cc36c87970d51 0x1e8c37b46a984f6)) (q (w 0x252e3cd87189293 0x1d124a6c6170c75 0x25463d6894f8f5e 0x251c1fc4953897e) (w 0x1a443c885d692ab 0x255e15288488f23 0x5b408849598542 0x257632a860692b7))) (q (q (w 0x1ce24afc7970db1 0x13924b0c7690f16 0x1e8c39449638ba2 0x1cca4b3c74712cb) (w 0x25a6209894f929e 0x1bf44b5c74f0e99 0xba44b7c4bf12db 0x25ce4a486d692e3)) (q (w 0xab408b42e385c6 0x1e5c39542ad8872 0x25d62e686428873 0xa9c43149778826) (w 0x25664ac89799066 0x191a4bdc6170c71 0x1ebc37a497d85a6 0x260632c894c92ff))))) (q (q (q (q (w 0x5624c1c9170de9 0xa9c3ee498582ca 0x3743f249878fea 0x1b8414b49898fbe) (w 0x111c2a0863c9317 0x9ee132827a931b 0x263e2f785f3116d 0x264641c80dd1065)) (q (w 0x1d8c4c9c7af0f05 0x218c06e88a0932b 0x26662ab863e932f 0x1aaa4cdc5e50c71) (w 0x37445246ab8d16 0x1b3c3a1871e933b 0x25da4cfc1eb06a6 0x1b421c7c38f0722))) (q (q (w 0x104a1c8c1eb0d06 0x174c27246d19216 0x2686161863a92ef 0x4424d1c2cb05d5) (w 0x36442949a582ca 0x10224c4c98901ae 0x1e8c36b49a7890e 0x20a4444801a9353)) (q (w 0x12242ae863e9113 0x1cbc3a786dc9357 0xfe44d7c281135b 0x1cb24d9c2651363) (w 0xfe44dac75d0f16 0x259c26049b789ca 0x25fe4bf87ac9373 0xfea4ddc97305d9)))) (q (q (q (w 0xff2141c2830baa 0x1d3c39749bd9372 0x27060b88110937f 0x1d5c4e1c7af0ec5) (w 0x271e153884c938b 0x18ea4e4c6110c8d 0x17541fc49cb888e 0x1b3e36781ea939b)) (q (w 0x230a4e7c447099d 0x1eb24e8c83d054e 0x19242d487ad9326 0x10ec1bc83609327) (w 0x2756485841493a7 0x3d4407886f1279 0x21ac405893c93af 0x27664c182e6927b))) (q (q (w 0x1e924afc95f0f49 0x257c31449db8f2e 0x92c4dd828492bf 0x33400d49dd831e) (w 0x25cc13f49df81b6 0x102c4e9840893c3 0x193431049d393be 0x19360fc81f70886)) (q (w 0x240a4efc9390c4d 0x245c3cf49038232 0x274e1f189d293c7 0xb4c31489e3052d) (w 0xa9442949e38c16 0x279e169829693cb 0x6a4f4c6f505cd 0xa5a4f5c0d50196)))))) (q (q (q (q (q (w 0x1e824f6c2d313b2 0x27be17389499292 0x27c636b87a30d7d 0x63c125827d03a2) (w 0x1b043cb86f893e7 0x111622284b293eb 0x1b224fbc159073a 0x31c0f5869b0f32)) (q (w 0x117c4af827c93f3 0x27f60af89ec93f7 0x1de24ffc5d504fd 0xb542be83531296) (w 0x1ecc39d86d09297 0x1b9437486870d16 0x1cda368c2d3052e 0x28063d987378f2e))) (q (q (w 0x17544be8a038826 0x1c3a368c6d10b9e 0x281e3a48a058f2e 0x282e25f8a098696) (w 0x1b963d987970dc9 0x19e2506c647052e 0x1c3668a0f8f2a 0x13c410b856a9423)) (q (w 0x18842f64a1389da 0x285e16081fe942b 0x1e1c50cc7970d81 0x285e15d8a169437) (w 0xd4c0038a0f0e35 0x247648e84b8941f 0x1a1450ec7a10c51 0x288648d8628943f)))) (q (q (q (w 0x9f2511c3171425 0x172c2714a2584ca 0x1ca43d1870c944f 0x262e348898a9453) (w 0x15842774a2b8e16 0x28be2e98296945b 0x7fa518c265052d 0x1392519c2bd058a)) (q (w 0x25443234a35831e 0x1a063418680946f 0x1382341c2710165 0x1ca43ac83f50ba2) (w 0x115c50e47598d0a 0x25ac25c4a1d8c16 0x28ee3a7873a9473 0x28fe2098a3d8dd2))) (q (q (w 0x18a2520c18f03a1 0x1ccc3488a438f3e 0x115c30583d90826 0x1cce1698a308d23) (w 0x17b2522c2d31419 0x3041fb4a478c32 0x246c2604a4988b2 0x29364b682e69497)) (q (w 0x25a425d4a4f8976 0x294e1ec841294a3 0xb9a52ac9ef0c51 0x296613f8a5792e6) (w 0x12ea52dc3b70981 0x8442df4a5d9442 0x108c3034a5f8b8e 0x298e1ce833694c3))))) (q (q (q (q (w 0x299611681d90381 0x189a30fc61f03fd 0x92c0ea4a679292 0x1c4c34586c514d3) (w 0xa6a535c3b70696 0x152c3134a6d947a 0x29c63a7871294df 0x7541a58a738d8a)) (q (w 0x16762ce862694eb 0x12fa53bc26513d9 0xc1c1fe4a79877a 0x29f618383f494f7) (w 0xfda53fc4390f49 0x1e9439786290b9a 0x1b6436e86870d16 0x19ec33c80068d17))) (q (q (w 0x1a1c39583f68cf3 0x18a413f87a50baa 0x251c209467b8d16 0x1cae1ec83f70db3) (w 0x692540c3a90b7d 0xc1c42c4a83807a 0x2a1e1c88780950b 0xd0a544c36b0c49)) (q (w 0x13043a486870e1e 0x1b0648286c08d0f 0x1baa363c68f0d8d 0xb4c51546eb8d1e) (w 0x28ae08d8142920b 0x7aa36fc68f0dbd 0x281c2604a119422 0x61c18084f09517)))) (q (q (q (w 0x1a2e345827e951b 0xedc1a14a8f8b9e 0x1b3636681ea9523 0xd4a549c5cb09c1) (w 0xae40ff471b8e36 0x25243164a95857e 0xfd42e68628952f 0x1a1439487a11533)) (q (w 0x1e263c587889537 0x13042d58a9d8e96 0xedc1838686953f 0x2a8e18383429543) (w 0x2a96469865511a9 0x2a9e32a865b11e9 0x2a9c47e866111ed 0x2aa62f2828c954f))) (q (q (w 0x26f2555c4591379 0x24343864aad876e 0x2ac61258a40955f 0x1afa559ca710685) (w 0x1a3c3c74ab5921a 0x1c42347c6ff0b56 0x2c413a47118f16 0x2a8c13289048163)) (q (w 0x28a41fc4905876e 0x2ae60a7809a956f 0x13ba15bc11b056d 0xc041fc4abb8ac6) (w 0x191a55fc4f1157b 0x11541fa4ac18b9e 0x19d433980069587 0x19d637b82ec8ce7))))))) (q (q (q (q (q (q (w 0x1b0a562c6bf03a1 0x116425d4ac78f16 0x2b2e53684169593 0x187a566c74714b5) (w 0x185c329461f8a7e 0x29960c08a64959f 0x2a1a568c2fb066d 0x191c115857d059e)) (q (w 0x111c2044a878c86 0xc5c2784ad3816a 0x182c1698a5495ab 0x2b660c781d295af) (w 0x18a24ecc9d91461 0x2b7613f8adb8b9e 0x1a1634286d70f42 0x1e8620c894f097d))) (q (q (w 0x2ca56fc317081d 0x173c13f4ae18232 0x1ea436e8adc95c7 0x2b9619889d295bb) (w 0x195443386d110aa 0x181c152886510be 0x17c40c081ab085e 0x141402c82fb063e)) (q (w 0x28c04283ce95cf 0x1302574c16f0136 0x2bb61758aeb92da 0x2ba43ef815f08b2) (w 0x29ac02e80630f82 0xb4c42a8331076e 0x2184433824b0da2 0x7043308655046a)))) (q (q (q (w 0x25644f28a6510ca 0x6040d582a5054e 0x2b9c25a8059063e 0x2bbe0b580a295cf) (w 0x2bc6303842914c5 0x16417d85f115ce 0x11643954ae78a0a 0x1c2c5514af38182)) (q (w 0x1d3c3af84e695eb 0x2be6036809c95ef 0x18c5354afb806e 0x2a8c5398ab095fb) (w 0x2c060b287f695ff 0x6042f680b102b1 0x9945224b0384ee 0x2bfe1db8afe960b))) (q (q (w 0x6ac58186091609 0x28b454184ec9607 0xc642784b078ac2 0x17b413a800b034a) (w 0x2c2658383610c32 0x7dc20e841f1605 0x6040e08233046a 0xddc1e7441f80b2)) (q (w 0x1f2c581c0a30136 0x233c535805d00c6 0xfa41b04b0b896a 0x2a9a583cb071612) (w 0x6ac585841f15fe 0x8d43308a65063e 0x7e430389d3160e 0x1640e081ed03ee))))) (q (q (q (q (w 0xbec13b8429054e 0x2bfc552441f8302 0x56c53b4aff954e 0xc7c0d5841f15fe) (w 0x7e430389d3160e 0x1640e081ed03ee 0xbec13b8429054e 0x1ebc35e441f8302)) (q (w 0x1ccc55886e114ef 0x107c44b889f114a 0x2c1c32a86610356 0x7dc0fc860713a6) (w 0xa9c02c81c103da 0x60417d82770852 0x2134482883e883f 0x2c1c20f8839108e))) (q (q (w 0x7b40fb81f913a6 0xa9c33086550382 0x6ac21483310c0e 0xbec18f85f10302) (w 0x9dc283850500b2 0x19842e3441f95ce 0xbec20f8a62920b 0x4740a0441f80b2)) (q (w 0x564481811095ff 0x584481c7d501ea 0xbac1248902960f 0xbec0c089eb160e) (w 0x1b4445a82d300b2 0x1b843d786f5063e 0x27f2481c1ab0e66 0x9243ea49eb84ca)))) (q (q (q (w 0x240c0ad816f05d6 0x8d411989eb0fee 0x1bd415381c11096 0x22d437084290f5e) (w 0x6ac36882d30e66 0x240e02c831f0302 0x1740318ae90fa9 0x704425823514d6)) (q (w 0x6ac19882a714ca 0x12d402c831f0302 0x240c47e865b154e 0x1f524f5cae7083e) (w 0x2bf41ca805d0146 0x212c11a833714d6 0x6ac1538a650382 0x16417d831f0302))) (q (q (w 0x27ac5738903154e 0x29224f5c165083e 0x26e61ec84591372 0x164531c2fb14c5) (w 0xbb406089e0960f 0x212c4e9824b1146 0x2c1c2148331054e 0x23b402c82fb0302)) (q (w 0x1fdc0af8aa704ca 0x2b9c20f890313d6 0x16417d85f115e2 0x304345441f8a0a) (w 0x274e05a83f69207 0x18924f0ca5704f9 0x6ac58249eb8a86 0x2b9252bc41f0c16)))))) (q (q (q (q (q (w 0x9d450a4ae585f6 0xee43a684c0942b 0x92417686fd0e9e 0x1fe43eb845f15cf) (w 0x2b2a582c16502d6 0xc7c45b89f701ce 0x107432685ec9613 0x7dc07a81590162)) (q (w 0x28541ae83368163 0x27dc58480ef07ae 0xbec0c081ab0162 0x9dc25a850700b2) (w 0x8d40fb826511e2 0x56c582441d8466 0xa9c0e0884d083a 0x188c02c85f10302))) (q (q (w 0x12e220eca57083e 0x1fc57c464d929e 0xad615a82c8942b 0xba2164c13f041a) (w 0x1bf417642e9849e 0x1d36260874d0e9e 0x105a52bc24905d9 0x1e9a14fc29f147a)) (q (w 0x173c36186270f16 0x1b0e2a189f31562 0x107620e84af160d 0x28743d187b10c8d) (w 0xa94433860b05a6 0x2b944294a1d895e 0x10a4152885f143a 0x107420f80590302)))) (q (q (q (w 0x1f0402e8aee883f 0xcdc1ca8afd14d6 0x196c43082fb063e 0x70411a86d110ce) (w 0xa9c4ac8a6510aa 0xc7c0c081ab054a 0x107620f841d00b2 0x181a20fc60b12f9)) (q (w 0x10a43034a1d885e 0x16417d8af0947b 0x17c4282841d15cb 0x2bbe2f88606883b) (w 0x2b9628285f115c9 0x2c6176815b0161 0x13c4578c37b09dd 0x1e8c36b827d030e))) (q (q (w 0xd5419b80b10dee 0x994331827705f6 0x23dc153884d0496 0x2a0c27740b18cce) (w 0x2c436bc56b1426 0x8d411986c311aa 0xa9c0e0884d03da 0x23c402c81810356)) (q (w 0x199c47b866311fa 0x141c28285f104ee 0x2c6572841d118e 0x219a541c301081d) (w 0x2c60588afd854a 0x1b5c1aa84af066d 0x6ac42b86c31172 0x22fc02c82fb0302))))) (q (q (q (q (w 0xcde46081c5118a 0xcda361c6c703a1 0x6040e081ed054a 0x1954283850500b2) (w 0x197420e865b038a 0x102a19bcae50162 0x1194481450587c6 0x197419b89d08a0f)) (q (w 0x2c620e8ae50162 0xcde37087af0ead 0xa0436bc5d309c5 0x240e53f86288dc3) (w 0x27460608465126a 0x2b962e383750b81 0x2c1627d85cb0c95 0x28a584c3bb0695))) (q (q (w 0x15bc3214b0b811a 0x2c3e23283f6961b 0x143a588c7970f65 0x2c4e2f8851709ae) (w 0x7fa58ac0830289 0x28a41a64b178b22 0x276e4ed875a9453 0x13fc389874f0ed5)) (q (w 0x1e8c3b247138692 0x2c6e1cf85969633 0x267a58ec2150289 0x13fa58fc5790af6) (w 0x244c1a44b218ba2 0x2c963cb87869647 0x168a593c7830b51 0x1dac27f490f921e)))) (q (q (q (w 0x1cee39d85d30e9e 0xa0e06084650505 0xa7a3a7c5cb09f5 0x18aa14fc4170e76) (w 0x1d6a39dc3fb14fe 0xcfc2d4475b8f2e 0x26d64da84e09653 0x24b2588cb110ecd)) (q (w 0x1da2496c85110be 0x2c6439447698f16 0xf6454283f88e53 0x2cae23f84ce9633) (w 0x189a3b1ca770ec5 0xc7c2894a778a86 0x2cbe0d5856d165b 0x18aa397caf70e5d))) (q (q (w 0xa0a57bc4e713b6 0xfea141c72d0db6 0x1e2c3ae4b31935a 0x2cce06d84088ebb) (w 0x16ac387cb250e1d 0x2c9603183bb069a 0x18e259ac30109c9 0x15bc44c4b378aae)) (q (w 0xc944584b39913e 0x2cf6028850e9677 0x194a59fc0dd0815 0xeec1a64b418bc2) (w 0x2d161ba84ce9687 0xd32340c681000d 0x9343eb4b4780c6 0x15b43294b4991ee)))))))) (q (q (q (q (q (q (q (w 0x2d364bf86489697 0x15bc2d4870f0695 0x134c27e4b4f8776 0x1c3e38785a896a3) (w 0x2d4e12582490fa1 0x16aa37fc7010dfd 0xd40a24b558776 0xc9426984fe96af)) (q (w 0x2d6e105826096b3 0x23d25aec60b0c51 0x19225afc7d5049a 0x1e5c3b34b619622) (w 0x1e5e23c84088ecf 0x14225b1c0c1161d 0x15b42894b6589ae 0x2da64ef890696cf))) (q (q (w 0x1912397c72f07e9 0x17842794b6b8c16 0x2dbe18388d296db 0x5fc01a8215034d) (w 0x70e0c081c296e3 0x188213ac18304e9 0x14ec2cc46218a7e 0x165629d85948b33)) (q (w 0x136219cc2fb0671 0xbf41f644d985fe 0xc6617c831887db 0xc7218dc2f90635) (w 0x6040e0431d85f2 0x165e29d85968383 0x15aa2b4c5390ad1 0x5fc0d3456b8a72)))) (q (q (q (w 0x6960bf81a4834f 0x29820d4c17f0351 0x14ec58d4a618be6 0x155629885549637) (w 0x15422a9c5310aa5 0x5e40dd45518a62 0xc4617883108377 0x65a197c2f3065d)) (q (w 0x14cc2bf419782ee 0x160629985808aff 0x13522bec5330af9 0x5dc0cc44d58a6a) (w 0x28560b78a148333 0x2c92492c35f1249 0x14cc58f4b25849a 0x24860bb8920963f))) (q (q (w 0x1a33fc67f000d 0x19f400346778cee 0xb6346802c800f 0x7aa33ec6c903d5) (w 0x1b4c10441eb8d96 0x1a3637682ae8413 0xaba364c6ef055d 0x1c5c1a942af8de2)) (q (w 0x1b4e38c83528d97 0xd4a376c71d06a5 0x1c841a946ef8e3e 0xe4e391839286a7) (w 0x1352378c75309a9 0x1e4c2eb44d58eaa 0x18563ce86148baf 0xe4a346c7af0d19))))) (q (q (q (q (w 0x1e8c36443938f5e 0x175e3d185d68d93 0x1ab2104c78b0411 0x1c0401646ad8e02) (w 0xabe38082ae805b 0x19f234fc7990d3d 0x1e64365467d8f32 0x1c063cd87708d97)) (q (w 0x7aa33bc79b0ced 0x1e6c36941eb8f36 0x1a763ca869c8da7 0x1ae2359c7950d65) (w 0x1e5438146b98f2a 0x1bc63ca86f08e07 0x1bb2003c77d000d 0x1d0c34c46ed8efa))) (q (q (w 0x1a8e3a186a28d33 0x19fa382c7430e09 0x1d0c377467f8e86 0x1a9637986a48ddf) (w 0x6a34bc6f30d2d 0xbf400d435b86b6 0xbe617c801a85fb 0x6a379c8810035)) (q (w 0xbec00d42ef85de 0xbfe17f801a85f7 0x6a1abc3570035 0x20dc00d435f86be) (w 0x1c6643b801a8e2f 0x6a38ec86b0035 0x224400d471f911a 0x1c8e442801a8e43)))) (q (q (q (w 0x6a3a1c86f0035 0x21cc00d475390f6 0x1dc6428801a8eab 0xd8200dc7e30035) (w 0x201c1b040198032 0x3e00783608efb 0x1df200ac01506c1 0x61426c43619042)) (q (w 0x1bce40f86f289b3 0xbfa177c80505dd 0x5f426a42ff830a 0x1bc60be86f089ab) (w 0x1c6238bc7fd0e2d 0x202c38e4719902e 0x1c7e416871e8e3b 0x1c8a390c8310e41))) (q (q (w 0x203c3a14723904a 0x1d4e40d87528e87 0x1dc23aac8130ea9 0x1f6c00d47719002) (w 0x1df61ac89248037 0x13ca370c18f0dc1 0x111c2f3862d0a82 0x139a3c5c40f0816)) (q (w 0x25dc13e4793831e 0x99c5084795831e 0x9fc0c6879984d2 0x24343ca479b850a) (w 0x6444447959352 0x1e76474800f002a 0x119417686850ded 0x1b5c13e47a38182)))))) (q (q (q (q (q (w 0x1eac3d286df0eb6 0x1b5e0c785430c4e 0x1ee43d7c6eb0531 0x15641e385be8fb7) (w 0x201e10c863a8fc7 0xdec2f1880b8ad2 0x24c4204840f1043 0x36c38b483788f2)) (q (w 0x150c5aa4851819a 0xc9442d486b849e 0xf84193867890df 0x216a439c4150832) (w 0x235243bc8610ade 0x202c31b487b860e 0x25141f382f89017 0xdec4054881881e))) (q (q (w 0x24cc30b8885880e 0x24a4484488d88f2 0x1b6c3ae84e29123 0x63c36b827d0b96) (w 0x121c31f49258a86 0x1b5c2e7892496ab 0x2496309897c8daf 0x283e1ee83db141d)) (q (w 0xd325b9c3b70699 0x85c2b44a8b9516 0x25944e6827e96eb 0x2a3c33d49cd9352) (w 0x6bc0da8a108cf7 0x15bc0d984fc835f 0xed41a94a8f89a6 0x2ac08a4b77875e)))) (q (q (q (w 0x4562f2863c8157 0x20c042828d0ad2 0x10825bcc14516e2 0x6cc5a84b7b8bc6) (w 0x2dfe13782b696fb 0x168a5c0c24b05d9 0x7425c1c5310a66 0x2ca5c2c17902ee)) (q (w 0x9c45c3c3eb01f2 0xd4a5c4c0cf0232 0x1dd42aa4b8b8892 0x254425d4b8d8dde) (w 0xa625c7c4491392 0x11241fa4b9184da 0x2e56252879c9727 0x12ea5cbc61b0c75))) (q (q (w 0xf418d4b99889a 0x6cc27f4b9b86f6 0x121c0718408973b 0x2e861bf863a973f) (w 0x2e8e25684a70f39 0x2e96269856f09f5 0xa5a5d3c6ff05d9 0x11544cf4ba98b9e)) (q (w 0x191c25c85750c26 0xa6a5d5c9c90c92 0x543904bad8362 0x20525d7c8f1001e) (w 0x2ec60bb817d09c6 0x1bac493c937124d 0x13825d9c7510e8a 0xbdc43a888b0a86))))) (q (q (q (q (w 0x189c4754bb585e2 0x29da5dbc5310a6e 0xdc18d4bb98c16 0x38c0a2840d06fa) (w 0x2ef630786289777 0x2efe07c80fb1111 0x2f0611182250c89 0x2f0e17a82f107e9)) (q (w 0x1b2c5e2c76f0aa5 0x14c41028369178f 0x2f1e2988bc69793 0xa5a5e5c5d309fd) (w 0x12c27f42238446 0x8941108b50979b 0x2d460248bcc844b 0x13825e6c4af11f9))) (q (q (w 0xeac38d4bcf89a6 0xa342f2863a97a3 0x14dc299864297a7 0x2f5e1b684e097ab) (w 0x138a5ecc4d316a1 0x150431b4bdb89a2 0x12fc1c5864297bb 0x2f86549862697bf)) (q (w 0xbe25f1c3ab0695 0x9c0e94be5807a 0x6400a871897cf 0x5fc5f24be9801e) (w 0x2fae0c384e697cb 0x19125f6c77b0af9 0xf140504bef8c26 0x195c4a64bf1811e)))) (q (q (q (w 0x8fc12186ce97e7 0x3c00a874297eb 0xd32457c8af0032 0x191a503c4bf140e) (w 0x7525fbc6f5126e 0x2fe617589f593ea 0x1bfc1734bfb85a2 0x282650484c097fb)) (q (w 0x267a5fbcbf705cd 0xf6c1fa4bff924a 0x2d365a682ea9803 0x300e24484750f39) (w 0x249a602c61b0c79 0x1d8c0ea4927922e 0x302655a81d2980f 0x302e26981b309ca))) (q (q (w 0x7fa606c6190f39 0x186c2878509046e 0x18fc31d855f0bc2 0x102c1bc831a981f) (w 0x2c0698c118812 0x123c0b3809c9827 0x30561ae808f078a 0x18e24f7c9ef16b9)) (q (w 0x157c31c4c178c36 0x2bda60cc1ff142e 0xfd257bc18b0a9e 0x182c52e4c1b92c6) (w 0x307e007831a983b 0x3086204840b06f2 0x2952611c6eb0ed9 0x9ac5064a5588be))))))) (q (q (q (q (q (q (w 0xf6c5c94c258c26 0x309e4c586bc9727 0x2ebe4788019175d 0x2292614c7910e4d) (w 0x108c2044c2b895e 0x1ee43244c2d87c6 0x30c64b684ba985f 0x13fa619c4af111d)) (q (w 0x301e26981b3180e 0x1d6261ac65512f5 0x30d431d8541088e 0x150c2d54c378c2e) (w 0x30ee22b84ba9873 0x281a61ec45f0975 0x18243294c3f8772 0x115c2a187589883))) (q (q (w 0x6400a87229887 0x245c14c4c4591ca 0x2a5c1764c478dea 0xb4c4934a978a96) (w 0x142411b81c09893 0x259c1fe4c4b8a1e 0x136629e84d8989b 0x12ec627c96707ed)) (q (w 0x2e865d08c3498a3 0x190a629c43d0c41 0xb6c3294c558c16 0x96c12a861f03fe) (w 0x3166042814498af 0x316e2ae84831265 0x317612a808d0141 0x317e2c582dd0ca5)))) (q (q (q (w 0x171a630c08b0135 0x17ac1464c5798ae 0x196c3034c6396e2 0xeac25f4c658bde) (w 0xc142a684e098cf 0x31ae5e1886898d3 0x1ae636686b90375 0xd0a636c37b0635)) (q (w 0x1dd2637c2f305e2 0x26fc1fa47058e0a 0x6dc14b4c718ebe 0x6e414d4c7385a2) (w 0xe2c1c484fa98eb 0xd0a63bc4bf0717 0x1de42bf4c79863e 0x31f61b8879c98f7))) (q (q (w 0x142a63fc0f90e31 0x190428480b18162 0xd642464c818bde 0xee425f448d8922) (w 0x28c01780888923 0x57c5644c838142 0x32162eb87b09593 0x321e07780f30e2d)) (q (w 0x18da644c479081d 0x13a44054c8b8aae 0x323e3db8648991b 0x1cee2e585d10e75) (w 0x1d7c648c9bf07f5 0x1cec31584e10b9a 0x1cee1928b4e8c57 0x13d25a7c0510671))))) (q (q (q (q (w 0x3c03a4c938a82 0x1d61e683c7002a 0x105259ec04f1679 0x253c20a4c958b9a) (w 0xc945284c978976 0x182c50f87b09933 0x327622f8c9b920e 0x2a7a64fc3210e35)) (q (w 0xce2650c24f077a 0x32962108ca3873a 0x1922653c5f307d6 0x2a742604ca98ade) (w 0x173464b4cab8b52 0x292c3164cad94ba 0x32be04180a49497 0x23fa658c9950a01))) (q (q (w 0x6842774b219642 0xc1c397455b8ab6 0x26e60af89b88e5f 0x1076284841d0a15) (w 0x23fc2b78a3b191d 0x32ce4a38a7c991f 0x135c2774cb591fe 0x21341928690996f)) (q (w 0x18a42e584fe8d23 0x1cd439c89190ed2 0xc9422b83d911fe 0x145c26b84ec9973) (w 0x234116809a9977 0xf8c2104cbd8382 0x28de51b84ba997f 0x17c428b84d70839)))) (q (q (q (w 0xc841c783929983 0xe3e49b89110aea 0x18fa1c9c96109f5 0x2c443224cc388f2) (w 0x33164da83f89623 0x138a663c20d0135 0xf7c64b4cc989a6 0x246c3164ccb8896)) (q (w 0x246e22d854914b6 0x296e0bc817b052d 0x9fa666c4d70bd9 0x25941fa4ccf84ca) (w 0x2f0e22b8bc299a3 0x20d2669c2d31251 0x146c2938879173a 0xbcc1a183b71106))) (q (q (w 0x1da438882f705e2 0x335e2178b3299ab 0xb942cec59d0c89 0x1e4437b87b10f3e) (w 0xbdc17a82650bae 0x213a66cc2d30c16 0x57c25d4cdb854a 0x337e4d6827e99bb)) (q (w 0x2a42670c9110825 0x29c4548c2f105e6 0x339612a809a99c7 0xbd413287911485) (w 0x3c1774ce785ee 0x2cc413f42ef8032 0x33a6060827e9663 0x28d2675c5f90841)))))) (q (q (q (q (q (w 0x692676c2f705e2 0xbcc5ce4cef842e 0x13ac2064cf185ee 0x33ce243863c89d7) (w 0x9fa67ac7af0e79 0xa9c41a4cf78dbe 0x1b0e361876099f3 0xbdc17a86090f21)) (q (w 0x514017811099f7 0x2e9c38a402f81aa 0x33f630b8c5e974f 0x108267fc6df0ec1) (w 0x1b5413f4d01873a 0x120c6164d038f22 0xbd40608b309a0b 0x10ac3cb4b3185e2))) (q (q (w 0x10241bc840a9a0f 0x1b6c3ae84e49a13 0x343662382e69a17 0x107a687c24905d5) (w 0x181a642c60b190a 0x1912688c5f10a36 0x145c5774d1385a6 0x345e23b840e9a2b)) (q (w 0x346632e85ef0c0d 0x181a68dc5f31479 0x34762f984270cce 0x69268fc55709dd) (w 0x33b441a4d218aca 0xa941538875109e 0x9f2676c56d1982 0xb4c14c4d238dbe)))) (q (q (q (w 0x294a693c2651a4b 0x34ae3ab8d299222 0xbdc17882f3146a 0x92c38783429a5b) (w 0x15b42c18883076e 0x20d469688751982 0x10c44348871054e 0x1c3e17882f3085e)) (q (w 0x14a2697c28709dd 0x13a43034d31854e 0x13a64988c890bba 0x1db4699c6eb13cd) (w 0x6cc3684d358b9e 0x196c20f888e9a6f 0x198444584131402 0x9fa69cc2f505e6))) (q (q (w 0x338c3b54d3b816a 0x3644d34ce399e2 0x34fe1f184251a7b 0x9f26a0c2650bad) (w 0x61c67d8d438daa 0x9942ab84ef0c6e 0x351e0b684ce9a8b 0xbba6a4c3e70811)) (q (w 0x155c60b42ef802a 0xbbe43f82ee982f 0x2d40884d4b8942 0x353e10d856a9a9b) (w 0x4426a8c0e70221 0xfe26a9c0e700ba 0x125c1774d5599be 0x339e3058ce685df))))) (q (q (q (q (w 0xdd420385e30c6d 0x9945984d5786e2 0x21a43f082a5109e 0x2cc6223847708fe) (w 0x223c4458cd91105 0x351c32e86630cce 0x2cc659882a5109e 0x200c123824b0d71)) (q (w 0x21e2001c00310fa 0x356628d86b999e2 0x16a2598cb31110d 0x336a6adc24f0776) (w 0x339c4474cdb946a 0x2cc424b8d4a99cf 0x2cc41cb82ee9663 0x352e153888685df))) (q (q (w 0x1dac6aeca7118dd 0x15bc17b82f309f6 0xa3c14989269abf 0x18dc30b888f19f6) (w 0x32ec5da837506e6 0x270c0ea8cf110f2 0x1c3438586c7121a 0x18c12683470e2a)) (q (w 0xbc41798d4b106a 0xdd41b883a9110e 0xf243e183c71106 0x1be2126cb3105de) (w 0x132c126428f940a 0x93644384311662 0x1c441268a9110e1 0x934671887085df)))) (q (q (q (w 0x28d46ae875e8997 0x132c43c851710ea 0xbdc17882a5109e 0x132e1268871076e) (w 0x1c2c4e18ba51865 0x21c41db82f318de 0x21e42928875049a 0x1f0e26588350a3e)) (q (w 0x21e43e188ff10d9 0x1ce426588350a3e 0x1c2a177c2f505de 0xedc63784cb99c2) (w 0x93443882f505e6 0x249e12585a88f87 0xbbc3e18d1b10d9 0x1ce4388834285df))) (q (q (w 0xb440c489f88f87 0x9fc5e1815f059a 0x259417682e504fa 0x1c5438686ff0dbe) (w 0xa9c41a824b18de 0x200c152884f04ca 0x21c4002800110fa 0x270c27f4001849a)) (q (w 0x21c41db8000800b 0x1bac6174001849a 0x90400189e690fb 0x19145f785a90b9e) (w 0x29c43c68ced05a6 0x1c54375870b126e 0x21e4637870d121a 0x93443883b71abe))))))))) (q (q (q (q (q (q (q (q (w 0x44458655111e 0x254c324400185de 0xbbe32d8ce68007 0x99417b82f51909) (w 0x1d944868cda92a7 0x149c41a82f71ab2 0x4441852110ea 0x36461649f985e2)) (q (w 0x117c43487e11523 0x213c177844708ae 0x222c1268871054a 0xbbe00088830cc2) (w 0x220c1778d3910d9 0x27e430382ef8002 0x223c69b88788fc3 0xbcc3f085ef0be2))) (q (q (w 0x181a3f0c2a7106a 0xbbc3f0886d0be6 0x270c35c42ef93f2 0x2f0c44787270e1e) (w 0x21b4217886912a6 0xbbc12688710852 0x338235cc2a5109e 0x10a443682f505e6)) (q (w 0x17846a2470f85de 0x1c9c63584470c6e 0x1ae444585570e1e 0xa944278d2d10ea) (w 0x21b469c842f10d2 0xbbc00088830852 0x21e439c88fe8d73 0xbd435c851b19aa)))) (q (q (q (w 0x4441824d10e2 0x33e4177842910da 0xf2c04280a48003 0xbbe1618998849b) (w 0x1ae62e483990b81 0x13d2387c65719f9 0x16342e047e1830e 0x27e60af82e692a7)) (q (w 0xa6a598c0f50221 0x57c4f44bb581ce 0x600088869787 0x13b2617c1ab03a9) (w 0x179c619c4f119de 0x31be16582e498d7 0x185c2ab86570c6d 0x13842238bdc990b))) (q (q (w 0x335623c840697bb 0x2ca66dc2150349 0x6438e411f823e 0x227644e8015001e) (w 0x2a545bfc2db16fd 0x96c12a81ff0c3e 0x339e042813e99c7 0xa6c16680a91421)) (q (w 0x2832508c29718e6 0x1702676c2d30c16 0x18fc519858704a6 0x33c62fa850899df) (w 0x2d6419281c90691 0x160c2fa851099f3 0x33f6215860699f7 0x84c68dc03d0349))))) (q (q (q (q (w 0x1784696c4ef09da 0x19842ab89990c6e 0x7fc5198c049a73 0x2ec06186809a8b) (w 0x2a6e22b8a9a9a97 0x34e1f380d30d05 0x18dc10c82b103fd 0x3c62246838c76)) (q (w 0x12142398c4591ca 0x1e663cc827e9ab3 0x12e26aec0f31349 0x15942794d5f8676) (w 0x3ac5d681989ac3 0x1b3c366867f0d66 0x9f4103862c9ac7 0x27526b2c9191352))) (q (q (w 0x1d8c5c24d6785a6 0x208c192824b09fe 0x5e428b85211032 0xc943684d6982fa) (w 0x17bc2f8882f1032 0x10c440846d182f2 0x35b618384e49ad7 0x35be0bb817b04f9)) (q (w 0x115422486ef0c29 0x208c1db84b908ae 0x294c40c83210b06 0x1ccc417865311fe) (w 0x207440181e90da2 0x296c165817907b2 0x5e452241e98c12 0x44230ac60b02f6)))) (q (q (q (w 0x73c175805d02b6 0x1b9c48b8ac70dea 0x1fec12589e705a6 0x5dc0bd8179054e) (w 0x1ef403987fa8da3 0x1b423dec24f0496 0x19844118603016a 0x35ba30ac6151056)) (q (w 0x35ba368c7ff1376 0x1ffc3fd81cf13e2 0x5dc0bc82a5054e 0x196c411805d0f7a) (w 0x1b420e7c615105e 0x180c088815b054a 0x1ef615387fa8da3 0x208c0e786d10496))) (q (q (w 0x2d430a882f0cb6 0x185637a82e4839f 0x26a46b782a50ffd 0x5ec0bc829b0dc6) (w 0x2e120e7c1cf01ce 0x117c52e46d18496 0x5e419284fe9007 0x2ad45d8481d82fa)) (q (w 0x20541258543170a 0x26ee28f85170ff6 0x35b24f8c42f167d 0x2054522c17d02ee) (w 0x2cd659a840c956b 0x28a59fc54109c5 0x20626b8c3cd02ea 0x25d420a4d73903a)))))) (q (q (q (q (q (w 0x35d6699873c92eb 0x2b3a6bbc51b1ae5 0x209a6bcc5830bea 0x1b444114d7b854a) (w 0x2d865b084fc9afb 0x92c5c28a1b0b51 0x26ec4114a1b876e 0x1b9432249bb8a36)) (q (w 0x35fe1db85a8970b 0x13f26c0c37b0631 0x26ec6b94d839386 0x35ce22b89349377) (w 0x2ec26c2c3b90981 0x2b426c3c8150a86 0x362e2858d89873e 0x35ec3ff89a91add))) (q (q (w 0x2ec42a188229b1b 0x14962928527102a 0x35f45d8cd7718c9 0x209c153842f0ff6) (w 0x35ec3ff8733105e 0x1b8c3b286bf1012 0x20ba6bbc1791b1a 0x2b1c3684d7d8e66)) (q (w 0xa9c3fd8d6f0db6 0x7a26c7cd7b0ffe 0x73c488879112d6 0x35bc34586d50dba) (w 0x35ec3ff817d02f6 0x7a66bb845707b2 0x20ba345c5831901 0x2044218873318ca)))) (q (q (q (w 0x5e46c7882303d2 0x29120f4cd7b0ffe 0x205440c8b59138a 0x27160bc85210a36) (w 0x14946c38d690ff5 0x35dc4e28823121a 0x14943b289ba8a4b 0x1b8a0f4c82703d2)) (q (w 0x15a20f4c1e91b1a 0x74a292c3830436 0x10cc08849bb80ba 0x35de691876c948b) (w 0x1ffc0bb817b103a 0x15b450d481d9af6 0x20bc6bc86531046 0x5e452d87330596))) (q (q (w 0x9f250dcd7b0ffe 0x361e3718a5b9352 0x1ffc0bb817b1436 0x1b8c3994a1b9af6) (w 0x182430b85d7105e 0x1ffc0be817b02f2 0x286c6b54d8d9af6 0x207440c85f10c0e)) (q (w 0x20ac1ec8d8d104e 0x296c35f481d83d2 0x271441186d11437 0x5ec15387fb103a) (w 0x35ec3ff882702ee 0x5ec0e782808da3 0x73e6bd87ff02ee 0x73c36a89170e65))))) (q (q (q (q (w 0x20bc6bd87ff02f2 0x209c368881d8caa 0x1cca368c1e91056 0x18ea4e2c76d0dd6) (w 0x361c4f34a5b8902 0x5ec0bc85ef105e 0x28746bd87ff02ee 0x10326b5c6d11012)) (q (w 0x2d45414d8d8bc6 0x20ac40e8d6a9507 0x348a0f4cd6903d2 0x35ec3ff817702f6) (w 0x245c5d88d7c903b 0x9f44f986d51046 0xa9c3fd817b02f2 0x1db43688809085e))) (q (q (w 0x35ec3ff8177103a 0x1b440f488148da3 0x133a0f4c2a70ff6 0x18442eb46d1872e) (w 0x7a60f488268ff7 0x2f7c1c485cd0825 0x2ec61808cba903b 0x1a2a6b4c9ad07ed)) (q (w 0x10a4406468b8a36 0x148455a4d6b83d2 0x1b6c3ae8d6b0c0e 0x9f40f4880d0be6) (w 0x35ec3ff817702f6 0x182c3d58628956b 0x20bc36f84571ad7 0x196c0e7882b1022)))) (q (q (q (w 0x73e55a86610cce 0x1f645ae84471521 0x182c36f89fb0f56 0x20ac408882f1ade) (w 0x5ec33086670cb6 0x20340e7880902ee 0x1f666bd87ff03d2 0x74c272833d09fd)) (q (w 0x1b6c4e18ac70eba 0x5f40bb81790daa 0x146c40a881904fa 0x5ec3ec8a610a42) (w 0x20246bd87ff02ee 0x1ef40f4880d039e 0x5dc6c7882282ef 0x17241cc859882ef))) (q (q (w 0xf418c41798b82 0x5de0bb882682f7 0x13520bec2f70de1 0xe0c6a741cf85ee) (w 0xbde32b8d7883d3 0x355a20ec5f10839 0x17c466644d586e6 0x1df6238877c8de3)) (q (w 0x329a2cfc59f1791 0x185c5d047bd8022 0x1ffe32c888c8fb3 0x2e32404c0dd1101) (w 0x57c52a480d8a62 0x1d61e080749023 0x2a5a40ac3551829 0x14746774819848e))))))) (q (q (q (q (q (q (w 0x209e32a8c369047 0xf4e1ea835507a5 0xf5628685db0a21 0x1f62286c3e71825) (w 0x148469c45118caa 0xe3e1d6838e8fb3 0x283c6a58b8b07e9 0xd241d883ab00be)) (q (w 0x20ae0bb80c30686 0x20be224845506a5 0xbba440c4d31469 0x178c27542ef8902) (w 0x121c31d863f17a6 0x1032275c0e30586 0x2f4c31f85e31736 0x121c07182c31342))) (q (q (w 0x26861c18568911b 0x18fc52ac5250289 0x2ad61328d22952f 0x8941158c2703a1) (w 0x19fa112cb7d0366 0xa6c0148b510152 0x243448b828109ca 0x99435f86bd1352)) (q (w 0x6cc0c784d30002 0xcf42724b8b82ee 0x2e360e98ab50ec2 0x6cc27f86cf1716) (w 0x63c132822509a6 0x8960bb8b7d0a66 0x134c0d98b8d09fd 0x1a040e787909717)))) (q (q (q (w 0xc9c19280e90522 0x24dc2098415120e 0x290c0bb80011222 0xa461ec83070612) (w 0xf64148890307e9 0x240e0ca82808523 0xf641838a2907e9 0x157c12d85c89453)) (q (w 0xfdc4d682849487 0x5125c6c637088e 0x10725cdcb7102d2 0x1ca45ac4ba18b0a) (w 0x2f2667c84e48e53 0x1cb44e187110eba 0x134c1ec8a7d0e4e 0x30561bd863e9827))) (q (q (w 0x13bc613c37902f5 0xfe46a5882e986f 0xa02653c17714fa 0x29fc5874ccd9a16) (w 0x2c3e2e785d50c52 0x13ea517ca2f09f9 0x33e62698cef864a 0x18fa5f4c8cd17d1)) (q (w 0x2fa2160c55f0582 0x2fa2685c46d08fa 0x342c31b855d092a 0x1c82685c617093e) (w 0x105a69cc0f701e2 0x308c14d4d4f864a 0x9b414d4d5796b2 0x2a241fa4d6f81d2))))) (q (q (q (q (w 0x2a2648c896508c2 0x3126bcc2290b01 0x3160bb86730d36 0x10326bdc32114a5) (w 0x289c53b4d7d8636 0x144c29d8b169b1f 0x9946764b178bea 0x12e44a789089b23)) (q (w 0x3ac062494f88ae 0x120431e4d9381d2 0x88411485a89b2b 0x1b8648686e09b2f) (w 0xb4c1328c4705c9 0xa5c02480ec988f 0x184432140ed8532 0x366e37f82e49b33))) (q (q (w 0xf0c0074d9d8f56 0x179c2064d9f8792 0x12fc1b384ba9b43 0x17cc33086069b47) (w 0x2a1e0bb8a869b4b 0x2eaa58fc177163d 0x5dc3cd4bab82ee 0x6be0bb81ae8f37)) (q (w 0x1a339c1770ce5 0x5dc33b400782ee 0x283e0bb8a0e8cef 0x19e2340c1770d01) (w 0x5dc33f467982ee 0x1b3e0bb86ce8cff 0x1b321c8c1770721 0x5dc33e46cd82ee)))) (q (q (q (w 0x7ae0bb81ea8cfb 0x2ffa439c17710e5 0x5dc4cf4bff82ee 0x2fd60bb8bf4933f) (w 0x1e62508c1771421 0x5dc6a5479982ee 0x5de0bb8d629a97 0x358e21784251165)) (q (w 0x227a6d3c4291125 0x227a6d4c8a30cc2 0x3544444dab885e 0x1aec0dd4dad8196) (w 0x19fc3674daf8cfe 0x15f433c877a9b63 0x23fc209838d064e 0x369e6b18da69b67))) (q (q (w 0xd4a6dac18f13c1 0x19fc35a4db79a96 0xedc4c946b58332 0x17bc2f888e09b73) (w 0x3c00a87549b77 0xd4a6dec8bf0032 0x12c1c48dbf8d02 0x12e4014830d0152)) (q (w 0xfdc1fa84131212 0x1edc4b2873712d6 0x12e1ec87b10f66 0xbb41c4c2cd17e9) (w 0xc841a14dc185ce 0x57c61e4dc38756 0xb645c28a30987b 0x305216cc1b70af6)))))) (q (q (q (q (q (w 0x63c1404b8586f2 0x27442e78506982b 0x86c10c814493a3 0x9fc01386b48433) (w 0x352c0e7421b84fa 0xb1a35ac325064e 0x3126e2c1ed03ee 0xc0c6df4dc78152)) (q (w 0x2cb60d58b2c9b93 0x372e29c853f0c71 0x142a6e6c05115a1 0x63c0eb4dcf8a2a) (w 0x142c02c85089ba3 0xa4630582909ba7 0x36fa6eac1b31461 0x248a6ebc0e901d6))) (q (q (w 0x152c4cf4dd98c16 0x37762e98cee9bb7 0x28926efca390f19 0x63c35f8de19352) (w 0x1b0e36184e29bc7 0x304a6f2c96111fd 0x378c0e84de7860e 0x37ae50d81d69bd3)) (q (w 0x194a6f6c18f04ca 0x61c2774def8bea 0x13bc68d84ec9be3 0x14f429c81f31a37) (w 0x37d607484149be7 0x16fa3d7c0e70f5d 0x107445f8667079a 0x37de29e85390a76)))) (q (q (q (w 0x23a26fcccd30831 0x7cc130825f1bee 0x146c4744df783f2 0x7e40f982611bee) (w 0x147c0ec850a9bef 0x14f429d88e90be2 0x172c67741d99bee 0xb444cf4df79246)) (q (w 0x65e01381969bf7 0x35fa6fec2a711d1 0x242c47f4dff8ade 0xb92700c911126e) (w 0x24dc4be4e0392e6 0xb4c17286f51c0b 0x37a2704c60b1c0f 0x217a6f4c1b3031e))) (q (q (w 0x23346f48e0b854a 0x21140ec88d9047a 0x7641528df283b3 0xc1c4404dfd9bfa) (w 0x9f40c788cc9c1b 0x37f66fe88e89c1f 0xa5a590c3251641 0x1bac4e18bcb9796)) (q (w 0x98429081d89c23 0x77c6fe81f903e6 0x2d3c08841d99bfa 0x76447441df8842) (w 0x24444e18b2083b3 0x2c861c8878083f3 0x26a5a7c573133d 0x1f3c3f8810f0276))))) (q (q (q (q (w 0x55c527816102be 0x130c16588bf0292 0x7642f786530c0e 0x18dc2238dcb0a76) (w 0x22fa3e7c53f0a72 0x375424088d9083a 0xa94422885f058e 0x7f429d81f3054e)) (q (w 0x92c30a41f38a7a 0x7cc42281fd922e 0x1f3c47882d3054e 0x14fc4768dcb0c6e) (w 0x14ec0ec85c111ca 0x1b5c46641f38a72 0x1f3e422885f1be6 0x23940f982a7054a))) (q (q (w 0x14e429d81d90b82 0x92c6f488cc83b3 0xa944228df310be 0x236433088e5054e) (w 0x76433188bf083a 0x33ba0f9c53d0a76 0x196c47845399386 0x1f3c0d988e51b22)) (q (w 0xa9c152884510be 0x14f429d841d11b2 0x1f3e0f988ed03b2 0x9fc14c80a90435) (w 0x29dc0dc82651baa 0x1bac305873314de 0x1ec448c87b90dbe 0x382c3f8c2d31bb2)))) (q (q (q (w 0x197447885f111b2 0x1f3c45f866711ca 0x21fc0ec81f311da 0x142c0d5873290ff) (w 0x376229ec53d0a76 0x14f446c8dcb85a6 0x1e7c49b87ab0dd6 0x1974478860b14ee)) (q (w 0x239443f82a510be 0x23b43e788bf0cce 0x37ca0ecc1d903e6 0xa940ec88cd054e) (w 0x7ce13289e083b3 0x1d9c47f85d119dd 0x14f662a87b30e6e 0xfd23e7c3b70971))) (q (q (w 0x2654677487f87b2 0x13845578342917f 0x102c06c848e91db 0x30c41764aaf880e) (w 0x151c2a2899e9863 0x24a449787da98ab 0x29fc53e47db883e 0x2c32497c6251253)) (q (w 0x1d9c6774a039406 0x2c3450187b30ba2 0x3752501c3250ade 0x29fe0c782651b0e) (w 0x236446682a510be 0x149c28d8521108a 0x23c432982cb11ca 0x14fc0ec86010bfa)))))))) (q (q (q (q (q (q (q (w 0x63c13e4de98a76 0x236428b8e0e9be7 0x1bdc48b89a91baa 0x9946fec2e50dea) (w 0xa94422885f0496 0x194c1658de9054e 0x180429d853f11e2 0x29da29dc1d90bfa)) (q (w 0x25fc172453f9b3a 0xce2478cdd90bfb 0x63c6c34d9d80a6 0x148446c88cd1baa) (w 0xb4c15388450a36 0x217c13281d90a76 0x92c6fe48cd854a 0xb4c13288cd11ca))) (q (q (w 0xa9c152884510be 0xfe20ecc1d90a76 0x99c13e453b860e 0x217e1358296908b) (w 0x3002466c5790c85 0x36c246cc307089e 0x1dba472c0270152 0x6bc27f4c018cfa)) (q (w 0x62c12181d69bb3 0x37f616582e69bd3 0x382e0c8830f09c9 0xec41828bd70981) (w 0x2fbe1678bee9c1f 0x384e36681b10cf1 0xb9270ac24b0b55 0xf8433c4e178496)))) (q (q (q (w 0x386e30786269c33 0x130270ec24705c9 0x7ac35b4e1f88aa 0xb3c36741eb8376) (w 0xf645444e2185aa 0xa140c4879a9c47 0x389e019840e9c4b 0x2b7a0ecc1d911d1)) (q (w 0x19c6ae48e981c2 0x38a60d5829c95bf 0x13f2715c0370289 0x57c26044fd8b96) (w 0x38be0d981f89c5b 0x28c2718c0eb0cf1 0x1a82719c2e5038e 0x2ad2003c0ed000e))) (q (q (w 0xc1c4b146a1831e 0x584687496394fa 0x33a42ea8a489a1f 0x38de36f89651c6b) (w 0x1b3a71cc0c30cf1 0x38f63778e3b8316 0xfd271fc0eb0d01 0x11a25ebc30d17ae)) (q (w 0x11a2376c6ed0e7e 0xf6429d435186a2 0x1cfe2a7862688d3 0xbba026c04d03a5) (w 0x168447142ef8cca 0x390e18183529c83 0x391629885370c4d 0x2b3a723c1930509))))) (q (q (q (q (w 0x39262fa859105ba 0x392e18483211b7d 0x18fc5e9854117d5 0x11442318dbe97d7) (w 0x845f34e4d817e 0x8401381d697cf 0x39460c482849c9f 0xd4a729c33d03a9)) (q (w 0x1924323838d0c22 0x1ad430887909cab 0xf6418383031c96 0x15dc3244e578176) (w 0x9940c489209cb3 0x22c02d4921831e 0x160c26b8cf09cb7 0x128c46a4cf18a2a))) (q (q (w 0x1184227871a9cbb 0xd461a783509cbf 0xfd231ac63509e5 0xaac3c84e439c86) (w 0xa5417242ab852e 0x219464288609cc3 0x392a731c86710b2 0x2eba725c303064e)) (q (w 0x11c0264e658c32 0x12402181d2809b 0x336a026c04d082e 0x1740ea4cdb806a) (w 0x135c2c18dce9ccf 0x17c1a44dcf8bea 0x6cc2804e69864e 0x393605c8e4c9cd7)))) (q (q (q (w 0x2e42736c51509d9 0x158c0d24b9181d2 0x39c609482e69cdf 0x7fa736c4d71cd9) (w 0x76451141ff83b2 0x28ce0ec8a329447 0x284a54ac1d91529 0x76450b4a1383b2)) (q (w 0x3e0ec800e942f 0x6200ac1d90029 0x764607401983b2 0x30660ec8c18981f) (w 0x307a610c1d91841 0x76403a4c1f83b2 0x315e0ec8c5680eb 0x208a341c1d90d05))) (q (q (w 0x764671482383b2 0x35160ec8d4499c7 0x1e420ecc1d91b3d 0x9ac1554d9f84d6) (w 0x174c11582968557 0x6cc73584ff0afe 0x39d6077871e9ce7 0x7426cfc60f1b3d)) (q (w 0x392a73bc187047a 0x3c3b84e798002 0x39f616886ce9cf7 0x15a273fc96514f9) (w 0x2fcc31e83830432 0x3a0630b82c3028a 0x38ea741c0190e3d 0x543a94e3b8cfe)))))) (q (q (q (q (q (w 0x3a02742c00f0032 0x39ea743c0d702ca 0x86a73dc019002a 0x6438b4e899aca) (w 0xb740ff4e8b801e 0x3a3e03f803e9d1b 0x3a0a748c5cf04f9 0xb92741c00f002a)) (q (w 0x3a4e13e821b0406 0x16aa748ce910c51 0xc9c20b4e9585c2 0x134c2724e9781d6) (w 0x3a6e16e8a329d33 0x1fa274ec24f00c9 0x1eea74fc16502da 0x18fa750c16502d6))) (q (q (w 0x28cc4a64ea39466 0x3a9e0b287dc9d4b 0x26a754c54309cd 0x19647524eab811a) (w 0x94c12c81fe9d4b 0x20c08d81fe84a7 0x96651981450282 0x2612756c6b10331)) (q (w 0x5400d4eaf811a 0x29e200dc00f0032 0x12c46de4a7982c2 0x64c13e4eb18952) (w 0x3ad62b68d5a9d67 0x3a2a75bcd5b02c5 0x11643fc4e8b802a 0x3aee1878dbe9d73)))) (q (q (q (w 0x390a113c2270375 0x2fc05c8e4d0d02 0x6ee11481ba9c87 0xbc46e4c3091b91) (w 0x3afe2bb86449d7b 0xb92760c1cf0ff5 0x19e472f4bc19782 0xfe41fa80bb0186)) (q (w 0x3b1658f86489d87 0x1922763c4491c95 0x3b020ddca310376 0xc241838dc90d02) (w 0x353c4b08b589d83 0x362e6c5850e92c3 0x2c6c2854ec98a3e 0x2a7654e85a89d97))) (q (q (w 0xf645648459189d 0x3b3632a894c989f 0x2c6252dc66314b5 0x2b32767c8590e52) (w 0x3cc4444acd92ca 0x142a769c0ef1da3 0x11bc3ce4ed58b0e 0xf0c1e4879c9daf)) (q (w 0x7fc30f8b7e9db3 0x36160b08d8496ff 0x1e7276dc3cd099d 0x2b3453e4edd8942) (w 0x3b7e254879c959b 0x25944868bd71ca9 0x2fc3a385cb0d02 0x2e3c0258a510c8e))))) (q (q (q (q (w 0xf641698c4f1592 0x2422025c15f08b2 0x19946454ac999a6 0x1d3e2b7874e97af) (w 0x3b862ab852309dd 0x18a2771c56303fd 0x2a4c4f549299252 0xa4622b82909527)) (q (w 0x2a4a5bfca9516fd 0x1cb44df875d0f52 0x364a549ca7d0a86 0x57c5664ee5804e) (w 0x3ba607787189dcf 0x13c4277837b0ad5 0x3b9e22c8ee69dd7 0x202c31b83751a8d))) (q (q (w 0x3bbe37f878e9ddb 0x134c1928d2b09c9 0x15a461a4d2b860e 0x31c427245698a22) (w 0x3bc64b38a7c98e3 0x29f4779c9670f9d 0x25a64b487ce9deb 0x3bde1db854311d9)) (q (w 0x33e41a1856d1501 0x1dd42a94a81864a 0xec6c04ef98cfe 0xa7a01dc4f109de) (w 0x325a6c0c32d0372 0x2e40af804b01d6 0x376a05cc3d908b2 0x3bc3b84ddb8a92)))) (q (q (q (w 0x11bc23f80189df7 0x26d64da83f488df 0x370a77eceef05d5 0xfd277fc38f0e16) (w 0x7144ac4bdd97ba 0x2a4e1838a929e03 0xf6453e89471d2d 0x172c3d48624928f)) (q (w 0xc341fa89b5137e 0xf5446e4f038a9a 0x38ae71583189e0b 0x2c8e74b83271645) (w 0x2c12783c3191425 0x1ce451d87690f6e 0x2c1619585790826 0x134c54085411369))) (q (q (w 0x1c4439389c3060e 0x2a061ec8a7d0e5a 0xea63cc3a918f1 0xc9446e84d70a32) (w 0x3b5e23f8ed69e13 0xa6276fc4b11dbd 0x1ce437587691bba 0x28ca785cd4f0e7a)) (q (w 0x11f473d4f0d8e1e 0x9e42724f0f88da 0x259448685d707f2 0x352c0ca89b284f3) (w 0x118472f83530cf2 0x280452945d7889e 0x3c461908a01883e 0x175e07480eb0bae))))))) (q (q (q (q (q (q (w 0x175a789cac911f5 0x2f022ebc30707b2 0x391c0ca879905aa 0x1ec439886df050a) (w 0x2f061fc89cd0dee 0xf5273ac0f31ce9 0xc945d24f158ada 0x3a264d48e889e2f)) (q (w 0x9fc36a89111211 0x2ef416881769e33 0x24646b2829904fa 0x1cf439a86eb0dbe) (w 0x128c47d4f1b84ca 0x1bfc36f8e929e3b 0x2d742278dc89d27 0x3a4c39887ab1d86))) (q (q (w 0x2b2407580e91e22 0x3b0e13283d905a6 0xd0c78fcd290e15 0xfcc1a983ad0642) (w 0x1c82790cf011a96 0xd4a791c0f301de 0x18346a5870d1b86 0xc1c49489471536)) (q (w 0x251e1ec84571e06 0x5841dc83251411 0x1cc6e787d311ba 0x594088805d03b6) (w 0x230c20883ef0866 0x175e2eb89289e07 0x3312650c1611941 0x3046274cc5860e)))) (q (q (q (w 0x32d61ec8cb49e4b 0xc9c59180451595 0x370c48989089e4f 0x37ea489cd4b105e) (w 0x1c4414c8dc3059a 0x1cc439681930dd6 0x112448983f91366 0x9941838f2708aa)) (q (w 0x26b4674491387b2 0x29261328a49135b 0xf64183895511fd 0x37ee74987b892ab) (w 0x3ac74487470971 0x2ec13281c5129e 0xedc78084570cf6 0x3ac749873c929f))) (q (q (w 0xb4c6fc8a5301d2 0xc947808265038a 0x300660085509bf3 0x19361db864d11fd) (w 0xc9447f85cb0725 0x3b0a1c9c56f1406 0x2b2430583d90bae 0x3c0447c8887038a)) (q (w 0x26b64d68b628baf 0x175c78e4b6384ca 0x3c6c48445d79186 0x7433d80bb128e) (w 0x3c0444380e71da6 0xa4447d4e8988ae 0x251c78188d09d87 0x292433d87f5016a))))) (q (q (q (q (w 0x12d4780888707b2 0x253a4a3ce8908ae 0x3b0c4a388f31526 0x251e22b888707b2) (w 0x24e65ae8939083d 0x175e47c89470bad 0x251e1fb89670971 0x175a4a7c3c7099d)) (q (w 0xc1c6aa45d7854e 0x3a26268868a92cf 0x2a4a761c11d027d 0x17c47644a9388ae) (w 0xcb41958dbe9d93 0x3c0e18f8f148657 0x3c6e5518327194d 0x3adc1754f279b86))) (q (q (w 0xc1c1ec8d549d6f 0x58461f4f2984ca 0x2ade55b8b729e57 0x3552796c0230691) (w 0x18445014f2f84ca 0x3ac0748f2f1b92 0xf642b78b051e16 0x1adc0dd4f0b85a6)) (q (w 0x19dc48b89371e63 0x26cc14083090daa 0xd2a799c2d304ca 0x245c30a4045808a) (w 0xba60b082e88c2b 0x3cd616980e71121 0x3ada347c68f05c9 0x1bfc3c482410aee)))) (q (q (q (w 0x28343dc87b51b5e 0x19e435782d312fa 0x1b8c3d881ba9d6f 0x2d426481109e6f) (w 0x3cd40b68f011e52 0x230c2eb865911f6 0x373478a88dc8993 0xeec250873b1326)) (q (w 0x1cc0ed87d3049e 0x1044264805d03c2 0x23ec169866511e6 0x76e2eb88c30cb2) (w 0x36bc3da87891b2d 0x1adc16987330376 0x3a742d541bb8cee 0x1b9c3888789069a))) (q (q (w 0xfd41b683670376 0x25941328ec106a6 0x30c33986931a96 0xc8451f81ba8993) (w 0x7141ec84c9075a 0xb4c44880e901d6 0x184479b8f010186 0x30c33b8eb70d6e)) (q (w 0x3ac7808265038a 0xb4c647889101d2 0x18cc71541bb87b2 0xec2778a2d09e2) (w 0x14640dd8f33030e 0x3a464788dd09ae 0x48c240889101d6 0x221c78083d907de)))))) (q (q (q (q (q (w 0x714169866511e6 0x230c32c88fb02da 0xee2eb81db11a2 0x3a5c6e4845107ed) (w 0x24441c789bf1722 0x355436a86dd122e 0xec3fa80c119d2 0x199447d88f305a6)) (q (w 0x175c1ec88c30cb2 0xee7808265110e 0x1740398f2b0fa5 0x24dc33b8f3083b7) (w 0x1cc439381950dd6 0x2d44aa83f91366 0x71418381db0222 0x29243fa8165110e))) (q (q (w 0x3ac07382d307b2 0x26ca264cac901d2 0x61c0ee83011a9a 0x237426b8ee109da) (w 0x23446fc85570a46 0x2b2433780e70992 0x10cc44385d70c82 0x10440b283ef096a)) (q (w 0x3c0401d8a490fea 0x32cc48444c987b2 0x76c08880e71226 0x1fd40b28887016a) (w 0xc1c1ec8f011492 0x9941ec83071aaa 0x1c4402246939e02 0x3a5c19387391596)))) (q (q (q (w 0x11542248f20808b 0x11448887450972 0xedc13283d91212 0x324c65040459e02) (w 0x76c3e9830107e6 0x4440f081dd00e6 0x221c05a804501ce 0x3c0452487f502ca)) (q (w 0x3c62022c8d107b2 0x3c2452941dd84ca 0x1c9c0c381111222 0xf641fc89b303b6) (w 0xfbc20884b50866 0x294c76383f68d6f 0x1b5436e8911137e 0x39c07486b704fe))) (q (q (w 0x1a4c468804503ba 0x132447d865711e6 0x292421987f502ca 0xf641f7803b096a) (w 0x99420888870bae 0xc3475d403b9e02 0xc363fd87b0808b 0x132612b825103fd)) (q (w 0xfd452984551ca9 0x1bac4b28a3b0f72 0x1a4e1ec86e30dd2 0xba235bccf51211) (w 0x1cee1de816112de 0x9a402285cf1781 0x244e1278c46808b 0x2b2a4aac26512cd))))) (q (q (q (q (w 0x36c2196c1b9065a 0x144a4b3c2cd05a2 0x128c7894a2d95a2 0x3040dd4bc19186) (w 0x1fec39a41bb9e02 0xc945828a5306a6 0x157441188dd09a6 0x128424b879d06c6)) (q (w 0x3ac6a581bb11e6 0xf6447d826505a6 0x120401d8829110e 0x2f0406087f50bae) (w 0x230c2518f011186 0x208e7948f008ff7 0x128c46147fb8ff6 0x311e6a5882e9783))) (q (q (w 0x3b7c5198489152d 0x23746f782f70b22 0x2ec061867f065a 0x20a444383d9016a) (w 0x1b3c13f82650c2e 0xb4436f81651d66 0x1fd439e82cb059a 0x99452489090d6e)) (q (w 0x175c78083d91e26 0x323e3fd84db0076 0x10cc18381db0221 0x39f20edc4b507de) (w 0x39c0ed4c93859a 0x1fd40b28411016a 0x323c4118f010182 0x120475241db8ff6)))) (q (q (q (w 0x2f5c1e38c0c8ff7 0xb4c78e48238942 0x94a606c2650d6e 0x208c5eb85c90c36) (w 0x208e41485230aae 0x35520ddc8870375 0x14640c384f10602 0x3c2c46e8f3309ae)) (q (w 0x221c0e283d90a33 0x2f5e780826511a2 0x208c47981bb0a31 0x99444381c507b2) (w 0x230c60680e901d6 0xec78081db11a2 0x35a467441bb8bae 0x111c24087f50182))) (q (q (w 0x14640dd8f1c8a33 0x175c78083d904ca 0x37ec4be41bb9186 0xb4c1328c8b0c12) (w 0xfbc05a8a448a33 0x59425a88238822 0x39c1ec8a490fea 0x23cc39d87d300e6)) (q (w 0x2b2407580e90a32 0x221c01d81db11a2 0x3c040dd81c50bae 0x14644798bd705a6) (w 0xec44385d7038a 0x3a407581db11a2 0x254a28ccf011592 0x254e15e8a3304a6)))))))))) (q (q (q (q (q (q (w 0x254c60b82530d71 0x208a129c5230aae 0x12d456480e702ca 0x23cc39d87d300e6) (w 0xec0ed88d104a6 0x11d43ce82d31052 0x1fd42eb85190912 0x6ec78083d91492)) (q (w 0xfdc749873084a7 0x3a428c844704a6 0x71456482d301d6 0x3c0413281db110e) (w 0x158476f425387b2 0x3b7a28cc6170c6e 0x23ec28c86b98912 0xf6452487f504a6))) (q (q (w 0x234401d85d71e02 0xa9c01dc1bb03b6 0x1cf43758d268377 0x2c6c66041db9212) (w 0x370c41784b884a7 0x8c38887470d02 0x26cc55b872d12ca 0x3a407583d907f2)) (q (w 0x1bb20eec3b703ba 0xd0c28cc3f50766 0x3c6a2ebc7270e16 0x1cd439c89650e22) (w 0x73a376c30707b2 0x340c18483070d02 0x18245ee48239aaa 0x9e64b2890d04f2)))) (q (q (q (w 0x1fe24a9ca330c75 0x1cd452949b38182 0x2916269830704f2 0x9e25ebc32507b2) (w 0x2afa13cc4d3060e 0x2418c4abf830e 0x323e4e18b8a981b 0x1052490c18d1241)) (q (w 0x3ac1964a6d94da 0x63c18389b0865b 0x244472584129967 0x355441186d50c22) (w 0x272267ac3d904fe 0xfd47608dc90f62 0x26bc1fb4d03905e 0x35a61328cde935f))) (q (q (w 0x2b2a360c6c103ad 0x2b2a6d8c1b1064e 0x142c28481ab063e 0x8ec4fb8b129bf3) (w 0x37ee2cb82370472 0x1f3a715cef10971 0x352c4b2882f0e8e 0x1bb42098327194e)) (q (w 0xc1c1ec83b71dfe 0x2d0e0318b429c97 0xfda73ec3b9168d 0x232274ec3d91de6) (w 0x13ea752c51b0a42 0x1b1c64744fb8ba6 0x63c27187610eae 0x245c1554c8f89a6))))) (q (q (q (q (w 0x185c1d186528557 0x3b1e1ec8ef49d77 0x243438887691791 0x104c26987350e72) (w 0xf644198859150a 0xe4c4304bc9864a 0x2a146094ee190b6 0x37947354ef190b2)) (q (w 0xc9430b86530ada 0x37ee1d18dfa9bcb 0x26da779cd891895 0x32ce6598ef58ba6) (w 0x74c18f81ab1625 0x1b6c4888ac70826 0xc1c6594f098daa 0x2dc45544cb3831e))) (q (q (w 0x18c45d883f49553 0x186431d4bb1888e 0x3c5678f83489e27 0x1fd26d8c0eb1b61) (w 0x39bc2784f1988b2 0x1542874e6f89da 0x2b1c3b48b8a80ab 0x2faa78dc18f0dce)) (q (w 0x25944868a7d088e 0x11d431d4f1f860e 0x16141b081fe9e43 0x186430d841d0b0e) (w 0x3ca62ae855f0bc2 0x3cae2c18585175d 0x7fa798c55f03fd 0xbdc724855f05b6)))) (q (q (q (w 0x3ca431d4f33986a 0x170279bc4470c7e 0x2c2a79cc55f041a 0xc7c6704b0b84aa) (w 0x3cf61698a7e9e77 0x3cfe45d8a5b0fd9 0x15047a0c75d1991 0x63c1428b8d0db6)) (q (w 0x90c56381d0971b 0xcb413e8a110db6 0x9940d98f1b0186 0x31942ec88ef171a) (w 0x433083d90c0e 0x25fc5604b8d831e 0x3d0e16989ed05ce 0x148426b8c371975))) (q (q (w 0x176c6968b36986f 0x148433085570bb2 0x35bc16681769a5b 0x6343758dd518e6) (w 0xfdc4d787310312 0x26be0d9826507b2 0x185c4bd8c5f1465 0x240d24f458aae)) (q (w 0x346c10584ee9e8f 0x186423a863c9e93 0x9a41338dd89e97 0x3d3613f8dd98ba6) (w 0x1d7c38689bf1055 0x21ec7068279064a 0xf6446a88e111de 0x379c3f54f4f8002)))))) (q (q (w 0xb3c58f4f518fda 0x33ba7a9c6470c86 0x3d4c2e58613163e 0x1b7c3b487b71ca2) (w 0x1ce451d84550892 0xc9447f872b0e7a 0xf6465988751d4a 0x1cbe0c7872e99df)) (q (w 0x3ccc22389af1191 0x1fac62f8a330c76 0x235430b85ef1492 0xf6465988cb102e) (w 0x4d7c0010cc2 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,67),(1,4685968444012920029216),(2,1860043277530087462),(3,767548818697306953360269688836),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,981897982155915292),(22,130868728892618215167950853),(23,66498889919009148548333701),(29,1116985623434682453),(34,1416241616613598121519510662701530259516456966),(37,21103644618596734156301656857315000326),(38,103374078441400680801665031),(42,74357498236005667501695111),(58,8892344073304956797065),(85,1270064574820999191),(88,616568497283720817802066059390),(92,2576128493481046649939167096840213),(98,19949194611137382822494212),(105,959366236768223379),(118,11438233373679492153362),(138,1139540462862303411),(143,66196437058138960729112723),(187,3456759802112935745219127364654724322785640452),(188,633902075796053850299794063534),(189,116561924366501),(190,218259904036963),(203,10773132750418941878293),(204,10773348923201055662084),(210,810742502202318980),(211,1026915284316102788),(212,1026919682362613892),(215,2150190453584585897409895756611588),(221,92915846799445),(224,95668787273862),(225,126455515512999),(231,224307217989731),(236,1013429776952729733),(237,572004987136548886),(238,2292174757820628500491257109717012),(239,4990042280206309504228330138943636),(244,138554573168781),(245,262474118076930293647676858374),(249,34088417525792),(252,227056064061478),(254,170981641928745),(255,102266259734690),(260,15680218877804174147596),(268,8744747577974843482260),(269,6247229765881803170348101124898822),(273,1396143375564267558),(274,108202661339683947062591529),(275,10847144917140509089798),(294,72845344589573134576918664),(297,628948804444721803116825395297),(300,626464157218677832465591206033),(314,102266662445202),(316,1032519373350978913122745204789),(317,169328347742228),(321,128150748948012475185659933),(327,2695489),(328,572025878663061589),(335,31133049957879183223078934),(341,1860040527677186086),(342,155039394127890),(343,15975429841075831193626),(346,1135011022027194523),(347,9224227824150620029085),(352,9445872508950931742893),(356,5111711970865893116038532394287244),(364,572024229797994543),(369,169878707634208),(372,1441214009675595793),(375,9335137994716411764893),(379,1148557009375518910),(380,887298196832829572),(381,896305396087570564),(382,950348591616016516),(383,124804368744580),(390,14130777971496369930290),(392,11953940565911115702276),(396,116561924366468),(397,125358017388676),(398,125358554259588),(405,2150190460839210870385628521054212),(406,463918595878305799),(407,12027736550504854511622),(411,2924855),(412,126457663250566),(424,12839492374438441771036),(425,15053020595190753755202),(427,923326993851793540),(429,932334193106534532),(431,986377388634980484),(432,119860593524899),(452,1819512527802212393),(453,1612345298024800335),(455,1860056472676393039),(456,1842030525603495980),(457,572019281995948114),(489,131956429430928),(490,1071984270166769830),(502,981902380739747986),(526,9187550532977523703905),(527,25636626557),(540,3449173),(546,1144037465017401499),(564,1531279404482338836),(567,1013431426018943123),(582,1135030266232471708),(584,193520556310545),(612,837766848812695697),(613,180875501912134),(618,9445872495206566863053),(620,15436906723),(628,42540427931310390674857142852433633428),(629,9445872502353392214173),(637,1612349146650951731),(638,1612356293946564646),(642,972895731307806868),(643,562996686222671901),(646,1026939476591943827),(648,1148557009912176828),(652,31058292593309239977005590380846243190641512693788),(658,131957302001805),(668,1860047126156558423),(669,1531279404348096532),(670,572025879535607895),(671,4612235519711112577072),(680,13429734148748914294828),(681,13429788193594314162220),(682,13429788191944442740780),(685,8892375604550803300525),(692,77078356174462170833584300),(693,1135039063399170220),(702,13503521126143398363182),(703,13503584177088541343790),(704,13503584176538181550126),(714,1080995317645164718),(715,1144046262788145326),(716,1144045712428351662),(718,945901042652929931547968520241),(719,37480722203630075017445425),(747,37635049961298303108922172128069503263896280514588),(766,25703202864),(778,20871364656),(783,1148555905367113890),(784,1144052860663316666),(789,940872212773703600151911235604),(794,76473007717346079250292900),(806,4169428084752466501714),(825,1751936540138848260),(826,27917680672),(827,1769950938648330244),(828,1787965337157812228),(829,563000536660877332),(830,1751958533056086060),(831,1823994134176776196),(832,1842008532686258180),(833,77380587633858430155210914),(834,1878069770264682516),(835,3579082725450534387744),(836,463918595072925718),(837,1148554810352263394),(838,15237560078127449128986),(839,508966136889983024),(840,628924319453546936595252944936),(841,67796935928886255279362595367997161534),(843,3350793),(844,3318029),(846,3252501),(847,3186967),(848,238051045842985),(849,3318043),(850,3350811),(851,3416349),(852,227796987340456418969676578828),(853,3514653),(854,3547421),(857,3252517),(858,247617931981227830882779701269),(859,391859900986572822),(860,1148557009845199005),(864,1589797059492610056),(865,32644723813277031559643172),(867,3547433),(868,15385134030717125541914),(869,14352044320389790793794),(870,1783483730447679532),(871,1819512527466643500),(872,9445746396616225054880),(873,14499618272979467206722),(875,563012082606710825),(876,187472571678790),(879,3547445),(880,126041880375618785197236244),(882,3137847),(885,3547447),(886,56992800504789462724704455184754425909),(887,14942340130748496445506),(888,9224493560170953719986),(889,80273342496875),(895,3547457),(896,3219821),(897,3252549),(898,2990405),(903,1148557009711145135),(904,3481929),(905,3800470670435120627720),(907,756685010740740136),(908,1026900988382969956),(909,14610298737421724516418),(910,954843394345042004),(911,1134987379439861884),(912,1143994578694602878),(913,1080944183911415920),(916,1535784104560877606),(917,414379000178720788),(919,32644723786275777512120361),(921,170432825565222),(923,3449175),(925,62128917037073),(927,1711436586065633325),(929,963850593599782998),(934,436899746758918176),(935,13208440781556264263750),(937,1035908187637710950),(938,1008886589873487968),(940,15385071001765033975876),(941,3449189),(942,3481957),(945,2941225),(947,3449191),(948,3481959),(952,810728206269186100),(958,9445872508950864920789),(964,3481969),(965,940903648830014760769889140861),(968,1860053722890649650),(969,13134568224770857803817),(970,1878056574514536489),(971,9335065929974743187604),(972,6247244621162274576897000062631940),(973,6247244621162274576897001472032774),(974,136354073264332),(976,3579060207452397240342),(977,4612068853535994019869),(982,3137905),(983,238054401359922),(990,9187514495383337353363),(993,188571613446212),(999,193521630584924),(1004,76473745654667421699965096),(1005,572025877991768086),(1008,1062977070777794597),(1009,77380144857964065217847501),(1016,4686036006804967145525),(1021,9408979012004332454045),(1023,631425893449098665299034153170),(1025,563017030140428317),(1027,9445872513899875238061),(1028,66498890031610684440100996),(1029,77380587633869427754893516),(1030,307042076661112988414421516332),(1032,563017030140674077),(1034,623994625845600194305648066696),(1036,563012082002665504),(1038,7748752081750438496603893685411872),(1040,633901773527709959895014596805),(1041,20272795951974131625191982918883491846),(1043,1032519071120181582840877195332),(1045,462838519510479095907933468170666729873429),(1047,123314344747336099095494722),(1051,633901773527669425848832401556),(1058,169328750534692),(1064,959359089606967336),(1071,170428463538214),(1077,1657393389933207569),(1079,1035926876180766772),(1081,14648255073431129866244),(1083,8855473082259450224692),(1085,1144039658134085701),(1086,170982581846078),(1087,1531274456680013892),(1088,13134545706772720951337),(1090,42540427933789595742189732397735125202),(1092,136349240836228),(1094,9445872501803636400285),(1096,572004987136622614),(1102,981901280825409620),(1111,981902380337037398),(1119,1661888742552256599),(1126,1720444884832018511),(1132,1531292599561445461),(1138,2150098843603384418180325745795078),(1140,8449599696438547423365),(1142,3984951637365066612804),(1144,4686036006804967112752),(1151,188023401275474),(1152,1540287703248683087),(1153,11363649242107861958661),(1154,76473745654672370307825840),(1155,210015244755006),(1156,188022327517206),(1157,210015244410942),(1158,3416421),(1159,1607847196761096240),(1160,3383639),(1161,572019278639972369),(1162,56630687637526),(1163,3383607),(1164,3416445),(1165,563012082338471968),(1166,4612235516962065317968),(1167,1396149972701143081),(1168,51510160965148391581751650419803832326),(1169,14093884496544566927422),(1170,25636626491),(1171,1657386792661942313),(1172,4612235513113439019090),(1173,136348636864561),(1174,123708749807668),(1175,37783433354955438108090450),(1176,77380587570808037050065044),(1177,1153061709319864540),(1178,1531274456680013844),(1179,3383679),(1180,8523849820),(1181,6936791011218812985484),(1182,116558367064148),(1183,3121521),(1184,1148557009912430812),(1185,8707854093673433104436),(1186,990910679573217461),(1187,3579082728200118861844),(1188,3121473),(1189,21103766337815877488550785764095967295),(1190,1153061709319733436),(1191,77380144799410672119685280),(1192,3137889),(1193,77380587633858429014261917),(1194,454910297111961620),(1195,12148080680),(1196,426024),(1197,1013428673481703560),(1198,9408979025203304399064),(1199,169882936098908),(1200,3800484190580791099414),(1201,13135613059886018633764),(1202,3416405),(1203,32038969473756369778688004),(1204,4169401060405587624006),(1205,3514721),(1206,2892097),(1207,176478126473248),(1208,436893148481191968),(1209,2629941),(1210,14094852773213029195798),(1211,1603336997244919844),(1212,12080021544),(1213,1153061709319864508),(1214,25636626554),(1215,3137857),(1216,1148557008301686972),(1217,2629943),(1218,855770251199168654),(1219,10469310492),(1220,81919253839900),(1221,227053312294950),(1222,1139548157295566941),(1223,136905774579798),(1224,756686656652083240),(1225,4685981961958627721264),(1226,3023207),(1227,136349441753140),(1228,9445872508951536042172),(1229,1153060608666992819),(1230,1144013821154672724),(1231,262470492037476332793191841836),(1232,1080994217999040653),(1233,175934678630432),(1234,972863841242349704),(1235,9335025395928627650708),(1236,3416373),(1237,9445872508949925167261),(1238,4612068869479248314397),(1239,344407132433983783754188317363361255071764),(1240,25692699239112873404039188),(1241,9371648620261259255829),(1242,32644723813301223768604740),(1243,30528992889958886600376340),(1244,3579060210201847570461),(1245,1333140808999944228),(1246,29319845709414273399390228),(1247,3514709),(1248,8302007697010540576904),(1249,3383655),(1250,197370860445734),(1251,139654687866920),(1252,210015244476478),(1253,1153060609606516829),(1254,1878047778421514260),(1255,9445746394416664543325),(1256,562997787881807901),(1257,1531305793096949842),(1258,14094852773211485487126),(1259,10134519894),(1260,34088417542176),(1261,3121509),(1262,4169419053360532946964),(1263,210564866326636),(1264,279252317310844960),(1265,572025878327214118),(1266,136903425425460),(1267,170432825540646),(1268,27649359904),(1269,14020088513050473963612),(1270,69822344118304),(1271,572025878327312416),(1272,1121513419298078901),(1273,4169419053361137000486),(1274,1445681871416770568),(1275,628941247698974383220416757902),(1276,175928370511901),(1277,37783433305389451108974621),(1278,572010482345754653),(1279,169330361147412),(1280,572025877991956550),(1281,572024230469492823),(1282,3449161),(1283,436893148883714056),(1284,3579082725450534092808),(1285,436893149017931784),(1286,572024227046506534),(1287,262468981064678267941168398340),(1288,51509735027119074365772026651791638532),(1289,76171182117838041390874820),(1290,936835043887792261),(1291,1139514621721690274),(1292,3449129),(1293,163281033904164),(1294,1153058410315186389),(1295,229256563998812),(1296,194072191909980),(1297,623994323909329235074650570885),(1298,20669964324),(1299,1603349094557589540),(1300,3726656681889508229128),(1301,8117414171977224265868),(1302,609138438938087858917432672390),(1303,13209264933140576059430),(1304,170428463489062),(1305,1139514621251829917),(1306,13134536697924198768681),(1307,4686022487209253781536),(1308,235851754471504),(1309,3514711),(1310,1153058410315186391),(1311,170979897262150),(1312,10920927384338698674214),(1313,77380587593332631719485585),(1314,5192923287328272520189088193101877),(1315,9335160511064878760114),(1316,436895898602479645),(1317,4612172460519632535584),(1318,23689936928),(1319,53332488470560),(1320,3579082729299630407712),(1321,188022327517254),(1322,594282856124500891624589729940),(1323,175924612169745),(1324,279252317310812180),(1325,9335178538108174434461),(1326,563017030140919840),(1327,9445818464106941382829),(1328,1153058409375523029),(1329,14362927238),(1330,11879637126),(1331,176480005865580),(1332,1333127614860410888),(1333,4169401048307872350216),(1334,391858250913726486),(1335,1711436586065731629),(1336,3514697),(1337,2695465),(1338,2951794330158475034632),(1339,1711436586065731685),(1340,193521630584849),(1341,1531279404817883156),(1342,1531279404817883218),(1343,463926291117547561),(1344,633898146454499658650490691669),(1345,990910679572062229),(1346,1026919676791791668),(1347,945824577910313309923585933356),(1348,15385147574503101579341),(1349,3579082725450399875080),(1350,1044961022798503973),(1351,13208440776058035019817),(1352,1121517267924459677),(1353,4612194980717128228946),(1354,851279847053607069),(1355,5192923328738667914020240177209492),(1356,14021056788618216644676),(1357,1878069770600489028),(1358,1589832798251384880),(1359,34156139337732942207516704),(1360,34155881083315910609518624),(1361,1477236208819634246),(1362,9482747975546707083364),(1363,1157562001888608368),(1364,75868507742891839291818125),(1365,29319587432472643843104788),(1366,34155733486841473364394004),(1367,623989487689483388551901577412),(1368,10920981453922841731110),(1369,235850613440580),(1370,29058572324),(1371,34155733455314626705260552),(1372,6493974575108024533128),(1373,9335097462319832473764),(1374,1531332180906229780),(1375,841869352861222881433045213204),(1376,210015244238899),(1377,12544222866021097775172),(1378,1873523836016967716),(1379,3481897),(1380,69824827531286),(1381,3210102802481169088534),(1382,34155881083315910609616928),(1383,9445881522749001547966),(1384,117661570228358),(1385,972894631594008597),(1386,8560320698775009263749),(1387,69827377725472),(1388,10920927384338228887560),(1389,208915598639155),(1390,1927609366165757972),(1391,972863841108107399),(1392,7748434238013413949587),(1393,169333045501972),(1394,9445818464106941358256),(1395,436899744141541393),(1396,594278926303732229409510375560),(1397,1445708812874547232),(1398,3579082725449997352992),(1399,1153058409375654104),(1400,8560320698774472663204),(1401,3579060210201176481821),(1402,1855538577518755910),(1403,37783433323425291303231529),(1404,7674566190327676371077),(1405,7674732831760427630725),(1406,139654687866932),(1407,8117553784115428565140),(1408,138549270642716),(1409,594278926303732231058777817224),(1410,4685936913318104653886),(1411,14362927271),(1412,1477242804882251784),(1413,8892267488468502978696),(1414,1720444884832100455),(1415,4612100396325772959764),(1416,1616862093402554430),(1417,1121523316177813670),(1418,66497856833787026402869393),(1419,631419243840446821342454792354),(1420,102767107193236858792738836),(1421,1144046262788087982),(1422,66497856833789775383339156),(1423,314470321470415540720478142508),(1424,1652879341253935148),(1425,391858252121440263),(1426,508966136084504593),(1427,1855545176266244144),(1428,13577312605486027505673),(1429,77379554463061318959366301),(1430,9076870067985173766183),(1431,9076838540031285583911),(1432,972895727750643848),(1433,990910679573217413),(1434,881479806750528373025441333284),(1435,9445872513900143747260),(1436,8855473099851636269140),(1437,1080981565830127687),(1438,9076843046387410083975),(1439,1603411766250586148),(1440,9445881518900173889726),(1441,1477242804748230673),(1442,77379997225458082443272352),(1443,1477224662806372369),(1444,9372026932528314458153),(1445,9445881521099733713007),(1446,572017629976723488),(1447,18777597050402363529304283675741339692),(1448,1612345298024325127),(1449,131951059410985),(1450,9445872506201682968733),(1451,66497856797758229383905413),(1452,1612345298226176038),(1453,1080961229026295973),(1454,208915733127260),(1455,9298239956233342033961),(1456,4685968447312662872102),(1457,562996688168853533),(1458,9076870068535266418886),(1459,9076838540037124833391),(1460,572025880340955198),(1461,1720444885033402430),(1462,1130533264211607716),(1463,1135032458745126981),(1464,125355601207437),(1465,1477242806694608904),(1466,1080994217999302821),(1467,123314603042287727034376258),(1468,344405636788797412577180640848649682845841),(1469,9261373529272213880982),(1470,1612349146651205673),(1471,9408654724793481052317),(1472,175929444081696),(1473,202317723689008),(1474,1153060606586691772),(1475,968371786755506323),(1476,118209647976595),(1477,108209781791927237704228900),(1478,2821383228899276508990697676450893381306327081),(1479,4685909893919564873760),(1480,170430141284371),(1481,1531277205727518788),(1482,1148554258851414220),(1483,1153060607593251003),(1484,1585320401255530525),(1485,564568668108900889777277214868),(1486,1612345298024710185),(1487,9335025395928627847325),(1488,75264524646616316440600673),(1489,16644759756),(1490,13208440776058035019846),(1491,22079209504),(1492,170432557203494),(1493,4259921471595760309233238658562033923588997164),(1494,1396143375027191815),(1495,1144034165945630846),(1496,6896655642895506239234789079687250),(1497,194072325636118),(1498,170434436153382),(1499,25503432811),(1500,1711437685778686053),(1501,564567156693471044646867304605),(1502,208915598639163),(1503,136353871487108),(1504,17114792032),(1505,226505905389597),(1506,14315231909132372639788),(1507,307042983687519092713074475052),(1508,68915413302561766483075124),(1509,13209264929290070769702),(1510,138552894537852),(1511,1603340847884836932),(1512,119687567288490562035482690),(1513,77380587498732848476881044),(1514,25636626539),(1515,77380586971763857009844277),(1516,1612345298225651719),(1517,1603406269162233892),(1518,59157542465595771808195836590479261764),(1519,115465402853049207104331808),(1520,14021128846213328445508),(1521,1477234009393643528),(1522,108312969494662),(1523,1333088032240345093),(1524,1026940575633997924),(1525,7221171720672784290419942993207364),(1526,14610325770565971460142),(1527,210015244632123),(1528,8892262985418631422092),(1529,1148557009375428796),(1530,1819512527466668073),(1531,69827176153120),(1532,2287612460464636952584),(1533,1771099122801142136840),(1534,29058646048),(1535,7748194937404771573581172024131628),(1536,277331515939669825596911108140),(1537,1139547059999326365),(1538,1139540462862303419),(1539,3800484181232660586504),(1540,1607807609510068232),(1541,3800484180132679155720),(1542,116561924366471),(1543,42540427923886377474907663916414238882),(1544,8412688192243149996164),(1545,31133566511758590756814889),(1546,11363649242107862130708),(1547,9445872508951535780027),(1548,633901773896662832675353378978),(1549,107606942186586264648056868),(1550,572025878663102496),(1551,1026940575633998021),(1552,68916815471344631917691028),(1553,2941239),(1554,69823149596710),(1555,121510263562405),(1556,1535794549719973938),(1557,118211728097364),(1558,1121517267924459668),(1559,1333157302144147464),(1560,53332488355872),(1561,70126147164355531113824388),(1562,1148557009912430780),(1563,75264524664630715151524052),(1564,13577366650332836921392),(1565,1585335794821406752),(1566,193522435891229),(1567,436886549397905416),(1568,9445881518900173586555),(1569,126035128889805808591347780),(1570,1080983771162443888),(1571,2150175606465360032561456377667590),(1572,27717001238),(1573,74357498236005667501834374),(1574,1589821251701473300),(1575,436896998315237396),(1576,3579082728200118468628),(1577,1144052860663341242),(1578,2292182188181463838263381710028846),(1579,5192928282312693481398185753854097),(1580,66498484090639526938181777),(1581,9445881522748665798861),(1582,8892267488468502978700),(1584,6493974569610130817159),(1585,68916557090809215412502669),(1586,1148554810352271576),(1587,193520556695584),(1588,1603350193599430733),(1589,70126147096801536703266948),(1590,130307430326404),(1591,21476401200),(1592,30528992921485734199197732),(1593,170431214927919),(1594,1396172512689307655),(1595,108211847827261846859669536),(1596,180333934338116),(1597,14462814868921438027822),(1598,1117012568382750917),(1599,8412683654553561759844),(1600,9408961004756541432034),(1601,515044718053547161499015979150),(1602,1148557009375502556),(1603,92369111253032),(1604,9335065929974743072916),(1605,9445872513900143747292),(1606,5192923331761425261500518847054021),(1607,486445391383273513),(1608,15827720793143261036564),(1609,222108462866476),(1610,188024743452694),(1611,3579082729299630096406),(1612,3800466178931396591648),(1613,69827377725502),(1614,572025878662856733),(1615,119687567256963715040862274),(1616,508966138031079441),(1617,15436669062),(1618,74357424381469331744276614),(1619,462801633332184016474644802299873380966406),(1620,1720444884228038718),(1621,34156213124709237045723168),(1622,4612122918174616453142),(1623,62870636653085369849487496),(1624,1661888742552027174),(1625,3726625153941189763092),(1626,463926293131092053),(1627,1062977070912282788),(1628,4612149942521160179750),(1629,1121526065091354820),(1630,50781046356990708696547462),(1631,9076770979996407218326),(1632,1121527164602982497),(1633,9445872506202488479932),(1634,3984951637365402255380),(1635,57128128270896396512624776),(1636,1603340847884836900),(1637,4612122917624860639254),(1638,30528992813381748808515604),(1639,20669964308),(1640,1878051627853299780),(1641,23019380758),(1642,9335065929974743187652),(1643,1121517267790217349),(1644,572025879736639541),(1645,98967322140813),(1646,193520556802077),(1647,187470289715220),(1648,227054990278726),(1649,77077913146324988097437841),(1650,72844237712862870622011528),(1651,66498483964537087903039633),(1652,1387155418031472669),(1653,8523368657784919343254),(1654,69827377381414),(1655,338961285172993706895919511349471966732308),(1656,1148550411634647238),(1657,9335178530960543547549),(1658,172881056735802096406125191176208051748870),(1659,238047824592916),(1660,1612349146651205719),(1661,9408924972660920205478),(1662,9445854497302006997205),(1663,2924853),(1664,9076770979996205965462),(1665,305332904357911194467982372977646587195692093609754630),(1666,9335174015816044224660),(1667,9335174021313602404500),(1668,972894631594926228),(1669,77380661434357071231066212),(1670,34088216166422),(1671,1441205211233591313),(1672,1153058409979633880),(1673,210015244730478),(1674,1153058409308528856),(1675,8302007727800557535380),(1676,1148554809748234456),(1677,71335183677961894102401192),(1678,1121528813937500375),(1679,9335137996365948010660),(1680,71637304344289428509073540),(1681,238047824592932),(1682,170432825540630),(1683,170432825565206),(1684,227054990303302),(1685,463926292795531300),(1686,76473745681695617137934504),(1687,8707908163813707849909),(1688,1121528264248836324),(1689,238052790648870),(1690,197370861019174),(1691,572013783363928105),(1692,1144032512986611838),(1693,169334790332466),(1694,1139529467276443805),(1695,139102651064477),(1696,1878068121400131637),(1697,226502952501284),(1698,76473265944715673285705885),(1699,1153045214430691536),(1700,990910679572709523),(1701,15089819494550180372486),(1702,972865490509692949),(1703,1540287703248683030),(1704,972865490375475223),(1705,972865490374549513),(1706,3136315825087020679188),(1707,3800484190578643615766),(1708,8855432568010047725680),(1709,202317723713553),(1710,972863841108033671),(1711,1585320401322958917),(1712,8449626711987856973988),(1713,14564368470),(1714,15385147558008279416877),(1715,1720563082667417622),(1716,22884556820),(1717,237503035449436),(1718,1603336999258464292),(1719,170430141087763),(1720,8892344050210917433480),(1721,12544348973408069525524),(1722,188574767398950),(1723,197365894365220),(1724,13503584176538181550119),(1725,188022327517263),(1726,68916889244808478203216004),(1727,1657386792662081584),(1728,3800421137435886534663),(1729,1860047126156558374),(1730,193520556802065),(1731,170977615298596),(1732,131406002446470),(1733,74357498236005668575559814),(1734,1130524467044843668),(1735,114861087508182335874703396),(1736,69827377405990),(1737,26296571781038489540403204),(1738,9335178530961348853917),(1739,1657386790648406055),(1740,210015244632155),(1741,29058646064),(1742,126457663250575),(1743,1860055372158091323),(1744,1022438075987951764),(1745,193520556679200),(1746,9335174030110970544343),(1747,136903760986196),(1748,9482747966750479745108),(1749,1121528263174127700),(1750,136349979156614),(1751,252559716987521837668862312452),(1752,391858250913751047),(1753,6936861416568572807277778818973700),(1754,3726521555206640312352),(1755,2150158272886700134584118252052486),(1756,4685981961959768571952),(1757,136905774579814),(1758,1008926177124515936),(1759,262470492037476332790507159556),(1760,1819630178432000032),(1761,1477234009930588228),(1762,103915929854108),(1763,19949194611138482535448580),(1764,262470492295739758674184388614),(1765,1720444885033427047),(1766,117661570228361),(1767,1148550411634647206),(1768,10920927384338698674184),(1769,9076870068535266394247),(1770,1396172513494868009),(1771,262470492369526738817313333252),(1772,59485103001829779119350833546369769476),(1773,2535581007852476998544656895000622),(1774,1612349146651090995),(1775,202866405638224),(1776,27984830500),(1777,163284255154217),(1778,5192928284428497916920815170502697),(1779,3800484193329906098217),(1780,1333121018059104264),(1781,1955580078185611821064),(1782,454892702644117512),(1783,9445881521099197178046),(1784,1062977070778040357),(1785,1387164214124494889),(1786,188022327492627),(1787,945894393560868001294238539838),(1788,4990062092083231716573771790172182),(1789,42208039780445848928763152602385088662),(1790,21476401184),(1791,13577375657532226019376),(1792,1860056472005304382),(1793,20737146928),(1794,27717001338),(1795,8523825200),(1796,8523849776),(1797,13134536697925339521029),(1798,13134545706773861802025),(1799,107607384908447333017559072),(1800,15976740411108122673190),(1801,2150098843603384418182525842767876),(1802,1657386792527724585),(1803,175929444253737),(1804,14647106653327127003140),(1805,208915598770235),(1806,175929444253741),(1807,12986944723789992796192),(1808,1819524075560099884),(1809,15385147574503235821645),(1810,762603103169222970812420751366),(1811,8117540287059636330629),(1812,170435509993494),(1813,3726679202636424167504),(1814,1585320401323032605),(1815,227056064061481),(1816,14647106643978392584196),(1817,11807312357147015454757),(1818,12545173132139743846429),(1819,15976758422209103831069),(1820,119989023840511190087385094),(1821,17614319630945720442027993338986151940),(1822,17614319690372888063741565640026431525),(1823,15089828501747421822980),(1824,13577884562641187070032),(1825,56494339979131811446129343967487238150),(1826,25502392427),(1827,1387164214124453908),(1828,1153061709319823535),(1829,21103786607844569405611940987529502741),(1830,262471398990104467994314973190),(1831,1333091880732368901),(1832,1387137825308483604),(1833,10920792285145970581542),(1834,1010274529158593919472804315198),(1835,4605276764553005239723485886665544237253304326),(1836,1720444884227702831),(1837,7305658333200229924999),(1838,125359426093156),(1839,119688268305299409180672066),(1840,175925081989143),(1841,66497561474192870334038068),(1842,9372085538152712339582),(1843,1333140809469730854),(1844,1477228511097069575),(1845,1612349146650951721),(1846,1085497268072390852),(1847,626467786025566774630070681732),(1848,1441203012210237461),(1849,7424248373701039811541645939753001),(1850,138548599619708),(1851,1333162807554023462),(1852,32039855025580842439712786),(1853,981897982156111924),(1854,1477234008655208465),(1855,1878056576125411410),(1856,631425893006340754539971584148),(1857,1135026966690889852),(1858,1035947774888738918),(1859,9408979013656687059101),(1860,1148554810352263267),(1861,981897982156013608),(1862,1148522920823586978),(1863,59243416400319521383055493),(1864,14020912673430140526628),(1865,8782530966338594028248931724574726),(1866,13577312604387119980577),(1867,188022327492615),(1868,1603338098971279396),(1869,9408978993313641414813),(1870,4169401060405587648532),(1871,10805313564),(1872,10804756496),(1873,77380587570808034231074973),(1874,1121528814003601508),(1875,92369781587996),(1876,13134644792563807584292),(1877,6494042131851214160008),(1878,14315123785353289572356),(1879,7010550964266418225297),(1880,140202766598240),(1881,1387164214124494893),(1882,202326179454993),(1883,1416263396679166471403634075942335917043269636),(1884,9371648620262064889941),(1885,9445881522749001294014),(1886,32039855016569794759639046),(1887,14093884496544566591535),(1888,4649878254950370722153936976326051671744593926),(1889,8117553768722064375948),(1890,7748194936498077199857503061884972),(1891,4169419077553211760725),(1892,75264155684703894810968198),(1893,5152341178370962201361576002699430),(1894,1148557009912299708),(1895,564555063376437202751345442836),(1896,136349576478852),(1897,16644235396),(1898,74357830281905344559308966),(1899,1117016417478754461),(1900,1117016417277452433),(1901,77380144799410672119316625),(1902,136354543124684),(1903,17114792140),(1904,72544035489869414630309940),(1905,9335119980315284979874),(1906,26296571781043437678288917),(1907,4169419077552741957661),(1908,1026903737162039396),(1909,76171182117838041390612644),(1910,633901773896658352168423358680),(1911,3023169),(1912,564555063376459721851208630313),(1913,609138741206458775317888958598),(1914,30528513261094473547677716),(1915,37783101282035265012547652),(1916,2515296122367639844610651296153604),(1917,810730955048255540),(1918,202864056467488),(1919,4685981954812272042052),(1920,1384500),(1921,1044962118283944007),(1922,9150657044827889516646),(1923,623994323909329235074583462020),(1924,6267881131491845363765444534894600),(1925,2576145826152975280710186667778068),(1926,77078356160951919089827997),(1927,9335065932723052249140),(1928,572025877991956559),(1929,1153060607593504956),(1930,391859901523591176),(1931,13208440776058035019863),(1932,1116978476005171285),(1933,1400676115739484201),(1934,16644841598),(1935,8458398706494355563116665422651474),(1936,9445872513898667016349),(1937,139648111247486),(1938,436896998315434013),(1939,3791573151829925913031905082779657357081722933),(1940,626473529161147283604921704545),(1941,8892407130847169839230),(1942,1477219165248200709),(1943,382851052867067924),(1944,9335137999111840972962),(1945,633902378470289163469142327458),(1946,83021651435605),(1947,5192923331459230677565909175640157),(1948,77380587593335931865112749),(1949,227062506512466),(1950,572013784303312937),(1951,626473226929642813404966813724),(1952,1914089222173401124),(1953,8523137056),(1954,633902378470275652670125785245),(1955,810742502202318983),(1956,71335183677961894102442152),(1957,1139540462795194525),(1958,487335526858812053734466139877863204225028),(1959,2854841154338212321040997748792023471469436949),(1960,569521332598791490314113982492),(1961,945824577910272768729101647916)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2749243,get4 s2749243 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2749243 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x198440b8f3311a9 0x3ca44e5872e98bf 0x10724e5c6610a82 0x178430c89ab1e56) (w 0x272c4bd86390ff2 0x30433083d918be 0x111c4a649cb935e 0x25361ec872f1e9e)) (q (w 0x379462fc2db1d19 0x205c46a88c90bde 0xf642a0855f129a 0x3d3a4a6c9af0cc2) (w 0x272c4a6c94d12f6 0x1d824bdc9af0cc2 0xc1c27389cb956a 0x3c343f54ab5831e))) (q (q (w 0x9f2746c81711aa 0x1b7c6388f0d8ba6 0x329c3408731105e 0x14c43868dc31cd2) (w 0x63c1838ab50f2a 0x2ec061800107b2 0x23542f78e8c956b 0x3a364d780c1156a)) (q (w 0x3a344bd851b1299 0x32ca4a6c661135e 0x24d24bdc3d9156a 0x6b46d949af9ad2) (w 0x244449b89e70c92 0x340c39887270dd6 0xe1c4d780c31a96 0x18ec223847517d2)))) (q (q (q (w 0x232c2cd84f71e52 0xf641328db105a6 0x198479287eb1356 0x34da681cac901d2) (w 0x2e845f44db3864a 0x340c31c8f4b0bc2 0x1fac4d58db31192 0x3c94000866112f6)) (q (w 0x36cc7524ba1929a 0x25345d08cef156a 0x1d1479d805a956b 0x261425c87190466) (w 0x4d403f83a90166 0x23412a809b120a 0x28cc52781610f96 0x20aa5d0c165102e))) (q (q (w 0x1cd439c89650e22 0xfcc41783210826 0x3a46d98cf51a96 0xf641328db11592) (w 0x17a42f38ba09057 0x3a94577841d021e 0x23242c380b51056 0x28cc07380e919ea)) (q (w 0xb4c5648db11b66 0x232c40b87eb04ca 0x25347928ab512f6 0x2536000866107b2) (w 0x23fc4da8e8910b5 0x18ec2a08735088e 0xf6430b8c35104e 0x6ac1ea49b58cc2))))) (q (q (q (q (w 0x192418f89e70ada 0x244449b84131582 0xb4c39887270dd6 0x2ad479b8a7c956b) (w 0x219c5e4885b0a36 0x216433083d9136a 0xc7c47649b5950a 0x170467d83a90a82)) (q (w 0x7fc1178233120a 0xbdc2688f390562 0x198428d868b0b06 0x3b3c772896091db) (w 0x3bc40d98d2b08b2 0x216400083d910b6 0x6ac6048bdc9743 0x10741ea85e109a2))) (q (q (w 0x28cc78a8587063e 0x364c3ef80210322 0x3ac0748b190096 0x23b44338ac9156a) (w 0x2a144da8ba10a36 0x2534400885d10b2 0x12e33083d90002 0xd440318367077d)) (q (w 0xc9460983490686 0xd9e10f8a3286a3 0x18ec2a084470e5d 0x39921dfc617186a) (w 0x5c452d89ab0da2 0x231c3fc84310902 0xe542df494d8cc2 0x150426885850a12)))) (q (q (q (w 0x11d43978c711b7a 0x1cbe183818f088e 0x3b544dac23313ed 0x157c6de81ff0742) (w 0x303c2f086190c36 0x40c397863b0c7e 0xefc20885f115de 0x3043f489ab1026)) (q (w 0x146c33083d91966 0xb4c74f8a7f1176 0x30433083bf129a 0x2a02397c3d91966) (w 0x176431d8f3f088e 0x19842188aef0c0e 0x1cbc1ec8cb30182 0x111c2408f50929b))) (q (q (w 0x16ec74f84ce94b7 0x146c2188a5b0c7e 0x304330872f129a 0x22ea397c3d91966) (w 0x204c4638bd711da 0x2382476c3070cc2 0x10c46328aef171a 0x2e2c470494d8cc2)) (q (w 0x56c6fe4a81831e 0x16ec2d684cf159e 0x2a0430b85ef0c6e 0x253428d8a5b0862) (w 0x1bdc060866111da 0x1cbc3ca87650d7e 0xf64659804b060e 0x28d42688ed48b5b)))))) (q (q (q (q (q (w 0x22ec3ae85f10a36 0x9f45c581ab0db6 0x1fa413287331466 0x1afc371818f1026) (w 0x1e4a2ddc7950eca 0x176431b85411396 0x10c4577860714b6 0x32cc18380c1031e)) (q (w 0x125c03a479387b2 0x5c407384cf0222 0x10c41a887ed1a4e 0x16ec3c9851b14b6) (w 0x352c39287410b5a 0x1e54371870d1cd2 0xc1c05a80c10e5e 0x166c31183d91966))) (q (q (w 0x1d602580010cc2 0x37521a8c6611a15 0x3a942d6c325147e 0xd4446a82d307b2) (w 0x16b446445bb9172 0xb4c21885bb15de 0x1d445c835111aa 0x1d6025866107b2)) (q (w 0xd4628d843115dd 0x24343398bc509c1 0x1d9407580e908c6 0x3b3c5ac89611b26) (w 0x134c0d9818b0322 0xd4442d8ef11a56 0x213c42c8a8510ae 0x188c1ec804b00ea)))) (q (q (q (w 0x5ea025c6610b36 0x178427684ef170a 0x14842ab8661166e 0x1f340468ce480eb) (w 0x23841698a4f02c2 0x1fb4519813b1e8a 0x111c1ec881b1492 0x118e36f8cce82f7)) (q (w 0x13440c38d7709fd 0x39ca2d6c4ed09ea 0x1bac48889c31202 0xc041fa87310e4e) (w 0xcb46a587810b5a 0x166c1ec82650366 0x429084470aae 0x5ec19289af1b66))) (q (q (w 0x181c223810f021a 0xfbc03a86610a42 0xc0436c83f482f7 0xc9413281b30b5a) (w 0xf640bd84311176 0x155c3ec8c37088e 0x198469685210c0e 0x2acc3b5417b87de)) (q (w 0x13d473583a90602 0x834109856d0b92 0xac47a282c71e72 0x21bc6d988671bca) (w 0x1d40bd880110b6 0x14843ec8d2d186e 0xf641f7804b0aae 0x1864745404b8cc2))))) (q (q (q (q (w 0x329c22383870c76 0x2b2455a80eb14fa 0x19844d58f33109a 0xc1c41a87fd1086) (w 0x5ee1ec8a490fba 0x352c6d7869313cd 0x21341698ac901d6 0x87c38780c30176)) (q (w 0x17c40bd8a331aaa 0x20d43fe884309ee 0x29243ee8265060e 0xc94522417b87b2) (w 0x210428d817a8b5b 0x21020bdc66117ae 0x5ec41e83510b5a 0x5ee419866107b2))) (q (q (w 0x3a2c2c683970b7d 0x1f7424484751466 0x181c218883d1492 0x14843ec8d2d00ea) (w 0x1ff40bd883f0aae 0xfbc330804b1066 0x39a4653404b87b2 0xf6453889bf1b86)) (q (w 0x3c3451a417b860e 0x5ec36e83070ebe 0x12e02582a882f7 0x394422a844917fd) (w 0x173c46643518e56 0x32da1a8c35104fe 0x3924519458d8a2a 0x4fa2ddc63b0b5b)))) (q (q (q (w 0x52656781510292 0x352c36389110099 0x17260b484ce82a3 0x202a2cac595159d) (w 0x3462349c637168a 0x243c66446d98a52 0x1bdc73089088e4b 0x27cc36a89a91222)) (q (w 0x9940c7824b04fa 0x1e5437b82e48e5f 0x1e0630d8ee28e83 0x1e4e2b084890c6d) (w 0x36c2476c4a91d15 0x248413e490f84ca 0x25366fd8cc09243 0x249c2d183691019))) (q (q (w 0x26be4c18dd492c3 0x135c2f8831f1895 0x3ac0d888bb1596 0x272e41e8041065a) (w 0x2d843dc85d31a65 0x1e4c2548c44947f 0x33042c78a490fe6 0x3d32522c61707b2)) (q (w 0x1da472883f90612 0x1cd439c86df12ca 0x236c19288ff0e7a 0x238c44188f7148a) (w 0x29261ec8cb3119e 0x1b7252dc4630f1d 0x18dc66784471472 0x185c52d85ab0a82))))))) (q (q (q (q (q (q (w 0x92c1ec8cb311aa 0x247794a39876e 0xfe41808e6f1503 0x15b4493878512ca) (w 0x28e428b84d71982 0xedc1ec84110be2 0x203436f8e509473 0x15c422a84490e7a)) (q (w 0x32cc311864d11fe 0x2b3a559c00107b2 0x1fb440d8c351d36 0x15b45598dbb11c2) (w 0x296c2d585a90a82 0xedc12589b91472 0x25ec4674a399492 0x37524bdc8f7148a))) (q (q (w 0x1bac6f28a458596 0x236c524c8ff0e7a 0xf6447b85ef12f6 0x296e39788d492f7) (w 0x370c25c8b83188d 0x1c343a387851cd2 0xedc00083070f2a 0x16b454b4b458496)) (q (w 0x12fc25c815b088e 0x31bc5674b61902e 0x1e242d48b8d8ada 0x2d843a8874b0dfe) (w 0x2d452d8b450fd6 0x17c412583b70182 0x20bc29b8d4096c3 0x370c1a18d4b0d6a)))) (q (q (q (w 0x25ac25c83f31cd2 0x1e143c3878d140a 0x136c660856d124e 0xedc00083d916c2) (w 0x2d1452488c88a6f 0x14dc1ec8f4f0bde 0x23fc1f987c28d6b 0xedc1ec864d064a)) (q (w 0x29266ef85aa8f87 0x30d431d8541088e 0x12a47424b458c2e 0x28cc16e8ebb16c3) (w 0x206c30b8793168a 0x1f0c6dd88e10fda 0xedc12585370d6a 0x14de51c80c112f6))) (q (q (w 0x1ff425c84470b75 0xc1c79345bb8c2e 0x1d1c4b283b707b2 0x3c8235ac749140a) (w 0x163c2c88e8b1466 0x1ad441f8cc10f26 0x20d43fe88430b76 0xedc4dc87dd0c2e)) (q (w 0x15c4133899e8b77 0x168413f821f048e 0x1e242a08a330b56 0x1ce431b863b0dbe) (w 0x111c22a84490e7a 0x210432688ff0f86 0x1ff442183d90b76 0x26e43ee8617106a))))) (q (q (q (q (w 0x14dc423884d076e 0x14de2188d1484cf 0x16ee1ec8cb3119e 0x1a4a4bdc3751015) (w 0x10c424081711a2a 0x16ec349c0c10fe6 0x99c47b88c10c2e 0x32cc29b88d48b77)) (q (w 0x2d0c3eb4a3987b2 0x2ebc3ca83c90e1a 0x133c46a887b0c32 0x5c43688d151dda) (w 0x3043fc84310902 0x16ec13388c71472 0x32cc25188b89473 0xc646354b4387b2))) (q (q (w 0x145c0c1800d0de2 0x28cc7908dbc9743 0x185c3c98ba10ff6 0x135c64085910b1e) (w 0xcec2d247fb8a2e 0x1e2465d84130a82 0x1b5436d83011222 0x1fa41328ce91aaa)) (q (w 0x15b43fd843107b2 0x345428b84d71902 0x2d0e12583ef1686 0x22e440985ad077d) (w 0x10c42e443bf87b2 0x18dc40583751743 0xefe30b83bf0902 0x75c4848e9f1aa5)))) (q (q (q (w 0xc1c3ca86bf0e6a 0x1fac3f48431031e 0xefe06080b5077e 0x34543fd84310fd1) (w 0xfbc5a180c1077e 0x28e42dd824b04ce 0x18ec3c0863e877f 0x118c39e45bb9466)) (q (w 0x238419283d90826 0x1b1c7334463877e 0x104c073873d0222 0x5c413281b314da) (w 0x2d406087f90862 0x231c125832508c6 0x99c1ec88f711c2 0x128c4604463877e))) (q (q (w 0x17c0da81d48f03 0x111c2dd821f0f36 0x1b7c4b28e51126a 0x104c39e87350d8e) (w 0x204c45e88bb064a 0xf6465988b910e2 0x1e063c0824b0946 0x394467483091bb1)) (q (w 0x1ce436f89cd0ed2 0xc94209873d0e6a 0x21c445e87e91176 0x3aec2ca479b87b2) (w 0x1e6e251879a8b2b 0x1e6a3fdc2b1058d 0x37242eb47818f02 0x6d42a085a5075a)))))) (q (q (q (q (q (w 0x10d423a85010c6e 0x3aec5678dbd0ada 0x1e2445c8793148a 0x244437582790ed2) (w 0xf6439e87350e72 0x22f42f786170c46 0x23fc19288c10496 0x2ec06083d91176)) (q (w 0x9e63c084a30002 0x30413c84a30fd1 0x99c1df84630f02 0x34544aa883e84f3) (w 0x20f21dfc3d90862 0x9e442682670946 0x9e64bd863684cf 0x3722231c5411c29))) (q (q (w 0x36c44c980e90aea 0x9941698ac903ba 0x3a741db824b0892 0xf6465988cb119e) (w 0x4344a641dd8002 0x10443c0cd150206 0x7760ee879b8c82 0x25564648393119d)) (q (w 0x1edc2dd821f06a1 0x1cf451d84470dbe 0x236c19288ff0e56 0xd461ec882511c6) (w 0xe3c395ce51133d 0x235c415497b8dbe 0x41a88e9d0726 0xd461ec8cb312aa)))) (q (q (q (w 0x1fcc51cc3930fd9 0xf6479281dd06a2 0x1b8c1c38ec083bb 0x3a43998ad11e5e) (w 0x14246fc81ab00b2 0x9944e58dfb0a16 0x145c26b8103021a 0x104427b85f11a2a)) (q (w 0x22f4438864107b2 0x39444b043519172 0x1cc439686df0f12 0x17f449149618496) (w 0x248e78588ba8bfb 0x230443888bd06a2 0xf64659826703ba 0x7fc2b3863e83bb))) (q (q (w 0xc6473743519466 0x208a522c0091397 0x18244488db101d2 0x3454776826505a6) (w 0x99c24084310002 0x208e27b81dd07b2 0x9941698e0319d1 0x2d0e3f588cf0496)) (q (w 0x2d0a5e2c00b1395 0x32cc13388230a6e 0x2552411c1dd07b2 0xfe24aac3d91966) (w 0x26fc2098e150676 0x1b6c36e89110f12 0x18dc2a08e250daa 0x2d0e46b887907b2))))) (q (q (q (q (w 0x14d45c188bf11ad 0x6cc6ba45358a66 0x22fe46d88ff04ca 0xfe44be8ec10f61) (w 0x2d0c2ba8d690c12 0x224410f899301d2 0x206c2dd826505a6 0x92c48785350726)) (q (w 0x2e8400083a9117e 0x16ee1ec848112aa 0x99467086d519d1 0xf6446d87f3064a) (w 0x1fb41328ce892ab 0x2d0c1698e029687 0x16ec4aa824b0726 0x99c1ec81dd1046))) (q (q (w 0x233c0c7817a83bb 0x238c460879b02f7 0x99472b45bb8002 0x1d14193896507ea) (w 0xf643e789690e8e 0x132c734479b8002 0xd4c6a584cb864e 0xfcc22a84491dfe)) (q (w 0x1cbc46588238f36 0x2bd24aac00107b2 0x25a619083ad071e 0x16ec4aa872f1171) (w 0x7041d089b48b77 0x142c284805915a2 0x135c081810d1bf6 0x19042088d150a2e)))) (q (q (q (w 0x99c0ee85bb0be2 0x16ee1ec88be8207 0x14d400083d91045 0xe4c45d48238496) (w 0xf6408185bb1046 0x2d1a081c1dd04ce 0xf243ca87d10e1a 0x2e8436883a9188a)) (q (w 0x18642408171060e 0x30434987f3119e 0x381a349c4311a2a 0x92c2408eed0c12) (w 0x208c39787ea9047 0x99c2188d150d26 0x1a4e08181dd0182 0x1e44411c6090c6d))) (q (q (w 0xb9434786f50a82 0x352c13282d3039e 0xea41c9890f0e5e 0x41ec84811742) (w 0x1a4c45f8a390496 0xf640ee80c10206 0x240c032410384ce 0x1cc434b80450dbe)) (q (w 0x29e441789090086 0x25a43768ab707f2 0xedc1ec83070d6a 0x20fa022ce9d0892) (w 0x20f402281dd8f02 0x20d442186410822 0x99c08183bf108e 0xefc7858840877f)))))))) (q (q (q (q (q (q (q (w 0x40c42388351086 0x392c0ee43bf84ce 0x210c3208411107a 0x2c8a0eec847106a) (w 0x3adc18386b70086 0x20fc13282d30c12 0x10c42408d151dda 0xf6427b81dd096a)) (q (w 0x2ec0618847106a 0x2102021c0c10fba 0x211c1df80430726 0x10e1ec82670206) (w 0x59431980d516ad 0xc0465d8e6f09e2 0x1e144b283f91762 0x135c660856d124e))) (q (q (w 0x188c55383d90a2e 0x40e32a8663118e 0x1e246bf8ab30b55 0x92c1ec88ff0e72) (w 0x235408188e1076e 0x26e43fc83d91966 0x231c3118aa7076e 0x36da081c6550cc6)) (q (w 0x11542248e691b86 0x25ac25c81dd87e6 0xedc3c3878d140a 0xefe6608a5a84cf) (w 0x15b41df87c311c1 0x92c08182671afe 0x2a9c463888f11de 0x40e32a86630c46)))) (q (q (q (w 0x5941dfcf351299 0x16ec0bd88c10822 0x220c4608f250fe6 0x40c32a866311c6) (w 0xb544bd417b8086 0x264c3c78783059e 0x16ee1db824b1afe 0x18ce3c1893717a9)) (q (w 0x16ee1258d7f0b76 0x11242dd85331055 0x16ee0008e9d08aa 0x39441818d99133d) (w 0x1b7c4e68937071e 0x1e143c182cf05aa 0x92c2d489930f1e 0x61c7848284859f))) (q (q (w 0x145c180834109e2 0x1ec46cc469389ae 0x1a4c1fc89cd12c2 0x32cc31182cf075a) (w 0x22e445e887107b2 0xb3e1ec8cb30b76 0x1b1c4b28abf03a1 0x6ac209873d0e6a)) (q (w 0x15b4284850b063e 0x17c428b84d7059e 0x40c2dd88b90496 0x248c1ec8cb30cc6) (w 0x198c2dd8871117a 0x6240a842cf8206 0x20341a987150e16 0x115422481dd0aea))))) (q (q (q (q (w 0x99c3cd89270b56 0x4125862307b2 0x2e0a0a8c72f076e 0x92c0a88bd50f5a) (w 0xe3c2ba8b2682a3 0x80468d41dd875a 0x168c1d98541101a 0x1922100c24b124e)) (q (w 0x99e3c1893705a6 0x77400086230402 0x17c6e442018496 0x244436385d703aa) (w 0xc7c0d584130e7a 0x8042b685090a16 0x2ec060862307b2 0x92c0ee81510002))) (q (q (w 0x30bc589420189ae 0x104c493831f067e 0x1ed436387370f12 0x92c6cc87b90f66) (w 0x1424583850a8b77 0x135c10085bb0ada 0xe4c45d85f10a2e 0x22e445e83d90822)) (q (w 0x5ec167872f02a2 0x40e02186630206 0x21342088ea7077d 0xe4c41f8841107a) (w 0x210c1ec804502f7 0x19544268f25106a 0x211c0218663107a 0x392c0bd40458206)))) (q (q (q (w 0x213441e8f25008a 0x40c4218835108e 0xf6402186630caa 0x1e245c689268087) (w 0x92c398872d0dfe 0x2c62022c5ef0caa 0x57c3ef410389b6 0x20045a284bf1466)) (q (w 0x249c3c6896b0caa 0x92c660856d0b22 0x1e24231894282f7 0x104c3268739088e) (w 0x188c42d886f076e 0x1140bd8b188403 0x219c1ec8201076e 0x215c2518866859f))) (q (q (w 0x118e29b8858877f 0x20cc43082cf077d 0x522167c04b0086 0x1f7c1c18a330b22) (w 0x11644a1863b1016 0x5ec42c8a7d088e 0x185c4008623008a 0xedc43385ef0caa)) (q (w 0x1161ec88610402 0x2d402284a310ad 0x10c4198867059e 0x38845d540458096) (w 0x35fc70a85770a8e 0x1bbc49b87890e8e 0x1124393872d12ca 0x2174763810308aa)))))) (q (q (q (q (q (w 0xedc12581dd109e 0x15b41698db88293 0x5240bdc8591982 0xf644308ee10496) (w 0x8065398b728293 0xefe01082cf9c9e 0x3b1c22c8ac91b26 0x5ec125884f060e)) (q (w 0x2184770824b0292 0xb4c172414987b2 0x40c39886ff02f7 0x198c43084630496) (w 0x10c419814910ae 0x371c3638e4e8207 0x28a41a68e4d0e2a 0x11f44964537860e))) (q (q (w 0x5b42188663099e 0x44402e85368b77 0x224405a80e701d6 0xb4c0b685bb0752) (w 0x774427885d0862 0x52442b88610496 0x215c331810308c6 0x40e02188330292)) (q (w 0xea47358995124d 0x21dc42d886f0b76 0x1140a488570206 0x12c02188611066) (w 0x1162b88b4e8087 0x584081c96f05d9 0x118e0c4827c8293 0x9fa29bc0430551)))) (q (q (q (w 0x1bdc49b89a91582 0x3b722ebc2e50dea 0x9fa349c46d08fa 0x1a5e13282d31c06) (w 0x28b235ac0671111 0x25e04b80930476 0x31235bc2f5141d 0x46e340c58002)) (q (w 0x1cbe2328b0e8ddb 0x31523c0c5311bb5 0xbcc195479b8a62 0x1eb60758d808657) (w 0x25a022c5330089 0x63c5c54097846a 0x1f0e1798e54846b 0x3b02415cbd5150d))) (q (q (w 0x13ac44642f185e2 0x1f0e5ea87c289d7 0x22360af84590981 0x3062021c2a50085) (w 0x1ca429d48bf85b6 0x28fc654472987b2 0x6b471d490f8ade 0x184c4f38e0b136e)) (q (w 0x1ca2491c5cf0b96 0x186c79847298366 0x2536519863b0c7e 0x10a4aac8ef0375) (w 0x3d0436d4961854e 0x6ac6fd850a92df 0x1904693873301ce 0x8d24bdc4d70be2))))) (q (q (q (q (w 0x18da4dac9c3158e 0x125c76e49b986f2 0x239c01d8536941f 0x239c01d4a2992c2) (w 0x1d74491897c945b 0x13b251cc6eb126e 0xf6426b8ab5157a 0x1c9c51c872c947f)) (q (w 0x28e6183853b0e62 0x23442ab8515147d 0x21246d988dd1472 0x221c47383d90542) (w 0x2b2407580e91452 0x1ad251cc96111f6 0x50401781110232 0x1fd422380d70586))) (q (q (w 0x10cc5148c4f1d3a 0x2b2407383ef0822 0x23cc39d87d302d6 0x23ec46182d31472) (w 0x161c50b402f92c2 0xc641e38b850b7e 0x135c2c684ed0346 0x28e62ab86650a2a)) (q (w 0x28fe3988e110e4d 0x1dd42a98363141d 0x3314705818b0cfe 0x221c31185d309ca) (w 0xc1c29d872d0eba 0x139c1b785528eeb 0x1840c8802d1bd2 0xdbe36387010cee)))) (q (q (q (w 0x15f41148775052d 0xbc529864b0642 0x1de44738923126e 0x1c9c4888e9706de) (w 0x23ec16986eb1722 0x14ec398872d0eba 0x2584443830707b2 0x21221b7c7290c46)) (q (w 0x239c1b7857d8076 0x114475e436f92c2 0x28fc07483f907ee 0x6cc3d68b05053e) (w 0x21243fa88dd064a 0x234415082ef1472 0x239c1ec83ef06de 0x23ec1698a291052))) (q (q (w 0xbe4b088f3005e 0x294a14fcc2309fd 0xbc439b82931ca6 0x1ee43d887b30d8e) (w 0xf6475e861112fa 0xb4c44880eb01d2 0xfe46cd87308527 0xb4c47383d90526)) (q (w 0x23ec017824b03ba 0xbc1ec839312c2 0x239c2be896111f6 0x22fc17b402f92c2) (w 0xa4e32b86171c92 0x23441fb84471909 0x1ce43b48b5912ca 0x23740d988ff0e6a))))))) (q (q (q (q (q (q (w 0xbc41483d90526 0x258447989611452 0xa8451688488543 0x2c842c042a192c2) (w 0xedc125810285df 0x24ec0428ede8207 0x444033806d1112 0x1fd43e982c301ae)) (q (w 0x40c0ad815f02c2 0xfbc20884b50866 0x25845e082f181ce 0xdbe150802f1452) (w 0x385425c82c31319 0x57c3c487450fea 0x105408187391222 0x28a4228c3b707b2))) (q (q (w 0xdbc150802f0c2e 0xbc5e089611092 0x2584473803b12c2 0xa860d98a6a805f) (w 0x23ca1b7c2c316f1 0xbc431804b02a2 0x172c70241519092 0xc1c53e8c710e4e)) (q (w 0x2cf42dc863c8afb 0x22242ef85e50bd2 0x2dc408c828d17a6 0x15f422381450282) (w 0x59400e81910222 0x2e43fa86ed0586 0x10442198db311ba 0xbc05a83d907de)))) (q (q (q (w 0x39c13b888711ce 0x544169889101d6 0x2344461884911f6 0x334435f457d8086) (w 0xdbc1878e4f088e 0x2e40b587f50dda 0x23cc125873b0fa6 0x2d41ec88d10afa)) (q (w 0x9dc44388e7005e 0x544169889101d6 0x10c461884911f6 0x57c22c8a4e8173) (w 0x12241be8144861f 0x145426b84ed0632 0xfbc2ab8db311ba 0x1fd40b282c3016a))) (q (q (w 0x9dc18786ed003a 0xb4c448802f01d6 0x23cc12582ce86df 0x1bb4014802106de) (w 0x224407580b9061e 0x23ec0a8827705a6 0xbc02188491186 0x54610081d68173)) (q (w 0x5841de8aeb05d1 0xb3e6f388dc8403 0x2e429b86b91d0d 0xa4c16742e98086) (w 0xa4e3fa84591052 0xa4c47983d91599 0xba43fa815f08b2 0x212405c853711a2))))) (q (q (q (q (w 0x8cc6e742938086 0x39dc2e242cf85ee 0xde41b986bd0c6a 0x1c3c2ed8edf03f2) (w 0x162c16788dd0366 0x155c59b8c8b142e 0xb3e41486170cae 0x1142174c06d0221)) (q (w 0xb3c479861705e2 0x2e429b80431092 0x57c08140b98526 0x2e415288c28527) (w 0x163c64040b98a6e 0x2f4a167c4d70a2e 0xbc624082c31736 0xb947268e7f0ded))) (q (q (w 0x2c147268de6861f 0x11464d9886686df 0x15f642c80c10fd5 0x29540a28aa91b29) (w 0xbc433282c30902 0xbc05a816905e3 0x2e22dcc5370172 0x130c5f545e58946)) (q (w 0x393453e872d0eba 0x1fd444388e70642 0xf6405a85370996 0x2e446883071092) (w 0x294c021802f0b72 0x23441ec8f1f0e6a 0x10c01780b50a6e 0x130e26180b88c6b)))) (q (q (q (w 0x1f4c18f80631e29 0x178412a822d0a26 0x157431b85c50bb2 0x212405c8a0f098e) (w 0xc1c26185870086 0x14dc31a8a1711a2 0x2372261c0431052 0xb4c26584c306de)) (q (w 0x1fd444388e707b2 0xc1c42485e511f6 0x10c468802f0b72 0x133c1e38a0e86df) (w 0xdbc261c16d0d26 0xc3a1b7c0430172 0xc1c1ec82d30996 0x234444388e712d2))) (q (q (w 0x23ec01785b90fea 0xc3e02188490496 0x10c2f2836f11e6 0x23cc32c830e86df) (w 0x10c05c836f0cca 0x1bac3b48bca861f 0x23fc1b7c73d0e72 0x23ec16981b3098f)) (q (w 0x28e446e83250946 0x20a41ec83ef0096 0x10c05c830f1092 0x18fc2b08a0e8097) (w 0x390a265c4810586 0x259474b86470c22 0x1bd437b8911126e 0x1fd42dcc2d305ca)))))) (q (q (q (q (q (w 0x179447d81dd0996 0x12c479824b0a6e 0x239c05c802f07b2 0xc3c0218849110e) (w 0xd3430885188097 0x259449b8a710c8e 0x393c35f86bd0d8a 0x22446c980290042)) (q (w 0x1b9a187c1dd07b2 0xb4c18744cb8f12 0x12d401786230246 0x196447d888711ce) (w 0x199447988490496 0x9dc02180b90096 0x7742dc430f8a6e 0x23ec44388e707b2))) (q (q (w 0x23cc424824b0cb2 0x1fd405c804b0cca 0xbe0178043061e 0xb4c2bd887d18e5) (w 0x12e3308d108087 0xe4205cc5ef12b9 0xba0eec2470482 0xbe4b088e70076)) (q (w 0x7fa01dc3710631 0x18ea187ca17172e 0x3cc77d45198bc2 0x190c5ef894a8a6f) (w 0x1ee46d18bd51216 0x16e617a85cd0ea2 0x17960c789a90509 0x1e6231ac3e715c1)))) (q (q (q (w 0x192e7238285032a 0x33f2349c9a90dc1 0x135449646b98cc6 0x11c42418e8a8d8b) (w 0x1c0654e84be8dc3 0x1ca606883e7134d 0x2b543bac039081d 0x201c4994779862e)) (q (w 0x388417347ad8c2e 0x1fc0708144900f 0x23c1cb80a290fb 0x11c4241879c9123) (w 0x248e11781fe917f 0x6e23884830035 0xb9c17682471c41 0x240c18589769297))) (q (q (w 0xedc70a495d832a 0x25a6123869692c3 0x24c24a9c48712a5 0x121c4d3840f1042) (w 0x5400c82f89043 0x25de18b831306c2 0x307c00c82fd0819 0x26361b08015001e)) (q (w 0xbce17982f50825 0x25d4439838d17d9 0x8ac48542f58832 0x8ae17a8975082a) (w 0xbd60c7818902ed 0x198c2158d15106d 0x334c37289d4871b 0x8aa372c2d31a4e))))) (q (q (q (q (w 0xe32115c911126e 0x25da1c6c42b0096 0x99417a497587ca 0x39244a942f58002) (w 0x120c73d49a78c2e 0x31a514c47113ab 0x28b600086730d36 0xf846fa4a398042)) (q (w 0x9660b3825887c3 0x368c25f8b9917a1 0xefe01483be947f 0x19240d58f030825) (w 0x244449b89e71216 0x25c252dc2d3122e 0x2a45168a7382be 0xb4c37283bf01d6))) (q (q (w 0x2f0a53cc3b70496 0x2a1e13282d314b6 0x7644c683a515f1 0x103c18a8037062e) (w 0x766216840907ca 0x2a76125824f0f7d 0x1d5606680db0ea9 0x272554c06303a9)) (q (w 0x125c76c4ab38116 0x93c3e9808b0146 0x26a437b82e5047a 0x23ec16988f3199e) (w 0x36c08381051112 0x362a55ac0b5019a 0x6040b6811103c2 0x179c2ee841105fa)))) (q (q (q (w 0x10b4038895a83c3 0x784035895a956f 0x10b43cb83e7156e 0x78643182a9156a) (w 0x2ad606680db1da1 0x22240ec89130fa5 0x11e40b688fb11e6 0x2ad43cb83e701ce)) (q (w 0xe6400a4913885a 0x3cc4894ab586e2 0x2eb20f0c86303c2 0x784461491381d6) (w 0xbf417c8cd483c3 0x54007801906c2 0x133c368877d078e 0x5b4332842d08f2))) (q (q (w 0xa120f0c1e1156f 0x19fa541c7951506 0x7844614abd817a 0x2afe18d8cd483c3) (w 0x133c77684d50bc6 0x198c06d81050a2e 0x17c41c686b908f2 0x25ea1c6c42f0096)) (q (w 0x26a46f988b90a2e 0xb9437a86f7122e 0x92c208826505a6 0x12c46082a7107a) (w 0x3ad4285497b885e 0x37cc45c84d70a2e 0x1ccc0d5816b0f92 0x1bec48b89a90f12))))))))) (q (q (q (q (q (q (q (q (w 0xb4c17586f50dee 0x92c4bd815b04ca 0x231c46082a7107a 0x17c4025838d10ae) (w 0x22840f0c1e1085e 0x380c6f9497b805e 0x225c566c24b1593 0x20e444f826505a6)) (q (w 0x198c153804b1a2a 0x229444a897b0862 0x25ee01781e110a6 0x1c8a570c2651be5) (w 0x940cc4af5819a 0xf5c2e88b348333 0x22442228158960b 0x316c76f4445811a))) (q (q (w 0x2c3e1f285ec960f 0x60e0c1818506c2 0x171258cc2b30bd9 0x15a2590c55f041a) (w 0xbf458c4b238ff6 0x64007801503fe 0x12c425484d906c2 0x17bc387861705ee)) (q (w 0x1a0c25881829633 0x32143d6863b1632 0x17bc3878c5b0c2e 0x37cc29c86d48307) (w 0x39ba29cc56d09a6 0x98c29c8be90a42 0xbf417c82ff0bda 0x3c00a8e851d16)))) (q (q (q (w 0x12c456783610032 0x316c2f7861705ee 0x9d229cc18308e2 0x149c50e42db85b6) (w 0xbf42f682db0a72 0x5417f85ef06c2 0x12c400c8617001e 0x60e62d818308e2)) (q (w 0xd8630b82dd0d05 0x18dc5998c6d080d 0x1a0e69686068a73 0x2b665ac876315b1) (w 0x17642ee85ff0a71 0xa6c2e8829e8bff 0x1864622429f9596 0x202c1bd840e9597))) (q (q (w 0xa1258cc6171266 0x6cc5ac4b2799fe 0x130e21684c2966b 0x2d0e0c8830b09c9) (w 0x2d1623884831b79 0x1df4498855d1319 0x11e45998abe931b 0x10b406e8b18957f)) (q (w 0x2b2c4054b4788f2 0x2d3e1eb8d4e9597 0x75c55980630f91 0x4140c785e50d7e) (w 0x215c05a8755020e 0x22e421782a51632 0x2304125861704f2 0x1d564998383107a))))) (q (q (q (q (w 0x26643ec85e11a5d 0x266629085571916 0x335255fc5e3157d 0x330c31d8c6d0bc6) (w 0x2632072c28901ca 0x3924c6c4790942 0x135455f40e588f2 0x341a55fc47904f2)) (q (w 0x13a6215847909d2 0x4dc3fd8dc50b29 0x4de23c89810f5a 0xc3a4c0c6a10ed9) (w 0x24345ed42c18582 0x2dc66f98840861f 0x37025b0c4b116c1 0x368c1d5844d0dde))) (q (q (w 0x2de60af84bf0976 0x2e161d8845d0981 0x75a5c5c23f05d5 0x184273834d0b3e) (w 0xc14734867f0322 0x23c64144e78dde 0x2e5e2698c76971b 0x28225c5c2d51715)) (q (w 0x9540ff4a0980c6 0x2eb61f08a2c9737 0xe4a5d8c20d04c1 0x324a1c9ca030b9a) (w 0x280e17682e7048e 0x3a025a7c0e7169d 0x5125e1c48701c6 0x2dca5e4cbbb18c6)))) (q (q (q (w 0x33ca5e5c0610616 0x38fa5e8c48714aa 0x12fa179c2f307c2 0x207649b8911103a) (w 0x101a5e9c24305d9 0x36c57a4bd598d6 0x2f5e0138a2c95eb 0x235a5edc0e91c61)) (q (w 0x39025eec53319f2 0x31ea5efc5310a66 0x33e45ac86d30452 0x254c3f6422997ba) (w 0x1c824a9c81b02be 0xdc42764bdd8116 0x20da5f5c3cf06ea 0x31aa5f6c0dd085a))) (q (q (w 0x3642044c0981b6 0x177409b84ce981f 0x1ffc58c8b4704f2 0x4de23c86170cb2) (w 0x16262c48f390ff5 0x15bc4e189371bed 0x2d1e24b8e848fff 0x4420fdc1fb058d)) (q (w 0x2dd41464c13967a 0x6440164b758c7a 0x30660548a2c805b 0x218a617c42f0171) (w 0x212446888dd191e 0x26064c08b34986f 0x1f740af82d3149d 0x2352623c83d109a)))))) (q (q (q (q (q (w 0x2782627c8e1191e 0x1fb40c78c5582be 0xb4c6d988bb1192 0x313e1328c47189e) (w 0x20cc631cdb310cd 0x111c6278c6b90b6 0x28742ee85ff1a7a 0x30de61b842f185e)) (q (w 0x212446e898110c5 0x36cc46a4c4f91a2 0x254c6da49819302 0x36ec45d88c905a6) (w 0x17641328c471302 0x34f42238dc518d6 0x17642ee85ff0c72 0x313c2178c2f143a))) (q (q (w 0x23ca617cc370a82 0x1db432b86c71562 0x36cc59a81b311f6 0x234442488dd10c6) (w 0x313e1c9884c986f 0x31c64208c6f908e 0x2a9c59a87631561 0x1d8e6d981b311aa)) (q (w 0x236c53c824b0d2d 0x1d8e3b188bb11c2 0x31c43b18c6310b5 0x30bc61b86550cc2) (w 0x60a3b1c02f0c46 0x12c473d41838cc2 0x1df43308c5b0306 0x14ac2948661085e)))) (q (q (q (w 0xc344e441838ec6 0xe1c6eb430d87be 0x2f3c7458195060a 0x210c2a0855d09c6) (w 0x121c6234a7989a6 0x34ec4984c2f888e 0x1d5c1868a79185e 0xb4c3728e010daa)) (q (w 0x210441f884d09a6 0x289c4be430d84ca 0x1b5436d89370eba 0x9942a08b7114f3) (w 0x254c5274b71831e 0x18e422384871b8a 0x348c3dc49538c6e 0x2dc44a9860912fa))) (q (q (w 0x2324470818f05a6 0x2cd24a9c2651302 0x22e446381b3138a 0x418689531176) (w 0x1984217877d18d6 0x60c3b1852b0a52 0xc363aa880a8307 0x10b423c8abf1a8d)) (q (w 0x22041a089268a57 0x1b1c486878303ae 0x3c5c3b687651386 0x23cc0c7856f0496) (w 0x198c468884911f6 0x2adc21681370a56 0x2adc29441378306 0xd0633185ff0d72))))) (q (q (q (q (w 0x60c23c813711ba 0x4dc1a08862826f 0x23ea09bc18308f2 0xc9458381839a6e) (w 0x4dc152813712ae 0x37046b7867e8683 0x18402f86ff0dd6 0x6cc59a8c070eda)) (q (w 0x221c192824b02be 0x23cc42488d111ce 0x17fe46184eb0fea 0x17fc3aac2a5026d) (w 0x21221a0c1370682 0xc9433086570306 0x137c70a41838682 0x29c43c181d10686))) (q (q (w 0x1db43b589c30d8e 0x92c19281b3166a 0x234442488f3076e 0x4dc15281831186) (w 0xd061d58bfe8307 0x60e0c1875511b9 0x4dc0c18bed0986 0x3944c688368bff)) (q (w 0x60c09b85ff0856 0x1bbc71082e481cb 0x36641d983ad0a8e 0x1e0c3da89270b46) (w 0x1db44e187690dfe 0x23ec125856f1e2e 0x234442488dd11e6 0x199432c888711ce)))) (q (q (q (w 0x3960c180e50cc6 0x4de03186c1097d 0x1fd44be84871045 0x29e40af89370a82) (w 0xb4c13e89e10daa 0x2c1c47d88d104ca 0x21244688863031e 0xece1698a4c8307)) (q (w 0x104c5ff833f1bd1 0xeac48889371432 0x1bd437c86ff0b72 0x2de45cc84bf1b46) (w 0x166c160821f0766 0x272427342c182be 0x24dc50280e91b82 0x2ecc37f86c7121a))) (q (q (w 0x1d443a387450e92 0x111c45f84bb070e 0x221c31182d30582 0x1fd40af882911ce) (w 0x13dc58388fb09d6 0x3940c1884911a2 0xb061328a5a8307 0x218c16086f502f5)) (q (w 0x92c14987f509d6 0x269c3fa417b91e6 0x1c02160c82902be 0x139e30b8def0ada) (w 0xd84175844715d5 0x20a416084e70596 0xb040bd88fa8583 0x14bc47983b70496))))))) (q (q (q (q (q (q (w 0x212446180e50306 0x60e0b28bc282f7 0x23ec0c182930fe9 0x19ba0c1c8491186) (w 0x60e47981830c82 0x24443ae8b050829 0x27cc36a86db052a 0x92c0c78ac904fa)) (q (w 0x234413280d9090e 0x218c14987f511e6 0x212446188f30306 0xee409b418382f6) (w 0x2ffa09bc1610492 0xaa2160c82b0c22 0x43420745a384ee 0xee40318a070602))) (q (q (w 0x2f240ad81670fa6 0x212424380e30586 0x24dc5c582c0821b 0xc1419085b98dfe) (w 0x281c50587510e8a 0x16e43a24305897e 0xbcc11545b98ea2 0x388417386f51222)) (q (w 0x16e45cc86ef06a6 0x62c18283ab0762 0x2344424815f0322 0xd020c5c88711ce) (w 0x2e1425f8b99047e 0x28644b581d71bd2 0x1bd437c86fd126e 0x1bbc403434182be)))) (q (q (q (w 0xeac1d885b91732 0xd045e9815f060a 0x234447388870316 0x23ea0c5c15f1092) (w 0x2f6c51f430585a6 0x1bd437e822b12d6 0x62c030830513f2 0x2124473888709ee)) (q (w 0x4343fa815f11f6 0x195c2d1886301ca 0x230c0bd81830b36 0x5ee28d8a1c821b) (w 0x39408685f10cc2 0xc342588b448307 0x62e30b810d0306 0x8ae0af81610f75))) (q (q (w 0x233c43086930ded 0xc365a9810305da 0x211c1db8a9d09cd 0x2c8c559822b061a) (w 0x364082810705fa 0x268405a80cd01b6 0x9e458c85390a82 0xa940c189330f5a)) (q (w 0x185c072810d085e 0xa4c622422b8316 0x120c25886e10036 0x7ea00dc48708e2) (w 0x18ec58c822b01b2 0x185c0c5801b0f5a 0x43421782a50306 0xbb44b98df28037))))) (q (q (q (q (w 0x364410418b82be 0x92c0c587f903f7 0x235442688f704ca 0x10bc00d88c710ce) (w 0x6e0c1810d054a 0x2b220fdc42f03f5 0xc36169822b84ca 0xa4c3ef43418496)) (q (w 0x1faa29cc34109cf 0x14e629c85b98526 0x63c0af82d303e5 0x14e446788610fe6) (w 0x57c1d984be83e7 0x1f7429cc3b70767 0x60c0fd81f3108e 0x434152801b021a))) (q (q (w 0xa94186885683e7 0x230412581fb9172 0x43400d81f3107a 0x7ec463401b8306) (w 0x60c460824b0caa 0x7ce086801b107a 0x2dd20fdc2d31099 0x178c2f58cf306f6)) (q (w 0xb0c3018b9f081e 0x264a071c48701c6 0x180420e856d05a6 0x1d022ffc5e7076e) (w 0x17fc467886105a6 0x103c1808d3d01c6 0x17fe21780d9090e 0xec439981cb0699)))) (q (q (q (w 0x1c343d88dc30582 0x233c43087950dc6 0x92c11f824311c6 0x38c00084f70bfe) (w 0x364243840f0602 0x2cbc6bf42c1885e 0x1c343c28a410686 0x1e542ffc3b70d7e)) (q (w 0x2a9c55288670496 0x103c2f383010582 0x121c06c80e31a7a 0x10bc32a85f10c46) (w 0xb063ca867481c7 0xa4e55382930ff1 0x2a1a2dcc3410b71 0x16e62dc87f30c02))) (q (q (w 0xa4c2dc84e710c1 0x38e32a862301c6 0x1d4437f81fb05cd 0x211c1db815f097e) (w 0x10742c984b28527 0x3a9c5e88a330c02 0x34f42f185e707ca 0x1ff414987dd01b2)) (q (w 0x1954072841101c6 0x60c0f982a5085e 0x39200dc10d0036 0x6a071c01b071a) (w 0x38c261410d8a56 0x304a086c10d0036 0x1f4c0ec88091da6 0x56c17887f502ba)))))) (q (q (q (q (q (w 0x179c2ee80dd1052 0x60e23c842d128a 0x17740198b3d1011 0x31220f9c9450bce) (w 0x5b40f9811101ce 0x32240c182eb0dea 0x11e407280dd060a 0x196447d852f1052)) (q (w 0x43433288f30496 0x6c21680e31092 0x12d4086865903c2 0x9f2072c0e50036) (w 0xa640758daf032a 0x1bac36f8a311722 0xc1c621410d84ca 0x78621f848a8307))) (q (q (w 0x7ce47183b717bd 0x26da149c51b18c9 0x63c1838ccd0baa 0xe362c28b6485e3) (w 0x12f221fc9ff07ed 0x2174000839116ee 0x12cc168891e8967 0x18a45de85cf0c1a)) (q (w 0x1bf448b891912d6 0x206417686f50dee 0x219c32d88610496 0x20cc0af845f15ae) (w 0x107a259c2a5054e 0x130e37a84bd926e 0xb4c12584e785ca 0x1974333886710c2)))) (q (q (q (w 0x219441984b310ae 0x14ae15282a70fbe 0xa5c297c1ad1c25 0x431481270d1a) (w 0x62448c86f5122e 0x9fc05b827d031a 0xb9437b89a904ca 0x14bc51845b98496)) (q (w 0x405b85b90c1e 0x62413f86f5122e 0x26a4132827d031a 0x16e612582e50dee) (w 0x13bc30585410c4d 0x1fb432e84d70ff2 0x61c2dc87e90fd6 0x2b24300827d176e))) (q (q (w 0x1bdc48c89a904ca 0xb9437a89171baa 0x15b432445b98496 0x1ccc0d5850b0ceb) (w 0x135c32e88fd0d27 0x16e446988c511be 0x99456486010bf6 0x1bd448b8dd5126e)) (q (w 0x16e6295824b05ca 0x1c6c72f84531459 0x1fe233cc0010cf2 0x1fca360c7e90cba) (w 0x23d23a0c7e90cce 0x14ba3aac8c50cce 0x27844f6868d0312 0x49c73881290dea))))) (q (q (q (q (w 0x1a3605e80b704ca 0x1bac36f82af1241 0x278c3d581250362 0x2dc3468b5d15ae) (w 0x1b52092c60b04ca 0x49413f82af897a 0x199c47188f7024b 0x231a25ec2650cba)) (q (w 0x22f4460865b024a 0x16e43a08755097a 0x49629582650002 0x1b7c49b87ab0b39) (w 0x99413f86970daa 0x135c6f844bd8c16 0x4a42a0883f13c2 0x182c5ae862714ee))) (q (q (w 0x3afc0248dae8b3b 0x1bac49b8d270e66 0x2f42ce87ab0f3e 0x1fc442084bd016e) (w 0x199c42688470c16 0x212c3ee883d0cba 0x18041538001024a 0x20f2092c52b04ca)) (q (w 0x9f22cec1fb1a32 0x99437586df05ea 0x2f4c094862c8b73 0x26a464986f70a96) (w 0xbd4489827d0cfe 0x2f42dc87ab04ca 0x1a3616882cd016e 0xc9c4cf83ad068d)))) (q (q (q (w 0x19fc306854900be 0x324c314862d0602 0x61c0c481290f16 0x26a437a827d05da) (w 0x1eac34686e3122e 0x12bc45385b90e2a 0x30405b80bd112a 0xb441328001016a)) (q (w 0x22e412588bd059a 0x12bc45343478dae 0x994000818902ee 0x4ac3164177917a) (w 0x19fc649854b0412 0xb34168800102ee 0x245c36d86d7117a 0xbb436f87ab0daa))) (q (q (w 0xd1c13f89a90dee 0x822095c24b04ca 0x2f5203cc54b00f2 0x22541c384a912ee) (w 0x119c2298465133e 0x5de45e8001088e 0x4c400fc01f03ad 0x1a8c0bb8629055a)) (q (w 0x740c680791926 0x22f416682d10256 0x1b6c56386d71172 0x1b7c3d586dd0d56) (w 0x92c132834704fe 0x193c64040799a32 0x35bc0d988bb09ae 0x12bc453891300f2)))))))) (q (q (q (q (q (w 0xd1c13f86d5122e 0x231446086d71172 0x994152865b1a32 0x167416986c10a56) (w 0xa9c3018601024a 0x4ae24b897680f3 0x26fc1fd8177914a 0x82618080b715ba)) (q (w 0x4c403d818d003d 0x2b7436d86ab158e 0x11ac204401f84fe 0x304452897707ca) (w 0x824156801f016a 0x360c36a401f8b9a 0x238413e81b3008a 0x99427a8cbb030e))) (q (q (w 0x5743d1817680f7 0x1e041c3807b003e 0x431485cb0c1a 0x1b5c46a824b04ca) (w 0x23dc2a4854b0a82 0x13b42f38406803f 0x1e0445283870256 0x4223845308ca)) (q (w 0x22da03dc54111ee 0x1b7c13f868d093a 0x7c3d581318dd6 0x324c34c86a300f6) (w 0xb4413280010a96 0x1b5c46a88ef059a 0x4c200fc2d311ee 0xb4c47782650002)))) (q (q (q (w 0x103c604840680f7 0x4c4250812a8263 0x18b42238465114a 0x235400f807b0f56) (w 0x23f433388f70dae 0x1b042ce8079118e 0x180c153812505a6 0x7e29582a50c02)) (q (w 0x154203cc24b0315 0x1640e0407b86d6 0xada092c50b0a12 0x26c2095c5d90bbe) (w 0x169a098c18d0612 0x8e416f41779dde 0x214c01788548413 0xade4868bce855b))) (q (q (w 0x2272184c307179d 0x144a1a3c8af005e 0x17645bd43ad8bce 0x19222a8c63708cf) (w 0x2e0c471459d8aea 0x18f430b866e8b4f 0x145c28445df8c7e 0x373a346c5f109ae)) (q (w 0x1c82355ccf100b2 0x1b062b685830c8a 0x14fa3a0c6671a21 0x155229fc2d30c16) (w 0x13c21c8c3910eee 0xf7c38d45558a2e 0x24441c7841510e6 0x1f3c48e87450a92))))) (q (q (q (q (w 0x35fa1c7c3b70c16 0x148461947639962 0x205c28b8eea8eef 0x5fc0f786230dae) (w 0x36ba0f7c825030a 0x1e8e02480a9004e 0x289413f81c70442 0x1bac36f82e51a4e)) (q (w 0x364436087b90dfe 0x3400b82d304ca 0x206c30588050026 0x206c287850b1636) (w 0x17cc0fa81850302 0xa9c3fe41c79062 0x71c6c881b30d83 0x3400b82a50ee2))) (q (q (w 0x71e25788310026 0x149c38c8f3d0e2d 0x5c3f887230a42 0x1eee4028013001a) (w 0x146c28f81ef0e2d 0x3400b87bb1036 0xa9440047bb8026 0x12bc41881c70f76)) (q (w 0xa941868770838f 0xa9c38b88250496 0x1eee00b8013001a 0x7d40c082531625) (w 0x3754265892684a7 0xedc12987530ade 0xb4c009800d002e 0x1402129c8251062)))) (q (w 0x1da43c481d51652 0x6cc6ea86e7158e 0x198c68a87530ade 0x1eec40b82531026) (w 0xb4c21488250496 0x1c5c15287711062 0x5c009800d054e 0x4a7))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,67),(1,4685968444012920029216),(2,1860043277530087462),(3,767548818697306953360269688836),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,9335079445171671466071),(15,1157563659410702432),(22,1072086601907026440054445768709),(23,16979255381),(29,116562259910788),(33,69825900986415),(34,279808000370424893023302664236),(37,1139547611097522392),(38,103374078441400680801665031),(42,74357498236005667501695111),(58,9335174030110769184956),(60,34155881083294467783729181),(61,13429734148748914237484),(75,9076838540038198648975),(85,1270064574820999191),(88,616568497283720817802066059390),(92,1148557009912398040),(98,1918587496001439842308),(105,959366236768223379),(113,9335174022962869502039),(114,1139536064345866327),(118,11438233373679492153362),(129,62128916865056),(134,8782535928677774487155115175559208),(138,1139540462862303411),(143,66196437058138960729112723),(146,74357719601440902301991080),(149,1112493574183149725),(152,25692699171557229121929221),(155,53329065705489),(164,53331683049489),(168,34155733378734739530481672),(187,11843318662559812943920),(188,633902075796053850299794063534),(189,9445854497302611026133),(190,218259904036963),(193,15385147569556373119061),(197,30528955852337957577236509),(203,10773132750418941878293),(204,10773348923201055662093),(210,810742502202318980),(211,1026915284316102788),(212,1026919682362613892),(215,2150190453584585897409895756611588),(221,92915846799445),(224,95668787273862),(225,126455515512999),(227,136903627399293),(231,224307217989731),(236,68010194880070014773371013),(237,572004987136548886),(238,1842034377115516977),(239,4990042280206309504228330138943636),(240,9298167940976408625307),(244,138554573168781),(245,262474118076930293647676858374),(247,75264487748587179219525673),(249,202326246514785),(252,227056064061478),(253,139649251532840),(254,170981641928745),(255,102266259734690),(256,508960090381336593),(260,139654017310906),(268,8744747577974843482260),(269,6247229765881803170348101124898822),(273,1396143375564267558),(274,108202661339683947062591529),(275,10847144917140509089798),(276,487322567291523635773375323645597236953154),(277,454897650782044201),(282,13209201878897367883817),(294,72845344589573134576918664),(297,9372085537055482503331),(300,76472675441733133644497041),(307,24764211310),(314,102266662445202),(316,77380587633869427754893521),(317,169328347742228),(321,128150748948012475185659933),(327,2695489),(328,572025878663061589),(329,1148554810352263384),(335,3800421130838011592726),(336,4169428084750989729800),(341,1860040527677186086),(342,1139528367697461300),(343,20737679485),(346,1135011022027194523),(347,1878060425154437188),(352,3726548576804270317600),(356,5111711970865893116038532394287244),(359,1148554809681158351),(364,572024229797994543),(365,1148522920420991122),(369,169878707634208),(372,7969714098256210960517),(375,311994441502579288907440308268),(376,3726683702385613021204),(377,1842160269921542148),(378,51509734987502575367690101888523583492),(379,1148557009375518910),(380,887298196832829572),(381,896305396087570564),(382,950348591616016516),(383,124804368744580),(386,17047683135),(388,1603340847884836949),(390,572012681570418729),(391,1878125846431834148),(392,11953940565911115702276),(396,116561924366468),(397,125358017388676),(398,125358554259588),(405,262474421489161483201370275844),(406,463918595878305799),(407,12027736550504854511622),(411,2924855),(412,126457663250566),(416,572019281861451817),(419,9335034403677772824780),(424,633901772789696058665725083805),(425,15053020595190753755202),(427,923326993851793540),(429,932334193106534532),(431,986377388634980484),(432,9445881522747256332450),(435,1139514620446482479),(439,1544791301735039014),(452,1819512527802212393),(453,1612345298024800335),(454,74357830281905344760897734),(455,21104030014092484932949389587249283076),(456,307042076882518952194490089516),(457,69826572509271),(470,9076870067984168173734),(473,69825498578973),(479,4169401036213244305413),(489,131956429430928),(490,1071984270166769830),(496,22951944211),(502,981902380739747986),(526,9187550532977523703905),(527,25636626557),(540,3449173),(543,12545173129390964776980),(546,42207532655818064223487422742362464392),(552,9371756723147742289941),(561,1387137825644060713),(563,1130522268155822230),(564,1531279404482338836),(567,1013431426018943123),(582,1135030266232471708),(584,193520556310545),(601,9482747918919911505949),(606,4686036006802215575572),(609,21542985853),(611,3800421137436423733286),(612,837766848812695697),(618,9445872495206566863053),(620,15436906723),(627,69827377479728),(628,77380587629359780612186260),(629,1153060607123431581),(637,1612349146650951731),(638,1612356293946564646),(642,972895731307806868),(643,562996686222671901),(646,1026939476591943827),(648,1148557009912176828),(652,1153060608063275196),(658,131957302001805),(661,1157563659410702388),(663,262463237744544753136515039236),(666,1035890043883544624),(667,98966181019700),(668,69826572460061),(669,1531279404348096532),(670,572025879535607895),(671,572025879736918064),(680,633901773380059439514267467926),(681,13429788193594314162220),(682,9187519006130528878756),(685,8892375604550803300525),(692,77078356174462170833584300),(693,1135039063399170220),(702,8412526031313100775445),(703,13503584177088541343790),(704,13503584176538181550126),(708,42540468506036745328135733324925010076),(710,1085497268072390820),(714,633902378470275652120437309614),(715,1144046262788145326),(716,1144045712428351662),(718,1720444884227842110),(719,37480722203630075017445425),(721,16644374581),(723,202326246514736),(726,77380661434351571055165597),(732,8782545827965778431834245048713220),(733,9335174021313266614324),(740,9445746396616225063069),(747,571991241093677076),(751,76473708756679523212951740),(754,1878056573507805204),(766,4686022496006085001264),(767,566270737003108190863321081952349697998889),(778,20871364656),(783,1148555905367113890),(784,1144052860663316666),(789,940872212773703600151911235604),(793,24764211307),(794,7859114702455671259283),(805,762603104460553606615871422470),(806,4169428084752466501714),(825,1751936540138848260),(826,210022760964158),(827,1769950938648330244),(828,2535563671855190644012429787316228),(829,563000536660877332),(830,1751958533056086060),(831,1823994134176776196),(832,1842008532686258180),(833,5192923331459230677564811543740584),(834,1878069770264682516),(835,3579082725450534387744),(836,463918595072925718),(837,1148554810352263394),(838,1121527164602982598),(839,508966136889983024),(840,628924319453546936595252944936),(841,7748648065776793273723950184513589),(843,69822545526804),(844,3318029),(846,3252501),(847,3186967),(848,238051045842985),(849,3318043),(850,3350811),(851,3416349),(852,227796987340456418969676578828),(853,1148550411634647175),(854,3547421),(857,3252517),(858,1116972981668618372),(859,32039670540121858879045636),(860,9335174032859749687509),(864,16711442472),(865,32644723813277031559643172),(866,633901772974213053844477607988),(867,3547433),(868,15385134030717125541914),(869,14352044320389790793794),(870,1783483730447679532),(871,1819512527466643500),(872,9445746396616225054880),(873,14499618272979467206722),(875,563012082606710825),(876,631424684523288059518985633960),(879,3547445),(880,9335047913926496157736),(882,69824827269142),(885,3547447),(886,1918587497101152796676),(887,14942340130748496445506),(888,9224493560170953719986),(889,80273342496875),(895,3547457),(896,4169459609949052469280),(897,3252549),(898,2990405),(903,1148557009711145135),(904,3481929),(905,3800470670435120627720),(907,756685010740740136),(908,1026900988382969956),(909,14610298737421724516418),(910,954843394345042004),(911,1134987379439861884),(912,1143994578694602878),(913,1080944183911415920),(914,34156213174254881670037540),(916,1139529467276009619),(917,419245490143150343068998153411226543398932),(919,562996686088282132),(921,170432825565222),(923,3449175),(925,62128917037073),(927,1711436586065633325),(928,1121528813870391512),(929,963850593599782998),(934,436899746758918176),(935,13208440781556264263750),(937,1035908187637710950),(938,9482761497890326970464),(940,15385071001765033975876),(941,3449189),(942,3481957),(945,34156213151733582917926950),(947,3449191),(948,3481959),(952,810728206269186100),(954,8117540287062857785477),(955,616566985794377865346520776836),(956,70126147164368727669645445),(958,9445872508950864920789),(960,309519165997544756919495245870),(964,3481969),(965,940903648830014760769889140861),(968,1860053722890649650),(969,9445872513899338244253),(970,1878056574514536489),(971,9335065929974743187604),(972,6247244621162274576897000062631940),(973,279807395833728110513388732462),(974,136354073264332),(976,3579060207452397240342),(977,252559716987521837670137520149),(982,1153061709319733421),(983,238054401359922),(990,9187514495383337353363),(993,15054263609028738867262),(999,193521630584924),(1004,76473745654667421699965096),(1005,572025877991768086),(1008,1062977070777794597),(1009,77380144857964065217847501),(1016,4686036006804967145525),(1021,860291444757594268),(1023,15237582624166085582910),(1025,563017030140428317),(1030,307042076661112988414421516332),(1032,563017030140674077),(1034,623994625845600194305648066696),(1036,563012082002665504),(1038,124834577955048838641868832),(1043,1032519071120181582840877195332),(1047,123314344747336099095494722),(1051,633901773527669425848832401556),(1058,169328750534692),(1064,959359089606967336),(1071,170428463538214),(1077,1657393389933207569),(1079,1035926876180766772),(1083,8855473082259450224692),(1085,1144039658134085701),(1086,66498779238544706290983045),(1087,1531274456680013892),(1088,13134545706772720951337),(1090,42540427933789595742189732397735125202),(1092,136349240836228),(1094,1585320400853270557),(1096,932341890627543176),(1102,981901280825409620),(1111,981902380337037398),(1119,1139547059999383758),(1126,1720444884832018511),(1132,1531292599561445461),(1138,2150098843603384418180325745795078),(1140,8449599696438547423365),(1142,1148531168368721960),(1144,4686036006804967112752),(1151,188023401275474),(1152,1540287703248683087),(1153,11363649242107861958661),(1154,76473745654672370307825840),(1155,210015244755006),(1156,188022327517206),(1157,210015244410942),(1158,3416421),(1159,572019281995743270),(1160,3383639),(1161,1396163716596441095),(1162,56630687637526),(1163,3383607),(1164,3416445),(1165,563012082338471968),(1169,860289795288826018),(1170,25636626491),(1171,1657386792661942313),(1172,4612235513113439019090),(1173,136348636864561),(1174,123708749807668),(1175,37783433354955438108090450),(1176,77380587570808037050065044),(1178,1531274456680013844),(1179,3383679),(1180,8523849820),(1181,6936791011218812985484),(1182,116558367064148),(1183,3121521),(1184,1148557009912430812),(1185,8707854093673433104436),(1187,3579082728200118861844),(1188,3121473),(1189,14906410433264648798240),(1190,77380587593326032367927453),(1191,77380144799410672119685280),(1192,3137889),(1194,1144007222541082709),(1196,426024),(1197,1013428673481703560),(1198,13135468944695324999685),(1199,169882936098908),(1200,1657386792527863849),(1201,13135613059886018633764),(1202,3416405),(1203,32038969473756369778688004),(1204,572019278640160788),(1205,3514721),(1206,2892097),(1207,1391671665398423588),(1208,436893148481191968),(1210,1031441426817859781),(1211,1031444175731146949),(1212,12080021544),(1213,9372085527155850346583),(1214,25636626554),(1215,3137857),(1217,2629943),(1218,855770251199168654),(1219,10469310492),(1220,81919253839900),(1221,227053312294950),(1223,136905774579798),(1224,756686656652083240),(1226,3023207),(1227,136349441753140),(1228,77380587629366377950445736),(1229,1153060608666992819),(1230,1144013821154672724),(1231,262470492037476332793191841836),(1233,175934678630432),(1234,972863841242349704),(1236,3416373),(1237,9445872508949925167261),(1238,4612068869479248314397),(1239,1445712109395943465),(1240,25692699239112873404039188),(1241,9371648620261259255829),(1242,15681592505930850148393),(1244,9445872513899808006341),(1245,1333140808999944228),(1246,29319845709414273399390228),(1247,3514709),(1248,8302007697010540576904),(1249,3383655),(1251,139654687866920),(1252,210015244476478),(1253,5132024103121443089840328007811204),(1254,1878047778421514260),(1255,9445746394416664543325),(1256,562997787881807901),(1257,1531305793096949842),(1258,76472712533407705503006772),(1259,10134519894),(1260,34088417542176),(1261,3121509),(1262,4169419053360532946964),(1263,210564866326636),(1264,279252317310844960),(1265,572025878327214118),(1266,136903425425460),(1267,170432825540646),(1268,27649359904),(1269,14020088513050473963612),(1270,69822344118304),(1271,572025878327312416),(1272,1121513419298078901),(1273,4169419053361137000486),(1274,1445681871416770568),(1275,628941247698974383220416757902),(1276,175928370511901),(1277,37783433305389451108974621),(1278,572010482345754653),(1280,572025877991956550),(1281,1819630178902294560),(1282,3449161),(1284,29319845686890775892459537),(1285,436893149017931784),(1286,572024227046506534),(1287,16644841676),(1288,51509735027119074365772026651791638532),(1289,76171182117838041390874820),(1290,936835043887792261),(1291,1139514621721690274),(1292,3449129),(1293,163281033904164),(1294,1153058410315186389),(1295,229256563998812),(1296,194072191909980),(1297,623994323909329235074650570885),(1298,20669964324),(1299,1603349094557589540),(1300,9335047913926496256052),(1301,8117414171977224265868),(1302,3099179116718851145732),(1303,13209264933140576059430),(1304,170428463489062),(1305,1139514621251829917),(1306,13134536697924198768681),(1307,4686022487209253781536),(1308,3099179116718851170310),(1309,3514711),(1310,1153058410315186391),(1313,77380587593332631719485585),(1314,5132024103121443089840328007811207),(1315,9335160511064878760114),(1316,4169450602750603296816),(1317,4612172460519632535584),(1318,23689936928),(1319,53332488470560),(1320,3579082729299630407712),(1321,188022327517254),(1322,594282856124500891624589729940),(1323,175924612169745),(1324,279252317310812180),(1326,563017030140919840),(1327,9445818464106941382829),(1328,1153058409375523029),(1329,14362927238),(1330,11879637126),(1331,176480005865580),(1332,1333127614860410888),(1333,4169401048307872350216),(1334,391858250913726486),(1335,1711436586065731629),(1336,3514697),(1337,436893148481191965),(1338,2951794330158475034632),(1339,1711436586065731685),(1341,1531279404817883156),(1342,1531279404817883218),(1343,463926291117547561),(1344,609138741206458775317888958597),(1345,8458527442285836392602038306152484),(1346,1026919676791791668),(1348,15385147574503101579341),(1349,3579082725450399875080),(1350,1044961022798503973),(1351,13208440776058035019817),(1352,1121517267924459677),(1353,4612194980717128228946),(1354,851279847053607069),(1355,5192923328738667914020240177209492),(1356,14021056788618216644676),(1357,1878069770600489028),(1358,92368641335345),(1359,34156139337732942207516704),(1360,34155881083315910609518624),(1361,1477236208819634246),(1363,1157562001888608368),(1364,1333091880732508177),(1365,29319587432472643843104788),(1366,34155733486841473364394004),(1367,623989487689483388551901577412),(1368,10920981453922841731110),(1369,7674566190327542120583),(1370,1076480171736342663),(1371,139104395993301),(1372,6493974575108024533128),(1373,9335097462319832473764),(1374,122406174444905658178486278),(1375,633901773527669425848832401617),(1376,210015244238899),(1377,12544222866021097775172),(1378,1873523836016967716),(1379,3481897),(1380,3726521555206640369705),(1381,633901773527669423099382169712),(1382,4169419058309140725801),(1383,9445881522749001547966),(1384,117661570228358),(1385,972894631594008597),(1386,8560320698775009263749),(1387,69827377725472),(1388,31133566489221897969254408),(1389,208915598639155),(1390,1927609366165757972),(1391,972863841108107399),(1392,169331569106985),(1393,169333045501972),(1394,9445818464106941358256),(1395,436899744141541393),(1396,594278926303732229409510375560),(1398,3579082725449997352992),(1399,1153058409375654104),(1400,8560320698774472663204),(1401,3579060210201176481821),(1402,1080981018557595760),(1403,37783433323425291303231529),(1404,7674566190327676371077),(1405,7674732831760427630725),(1406,139654687866932),(1407,8117553784115428565140),(1408,138549270642716),(1409,594278926303732231058777817224),(1411,9445881522749135790293),(1412,1477242804882251784),(1413,8892267488468502978696),(1414,1720444884832100455),(1415,9224480046622621474994),(1416,1616862093402554430),(1417,1121523316177813670),(1418,66497856833787026402869393),(1419,631419243840446821342454792354),(1421,1144046262788087982),(1422,66497856833789775383339156),(1423,314470321470415540720478142508),(1424,77380587593335930254500013),(1426,508966136084504593),(1427,196266382622740),(1429,77379554463061318959366301),(1430,9076870067985173766183),(1432,972895727750643848),(1433,990910679573217413),(1434,1612345298226176041),(1435,9445872513900143747260),(1436,8855473099851636269140),(1437,1080981565830127687),(1438,9076843046387410083975),(1439,1603411766250586148),(1440,9445881518900173889726),(1441,1603336999258103813),(1443,1035951623179436134),(1444,9372026932528314458153),(1445,9445881521099733713007),(1446,572017629976723488),(1447,1540347081171722327),(1448,1612345298024325127),(1449,131951059410985),(1450,9445872506201682968733),(1451,66497856797758229383905413),(1452,1612345298226176038),(1453,1080961229026295973),(1454,208915733127260),(1455,9298239956233342033961),(1456,140203169251430),(1457,562996688168853533),(1459,9076838540037124833391),(1460,572025880340955198),(1461,1720444885033402430),(1462,1130533264211607716),(1463,1135032458745126981),(1465,1477242806694608904),(1467,123314603042287727034376258),(1468,106397278519729432731918365),(1470,1612349146651205673),(1471,9408654724793481052317),(1472,175929444081696),(1474,1585320400316006429),(1475,968371786755506323),(1476,118209647976595),(1478,515045625780947561594479673489),(1479,4685909893919564873760),(1480,170430141284371),(1481,1531277205727518788),(1482,1148554258851414220),(1483,108211847827263496127111200),(1484,1585320401255530525),(1485,8892168410377017901201),(1486,1612345298024710185),(1488,9445854485756329459869),(1489,16644759756),(1490,13208440776058035019846),(1491,22079209504),(1492,170432557203494),(1493,4259921471595760309233238658562033923588997164),(1494,103366367688837383170605060),(1495,1144034165945630846),(1496,1080967826297438376),(1498,170434436153382),(1500,1711437685778686053),(1501,564567156693471044646867304605),(1502,208915598639163),(1503,136353871487108),(1504,17114792032),(1506,5132024103121443089840328007811219),(1507,307042983687519092713074475052),(1509,12101573074643205824517),(1510,138552894537852),(1511,1603340847884836932),(1515,3099219652963989602310),(1516,1612345298225651719),(1517,1787976885251268612),(1518,9371603594714238976126),(1520,14021128846213328445508),(1521,1477234009393643528),(1522,108312969494662),(1523,1333088032240345093),(1524,1026940575633997924),(1525,72544109497576526230200526),(1527,210015244632123),(1528,8892262985418631422092),(1529,1148557009375428796),(1530,1819512527466668073),(1531,69827176153120),(1532,2287612460464636952584),(1533,1771099122801142136840),(1534,29058646048),(1536,277331515939669825596911108140),(1537,1139547059999326365),(1538,1139540462862303419),(1541,3800484180132679155720),(1542,116561924366471),(1543,990910679573217437),(1544,8412688192243149996164),(1546,11363649242107862130708),(1547,9445872508951535780027),(1548,3099179117818564100100),(1549,107606942186586264648056868),(1550,572025878663102496),(1551,1026940575633998021),(1552,68916815471344631917691028),(1553,2941239),(1554,69823149596710),(1555,121510263562405),(1556,1535794549719973938),(1557,118211728097364),(1558,1121517267924459668),(1560,53332488355872),(1562,1148557009912430780),(1564,13577366650332836921392),(1565,1585335794821406752),(1566,193522435891229),(1567,436886549397905416),(1568,9445881518900173586555),(1570,1080983771162443888),(1573,74357498236005667501834374),(1574,1589821251701473300),(1575,9371702656311170359336),(1576,3579082728200118468628),(1577,1144052860663341242),(1578,3578947602616963858461),(1579,5192928282312693481398185753854097),(1580,66498484090639526938181777),(1581,9445881522748665798861),(1582,8892267488468502978700),(1583,140200551743650),(1584,6493974569610130817159),(1586,1148554810352271576),(1587,193520556695584),(1588,1603350193599430733),(1590,130307430326404),(1591,9372026945720910798888),(1593,170431214927919),(1594,1396172512689307655),(1596,180333934338116),(1598,1117012568382750917),(1599,8412683654553561759844),(1600,9408961004756541432034),(1602,1148557009375502556),(1603,92369111253032),(1604,9335065929974743072916),(1605,9445872513900143747292),(1606,5192923331761425261500518847054021),(1607,486445391383273513),(1608,15827720793143261036564),(1609,222108462866476),(1610,188024743452694),(1611,3579082729299630096406),(1612,3800466178931396591648),(1613,69827377725502),(1614,572025878662856733),(1615,119687567256963715040862274),(1616,508966138031079441),(1617,15436669062),(1618,74357424381469331744276614),(1620,1720444884228038718),(1621,34156213124709237045723168),(1622,4612122918174616453142),(1623,62870636653085369849487496),(1626,463926293131092053),(1628,4612149942521160179750),(1629,1121526065091354820),(1630,50781046356990708696547462),(1631,9076770979996407218326),(1632,1121527164602982497),(1635,57128128270896396512624776),(1637,4612122917624860639254),(1638,30528992813381748808515604),(1639,20669964308),(1641,23019380758),(1642,9335065929974743187652),(1643,1121517267790217349),(1644,572025879736639541),(1645,98967322140813),(1646,193520556802077),(1647,187470289715220),(1649,77077913146324988097437841),(1651,66498483964537087903039633),(1652,1387155418031472669),(1653,8523368657784919343254),(1654,69827377381414),(1656,1148550411634647238),(1657,9335178530960543547549),(1659,238047824592916),(1660,1612349146651205719),(1661,9408924972660920205478),(1662,9445854497302006997205),(1664,9076770979996205965462),(1666,9335174015816044224660),(1668,972894631594926228),(1670,34088216166422),(1671,1441205211233591313),(1672,1153058409979633880),(1673,210015244730478),(1674,1153058409308528856),(1675,8302007727800557535380),(1676,1148554809748234456),(1677,71335183677961894102401192),(1678,1121528813937500375),(1679,9335137996365948010660),(1680,71637304344289428509073540),(1681,238047824592932),(1682,170432825540630),(1683,170432825565206),(1684,227054990303302),(1686,76473745681695617137934504),(1688,1121528264248836324),(1690,197370861019174),(1692,1144032512986611838),(1694,1139529467276443805),(1695,139102651064477),(1696,1878068121400131637),(1697,226502952501284),(1698,76473265944715673285705885),(1700,990910679572709523),(1701,15089819494550180372486),(1702,972865490509692949),(1704,972865490375475223),(1707,3800484190578643615766),(1708,8855432568010047725680),(1709,202317723713553),(1710,972863841108033671),(1711,1585320401322958917),(1712,8449626711987856973988),(1713,14564368470),(1714,15385147558008279416877),(1715,1720563082667417622),(1717,237503035449436),(1718,1603336999258464292),(1719,170430141087763),(1720,8892344050210917433480),(1721,12544348973408069525524),(1724,13503584176538181550119),(1725,188022327517263),(1726,68916889244808478203216004),(1727,1657386792662081584),(1730,193520556802065),(1731,170977615298596),(1732,131406002446470),(1734,1130524467044843668),(1735,114861087508182335874703396),(1736,69827377405990),(1737,26296571781038489540403204),(1739,1657386790648406055),(1742,126457663250575),(1743,1860055372158091323),(1744,1022438075987951764),(1746,9335174030110970544343),(1747,136903760986196),(1748,9482747966750479745108),(1749,1121528263174127700),(1750,136349979156614),(1751,252559716987521837668862312452),(1752,391858250913751047),(1753,69825901289513),(1756,4685981961959768571952),(1757,136905774579814),(1758,1008926177124515936),(1759,262470492037476332790507159556),(1761,1477234009930588228),(1762,103915929854108),(1765,1720444885033427047),(1766,117661570228361),(1767,1148550411634647206),(1768,10920927384338698674184),(1769,9076870068535266394247),(1770,1396172513494868009),(1771,262470492369526738817313333252),(1774,1612349146651090995),(1775,202866405638224),(1776,27984830500),(1777,163284255154217),(1779,3800484193329906098217),(1780,1333121018059104264),(1781,1955580078185611821064),(1782,454892702644117512),(1783,9445881521099197178046),(1785,1387164214124494889),(1788,4990062092083231716573771790172182),(1791,13577375657532226019376),(1792,1860056472005304382),(1794,27717001338),(1796,8523849776),(1798,13134545706773861802025),(1799,107607384908447333017559072),(1802,1657386792527724585),(1803,175929444253737),(1804,14647106653327127003140),(1805,208915598770235),(1806,175929444253741),(1807,12986944723789992796192),(1809,15385147574503235821645),(1810,762603103169222970812420751366),(1811,8117540287059636330629),(1812,170435509993494),(1813,3726679202636424167504),(1814,1585320401323032605),(1815,227056064061481),(1817,11807312357147015454757),(1818,12545173132139743846429),(1819,15976758422209103831069),(1820,119989023840511190087385094),(1822,17614319690372888063741565640026431525),(1826,25502392427),(1827,1387164214124453908),(1828,1153061709319823535),(1832,1387137825308483604),(1833,10920792285145970581542),(1836,1720444884227702831),(1837,7305658333200229924999),(1838,125359426093156),(1840,175925081989143),(1841,66497561474192870334038068),(1845,1612349146650951721),(1846,1085497268072390852),(1847,626467786025566774630070681732),(1850,138548599619708),(1852,32039855025580842439712786),(1853,981897982156111924),(1854,1477234008655208465),(1855,1878056576125411410),(1857,1135026966690889852),(1858,1035947774888738918),(1859,9408979013656687059101),(1861,981897982156013608),(1863,59243416400319521383055493),(1864,14020912673430140526628),(1865,8782530966338594028248931724574726),(1866,13577312604387119980577),(1867,188022327492615),(1868,1603338098971279396),(1871,10805313564),(1872,10804756496),(1873,77380587570808034231074973),(1874,1121528814003601508),(1876,13134644792563807584292),(1877,6494042131851214160008),(1878,14315123785353289572356),(1879,7010550964266418225297),(1880,140202766598240),(1881,1387164214124494893),(1884,9371648620262064889941),(1885,9445881522749001294014),(1886,32039855016569794759639046),(1887,14093884496544566591535),(1889,8117553768722064375948),(1890,7748194936498077199857503061884972),(1892,75264155684703894810968198),(1893,5152341178370962201361576002699430),(1894,1148557009912299708),(1897,16644235396),(1899,1117016417478754461),(1900,1117016417277452433),(1901,77380144799410672119316625),(1903,17114792140),(1907,4169419077552741957661),(1908,1026903737162039396),(1913,609138741206458775317888958598),(1914,30528513261094473547677716),(1915,37783101282035265012547652),(1916,2515296122367639844610651296153604),(1918,202864056467488),(1919,4685981954812272042052),(1920,1384500),(1922,9150657044827889516646),(1923,623994323909329235074583462020),(1927,9335065932723052249140),(1928,572025877991956559),(1929,1153060607593504956),(1932,1116978476005171285),(1933,1400676115739484201),(1934,16644841598),(1937,139648111247486),(1941,8892407130847169839230),(1942,1477219165248200709),(1949,227062506512466),(1950,572013784303312937),(1953,8523137056),(1955,810742502202318983),(1956,71335183677961894102442152),(1957,1139540462795194525),(1961,945824577910272768729101647916)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2749243 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14843a98a7f0e31 0x1c5c1298da50096 0x20b41528771054e 0x12bc41882d3038e) (w 0x4c00680170852 0x37546118b34838f 0x3a403085b884a7 0x2b6416882cd0eda)) (q (w 0x6cc1298b351aae 0x207c153871704ca 0xa943b881c7101e 0x132e00b800d0026) (w 0x1406285858515a1 0x206c2f8851b0a1e 0x71c0c281810996 0x2c4a265c0131052))) (q (q (w 0x60400985f10a02 0x1c5a280c1850a42 0x319415388311b66 0x3400b8319085e) (w 0x13c4277837b0026 0x1d4c0c2817f0a42 0x203c26588170a02 0x340098829038e)) (q (w 0x18546ea417f802e 0x92c41482a50ee2 0x2094009800d002e 0x19542ca44cb82fe) (w 0x2f6c14f45018bde 0x744231818d0d9a 0x207c40286bd0daa 0xb3416881b304ca)))) (q (q (q (w 0x92c26581f9064a 0x203c0bf88250366 0x20a41528771038e 0x1b04009800d002e) (w 0x4c76444cb9052 0x3b2a30ac1850302 0x38c28b8b130172 0x20b4017871d085e)) (q (w 0x17c430a871703de 0x1dc40bf84cb1036 0x20a40e3880f054a 0x5c0fa81850302) (w 0x1632009c013001a 0x17c35b40178aae 0x103c223862c82ff 0xd0a0c0c30109be))) (q (q (w 0x29520c2c38b0646 0x12245f9863d0ac2 0x2ec0618006838f 0x2ec71c41ef84ca) (w 0xe2e77e8d7e83eb 0x1b6a265cc4d0971 0x103a30ac6d5136a 0x10a444446c188f6)) (q (w 0x4c17e82fb0842 0x1eec2f988888f77 0x18a23ddc41113ae 0x9946864805889e) (w 0x142411b8596900f 0x108c20542378a1e 0xe4c25187208a1f 0xd6c3dd88af1b7a))))) (q (q (q (q (w 0x2026009835f06ae 0x2c72405c1bb0e2d 0x115c32648138426 0x22bc1ec802f0e3e) (w 0xd7c1ab835b0f76 0x202a404c8090026 0xbc38f86f30dae 0xd5c1ad87bb115e)) (q (w 0xa943b8801306be 0x2fa428b8a128de7 0x166c40487530de6 0x22bc01782f905fe) (w 0xd7c1ab835b0f76 0x377413f46f38026 0x1eac3cf86df1386 0x1c84305856f0c52))) (q (q (w 0x284c28b87530946 0x2d438f86d717d2 0x101c2058cd5088e 0xbe417f859b0856) (w 0xd6c3dd88af05fa 0x1dc4009835f06ae 0x1c5c379871d054a 0x1b5c38f4809854e)) (q (w 0x8dc28b871901ca 0x1c841c987530be2 0x1dc417d82ff0b36 0x1c5c379871d054a) (w 0xd6c3dd88af054e 0x202e009835f06ae 0x188c40dc42f155d 0x1c7440482fd05f2)))) (q (q (q (w 0x4c1af83570de6 0x14040fb82749013 0x39bc2f6851705b6 0x202438f80e50c2e) (w 0x1c74153880b0bde 0xbfc2cd82a50de6 0x1eec45782fd05f2 0x4c1af835706b6)) (q (w 0x1b0621686c085b7 0x2c3a16dc2db1111 0x2464748461d8c3a 0x1d443a386df0de7) (w 0x246456d8df28e3b 0x58452b48099352 0x1bce4d486f29017 0x2eba40fc5cb0c51))) (q (q (w 0x23f2410c3c30792 0x20da411c02f08ae 0x181a274c42b09d2 0x17742f1837b191a) (w 0x2096204840f1262 0x20a64b2890d1835 0x5e21c6c3310719 0x5e60f6820b042e)) (q (w 0x23ea415c24b1afd 0x92c6f5482d95fa 0x2a9a41bc66711ee 0xf43ba48739702) (w 0x5e629081788eeb 0x247604783c50139 0x26a48fc815001d 0x28921cdc0a50736)))))) (q (q (q (q (q (w 0x92c0e84921830e 0x2b1c0bc88f71267 0x23840d989210db6 0x10bc42681871a2a) (w 0x5e613b81a50352 0x44404d80cd17b9 0x1f5c4dd892182d6 0x1bdc14d880b01ce)) (q (w 0x1b6c4d48917158e 0x21340d98a250daa 0x37324a2c265085e 0xe8c6258977094e) (w 0x1bda4a9c4d7167a 0x24843eb880b1bc2 0x17ec217884d12a6 0x32ec7918cc10c02))) (q (q (w 0x8540bc894511c2 0x6a40d2820b042e 0x1f5a0d4c277030e 0x17ee0ad816b15ce) (w 0x121c242891f0cd9 0x57c0b087f90fae 0x17ec6a8491f896a 0xf5c223891f192e)) (q (w 0x102c1f188b707ca 0xa7a48fc0db085e 0x23f24a2c1b3064a 0x235400d89578dae) (w 0x2384688851711ee 0x17ec08880e7128a 0x12d4426891f143a 0x22dc2ee844704ca)))) (q (q (q (w 0x36c217840b07c6 0xc401e80350eea 0x1f5a00dc42f0352 0x20dc02e80631242) (w 0x5e4791820b042a 0x9dc0c38775034a 0x6c463842f109a 0x12845d7417984ca)) (q (w 0x231c0bc847708d6 0x23ea00dc8fb0036 0x1e8200dc01b054e 0x1eac31641798756) (w 0x82e1f1850e8353 0x6e452801b1059 0x25da287c1ed0b2d 0xf8c210843b073a))) (q (q (w 0xe8c28445fb8bf2 0x15462547758bf2 0x1214239800e80ab 0x20b62698ccc8f43) (w 0x51241bc477129d 0x44215ac13f056a 0x72602e81c9176a 0xbb21b2c3650621)) (q (w 0x63c416491f82ba 0x155626b8554905b 0x1fe2490c4a712ed 0x11cc204497381b2) (w 0x99430a8df29303 0x148433086828c2b 0x263618b8e8e8d07 0x396a360c0d90d81))))) (q (q (q (q (w 0x22c4fb8445045a 0x1d4471b87469327 0x36ec058868c9343 0x130c17340b189ae) (w 0x3c421044c385a6 0xd541ae848e8d1b 0xe5c1b98e7a891f 0x262420449a78876)) (q (w 0x26d61f7844708be 0x107c42c854313bd 0x26de25188670c16 0x23c24ddc3131a2d) (w 0x1b142dd48f185a6 0x24b2362c42f0cc6 0x269c496c4cf078e 0x219a4e2c43102da))) (q (q (w 0x16ec25188651272 0x10c44968447138a 0x23c443345bb82da 0xa9c419824b0946) (w 0x21842188d1510b6 0x1b1415648f18a42 0x17f2362c8f110ca 0x18dc4a1860905a6)) (q (w 0x21947878e7b0ac2 0x92c36284930932 0x20cc290886111e2 0x10c468a885b054e) (w 0x16ec48788608bfb 0x216c15388330366 0x346443382d31a2a 0x21922fec5fd0862)))) (q (q (q (w 0x2184419824b1c12 0xa9c32e88670cce 0x16ea2fec5fd0cc6 0x312a2ddc8610cce) (w 0x2c445be46c595a2 0x215407282ac91e3 0x17f4153849d125b 0x17f62fe89b710ca)) (q (w 0x1d6c27085d1125d 0x1d6e30589eb0f4a 0x25622ddc5fd0b75 0x11cc29545fd951e) (w 0xee4504452b88e2 0xe5457c87c102c2 0x2a2a1cac31f0742 0xf524a1c16100c6))) (q (q (w 0x205465e866d0b1e 0x1f041dc8942902b 0x215c42a80e3102a 0xe5407a8833088e) (w 0xc0418b80371cf6 0x102c68484470a56 0x20cc2dd88571666 0x181c29b8009054e)) (q (w 0x17c407f8101085e 0x1546c4841c81ff 0x215c07f85e707c6 0x2415385f10b76) (w 0x32843e040ff8a6e 0x215c1d28a15072b 0x16ec24789a70b76 0x2be41ca448f888e))))))) (q (q (q (q (q (q (w 0x16ec42b8153028e 0x123c73d838106e6 0xf9407188650a86 0xa9c105840b10aa) (w 0x145c42c8537085e 0x111c07f851b10c2 0xffc21d8c20828f 0x3fc28b8147085e)) (q (w 0x741c788670962 0x213c42e80e70a6e 0xa9c42a80e310ca 0x21842dd8857088e) (w 0x3d407f85170a36 0x243448c8be081c7 0x150c20a8735028f 0xf5c42a830110ca))) (q (q (w 0x1024616840f125a 0x146c42c886101c6 0x39c15380ff0a2e 0x34d447840e3885e) (w 0x6cc2b785fd05a6 0xa9c07240ff92b2 0xe5643284db071f 0xd82247c42f1a29)) (q (w 0x2b3c25484b113aa 0x6cc12587630ada 0x16ec42b895910de 0x123c42d85ef1002) (w 0x219432a839510b2 0x12bc1c7885486c3 0xd84731438f90ca 0x21541c784db0c82)))) (q (q (q (w 0x162459b4395895e 0x3aec1b088610a42 0x17bc1ca84871452 0x215443286550c2e) (w 0x20ca1b0c38f095e 0x12bc156438f854e 0x23c21b0c86506c2 0x1db437581b31752)) (q (w 0x6cc487439596fa 0x10bc341452b85a6 0xd84433839310c2 0x219420882ad01ca) (w 0x21841258db88a6f 0x123c2b6866105a6 0x39429b885b1982 0xab41b088671066))) (q (q (w 0xab615388650822 0x123e15680f510a9 0xcd442d81b31e85 0x30b459980cd0ee2) (w 0x123c2108d011452 0x219c153883307c6 0x2194214815f06c2 0x1f7c15688550be6)) (q (w 0x218443b882a891f 0xb4c4858a7c8a6f 0x1e2429b868310b2 0x1d143a58965126e) (w 0xa9c41984bb0e8e 0x10a40af836110ce 0x1164156885510ca 0x14de3ef848f10a6))))) (q (q (q (q (w 0x15140bfc17f16e5 0x21645428ee71796 0x15b42ba8a051982 0x13046558a9f0e92) (w 0x12c43083b70496 0x123c42984590a6e 0x21743ef842902be 0x21541b0886710ca)) (q (w 0x123e1538833055a 0x2174542817f14f9 0x1d642a288591796 0xedc25c874712ca) (w 0x12e20bfca8510b2 0x33040bf87110e96 0xd84433856d0aea 0x5fe1db82a71066))) (q (q (w 0x5fc29bcddf124d 0x21544328d3f10a6 0x21841db848f055a 0x249a0bfc2a71066) (w 0xedc1b0886704ce 0xcba133c2a71066 0xedc5518b7300be 0x3854492879a865f)) (q (w 0x1c2c53889370f1a 0x2a143698709065e 0x34fc429844908aa 0x2154432885d109e) (w 0xd84433848f055a 0x21641db82a71066 0x15b42bb85751982 0xd84433817f04ce)))) (q (q (q (w 0x12a0bfc86109ee 0xab442a817f0852 0x1d9c517417f90ca 0x10a442a42678dd6) (w 0x14ac430432f855a 0xa9c419832f0d06 0x219c0bf885b10ca 0x3fc433454586c2)) (q (w 0xd84430885910b6 0x2f1a07fc54502fe 0x2e4c1848b971c1e 0x24344e1874b1bd2) (w 0x1c2c38886c712ca 0x162626987150e1a 0x267c27082ab0ead 0xec42cf83290d6e))) (q (q (w 0x80c1a683490322 0x134c5fc85891816 0x9b44f642ab8366 0x31441789bc8b13) (w 0x213c19f85890d02 0x2ff43b6433f90ba 0x18402f833f09fe 0x21744278b8f0556)) (q (w 0x15e42bd81b309a6 0x1ada155c2d3072a 0xcfe29d83fd08aa 0x1bac49b8ac113cd) (w 0x2d419f87310e4e 0x174030805f0222 0xb4c1ca85790366 0x15742a8433f82b6)))))) (q (q (q (q (q (w 0x129c2568e7b0912 0xe5418f8712872b 0x2a1415580f5067e 0x217469f81b310a6) (w 0xd84433848f0246 0x216426982a71066 0x166c0bf885b0a8a 0x215407f832f0cc2)) (q (w 0x215a07fc865055a 0x3fe07f817f8b76 0x115c155ca210971 0x17bc5a0841c855b) (w 0x1ee413387b2865f 0x9142d542678c8a 0x142c02c8a64848b 0x46c09e40598a12))) (q (q (w 0x9ce13980b2867f 0x2b605684430bd9 0x10f42fd80af0bd9 0xf8c05684090816) (w 0xe32057c4d70bf2 0x156473643618bf2 0x2b421cac977071b 0x218a21eccf10d56)) (q (w 0x6ec41944438b76 0x17bc20f8866891f 0x2d4463a44ff81fe 0x15461818ac28a8b) (w 0x2aca1b0c51506c1 0xeac25c457b80ce 0x167e75e83f48b13 0x1c6a2fdc33519d5)))) (q (q (q (w 0x17f62bc88ff1c32 0x219a341c0db1c4d 0xadc3c246d3895e 0x270215bc86b0a86) (w 0x26244d2470981b2 0x24e436947138fbe 0x16ec42b89b50da7 0xf8c212886301fe)) (q (w 0x205607d85fa8e93 0x316a415c4731d85 0xb4c68748338cae 0x28c0b78088909f) (w 0xdf418c4877813e 0xa9c42548f1806e 0xac410689229217 0x1ec3828364921f))) (q (q (w 0x1c16015820709be 0x200a114c4f70451 0x2f642fe480382be 0x23fc20c830b07be) (w 0x1cdc3b38c6909ca 0x134c3d887b3121a 0x3cb229ec53d064a 0x1241ef85fd0616)) (q (w 0x23fc67c841918d2 0x2434192853d16b2 0x1d9c50287370f62 0x1c8a29ec4d30f66) (w 0xfa452342db85b6 0x20ec53488b08bfb 0x1d9e0d08d608e47 0x18762c7861d0029))))) (q (q (q (q (w 0x248e41c802f1075 0x1cbe28380c10e5d 0x1f9a496c97709d9 0x224c42a88b50a0e) (w 0x22c41ec89ac8a0f 0x250e44f88f50fe6 0x2696450802f1165 0x25dc4968d210aa9)) (q (w 0x32ea4d3c51709ae 0x3a2a1c1c38306fa 0x247a4d6c46b08ee 0x309c00b491f8492) (w 0x34524dac5571cda 0x145c05849b78cce 0x27062ea8e968163 0x89e14c82270535))) (q (q (w 0x81617282050c4d 0xb944a4c94916b9 0x128c75849c585a6 0x2c627b80b093ab) (w 0x1a32274c66309d1 0x10b4384468d87d6 0x1fc666c87f08e13 0xe421a8c48906a1)) (q (w 0x3844c643918a62 0x1dd6198877481c3 0x5e20e3c617038d 0xc1c41441798642) (w 0x77e68081de9053 0x2b9a098c0c30261 0x40f7498d82c2 0x1bcc2a087e083df)))) (q (q (q (w 0x246418083f30c5a 0xad410981448fc3 0x86415a421399b6 0x8b409241e983d2) (w 0xb6a10cc5c30a16 0xbc44b45c3801e 0x199c76d49df9152 0x27fe1d88e1e93d7)) (q (w 0x9946b28c93149d 0xfd40148d930cfe 0x1d1c07580e912ca 0xf6461d8c51192e) (w 0x88c0e8402988ae 0x3460688d488447 0x68c0ce803b0431 0x39b42c684d70bf2))) (q (q (w 0x148468e403b8a2a 0x12043688b46833b 0x226446e86630856 0x135426688ab005e) (w 0x226446e842b0cc6 0x198c2e488ab005e 0x226446e842b0902 0x86624e88ab005e)) (q (w 0xd22266cda109e1 0x23f21b2c34b06ca 0x3fa2e4c2d30946 0x32ec4694a07854a) (w 0x2d7c29588df1592 0xf1c1e4837111ea 0x128c74188fd06ea 0x125c26282650da2)))))))) (q (q (q (q (q (q (q (w 0x242c218816d0b92 0x3a0a262c2a510ca 0x23ac0dd45c9894e 0x10843d787b88377) (w 0x17542e683d71a26 0x37b446947af85a6 0x104c0d5831f1626 0x18c48b89110e66)) (q (w 0xc7c5844a098492 0x135c4db82370eaa 0x374446985171a2a 0x92450486bd0e16) (w 0x23f448584b500c6 0xf6425084310946 0x23d23aac5f1140e 0x58c23f894b13d6))) (q (q (w 0x1bd436a8ce90fee 0x58e3ea84b511d6 0x244449b87c30825 0xb4c46f875502c6) (w 0x5b421884a311fa 0x125c2508e8306c6 0x36c407486810cfe 0x4c44458bdb0d5e)) (q (w 0x242c1ec8a0704ca 0x6cc19284c682c7 0x58c0ed441387b2 0xb4c4858a070826) (w 0x23d20b1c4a311fa 0x94c46f8741159a 0x76e13282d31216 0x1b0400f84c5099d)))) (q (q (q (w 0x21940ed88d30626 0x58c4518477054a 0x5b424b84a11d06 0x128c47e84b50862) (w 0x142c2b68d1282c7 0x12740b188b483b7 0x94e2e88c9082c7 0x8da262c105099d)) (q (w 0x3bd44d844c795a2 0x1bac37f8e328d5f 0x1f0e0b188f88eab 0x8e4568805713ed) (w 0x15e58d839f012e 0xd5404bc0091e0d 0x8e626b82371896 0xc7c02b8af31601))) (q (q (w 0x145c66084d70472 0x23e42f883ef0822 0xe7e3e188c50c82 0x352c7158eff105d) (w 0x23ac5b783b71362 0x1f0c46283d91116 0xe7c469818f11a6 0xf646d888df0b36)) (q (w 0xe7e43282651096 0x294c18f8c0d1895 0x23e428b85f107de 0x2ddc2d0490b89ae) (w 0x25943c483f91a96 0x10d448587350e72 0xc042a0837b1d06 0x135c2aa84ef0ada))))) (q (q (q (q (w 0x234c16785171982 0x222c4758187031e 0x9941ec8db111f2 0x10d63e188c51096) (w 0x99439ccd230e79 0x242e46f88fd086a 0x1bdc1258e611561 0x99450d8a251352)) (q (w 0xbcc41785369297 0x15b409883b70642 0x24244a588d31982 0x23ac21a890b14a6) (w 0x1f0c46283d91116 0x23e446f82651096 0x2436242f391fa 0xbca21ac37b0632))) (q (q (w 0x1af2179c865073e 0x212c0d9893303f2 0x324c209439f85e6 0x23ac4a280e90cfe) (w 0x994196884b1116 0x212c0c6818907b2 0x2194179839f0a6f 0xe7e29b886485e7)) (q (w 0xe7c43282651b0d 0x2b1c1c481d08a6f 0x30c33f8a250db6 0x1b521c4c88b11d6) (w 0x37541c4828103f2 0xcb442581b30a6e 0xe7c1ec886504ca 0xe7c0748944873f)))) (q (q (q (w 0xe7e43282651096 0xa0436a891107c1 0x294a29bc2650176 0x26fc1fb84491cf2) (w 0xa0436a86dd1222 0x23141ec88eb1362 0x1af629b82650f86 0x33ec1ea867511f9)) (q (w 0x244449b8a53063e 0xa546a188f90a36 0x242233ac1ab04ca 0x237c13286750e72) (w 0x361c14b467590ca 0x19d435e82650712 0x9941ec8db10a6e 0x219417988f5073e))) (q (q (w 0x161421a43899096 0x330426b858d0aaa 0xe240c3818f11a6 0xe7c46f85f10a36) (w 0x104443282f311ea 0x23e43e188c507de 0xbce47c82a51096 0x2fe21c4c58318ad)) (q (w 0xa9447c439f8492 0x196c2c1832e886b 0x270c4808228865f 0x6ec17942299222) (w 0x1b4033871e8377 0x3dc078871e85e7 0x19d63e188c48a6f 0x3af235ec4b11325)))))) (q (q (q (q (q (w 0xff41fb83db07ba 0x14ec1b686b687b7 0xb21b6c30707fa 0x174453e402d80fa) (w 0x214a03ecc6908c2 0x3fc43146b78e92 0x1c4c02e8b728e73 0x38c217840f0602)) (q (w 0x16ac3c38a051312 0x1ce42a1845f076e 0x5fc42984470496 0x29223a4c86310b6) (w 0x1d242218857076e 0x110e12587390a86 0x16ac3c2818302fd 0x5fa0c1c7390a86))) (q (q (w 0x110c1258183076e 0x258442b417f90c6 0x1ce42a188630b76 0x6cc7298b9c8307) (w 0x1b1c48689c3179e 0x60c3c787850f06 0x134c39c85430496 0x115c35b417f82fe)) (q (w 0x1534230892e8307 0x1ade1908be28887 0x2e6a39cc315081d 0x5a4595474984b6) (w 0x1f0e23289c482d3 0x3fa432c46515ad 0x60e2dd88570306 0x60e0c186d301fd)))) (q (q (q (w 0x1b4e3dc86ff109d 0x2072485c37d0139 0x207637a86fd12d6 0x3fc22b864d10b5) (w 0x24be2dd885707b2 0x24d419e86ed082d 0x1e0c4b2891107ea 0x12cc2b68d7f0f0a)) (q (w 0x21644978d151982 0x18402f817f0496 0x60c42a845707b2 0x123c07f85bb10ae) (w 0xcf60c1885510ba 0x2164247c52118c9 0xa4c4ac885b1bce 0xa44433833d10c2))) (q (q (w 0x16ec42b80ff08ae 0x1c4a19ec18310aa 0x1ee407386ff13f2 0x219c169841f0fb6) (w 0x215402e80ff18ca 0xcf42dd88570306 0x30f407387128ddb 0x2cd43b5896b122a)) (q (w 0x60c42a805d01fe 0x216c19e85bb10ae 0x1bb4290851b10b2 0x117c3a646ed92b2) (w 0x21bc344471382be 0x44407380e310b6 0x1c4c3ef898902de 0xe3c031824b0f82))))) (q (q (q (q (w 0x214c3768861076e 0x215c07f805d067a 0xcf60c188550b76 0x215c42d886f0541) (w 0xcf40c188550b76 0x2cf462542a192b2 0x2a345b9438f9b9a 0x1e1c3638a0503ae)) (q (w 0x33042b68d7f0f1e 0x215c150851709ae 0x2164125833d0b76 0x21fa150c95902fe) (w 0x1b4c20f468988ae 0x21540fc870a8da7 0xa4c42d81b30306 0x28ec5a741f992b2))) (q (q (w 0x26243b5840b0222 0x21645428b3510a6 0x1f04632816f0a42 0xd2c1a483b90602) (w 0xa4c42d886f03f2 0x60c42a85bb10ae 0xa844308959067a 0x38c08846ed8fbe)) (q (w 0x214c4c4885b1d42 0x219c1488db30da6 0x3fc2dd88570dda 0x38e4ac818310aa) (w 0x304420589531981 0x1b4033877107ce 0x216c3e085f10a36 0xa446d986d310a6)))) (q (q (q (w 0x215407f85bb10ae 0x41c4ac82a70306 0x214c1f3840a8ddb 0x19c2908771150a) (w 0xc043e08c6500da 0x21bc1a583490772 0x1bb4433829303f2 0xa8443080e3020e)) (q (w 0x60c42a85bb10ae 0x173450f40e3867a 0x25ac61e46ed8e8e 0x215c07f84ff0f6e) (w 0x27e227fc0e30b76 0x1c14316474d85a6 0x1d94363891903a6 0x21645428b350eda))) (q (q (w 0xd2c1a486070a42 0xa4c42d886f0366 0x218460e886703f2 0x256425984ff0542) (w 0xcf4071815f08be 0x16ec42b818310aa 0x60e30280e381fe 0x214c214892f10a9)) (q (w 0x35fa0e9c0e3085e 0x74c660856d1bbe 0x3fc22b83b70496 0x10bc42985bb10ae) (w 0xb3c21e41d381c6 0xa860d98cb883f3 0x216a19ec9650b3d 0x74c43081f90542))))))) (q (q (q (q (q (q (w 0x10a442a842f10a6 0x3fc2dd885701c6 0x12e41d48a5e83a7 0x160c197874718be) (w 0x29f442d886112ca 0x74c42c8de702fe 0x214c22b83d91002 0x38c2148855085e)) (q (w 0x60c07f85bb10ae 0x3fa0bfc0e30c06 0x214c2dd88570522 0x38c2148855085e) (w 0x219c0bf897881c7 0xc8450540e381c6 0xc8c34340ff8756 0xf7c528417f8756))) (q (q (w 0x1cfc4ed8bce8307 0x182c29e8f530a9e 0xa8606a82e883a7 0x18921efc1610921) (w 0xda622d84b906d2 0x912248c2d10cf9 0xb443c042458a96 0x38e07188628967)) (q (w 0xf3a1d0c3a11b39 0x26c1bb84ff872e 0x1b1c11143778146 0x9fa111c1ad0dd6) (w 0xb8e060826505c6 0x14f624a849f115d 0x156e26b85150ab5 0x184c13582d70d91)))) (q (q (q (w 0x180e4e089128b77 0xaa2302c4591145 0x2342154c11100e6 0x83407282b5054a) (w 0x46c0a5809b0992 0x22a403f887d027e 0x4446ae80f51dd2 0x52e0b280d9102e)) (q (w 0x52e0a5842f11a1 0x1c62264c0f31dd1 0x4640ff8be90d7a 0x205c4c2811b023a) (w 0x21404184c902ce 0x317c20f88d4823b 0xacc0594613902e 0x2fa40ff871907ca))) (q (q (w 0x564047808d0116 0x334c6b340b3902e 0x10541eb8d7c8c4b 0x12c45f444158e6e) (w 0x1ecc31246878952 0x2354073813b082a 0x1fc09c80b30d0e 0x21409a81670106)) (q (w 0x125c2508be8882b 0x22a407d8c7e8c4b 0x20c0b380b3082a 0x4d409c807f010a) (w 0x12b42538be88167 0xe5c03380a2826b 0xf941f382fd17d2 0xb7c04688171afa))))) (q (q (q (q (w 0x2cc62f890f0562 0x59c40b81390276 0x2ce03f80850106 0x52a09cc0850269) (w 0x8bc08e42b180ce 0x2bfa117c08d00fe 0x8bc05142df88e6 0x189409c808d00ce)) (q (w 0x2cc16f8be9072e 0x304209cc08502ce 0x1c641f388d1085e 0x1c6209cc07f0272) (w 0x4440338c1107ce 0x5560aa88d1085e 0x46c0aa84c902b1 0x20c40b813903fe))) (q (q (w 0xb7c5f4808f00fe 0x36404281670166 0x46403387188167 0x18940b38159023a) (w 0x1fc2648085026a 0x11040658272823b 0x53c5f481ff0e32 0x205c047808d0116)) (q (w 0x1fc26480850106 0x317c5ae88d48273 0x184c3d88919102e 0x115c0418139023a) (w 0x189445c802f11a6 0x4d445480b3112e 0x1d5451240b3810a 0xe5c5f4411d8dbe)))) (q (q (q (w 0x10ec05083730273 0x205c09e813f121e 0x2cc0b381570196 0xb3414c41558232) (w 0x1cf40d686eb0b72 0xf64132890914da 0x35940c48ac482af 0x9941708c93052a)) (q (w 0x55e33d80c302ae 0x1d441fa8d5f14a5 0x4741ec87310e7a 0x20fc6d8867f02ae) (w 0x234433d82a70186 0x21d446583d90052 0x99445c80a70246 0x12bc49c88d4814f))) (q (q (w 0x121444b80a71152 0x111c21d846f17d2 0x234c54a80e3011e 0x4640ac808d1466) (w 0x4fa053c81702ce 0x59c26480a70196 0x29e0aa81190166 0x46405380cb0279)) (q (w 0xab2053c0b302ce 0x55646a860b076e 0x55445c83c90af5 0x29c38c80b302ce) (w 0x189427f857a82ab 0x2cc0b3859b02aa 0x5620abc0a70e32 0x1d2412d811b0c26)))))) (q (q (q (q (q (w 0x205c26480670136 0x1c6404580b302ce 0xf342bd411b814e 0x55c08d88ce845f) (w 0x2cc0b3822e8237 0x18a20abc0a70e32 0x182c0ab88b908ae 0x8be22b87ce82af)) (q (w 0x233c0aa86251172 0x1edc48c896b02ae 0x46e46a811b0f62 0x8b4088841b00b5) (w 0x2d412c806715d2 0x3ec256808b102e 0x4d42448167093a 0x3a8a0aac02f1152))) (q (q (w 0x10a402d866f045a 0x28cc31e41578836 0x9ce02d8467045a 0x1b7c4e184fb04fd) (w 0x15bc6bf878f0f06 0x9cc18f83351192 0x19c574823d02ae 0x3ec256808b102e)) (q (w 0x4d446a859b0912 0x127445c80a70e32 0xbc454813506ea 0x46c469859b02aa) (w 0x2cc2bd80a70e32 0x556053871902ce 0x233c1e5855d0709 0x4d4244831d02aa)))) (q (q (q (w 0x46c469802f1152 0x15ea08dc3ef0166 0x2ba209ac0b302ce 0x2d40a280670592) (w 0xea41e58373128e 0xbc4698457026a 0x22e4454801507b2 0x128c25784b10952)) (q (w 0x2cc0b382770236 0x46e05387190116 0x2c3209ac4ab1729 0x11dc39c41558e9e) (w 0x22d40dd88a282af 0xb2622b83f684e7 0x3d2218ec60b16d1 0x160c05843738b66))) (q (q (w 0xf36017889e870b 0x257a1fbc0271759 0x117c3f2441588ca 0xc4c2b5441b88ae) (w 0x145c26b855509de 0x84c2774441834a 0x5c423d80d903d2 0x49458d823888cf)) (q (w 0x199c28b84d70be2 0x17ea237cd150cba 0xb9202ac33500aa 0x9d42fe44fb94ce) (w 0x165c0f68d1a89ff 0x184e4da89988b67 0x346a312c0590b8d 0x15ac18c84ef0346))))) (q (q (q (q (w 0x6fc56883551426 0x494285850903da 0x5dc176412589ae 0x32ea0bbc3b70496) (w 0x1de4511831706fe 0x346a284c51709ae 0x1c7425d450b8ad6 0x1af61cc83ce8d0f)) (q (w 0x6941aa8009098d 0x32ec2aa8a13042e 0x131e28b84d70be2 0x2312382c1ed1635) (w 0xdec263471d82c6 0x1cfe0f68d1b0a16 0x133a3a7c00f1e0d 0x2e9c73e47558792))) (q (q (w 0xf64549476b82c2 0x1f061e48e8a8ee3 0x1f7e3f2802f0fcd 0x20060c789a91505) (w 0x202640084471011 0x1b6c3ae845712c5 0x1aba40bc6dd137e 0x1c4a178c2f10ba2)) (q (w 0x24646c74853876e 0x225242ac543121a 0x28d242bc02f01ca 0xa143ae86dd04a6) (w 0x11940c780c10506 0x160c2f08dee84a7 0x11fc5d042838d16 0xa940714859878e)))) (q (q (q (w 0xc1c0c782f090b7 0x11d4244889c85e3 0x21863d08b3290bb 0x218e2c2833107a9) (w 0xc2c2ea804d1759 0x1e5439b8df3050a 0x1ec43d986c70dbe 0x1c82026c18f0f72)) (q (w 0x39c1134867967a 0x21be4aa88b6844f 0x21ec1c68f2b0161 0x35cc0dd487f8602) (w 0x26dc39f4909805e 0x145c26b843108de 0x1cfe0f0813c88df 0x11bc4638cdf0591))) (q (q (w 0xf641f782f111aa 0x213445b802f0376 0xa94071826510de 0xc643bb8f068593) (w 0x118c11186cc922b 0x29f440b88450e62 0x327a422c265031e 0x24443c88a530c1a)) (q (w 0xbc0dd83d90002 0xc0443f84c68f23 0xd643c8872707ea 0x352c27b81cf06c6) (w 0x36c40fa884511aa 0x208c00082c904ca 0x21bc42682a501c6 0x22dc01781bb07b2))))))))) (q (q (q (q (q (q (q (q (w 0x2448a44c791de 0x2c426385171de6 0x7d442288d509ae 0x23bc00085f11b62) (w 0xf6401781bb07de 0x38c132886f109a 0x22dc41182c9054a 0x367c23186ce898f)) (q (w 0x1d843ab86df0446 0x88e0c782651ada 0x1f446c8d7b0e35 0x1b74488875d137e) (w 0x7d457086d50db6 0x231c2378db111aa 0x38c13282c9098e 0xf64437884d054a))) (q (q (w 0x445b802f0376 0x2eba03ec3ef11de 0x199c24c849310b2 0x1d744638ea911ee) (w 0x1f418386db102e 0x63c12987f91be6 0x15aa129c265060e 0xdec2d782390e0a)) (q (w 0x9f40c3855509de 0xfbc2f884291a2a 0x188c0e2826500fa 0x2354058851709ae) (w 0xc0454c42c984a6 0x10a468a85af1976 0x67446384570162 0x26fc12988d500fa)))) (q (q (q (w 0xb2436f87ab0dba 0x1f5c1dd85a488df 0x694018809f1692 0x15041bd83750aaa) (w 0x8ec2858d1b0706 0x8e458d81ed0462 0x1b6c3c4846f11ee 0x145c058856d0592)) (q (w 0x188c12988d509ae 0x71413b83ef0be2 0x2ebc00584fe8473 0x164c68d85611396) (w 0x2e26b81ed03ee 0x165c62583551489 0x184a11dc4d71636 0x2c4005823b0cc2))) (q (q (w 0x1f41f785f10a2e 0x8ee0b78b308017 0x18c05a84510fae 0x9dc0a882f100ba) (w 0x37b2129c24b031e 0x2e8441087d700c6 0xb2633184930902 0xfec0ba8821139d)) (q (w 0x174403189bf0fae 0x33a46668ded0dba 0x198c16487f908a2 0x92c12988c70926) (w 0x63c214804b11ee 0x23f400588d510f6 0x9dc03e81c50472 0x2e42d89c704ca))))) (q (q (q (q (w 0x1f6132818f1999 0x38c11cc26500f1 0xb26005899c84a7 0x172c68889fb10e5) (w 0x200403e88f70dee 0x2c452818f00f2 0x23da03ec15f04ca 0x15b42a085af02ee)) (q (w 0x145c0588d1509de 0x57c03e88d509ae 0xb2407180d90ff2 0x231c00588a50036) (w 0x229420189c7016a 0x219a03ec3010016 0x3cac6fc41778066 0x23dc4cf851b06c6))) (q (q (w 0x42f8824b0486 0x2c4c46a42c991de 0x105c6f981ab063e 0x245c48889a90536) (w 0xb2417686f50dee 0x343466582d1059a 0x28b20bcc26502f2 0x333c13e8027187a)) (q (w 0x1bdc37e89a912d6 0x442164c2650016 0x23dc0b5851b02ee 0xb244058b810fae) (w 0x17c40bc80e701d2 0x36c400588a5085e 0x19c17e417984ca 0x331a164c1110542)))) (q (q (q (w 0xdc5d782b5011e 0x3c8c080887d062a 0x5843fc87d70592 0x23f40bc815b02be) (w 0x179c1eb80e31062 0x10bc20483e507ce 0x231c61688b7138e 0xde00588a500fa)) (q (w 0x2c9413088770fad 0x2ad42a08593074e 0x2aec4bb81771de6 0x2c456a84ef0626) (w 0x3944128aa70a2e 0xf9401b86230096 0x10bc20485e707ce 0x22dc180801b0be2))) (q (q (w 0x2c452807d185a 0xde15289c7038a 0x1b5c47e86630989 0x25dc60f88d506e2) (w 0x1d0447b84990926 0xa9407180370856 0x255a03ec00b114a 0x4060e288d501ca)) (q (w 0x1ae40bbc467003d 0x40426b85171a2a 0x17c40e2807d116e 0x10ac3a088f7096a) (w 0x38c00588a5006e 0x345203ec9c7054a 0x2134080851702ee 0x13a445b85e7054e)))))) (q (q (q (q (q (w 0x38c03e8c2d0812 0x10ac3a088f7054a 0x2c4528037096a 0x1f607a8d00806f) (w 0x12d433684711842 0x10141ff84010be2 0x5de00588a5006e 0x5e623584991841)) (q (w 0x10140bc8177118d 0x229401b840107fe 0xa9413a41778016 0xa9c2f88c4b0022) (w 0x7c458d8c530de2 0x13bc318856b03da 0x5e626b85170162 0x23dc1d3c6d710b5))) (q (q (w 0x100e11c8a068777 0x13a424388c70ff2 0x13ba20bc3bb11fa 0x6c26b80b10b5e) (w 0x28d2228c51b0016 0x1b7c3ae87ab103e 0x216c1328df30db6 0x2a9c22889c711aa)) (q (w 0x111c180859b1a22 0x2c45280370802 0x23dc36b89c688a3 0x1fe403c89c688cf) (w 0x23f42748487118e 0xdc202826508ce 0x114447b800b114a 0x22dc07288fc88cf)))) (q (q (q (w 0xa8c42681770776 0x2c452846701c6 0x6c0bc845111aa 0xde400588a507fe) (w 0x105a0bbc451006e 0x235422888f7080a 0x2bbc28f884d1a2a 0x229401b840102ee)) (q (w 0x108c20340378016 0x17c40bd417787c6 0x216a0bcc00b114a 0x271c47b88a50202) (w 0x2c00d80370aaa 0x17ec390410182f2 0x82c06680db1a72 0x22dc0bcc3e30846))) (q (q (w 0x2c01b88a50202 0x229401b81788203 0x1b0400f41798016 0x40433184b5006e) (w 0x2aca0bdc00b114a 0x16dc779838f0702 0xf9420e85851e56 0x17c4205840f0bce)) (q (w 0x1f5c0b5866d0a36 0x213440486f71016 0x39447e82a501c6 0x231c45282a7116e) (w 0x2354080817902f6 0x2c01b801b0aaa 0x36461e87f88203 0x38c40487470202))))) (q (q (q (q (w 0x213407288fd054a 0x22940bd88c7054e 0x6c01b855511aa 0x10bc0bc88b70016) (w 0x3042005c00b114a 0x1e8439c403790c2 0x93c0a44101801e 0x3ac19384188293)) (q (w 0x29640138bda82f3 0x99400089e11a1a 0x112c30682aa82f7 0xb94110810c8417) (w 0x6ac49b81da8443 0x182c5ae89e30f3e 0xa8e013867e83b7 0x9fc7598c9301d6))) (q (q (w 0x28c414d8d6f04fa 0x99400086eb0dbe 0x76e22381da8537 0x7ba155c2d30979) (w 0x1ccc14081ef8092 0xb4c37586df1a4e 0xc9e3dc828184ca 0x1eac37581ef1a4d)) (q (w 0xeee1698d9116ba 0x99414c81ef052d 0x13021ffc6eb03df 0xffc3a844019342) (w 0x101618384b90996 0xbba205c3270c91 0x2a177c2d305a2 0x215c453441785a6)))) (q (q (q (w 0x38c36b871d095e 0x345415288c11172 0x9fa20cc83d0526 0x1e3c36f85b90176) (w 0xe0c55987c91ab6 0xe3c362856d17d6 0x145c09282cf0e9e 0x3a7c36b88b909ae)) (q (w 0x17c4132813116c6 0xbc38e83d9117a 0x20f446088a7112a 0x10a4217828310b6) (w 0xb4416584a90832 0xa9c20b84a3059a 0x22e432780b0824b 0x1c7441e86410dae))) (q (q (w 0x2c632d88c10caa 0x105c251812510b6 0x2b2445c4125854e 0x20f414988c10496) (w 0xa0e15280e304ca 0x38c14180b11a29 0xdec04b40b1854a 0xb3c2aa84ef0d8a)) (q (w 0x61c26b851703f2 0x17c46f9827d1172 0x2254453802f107a 0x88c45c409784ca) (w 0x2304345838509a2 0x1bdc5c8867f1c2e 0x25c36a89a9122e 0x413281311b62))))))) (q (q (q (q (q (q (w 0xf64320883d117a 0x2254453802f0e3a 0x2c4214842f10b6 0x107a04bc2a7024a) (w 0x38c058c11d0f72 0xa9c41e8125054a 0x229a0fcc0970016 0x12c21482a512f6)) (q (w 0xa0e02e8d4c8447 0x145c152869301c5 0x245c00585f109ae 0x92c17286f5126e) (w 0x105e41e82231182 0x105c45c8ae110b5 0x92c17286f71352 0x1c7441e82231182))) (q (q (w 0x494153809703f2 0x2b241e48b52812f 0x2b2a0fcc47d099e 0x126445842238da2) (w 0x11e4622889f005e 0x9940fc822308da 0x56c4f041f9919e 0x211c467818f03f2)) (q (w 0x33a43f541f984ca 0x33a43ee4223912e 0x26a4111822b1072 0x2a7427482eb0dee) (w 0x56c0ba8171020a 0x1274491422b84ca 0x11e455f84ce882f 0x25f408e87b88833)))) (q (q (q (w 0x9e626782790c12 0x1204564857d0d2d 0x9e6125826504f2 0x92c13c8ac9112d) (w 0x7e41158419082e 0x345402582a50016 0x188c3318a0704ca 0x2a0fcc4a30862)) (q (w 0x7e438e80b10946 0x8ae04b8125054e 0x10c41158741108d 0x8ae42d82a7012e) (w 0x13bc00f81710425 0x20fc26b85171a2a 0x18a45dc8541088e 0xa9430584310c4e))) (q (q (w 0x3afc3d142138e3a 0x24dc693873304fa 0x1eac3cf86eb0dbe 0x12f405a80b10426) (w 0x182c15280e304ca 0x1c74115800109ee 0xa9c092809703f2 0x43424d883a8427)) (q (w 0x29dc27d87ab0482 0x239213cc5430002 0x9f413f82410092 0xb9470e8a310532) (w 0x437f86eb0dbe 0x12543e0441784ca 0x11460ba84cf0da2 0x111c228886b0f7d))))) (q (q (q (q (w 0x105c3c787ab0c5a 0x20fc2a182790c1e 0x38c68a84f71086 0x9e6218865d054a) (w 0x28c414c80a90a5d 0x105e13280010c1e 0x367c09383f1018d 0x19cc0e786c90d36)) (q (w 0x6c405486810a5e 0x105c0008a310532 0x118c13f827d031a 0x18a448b82651352) (w 0x9f413f818d082e 0x245c4d4891908c6 0x1b5c37a86f71196 0x38c13282791c2e))) (q (q (w 0x2c32e8d15054a 0x7e438e822b0426 0x10c4153812509ee 0x205417c4097812e) (w 0x30b40bb8b33019a 0x7c413a40a987c6 0xa942b28f46818f 0x32ec2aa8a130d8a)) (q (w 0x17c426b8517059e 0x3bcc1c78d5c824b 0xa9c2f8841d0b0a 0xeb2093c51b012e) (w 0x30417841b1809e 0x84e0738d0083f3 0xbe2115c00f1395 0x1543ba8977015a)))) (q (q (q (w 0xf8c0bb8c2d0ef2 0x135c15385f11ac6 0xf944c040ad8a2e 0x51c0c0885484f3) (w 0xe220a3c9190a86 0x317a0c0c00b0cb6 0x5ac2bd42cf94be 0xeb67798cc08713)) (q (w 0x25c15385f109ae 0xa440c043f18a36 0x17c428d83f1112e 0x6061c48013012e) (w 0x782053c0a705b5 0x51409e803f06f2 0x2940468bb116b6 0x29c06a806d142a))) (q (q (w 0x1faa0f0c38902d6 0x233c12581e110a6 0x78631184b5107e 0x17c426b85170759) (w 0x7841d6c097054e 0xe2404b82a70302 0x285404781008303 0x1fac06c80a704f2)) (q (w 0x233c12583b70e26 0xfc616980b083c3 0x105e152800b01c6 0xa9c41f81e10526) (w 0xeb40f0c42f012e 0xdca0c0c3890302 0x8c41078261054a 0x3bcc59e808b0146)))))) (q (q (q (q (q (w 0x17c426b85171982 0x8c60b58097054e 0x5643538113025d 0x83c1768c5f0dee) (w 0x22c03380a3047a 0x44e03b816b01e6 0x225c1ec8b6310b5 0x2b5c005811303c2)) (q (w 0x2cc3f5815f08be 0x25c00981810462 0x31e063861c8227 0x28742d7866d0882) (w 0x15542778319054a 0x135c25a82a70be2 0x4404b8cc10a2e 0x9f4157800a825f))) (q (q (w 0x38c48a861d04ca 0x17c40f881a104ea 0x145c26b8623054e 0x61c00880971982) (w 0x60615281a482b3 0x188c153812f02b2 0x606153818082b3 0xfb437886510c41)) (q (w 0x15940d08275125a 0x145c26b818103e2 0xd5400880971982 0x2bc42aa418186b2) (w 0x17c477981590302 0x145c26b8623054e 0x2a040acc0971982 0x17c426b85171982)))) (q (q (q (w 0x32020c0c097054e 0x5220f0c5f11de6 0x2c34588cf077a 0x60441f87cb0da6) (w 0x52604b82a70226 0x111c22b8cd7112d 0x1f2c0a485e7131a 0xa9c0898181107e)) (q (w 0x2d9c3804149812e 0xb6c4678051009e 0x34414981110bce 0x225c21780d90812) (w 0x1fac2f8844708ae 0x5944c680970e26 0x13241dc87130fd6 0x9240b0800b0292))) (q (q (w 0x60441f87cb0da6 0x13e04b82a70226 0x1c4c014c029112d 0x232c0008293085e) (w 0x1b4c00581610492 0xf4c04b82a7107e 0xea404b84b50132 0x52c03680a68133)) (q (w 0x2ef417740a78562 0x1d1c37f891905d6 0xe1c38084c10ea2 0x111c242881917d2) (w 0xea406c882b014e 0x92c2cd816b1196 0x43f580290166 0x25c27b87131196))))) (q (q (q (q (w 0x92c04c87cb0752 0x4e2014c2a7107e 0x364053882b090a 0x1fac059859b02d6) (w 0x1f2c04b802902be 0x16e40d440298132 0x29e0f381e50a96 0x1bac08e891312cd)) (q (w 0x12e2059c2650002 0x30c05380b30ea2 0x115c465867b0176 0x25c014889710b6) (w 0x13c153883f0752 0x2fa425484168053 0xa446783c50796 0xa9c41f80990f96))) (q (q (w 0xf40ac4029809e 0x135c2d88cbb09de 0x2fac04b8cc10a2e 0x135c28b8cc10732) (w 0x25c25a804f0052 0x4bc5f5890a8053 0x61c1d1808b0aaa 0x202c512815b0f8e)) (q (w 0x1e3c37f86df1702 0x3bcc6bf8009167a 0x135c31184b50be2 0x22a4660856d0a2e) (w 0x92c15280e3012e 0xa9c014883b1162 0x1a2c1f8800a809f 0x135c15280e3009e)))) (q (q (q (w 0xa9c014883b1152 0x171c1cb88ae8053 0x196c254858315ca 0x2c4564800b047a) (w 0x146c153883b0052 0xcbc005404f84ca 0x146c04b82cb05a6 0x264027885a8133)) (q (w 0x13c1d388b0809f 0x13e01482a71076 0x29e0c7881715c1 0xa40278771012d) (w 0x4e606c87dc8227 0x1f7436f845f0351 0x52605a80d904fe 0x1eac0758e1b03d5))) (q (q (w 0xb840868299052e 0x16ac1238241097e 0x51c37187470f0a 0x20e42178149076e) (w 0x150c36b88430226 0x25c153800109ee 0x38c132804f0052 0x289c313410d854a)) (q (w 0x51e2588d588227 0x103c0a38c3d0fe5 0x1d742e58a350602 0x2b8436e896b0db6) (w 0x5266498298828f 0xb246e180e70dde 0x102420780d10602 0x18a43f984470896)))))))) (q (q (q (q (q (w 0x15342a7814713f6 0x238c13280010226 0x1c4436a8917031e 0x1b7c3d586db0eba) (w 0x1bdc40587d102d6 0x51e44f8ae11352 0x1aa411e80770135 0x22c0af845f0316)) (q (w 0x41c06c8af50fe6 0x36ac44f8147016a 0x2c0c782650026 0x13c36a8937083e) (w 0x1bdc40587d102d6 0x211c0148ae11352 0xa940718097054e 0x43442380a7021a))) (q (q (w 0x25c15382a501c6 0x294c41c40778052 0x33ec149831f085e 0x28c420f81ab0016) (w 0x1bd448b8911126e 0x9944f082e7031e 0x146c04c82a501c6 0x13c01482a700ee)) (q (w 0x315c1e5889c8137 0x17c43e284a90962 0x196c28d81610026 0xb3a053c583012e) (w 0x115c1ec8e2b0752 0x196c1978583014e 0x13c01480970026 0x26e217851b0136)))) (q (q (q (w 0x2c449c84571071 0xa9c217809b0016 0x88204dc099012e 0x364405887b90dfe) (w 0xa4a083c001083e 0x13dc083800b0136 0x216c04c804f0052 0x150c41f402980ee)) (q (w 0xb4c18e8d150162 0x12d4257800b0cda 0x10a431182a7012e 0x13e15280e30052) (w 0x13c42384af082d 0x2a027c029054e 0x12bc0144077895e 0xf540738e288137))) (q (q (w 0x17a40ed41078842 0x53c0658b87027e 0x2141c480a106ae 0x3d474582a10796) (w 0x1f744318429094e 0x364405881ab0f7e 0x146c01480130be2 0x5840ad89f904ca)) (q (w 0x25c172823d05ce 0x13c04c82a501c6 0x24dc4834029854e 0x26c00580290dea) (w 0x31a014c04f0132 0x78422083130022 0x2e41398509024a 0xa415385f1054a))))) (q (q (q (q (w 0x25c660851709ae 0x26e2027c641070a 0xa944e58e6f0ac2 0x9cc00486170caa) (w 0x145c027842f03c2 0x13e01482a709ae 0x26e01780e5112d 0x13c46980a19152)) (q (w 0x13e01482a7095e 0x27c43b82151575 0x277a058c23d16a6 0x22a2063c429085e) (w 0x3304469809b095a 0x25c01482a70746 0xedc1698970821b 0x31c02588cf0496))) (q (q (w 0x25c027800b107e 0x496153802911a6 0xa94150811b01c5 0x57c0b087eb0f96) (w 0x22a407a812502b6 0x234c06382a70136 0x2a208dc0970052 0x22a408d88970906)) (q (w 0x234c5f480c70136 0x4340148013054e 0x18c41bf881a818f 0x2b44bb892d07c6) (w 0x135c0098097096a 0x10a468a84110a2e 0x46e02585b2815b 0x2b444e88a30ac2)))) (q (q (w 0xa41538429054a 0x145c26b810d009e 0x2b604b80c71982 0x1bfc1c4884f0f89) (w 0x192465d87b906e2 0xa413989230ac2 0x15b4027800b05a6 0x145c36280971982)) (w 0x17c408682a709ae 0x1258706 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,67),(1,4685968444012920029216),(2,1860043277530087462),(3,767548818697306953360269688836),(5,139654688727166),(7,119860593524869),(9,163),(10,119860593524871),(11,1139543212379906212),(12,119860593524883),(13,139649050722388),(15,1157563659410702432),(20,16711999613),(22,4828476134962264234462901205556925385846882309),(23,16979255381),(27,68916741670855888661094548),(29,596759038729724023150615363765),(33,69825900986415),(34,279808000370424893023302664236),(37,1139547611097522392),(38,115758373862262983434248220),(39,140204444541028),(42,4990047236500344324700459672862855),(43,42207978933217037973738369961749438624),(44,9076870068535266394289),(58,9335174030110769184956),(59,136904701567102),(60,34155881083294467783729181),(61,13429734148748914237484),(62,1108004270019068111),(75,16711999584),(76,136905372786751),(77,1139536061325410391),(80,1139536064412975204),(83,77078208564475835261288481),(84,75264155657683399645765794),(85,1270064574820999191),(86,9187519000082475941972),(87,69823915677937673894011027),(88,2821370977238625037502759174373653864386011177),(89,1072088113765331289533491331076),(92,1148557009912398040),(98,1918587496001439842308),(99,1121523316110868580),(104,990910679572783251),(105,959366236768223379),(112,69218862224589580804358277),(113,1474612),(114,1139536064345866327),(118,11438233373679492153362),(127,436896997912608776),(128,65894427121817113412665477),(129,62128916865056),(131,51512574898757573306694131738715144254),(134,136904701501540),(137,14021128846213328445476),(138,1139540462862303411),(141,23204159875856650877162825422894939154710628040872),(142,238048428597289),(143,66196437058138960729112723),(146,616563963479774794375825752148),(147,616566985868164852638756872340),(149,1112493574183149725),(151,623997043955529867744957751428),(152,3136315816840482070533),(154,140204377301196),(155,53329065705489),(156,959359089606197276),(164,14906365385719274635286),(168,34155733378734739530481672),(170,14094924830807268581446),(171,8302007727800557142149),(177,138555177050236),(180,9445746394416664912029),(187,1121517267924459716),(188,22951944199),(189,1787976884983078944),(190,218259904036963),(191,3800466178930859606048),(193,3579082731498989207584),(194,13209345994085242626116),(197,30528955852337957577236509),(203,10773132750418941878293),(204,10773348923201055662093),(206,1121528813736173783),(210,810742502202318980),(211,1026915284316102788),(215,2150190453584585897409895756611588),(216,74357719596926305678991495),(221,138546787311701),(224,95668787273862),(225,126455515512999),(227,77078355976275195363303572),(228,767588112254819624235340963849),(231,224307217989731),(233,21104029996760417836154300157873651778),(236,68010194880070014773371013),(238,1842034377115516977),(239,609136020532996765649785241748),(244,623994324093756118122775158932),(247,11437368682001281228821),(249,202326246514785),(250,14647097636781151133702),(252,454910295165706269),(253,139649251532840),(254,170981641928745),(255,102266259734690),(256,508960090381336593),(258,14020966716627682312237),(260,139654017310906),(261,68725987041360),(265,9076770979996205965335),(268,1139537164662710374),(269,6247229765881803170348101124898822),(273,93095700780472947628744754),(274,108202661339683947062591529),(275,93702598385748724437811206),(276,68623951143336044415560389809339465794),(277,42041541452770862013368939017590440104),(279,1585335795895246933),(282,13209201878897367883817),(283,628947897750361596845895565510),(284,4169419077550594138141),(285,7969961800084007035016),(290,13577366650331427348521),(294,72845344589573134576918664),(297,6641336828825178546205),(300,76472675441733133644497041),(307,4686022494356817559590),(313,138552828133500),(314,102266662445202),(316,986407079945412756),(317,169328347742228),(320,15975452372269852434468),(321,972865490508750857),(327,2695489),(328,572025878663061589),(329,1148554810352263384),(333,15975357804924149080102),(335,3800421130838011592726),(336,7969714102104635875461),(337,14942159957622517809158),(340,74961370620282755282534545),(341,572025879736524820),(342,563017030140862544),(346,623988277361513036796581281932),(347,4612194981816908152849),(352,3726548576804270317600),(356,4381522934052738601692297142878353),(364,572024229797994543),(365,131951194325124),(367,8080633274370245238932),(369,3136225744847800369181),(372,7969714098256210960517),(376,454910295165706260),(377,1134987380178100348),(378,51509734987502575367690101888523583492),(379,1148557009375518910),(380,887298196832829572),(381,896305396087570564),(382,950348591616016516),(383,124804368744580),(386,17047683135),(388,1603340847884836949),(390,572012681570418729),(391,1878125846431834148),(392,11953940565911115702276),(396,116561924366468),(397,125358017388676),(403,14130777964898897272868),(405,262474421489161483201370275844),(406,463918595878305799),(411,2924855),(412,126457663250566),(414,8458027275819689715325074676006918),(415,6936818032816577216652),(416,572019281861451817),(419,9335034403677772824780),(424,77380587431177754084917405),(425,15053020595190753755202),(427,923326993851793540),(429,932334193106534532),(431,986377388634980484),(432,1085494519158989007),(434,99143871148965503038455812),(435,1139514620446482479),(436,14021110831815758454861),(438,6896289168210393001981406527668228),(439,1544791301735039014),(443,72543814110944277440872584),(452,114358941220999),(453,4169459609947844509728),(454,1085494519158907076),(455,609136625549358436973670629513),(456,37480722248663321169739820),(457,69826572509271),(458,72846304058987637320040653),(461,7637744768020833730696),(463,2287580933617575141384),(464,15436669071),(473,69825498578973),(477,38388006873161354107592725),(479,4169401036213244305413),(486,1139542661348065367),(490,1071984270166769830),(493,102762605791365006471888902),(495,23623114769),(496,22951944211),(504,69827377405993),(507,103366367688842331442814982),(511,15975267724133830926357),(512,29319845709414272392757277),(513,75260207572503235834224669),(514,250093207781360736152234475573),(517,38387453443816993757503524),(521,463918596079730729),(522,1391681012522197021),(524,633901773527669425848832401568),(525,954848891298914397),(526,9187550532977523703905),(527,25636626557),(538,16912916604),(540,3449173),(542,9408924972111030304974),(543,12545173129390964776980),(545,4612235513112969232461),(546,42207532655818064223487422742362464392),(561,1387137825644060713),(564,1531279404482338836),(582,1135030266232471708),(583,1148554810352247000),(584,1751958533391728684),(601,309519165997544756919495286842),(606,4686036006802215575572),(609,8523849760),(614,70126147137343280272146580),(618,9445872495206566863053),(620,15436906723),(627,69827377479728),(628,9335174029560744943764),(629,1153060607123431581),(638,1612356293946564646),(640,77078356174462170967818414),(642,972895731307806868),(643,76170222797047273213313074),(646,1026939476591943827),(647,1144046262788145325),(648,1148557009912176828),(652,1153060608063275196),(658,131957302001805),(661,69826572509225),(663,262463237744544753136515039236),(666,1035890043883544624),(667,1135025313731870844),(668,69826572460061),(669,1531279404348096532),(670,1148541614400569430),(671,572025879736918064),(674,13209264929291949719559),(680,1531277205324841037),(681,13429788193594314162220),(685,1085494519158710445),(692,77078356174462170833584300),(703,13503584177088541343790),(704,13503584176538181550126),(708,193520556802127),(710,1085497268072390820),(714,633902378470275652120437309614),(715,1144046262788145326),(716,1144045712428351662),(718,1720444884227842110),(719,6896281736338511092681136326983686),(721,16644374581),(723,202326246514736),(726,77380661434351571055165597),(733,229256697700378),(737,8855419053362740609158),(740,1135025317423448188),(747,571991241093677076),(751,76473708756679523212951740),(754,1878056573507805204),(765,8523368657784918950023),(766,9335160511064878801074),(767,566270737003108190863321081952349697998889),(769,1540401502701821959),(770,9298113844446847803421),(778,56631627259945),(783,1148555905367113890),(786,633899657944423628240766910672),(789,940872212773703600151911235604),(793,24764211307),(794,7859114702455671259283),(805,762603104460553606615871422470),(806,4169428084752466501714),(826,16912449632),(827,1769950938648330244),(828,2535563671855190644012429787316228),(829,563000536660877332),(830,1751958533056086060),(831,1823994134176776196),(832,1842008532686258180),(833,990910679572619397),(834,1878069770264682516),(835,4612122918172334784544),(836,12544348973408069525572),(837,1148554810352263394),(838,1108004270018969747),(839,508966136889983024),(840,628924319453546936595252944936),(843,69822545526804),(844,3318029),(846,3252501),(847,3186967),(848,238051045842985),(849,3318043),(850,3350811),(851,3416349),(853,1148550411634647175),(854,3547421),(855,30528513261094473681895444),(857,3252517),(858,1116972981668618372),(859,1477234009930588168),(862,1080995317242536140),(864,123709353918621),(865,32644723813277031559643172),(866,609136625549358436973670629510),(867,3547433),(868,15385134030717125541914),(869,14352044320389790793794),(870,1783483730447679532),(871,1819512527466643500),(872,9445746396616225054880),(873,572025878662684689),(875,563012082606710825),(876,631424684523288059518985633960),(879,3547445),(880,9335047913926496157736),(882,69824827269142),(885,3547447),(886,194072191664211),(887,14942340130748496445506),(888,9224493560170953719986),(889,1878069770264682532),(895,3547457),(897,3252549),(900,1013427024684040328),(903,1148557009711145135),(904,3481929),(905,563003285104361501),(907,756685010740740136),(908,1026900988382969956),(909,14610298737421724516418),(910,138555176222816),(911,1134987379439861884),(912,1143994578694602878),(913,89469366052500624518725640),(914,34156213174254881670037540),(916,1139529467276009619),(917,419245490143150343068998153411226543398932),(919,68725181423645),(921,170432825565222),(923,3449175),(925,62128917037073),(927,41875225674209645930340890209701494924),(929,963850593599782998),(932,1085469776657268881),(934,175930384064541),(937,1035908187637710950),(938,77379554481080115515359377),(940,15385071001765033975876),(941,314474553079800151935713714244),(942,3481957),(945,34156213151733582917926950),(947,8449626711987857039533),(948,3481959),(949,436886550471843857),(952,4612194980717128245333),(955,616566985794377865346520776836),(958,9445872508950864920789),(960,309519165997544756919495245870),(964,3481969),(965,940903648830014760769889140861),(969,9445872513899338244253),(970,1878056574514536489),(971,9335065929974743187604),(972,6247244621162274576897000062631940),(973,279807395833728110513388732462),(974,136354073264332),(982,1153061709319733421),(983,74356907868122316830261331),(989,118207298977924),(990,9187514495383337353363),(993,572025877857435677),(999,193521630584924),(1004,76473745654667421699965096),(1005,572025877991768086),(1007,1139528367697264668),(1008,1032512118910716580204273639445),(1009,77380144857964065217847501),(1016,572025879736934453),(1021,860291444757594268),(1023,15237582624166085582910),(1025,68727664812061),(1026,1711436586065551445),(1027,34088417493014),(1028,126038486647600380874498089),(1029,175928370339857),(1030,307042076661112988414421516332),(1032,563017030140674077),(1033,8117346605888185802900),(1034,1040450275608510599),(1036,563012082002665504),(1038,11843381705806361255968),(1039,208915598696540),(1042,633901773859764859622353707156),(1043,1032519071120181582840877195332),(1044,1878056576125411364),(1046,31133566403653505653219348),(1047,123314344747336099095494722),(1049,1148557009375371469),(1051,77380144799408472895103136),(1063,1441221706256818193),(1064,959359089606967336),(1069,2039860),(1070,9335047913376740253780),(1071,170428463538214),(1073,8892375605649576943782),(1074,572025877857304605),(1088,13134545706772720951337),(1090,42540427933789595742189732397735125202),(1092,136349240836228),(1094,1585320400853270557),(1096,932341890627543176),(1102,981901280825409620),(1111,981902380337037398),(1119,1139547059999383758),(1126,1720444884832018511),(1132,1531292599561445461),(1140,8449599696438547423365),(1142,1148531168368721960),(1144,14228693133),(1151,188023401275474),(1152,1540287703248683087),(1153,11363649242107861958661),(1154,76473745654672370307825840),(1155,210015244755006),(1156,1531277205459083284),(1158,3416421),(1159,105016045478050),(1160,3383639),(1161,1396163716596441095),(1163,3383607),(1164,3416445),(1165,563012082338471968),(1166,8892262976621531725960),(1167,175924612145169),(1168,1031442526463705285),(1169,1139528367697362984),(1170,25636626491),(1171,1657386792661942313),(1172,4612235513113439019090),(1173,136348636864561),(1176,77380587570808037050065044),(1177,1333127614860410916),(1179,3383679),(1180,8523849820),(1181,6936791011218812985484),(1182,116558367064148),(1183,3121521),(1184,1148557009912430812),(1185,623994323245169848737755209778),(1186,463918593730748438),(1187,3579082728200118861844),(1188,176480140107868),(1190,77380587593326032367927453),(1191,77380144799410672119685280),(1192,3137889),(1196,426024),(1197,1013428673481703560),(1198,13135468944695324999685),(1202,3416405),(1204,572019278640160788),(1205,3514721),(1206,2892097),(1207,1391671665398423588),(1209,1144031413340717084),(1210,1031441426817859781),(1211,1031444175731146949),(1213,9372085527155850346583),(1214,25636626554),(1215,3137857),(1217,2629943),(1219,10469310492),(1221,227053312294950),(1222,53332488298513),(1223,136905774579798),(1224,756686656652083240),(1226,3023207),(1227,136349441753140),(1228,77380587629366377950445736),(1229,1153060608666992819),(1231,262470492037476332793191841836),(1232,1589824000480419869),(1233,175934678630432),(1234,139104865665236),(1235,41376907172466382389112919395623305348),(1236,3416373),(1237,9445872508949925167261),(1238,8302030245798761267240),(1239,1445712109395943465),(1241,9371648620261259255829),(1242,9335137995816192155860),(1245,8449622214436684669076),(1246,29319845709414273399390228),(1247,3514709),(1249,3383655),(1252,210015244476478),(1253,5132024103121443089840328007811204),(1254,1878047778421514260),(1256,562997787881807901),(1257,1531305793096949842),(1258,17114431584),(1259,10134519894),(1260,34088417542176),(1261,3121509),(1262,4169419053360532946964),(1263,1139536064413335652),(1264,279252317310844960),(1266,136903425425460),(1267,170432825540646),(1268,27649359904),(1270,69822344118304),(1271,572025878327312416),(1272,1121513419298078901),(1273,4169419053361137000486),(1274,1445681871416770568),(1276,175928370511901),(1278,572010482345754653),(1279,1585320400853245984),(1280,572025877991956550),(1281,1819630178902294560),(1282,3449161),(1283,16711122996),(1286,572024227046506534),(1287,16644841676),(1288,51509735027119074365772026651791638532),(1291,1139514621721690274),(1292,3449129),(1294,1153058410315186389),(1298,20669964324),(1301,8117414171977224265868),(1302,3099179116718851145732),(1304,170428463489062),(1305,1139514621251829917),(1306,13134536697924198768681),(1307,4686022487209253781536),(1308,3099179116718851170310),(1310,1153058410315186391),(1313,77380587593332631719485585),(1317,4612172460519632535584),(1318,23689936928),(1319,53332488470560),(1320,3579082729299630407712),(1321,188022327517254),(1324,279252317310812180),(1326,563017030140919840),(1328,1153058409375523029),(1329,14362927238),(1333,4169401048307872350216),(1335,1711436586065731629),(1336,3514697),(1337,436893148481191965),(1338,2951794330158475034632),(1339,1711436586065731685),(1341,1531279404817883156),(1342,1531279404817883218),(1348,15385147574503101579341),(1349,3579082725450399875080),(1352,1121517267924459677),(1353,4612194980717128228946),(1354,851279847053607069),(1355,5192923328738667914020240177209492),(1357,1878069770600489028),(1360,34155881083315910609518624),(1363,1157562001888608368),(1364,1333091880732508177),(1365,29319587432472643843104788),(1366,34155733486841473364394004),(1368,10920981453922841731110),(1369,7674566190327542120583),(1371,139104395993301),(1372,6493974575108024533128),(1374,122406174444905658178486278),(1379,3481897),(1380,3726521555206640369705),(1383,9445881522749001547966),(1384,117661570228358),(1385,972894631594008597),(1387,69827377725472),(1390,1927609366165757972),(1391,972863841108107399),(1392,169331569106985),(1393,169333045501972),(1394,9445818464106941358256),(1396,594278926303732229409510375560),(1398,3579082725449997352992),(1402,1080981018557595760),(1403,37783433323425291303231529),(1405,7674732831760427630725),(1409,594278926303732231058777817224),(1411,9445881522749135790293),(1413,8892267488468502978696),(1418,66497856833787026402869393),(1419,631419243840446821342454792354),(1423,314470321470415540720478142508),(1424,77380587593335930254500013),(1427,196266382622740),(1430,9076870067985173766183),(1432,972895727750643848),(1433,990910679573217413),(1434,1612345298226176041),(1435,9445872513900143747260),(1436,8855473099851636269140),(1437,1080981565830127687),(1439,1603411766250586148),(1441,1603336999258103813),(1445,9445881521099733713007),(1446,572017629976723488),(1448,1612345298024325127),(1449,131951059410985),(1450,9445872506201682968733),(1451,66497856797758229383905413),(1454,208915733127260),(1456,140203169251430),(1461,1720444885033402430),(1462,1130533264211607716),(1463,1135032458745126981),(1465,1477242806694608904),(1468,106397278519729432731918365),(1471,9408654724793481052317),(1472,175929444081696),(1474,1585320400316006429),(1476,118209647976595),(1478,515045625780947561594479673489),(1479,4685909893919564873760),(1480,170430141284371),(1481,1531277205727518788),(1484,1585320401255530525),(1486,1612345298024710185),(1489,16644759756),(1490,13208440776058035019846),(1493,4259921471595760309233238658562033923588997164),(1498,170434436153382),(1501,564567156693471044646867304605),(1502,208915598639163),(1503,136353871487108),(1504,17114792032),(1506,5132024103121443089840328007811219),(1507,307042983687519092713074475052),(1510,138552894537852),(1511,1603340847884836932),(1515,3099219652963989602310),(1517,1787976885251268612),(1522,108312969494662),(1523,1333088032240345093),(1527,210015244632123),(1528,8892262985418631422092),(1530,1819512527466668073),(1531,69827176153120),(1533,1771099122801142136840),(1536,277331515939669825596911108140),(1537,1139547059999326365),(1538,1139540462862303419),(1543,990910679573217437),(1544,8412688192243149996164),(1546,11363649242107862130708),(1547,9445872508951535780027),(1548,3099179117818564100100),(1551,1026940575633998021),(1552,68916815471344631917691028),(1553,2941239),(1554,69823149596710),(1556,1535794549719973938),(1557,118211728097364),(1558,1121517267924459668),(1560,53332488355872),(1562,1148557009912430780),(1564,13577366650332836921392),(1565,1585335794821406752),(1566,193522435891229),(1567,436886549397905416),(1568,9445881518900173586555),(1575,9371702656311170359336),(1578,3578947602616963858461),(1580,66498484090639526938181777),(1582,8892267488468502978700),(1583,140200551743650),(1584,6493974569610130817159),(1586,1148554810352271576),(1587,193520556695584),(1590,130307430326404),(1591,9372026945720910798888),(1593,170431214927919),(1596,180333934338116),(1598,1117012568382750917),(1602,1148557009375502556),(1603,92369111253032),(1604,9335065929974743072916),(1605,9445872513900143747292),(1607,486445391383273513),(1609,222108462866476),(1610,188024743452694),(1612,3800466178931396591648),(1613,69827377725502),(1614,572025878662856733),(1617,15436669062),(1618,74357424381469331744276614),(1620,1720444884228038718),(1621,34156213124709237045723168),(1622,4612122918174616453142),(1623,62870636653085369849487496),(1626,463926293131092053),(1628,4612149942521160179750),(1629,1121526065091354820),(1631,9076770979996407218326),(1632,1121527164602982497),(1639,20669964308),(1645,98967322140813),(1646,193520556802077),(1649,77077913146324988097437841),(1651,66498483964537087903039633),(1652,1387155418031472669),(1654,69827377381414),(1656,1148550411634647238),(1657,9335178530960543547549),(1659,238047824592916),(1662,9445854497302006997205),(1664,9076770979996205965462),(1666,9335174015816044224660),(1668,972894631594926228),(1670,34088216166422),(1674,1153058409308528856),(1677,71335183677961894102401192),(1679,9335137996365948010660),(1682,170432825540630),(1683,170432825565206),(1684,227054990303302),(1686,76473745681695617137934504),(1688,1121528264248836324),(1694,1139529467276443805),(1695,139102651064477),(1696,1878068121400131637),(1698,76473265944715673285705885),(1701,15089819494550180372486),(1709,202317723713553),(1710,972863841108033671),(1713,14564368470),(1714,15385147558008279416877),(1717,237503035449436),(1718,1603336999258464292),(1719,170430141087763),(1720,8892344050210917433480),(1724,13503584176538181550119),(1727,1657386792662081584),(1730,193520556802065),(1734,1130524467044843668),(1736,69827377405990),(1739,1657386790648406055),(1744,1022438075987951764),(1746,9335174030110970544343),(1747,136903760986196),(1748,9482747966750479745108),(1749,1121528263174127700),(1750,136349979156614),(1751,252559716987521837668862312452),(1752,391858250913751047),(1753,69825901289513),(1756,4685981961959768571952),(1758,1008926177124515936),(1759,262470492037476332790507159556),(1762,103915929854108),(1765,1720444885033427047),(1767,1148550411634647206),(1769,9076870068535266394247),(1770,1396172513494868009),(1771,262470492369526738817313333252),(1777,163284255154217),(1782,454892702644117512),(1783,9445881521099197178046),(1785,1387164214124494889),(1791,13577375657532226019376),(1792,1860056472005304382),(1794,27717001338),(1798,13134545706773861802025),(1802,1657386792527724585),(1803,175929444253737),(1806,175929444253741),(1809,15385147574503235821645),(1810,762603103169222970812420751366),(1814,1585320401323032605),(1815,227056064061481),(1818,12545173132139743846429),(1822,17614319690372888063741565640026431525),(1826,25502392427),(1827,1387164214124453908),(1828,1153061709319823535),(1832,1387137825308483604),(1836,1720444884227702831),(1837,7305658333200229924999),(1838,125359426093156),(1845,1612349146650951721),(1846,1085497268072390852),(1850,138548599619708),(1854,1477234008655208465),(1855,1878056576125411410),(1857,1135026966690889852),(1858,1035947774888738918),(1859,9408979013656687059101),(1861,981897982156013608),(1864,14020912673430140526628),(1865,8782530966338594028248931724574726),(1866,13577312604387119980577),(1868,1603338098971279396),(1872,10804756496),(1874,1121528814003601508),(1877,6494042131851214160008),(1878,14315123785353289572356),(1879,7010550964266418225297),(1884,9371648620262064889941),(1885,9445881522749001294014),(1890,7748194936498077199857503061884972),(1894,1148557009912299708),(1897,16644235396),(1899,1117016417478754461),(1900,1117016417277452433),(1903,17114792140),(1907,4169419077552741957661),(1915,37783101282035265012547652),(1916,2515296122367639844610651296153604),(1920,1384500),(1922,9150657044827889516646),(1928,572025877991956559),(1929,1153060607593504956),(1932,1116978476005171285),(1933,1400676115739484201),(1934,16644841598),(1949,227062506512466),(1950,572013784303312937),(1953,8523137056),(1957,1139540462795194525)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2749243 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5409282a5134d 0x17c405686c50012 0x145c26b810d054e 0xa9408d40ad818e) (w 0x143a08dc51709ae 0xde41528d1b0fb2 0x9cc1a385611976 0x4340278029054e)) (q (w 0x31c660851709ae 0x49605683ef012e 0x102a0a3c5610235 0x19b42d784ef030e) (w 0xb4c25a82a7028e 0x15b426b804f0016 0x345420880971982 0x145c15280e30852))) (q (q (w 0x51c1158e82828f 0x2b41f78125054a 0x43406384d70a2e 0x129c056c029054e) (w 0xa415388d30142 0x7dc13a86f08143 0x18644e5859707ca 0x135c1ac835d0096)) (q (w 0xe243ea40c78a2e 0x336c3dc86ff109e 0x19b409786490b6e 0x345415280c71096) (w 0x2c1698029096a 0x33042b68359009e 0x1b140048011012e 0xd7405084d70a2e)))) (q (q (q (w 0x462f882a7015a 0x2c45a6815b00ad 0x155c11b86bd00a6 0x9cc49183191976) (w 0xe3c0048011085e 0xa9c25a85f10d8a 0x13c00582d30052 0x135c056835906ba)) (q (w 0x284660856d0a2e 0x2f1413a4011812e 0x165c31881f70152 0x17c4025811b0bfa) (w 0xd641ae804f0026 0x25c66084d7015a 0x345428b82a5054e 0x14e05080110852))) (q (q (w 0xf45f280af0631 0x19b42d784ef1976 0xfa468a805500a6 0x145c66080110852) (w 0x2b41ac80a109ae 0x12d415385f1009e 0x16142e44011812e 0x32c08f404f8052)) (q (w 0x17ec680871f1d06 0xa043b040538a6e 0x1560c788a31ada 0xcc451a8337020d) (w 0x15428280370602 0x179c268805301aa 0x17c4027841d0bd2 0x31543fb851b09b6))))) (q (q (q (q (w 0x99404c82930016 0x4421a80e3031e 0xa404b82a71096 0x308402a404f8822) (w 0x14e26d85e709a2 0x1542e583270c89 0xda02ac18f1146 0x10742b6805507c6)) (q (w 0x1fdc28d84db00a6 0x264149800b18aa 0x212c008818f04ca 0x10440148097054e) (w 0x36417888a280a7 0xd640294055816a 0x1fdc02a804f06aa 0x63c132809918aa))) (q (q (w 0x44425843501c6 0x13e04b82a70052 0x49c15085e71821 0x1b943ea8ea101ce) (w 0x13c13988b5026e 0x2c62a87f700aa 0x136c04b80990526 0x10d4071818f04ca)) (q (w 0xa4153884b0022 0x30441f382f2809f 0x39c3ea82a10222 0x1f52029c6e5026e) (w 0x5940c782c9026e 0x15e13280790fee 0x15c73a84b10201 0x212c03c87f707ce)))) (q (q (q (w 0x12c401b405784ca 0x594029800b00ae 0x4c13988b504f2 0x1fdc02a818f09b6) (w 0x99402788f500f2 0x44425843501c6 0x14e04b82a70052 0x17c41f1807d006d)) (q (w 0x1e43fb805509b6 0x38c132804f11ea 0xa4008884b086a 0xde0298097054e) (w 0x1dac02e823b0fa9 0xdc451830702a2 0x1e43fb805500a6 0x63c02788f50496))) (q (q (w 0x212c21a80e304ca 0x4401482a7012e 0xaf40df8b16806f 0x179c2888a33058a) (w 0x129419a85fb002a 0x14e1838838809f 0x1565a9876b0fa1 0xc7c14087150691)) (q (w 0xb6c257868d0016 0xc1c02a806d00ce 0x17c4423889f031e 0x12c00882a7012e) (w 0x15602e8411006e 0x15e008824b1bd9 0x365c29d83dd1b5d 0x1ccc0f781950092)))))) (q (q (q (q (q (w 0x416982811a4e 0x25943c680770dd6 0xd3438a870d14e2 0xedc02b883900a6) (w 0x44153809709ee 0x38c02e80550822 0x3d40b282a50222 0x1fcc0fc8a068093)) (q (w 0xa41538847113e 0x15601b804b0022 0x2b3a03bc029140d 0x2b242ff82cb0a06) (w 0x2c05c86550f2a 0x1e43f28307061a 0x17c4125807704ca 0x12402a8097006e))) (q (q (w 0x1aec11340798022 0x1d4433f84210dd6 0xf7418f8047017e 0x2a2c26085d507ae) (w 0x11647738aa1137a 0x20e43ee805302be 0x17c427b83b700f2 0x15400882a70002)) (q (w 0x307a024c0970092 0x2a46828471095a 0x136c00980490a0a 0x2bd2024c0370022) (w 0x281a02ac3e3102a 0x211c02a889f05e2 0x12c0088029054e 0x15602480b5006e)))) (q (q (q (w 0x16ac27183b51c79 0x25f4492879b0b96 0x24dc48687891392 0x1bec29985770aea) (w 0xbac5a686f50dee 0x1e6169824b0002 0x92c008830d10b5 0x13c3dd407d80aa)) (q (w 0x3f400980cb01aa 0xbc43f2404f8956 0x281c132818b009e 0xa4125807d0016) (w 0x12405a80370022 0x223203ec09700aa 0x13c4ac87dd1342 0x2aaa027c097054e))) (q (q (w 0x365c5d540a182be 0x24dc3c487470e66 0x1c9c39689650dd6 0x17ec1eb83f90e62) (w 0x38c38b896901ee 0x1f7406b80cb01aa 0x13c00581fb0142 0x210c41c8053076e)) (q (w 0x44153800100fa 0x15402480b5006e 0x205416d404f812e 0x13c1f180db019a) (w 0x12601b804b0092 0x20ec45882530fcd 0x136c07280d901ba 0x248c0148402809f))))) (q (q (q (q (w 0xdc00882a70092 0xbc44494055812e 0x250434b800a80fb 0x150472d833310ba) (w 0xedc03185ab0f8a 0x17403e802f127a 0x1e2455881d70356 0x63c60a86db158e)) (q (w 0x35407182db04ca 0x1543ef80d70196 0x13c49180b50496 0x441538049012e) (w 0x22c203ec0370096 0xa9c027807d079a 0xdc0258011012e 0x53475d404f8092))) (q (q (w 0x28cc12c813d10ba 0x1b9400586551c92 0x1f14073893d00fe 0x15c02e80630222) (w 0xbc44f80130be2 0x1f7c4f281650096 0x12c017889f00aa 0xdc0248923009e)) (q (w 0x1e1470a407d854e 0x16b461a88270a82 0xc3400586550143 0x15418387df00ee) (w 0x22c444983b70496 0x4c04b892300fa 0xdc0258011054e 0x121c3f340558092)))) (q (q (q (w 0x25c50388250472 0xa9c41d80110052 0x216a03bc04b1162 0x1dc32a800b0682) (w 0x154072883b1162 0xdc0258049009e 0xde00884db054e 0x1ee46b685cb0c8d)) (q (w 0x63c16982810ec2 0x446d382a501c6 0x10a421782731246 0x1261538029006e) (w 0x8f41ea81ab0d85 0x24142a0839d09a2 0x186c2c286390c4a 0x28cc4a681ff10ba))) (q (q (w 0x146c521810f1616 0xea41db8dab1b52 0x248c00980970be2 0xa4214842f04e6) (w 0xc3a025c011054e 0x18e43a386250a82 0x217430d84b90b0a 0x2c2c4a681ff088e)) (q (w 0x2272027c02f1486 0x13c1e2885d1e26 0x36a428d89ab021e 0x4400985f11b56) (w 0x10bc139802f012e 0x248a027c0290852 0x9cc00882a7061a 0x1560148429085e))))))) (q (q (q (q (q (q (w 0x25f42e085cb167d 0x47402685870ec2 0x36a4027851b1466 0x15411e824b1b56) (w 0x1f7c75087c50096 0x9940c78c55026e 0x25c01782d30026 0x10a421782731246)) (q (w 0x279400882a70052 0x10bc1398049005e 0x12601480370852 0x10bc139802f13c9) (w 0x12e01480370852 0x1494108839b10b9 0x28cc61a85690c76 0x18c0b287c51c92))) (q (q (w 0x8e402b87df00ba 0x136c00980970b36 0x185c15389230022 0xbc024800b0caa) (w 0x10bc014842904e6 0x2782026c04b006e 0x1346d58099014e 0xbc0258265031e)) (q (w 0x9cc15389230022 0xa401b8429085e 0x1d82025c0490016 0x13446b6804d8d42) (w 0x13e008818f0d16 0x13c45883b70141 0x4c04b81f90fbe 0x248c024800b0caa)))) (q (q (q (w 0xa9c014842f04e6 0x12c0088da7060e 0x2e42d80370852 0x28c04e820f0111) (w 0x6400a85c28023 0xde0b987548053 0x115c18385430eb5 0x18ec21d80288093)) (q (w 0x12e30b86550a22 0x13e4a085610a79 0x15623a84890051 0x15e23884830051) (w 0x44a03bc4a71b79 0x1b6c36f875d0f56 0x4a413f407d84fa 0x22613284c316ba))) (q (q (w 0x181a04bc47b01a1 0xb4c52c40998cc6 0x64c39240a184ca 0x2fba053c2470a8e) (w 0x7bc36686eb0f72 0x6cc49940a983ea 0x2c61668490815b 0x1c742518a011099)) (q (w 0x210419284b5005e 0x11fc01b40bf8016 0x109c24c84931d16 0x211c2518c4e806f) (w 0x41e5998716818f 0x23b2086c977080d 0x127c4d641138962 0x1254745411b899e))))) (q (q (q (q (w 0x46e41b811b0782 0x253a08fc8650fb9 0x49624c8e8b08fa 0x213208dc16d0235) (w 0x342405a84af0142 0x4e2093c42307c6 0xf8c684812702be 0x1ef438b41278846)) (q (w 0xa841e580850712 0x57c0b087dd0f7e 0x3d4214800b02b6 0x4bc0fd89ee825f) (w 0x2134093883908ae 0x49e42d884b095e 0x4be15287f101c5 0x212c423800b1082))) (q (q (w 0x4dc257884c826f 0x112c0c14127824e 0x1a143a38c3c826f 0x357438b413988be) (w 0x121408080d1027b 0xd5409c87dd01b2 0x4f20a3c42f06b2 0xf9c1ac83550202)) (q (w 0x4f621780b51a12 0x4f43ee845f1931 0x51c05a8d0907ae 0x10bc005884100ba) (w 0xcac3068802827b 0x117c05b80bd14a2 0x52e00588411086 0x74c1a482290e15)))) (q (q (q (w 0x20fc09b84d31dee 0x103c1808313064a 0xf5c0a587dd090a 0x210c41a80b51a12) (w 0x10bc005884106c6 0x30fc3df4137827a 0x103c38b830100ce 0x364242810101a2)) (q (w 0x4dc09c81470fba 0x10bc1ac8355027a 0x321c16441379076 0x40468480d1027b) (w 0x1f743df80d9090a 0x4dc0ad815f02c2 0x212c3fe8959085e 0x346093835906aa))) (q (q (w 0x20fc54d85210fc1 0x193465a8735108e 0xf64005884111fe 0x49c41d84570cf6) (w 0x256406888391096 0x40606b80e281a3 0x38c06b8c3d0fb9 0x24244b287470cf6)) (q (w 0x49e05a884b08ae 0x264406c81390fb9 0x2d442581271072 0x34042538e8a824f) (w 0x20e41f1885101ee 0x1f740af811e826f 0x4e62558e8a823f 0x35c08f884d094a)))))) (q (q (q (q (q (w 0x4dc22b867b01c6 0x49c41d85f30852 0x35e05a80d11096 0x1ef408fc2c903bd) (w 0x1f743df80f50852 0x1ff40ad815f02c2 0xba2093c5f30016 0x12b4745413782d6)) (q (w 0x52e0688147894e 0x21320a6c27101c5 0x10ec74584b11272 0x53e068884b088e) (w 0x546306844b14b9 0x2c420845b1931 0x5ec25881fa82b3 0x20d40a881590e36))) (q (q (w 0x10241eb83871086 0x2bec09e41599076 0x57c0b087dd0f7e 0xe941cb815902b6) (w 0x10241f283e71d16 0x53c4ac842f081e 0x35c068884b0ffa 0x44c34840d78296)) (q (w 0x35c41c800b1082 0x52c41d80d11096 0x10b406d815681a3 0x4f615f80e281af) (w 0x9d20a7c19f01c5 0x374071415784ee 0x56614680e281bb 0x38a0b9c93b01c5)))) (q (q (q (w 0x33c07140df81be 0x5ee14480e2819f 0xb1a0c0c28b01c5 0x9bc071418384ee) (w 0x67e15c80e28317 0x38a0d4c2bb01c5 0x68c07141a18342 0x69613b81a48347)) (q (w 0x38a0e9c28701c5 0x2a5407141db8586 0x79650b80e283c3 0x38a0f3cb8901c5) (w 0x143407141eb9776 0x34e06980e283e3 0x38a0fccce301c5 0x9dc6e2420f89d6))) (q (q (w 0x8565bf80e28423 0x34b2110ce8701c5 0x9dc3fd422784ee 0x8ae13b897a8453) (w 0xad2118c2770eed 0x27c4071423784ee 0x8ee3b380e28473 0x7a2129c2770a0d)) (q (w 0xec07141e984ee 0x98621a80e28077 0x38a137c2770551 0xf2c05240e38ab6) (w 0x2284005889884e3 0x754596834a84eb 0x11cc242802883ab 0x9d401788aa84ef))))) (q (q (q (q (w 0x78458a8214850f 0x62c0cf81588513 0x2f3c4ed862a8317 0xa2e2e68802833f) (w 0xa3611385210131 0x270c14b85d31739 0x6ee01781ba8527 0xa964d48965087d)) (q (w 0x22d4154c1b31b21 0x22ac6328661116e 0xabe41d86070016 0x37fa158c2a91075) (w 0x2c45942b58496 0x22da158c2b11156 0x245c39982b98946 0x6cc1328ce90daa))) (q (q (w 0x20ea15dc00b1156 0x22a400588ab0c2a 0x216c15ec8b3054e 0x1da427e42bf9166) (w 0x15bc133c6e704ce 0x1f9a161c2d30e66 0x11e424088930576 0x22c416188b7009e)) (q (w 0x22ac41d81b3051a 0x33b415c404f8016 0x216c132804f116a 0x10c400588ab0366) (w 0xa9c45982bf1076 0xeec33d404f9166 0xf9c608428d88ae 0xffc3c48e948573)))) (q (q (q (w 0x18b452587ab0f4e 0x3ab215dc4570cf6 0x1b7c1ff8a250162 0xa9c45940b18186) (w 0x18dc2588054857f 0x5841c542c78c2e 0x2864554424f849e 0x6cc124880b0df2)) (q (w 0x229c459800b1156 0x20ec0b587c7009e 0x284413f42cf857e 0x74439181890046) (w 0x1e3c37586c70dbe 0x22b43b18d7f0652 0x6cc02788a710da 0x22cc132800b1156))) (q (q (w 0xafc41d88b10496 0xb2c0fe8dd48047 0x8c2b68acf03fb 0x20ec00588ab1162) (w 0x22dc32a898f057e 0x243c2e040239166 0x268425d42e1959e 0x28cc3f382e982be)) (q (w 0x111c6d382e10b16 0x14844cc85570172 0x195430b880f166e 0xb8430a88a885c3) (w 0x22ac45b898f0046 0x13c45388b30016 0x22ba011c2bf1076 0x11d409d823d17e2)))))))) (q (q (q (q (q (q (q (w 0x18bc3f382e50f26 0x28746d380751c6a 0x14844cc8227055e 0x213c3e382351152) (w 0x2b1c3b486f50cc2 0x245c45889a912ca 0x1ccc16186e30dce 0x22ac0d9802305a6)) (q (w 0x13c45388b30016 0x8e15f82cf1076 0x270c51882cd0449 0x2b842a786d5122e) (w 0x13f203ac1b3191e 0x18a416586091696 0x245c4e187ab1462 0x8da09dc6d50dbe))) (q (q (w 0x21412d84f506f2 0x2a6a112c24d0ab2 0x89e22b867b0fc2 0x89425884a9115d) (w 0x1f1c09d8a25030e 0x43c1298457131a 0xabc50e8da70216 0x22dc167865b0a42)) (q (w 0x8c45a82b1131e 0x6cc15e804f114e 0x2c45582bf1076 0x1c8a085c2651166) (w 0x1b8c35f8a1100be 0x20ec0d9886d115a 0x35fc4ca84fc80bf 0x18a4022c60d008a)))) (q (q (q (w 0x152402f8919177a 0xedc06182bb0a96 0x21b46d384570cf6 0x8c45a804f114e) (w 0x22cc00588ab0366 0x42c458824b04ca 0x11202fc2bf1076 0x18b45de862906d6)) (q (w 0x21b448c8a9b1aca 0x115c125800b1156 0x1c8c0e480ac808b 0x11409dc6e30d7e) (w 0xb3c22b867b016a 0x13c4538023116a 0x22ac15f883b0366 0x22c413288b30016))) (q (q (w 0x4ea022c05f0216 0xafc41d81b3059e 0x22c4459800b1156 0x28441948a6a8277) (w 0x92c1df81b30392 0x1744eb81108393 0x7243738ac70e46 0x118c0c3878b062e)) (q (w 0x26a448c8ccf144a 0x1c4c3f380d90276 0x17c0228893076e 0x229c167886d115a) (w 0xaf401188b5009e 0x22cc00588ab0366 0x42c458824b04ca 0x22cc42d82bf1076))))) (q (q (q (q (w 0x6cc1338dd48047 0x1760a68634808b 0x6ac0d98dcf11b9 0x6ac0d98f0480bf) (w 0x4ee40685aa8217 0x26a409680250509 0x34442440258d4e 0x1a020e4c83d025b)) (q (w 0x6840ac4225808e 0x7e403f8bf084a7 0xabe2428c5884cf 0x3ec07c86e1020d) (w 0x108c1f18421095a 0x27a07cc8490be6 0x356c6bf87bf047a 0x15bc5d289c30f06))) (q (q (w 0x3be204fc00b1082 0x391c4ae84e104d2 0x381436a875704fe 0x18fc31b817b0c12) (w 0x134c04f88470cc2 0x25dc1b8837b107e 0x14405a830106fa 0xd8c68484070082)) (q (w 0x20f442686e10672 0x12bc25384ad028e 0xf8c4208835093a 0xe8418f86230846) (w 0x27e424800b01f2 0x52c07cc49d1079 0x213204fc849013e 0x148407240fb8cba)))) (q (q (q (w 0x44a083c6610c0e 0x313c41d41478906 0x21240058841013e 0x25042b081128297) (w 0x394424814b028e 0x16fa089c09f1076 0x266437083970746 0x211c33085210aae)) (q (w 0x20ec07288490226 0x2241fb4113813e 0x246439b8ccf04fa 0x1ec43d981b90dbe) (w 0x182c4838a0d0f72 0x20ec1f7884d03f6 0x21240058841013e 0x22613281131096))) (q (q (w 0x216c044811b0db1 0x34441e842b0016 0x3a4a044c8490226 0x1ee40dc86eb1722) (w 0x7ec132841f141a 0x2134305811b90b6 0x21240058841106a 0x44c425809f1076)) (q (w 0x20f4251808909b6 0x226424811301a2 0x22432e866718dd 0x20ec08980d1107a) (w 0x21240058841013e 0xe4c24e883a8113 0x24645ae8457107a 0x22441c8dcb0f62)))))) (q (q (q (q (q (w 0x19040fd8648813f 0x2c466741138ade 0x6ec26d884310b6 0x387436f80891072) (w 0x44c3dc81fb0dfe 0x27e04f88490c82 0x20ea058c6611331 0x182c41e819d0236)) (q (w 0x20d4058884b01a2 0x27c423864109b6 0x1584745409f9092 0x248c4a084ab094a) (w 0x2134044884901a2 0x126c42640b1813e 0x2c441e809f0237 0x20e405f8848813f))) (q (q (w 0x51e41d80bf8112 0x27e058883d013e 0x2122058c2d51cb1 0x27e04f88410016) (w 0x49a07bc0f71cb5 0xec41a14127816a 0x304152414b8606 0x9a64e881ba82f7)) (q (w 0x20e40ce883b10b6 0x20ea158c7dd0112 0x12740058841018e 0x211a063c8490562) (w 0x2c0ce8841025e 0x27c240884b1092 0x2fc41d811b018e 0x10602083da817f)))) (q (q (q (w 0x123447883790e7d 0x20f4311812c818f 0x216c424411b817e 0x22417488388563) (w 0x11d424481388577 0x111c15882bb0fba 0x212c05f883d013e 0x20e408d81bb1076)) (q (w 0x44c42041398112 0x1d1449b88490016 0xedc04f84470972 0x4e442680bf107a) (w 0x2fe2148da4813f 0x27c42388490a42 0x22441c81bb1076 0x6ea04fc11b1096))) (q (q (w 0x137c37941138522 0x246422b862d1536 0x1a541ef80648237 0xd0c02380bb0cee) (w 0x3ea023c3b716e6 0xadc3df8037025e 0x14c21380991096 0x21042f9883f0112)) (q (w 0x27c2cd800b0a52 0x1ec45d540379092 0x210c05489cd0e8e 0x15bc0538411106a) (w 0x22441c800b1082 0x6dc0dc809f107e 0x210442681fb0586 0x28f2032c3b70016))))) (q (q (q (q (w 0x20f406880650caa 0x17cc29482b1006e 0x14c2cd88490016 0xde04f883f0112) (w 0x13943b084110501 0x20fc005884109a6 0xac40448839013e 0x27c41f808900a6)) (q (w 0x196257884d1092 0x1ee43d883ff1399 0x1dbc021867d124a 0x1012021c2650aa6) (w 0x7ec02184550762 0x22441c84111086 0x210404f883f0c46 0x1eba053c84d0016))) (q (q (w 0x52c2a8831f09f2 0xd4c6a5864a8153 0x31cc39985450152 0x20d4421842904ca) (w 0x134c2f980891072 0x27c41f800b1082 0x270c4df81851726 0x1d5c3af86eb0dbe)) (q (w 0x64c05383090ec2 0x20e402980650562 0x134c01b812d0112 0x2c420809f107e) (w 0x196257884d1092 0xd3c4ff812706d9 0x7ec13280430a8a 0x3a6410382b1032a)))) (q (q (q (w 0x24344e1874b0612 0x1c2c38886eb12ca 0x134c03287150e1a 0x188c424800b1082) (w 0x210c257884d025a 0x22402984111072 0xde01b809f107e 0x3e2021c4930249)) (q (w 0x7240a38037806e 0xde04480371246 0x6ec424872f10b5 0xdc3ee80891072) (w 0x29e060885a80cb 0xdc3ee80891072 0x11640af8aac8153 0x11942a1819e81f3))) (q (q (w 0x20f421380991096 0x14c29480a901f2 0x20e404f883f108e 0x17cc01b87dd0112) (w 0x2c42080651076 0x173420a8ce88133 0x2b744df83fb0baa 0x1f7441c884b10b6)) (q (w 0x20fc0448053006e 0x5b402140f9813e 0x19441d842701f2 0x216a07cc0990cce) (w 0x109c021815b0142 0x19441d80990cce 0x1194425849b109a 0x1f74044883901f2))))))) (q (q (q (q (q (q (w 0x29c032883b006e 0xdc3ee80891072 0x81c5cc8bc68087 0x1d743a383091ada) (w 0x26f439689650762 0x188c0bf80a914f6 0x20f4068845902be 0x20e441a80530086)) (q (w 0x134c01b87dd0112 0x27c41f800b1082 0xde42480990b36 0x10e3ce800b1d09) (w 0xb4c46e87ff13d1 0x23cc25188fb0456 0xe4c46e4053896a 0x196447d822b00cb))) (q (q (w 0x23cc029815b0832 0xa9c21684b5156e 0x2692029cf01057e 0x216a029c053054e) (w 0x26c13a89a50c2a 0xdc027802f01ca 0x2adc4d2404f80a6 0x2264dd8a0e80a7)) (q (w 0x185c2ca82110c75 0x26e56986288133 0xe7a04fc60d1009 0x8411240a780c6) (w 0x9d2010c34d0686 0x13dc00588f908ae 0x106c30287f68153 0x2c78c827481a3)))) (q (q (q (w 0xbc45b40e589ee 0x19447d40f9914a 0xcb40be40659166 0x27c38d84dd0cf2) (w 0x3504512862716ba 0x182c4d489191c46 0x2ec061826507b2 0x3ec3d8897c81f7)) (q (w 0x1ea07dcf110c16 0x14ec1fc8627040a 0x26fc37b87ab0ede 0x1b744d486df0d96) (w 0x333c25e844f08c2 0x182c78880fb0cf6 0x1e4c0c140fb87b2 0x7b40fb804b0052))) (q (q (w 0x2c2808ebb0952 0x12e32a85ef0c2e 0x6ea092cc231739 0x32bc10a41278d12) (w 0xda096cb0b03f2 0x6cc53a406b80d6 0x1d5c4e18234825f 0x1ef209cce0d1bc6)) (q (w 0x3c6214800b01e2 0x333a0a3c8850c6d 0x26e4d489190136 0x520a5c6150e31) (w 0x1da0bec48308e2 0x9c60c4077895a 0x4640678140804f 0x12942558028819f))))) (q (q (q (q (w 0x5065b6863c8053 0xbe20bfc48710b9 0x3f421041838026 0x109428288890be6) (w 0x4c17e82fb0306 0x3c6c399872081fb 0x41c38c85ef0366 0xa9c21780370462)) (q (w 0x3f43a1879d0086 0xd6c0c182ff05b6 0x1c7c009835706be 0x3f411c888881fb) (w 0x3f600982fd0306 0x1c641328f1b1769 0xdc11884210366 0x60c17f82a70852))) (q (q (w 0xb6c02182fd05f6 0x3f41a3879d0be6 0xd6c1ab871f06be 0x1da07ec85b0026) (w 0x5bc1504077893a 0x6161aa8394820f 0x30020c9cc3b0375 0x5d40ec41958a62)) (q (w 0x67e005830482eb 0x920dbcf110375 0x32e40dd4025817a 0x7660b782c88393) (w 0xa22006c00d04cd 0x63417a41fb82ce 0x896124876a831b 0xda118c2a7006d)))) (q (q (q (w 0x95c01b42398a4e 0x66e0cd803684af 0xda133c523006d 0x97401b42818a3a) (w 0x946128803684bb 0xda039c073006d 0x1bc01b407180e2 0x1a6034803680df)) (q (w 0xda0dec1bd006d 0x7140e1403783c6 0x7060e281c08387 0x6920d3c1c5034d) (w 0x71412f41a5838a 0x97e0e2852c83c7 0x168a144c1c50a51 0x3f444441c5838a))) (q (q (w 0x13c410b81a481fb 0x8c4444421789da 0x85c03a87188523 0xbfc0c180fd10b6) (w 0xa44444800b0ea6 0x3f642d888880eb 0x3f4005814b0ea5 0xb6c03a85210522)) (q (w 0x97413840759112 0x1b7c3d48e9081fb 0x1d20a5c731137e 0x3e00c8015001e) (w 0x6607980ef00e9 0x3be0058d310c0d 0x103a079c2cd0319 0x28720c1c4850626)))))) (q (q (q (q (q (w 0x2e62f780b9003e 0x35bc63980f30159 0x1b6c48b8ac7052e 0x3ce0d982650daa) (w 0x1eac3c5831313a9 0x2f405b81870166 0x333c5128463016a 0x230425788a701e6)) (q (w 0x9943f488bd0a42 0x636461800b1176 0x27cc45c81fd0095 0x2c45d81b31182) (w 0x207c5ce41fd84ca 0x1b5436f89c30f56 0x9c66518cbe842f 0x3752148c3170a09))) (q (q (w 0x24dc6544125824a 0x32940288cbe852f 0xa862f9800b07c6 0xb4c07dc0fb0375) (w 0x22ec30a8230854f 0x9a158c85b0016 0x63451282b78246 0x23120c6c3ef199e)) (q (w 0xadc05c41fd83fa 0x7f4667818d144a 0x994079894501d6 0x10bc24788c110b6) (w 0x2c45d88bd07de 0x2e611882b11172 0x118c649836f14a5 0x1b520c6c2650366)))) (q (q (q (w 0x19fc0c6c18d1a52 0x4c44a28db101d2 0xc9445e887104ca 0x216c1ec800b1176) (w 0x2e611880b9112a 0xb9451281cd06c9 0x333c5f386810e0e 0x26a456387110dea)) (q (w 0x1b9c48b80eb01d2 0x1ccc07d89450dc6 0x6cc30a82d304ca 0x22ec19288bd10e2) (w 0x2e4463885b0016 0xf1431240b98462 0x230a0e6c4d70a2a 0x16f432940b98172))) (q (q (w 0x324c42f41fd8b6a 0x3182158c24317ea 0x6cc16142b780d2 0xaf617888b88577) (w 0x166459081e30b89 0xafe0dc83da83c7 0xea01ec03d0349 0x5ec3fb42c38aae)) (q (w 0xb2628a87e282f7 0xb3e24b84a1001d 0x1d216ac49f001d 0x229a035c06b00e2) (w 0x7741a940718172 0x11e1f9804683bb 0xb8605d83f30041 0x2a6a177c24d001d))))) (q (q (q (q (w 0x157400742f58602 0xbee047800e85f3 0x12a417ec4b1001d 0x162e8800485ff) (w 0xe6c10e8375079d 0x3da10ec083014a 0x3de19a81bd00d2 0x62a181c16f18b1)) (q (w 0x8cc0ff81d1030e 0x2d5c0ac418b8356 0x4f412940df81be 0x2a6c03d862c827b) (w 0x118a03dc4571232 0x1b4177425384ca 0xb24007400d801a 0xb262c1865f092a))) (q (q (w 0x1a6034806f05b5 0x3f2037c471001d 0x36418140fd810a 0xbbe06d807485b7) (w 0x3422182c16f0499 0xc261f1842501ba 0x1c82186ceb91149 0x28a065c0cb01aa)) (q (w 0x3560b3830505f6 0x3a17dc07304ba 0x93406a830f878a 0x2b8c32140d584ba) (w 0x238470688d4862f 0x20bc1708e50863b 0x11542248579163e 0x5041b3899e85c3)))) (q (q (q (w 0x50600981870312 0x6562318df30329 0x273414284df0721 0x1e2412382410b42) (w 0x1ec43da8db90dbe 0xedc2ce85750f72 0x9040ee85d68483 0x11a0eec4550892)) (q (w 0x12bc47d404792d6 0x7ca193c2310483 0x33dc3dc432b8c66 0x77613281dd124a) (w 0x1b9c3748711008d 0x40ee81ef0186 0xc9c19582d30822 0x8c447940478c46))) (q (q (w 0x59c06a4047808e 0xb9c4c181ee864f 0x2fa195c0a105a6 0x104419540bf8472) (w 0x1cc25380d4865b 0x3560ad81610fa6 0x90402380bf065a 0x2342023c047017e)) (q (w 0x15e400140bf84ce 0xbec3e940038756 0x4d217dc3a90772 0x34fc450432d9066) (w 0x358a023c231008e 0x57c050432f8822 0xcde20480b50663 0xcb447d83e3065e))))))))) (q (q (q (q (q (q (q (q (w 0xacc0ab43398fea 0xdec26c85df0bda 0x1d43ce8977102a 0x2efc06684a51a02) (w 0x102459986170bee 0x23ec19783e3080e 0x22820abc339096a 0x1fd40ab8337065e)) (q (w 0x1d20abc8a107c6 0xace1f180cd102a 0x111c3fa845902ad 0x129417c4047808e) (w 0x8a20abc4ab1282 0x195401480990ace 0x17cc00589411d9a 0x11e11880468133))) (q (q (w 0x369204cc1570131 0x358c60742298472 0x111c11cc3e30822 0x115c450845f0fea) (w 0x2282023c04711f2 0x11a17cc7f50472 0x6143ce40478462 0x2c9c440418586c2)) (q (w 0x3643f6432f831e 0xce606c87ea866f 0xce41a0c4ad1241 0xc0405a8337065e) (w 0xce60058177185a 0xce413a82a91855 0x111c22b845f05f2 0x15c440642f9808e)))) (q (q (q (w 0x1e2472885ab124e 0x2e0437b86fb1352 0xce60af824b076e 0x23ca1a3c1c5008d) (w 0x394409d43498206 0x1bdc37d89a90f12 0x18244be413b8496 0x1b7c49b83168697)) (q (w 0xad42b7878f0f06 0xd3e12582c0862f 0x4ec3c48571124d 0xd04464413b8df6) (w 0xc0419b815f0582 0x92c0058177185a 0x5bc07a811e8583 0x10a407887cd023f))) (q (q (w 0x17cc05a83f3044a 0x4c00584590fda 0x19543c9802886af 0xb4c0ee40298c2e) (w 0xbc4464802911c2 0x9d422c87ed06ae 0x235c02384470582 0x236c43c82f911be)) (q (w 0xd2a0eec3470016 0x31b42f286370f62 0x298405a85211d4a 0x5dc2118c2d1666) (w 0x55c470866107c6 0xf4276434b8016 0x155c64585e11a3e 0xbc44648ea5007b))))) (q (q (q (q (w 0x1fb44a681ed06ae 0x19841a5827508b2 0x11c22388df03ba 0x4c1a3800b05f2) (w 0x227c15d8c2a83bb 0x11c22380b5185a 0x228a13ac1dd068e 0xa40a3434b9522)) (q (w 0x108c1f186170caa 0x48c6158c2d12e6 0x111c69f834a828f 0xd5c15d889e86af) (w 0x51e223834b028e 0x11340af89dd0671 0x23d43fb833988ba 0x23da1a5c1471116))) (q (q (w 0xce63fc888f0672 0xaec1978341119d 0x26419c81770602 0x2fbc3954357888e) (w 0x24dc4d483af0162 0x277437a86f70276 0x1174226815f05da 0x227c59c87e50496)) (q (w 0xce41ab889b10d2 0x9d40a3834b0132 0x2c17c8047088e 0x2cc2058c1dd068e) (w 0x8943ea816f05e6 0x51e21480b501e2 0x15c42d4427587e6 0xd3c0fa84b70e36)))) (q (q (q (w 0x1e1455885a7036a 0x22043b0890d0d8e 0x41f984550892 0x12bc46a41b58496) (w 0x89408f87d685e7 0x2d42f9800b01e2 0xbcc01480130852 0x47e13a83f3036a)) (q (w 0xa42a08c8f119d 0x111c08f88f71282 0xc8c417411f84ea 0x24dc50281550042) (w 0xad43c187871386 0x41f980bb076e 0x2c7c12182e48043 0x1bd43dc89250c92))) (q (q (w 0xb4c39989170dd6 0x112408f81558366 0x26ca08fc00108aa 0x1fbc3f980990042) (w 0xfbc223811f01a2 0x47e178802188b2 0x6d6447802910e9 0x2b20e1c22d0385)) (q (w 0xb3436d8141158e 0x1d8c2b88e1704fe 0xdc40e18e5b063e 0x2c0c2b080851566) (w 0x19c256808b001e 0x5843eb810700ea 0xedc078813b1702 0x10a4125800b096a)))))) (q (q (q (q (q (w 0x129c0d9826511de 0xbcc01480f502ca 0x8408f8bcd036a 0x2b6223844908aa) (w 0x233c0c7896f0509 0x23dc4a080290a82 0x8422380ad11ea 0x2b40108316815b)) (q (w 0x39444928ec4823f 0x1b8c37589a90f72 0x220c0d982d30e66 0x115422480ad023e) (w 0xc5c3fc40ad8042 0x2b406887f30132 0x2c41f784590042 0xd1c17c8047088e))) (q (q (w 0x55c452402183ba 0x111c79e8a911146 0xbe41a381dd0042 0xd040bb40ad808e) (w 0x3692058c8a311a6 0x2a4445188970a42 0xbe422380ad0852 0x27f2056c021068e)) (q (w 0x1fac46a82650366 0x10a404c8da50a42 0xcba058c0b1023f 0x5dc6168301016a) (w 0x4ec79e88a48277 0x4ec45141418132 0x111c05680b10282 0x7741a382f9008e)))) (q (q (q (w 0x148401e40ad8042 0x1754357403d8cc2 0xb82058c18f105a 0x1c543dc89251352) (w 0x1ccc08e84b70dc6 0x6cc169832b008a 0xc7209dc8d51196 0x4ec79e804d809a)) (q (w 0x10440ab8da50a42 0x4214800b088e 0x123c0aa88fc8277 0x421484550892) (w 0x51c05841418276 0x4ec0a088d316de 0xc3479e811e8163 0xfbc05880d10132))) (q (q (w 0xd1c0ee8021015a 0x86223804705f2 0x22e2023c2191175 0xf1c0b440ad8682) (w 0x2b2058c493001e 0x22e2056c8bb065e 0x10a4114803d1e7a 0x55c0058047118e)) (q (w 0x4c330894d03da 0x109c24c80b081a3 0xa5a058c66101a2 0xe410e40d185a6) (w 0xadc08c806900ea 0x7b40b382590286 0x4c0418257058a 0x195401480ee8073))))) (q (q (q (q (w 0x11c2f982bb118e 0x8c421488c10016 0x127422380210162 0x364425788c68053) (w 0x8c400588bb0366 0xa601080290e3a 0x1a61e183c9001d 0x2b2014c49d0051)) (q (w 0x2d411883010016 0x20e44a8177185a 0x20a056c2bb0fe5 0x148415e4083893a) (w 0xaec46040b19b4a 0x1c7406084290162 0x8c400588bb118e 0x1fa4232871d0132))) (q (q (w 0xa4041849d088e 0x3f2014c021088e 0x1274461408380e6 0x8601080290133) (w 0x3aaa014c23d05c5 0x115c44f40b184a2 0x115c44c40fd91ea 0xac188411f91be)) (q (w 0x2b1c38881d48057 0x1214239800e8277 0x50e00981fe8283 0x28ca0a3c0130c3d) (w 0x4c0f041558026 0x5a600981e482af 0x35120bbc01303f1 0x4c10a41b58026)))) (q (q (q (w 0x776009835083ab 0x9620f0c0131299 0x4c62f41e58026 0x7e6009874883db) (w 0x7ea0ecc01303b1 0x4c09641fb8026 0x4e009818a825b 0x340425380570219)) (q (w 0x2bc03a410d87c6 0x308459982b2815f 0x340425380570317 0x10446b183e30bf2) (w 0x36c14841ff81ea 0x34437a874c81b7 0x23cc461824111ba 0x4340ff42158fea))) (q (q (w 0x23e445080f51ac6 0x57c20884c30656 0x230c3fa82410bf2 0x62a0ffc49d042a) (w 0x10446b183e3117e 0x61406d80ae8317 0xf8c2088d63102a 0x2dc05e8006815f)) (q (w 0x6e448b833104ca 0xb4c3a689ed0dea 0x221c208832d11f6 0x1fd40af826503fe) (w 0x36e2618240800f 0x1c47c418582be 0x902003c7f5030a 0xa940c2c6f70e9a))))))) (q (q (q (q (q (q (w 0x1c45080c10042 0x1e46e80990fea 0x2bc43184a70315 0xcac4f688a10356) (w 0x266132841111f6 0x4d4165802915c9 0xcb42c182f71142 0x1c0ff80990cae)) (q (w 0xa63fa88c302be 0x230c0af80db11f1 0xa04014c0290fea 0x612057c00703fe) (w 0x14544688ae11352 0x230c3fa81ff0052 0x1e24e80af000e 0x2c40aa8a2b03b9))) (q (q (w 0x12b4601879d010a 0x23e43e984a700e6 0x1044169828d0402 0x1c0b288fb0042) (w 0xa647984251142 0x12b46d6808b15d1 0x16a4039826f047a 0x34412787830fa6)) (q (w 0x59407a802905a6 0x15bc46183b7000e 0x19bc46e88f311f6 0xedc01084b88053) (w 0xa415a878d12d6 0x230c47988dd11f6 0x25442c44029895e 0xfac0ec40af919a)))) (q (q (q (w 0x7bc15f40c183be 0x259416987330006 0x13043a887470dd6 0x34606a84a705f6) (w 0x2e8a06dc28d11f1 0x6160038239090a 0x10440c280d11141 0x71400388e70042)) (q (w 0x34625788dd11f6 0x1ee379818900f5 0xa646180d10051 0x34646885571e95) (w 0x144a014c49d0051 0x1540aa85970a32 0x6f402d80950126 0x17e40848dad066a))) (q (q (w 0x55419f814280b7 0x66c10e40938162 0x2c4049815504ae 0x339c3ce409580fe) (w 0x222408c84ad00aa 0x8043e980f7012a 0x129c47988c305a6 0x1f4c1698200812b)) (q (w 0x252084c02100e6 0x594337802900b6 0x23ec0848021000e 0x228406d88c311e6) (w 0x23ec4618411084a 0x80407b87d280b7 0x4240888dad05a6 0x8447d805b02ca))))) (q (q (q (q (w 0x230c4798029000e 0x26202dc0f5095e 0x25614688f901aa 0x234204cc6e303dd) (w 0x228206ac11b044e 0x104447d8185012a 0x12bc0148281000e 0x152003c05b1186)) (q (w 0x15b409d4029895a 0x5846c28cab0e96 0x15612583b700c6 0x1e24e81c5000d) (w 0x2b3a02dc56303d9 0x1d442b686ff1346 0x1a04ac4c11956 0x84c40340db8462))) (q (q (w 0xb043f6805702be 0x10a42f9800b1a7a 0x26c37b40f787c6 0x3dc46f8e170c16) (w 0x10a400588e105a6 0x85c667409b87c6 0xc7c5e68d09016a 0x32fc0868d01002a)) (q (w 0x3d42538ca511aa 0x26c15d81b313e6 0x2c21485f304ca 0x2d434b409b87c6) (w 0x3a843e680f50182 0xb4c17482010fda 0x17cc00588e11132 0x100207bc24b0852)))) (q (q (q (w 0x143a2410982be 0x396c25c8947063e 0x19c0458ae90386 0x30406580b5095a) (w 0x1f5c0b581090ff2 0x6cc45280f5131a 0x10a42f980f70576 0x1604d83b70016)) (q (w 0x1445d82bb118d 0x4746b540058016 0x1274002409b85a6 0x16010800701b6) (w 0x41c05a804100e9 0x5bc44f80f50182 0x1f443a687f31a7e 0x15e44b286f5109e))) (q (q (w 0x279c02286e3122e 0xaa40d982d311ea 0x3c421485f304ca 0x2304471800b11b6) (w 0x84002849d11ee 0x1625780db000e 0xaec0d989f311a9 0x2740f1404184ca)) (q (w 0x101c31f837d0422 0x5f42ae84d5020a 0x342406c800b0cc2 0x23f419887f6808b) (w 0x333c10b88e0813b 0x364022809d1272 0xe8400a8d09016a 0x9c41508d01063e)))))) (q (q (q (q (q (w 0x17cc00583e3197e 0x129c07a82310852 0x20a404c82f0802b 0x2664648899031e) (w 0x27609285cb1419 0x6cc1328421063e 0x1f2c4e981d88197 0x8d442788970446)) (q (w 0x2b1c3b486f507ae 0x245c06589a912ca 0x2646ea86e30dce 0x266208826505a6) (w 0x26206dcea10181 0x3c421485f30016 0x229402688d48133 0x8c400585210132))) (q (q (w 0x237a026c01501ea 0xf5c4e9409987e2 0x3a843ea80cb0182 0xba44c6896502f6) (w 0xaa46ea88a30dc6 0x1f5a065c2d30132 0x1cbc05a89b301b6 0x23f4452867b131a)) (q (w 0x2c0268da50196 0x3d411884290be6 0x24e438e4015802a 0x340403b83a1008a) (w 0xf8c65f82710542 0x3d421485f30016 0x5424e8231118e 0x148409c88b8808b)))) (q (q (q (w 0x2c45d84291b4a 0x13404d871c809b 0x231c1188045112a 0x142578015093a) (w 0xd32002c021000e 0x1b1c50281d70056 0x1e2d4878f0f0e 0x2c1a00ac42d1375)) (q (w 0x23c00840218cae 0x9940d9829e8023 0x244464a86288057 0x1f3c3a387451232) (w 0x189c1b48194808b 0x1363cf86d50e8a 0xedc25c86ed0c99 0x23e22281e480ef))) (q (q (w 0x99419281b30139 0xb6416b804c813b 0x182c1328e2f013a 0x2d613b82da809b) (w 0x5ac039825106ed 0x3640e281e5011a 0x1f4c1d987f5090e 0x23ec16983b70e76)) (q (w 0x23cc00288f9134a 0x18446df408d896a 0x2fdc40e83b1017a 0x57c3a683b30142) (w 0x1b9407580e905a6 0x58452683de8143 0x9ec51c83448197 0xc9470086d50e16))))) (q (q (q (q (w 0x3a4c38a40db85a6 0x23741ea831f0686 0x99c01b818701b6 0x1034180831b09b6) (w 0x8cc03f83a907ca 0x2c458583270412 0x20c039808f03ee 0x32c3e9825d03ca)) (q (w 0x2340dd82d304ca 0x1b9407580e901ce 0x23e44d280d9090e 0x239c05087f502ca) (w 0x1445984b5110e 0x9a01bc1c511f6 0x1b94667827d01d6 0x32743dc81130dbe))) (q (q (w 0x9941698037083e 0xde00288b311f6 0x1fe04580cd05dd 0x20e1ef896d1015) (w 0x292046c06d0d69 0xf145c64087810e 0x45c2268132811f 0x9435982850332)) (q (w 0x19fc36680bd1206 0x1a8c16882cd048e 0x27e417683e102f2 0x1b7c35689111406) (w 0x1d443a387450dfe 0x9940af83b7097e 0x1b7c14d821a804b 0x3a407582950406)))) (q (q (q (w 0x293c61886870ea2 0x23e422f8c3d195a 0x221c01288f30042 0x9940af803711ce) (w 0x1445982691142 0xa2c52840b1838a 0x24a065c15f08be 0x280a049cedf010a)) (q (w 0x5e46678a250546 0x1bfc36f891107c2 0x221c25f87510e8a 0xedc00288b311ce) (w 0x36404940cd91e6 0x5944d284870072 0x83455c403980e6 0x121405a813f046e))) (q (q (w 0x24e042816501b2 0x2ec36f80eb0435 0x1d443a380451aca 0x8bc54984570cf6) (w 0x12c404988a107b2 0x1cc01c88f91dbe 0x99406681610fa6 0x144598037110e)) (q (w 0x23cc05887f5096a 0xefc33f4039838a 0x94c6678c9307c2 0x1b7c08e89111226) (w 0x92c3c787830dd6 0x9c512404584ca 0x245c4d48299199e 0x1cf437a86f702f2)))))))) (q (q (q (q (q (q (w 0x9e132811d1c2e 0xc9a010c0211349 0x5e45eb409380e6 0x24446678a2507c2) (w 0x12fc3a887450dbe 0xdc1f784a905f6 0x22cc01c80b10fea 0x46c05f40cd800a)) (q (w 0x64a05fc03901aa 0x33445080bf0e8e 0x23e40e280051166 0x1401c80370042) (w 0xdc25480928043 0x1f4c01c80b10fea 0x860e2802102c2 0xde53e818f0295))) (q (q (w 0x267c649860f1021 0x2f6c36640398dde 0x135476c83d08127 0x2c623c84cf0da2) (w 0x130c25e81291271 0x23cc24b80b111f2 0x10b416987f502da 0x192058c0211186)) (q (w 0x228405886690456 0x23cc473888701f6 0xb4c01080051166 0x845e0406591f6) (w 0x31f2032c0650163 0x2fe24b84cf0da2 0x23a40358ed30e11 0x2fc334804f0e52)))) (q (q (q (w 0x11ec2168171000a 0x8446180650d82 0xa9c78e40658162 0x221c03280b19142) (w 0x230c00288b311ce 0x1fc13740658042 0x10b412e80731ae2 0x1cc6b8815302da)) (q (w 0x130c0ae87d304ba 0x2adc47c84a311f6 0x19601088c300ca 0x1aa039c0d7141d) (w 0x1cc7698709012e 0x1fd401088c3085a 0x239c44380b100ca 0x1401088c31166))) (q (q (w 0xc940974021838a 0xb944bf8b6a80cb 0x1fb41c987f880d7 0xe4c3eb407f8fe6) (w 0x25e3e387d10f9a 0x429c88e30141 0x92058c0050046 0x23dc47780010206)) (q (w 0x84005807f0162 0x1fc0af80050046 0x8400580050046 0x9600280230172) (w 0x7b404a84470f59 0x3bc118804b0496 0xa1c46d842f076e 0x2c00286550bde))))) (q (q (q (q (w 0x40c118407f8042 0xb9a058c021012b 0x8c402582cb135e 0x1fc0588dab01de) (w 0xbc01286550bde 0x57c01080050046 0x1eb4258805680ff 0x10bc077804b03da)) (q (w 0x19542f7807f0fbe 0x1c40108005004a 0x140114025800a 0x1fe118802080af) (w 0x24a058c15f0161 0x94c16882cd017a 0x251410b89d9199e 0x117c0af82310366))) (q (q (w 0x236c47188f51676 0x400282650162 0x84005802500ae 0x1de20d807680af) (w 0x1940738283199d 0x8c4125894501e6 0x2540ad8077085e 0x1fbc00587ed04ca)) (q (w 0x1f9c3f987f7076e 0x94010800500ae 0xb3a012c00500e2 0xf4202bc4cf08ee) (w 0x133c36884d500d2 0x11e42748105092e 0xa1c049c43100ef 0x8433180050016)))) (q (q (q (w 0x24e3318092812b 0x24c15d84a301f1 0x8438e8231012a 0x2292049c005096a) (w 0x4a426140958946 0x238204dc09b0556 0x2c04d80b18946 0x125c03480568137)) (q (w 0x276202bc16d0856 0x114c0948781059a 0x15c42b986290c4e 0x1eac5ce8e6b0b96) (w 0x2dc05e80b30eda 0x6cc079846304fe 0x404d832504ca 0x8c4005824b0a6a))) (q (q (w 0x8c01280210126 0x1dc44f4069800a 0x12d438e81bb0cc6 0x247a03bc0210862) (w 0x1f445a9806313ea 0x236c11881b300ae 0x9944a1801f0016 0x1dc3118021096a)) (q (w 0x94002802300d2 0x15e25187f8803f 0x15a034c01f130d 0x1a400587ed015a) (w 0x7e0108025003e 0x76404b82d30e75 0x195447086e501ce 0x10bc69e88250e52)))))) (w 0x48c010800b066e 0x7c243800500e2 0x4b 0x0))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,67),(1,4685936918815461326880),(2,1761333),(3,53836026013951340379049452325981986824),(5,2040039),(6,5172611201923062654972548013400116),(7,14631420108),(8,515045625780875495203341926532),(9,6004066187765873623849580196397097),(10,1031448024021835924),(11,1139543212379906212),(12,1237124),(13,139649050722388),(15,16107405365),(16,2031669),(17,1753174),(18,626470203692679970721201053749),(19,34155364515918556764119068),(20,1139542661952888989),(21,3800421130838212943894),(22,4828476134962264234462901205556925385846882309),(23,16979255381),(27,37782658519637951504621609),(28,20771337609744868921526411569718984733),(29,596759038729724023150615363636),(30,626472924403035518565576253481),(32,9371972872288812310569),(33,119860593524838),(34,913633905058161396773204434985),(35,1139537160098857056),(36,4686036006804833181781),(37,77078356174462170900709429),(38,314474553042884143590798696489),(39,139103523578070),(41,1139547061341659350),(42,609136323132927121492306894865),(44,9076870068535266394289),(45,1148557009107067071),(46,7859020123015071555636),(47,9408956502805978619943),(50,3800421136335435538440),(53,572025879535271984),(55,1139532216055480524),(56,15034138720),(57,136354543083653),(58,9798992004),(60,4685981957011966074912),(61,69293392386903332517225252647258726441),(62,4612172462716038299684),(63,434216),(65,6509895697),(67,62871706577759590912499848),(68,9150616508584160829588),(70,136349240926345),(71,596749668373782659737821872273),(74,123709286236244),(76,9298194910889743130665),(78,4685936913316762263593),(79,208915598630997),(80,38387305919405099762229277),(83,279245719435739153),(84,1135034113918247005),(85,1270064574820999191),(87,4686022490508124454991),(88,126458937720934),(89,1072088113765331289533491331076),(90,72543408417707386549280913),(92,15033172055),(96,4990042280206309279021410064433297),(98,1918587496001439842308),(99,623989487800145829798079627412),(101,563003285574303773),(103,8117414157133615882292),(104,76473708761173774575050852),(105,959351393092788276),(110,14295408692),(111,66497856856305024539598900),(112,69218862224589580804358277),(113,1085494519158644788),(114,1040448072624906333),(118,11438233373679492153362),(119,9445854497302543892696),(121,93393689006828953293725737),(124,1144053407936053374),(126,9298239993615932465245),(127,436896997912608776),(128,10537312308),(129,62128916865056),(133,9150657044827888492583),(137,69825498636373),(138,1139540462862303411),(143,9298194957618987671645),(147,1531277205459083332),(149,1112493574183149725),(150,631422265490741918531276832820),(152,3136315816840482070533),(154,140204377301196),(155,972859992817410181),(158,8449410521610939695156),(160,121510330744989),(161,12483674284),(163,140204578291884),(164,14906365385719274635286),(166,12013690932),(167,95118829854772),(168,68725987041312),(171,103915527053364),(172,846774597487591476),(177,138555177050236),(180,139100905914420),(185,6936696433976699617332),(186,8302025742195241394309),(187,9408924942419383951412),(191,1139532215585316948),(192,11074183220),(193,8449581680390233628820),(198,1000287592077228188877313187881),(203,10773132750418941878293),(206,1121528813736173783),(207,17047543871),(208,125905692565556),(209,125905155432500),(210,774709854475821097),(211,1026915284114505769),(212,139100906020916),(215,2150190453584585897409895756611588),(216,74357719596926305678991495),(218,9335115471767049961629),(219,69824827531343),(221,8322211925),(224,95668719894569),(227,77078355976275195363303572),(228,463924093772275750),(230,633899657944423627690876723345),(231,224307217989731),(233,12684927028),(234,1148513574035103796),(237,139100905775156),(240,9445872508950931685533),(242,9335043388883103547537),(243,118208037281844),(244,623994324093756107127457480757),(245,564567156693471044645457993780),(246,17114325164),(248,1026939476591665204),(249,202326246514785),(250,14647097636781151133702),(252,132503634845841),(253,77077138351537698848776244),(254,77078245480487479785537713),(258,14020966716627682312237),(261,68725987041360),(263,1153060607123234868),(267,11400650844136947630121),(272,9408979013656686862388),(279,1585335795895246933),(280,2039848),(285,8449626711987856973876),(290,13577366650331427348521),(294,72845344589573134576918664),(297,169328347815977),(303,1117024664621465641),(304,16912449588),(313,138552828133500),(316,986407079945412756),(323,1139537163924963430),(324,1080992019110461481),(327,2695489),(329,124833028320445410897633318),(339,4685950424117187985461),(342,563017030140862544),(343,64382863906313925882445969),(344,14906365385719207501862),(346,13577375657532226019369),(348,8412688192238989238404),(349,572019281995669545),(353,626470506440724837014913581108),(355,9445881522748598878365),(356,9408924972111030395086),(359,1843404),(362,140202833821900),(367,8080633274370245238932),(378,1878109354898235477),(382,17114546380),(383,2089164),(385,8117490733720443977873),(386,8892253978219175354504),(388,118211795853364),(391,1085487370991141009),(396,116561924366468),(411,1035945022283628572),(414,8458027275819689715325074676006918),(420,1117024655493111840),(425,15053020595190753755202),(436,14021110831815758454861),(452,114358941220999),(454,1085494519158907076),(457,69826572509271),(461,7637744768020833730696),(490,1071984270166769830),(496,22951944211),(521,463918596079730729),(527,25636626557),(540,3449173),(542,9408924972111030304974),(545,4612235513112969232461),(564,1531279404482338836),(583,1148554810352247000),(601,309519165997544756919495286842),(614,70126147137343280272146580),(627,69827377479728),(628,9335174029560744943764),(661,69826572509225),(663,262463237744544753136515039236),(666,1035890043883544624),(671,572025879736918064),(703,13503584177088541343790),(704,13503584176538181550126),(710,1085497268072390820),(719,6896281736338511092681136326983686),(733,229256697700378),(751,76473708756679523212951740),(769,1540401502701821959),(778,56631627259945),(806,4169428084752466501714),(826,16912449632),(829,563000536660877332),(831,1823994134176776196),(833,990910679572619397),(839,508966136889983024),(844,3318029),(846,3252501),(847,3186967),(850,3350811),(853,1148550411634647175),(859,1477234009930588168),(864,123709353918621),(867,3547433),(868,15385134030717125541914),(870,1783483730447679532),(871,1819512527466643500),(872,9445746396616225054880),(873,572025878662684689),(875,563012082606710825),(882,69824827269142),(885,3547447),(887,14942340130748496445506),(889,1878069770264682532),(895,3547457),(897,3252549),(900,1013427024684040328),(903,1148557009711145135),(904,3481929),(905,563003285104361501),(909,14610298737421724516418),(923,3449175),(934,175930384064541),(940,15385071001765033975876),(945,34156213151733582917926950),(952,4612194980717128245333),(958,9445872508950864920789),(964,3481969),(969,9445872513899338244253),(971,9335065929974743187604),(972,6247244621162274576897000062631940),(974,136354073264332),(993,572025877857435677),(1005,572025877991768086),(1025,68727664812061),(1028,126038486647600380874498089),(1029,175928370339857),(1032,563017030140674077),(1033,8117346605888185802900),(1036,563012082002665504),(1038,11843381705806361255968),(1042,633901773859764859622353707156),(1044,1878056576125411364),(1049,1148557009375371469),(1051,77380144799408472895103136),(1063,1441221706256818193),(1069,2039860),(1096,932341890627543176),(1132,1531292599561445461),(1140,8449599696438547423365),(1144,14228693133),(1151,188023401275474),(1152,1540287703248683087),(1155,210015244755006),(1158,3416421),(1161,1396163716596441095),(1163,3383607),(1164,3416445),(1165,563012082338471968),(1166,8892262976621531725960),(1172,4612235513113439019090),(1173,136348636864561),(1176,77380587570808037050065044),(1179,3383679),(1183,3121521),(1186,463918593730748438),(1188,176480140107868),(1196,426024),(1197,1013428673481703560),(1202,3416405),(1205,3514721),(1210,1031441426817859781),(1211,1031444175731146949),(1214,25636626554),(1221,227053312294950),(1222,53332488298513),(1227,136349441753140),(1229,1153060608666992819),(1231,262470492037476332793191841836),(1234,139104865665236),(1242,9335137995816192155860),(1249,3383655),(1252,210015244476478),(1260,34088417542176),(1263,1139536064413335652),(1266,136903425425460),(1267,170432825540646),(1270,69822344118304),(1276,175928370511901),(1282,3449161),(1286,572024227046506534),(1287,16644841676),(1292,3449129),(1294,1153058410315186389),(1298,20669964324),(1302,3099179116718851145732),(1307,4686022487209253781536),(1319,53332488470560),(1321,188022327517254),(1329,14362927238),(1335,1711436586065731629),(1337,436893148481191965),(1339,1711436586065731685),(1348,15385147574503101579341),(1355,5192923328738667914020240177209492),(1363,1157562001888608368),(1374,122406174444905658178486278),(1384,117661570228358),(1387,69827377725472),(1391,972863841108107399),(1392,169331569106985),(1398,3579082725449997352992),(1403,37783433323425291303231529),(1413,8892267488468502978696),(1434,1612345298226176041),(1441,1603336999258103813),(1448,1612345298024325127),(1450,9445872506201682968733),(1454,208915733127260),(1456,140203169251430),(1461,1720444885033402430),(1468,106397278519729432731918365),(1474,1585320400316006429),(1479,4685909893919564873760),(1480,170430141284371),(1484,1585320401255530525),(1489,16644759756),(1502,208915598639163),(1503,136353871487108),(1504,17114792032),(1515,3099219652963989602310),(1517,1787976885251268612),(1522,108312969494662),(1523,1333088032240345093),(1531,69827176153120),(1533,1771099122801142136840),(1537,1139547059999326365),(1538,1139540462862303419),(1544,8412688192243149996164),(1547,9445872508951535780027),(1554,69823149596710),(1556,1535794549719973938),(1564,13577366650332836921392),(1566,193522435891229),(1568,9445881518900173586555),(1582,8892267488468502978700),(1587,193520556695584),(1590,130307430326404),(1593,170431214927919),(1596,180333934338116),(1602,1148557009375502556),(1604,9335065929974743072916),(1609,222108462866476),(1613,69827377725502),(1646,193520556802077),(1656,1148550411634647238),(1657,9335178530960543547549),(1662,9445854497302006997205),(1670,34088216166422),(1679,9335137996365948010660),(1682,170432825540630),(1701,15089819494550180372486),(1724,13503584176538181550119),(1734,1130524467044843668),(1744,1022438075987951764),(1749,1121528263174127700),(1752,391858250913751047),(1753,69825901289513),(1767,1148550411634647206),(1769,9076870068535266394247),(1771,262470492369526738817313333252),(1783,9445881521099197178046),(1802,1657386792527724585),(1803,175929444253737),(1810,762603103169222970812420751366),(1814,1585320401323032605),(1815,227056064061481),(1826,25502392427),(1832,1387137825308483604),(1838,125359426093156),(1845,1612349146650951721),(1846,1085497268072390852),(1854,1477234008655208465),(1855,1878056576125411410),(1872,10804756496),(1874,1121528814003601508),(1879,7010550964266418225297),(1897,16644235396),(1899,1117016417478754461),(1903,17114792140),(1934,16644841598),(1949,227062506512466),(1953,8523137056)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2749243 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x1e6202bc3250055 0x1842b98a2d1ca2 0x19407480f30ec6 0x412581b301d6) (w 0x15c034c3b7064a 0x2c012853500ef 0x8c0dd801f0246 0x1c403f824b0042)) (q (w 0x15c46f4025800a 0x6ec09180690016 0x94475800b11be 0x8c00f807f00e2) (w 0x12a012c0050042 0xb1c57089df00b6 0xaec07980f90caa 0x228c143889b00fe))) (q (q (w 0x6ec00f800b004a 0x9600280210046 0x20945538db30461 0x227c2438dab01b2) (w 0x2c01288db11ea 0x8401181bb003e 0x3642744025800a 0x1e4c077404b82c6)) (q (w 0x17bc24a8617001e 0x1b4411882bb01f2 0x12c44f843102e2 0x58c24080470cc6) (w 0x8c0dd8025096a 0x7c010800b000a 0x391449f81f2804b 0x12e2178020808f)))) (q (q (q (w 0x9c70a82cd0965 0x3c1c3820b008a 0x232413c83b70306 0xfbc091800b066e) (w 0x1da013c6d70002 0x11c01380578246 0x8401280230096 0xfbc002807100fe)) (q (w 0x60c17e4027803e 0x13430a88f7119e 0x2c46d807f01b2 0x1403880250046) (w 0x9c6d580d904f2 0x9e00f83ef0042 0x180427788130349 0x9e447489770da2))) (q (q (w 0x10ac23d84090bce 0x10432e80ee8097 0x7a42ee804b1192 0x3640b886c10812) (w 0x1b5c23d842b0c46 0x84012807f0016 0x233a020c01f004e 0x1b040f4804b0c2a)) (q (w 0x188c03f80d902e2 0x7c013847b004a 0x104010800b11b6 0x115c1ec864c804f) (w 0x1d4412280b28083 0x2ec1db822f008a 0x47c44c867b0186 0x8c00080270c46))))) (q (q (q (q (w 0x840058047000a 0x15c00f4045804a 0x8c0228025008e 0x140118041000a) (w 0x1c403f8045004a 0x6bc0e4401f800a 0x24643798bbd0312 0x11633d80c30176)) (q (w 0x236c022873511fd 0x238c44180210016 0x22c444f83d901fa 0x9431188c1000a) (w 0x7e03f801f004e 0x9c46b82a71131 0x8c00080210016 0x140118393000a))) (q (q (w 0x8400580b0804b 0x23fa022c025003e 0x3a412980b30e7a 0x14d4015813101e6) (w 0x9941ec824b064a 0x9402280950016 0x7c03f80050046 0xa9a012c021004e)) (q (w 0x9c44f88e31106 0x9e01280051162 0x9401384a311ed 0x5fc0f0401f803e) (w 0x962f784b10e1e 0x9e2158837059d 0x121c5aa82c50079 0x7c2ab80210cc2)))) (q (q (q (w 0x9fc5eb8a248057 0x1a0c636403d84ca 0x5940888931081e 0x1fb419b802b090e) (w 0x198437280a101ce 0x8c03f8001003e 0x2c46b842f000a 0x1fc00580990042)) (q (w 0x8c03f8db30042 0x36cc44c402b800a 0x1fc010802b0016 0x181a015c0050046) (w 0x14842ab84ef0bb6 0x2a9c47e861511aa 0x2c470801f0b36 0x84452842f0036))) (q (q (w 0x389455e8c928037 0x276410b82d104a6 0x1160d9815f08be 0x11401e8e2f0da9) (w 0x251407480eb008f 0xc94477800104ca 0x8c010800b11c2 0x1fc015801b000a)) (q (w 0x237c4198b608037 0x7c00d800b1132 0xae403a402b8042 0x19fc07381488097) (w 0x2b7c025801d026e 0xf8461e87ed066e 0x1d1c40589130f9a 0x153c37b86e30e6a)))))) (q (q (q (q (q (w 0x63c015807d1012 0x28742478ea504ca 0x2c46b8899085e 0x196c00280230002) (w 0x8400d85ef003e 0x1df417e401d80fe 0x234a015c65b1066 0x3a4075802b008e)) (q (w 0x44658265128a 0x123c0028023064a 0x8403f801d085e 0x1fc30a801f0036) (w 0x33743f2402b803a 0x196c6428025088e 0x9cc022803c804b 0x38bc36a8745004a))) (q (q (w 0x251444b80e901d6 0xac44d82650c2a 0x6c03f801d064a 0x8c000801f0042) (w 0x264470401b800a 0x27200ec0210016 0x5b4013402585a6 0x1c4010801f0cce)) (q (w 0x2292013c0050036 0x18540128897091e 0x14011800b1132 0x7c01082310862) (w 0x1400d8071004e 0x49c3068c288037 0x12e41d8833b0e36 0x115c33d81f50642)))) (q (q (q (w 0x1fc6d880010376 0x8c00d83d904ca 0x6c5298747000a 0x73c39a80050046) (w 0x352c00f859b00f6 0x115c33d81f50ee6 0x1fc6d880010376 0x8c00d83d904ca)) (q (w 0x8400588d7000a 0x24042bf8e6a804f 0x1cd43b2832518e6 0xdc03d80270dc6) (w 0x19ec0fa87730ef6 0x994089807f1b62 0xf64000801f0b36 0x1401181bb08ae))) (q (q (w 0x123c46440278036 0x7c010800b003a 0x123c477818c8057 0x842188025064a) (w 0x36c4074867f003e 0xf641328131128a 0x6c013807100fe 0x397400080050046)) (q (w 0x8c017802b004a 0x8400d807f0862 0x7e002802700e2 0x7c30a84a30039) (w 0x9c038807f005e 0x1600280230036 0x2e145cc8c670ddd 0x120c037401b82be))))) (q (q (q (q (w 0x7e24f82c8803b 0x5b424b883705a9 0x1e5a010c65f085a 0x3a012cc8912ea) (w 0x2562013c2df055e 0x1442d402b800a 0x141848ba3005f 0x3214258801c806f)) (q (w 0x140ed8cf2803b 0x161c6e98be4807b 0x6d40b280cf0bb2 0x1401e848703b6) (w 0x57c2238a4e808b 0x42c2e68f3a808f 0x3d0c5fb85870dea 0x57c16981690e9a))) (q (q (w 0x18245fb404d800a 0x57c023804d0c7a 0x5c73680450fea 0x237428a84d701c6) (w 0xac6d982d30aae 0x29ca022c02f000a 0x83c46e87f5033e 0x19bc12583b70726)) (q (w 0x190425a802b11e6 0x1442d8005008a 0xbc00e88fa808b 0x57c1a4401d808a) (w 0x12c43ce40478fea 0x12a40ed8165038e 0x23ec023800501ba 0x8c00e80450056)))) (q (q (q (w 0x9200ec00510b6 0x74038842d0942 0x98401b800501ba 0x6a460b401d800a) (w 0xc245d14025800a 0x1160118037800a 0x4aa023c00500b9 0x8f40fc83d50026)) (q (w 0xe8c0e688910666 0x1428a80e3004e 0xc0463c83d48027 0x13c42c381bf1616) (w 0x5ac00981d302ae 0x374023808d09ae 0x382009c0050a2a 0x4a026c0050346))) (q (q (w 0x188c32084b50cd6 0x2340268075003a 0x4e00280dd008e 0x1fd40098e1711e5) (w 0x25ac6d98c3d11ba 0x39c37f86c7140a 0x1ee43d987b70fa6 0xb4c20f86d30fb6)) (q (w 0x3740444013803a 0x1400980b9085a 0xc3a009c02b008a 0x1d4033812d060a) (w 0x5dc0068019008e 0x14254816501ba 0x164416e8dee808b 0x25dc0a081571b1a))))))) (q (q (q (q (q (q (w 0x11e00284a9004e 0x13667886ab14c5 0x1401183090269 0x18c124806480af) (w 0x245c149405b8772 0x1760d989f90dea 0x1f4c02280cb0fe9 0x19647d832500b6)) (q (w 0x194026c04d11b9 0x104403888fb003a 0x12140e984cc80cf 0x3b7c25880b50626) (w 0x13dc02d825f0fa6 0xedc38987f501ba 0x92c00e841100e2 0x1602034c00511e6))) (q (q (w 0x1dfc0038d7917f6 0x112c38d86ef0e06 0x58402a80ff08b6 0xedc125800100c6) (w 0x1f4c2588046800f 0x237426b85f5000e 0x1c4c3fa816500d2 0x19c4479824b076e)) (q (w 0xfbc26d807100ce 0x239c06e801d0c46 0x1e002841111f6 0x15c0038015141d) (w 0x4c06e802b11f6 0x2d72003c02f000a 0x2d442cf401388ae 0x27242e985d504da)))) (q (q (q (w 0x24dc21c89e7053a 0x1e7c3d286eb1386 0x2bc00982d30f56 0x98430584570366) (w 0x15645d14013800a 0xbd41c640158b1a 0x15b45b587b11746 0x540d180751ba6)) (q (w 0x237426b85f90a2a 0x20443fa81e70026 0x239c47d860b05a6 0xac00382611142) (w 0xc3c5854013800a 0x4040b581e50606 0x50a00ac00503b6 0x38c2c381d3180a))) (q (q (w 0x1c4da82c3002e 0xe6a00bc0050aae 0x39f401987d302de 0xc0447883190e22) (w 0x16f42448c030dce 0x4544f38d1f09e6 0x56413185e91336 0x1c2ab810103b6)) (q (w 0x25ac5bc401d800a 0xca419e40338dfe 0x17437b85d504da 0x2e3c001874d13da) (w 0x743fa845902be 0x1c45082d311ce 0x43c05140038366 0x2442ec83c50182))))) (q (q (q (q (w 0x6d431e800f04aa 0x29a00ec16f0606 0x12245d1404782c2 0x136c068801d00af) (w 0x74c0c081a10aae 0x1f4c00181a3177e 0x5c46e81b3008e 0x7600288fb05a6)) (q (w 0x25ac0e8801b0561 0x1be437e89171432 0x743fa874d0dea 0x23740d98003030e) (w 0x4c47388fb002e 0x262a001c02b0002 0x204417386f50b9e 0x12bc001401382be))) (q (q (w 0xa42ef40039166 0x385a00bc00503b6 0x2e8a00dc4571292 0x57c3fa80170ac2) (w 0xb4c479824b05d6 0x394716401d896a 0x23742a080170fea 0x1e244b582b51c2a)) (q (w 0x98400e86fb0dfa 0x228425a82d30036 0x1447983b7000e 0x6e25788b2802f) (w 0xc459801711f6 0x7b475740038056 0x53408c813d03aa 0x2b7c00680751da6)))) (q (q (q (w 0x59408081770952 0x16c026400d800a 0x1c450811311f6 0xd5404740178822) (w 0x10f435581c1045a 0x7600280e31b9e 0x3400e81c911b9 0x10cc00b87d302d6)) (q (w 0x23ec25a802b00be 0x104400388a10226 0xebc01c400d8006 0x4c389881905a2) (w 0x6b401c401382be 0x246c0a883af0026 0x92c0af87131032 0x5e02081ba8027))) (q (q (w 0x7ec24580c70475 0x12a4003815703aa 0x1824156401d800a 0x7416e85911bde) (w 0x135c2fa80550fa6 0x5941db801711ba 0xac00987f50202 0x23ec00688f30ce2)) (q (w 0x26940dd84570226 0x400388a111ce 0x140018411096a 0x140b3812c8007) (w 0x1400389e4801b 0x1442d80028027 0x1c00988a08007 0x5e002814e8027)))))) (q (q (q (q (q (w 0x5ca00ec00502b1 0x140644029800a 0x10600281d28073 0x265a023c00503b5) (w 0x140ab404d800a 0x16e00281e680ab 0x7c202ec00503d5 0x14069405f800a)) (q (w 0x19e002817680c7 0x83a034c0050189 0x14110406f800a 0x1de00280dc80e3) (w 0x98201dc0050075 0x14071407b800a 0x1fe002810080fb 0x65a044c005019d))) (q (q (w 0x1406f408f800a 0xc01788c2800b 0x8c16984128123 0x24c0178f1c8127) (w 0x4c0158091093a 0x25601788f28127 0x1f401d85870285 0x940ce88dd000e)) (q (w 0x6ec2ab86650046 0x61c00e402580f6 0x514020858c8077 0x3b5c2ac838d06fa) (w 0x5c401788dd0086 0x10624b84a100fe 0x1043fa84651935 0x23ec009802505a6)))) (q (q (q (w 0xbc04988dd003e 0x2c47940138122 0x4e049801311b6 0x16ec35280ab1a49) (w 0x7e4cf835304d6 0x22cc012c49d0121 0x29bc04f801e8083 0x15dc48b89191512)) (q (w 0x385c03586f50dee 0x92c3e182d30c16 0x239c13983d9036e 0x1c02089a51142) (w 0x4c01580250002 0x2f0447d4007805e 0xe01780070006 0x1e01180371141))) (q (q (w 0xc023848700b9 0x3b434f86b08027 0x17541ee8207011e 0xfd41fe87591052) (w 0x1d1c375830712ca 0x173473f40258ea2 0x300c00a40378e8e 0x5602d808d094e)) (q (w 0x5403d845715ad 0x6cc05387d3095a 0xa3c73e404185a6 0x2a456b4043909e) (w 0x2374256801500f6 0x10c3e983ef0082 0x10600188d1060e 0xde51b80370975))))) (q (q (q (q (w 0x16e37b874716f1 0x1043fa8459006d 0x23cc01588d105a6 0x14bc50640378006) (w 0x2ef40c885d507ba 0x259448c882907ea 0xc1c169841f0f62 0x182c22b8af70c16)) (q (w 0x1fd4256801500f6 0x10c3e9803702be 0xc1c47380010056 0x5600188f311a2) (w 0x10c7508057152d 0x48c03f80470056 0x9201bc0030b36 0x57c2608aed0496))) (q (q (w 0x1ec01b87f508b2 0x166c02483b70cde 0x23440038307002a 0xc32088c305a6) (w 0x2342003c02f1166 0x157c0d340158006 0x17ac01e801d000a 0x11c24380130bc6)) (q (w 0x375a002c1650006 0xb9c686845d103a 0x172c3088b43149e 0x24340af82d30b9e) (w 0xcc3db401380b6 0x1fd4009897d0f72 0x23cc46888e7000a 0xc00381bb009a)))) (q (q (q (w 0x16015800100f6 0x1c00281bb1141 0x184185802c800b 0x1a745ed86990072) (w 0x3a400086cd0d9e 0x72c35b801e8027 0x1b245de82e5086e 0x40098c2504d6)) (q (w 0x1ecc50286eb0da6 0x24643dc86ff040a 0xb4c305841f0f62 0x744131803a8003) (w 0x8fc0d68055141a 0x25ac1b48001043e 0x1edc3ed86c71232 0x107c16987b90f62))) (q (q (w 0x1fd41f7804d11ce 0xc30588d11006 0x140158001800e 0x4e08988a0800b) (w 0x160178005000e 0x1bc3fa815f00f1 0x19bc03d80150056 0x228432080050b36)) (q (w 0xac00080070376 0x601780070026 0x600080b9000d 0x2002c02f0029) (w 0x24a2003c023093a 0x1dc4ad401388ca 0x14c0004015885a 0x24ac273401d8822)))))))) (q (q (q (q (q (w 0x1cc76980750e12 0xc000842d00be 0x540ba8ed2804b 0x1f4c5ae808d088e) (w 0x2fdc3d8815d1232 0x1dc3058001120e 0x10b402f80250fea 0x1c00e807b0002)) (q (w 0x1ea00ac00305a6 0x96003801d083e 0x7c03481ad17cd 0x2e4423488d90c06) (w 0x259448c8737040a 0x1ecc37f86eb0d8e 0x110c01287b90f62 0x182c44388e7036e))) (q (q (w 0xb4c00e807b000a 0xac00a88a107b2 0x22841ec8013000e 0x1ec002860b002a) (w 0x23cc0178007003a 0x23242958005805e 0xc468800b0006 0x104402740138056)) (q (w 0x1e0018001000e 0x12d4003853f0ce9 0xac12580010026 0x12a40074001800a) (w 0x1e41982fe800b 0x19c006824d061d 0x154013400d82ce 0x401788fa8027)))) (q (q (q (w 0x304402881b0802b 0x16200ec0030096 0x28c6c68da103fa 0x1dc1c4808b06fa) (w 0x7e1e585830bea 0x10340fc837d0149 0x1d41f380630242 0xf2c03b8019003e)) (q (w 0x7e40908062803f 0xe041c480a500ea 0x12a400783cb003e 0xf2c043400f8032) (w 0x3c0f6800504b6 0xd541e28010801f 0x43c00e400f801e 0x160c2fa8077001e))) (q (q (w 0xc54040803e801f 0x1dc007806d05fe 0x51c0fe83d48023 0xf2c58580a50382) (w 0x160c2fa8ad1000a 0x247401581ed0012 0x3c0188035002e 0x20c01540058022)) (q (w 0x11401787d31186 0x1f4c0b580048013 0x117c032898d11ba 0x12bc46187f50046) (w 0xac003807b005e 0x1600a80090002 0x14003c02f1141 0x163c2c88012800b))))) (q (q (q (q (w 0x1600280948013 0x1400a8021000d 0x19741448cfc801f 0xac001800b0bde) (w 0x3c47b889f11e6 0x23ea002c001000a 0x121c03840018002 0x40c015400b8006)) (q (w 0x400587f502be 0xbc03d80051186 0x3e00d80008017 0x1a3c53b82cb1881) (w 0x12fc0b087d30012 0x25ac59a88dd0bea 0x1e340b289191386 0x150c61c87850f06))) (q (q (w 0x446887f500ee 0x19c4125800f0e26 0xedc00586230b36 0xc01580051186) (w 0x2002c007005e 0xbc00280078946 0xa41c08088800b 0x12a4046800c8013)) (q (w 0x2462e80548017 0x2c76f83cb010a 0x30f40dd400982d6 0x243fa400b800a) (w 0x1d1c73e87d30016 0x1cb44b288f30e22 0x3c0dd81270ee2 0x446188d1060e)))) (q (w 0x1c00180050056 0x5e 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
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
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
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
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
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
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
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
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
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
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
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
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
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
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h27 h28 h30 h32 h36 h44 h52 h58 h59 h64 h76 h79 h92 h100 h111 h122 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u47 := (R u111 Z2382 111)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2749243 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3984,(R u1 Z7 1),(R u1 Z7 1)⟩,Z1076,Z2154,(R u92 Z3096 92)⟩,⟨⟨Z286,Z4093,Z286,Z286⟩,(R (R Z1312 u28 28) u58 58),Z2371,Z3327⟩,⟨(R u92 (R u76 Z599 76) 92),Z1712,(R (R Z2619 u52 52) u59 59),Z3620⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1940 101),Z2832,Z3825⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4008,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1130 21),Z2220,Z3155⟩,⟨⟨Z403,(R Z4121 u60 60),Z403,Z403⟩,(R u92 (R u76 Z1434 76) 92),(R u111 (R u79 Z2417 79) 111),Z3427⟩,⟨(R u79 Z656 79),(R u36 Z1770 36),Z2684,Z3670⟩,⟨Z927,(R u101 Z1997 101),(R (R Z2880 u52 52) u64 64),Z3874⟩⟩,⟨⟨⟨Z88,Z4027,Z88,Z88⟩,(R u32 Z1191 32),(R u111 (R u101 Z2313 101) 111),Z3211⟩,⟨⟨Z478,Z4137,Z478,Z478⟩,Z1544,(R (R Z2461 u44 44) u64 64),Z3510⟩,⟨Z720,(R u36 Z1831 36),Z2753,Z3749⟩,⟨(R Z983 u91 91),Z2045,Z2907,Z3901⟩⟩,⟨⟨⟨(R u36 Z157 36),Z4046,(R u36 Z157 36),(R u36 Z157 36)⟩,(R Z1230 u96 96),Z2346,Z3301⟩,⟨⟨Z503,Z4153,Z503,Z503⟩,(R u32 Z1614 32),(R (R Z2562 u52 52) u58 58),Z3572⟩,⟨(R u32 Z797 32),(R u101 (R Z1904 u69 69) 101),Z2796,Z3783⟩,⟨(R u92 Z1035 92),(R u57 Z2080 57),(R u121 Z2939 121),Z3947⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3995,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z1102 u30 30),(R Z2166 u122 122),Z3105⟩,⟨⟨(R Z298 u69 69),(R Z4098 u60 60),(R Z298 u69 69),(R Z298 u69 69)⟩,(R u92 Z1326 92),Z2375,Z3335⟩,⟨(R u76 Z606 76),(R u36 Z1727 36),Z2641,Z3644⟩,⟨Z894,(R u37 Z1959 37),Z2840,Z3829⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4012 u60 60),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1142 21),(R u76 Z2259 76),(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨(R u1 Z408 1),Z4125,(R u1 Z408 1),(R u1 Z408 1)⟩,(R (R u92 (R Z1442 u91 91) 92) u96 96),(R u111 (R u79 Z2424 79) 111),Z3454⟩,⟨Z684,(R u36 Z1775 36),(R Z2696 u100 100),Z3708⟩,⟨Z933,Z2011,(R (R Z2884 u52 52) u64 64),Z3878⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4031 u60 60),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u32 Z1199 32),Z2330,(R (R (R Z3236 u47 47) u59 59) u64 64)⟩,⟨⟨(R Z482 u12 12),Z4141,(R Z482 u12 12),(R Z482 u12 12)⟩,(R Z1548 u96 96),(R u111 Z2467 111),Z3517⟩,⟨(R u111 (R u79 Z760 79) 111),(R (R (R u36 Z1842 36) u44 44) u52 52),Z2767,Z3760⟩,⟨Z992,Z2052,Z2911,Z3909⟩⟩,⟨⟨⟨Z173,Z4081,Z173,Z173⟩,(R u57 Z1245 57),Z2353,(R Z3312 u96 96)⟩,⟨⟨(R u27 Z528 27),(R Z4157 u60 60),(R u27 Z528 27),(R u27 Z528 27)⟩,(R (R u32 (R Z1630 u30 30) 32) u64 64),Z2579,Z3578⟩,⟨(R u79 Z807 79),(R u37 Z1908 37),Z2802,Z3789⟩,⟨(R u21 Z1053 21),(R u121 Z2102 121),(R u121 Z2943 121),Z3952⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3999,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1106 85),Z2170,(R u57 Z3117 57)⟩,⟨⟨Z336,Z4102,Z336,Z336⟩,(R u27 Z1353 27),Z2381,Z3341⟩,⟨(R u76 Z613 76),Z1737,Z2645,Z3656⟩,⟨Z899,(R u37 Z1974 37),Z2850,Z3833⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4016,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1159 85),(R u76 Z2268 76),Z3198⟩,⟨⟨(R u65 Z449 65),Z4129,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u85 Z1475 85),(R u111 (R u79 Z2428 79) 111),Z3488⟩,⟨(R Z696 u30 30),Z1808,(R u37 (R u21 Z2710 21) 37),Z3715⟩,⟨(R u27 Z944 27),(R u36 Z2022 36),Z2888,Z3882⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4037,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1214,Z2336,(R u111 Z3251 111)⟩,⟨⟨Z492,(R Z4145 u60 60),Z492,Z492⟩,(R u32 (R u27 Z1558 27) 32),Z2488,Z3525⟩,⟨(R u111 (R u79 Z766 79) 111),(R u37 Z1879 37),Z2776,Z3764⟩,⟨(R (R Z1011 u28 28) u52 52),(R Z2060 u100 100),(R u57 Z2926 57),Z3914⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4085,(R u76 Z181 76),(R u76 Z181 76)⟩,(R u121 Z1271 121),Z2361,(R Z3316 u96 96)⟩,⟨⟨(R u76 Z542 76),Z4161,(R u76 Z542 76),(R u76 Z542 76)⟩,(R u37 (R u1 Z1666 1) 37),(R Z2591 u122 122),Z3596⟩,⟨(R u76 Z816 76),(R u101 Z1932 101),Z2812,Z3811⟩,⟨(R u85 Z1062 85),Z2124,(R u121 Z3027 121),Z3956⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4003,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1111 85),(R (R (R Z2195 u44 44) u47 47) u59 59),(R u121 Z3137 121)⟩,⟨⟨Z353,Z4117,Z353,Z353⟩,(R (R (R u27 Z1364 27) u28 28) u59 59),(R u111 Z2413 111),Z3378⟩,⟨(R u79 Z645 79),(R Z1760 u100 100),Z2677,Z3663⟩,⟨Z906,(R u101 Z1987 101),Z2858,Z3866⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4023,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1170 85),(R u37 Z2296 37),(R Z3206 u122 122)⟩,⟨⟨Z466,Z4133,Z466,Z466⟩,Z1532,(R (R (R Z2456 u44 44) u47 47) u64 64),Z3501⟩,⟨Z714,(R Z1814 u100 100),(R u101 (R u85 Z2736 85) 101),Z3721⟩,⟨(R u27 Z956 27),(R u36 Z2029 36),Z2896,Z3886⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4042,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1221,Z2342,Z3293⟩,⟨⟨(R u76 Z498 76),Z4149,(R u76 Z498 76),(R u76 Z498 76)⟩,(R u27 Z1571 27),Z2537,Z3566⟩,⟨(R u79 Z771 79),(R u101 Z1891 101),Z2791,Z3776⟩,⟨(R u92 Z1020 92),(R u57 Z2067 57),(R u121 Z2935 121),Z3941⟩⟩,⟨⟨⟨Z264,Z4089,Z264,Z264⟩,Z1296,Z2367,Z3321⟩,⟨⟨(R u79 Z551 79),(R Z4165 u60 60),(R u79 Z551 79),(R u79 Z551 79)⟩,(R u101 (R u65 Z1692 65) 101),Z2613,Z3616⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1936 101),Z2823,Z3820⟩,⟨(R u85 Z1068 85),(R (R Z2141 u44 44) u58 58),(R u121 Z3039 121),Z3960⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3989,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u21 Z1077 21),Z2158,(R u92 Z3097 92)⟩,⟨⟨Z287,Z4095,Z287,Z287⟩,(R (R Z1313 u30 30) u58 58),Z2372,Z3328⟩,⟨(R u92 (R u76 Z601 76) 92),(R u36 Z1723 36),Z2621,Z3635⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1941 101),Z2837,Z3826⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4009,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1131 21),Z2252,Z3158⟩,⟨⟨Z404,Z4122,Z404,Z404⟩,(R u92 Z1435 92),(R u111 (R u79 Z2418 79) 111),Z3447⟩,⟨Z671,(R u36 Z1771 36),Z2686,Z3680⟩,⟨Z929,(R u111 (R u101 Z1998 101) 111),(R (R Z2881 u52 52) u64 64),Z3875⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4028,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u32 Z1193 32),(R u111 (R u101 Z2316 101) 111),(R (R (R Z3232 u47 47) u59 59) u64 64)⟩,⟨⟨Z479,(R Z4138 u60 60),Z479,Z479⟩,Z1545,(R u111 Z2462 111),Z3512⟩,⟨Z721,(R (R (R u36 Z1839 36) u44 44) u52 52),Z2764,Z3756⟩,⟨(R Z984 u91 91),Z2046,Z2908,Z3904⟩⟩,⟨⟨⟨(R u36 Z160 36),(R Z4047 u60 60),(R u36 Z160 36),(R u36 Z160 36)⟩,Z1235,Z2347,Z3302⟩,⟨⟨Z504,Z4154,Z504,Z504⟩,(R u32 (R (R Z1627 u28 28) u30 30) 32),(R (R Z2563 u52 52) u58 58),Z3574⟩,⟨(R (R Z799 u12 12) u15 15),Z1905,Z2797,Z3784⟩,⟨Z1038,(R u121 Z2093 121),(R u121 Z2940 121),Z3948⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3996,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1103 85),(R Z2167 u122 122),(R u57 Z3106 57)⟩,⟨⟨(R u79 Z331 79),Z4099,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u92 Z1328 92),Z2376,Z3337⟩,⟨(R u92 (R u76 Z607 76) 92),(R u36 Z1728 36),Z2642,Z3652⟩,⟨Z896,(R u37 Z1961 37),Z2841,Z3830⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4013,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1144 21),Z2261,(R (R Z3183 u30 30) u58 58)⟩,⟨⟨(R u1 Z417 1),Z4126,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u21 Z1462 21),(R u111 Z2425 111),Z3456⟩,⟨Z686,Z1782,(R Z2697 u100 100),Z3710⟩,⟨Z936,(R u36 Z2016 36),(R (R Z2885 u52 52) u64 64),Z3879⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4032,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u32 Z1200 32),Z2332,(R (R Z3237 u47 47) u59 59)⟩,⟨⟨(R u76 Z486 76),Z4142,(R u76 Z486 76),(R u76 Z486 76)⟩,Z1553,(R u111 Z2469 111),Z3519⟩,⟨(R u79 Z761 79),(R (R (R u36 Z1843 36) u44 44) u52 52),Z2768,Z3761⟩,⟨Z995,Z2053,(R u57 Z2923 57),Z3910⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4082,(R u76 Z175 76),(R u76 Z175 76)⟩,(R u57 (R u27 Z1248 27) 57),Z2356,(R Z3313 u96 96)⟩,⟨⟨(R u27 Z532 27),Z4158,(R u27 Z532 27),(R u27 Z532 27)⟩,(R (R u32 (R Z1631 u28 28) 32) u64 64),Z2586,Z3579⟩,⟨(R u79 (R u76 Z808 76) 79),(R u37 Z1911 37),Z2803,Z3791⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u121 Z2106 121),(R u121 Z2944 121),Z3953⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4000,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1107 85),(R (R (R Z2191 u44 44) u47 47) u59 59),(R u57 Z3118 57)⟩,⟨⟨(R u79 Z343 79),Z4114,(R u79 Z343 79),(R u79 Z343 79)⟩,(R u27 Z1355 27),(R u111 Z2409 111),Z3351⟩,⟨Z618,Z1755,Z2646,Z3658⟩,⟨Z901,(R Z1983 u47 47),Z2851,Z3835⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4017,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1166 85),(R Z2270 u100 100),Z3199⟩,⟨⟨Z455,(R Z4130 u60 60),Z455,Z455⟩,(R u85 Z1478 85),(R u111 Z2429 111),Z3491⟩,⟨(R Z697 u30 30),Z1810,(R u37 (R u21 Z2716 21) 37),Z3716⟩,⟨(R u27 Z945 27),(R u36 Z2023 36),Z2889,Z3883⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4039,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1215,Z2339,Z3259⟩,⟨⟨Z495,Z4146,Z495,Z495⟩,(R u32 (R u27 Z1560 27) 32),(R u57 Z2490 57),Z3531⟩,⟨(R u111 (R u79 Z768 79) 111),(R u37 (R Z1888 u5 5) 37),Z2777,Z3769⟩,⟨(R (R Z1013 u28 28) u52 52),(R Z2062 u100 100),(R u57 Z2927 57),(R Z3915 u60 60)⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4086,(R u76 Z184 76),(R u76 Z184 76)⟩,(R u121 Z1280 121),Z2362,Z3317⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z4162 u60 60),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,(R u37 (R u1 Z1672 1) 37),(R Z2592 u122 122),Z3613⟩,⟨Z818,(R u101 Z1933 101),Z2813,Z3813⟩,⟨(R u85 Z1064 85),Z2135,(R u121 Z3028 121),Z3957⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4004,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1112 85),(R u111 Z2201 111),(R u121 Z3138 121)⟩,⟨⟨Z400,Z4118,Z400,Z400⟩,(R (R (R u27 Z1365 27) u28 28) u59 59),(R u111 Z2414 111),Z3412⟩,⟨(R u79 Z647 79),(R Z1761 u100 100),Z2678,Z3665⟩,⟨Z921,(R u101 Z1988 101),Z2859,Z3868⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4024,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1171 85),(R u111 (R u101 Z2304 101) 111),(R Z3207 u122 122)⟩,⟨⟨Z469,Z4134,Z469,Z469⟩,Z1533,(R (R (R Z2458 u44 44) u47 47) u64 64),Z3505⟩,⟨Z717,(R u36 Z1819 36),(R u101 (R u85 Z2742 85) 101),Z3722⟩,⟨Z959,(R u36 Z2030 36),Z2897,Z3896⟩⟩,⟨⟨⟨Z139,Z4043,Z139,Z139⟩,Z1224,Z2343,Z3295⟩,⟨⟨(R u76 Z500 76),Z4150,(R u76 Z500 76),(R u76 Z500 76)⟩,(R u79 Z1595 79),Z2541,Z3568⟩,⟨Z777,(R u101 Z1894 101),Z2792,Z3778⟩,⟨(R u92 Z1023 92),(R u57 Z2070 57),(R u121 Z2936 121),Z3942⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4090,(R Z270 u5 5),(R Z270 u5 5)⟩,(R (R Z1309 u28 28) u30 30),Z2368,Z3322⟩,⟨⟨(R u79 Z556 79),(R Z4166 u60 60),(R u79 Z556 79),(R u79 Z556 79)⟩,(R u101 (R u65 Z1698 65) 101),(R (R Z2615 u52 52) u59 59),Z3617⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1937 101),Z2824,Z3821⟩,⟨(R u85 Z1069 85),(R Z2142 u58 58),(R u92 Z3085 92),Z3981⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3991,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u21 Z1080 21),Z2161,(R u92 Z3098 92)⟩,⟨⟨Z288,Z4096,Z288,Z288⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),Z2373,Z3331⟩,⟨(R u92 (R u76 Z603 76) 92),(R u36 Z1724 36),Z2630,Z3639⟩,⟨(R u85 (R u65 Z875 65) 85),Z1957,Z2838,Z3827⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4010,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u21 Z1133 21),(R u76 Z2253 76),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z405,Z4123,Z405,Z405⟩,(R u92 (R u76 Z1436 76) 92),(R u111 Z2420 111),Z3449⟩,⟨Z672,(R u36 Z1773 36),Z2688,Z3696⟩,⟨Z930,(R u111 (R u101 Z1999 101) 111),(R Z2882 u52 52),Z3876⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4029,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1195,(R u111 (R u101 Z2317 101) 111),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R Z480 u12 12),Z4139,(R Z480 u12 12),(R Z480 u12 12)⟩,Z1546,(R u111 Z2463 111),Z3514⟩,⟨Z723,(R (R u36 Z1840 36) u44 44),Z2765,Z3758⟩,⟨Z989,Z2047,Z2909,Z3907⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4048,(R Z162 u12 12),(R Z162 u12 12)⟩,(R u57 (R u27 Z1239 27) 57),Z2348,Z3304⟩,⟨⟨Z505,Z4155,Z505,Z505⟩,(R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64),(R (R Z2565 u52 52) u58 58),Z3575⟩,⟨(R u79 (R u76 Z804 76) 79),(R u37 Z1906 37),Z2798,Z3786⟩,⟨(R u21 Z1044 21),(R u121 Z2096 121),(R u121 Z2941 121),Z3950⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3997,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1104 85),(R Z2168 u122 122),(R u57 Z3111 57)⟩,⟨⟨(R u79 Z334 79),Z4100,(R u79 Z334 79),(R u79 Z334 79)⟩,(R Z1339 u122 122),Z2378,Z3338⟩,⟨(R u92 (R u76 Z610 76) 92),Z1729,Z2643,Z3653⟩,⟨Z897,(R u37 Z1970 37),Z2842,Z3831⟩⟩,⟨⟨⟨Z61,Z4014,Z61,Z61⟩,(R u85 Z1156 85),(R u76 Z2262 76),(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨(R u65 Z440 65),Z4127,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u21 Z1467 21),(R u111 (R u79 Z2426 79) 111),Z3458⟩,⟨(R Z692 u30 30),Z1785,(R Z2698 u100 100),Z3712⟩,⟨(R u27 Z941 27),(R u36 Z2017 36),Z2886,Z3880⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4033,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1201,Z2333,(R u111 Z3240 111)⟩,⟨⟨(R u76 Z489 76),Z4143,(R u76 Z489 76),(R u76 Z489 76)⟩,(R u32 (R u27 Z1554 27) 32),(R u111 Z2470 111),Z3521⟩,⟨(R u79 Z762 79),(R (R (R u36 Z1844 36) u44 44) u52 52),Z2770,Z3762⟩,⟨Z1001,Z2057,(R u57 Z2924 57),Z3911⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4083,(R u76 Z178 76),(R u76 Z178 76)⟩,(R u57 (R u27 Z1251 27) 57),Z2358,(R Z3314 u96 96)⟩,⟨⟨(R (R Z534 u12 12) u15 15),Z4159,(R (R Z534 u12 12) u15 15),(R (R Z534 u12 12) u15 15)⟩,(R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64),(R Z2588 u122 122),Z3589⟩,⟨(R u79 (R u76 Z810 76) 79),(R u37 Z1913 37),Z2806,Z3792⟩,⟨(R u85 Z1060 85),Z2112,(R (R u121 Z2945 121) u122 122),Z3954⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4001,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1108 85),(R (R (R Z2193 u44 44) u47 47) u59 59),Z3129⟩,⟨⟨(R u79 Z344 79),Z4115,(R u79 Z344 79),(R u79 Z344 79)⟩,(R u27 Z1358 27),(R u111 Z2411 111),Z3352⟩,⟨(R (R Z640 u5 5) u15 15),Z1756,Z2674,Z3660⟩,⟨Z903,(R u101 Z1985 101),Z2855,Z3854⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4020,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1167 85),Z2276,Z3204⟩,⟨⟨Z459,Z4131,Z459,Z459⟩,(R u85 Z1481 85),Z2435,Z3495⟩,⟨Z705,Z1811,(R u37 (R u21 Z2719 21) 37),Z3718⟩,⟨Z946,Z2025,Z2892,Z3884⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4040,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1218,Z2340,Z3291⟩,⟨⟨(R u76 Z496 76),Z4147,(R u76 Z496 76),(R u76 Z496 76)⟩,(R u32 Z1562 32),Z2511,Z3563⟩,⟨(R u111 (R u79 Z769 79) 111),(R u101 Z1889 101),Z2778,Z3774⟩,⟨(R (R Z1014 u28 28) u52 52),(R Z2063 u100 100),(R u57 Z2928 57),Z3916⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4087,(R Z190 u100 100),(R Z190 u100 100)⟩,(R Z1282 u91 91),Z2365,Z3318⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4163,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,(R u37 (R u1 Z1677 1) 37),(R Z2593 u122 122),Z3614⟩,⟨(R u76 Z821 76),(R u101 Z1934 101),Z2814,Z3816⟩,⟨(R u85 Z1065 85),(R (R Z2138 u44 44) u58 58),(R u121 Z3036 121),(R Z3958 u60 60)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4005,Z35,Z35⟩,Z1128,(R u111 Z2207 111),(R u121 Z3143 121)⟩,⟨⟨Z401,Z4119,Z401,Z401⟩,(R (R (R u27 Z1366 27) u28 28) u59 59),(R u111 (R u79 Z2415 79) 111),Z3415⟩,⟨(R u79 Z648 79),(R Z1762 u100 100),Z2680,Z3666⟩,⟨Z924,(R u111 (R u101 Z1995 101) 111),Z2863,Z3871⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4025,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1182,(R u101 Z2310 101),(R Z3209 u122 122)⟩,⟨⟨Z476,Z4135,Z476,Z476⟩,Z1536,(R (R Z2459 u47 47) u64 64),Z3508⟩,⟨Z718,(R u36 Z1822 36),(R u101 (R u85 Z2745 85) 101),Z3724⟩,⟨Z972,Z2031,Z2903,Z3898⟩⟩,⟨⟨⟨Z141,Z4044,Z141,Z141⟩,Z1227,Z2344,Z3296⟩,⟨⟨(R u76 Z501 76),(R Z4151 u60 60),(R u76 Z501 76),(R u76 Z501 76)⟩,(R u79 Z1599 79),Z2548,Z3569⟩,⟨(R u32 Z791 32),(R u101 Z1895 101),Z2793,Z3780⟩,⟨(R u92 Z1029 92),(R u57 Z2074 57),(R u121 Z2937 121),Z3943⟩⟩,⟨⟨⟨(R Z271 u5 5),Z4091,(R Z271 u5 5),(R Z271 u5 5)⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),Z2369,Z3323⟩,⟨⟨(R u92 (R u76 Z594 76) 92),Z4167,(R u92 (R u76 Z594 76) 92),(R u92 (R u76 Z594 76) 92)⟩,(R u101 (R u65 Z1703 65) 101),(R (R Z2616 u52 52) u59 59),Z3618⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1938 101),Z2829,Z3823⟩,⟨(R u85 Z1073 85),(R (R Z2143 u44 44) u58 58),(R u92 Z3087 92),Z3982⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3992,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1083 21),(R Z2164 u122 122),(R Z3099 u122 122)⟩,⟨⟨Z289,(R Z4097 u60 60),Z289,Z289⟩,(R u92 Z1325 92),Z2374,Z3333⟩,⟨(R u92 (R u76 Z605 76) 92),(R u36 Z1726 36),Z2636,Z3641⟩,⟨Z883,Z1958,Z2839,Z3828⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4011 u60 60),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1140 21),Z2255,(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨Z406,Z4124,Z406,Z406⟩,(R u92 (R u76 Z1440 76) 92),(R u111 (R u79 Z2421 79) 111),Z3452⟩,⟨Z678,(R u36 Z1774 36),Z2691,Z3707⟩,⟨Z932,(R u101 Z2000 101),(R Z2883 u64 64),Z3877⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4030,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u32 Z1197 32),Z2329,(R (R (R Z3234 u47 47) u59 59) u64 64)⟩,⟨⟨(R Z481 u12 12),Z4140,(R Z481 u12 12),(R Z481 u12 12)⟩,(R Z1547 u96 96),(R u111 Z2466 111),Z3515⟩,⟨(R u111 (R u79 Z757 79) 111),(R (R u36 Z1841 36) u52 52),Z2766,Z3759⟩,⟨Z990,Z2051,Z2910,Z3908⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4049,(R u76 Z172 76),(R u76 Z172 76)⟩,(R u57 Z1242 57),Z2349,Z3307⟩,⟨⟨Z512,(R Z4156 u60 60),Z512,Z512⟩,(R (R u32 (R (R Z1629 u28 28) u30 30) 32) u64 64),(R (R Z2567 u52 52) u58 58),Z3577⟩,⟨(R u79 Z805 79),(R u37 Z1907 37),Z2799,Z3787⟩,⟨(R u21 Z1046 21),(R u121 Z2100 121),(R u121 Z2942 121),Z3951⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3998,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1105 85),(R Z2169 u122 122),(R u57 Z3112 57)⟩,⟨⟨(R u79 Z335 79),Z4101,(R u79 Z335 79),(R u79 Z335 79)⟩,(R u27 Z1352 27),Z2379,Z3339⟩,⟨(R u92 (R u76 Z611 76) 92),Z1732,Z2644,Z3654⟩,⟨Z898,(R u37 Z1971 37),Z2849,Z3832⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4015,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1157 85),(R u76 Z2265 76),Z3194⟩,⟨⟨(R u65 Z446 65),Z4128,(R u65 Z446 65),(R u65 Z446 65)⟩,(R Z1470 u30 30),(R u111 (R u79 Z2427 79) 111),Z3471⟩,⟨(R Z695 u30 30),Z1791,(R Z2699 u100 100),Z3713⟩,⟨Z943,Z2019,Z2887,Z3881⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4036,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u32 Z1202 32),Z2335,(R u111 Z3245 111)⟩,⟨⟨Z491,Z4144,Z491,Z491⟩,(R u32 Z1557 32),Z2487,Z3524⟩,⟨(R u111 (R u79 Z765 79) 111),(R u37 Z1873 37),Z2771,Z3763⟩,⟨(R Z1010 u28 28),(R Z2058 u100 100),(R u57 Z2925 57),Z3913⟩⟩,⟨⟨⟨Z179,Z4084,Z179,Z179⟩,(R u121 Z1268 121),Z2359,(R Z3315 u96 96)⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4160,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,Z1659,(R Z2589 u122 122),Z3591⟩,⟨(R u76 Z814 76),(R u37 Z1915 37),Z2811,Z3810⟩,⟨(R u85 Z1061 85),Z2117,(R u121 Z3026 121),Z3955⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4002,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1109 85),(R (R Z2194 u44 44) u59 59),(R u121 Z3132 121)⟩,⟨⟨(R u79 Z346 79),Z4116,(R u79 Z346 79),(R u79 Z346 79)⟩,(R (R (R u27 Z1363 27) u28 28) u59 59),(R u111 (R u79 Z2412 79) 111),Z3359⟩,⟨(R (R Z644 u5 5) u15 15),Z1758,Z2675,Z3661⟩,⟨Z904,(R u111 (R u101 Z1986 101) 111),Z2856,Z3861⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4021,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1168 85),(R u37 Z2285 37),(R Z3205 u122 122)⟩,⟨⟨Z465,Z4132,Z465,Z465⟩,Z1496,Z2450,Z3500⟩,⟨Z709,(R Z1813 u100 100),(R u37 (R u21 Z2720 21) 37),Z3719⟩,⟨(R u27 Z954 27),(R u36 Z2028 36),Z2893,Z3885⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4041,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1220,Z2341,Z3292⟩,⟨⟨(R u76 Z497 76),Z4148,(R u76 Z497 76),(R u76 Z497 76)⟩,(R u27 Z1566 27),(R u121 Z2516 121),Z3564⟩,⟨(R u111 (R u79 Z770 79) 111),(R u101 Z1890 101),Z2790,Z3775⟩,⟨(R (R Z1015 u28 28) u52 52),Z2064,(R (R (R u57 Z2929 57) u58 58) u59 59),Z3917⟩⟩,⟨⟨⟨Z247,Z4088,Z247,Z247⟩,Z1288,Z2366,Z3319⟩,⟨⟨(R u76 Z547 76),Z4164,(R u76 Z547 76),(R u76 Z547 76)⟩,(R u37 (R u1 Z1678 1) 37),Z2594,Z3615⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1935 101),Z2815,Z3817⟩,⟨(R u85 Z1066 85),(R (R Z2140 u44 44) u58 58),(R u121 Z3037 121),Z3959⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4007,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1129,(R u111 Z2214 111),(R u121 Z3144 121)⟩,⟨⟨Z402,Z4120,Z402,Z402⟩,(R (R u27 Z1367 27) u59 59),(R u111 Z2416 111),Z3422⟩,⟨Z651,Z1765,Z2682,Z3668⟩,⟨Z926,(R u101 Z1996 101),Z2875,Z3873⟩⟩,⟨⟨⟨Z87,Z4026,Z87,Z87⟩,(R u32 Z1187 32),(R u101 Z2311 101),(R Z3210 u122 122)⟩,⟨⟨Z477,Z4136,Z477,Z477⟩,Z1543,(R (R (R Z2460 u44 44) u47 47) u64 64),Z3509⟩,⟨Z719,(R u36 Z1825 36),(R u101 (R u85 Z2746 85) 101),Z3746⟩,⟨Z981,Z2035,Z2906,Z3900⟩⟩,⟨⟨⟨(R u36 Z151 36),Z4045,(R u36 Z151 36),(R u36 Z151 36)⟩,(R Z1229 u96 96),Z2345,Z3298⟩,⟨⟨Z502,Z4152,Z502,Z502⟩,(R (R Z1601 u91 91) u96 96),Z2560,Z3570⟩,⟨(R u32 Z793 32),(R u101 Z1898 101),Z2794,Z3782⟩,⟨(R u92 Z1033 92),(R u57 Z2076 57),(R u121 Z2938 121),Z3944⟩⟩,⟨⟨⟨Z284,Z4092,Z284,Z284⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),Z2370,Z3325⟩,⟨(R u92 (R u76 Z597 76) 92),(R u101 (R u65 Z1704 65) 101),(R (R Z2618 u52 52) u59 59),Z3619⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1939 101),Z2830,Z3824⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2148,(R u92 Z3088 92),Z3983⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
