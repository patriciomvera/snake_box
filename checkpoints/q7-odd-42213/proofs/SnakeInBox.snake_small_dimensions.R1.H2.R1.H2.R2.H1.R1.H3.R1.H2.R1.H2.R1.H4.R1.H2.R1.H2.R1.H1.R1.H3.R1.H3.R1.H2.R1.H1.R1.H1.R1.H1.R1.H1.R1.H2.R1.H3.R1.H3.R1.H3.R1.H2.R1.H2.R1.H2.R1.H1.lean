import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def s2588501 : Store4 := (node (node (node (node (node (lf 57349) (lf 101716973740181) (lf 8121032745) (lf 57349)) (node (lf 1204243) (lf 127008023044231) (lf 68727731888189) (lf 1204243)) (node (lf 1269907) (lf 119311307415701) (lf 3227975) (lf 1269907)) (node (lf 8560118009301034123428) (lf 16980386013) (lf 136353804124246) (lf 8560118009301034123428))) (node (node (lf 13221568645) (lf 136901614280857) (lf 909391) (lf 13221568645)) (node (lf 10182836929063844724740) (lf 5167947789) (lf 999518) (lf 10182836929063844724740)) (node (lf 999903581216882830) (lf 8191327264458147414166) (lf 3293535) (lf 999903581216882830)) (node (lf 15906250925) (lf 15101321431) (lf 15906250925) (lf 15906250925))) (node (node (lf 13355901063) (lf 8389107765) (lf 67076786634802) (lf 13355901063)) (node (lf 14295670933) (lf 16040730831) (lf 3178761) (lf 14295670933)) (node (lf 29140078338053) (lf 1117015867454570648) (lf 92369177608216) (lf 29140078338053)) (node (lf 12819226791) (lf 8302034753247350751392) (lf 12819226791) (lf 12819226791))) (node (node (lf 756688309476966532) (lf 393248) (lf 141303956054201) (lf 756688309476966532)) (node (lf 14429642899) (lf 5704933395) (lf 3309863) (lf 14429642899)) (node (lf 10847144907794660253702) (lf 53332555767885) (lf 123157382692916) (lf 10847144907794660253702)) (node (lf 434227) (lf 61029808136231) (lf 434227) (lf 434227)))) (node (node (node (lf 1204357) (lf 101716973625493) (lf 16712016041) (lf 1204357)) (node (lf 10134659219) (lf 745551) (lf 68726725247036) (lf 10134659219)) (node (lf 12684845205) (lf 990909030104334484) (lf 3195211) (lf 12684845205)) (node (lf 8560118009301034107016) (lf 16980353229) (lf 138553498501216) (lf 8560118009301034107016))) (node (node (lf 13221666949) (lf 136351858360472) (lf 131407143362735) (lf 13221666949)) (node (lf 117108257235091) (lf 14832738501) (lf 17249042656) (lf 117108257235091)) (node (lf 6509830161) (lf 9076798001593970114710) (lf 3342691) (lf 6509830161)) (node (lf 12684992653) (lf 1008928926708973774) (lf 12684992653) (lf 12684992653))) (node (node (lf 22541666164741) (lf 12685107381) (lf 2023603) (lf 22541666164741)) (node (lf 47830433718291) (lf 16040714383) (lf 3211543) (lf 47830433718291)) (node (lf 99517145063557) (lf 6376087635) (lf 123155503644696) (lf 99517145063557)) (node (lf 16040583343) (lf 9445746396616225063072) (lf 16040583343) (lf 16040583343))) (node (node (lf 918828891648401540) (lf 178125984538628) (lf 1121531562716496056) (lf 918828891648401540)) (node (lf 13745439023113) (lf 14295916691) (lf 3244331) (lf 13745439023113)) (node (lf 127005338427527) (lf 12839492374438441861196) (lf 1753174) (lf 127005338427527)) (node (lf 12550840499) (lf 128108608413863) (lf 12550840499) (lf 12550840499)))) (node (node (node (lf 1409359877) (lf 846776247694688404) (lf 8389500973) (lf 1409359877)) (node (lf 1220629) (lf 1794255) (lf 141304224653501) (lf 1220629)) (node (lf 990879889287708812) (lf 51682885648454) (lf 3342667) (lf 990879889287708812)) (node (lf 1532079) (lf 6510338135) (lf 1532079) (lf 1532079))) (node (node (lf 2617434119) (lf 12685107355) (lf 60480388137008) (lf 2617434119)) (node (lf 10268876933) (lf 15906480269) (lf 3195139) (lf 10268876933)) (node (lf 1843361) (lf 136904298930391) (lf 3187075) (lf 1843361)) (node (lf 3288719399) (lf 53332555735073) (lf 3288719399) (lf 3288719399))) (node (node (lf 84122371432583) (lf 139100905971885) (lf 1859795) (lf 84122371432583)) (node (lf 5838659603) (lf 6510223377) (lf 3162395) (lf 5838659603)) (node (lf 12148056197) (lf 16846151899) (lf 1376296) (lf 12148056197)) (node (lf 3288703017) (lf 15906709669) (lf 3288703017) (lf 3288703017))) (node (node (lf 11745222791) (lf 116561924366468) (lf 8389615707) (lf 11745222791)) (node (lf 17593863929864) (lf 1744981) (lf 3277117) (lf 17593863929864)) (node (lf 26940786663461) (lf 139103053766869) (lf 2064508) (lf 26940786663461)) (node (lf 1482805) (lf 8781695141208057757862) (lf 1482805) (lf 1482805)))) (node (node (node (lf 4630683653) (lf 3355754518) (lf 139104127393965) (lf 4630683653)) (node (lf 29138736029701) (lf 6241787981) (lf 1139548160517701820) (lf 29138736029701)) (node (lf 855771900466610318) (lf 122610110881991) (lf 3277149) (lf 855771900466610318)) (node (lf 4094009381) (lf 12913153249393756520526) (lf 4094009381) (lf 4094009381))) (node (node (lf 11208302727) (lf 4094124085) (lf 1007699) (lf 11208302727)) (node (lf 117108257235077) (lf 6375989319) (lf 3293443) (lf 117108257235077)) (node (lf 10805780625) (lf 123709622493337) (lf 116557896908816) (lf 10805780625)) (node (lf 495422350444249102) (lf 141302345490649) (lf 495422350444249102) (lf 495422350444249102))) (node (node (lf 92918464454789) (lf 12819316910) (lf 16712130791) (lf 92918464454789)) (node (lf 118207768879251) (lf 123159329751244) (lf 3227941) (lf 118207768879251)) (node (lf 2751782919) (lf 9224371956933029675162) (lf 126455112319016) (lf 2751782919)) (node (lf 401425) (lf 127558517031076) (lf 401425) (lf 401425))) (node (node (lf 6493974569610265067656) (lf 1468229558850871302) (lf 16980599003) (lf 6493974569610265067656)) (node (lf 7969822190145161576596) (lf 46734747664404) (lf 3260741) (lf 7969822190145161576596)) (node (lf 468396903785332744) (lf 139103322218709) (lf 136353669906516) (lf 468396903785332744)) (node (lf 29140413874196) (lf 1908841) (lf 29140413874196) (lf 29140413874196))))) (node (node (node (node (lf 155653) (lf 103915996995749) (lf 16712016103) (lf 155653)) (node (lf 1543675923) (lf 117661570228358) (lf 68727664902236) (lf 1543675923)) (node (lf 1532059) (lf 990910679573217476) (lf 3293511) (lf 1532059)) (node (lf 8560081976655523119240) (lf 139103053717709) (lf 138552827412566) (lf 8560081976655523119240))) (node (node (lf 11074117765) (lf 136901614182553) (lf 909359) (lf 11074117765)) (node (lf 10182981044251920580612) (lf 7315628109) (lf 901214) (lf 10182981044251920580612)) (node (lf 1318945) (lf 9076798002144061571222) (lf 3318163) (lf 1318945)) (node (lf 12684992677) (lf 15101321423) (lf 12684992677) (lf 12684992677))) (node (node (lf 13356032135) (lf 8389107757) (lf 2056439) (lf 13356032135)) (node (lf 117110136283269) (lf 14966972615) (lf 3326217) (lf 117110136283269)) (node (lf 1315075283132653572) (lf 6376104027) (lf 1245208) (lf 1315075283132653572)) (node (lf 11745419407) (lf 9445746397716005191840) (lf 11745419407) (lf 11745419407))) (node (node (lf 9731940485) (lf 4026925088) (lf 1153058410315186392) (lf 9731940485)) (node (lf 14429642887) (lf 12470404365078758055954) (lf 3326247) (lf 14429642887)) (node (lf 96218610196615) (lf 68725987057749) (lf 126455917625396) (lf 96218610196615)) (node (lf 3959857203) (lf 495453140528414790) (lf 3959857203) (lf 3959857203)))) (node (node (node (lf 1204359) (lf 846777897163571364) (lf 136355080093864) (lf 1204359)) (node (lf 12013707411) (lf 181425459019852) (lf 141304224768237) (lf 12013707411)) (node (lf 12684894357) (lf 990910679573102740) (lf 3244363) (lf 12684894357)) (node (lf 483373) (lf 1826911) (lf 136354877866086) (lf 483373))) (node (node (lf 13221798021) (lf 4094124083) (lf 16040706222) (lf 13221798021)) (node (lf 12147925139) (lf 15906480325) (lf 17249009888) (lf 12147925139)) (node (lf 1297089471455625232) (lf 123709622509781) (lf 3309933) (lf 1297089471455625232)) (node (lf 15906349229) (lf 1843297) (lf 15906349229) (lf 15906349229))) (node (node (lf 22541666230281) (lf 139100906021045) (lf 2056419) (lf 22541666230281)) (node (lf 1677910023) (lf 1712209) (lf 3277079) (lf 1677910023)) (node (lf 12148088997) (lf 14967087323) (lf 126454038577176) (lf 12148088997)) (node (lf 16040452239) (lf 23757373539) (lf 16040452239) (lf 16040452239))) (node (node (lf 9731956871) (lf 14295867589) (lf 1153058409375531192) (lf 9731956871)) (node (lf 17593863946260) (lf 14698602707) (lf 3260715) (lf 17593863946260)) (node (lf 95668787273862) (lf 123709890978005) (lf 1835104) (lf 95668787273862)) (node (lf 12148170899) (lf 127008828350631) (lf 12148170899) (lf 12148170899)))) (node (node (node (lf 2483101701) (lf 846777897163456660) (lf 1639378441399271468) (lf 2483101701)) (node (lf 29138736029715) (lf 14631420108) (lf 1153060609606910172) (lf 29138736029715)) (node (lf 990895282853200020) (lf 51682885648406) (lf 3211601) (lf 990895282853200020)) (node (lf 12483674284) (lf 6510338127) (lf 12483674284) (lf 12483674284))) (node (node (lf 4764917767) (lf 12819325083) (lf 60480119504944) (lf 4764917767)) (node (lf 12147957909) (lf 1695823) (lf 3227907) (lf 12147957909)) (node (lf 10805780625) (lf 123709622509721) (lf 3219847) (lf 10805780625)) (node (lf 7449485359) (lf 53332622934048) (lf 7449485359) (lf 7449485359))) (node (node (lf 92918464454791) (lf 16980091061) (lf 1859763) (lf 92918464454791)) (node (lf 5838659591) (lf 12396644407632502292496) (lf 3178785) (lf 5838659591)) (node (lf 810742502202318980) (lf 14967070875) (lf 116559507521576) (lf 810742502202318980)) (node (lf 401453) (lf 15906414757) (lf 401453) (lf 401453))) (node (node (lf 13892968591) (lf 1630279) (lf 8389615675) (lf 13892968591)) (node (lf 119309428007063) (lf 51132995510293) (lf 3350935) (lf 119309428007063)) (node (lf 22542605918217) (lf 14832853205) (lf 117661971955796) (lf 22542605918217)) (node (lf 33538661720085) (lf 9076843046387410583718) (lf 33538661720085) (lf 33538661720085)))) (node (node (node (lf 4630814725) (lf 311318) (lf 138554371571884) (lf 4630814725)) (node (lf 46730922074117) (lf 7315529805) (lf 1153060608667254972) (lf 46730922074117)) (node (lf 999887088542466190) (lf 119311441649815) (lf 3342685) (lf 999887088542466190)) (node (lf 7315234853) (lf 123710025195735) (lf 7315234853) (lf 7315234853))) (node (node (lf 13355786375) (lf 8389107771) (lf 1007667) (lf 13355786375)) (node (lf 117110136316053) (lf 7449731143) (lf 3318163) (lf 117110136316053)) (node (lf 15100813465) (lf 136903762026649) (lf 117657408552976) (lf 15100813465)) (node (lf 11879702695) (lf 141302345474209) (lf 11879702695) (lf 11879702695))) (node (node (lf 92919001325701) (lf 4094042145) (lf 16712130775) (lf 92919001325701)) (node (lf 10268893319) (lf 114912791199888) (lf 3309861) (lf 10268893319)) (node (lf 6912548903) (lf 1810525) (lf 138549740404776) (lf 6912548903)) (node (lf 97318524493969) (lf 129757540286628) (lf 97318524493969) (lf 97318524493969))) (node (node (lf 7674638247921714299016) (lf 127008023109831) (lf 16980598971) (lf 7674638247921714299016)) (node (lf 7969822190145161576584) (lf 50583239688212) (lf 3293509) (lf 7969822190145161576584)) (node (lf 468400752277372936) (lf 15101305045) (lf 138552693194836) (lf 468400752277372936)) (node (lf 32988905898004) (lf 8121032807) (lf 32988905898004) (lf 32988905898004))))) (node (node (node (node (lf 141838207991812) (lf 103916265447589) (lf 15638257833) (lf 141838207991812)) (node (lf 3422740499) (lf 126457663250566) (lf 68727664902204) (lf 3422740499)) (node (lf 1794203) (lf 990910679573217428) (lf 3342663) (lf 1794203)) (node (lf 8560118005452542083208) (lf 14832804045) (lf 126458870415456) (lf 8560118005452542083208))) (node (node (lf 13221601413) (lf 101716906541208) (lf 7449927759) (lf 13221601413)) (node (lf 10268876947) (lf 6241755149) (lf 141304224751841) (lf 10268876947)) (node (lf 2214797329) (lf 9076770979996205891734) (lf 3162467) (lf 2214797329)) (node (lf 11611185293) (lf 14967070935) (lf 11611185293) (lf 11611185293))) (node (node (lf 7305658333200028598407) (lf 68723570810925) (lf 2023651) (lf 7305658333200028598407)) (node (lf 1237015) (lf 16040714439) (lf 3178773) (lf 1237015)) (node (lf 1315079681447600132) (lf 6241869907) (lf 116558433779736) (lf 1315079681447600132)) (node (lf 16040452263) (lf 9445746397716005126304) (lf 16040452263) (lf 16040452263))) (node (node (lf 11611021453) (lf 1613893) (lf 1153058410315186360) (lf 11611021453)) (node (lf 1253401) (lf 14430150867) (lf 3162411) (lf 1253401)) (node (lf 127005338443943) (lf 68725987057741) (lf 138550545711156) (lf 127005338443943)) (node (lf 483379) (lf 495453140528414758) (lf 483379) (lf 483379)))) (node (node (node (lf 9798992004) (lf 846777897163571348) (lf 1941613) (lf 9798992004)) (node (lf 12013723795) (lf 1695949) (lf 139105067180253) (lf 12013723795)) (node (lf 14832377997) (lf 1761367) (lf 3260747) (lf 14832377997)) (node (lf 163831125229612) (lf 53332690034775) (lf 138553901154406) (lf 163831125229612))) (node (node (lf 1543577607) (lf 8254890043) (lf 7449976913) (lf 1543577607)) (node (lf 14295408787) (lf 13758931085) (lf 3162371) (lf 14295408787)) (node (lf 1319065) (lf 136903762043093) (lf 3285391) (lf 1319065)) (node (lf 15906218125) (lf 53332690051153) (lf 15906218125) (lf 15906218125))) (node (node (lf 9740061023700435124228) (lf 16980091067) (lf 2056403) (lf 9740061023700435124228)) (node (lf 47830433718279) (lf 6510223439) (lf 3293463) (lf 47830433718279)) (node (lf 11342749829) (lf 16846135515) (lf 136349643374616) (lf 11342749829)) (node (lf 3288719401) (lf 1892579) (lf 3288719401) (lf 3288719401))) (node (node (lf 11745239183) (lf 13758931077) (lf 2056315) (lf 11745239183)) (node (lf 13745371906056) (lf 14430134419) (lf 3309867) (lf 13745371906056)) (node (lf 126455515504774) (lf 139103322218715) (lf 1884262) (lf 126455515504774)) (node (lf 12550824083) (lf 9076870068535266394310) (lf 12550824083) (lf 12550824083)))) (node (node (node (lf 4630585349) (lf 409638) (lf 16980484301) (lf 4630585349)) (node (lf 46730922074131) (lf 1679437) (lf 1153060609606910140) (lf 46730922074131)) (node (lf 990895282853150860) (lf 47834259308566) (lf 3277139) (lf 990895282853150860)) (node (lf 3288703013) (lf 6376087639) (lf 3288703013) (lf 3288703013))) (node (node (lf 4765048839) (lf 12550824091) (lf 59380607877168) (lf 4765048839)) (node (lf 14295441557) (lf 5436465223) (lf 3252619) (lf 14295441557)) (node (lf 15100813465) (lf 136903762043033) (lf 92368640737296) (lf 15100813465)) (node (lf 3154436111) (lf 53332622835744) (lf 3154436111) (lf 3154436111))) (node (node (lf 92919001325703) (lf 16980091053) (lf 1728691) (lf 92919001325703)) (node (lf 10256777027746147745798) (lf 123709085573265) (lf 3244321) (lf 10256777027746147745798)) (node (lf 1368103) (lf 14698569883) (lf 117659019165736) (lf 1368103)) (node (lf 3288670225) (lf 129757943185604) (lf 3288670225) (lf 3288670225))) (node (node (lf 44532435656713) (lf 56630687948871) (lf 1007707) (lf 44532435656713)) (node (lf 6789122479188201341064) (lf 50583239802948) (lf 3178821) (lf 6789122479188201341064)) (node (lf 216195324652584968) (lf 16980353243) (lf 123159530176596) (lf 216195324652584968)) (node (lf 32988906012708) (lf 9076870068535266164902) (lf 32988906012708) (lf 32988906012708)))) (node (node (node (lf 10000343173) (lf 101716973658265) (lf 1957999) (lf 10000343173)) (node (lf 46732801155093) (lf 6241755205) (lf 8188182622) (lf 46732801155093)) (node (lf 999903581619568790) (lf 118211661586583) (lf 3211615) (lf 999903581619568790)) (node (lf 7315365933) (lf 15101321435) (lf 7315365933) (lf 7315365933))) (node (node (lf 13355835527) (lf 68723570860085) (lf 811059) (lf 13355835527)) (node (lf 12147925125) (lf 14027448519) (lf 3326211) (lf 12147925125)) (node (lf 1351717) (lf 136904298930329) (lf 126453501706256) (lf 1351717)) (node (lf 12819243183) (lf 141302345441489) (lf 12819243183) (lf 12819243183))) (node (node (lf 92919001391241) (lf 491568) (lf 16577781975) (lf 92919001391241)) (node (lf 14429659287) (lf 5839167571) (lf 3211559) (lf 14429659287)) (node (lf 6912598055) (lf 53332555817045) (lf 1474612) (lf 6912598055)) (node (lf 97318390276241) (lf 1892455) (lf 97318390276241) (lf 97318390276241))) (node (node (lf 7674638256168252850316) (lf 118211393151111) (lf 138555311210682) (lf 7674638256168252850316)) (node (lf 7969822190145161560200) (lf 121510330785989) (lf 3162439) (lf 7969822190145161560200)) (node (lf 468400752277356552) (lf 139103322218701) (lf 123159664394326) (lf 468400752277356552)) (node (lf 103916265447603) (lf 7047274537) (lf 103916265447603) (lf 103916265447603))))) (node (node (node (node (lf 1106053) (lf 103916265447573) (lf 136904835915945) (lf 1106053)) (node (lf 3025491222364862709779) (lf 647245) (lf 68727664771132) (lf 3025491222364862709779)) (node (lf 10403094669) (lf 972894631594852500) (lf 3162443) (lf 10403094669)) (node (lf 8560118009301034123400) (lf 16980353237) (lf 136354475212896) (lf 8560118009301034123400))) (node (node (lf 11074183301) (lf 136351858458792) (lf 7449927727) (lf 11074183301)) (node (lf 99516071190675) (lf 15906513101) (lf 17249042680) (lf 99516071190675)) (node (lf 6509830169) (lf 9076798002144061472918) (lf 3228003) (lf 6509830169)) (node (lf 15906218149) (lf 14967038159) (lf 15906218149) (lf 15906218149))) (node (node (lf 22541666164743) (lf 11658900734477227950124) (lf 2023635) (lf 22541666164743)) (node (lf 1677910035) (lf 16040845519) (lf 3293461) (lf 1677910035)) (node (lf 11611218085) (lf 8255152219) (lf 117657945423896) (lf 11611218085)) (node (lf 12819226767) (lf 9445746397715736690848) (lf 12819226767) (lf 12819226767))) (node (node (lf 13758505101) (lf 46734412128261) (lf 1153058410315055288) (lf 13758505101)) (node (lf 18143619768341) (lf 14698586323) (lf 3195179) (lf 18143619768341)) (node (lf 127004935774343) (lf 68725718556749) (lf 1736788) (lf 127004935774343)) (node (lf 417811) (lf 495453140528185382) (lf 417811) (lf 417811)))) (node (node (node (lf 1089541) (lf 828761849185206420) (lf 8389501005) (lf 1089541)) (node (lf 7748434236364146507923) (lf 1794253) (lf 141304224653533) (lf 7748434236364146507923)) (node (lf 846764701211852940) (lf 52232641372183) (lf 3293515) (lf 846764701211852940)) (node (lf 1433773) (lf 6510338139) (lf 138555109113976) (lf 1433773))) (node (node (lf 2617319431) (lf 12819341499) (lf 7449976881) (lf 2617319431)) (node (lf 117110136283283) (lf 15906611405) (lf 3187075) (lf 117110136283283)) (node (lf 1319057) (lf 119311441764505) (lf 3252619) (lf 1319057)) (node (lf 1433647) (lf 53332690051105) (lf 1433647) (lf 1433647))) (node (node (lf 9740061028098481635332) (lf 12685058221) (lf 2056371) (lf 9740061028098481635332)) (node (lf 5838675991) (lf 6510223437) (lf 3326231) (lf 5838675991)) (node (lf 12148121765) (lf 14832853147) (lf 138548666662936) (lf 12148121765)) (node (lf 401455) (lf 15906709701) (lf 401455) (lf 401455))) (node (node (lf 13892722831) (lf 14295801989) (lf 1024123) (lf 13892722831)) (node (lf 17593863946248) (lf 981902380739747986) (lf 3326251) (lf 17593863946248)) (node (lf 1384489) (lf 15101305051) (lf 2031736) (lf 1384489)) (node (lf 102266662445202) (lf 9076870068535266394278) (lf 102266662445202) (lf 102266662445202)))) (node (node (node (lf 2483200005) (lf 409622) (lf 16980484269) (lf 2483200005)) (node (lf 46732801122323) (lf 5436448837) (lf 1153060609606779068) (lf 46732801122323)) (node (lf 10403111055) (lf 119311441748167) (lf 3244381) (lf 10403111055)) (node (lf 4094042157) (lf 6376054863) (lf 4094042157) (lf 4094042157))) (node (node (lf 10134560903) (lf 1548349) (lf 1007715) (lf 10134560903)) (node (lf 99516071190661) (lf 6376005711) (lf 3260675) (lf 99516071190661)) (node (lf 15100813457) (lf 136904298930389) (lf 1179664) (lf 15100813457)) (node (lf 7449468967) (lf 53332488618016) (lf 7449468967) (lf 7449468967))) (node (node (lf 84122371432581) (lf 1135011022429913260) (lf 1126035161941164210) (lf 84122371432581)) (node (lf 10268893331) (lf 123709085556881) (lf 3178789) (lf 10268893331)) (node (lf 3154452519) (lf 16846119067) (lf 123156577386536) (lf 3154452519)) (node (lf 401449) (lf 129757943185572) (lf 401449) (lf 401449))) (node (node (lf 2951695233922430500872) (lf 1468220762757849094) (lf 1007675) (lf 2951695233922430500872)) (node (lf 7969714099905612644488) (lf 50583239802900) (lf 3227973) (lf 7969714099905612644488)) (node (lf 468400752277372964) (lf 123709890928845) (lf 126458065109076) (lf 468400752277372964)) (node (lf 32988906012692) (lf 9076870067985174806694) (lf 32988906012692) (lf 32988906012692)))) (node (node (node (lf 11074084997) (lf 136901614280873) (lf 909415) (lf 11074084997)) (node (lf 46732801122309) (lf 7315497029) (lf 999534) (lf 46732801122309)) (node (lf 999903581619536014) (lf 9076798002144061571270) (lf 3244383) (lf 999903581619536014)) (node (lf 11879686309) (lf 123710025162959) (lf 11879686309) (lf 11879686309))) (node (node (lf 11208417415) (lf 4094074925) (lf 679987) (lf 11208417415)) (node (lf 14295408773) (lf 14966989007) (lf 3350935) (lf 14295408773)) (node (lf 29139809902597) (lf 1008925627905638552) (lf 136349106503696) (lf 29139809902597)) (node (lf 16040468655) (lf 141302345441441) (lf 16040468655) (lf 16040468655))) (node (node (lf 684626317392527492) (lf 491552) (lf 2039929) (lf 684626317392527492)) (node (lf 118207768879239) (lf 6107603027) (lf 3227943) (lf 118207768879239)) (node (lf 6912532487) (lf 68725718605909) (lf 117659824472116) (lf 6912532487)) (node (lf 1466419) (lf 61029808365639) (lf 1466419) (lf 1466419))) (node (node (lf 7674638256168252850312) (lf 127007486173319) (lf 2072701) (lf 7674638256168252850312)) (node (lf 155037179789339) (lf 117112149942421) (lf 3211591) (lf 155037179789339)) (node (lf 101716168335525) (lf 15101305037) (lf 126458199326806) (lf 101716168335525)) (node (lf 101716973740197) (lf 66527500754985) (lf 101716973740197) (lf 101716973740197))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3aa2c8c3870931 0x5241094593813a 0x11bc2504595817a 0x166616e83128b2f) (w 0x1a22cdc4390941 0x2740fb459d855a 0x122d0c1e10b3f 0xfba023c0470092)) (q (w 0x127a2d1c44908a6 0x10ec10b45a5883e 0xe8c1ce82928b4f 0x16a621f83128747) (w 0xa42d5c0ad0019 0xc122d6c303060a 0x16c624985af889a 0x322d9c1e1042d))) (q (q (w 0xc9a2dac0d701b6 0x124a190c321088e 0xcec2b343278886 0x15aa2dbc5430ade) (w 0x16e62a1856f067a 0x14222ddc0bb0609 0xccc2b445bd8a66 0x10e424e45bf8ad6)) (q (w 0x6d60da82148b83 0x7e22e1c12d0235 0x2ec2ae45c583c2 0x13322e4c5670b8f) (w 0x148c28744bb8976 0x13360c6828b09da 0x322e5c1eb0419 0x12fc27745cd815e)))) (q (q (q (w 0xb9418244ef831a 0x174612984968b9f 0xa4a2e9c3870609 0x133a2eac373070a) (w 0xb7417c44cf897e 0x15bc19a85688baf 0x176e080800c8bb3 0xc822eec21f08c9)) (q (w 0x11d425045df8742 0x178e1ba82928bc3 0x128a276c4ed0319 0xaa414945e5883e) (w 0x166c18945e78696 0x17ae13d85688bd3 0x17322f6c5d50b59 0x2a400645cd8186))) (q (q (w 0x75c13045ef8172 0x17ce20683d68be3 0xc122fac26f060d 0x11f22f3c3070bce) (w 0x17d22fbc19106a2 0xb94070800d0186 0x17e623784868beb 0xaac20d45fb8482)) (q (w 0xb0c1a983a88bfb 0x7da08cc11f0232 0xe441884353887e 0x17b617285ec8bff) (w 0x1282300c0430506 0x181610a86038876 0x9ec30046078722 0x182e097811e8c13))))) (q (q (q (q (w 0x852306c1550c0d 0x14bc259460f83c2 0x184e13283d48c23 0xf541ec81a70835) (w 0x6840d381888c2b 0x9440c941a78836 0x186620684348c2f 0x142a30bc24b0c2d)) (q (w 0x184614580050c22 0x121230dc01b02f1 0x55410c461d8482 0x188613786148c3f) (w 0x17fa311c1e103e9 0xdd41ac462585ba 0x10541eb4627820a 0x7b423d84568c53))) (q (q (w 0x51c00681930c57 0x10541ea83d704da 0x93412a81928c5b 0x178e1c485e2849b) (w 0x47c08d823304b1 0x96625f84bc8467 0x6241ec81a10bf9 0x12f610f814b07ae)) (q (w 0x120a25fc5f30905 0x10c0b545f3881a 0x184e30982f48c5f 0x18c625784f504d1) (w 0x892283c28b0a0e 0x2ac2e5463383fe 0x18d62ca800d0b97 0x183a31bc46f0905)))) (q (q (q (w 0x11e422b463982aa 0xa4c20c81928c77 0x126c24b847908f6 0x85220cc5e3049a) (w 0x1054149463d8876 0x190619684628c7f 0x904321c12704bd 0x191e20884848c8b)) (q (w 0x159a306c60d0ad1 0xfa422c860d0c82 0x192616883b48c1b 0x12fa325c45908c9) (w 0x1164237846502fe 0x19361b183eb07d2 0x122d0c2410b41 0x12fa327c4b50966))) (q (q (w 0x7dc0fd843b027a 0xfac1f483630482 0xbda0fdc543013a 0xd5c04744bf887e) (w 0x54422b800d08fa 0x8940c881ff0412 0xd5e232847f02d6 0xf5a328c12701e1)) (q (w 0x11bc241840d06ae 0xcfc18b831b06c6 0xfac1d5845908c6 0xfa4306864d05e2) (w 0x49c2f843578086 0x1552329c5510c9b 0x195609386070be2 0x12a232bc29f0905)))))) (q (q (q (q (q (w 0x3232cc3ab08fe 0x8342ca865b83d6 0x19760b281928b2b 0x171232cc65906ad) (w 0x54432d465f813a 0x5d232dc213041a 0x5d629b81d70096 0x904330c1e103ed)) (q (w 0x1996274818c8cc7 0xa2a21ec43d0429 0x9240c9450b8a16 0x87c2ca8249849e) (w 0x17442278210849f 0x64c176862a8b2b 0x18ae0a68147001a 0x126c10281a302a5))) (q (q (w 0xf5401582710552 0x18ce0bf86328ccf 0x199e0bf82f10ccd 0xa4c23c863308ad) (w 0xc5c2328667082a 0xfac1f4845908c6 0x5fc329463384f6 0xac2ed417f8a86)) (q (w 0x115c245812107aa 0x4840ef82148243 0x5540b581c30382 0x18600f80608243) (w 0x4822edc1d904c1 0x11a418d83170632 0xfac319817f08b2 0x18aa090c04307d2)))) (q (q (q (w 0x5941f5804308b2 0x2740fc41218242 0x77c0aa821482ff 0x115c11a8192862f) (w 0x123c245841706b2 0x8d631683d70526 0x8d417586290525 0x9ec1f583e90086)) (q (w 0xe94149423582ca 0x9ec1f582350c52 0x106422c83e90242 0xf5a090c27b02ca) (w 0x4843294235882e 0x12b400241218a86 0x87c31a431b895e 0x196409085708833))) (q (q (w 0x12be06783148243 0x160c16e854304e6 0x18c4256462b8242 0xb7425744ad800a) (w 0x12fa318c2730c5b 0x18ac0aa821506c6 0x93e127816a897f 0x121c20684390c25)) (q (w 0x32c07746138912 0x12d42598047000a 0x90c11d818d09d2 0x155409383630c26) (w 0x26c12781af02ca 0x157c25f8091012a 0xfa4021863103f6 0x18ac090854307d6))))) (q (q (q (q (w 0x554303855e808f 0x94c20c865483f7 0x10c0aa863903f6 0x11e2a18121008e) (w 0x159a090c09901e1 0xdc414941fb808e 0xb942b443718706 0x181c02183870b5a)) (q (w 0x15a21c1c1fb02aa 0x5541c1832d0c0e 0xcb4300438383f6 0x17340b2824e8833) (w 0x544006424f8086 0x12d622b82e90967 0x12fe18a843f0431 0x13a62aa80cf04e6))) (q (q (w 0x55422c8469065a 0x16b6127854307d2 0x13a225fc0cf097d 0xd5c2d684610c12) (w 0x93c2a181550ab6 0xe0c23e43578706 0x13a602182830522 0x342d6c26f07b1)) (q (w 0x13a422b82e90c03 0xfa422c81fd040a 0x7f6021819107d6 0x83c274c1eb0c01) (w 0x80c25a46098b9a 0xfa41f581fd0c12 0xc520fec4590086 0x11f40fe4203887e)))) (q (q (q (w 0xa0c14881910706 0xcb42f641fd8086 0x7f602181fd04f6 0xb942f385f50645) (w 0x173422c827b065a 0x118430643838086 0xac00644b5808e 0x115417482110bcf)) (q (w 0x17b62e683050616 0x11540f585e70611 0x17b425a820d0426 0x12d60fe80430b9a) (w 0x1ea274c1ff09d1 0x1840ba807f021a 0x196c2748211027a 0xfac1f48155096a))) (q (q (w 0xd5c12785cd0a86 0xaf40fe81bb0386 0x5ac02183830506 0x11c2b38043049e) (w 0x1860218282808f 0x134203dc1010225 0x1064030410d8a62 0x5d6137830a80c3)) (q (w 0x55431c84bf0abd 0x9ec023854304e6 0xb62023c1fb00c2 0x4e403c807f00ce) (w 0x7ee110855c80c3 0x181c2ec41fd808e 0x1164234815508be 0x11e0fe804707d2))))))) (q (q (q (q (q (q (w 0x11a0fec33b08d1 0x41408940478c72 0xb6609680f8849f 0x7f21abc12d023d) (w 0x16f428e41fd8446 0x8c412b43838516 0x95e11084688463 0xf5a1f4c151041d)) (q (w 0xb9418343eb8556 0x12d619684688833 0x82a25fc27b067d 0x68424a844f033e) (w 0x686036807e833f 0xfca24ac33708cd 0x134622c8403079a 0x1192274c39f063d))) (q (q (w 0x10aa232c4590806 0x56c1f3451d858a 0x10dc1f143e7883e 0x16f6237849c8abf) (w 0x3e22e6c3a1078d 0x11a200ec0fb003a 0x84a2f3c4590806 0xcf42f345ed8166)) (q (w 0x182608181128beb 0xfca306c40d07b5 0x2ec18346138076 0x18c6229820a8c57) (w 0x18aa229c453041d 0x964002462b85ca 0x18ce20f843084b3 0x127a31ac3790609)))) (q (q (q (w 0x942ce465588de 0x190622d86408b3b 0x18aa25ac45b0969 0x9440cf462b865e) (w 0x94625c8004833f 0x12258c4b10009 0x13940c64005896e 0x12e6273818c896f)) (q (w 0xa2a0c6c4eb0319 0x143414544e58a12 0x13ae287828a89cf 0xb8a145c5110515) (w 0x149c1e542e38a2a 0x143629483ca8a13 0x13f21e5c5250795 0x14c425b44fd8a62))) (q (q (w 0xf2e29883ca896f 0x12e2258c5330961 0x14cc27244b98a66 0x136629784d889cb) (w 0x13da26fc52f09bd 0x14bc28044f78a5e 0x142629785088a03 0x1227cc52d09f1)) (q (w 0x14b40c640058a5a 0x139e29684e6831b 0x13ea263c523098d 0x148c28144fb8a46) (w 0x143e29185208a07 0x13aa128c52304a1 0x13cc27144eb8a46 0x130e27984c289c7))))) (q (q (q (q (w 0x122225ec4090979 0xc1c1ad84510c1a 0xba400644f38616 0x145620e849e8a23) (w 0x1486225846d07ee 0x1842291c0270415 0x193a292c2e105be 0xe3c2f04527818e)) (q (w 0xb34167828a8a53 0xe9417586268a5b 0x384047452f88f2 0x4040f5808f85da) (w 0x14ac20945318156 0x79c10b441389d6 0xeca295c0c703cf 0x85a299c35d071e))) (q (q (w 0x11ec24b45e1887e 0x91c0c684f08c1b 0x13c60608304848f 0xb3c1db4611870e) (w 0x149e06585268c4f 0x121a32cc3a70641 0x38c006447388e6 0x6cc24f40e181c2)) (q (w 0x18f60d8863d0ccf 0x11ca334c1b10435 0x11dc25044738476 0x19b617283088cd7) (w 0x19be17280c10611 0x19c6139838b0641 0x127a339c3930941 0x11c4243467588ee)))) (q (q (q (w 0x7340e884ec88e3 0x314139832083a3 0xe4c1c784ea8cef 0xe4c1c7850a8cf3) (w 0xb9419683048cf7 0xca422883f28cfb 0xfb40e2816a8cff 0x148c106416b87e6)) (q (w 0x1a061a6847c8a47 0x452341c2ed0019 0xd413b406780ce 0x1a160ae821484ef) (w 0x944293815f0431 0x119a293c4ed0cca 0x119a343c45b066a 0xde41854467894a))) (q (q (w 0x1a2e01d82848d13 0x3f201cc0390c25 0xb0c142461380ae 0x116c17683250646) (w 0x4cc06d80fa8d1b 0xdc07e468f80a2 0x37407c403781f2 0x1a4e15d82788d23)) (q (w 0x126434ac3d30611 0x113e106844f08aa 0x1a5e1f6804707dd 0x1a66058805701e9) (w 0x1a6e20183cd07a9 0x116420183cd0d2d 0x1a7e04e82f68d3b 0x173a350c4210939)))))) (q (q (q (q (q (w 0xde424d46a38656 0xd0c1a482f68d4b 0x1aa61e684568d4f 0x1aae18180290609) (w 0xf022ddc3390b75 0x52c10946ad826e 0xc92358c21d0d5f 0x9bc34446b388ba)) (q (w 0x148e11085228d6b 0xc9235bc40908d5 0xc8a35cc3230586 0x3d235dc45b065a) (w 0x118a35ec13300ba 0xcdc31a46bf88b2 0xc1415483068d83 0x1b0e0ea82608553))) (q (q (w 0xc2a362c4030d7d 0x10419146c786ee 0x9f419046c9863e 0x1b22366c0e30d97) (w 0x1b3e22d82e5065a 0x10aa368c46f0b49 0xfcc1f68169058e 0x11bc28a869c8da7)) (q (w 0x1b5e07183288dab 0xfc19886d30641 0x1b6622d828107e6 0x118a36dc1310785) (w 0x16c43448447079e 0x56c30345b18d82 0x1b061c885968c0f 0x7dc09e809109e5)))) (q (q (q (w 0x9f419444f383ea 0x1b7e05a85d28dbb 0x125a370c2e5065e 0xd3c18246e3889a) (w 0x1134364434f86aa 0x36c07a43558886 0x1b9e17483048dcb 0x1b2e1cf80df0d95)) (q (w 0xf62374c1ad0835 0xdec18246eb879a 0x191e12186468ddb 0x16ca377c1310781) (w 0x6ac20d46f1819e 0xd661b783588de7 0x1aa21b7c2eb0d91 0x101c23446f588b2))) (q (q (w 0x1be60eb84328def 0x9c424880290425 0x12d41ec83d70c52 0x128a37dc21f0296) (w 0xcbc2e746fd8716 0xe9419145cf8176 0xbac19146ff85d6 0x1c0e09d80f88e03)) (q (w 0x83a382c3790605 0x54a383c14b014e 0x94c10841a5834a 0xc0618083d88e13) (w 0x1a0a2d4c5a90431 0x117419083230502 0x1c2e058800c8d07 0x6fc215470d814a))))) (q (q (q (q (w 0x52c0f4820a8e1f 0x1c4e19b84628e23 0x54a38ac0cf0b31 0x27c12c402b8056) (w 0x33c2f44717812e 0x8be11781928bd3 0xc52179c2f30cc1 0x1c660698219006a)) (q (w 0x3f238dc3910b31 0xd6c2f9471d825a 0x17062e083128be7 0x8d238fc455041d) (w 0x10242344721829e 0x1c9615582708e47 0xe4424e47278042 0xb14141472988de))) (q (q (w 0x189e1b086268e57 0x13602684c30a59 0x68602e81db0341 0x124a261c2bf0791) (w 0xcac31a472d8712 0xac4374472f85ca 0x1aee17286ba8563 0x1c1a34bc4590d2d)) (q (w 0x2c34646e9843a 0x1c1e09286c28d1b 0x1bea290c4430a41 0x11141fa46fb8812) (w 0x7ac37443f187e2 0xd741b0828a87eb 0x165422686948dd3 0x94c1c384970936)))) (q (q (q (w 0xdd42e846958182 0x8ac10a437588f2 0x10f621e83e48457 0x33c07641b38366) (w 0xd9c32b82f48ba3 0xc6c26280a08caf 0x5160ca81448143 0x32309c0b70c25)) (q (w 0x130c1e1473181ae 0x1cce1c084988987 0xb8a350c4390d41 0x6a411742e38692) (w 0x170c0888113038e 0xc406a411d823a 0x12720d4c217042a 0x127a0e3c475072a))) (q (q (w 0x141413c422f8b4e 0x14160f1859e893b 0xb5c2d3c2d50525 0x1534197858085af) (w 0xcb419d85468b03 0xcd42a245818b02 0x13840b045c38ae6 0x944276473584a2)) (q (w 0x117c2c085c28e6f 0x50c12884da8b87 0x1cee1cb84a28e73 0xeca39ec33108cd) (w 0x128a1c6c38d06ba 0x7c0c0473f8722 0x6ac08a4181830e 0xa1419041ad835a)))))))) (q (q (q (q (q (q (q (w 0x5c39c42858d06 0x183a39cc1f503ee 0xd7c2668655036e 0x8f6122823d06ce) (w 0x11740b3828107e5 0x1d0604180a0848b 0xf0615782a70781 0x1d0e1f7804307d9)) (q (w 0x1d16285850104f1 0x1b5a284c5090a15 0xa0c1fb46d78502 0x7840ad82148e8f) (w 0x104620884cc8e93 0x12723a5c27307e1 0xac1ea449d84b2 0x2c407a402b87ae))) (q (q (w 0x10401e83568e9b 0x17a61c885e886af 0x12be06785e1095d 0x86a2f0c3310505) (w 0x90412e474f861e 0x8e411f84ee8ea3 0x1d5609382608ea7 0x1af605280d70d79)) (q (w 0x86a3abc12304c1 0x1a2c07b475982b6 0x1d3c302468b864a 0x17ea3a7c15b07ce) (w 0x4f40fa475b86c6 0x1d7e0f982628ebb 0x188a3b0c3910941 0x75c12e47638482)))) (q (q (q (w 0xad435083108ecb 0x10b62168654856b 0x1a8615b84210865 0x1d9e33281590c9d) (w 0x9722d4c15b0b51 0x9942eb476983a6 0x139c28c83688ed7 0x13723b6c29d09cf)) (q (w 0xa6421a476f8972 0x1dbe3b781608ee3 0x157e20f855f0b49 0x9c232bc2dd0cad) (w 0x11dc2d247738012 0x1dd615d828a88ef 0x86a3bbc0bf02e9 0x5040fa477982aa))) (q (q (w 0x137425c84b1047e 0x16c3a6414182c2 0x183c0b881f48e9b 0x132a0b8c1e104ba) (w 0x9c2002c1a9000a 0x3142d944cb8042 0x1b0e09486c28ef7 0x17123bec09f0c9d)) (q (w 0x4942ed477f827a 0xc4401987408f03 0x1d623c1c2dd0b32 0xd1c2204759819e) (w 0xc4415d85bc8f0b 0xa241b44787872e 0x11c61af84708f13 0x141a3c5c37f0229))))) (q (q (q (q (w 0xc5407682b90092 0xbe4353829d019e 0x1e3638a82dd05ee 0x1d3c10d81590939) (w 0x33c38a83150572 0xb743c6809b012a 0x5e40a2817a8e2b 0x5e600a84ac828b)) (q (w 0x5ee11783e10435 0xa2a38ac7150aa1 0xe541cb846f0cae 0x128c1a387748f1b) (w 0xf7c22044a18942 0xa241a381c704f2 0x13dc27e851706d2 0x12b4134808509ea))) (q (q (w 0x16641888033053a 0x1a4c251408585ba 0x19ac0e885030e9e 0x21400a801b02fa) (w 0x166416e83110066 0x186c25640858b2e 0xbe20bcc17902b6 0x21616e82f7010a)) (q (w 0x1cea144c2590941 0x3440bc87450576 0xc4414e835d0066 0xbe4042859905ba) (w 0x5f2042c2dd05ee 0x75c0bcc011002e 0x21604287150f06 0xd1e03580510089)))) (q (q (q (w 0xa2400d860303f1 0x972144c2f9053a 0x94433281d1047e 0x34425643df8c9e) (w 0x166418880330943 0xb7417b82f9053a 0x13dc001828889ef 0xb74188803305ee)) (q (w 0x55c1ef42898b32 0xc44019866b0c1e 0x25c04f859905ba 0x2160428289010a) (w 0x1121efc4230945 0x13e413444f780d6 0xda614e83690a32 0x141c27a82750795))) (q (q (w 0xda4240844104d2 0xd7c2854275853a 0xe042b5435f86ce 0xa1e14387888797) (w 0x5de0bb81570cc9 0xbdc17c829d0959 0x27c09f85c48903 0x8e40e88176895b)) (q (w 0x5de0f081f5047e 0x97c09581d504b9 0x13e626a824103ab 0x10d20eac1f303a9) (w 0xa8c3b841f3853e 0x8c0d242a389ce 0x1a841a182a28047 0x14b40f9828a834b)))))) (q (q (q (q (q (w 0x1a9c1c8836883e7 0xb7425682f705f2 0x9440ea81768547 0x25c18d84d30c9e) (w 0xb740f087190546 0xe4438a8085095a 0x1a841454177810a 0x7442388489053e)) (q (w 0xc520e8c24108e6 0xd8c1b382750942 0xbdc17c86a703ee 0xb740f08719095a) (w 0x193c1b184f883ab 0x78438c81d5012e 0xbd213ac4ad05ba 0x1c5c128827503a2))) (q (q (w 0x21438a81d5012e 0x78438c84ad02ee 0x13ec26d417785ba 0xb4018814504d2) (w 0x141c00082b9062a 0x3440f340018002 0x540eb817c828b 0x414582590036)) (q (w 0xa743538145072e 0x616e82f705f2 0x2860eb81790141 0x10d20a9c41702a5) (w 0x56405041d183ae 0x34c05041d58436 0x5dc000814503aa 0x60b78715010a)))) (q (q (q (w 0x1c5c042c1e10e31 0x24412986ae8143 0x28616e80a082ef 0x1baa0eac05d0a6d) (w 0x65412e41e7880a 0x13b20cac1f50e72 0x79a13ac239047e 0x1b403c429d8296)) (q (w 0x1940818192853f 0x19612681150226 0x472151c01b0901 0xa8c0fc411d8202) (w 0x8e427642a385f2 0x1dc09543438e72 0x4ae0e7826080ef 0x6bc12686090325))) (q (q (w 0xda6044800c86cf 0x47221ac0550dc9 0x6dc0b0411d81ae 0xbd40e981a488e3) (w 0x12c425c878d04ce 0x58426e84e309ca 0xf840db81e5006a 0xc5411782170436)) (q (w 0xe5c1ca839105ba 0x15420d2c001028a 0x140c13c42678002 0xf840db816109c2) (w 0x425186050576 0x166416e83110066 0x25404d82588067 0x9e6124821084b3))))) (q (q (q (q (w 0xaee0d280cf0a85 0x32239c423093d 0x10d410e80f500b6 0x1ac411b825f0246) (w 0x99c062821d07ea 0xaec05982bb034a 0x99e0a586ea834b 0x6962ae81a50065)) (q (w 0x121424f842f04b9 0x10be23782410577 0xe441cb83950ed9 0x12062118430886b) (w 0x25c04f864f06bd 0x321afc2f905ea 0x6640a1448580aa 0x85a244c1f903ee))) (q (q (w 0x1dc13044a1861e 0xd0a03bc63d036a 0x1de03b8195047e 0xa9426a84c1009e) (w 0x193c18d82510532 0xbe41af809f09ce 0x8f4179419583c2 0xe5c1ca8195086a)) (q (w 0x214250831501a2 0xb740d2800103c2 0x183c23884a2832b 0x12843168194847b) (w 0xcc1d581a503c2 0x6541c8856a832b 0x78403b41958066 0xa2c02782a1052e)))) (q (q (q (w 0x41c88395072e 0x94405082f50d3e 0xc6c260864f09aa 0xbdc04b8085013e) (w 0xcc0d282dd032a 0xce28e83ee8003 0xe442f2404f87e6 0x286203864a80ef)) (q (w 0x17b20cac1470469 0x105c0c941a584a6 0x6f60de811e8517 0x1c4431882350325) (w 0x6140c481bb0c2e 0xa6602d8484846b 0xf5a150c5fd07ad 0xcf423342a58e4a))) (q (q (w 0x127c20e83ee85e7 0x8d60a5823485eb 0xd0e1fa82998532 0x1bda1afc0350939) (w 0x1c9c1eb439788b2 0x10241e68267097a 0xa439242678296 0x83c014c3d907ae)) (q (w 0x104221ac4450892 0xcf435b4411881e 0x33c38d4445894a 0x49609280ee88cf) (w 0x1b6a238c2710c29 0x10d42ee44858702 0x10d610f84090296 0xfc2240c1cf0901))))))) (q (q (q (q (q (q (w 0x88c2fa43f1883a 0x1306368856c8943 0x166410c82b906bd 0x1d3218ac2dd062a) (w 0x6ec0b6435f825a 0x6ee17786f482db 0x134e34e841d0e7d 0x3d226ac4210999)) (q (w 0x88c05041d583aa 0x78409e817e89c3 0xfc613983f089cf 0x135a27cc1290bb5) (w 0x50c1ae80ff021a 0x344043823f0472 0x7dc0fc82f70006 0x13f616e81e10546))) (q (q (w 0x7760ee81db0325 0x189425183e10479 0x12942b5423d8c1e 0x141e1c584848a07) (w 0x34c0f082dd0545 0x13f2285c71b01a2 0x88c2a1451782de 0x176e23285848a33)) (q (w 0x10a416382c90465 0x72c08c84d08bdb 0x17b421581c50392 0x180e395816a8bfb) (w 0x86432f817301d9 0x3b604e80cf03c2 0x3fe27a810d01fd 0xf62086c0d30625)))) (q (q (q (w 0xfca0a9c3d502a6 0x10042a84173807e 0xc4e3a4856c8433 0x9d227ac15507e1) (w 0x108c26a460984a2 0xa2e23d828a89ab 0x34404380ff04d1 0x8e415182f90006)) (q (w 0xecc1b0838d03c2 0x1cb2043c26305ba 0x112c01540ff882a 0x141c14442a38926) (w 0x142c07685b90ad6 0xf7c13a40ed8aa2 0x27c16e810d04a2 0x75c12e8391012e))) (q (q (w 0x1bf41e142898aa2 0xf2c2b6813b083e 0x16e4362856b0a86 0x3b6076809d0512) (w 0x15b4144c5fd0d39 0x21c3a480c50246 0x15440eb871b021a 0x129416e830d0722)) (q (w 0xa22043c4a50ad6 0x1d24062856d025a 0x129418685430e36 0x21e0438551013a) (w 0x15aa086c1570c1d 0x157407684a5010e 0x3b60038602810f 0x93424b828b0935))))) (q (q (q (q (w 0x54e13881528517 0x1d242c2438d8012 0x142e16586f88a0f 0x9d20e0c1c10465) (w 0xe0414545fd839e 0x1896028800c8c37 0x1cc03881cb0e8d 0x18b622d873c80e7)) (q (w 0x19fa319c3fb0c65 0x88c0ea464b88ba 0x1ce0e1807283ab 0xad20d9c15d0365) (w 0x94c2e541c3856e 0x84c1c3844e856b 0x11aa15bc2530182 0xcdc2238303079e))) (q (q (w 0x125422183790926 0x29408e444f894a 0xf1415385a6823b 0x1c1c2cc85370716) (w 0x94c1ba81310936 0x1c6c2b584a50796 0x88423242a7819e 0x4d428583c68797)) (q (w 0x17942dc856b0716 0x15b41fe841f00ee 0x21c15385430796 0x3141868288878f) (w 0x13e429b81330e36 0x15b2144c4a50ad6 0x12942b5828900ee 0x21c1538543078e)))) (q (q (q (w 0xfe400040778aa2 0xa26378855c810f 0xa9e38d80d30a2d 0x16e428c850308d5) (w 0x1dc1448087054e 0x129421a42a78aba 0xbc4067871b0ad6 0x21c1a18542878f)) (q (w 0x1dc15383c7043e 0x107c24e40878ade 0x18a426542a78842 0xf340a5829d046a) (w 0x4fe09f81f8846b 0x3da025c04b0249 0x6f4119412580ae 0x4c41d183c4837b))) (q (q (w 0x1de03b856e8467 0x150c043809d0ab9 0x4b406281d48747 0x2442b5871b09f2) (w 0x11141d18077010e 0x75603b83a30446 0x75410f8177010d 0x183a03bc56f00ee)) (q (w 0x13d425140878e6a 0x5de1c885ff0c0a 0x75603b82190001 0x64a1b3c13106cd) (w 0x125a1d1c6170c1a 0x21427e43c78896 0xfec2b643cb85ba 0x7543bf81e6886b)))))) (q (q (q (q (q (w 0x1ce20f3c5d704ca 0x8f20c5c18b0472 0x27c25884dd0722 0xb7404283cb012e) (w 0x7540b7855d0ad6 0xe041b38086847b 0x8f40b782dd010a 0x7541e6819507ba)) (q (w 0x25c048800107f2 0x10d42ae81e7013e 0xa72042c0770002 0x21e0ea80850ed6) (w 0x26c18a81df0e11 0x52c1ee8095019e 0x21c0ea80850122 0x87414c40878a86))) (q (q (w 0x41fc808707ea 0x421a808503aa 0x324075407780ee 0x21e2fe8260810b) (w 0x174a04ac4a50e25 0xc2a064c0ad05d2 0x9e13785ad004e 0x97a0e6c1cd04c1)) (q (w 0x2fc08a41d5810e 0x1bc08f41e780c6 0xf340a685ac847b 0xc5602984f68533) (w 0x12ba1b3c1e303ed 0x33c117841d0e96 0x1ea1e5c0cf0ef2 0xcdc362407b815a)))) (q (q (q (w 0x1116236876087eb 0x150a249c23f0cc1 0x12941fa42898512 0x112c23682f487eb) (w 0xb1414942f58886 0x197413583f307de 0x113423d84790612 0x112e20283cd0886)) (q (w 0x5f2236c26b0525 0x73c39a44958ebe 0x97430780d303ae 0x1314051449d8b66) (w 0x4bc032431b8636 0xc6e041831a898b 0x14d2265c0b50511 0x11227ac1d703b2))) (q (q (w 0x11613f83f70592 0x11b205cc0b90d69 0x340b38055008a 0x1144223868904de) (w 0xce431a82e705d2 0x11611384cb0512 0xce402280b50e05 0x2e400640458512)) (q (w 0x11419c80d701b6 0x5c24e40458512 0x3440f0866103ea 0xf3c18440b98b66) (w 0x125c24d844d05ea 0x2d41c380b9046e 0xf7430784ab02aa 0x11614480450ac2))))) (q (q (q (q (w 0x1344028803f01ed 0xa4c0d6827f00d2 0x941568591001a 0x324185834f089a) (w 0xe1c08981150dbe 0xfe19d8237016a 0x972034c223072d 0x1a42ab81d7007e)) (q (w 0x155c0eb87570676 0x11419d83f500d2 0x1dc2b3403f8512 0x12943624045807e) (w 0x9fc1fb40b9867a 0x1c12068c42902d2 0x110c04a42c9889a 0xcdc1bc85b0812b))) (q (q (w 0x125c1e782c88613 0x125c04a83790d4a 0x15b204ac33706f2 0x1d942a842c987fa) (w 0x111424b43cf846e 0xa8a1e7c3cf070e 0xf74319840d0816 0x95401f858508be)) (q (w 0xf3c2ab81d70d2a 0xa8e01f858484ab 0xa8a12ac38704a9 0x155c0eb840d0c66) (w 0x126c2b083cf03e2 0x9541e783870d2a 0x14602880f484ab 0xeac12a845f0955)))) (q (q (q (w 0x2d40d0806484ab 0x12ac24d40658a6e 0x14dc09c80648343 0xecc165835b05a2) (w 0xc52151c255076a 0x47400680db02c6 0x1e415f82bd00c6 0x131403681db00c2)) (q (w 0x2d4032853700ba 0xa8c09183870252 0x187a030c2550756 0xe440304065818a) (w 0x152c202817680c3 0x166c251831107c2 0x18412a83910c0a 0x1d40be40618bd2))) (q (q (w 0x6740cd82d304c6 0x70c27284130a26 0x71c31986f90536 0x11fc2a8841f03ae) (w 0x1b62b6821900c2 0x1d621b830f07c5 0x476067817b095d 0x107c2d280750bc9)) (q (w 0x1842b540758b66 0x16ec10e871e82ef 0x1dc2ae85c90296 0x5dc1bc843500ea) (w 0x62a036c54300da 0x474036407583c6 0x18401f406d8ada 0xf4c108403f80da))))))))) (q (q (q (q (q (q (q (q (w 0xada08ec49900c3 0x185a0bdc45f0452 0x11b408e800d01a2 0x115417482e704de) (w 0x16ec3448447089a 0xde41e683390176 0x5dc01f806d02f6 0x3460df81828177)) (q (w 0x19740c980390b46 0x476129811c82f7 0x7ac0f4817b0019 0x112c08e417b8892) (w 0xa740bd817706f2 0xa640ca803f0296 0x1b41e680bb080a 0xfb201fc03f0182))) (q (q (w 0x11b4181406d8806 0x4761a982f68177 0xfb20abc1570ecd 0x61a0bbc3ef0c5e) (w 0xfda02fc18100be 0x37407d417b88a2 0x6061d0848482fb 0x61e1c984210945)) (q (w 0x62e2de83f10621 0x46077801101d5 0x5341ec80210305 0x11641e6806c8337) (w 0x11b41bb830280db 0xb400a8524837f 0x3ac07882fb05ee 0x71e06086a28387)))) (q (q (q (w 0x1cda0f1c66904c1 0x4407781e5005e 0x14ac0f182170436 0x112422a831e8023) (w 0x3be20183d8805f 0x78e34b841d0e51 0x15d20d3c021034d 0x120a0f2c077007e)) (q (w 0xcc268425586ca 0x1952019c4590806 0xe0c1cc4263883a 0xafe20a83da8547) (w 0x12134c4fb04d1 0x160f08097013e 0xbda04fc0970ef9 0x25e04b82d185c2))) (q (q (w 0x9de1f2827707c5 0x71a169c37b0615 0x11bc15d41c786f6 0x177a17bc2370577) (w 0xc0a187c33301ba 0x714215431186f6 0xc420e2c3f307da 0xce41694311866e)) (q (w 0xd4e1cd86c885a7 0xe0e35084210b79 0x1d4202bc0570c49 0xe9c23643cf83ae) (w 0xd2c161846c87b7 0x11741728683064a 0xfb4163831e8587 0xb1c19043e588ba))))) (q (q (q (q (w 0x5cc0b543f1858a 0x117413d84e882e7 0x444118811487e7 0x8c61cd87008223) (w 0x95a077c3cd01dd 0xe94236439b866a 0xfd61b98304874b 0xc12169c0b505a5)) (q (w 0xa12205c2e9015e 0x8428844138742 0xb4c01b80fd060a 0x111609d82d386f6) (w 0xc12192c0d90649 0x112e178835b0b92 0x32241c26b0d8d 0x1a2242c0df01b2))) (q (q (w 0x384341449d866a 0x132e19886c481c3 0xf5c1ec82ab034d 0xe9c1d241a7829a) (w 0x13a628e8176874b 0x115a0dfc1bf0525 0x224045832306a2 0xb0c04684568113)) (q (w 0x2241828307069a 0x2261e6845d05ca 0xd4c18286ab06d1 0xfcc0df836b0462) (w 0x222045c45d05ca 0xcac04540098012 0xcb4172831e8117 0x1014122408d88b6)))) (q (q (q (w 0xa0435941bf879a 0xb0e22e8322848b 0x1aea183c0bf0b55 0x982191c6cf06d2) (w 0x49c0088643032e 0xd46137866c869b 0x19f2008c1970021 0xb9419686ab0646)) (q (w 0xd4e07186dc8647 0x10aa1b4c41f0879 0x10140ca443d8392 0xab41384195879a) (w 0x2cc2a14025804a 0x88c2a742ad8aba 0x4c2e244578ab6 0x842090c1210132))) (q (q (w 0x53e0a783d70356 0x18ea0d5c4b30c01 0x9b415f44b385d6 0x3215fc1510526) (w 0x151a055c0ab017a 0x155205ec54500ee 0xf5227bc55300ee 0x8642b743d588da)) (q (w 0x14740c8847c8433 0x14606d805089f7 0xe6a06dc4050531 0x1294184429988b6) (w 0x25625280948613 0xf92192c2ed0649 0xf34019439b84f6 0xf9635c868a8067)))))) (q (q (q (q (q (w 0x8c08881a30229 0xac40d681108047 0x52c05582788347 0x8640ef81e10aba) (w 0x59410a81ad88be 0x10d422f821902aa 0x142422042798002 0xa740a582a089fb)) (q (w 0x7840d6855d031e 0x9e40c5839509fa 0xf741e6821907f2 0x11bc32b845f086a) (w 0x403b85710f0e 0x52c15241ad85ba 0x13f213cc3cd053a 0xe5413c855d03c2))) (q (q (w 0x6b400381670316 0xf7423786570f0e 0xbc410c84350ae2 0xfe416e845f00ee) (w 0x37c00640018002 0x6b625384c28317 0xe5a056c0ad0dcd 0xec2094219843e)) (q (w 0xccc09a801d01f6 0x15da00ec0dd061e 0xa8a01dc077007e 0xabc34d42a18d4e) (w 0xff40ad8368854b 0xe560b985ec85bb 0x462082c10506b1 0x1cc0e482830082)))) (q (q (q (w 0x11c2039c51d058a 0x7140b5828d000e 0xa0c0b54119879a 0x33c1c885a882d7) (w 0x940a3811086b3 0xf340d1869b07ae 0xb9c1b585ba8223 0x14609980508347)) (q (w 0x1cd2209c1210c11 0xca227ec0cb03ae 0x3c006828102f6 0x5541c5841d09fa) (w 0x14c4115866b0cea 0x11740cb852b048e 0x104c2b280c50b1a 0x190c2c1834d0196))) (q (q (w 0x49c130863d0a56 0x17ac149417b8bd2 0xd6c24b84790a42 0xa5429684ab076e) (w 0x58426e84e309ca 0x8b4115867302aa 0x117c1d5817b048e 0x65c29485e9046e)) (q (w 0x18f41a680cb0826 0x49c321852b04c2 0x104412a44e387ba 0x11bc11d8673099a) (w 0x14a431e84e304ab 0x190c0938261032e 0x14a431e825489c7 0xc5429e4255832e))))) (q (q (q (q (w 0xa5414981d904fa 0x3c26e800d09ca 0x19cc0aa873502c2 0x91c297822d0456) (w 0x1564298825502f6 0x14a42f4857f0ac6 0x32c20980c5032e 0x14ac130863d069a)) (q (w 0x5ee27181270c86 0x85a0ecc3870cdd 0x17cc08842038406 0x3840a6802907ae) (w 0xcc4204847f0262 0x2c4092422d879a 0x6760ce825c824b 0xffc1f386770435))) (q (q (w 0xdec356415b82b6 0x9f615c83e284ab 0x84a18ac0c70a4d 0x28a180c6310602) (w 0x50c26d84c7028a 0xdcc12740a3802e 0xd3611186bc849f 0x4121b9c0df0489)) (q (w 0x6cc0dc4105873a 0x6ce0da842702ba 0x6d62bf80010aed 0x15f201dc03b0afd) (w 0x9ac20d41b983ca 0x100c1e680ef07ae 0x824102811483cb 0x106c15782ab01de)))) (q (q (q (w 0x63c01542af8562 0x544015439d8856 0x185420d827107ae 0x63c0b48283051a) (w 0xf340bb83ef07da 0x106020811e851b 0x147421e85e10396 0x100c13c411f858a)) (q (w 0x100c1e681e287cf 0xffe11c850483c7 0x9c310826f0549 0xa4a013c403079a) (w 0x12942be426d84da 0x1dc2be42a58512 0x79c03d800c8827 0x131e33c81d483cf))) (q (q (w 0xfcc190845102e5 0x9121cfc27b073e 0x90c277424581c6 0x136e1c3867c8487) (w 0x15a2124c2490229 0x175435544dd8512 0x139625286be89c7 0x12f2277c4a90d89)) (q (w 0x9e414e86fb0042 0x100c1e684590bba 0x7ac057821084f3 0x114401c800c815f) (w 0x3dc09286248073 0xb941968302824b 0x114639880f88607 0x101c1e681a707cd))))))) (q (q (q (q (q (q (w 0x28e0e980a2834f 0x1bca1f3c14b0601 0xf9c13583d70922 0x101c1e6829d0296) (w 0xa242a283970142 0x151420384b50a8e 0x32405f800c8143 0xb94122829d89b6)) (q (w 0x151414485c30a8e 0x151c2548640848b 0x88c12283ab0a8a 0x115c0f1821f080e) (w 0x88c10f816f048a 0x97405181f4848b 0x1574120866103c2 0xaa41b582928147))) (q (q (w 0x151c17283f30cfa 0x90433080910146 0xcdc38984a50ae2 0x15142ae82450a92) (w 0x5bc22c8223043e 0xcf42f380a3880e 0x28c050847f0952 0x282122c0a308ca)) (q (w 0x28c203845903fa 0x15d426985c28143 0x15142bd82f300d2 0x28c22c82450142) (w 0x12a427085488143 0x4c408840a388fe 0xbc420385f906b6 0x1574048824108fe)))) (q (q (q (w 0x157412086610142 0x28417882670146 0x12842be40a388fe 0x28c2b88077017a) (w 0x1b04051c0a105e2 0x1a6034845f0bb2 0x7e4002c0310009 0x7f60f085b30c1e)) (q (w 0x3d408780630b69 0x4f40fe410f8272 0x1dc02e8185027b 0x45c0ee8078848b) (w 0x18c1af810f0206 0x59c126800d0162 0x4e41a6824502ca 0x157427c853b00ba))) (q (q (w 0x1dc11184070686 0x28403485710146 0x18e11f84d480bb 0xbc405e81e30a9d) (w 0x1742a380a30142 0x284178827880bb 0x14bc149406980ba 0xa4c3ae862880f3)) (q (w 0x8dc12684290a5e 0xbd424c40a3879a 0x10ac0b28079082a 0x134203cc1e10146) (w 0x1a7403c827b0c72 0x28420383630a9e 0xd6c034855d00ba 0x444091825e80f3))))) (q (q (q (q (w 0x244203833109ca 0xd6c05082f10cc2 0x15c42ae824100ba 0x101c02e833109ca) (w 0x1e603480790a92 0x1e403485fb0ab9 0x85c002821480f3 0x7b437a400583c2)) (q (w 0x4f431440a388f6 0x1a42ae830d080e 0x153c02e83cd0142 0x4f4050410380f2) (w 0x43e02e855d061a 0x19740c980d107dd 0x64431c804e81a3 0x1dcc006802101a2))) (q (q (w 0x654081810f01de 0x101c22c83cd037e 0x1574050805d05e2 0x1a603c854f00d2) (w 0x183c06281550c95 0x127403440798b66 0x104c2ba405d80ba 0x1b4c16a825480d3)) (q (w 0x11b40a7827f0b3a 0xc2c0d5834f08aa 0x2b40898305022a 0x8dc091837b0182) (w 0x179c112825d04c2 0xcdc0eb83cd0806 0x28602e854108b2 0x544104878b08e1)))) (q (q (q (w 0xf3434d83d7004a 0x63c27440d18806 0x116408c80d1055e 0x174068c403079a) (w 0xee402041038bce 0x180c28e81c90396 0x464068828d08ca 0x116409881030662)) (q (w 0xf342a480a100ba 0x9042ae82370806 0x1d942a040418a9e 0x132a020c04100ba) (w 0x10405080bd094a 0x10ac0bb40418a92 0x8842ed40a1831e 0x1041ee82410aba))) (q (q (w 0x155c3b2847f0952 0xe407b40d180ba 0xe1c03d86df001e 0x183c0ab80c5016a) (w 0x157411c823f0b66 0x5142ba833b04ae 0x4b411b845900ee 0x148a01cc5570806)) (q (w 0x16cc10b855d03be 0xa4a081c0c5090a 0xac1c584150e02 0x9ec20e818f0946) (w 0xf3426883ef009e 0x95c2ae860f02aa 0x15f419a81030806 0x1d9422c82370072)))))) (q (q (q (q (q (w 0x17406885710aae 0x62c341402b8082 0x1042fa802a8073 0xf5c09d802281a3) (w 0x10341ad83cd0806 0x904237861d090e 0x2442b882210aba 0x8842ae82410cc2)) (q (w 0xac05c857101a2 0x32011c05d0082 0x19f435580a906e6 0x364341402b85ca) (w 0x37432c40398072 0x9ec1d3808c8083 0x2a617383f4811b 0x114205cc3eb01dd))) (q (q (w 0x346099868f0c26 0x982081c6d50045 0x17b4091813309ea 0x11641e681730a86) (w 0x1a7402e8403058a 0x1b0c29c410f8046 0x116412b839c8223 0x712089c403079a)) (q (w 0xea40b5843d06ae 0x150c02e83ab08b2 0x1a7420183cd021e 0x105408941158046) (w 0x1a741d5805d0952 0x150c19a86c50046 0x43e08781150526 0xb9c0c881ef0de9)))) (q (q (q (w 0xa4423c81530856 0x45620183cd051e 0x95c08a873f0b05 0x1a7420e85430206) (w 0x5ac003800b0046 0x43c14883cd0806 0x1ca08ac45900ba 0x7140eb82610246)) (q (w 0x45419d857109ee 0x40c02e83ab08b2 0xf3408782910a86 0x1ce011869d0806) (w 0x644015838d03dd 0x44c259842b091e 0x43c147829108b2 0x174011869d079a))) (q (q (w 0xcd436284030532 0x1b14254854300e6 0xeac2a18073066a 0x30c0ba40238046) (w 0x12a2015c40b001a 0x82437a83d70916 0x11a435f83050402 0x18202ec3cd08b2)) (q (w 0x3ba030c45505fe 0x1262039c30b0412 0x64c254824b00c2 0x115403982ff029e) (w 0x13440b4805d089a 0x100c23486bf079a 0x1ca061c02b08b2 0x9fc17385e708da))))) (q (q (q (q (w 0x172015c02b0186 0x792015c02b0806 0xb9c0c783050412 0x9fc021846d0066) (w 0x1cc20583cd0356 0xce20184e50bce 0x1b436982c10ddd 0x100c0d58033038a)) (q (w 0xac2058459079a 0x644340402b8aba 0x180c0f581770dea 0x100c1e68459001a) (w 0x1d0c13f83948067 0xbf423683f30066 0xf3420180270c2a 0xdac10c84590776))) (q (q (w 0x9e362837906ee 0xac013838709dd 0x3b423840278aba 0x159a015c3cd051a) (w 0x13bc034856908ce 0xa32019c0270046 0x15c423784590a2a 0xcc2728219004e)) (q (w 0x3ba019c4030aba 0x5da021c15104da 0xbb437a85f709f6 0x10c006828503d6) (w 0x116410c839f0462 0x5da02ec3cd0db2 0x1bd427d847d0322 0x3423881eb051e)))) (q (q (q (w 0x1a622c8119079a 0xf5c14780a10835 0xc7403481510086 0x4641cf86d900ba) (w 0x86422c83cd0952 0x157420180270d7e 0x19342b540278066 0xa8a019c0230aa2)) (q (w 0x1294019404388ea 0x86420186bf004e 0x40404740278aba 0x100c1e680b880bb) (w 0x1bd427d811880d3 0xa3c177806903fe 0x87c301800b0056 0xae22c8403079a))) (q (q (w 0x10541be82050935 0x11e414940738c52 0x23e1d184970852 0x23c1b6848d0375) (w 0x3bc34d81ff040a 0xac390807304e2 0xf34301800b000e 0x1e10f840308b2)) (q (w 0xa342b380770ad1 0x116410f8461000e 0x39419f84030aba 0xa32003c0270046) (w 0xee40d38119023e 0x1c23284a5077e 0x8c0728459067e 0x1e20180270aba)))))))) (q (q (q (q (q (q (q (w 0x9c00383310ad5 0xae19b856a800f 0x1b54003c007004e 0x23e210841080e7) (w 0x159c050c32d0ad1 0x1c32980228173 0x87c05082348187 0x157401380c3080e)) (q (w 0x15c400380230bd2 0xbd424b400780e6 0x11c25f82930712 0x14bc11b80a100f2) (w 0xcc42b581e10b3e 0x1c0f882890172 0x17a013c02301ca 0x1c3c21e81cb0c16))) (q (q (w 0xcc1e6869d009e 0x11c25f828108c2 0x3142018079004e 0x28422c81270b26) (w 0x1c0f882890172 0xcc42b5802301ca 0x1a7416381c4804f 0x9c18c83cd0806)) (q (w 0x137422c83310ad6 0x1c0f8802301ca 0xb9c23c86a8804f 0xcc31f83d48067) (w 0xba4051403383de 0x1ce01386c480bf 0xc0c006808908d9 0xdc40df80db0113)))) (q (q (q (w 0x100c2f3839b044a 0x1cc15282e5079a 0x1c0f8802301ca 0x2c01940a1804e) (w 0x71421582830322 0x17c006400b879a 0x10a4027819302ce 0x1c0f884590016)) (q (w 0x36c0ca8403079a 0x6fc1b880888017 0x36c00582e50736 0x100c2f3869d044a) (w 0x8c07280a1079a 0x2e013800703e2 0x66c251838b01c1 0x11640e2870f008e))) (q (q (w 0x8941e682890ae6 0x3942f3800703e2 0x15d434e841d0046 0x2c013840309ca) (w 0x9ec16380788067 0x13942ba869d0066 0xa2400585730806 0x8c072800703e2)) (q (w 0x194268400b804e 0x1c0f0827b07e2 0x6bc0274033804e 0x11e1ee81550ede) (w 0x164c11c80cb0c1e 0x5bc09384930b3e 0xf3420185e7044a 0x3940f881e108b2))))) (q (q (q (q (w 0x2c003809d004e 0xcc03640278046 0x139c034829304f6 0x7c407282a50a5e) (w 0x9c01180070016 0x234271400b80e6 0x15c2013c2e5065a 0x32019c6d50016)) (q (w 0x12d40568225037e 0x16842ba832d004e 0x39412085f906b6 0x2c2b8802303e2) (w 0x32013c403000e 0x8b202fc0db015a 0xcc42f382250742 0x8c072800703e2))) (q (q (w 0xdec02f406588de 0x1b642f3822500ca 0xf3420180270662 0x8c07280330ae2) (w 0x9e005800703e2 0x1c00585a10b05 0xce01380230ae6 0x1ddc00682630e85)) (q (w 0xcdc05683cd0806 0x160c22c803306f6 0x160a019c00b004e 0xcc2be800b0daa) (w 0x16cc003400b804e 0x1e0058023019e 0x2b2005c21f0ab9 0x1294231402386f6)))) (q (q (q (w 0xce1bd84c2804f 0x106202fc3a50645 0xcbc07c406584de 0x107c1174069816a) (w 0x1ce0e3855c80db 0xc2a03cc0c10ab9 0x1572044c38504d6 0x7ac2ae408d8166)) (q (w 0x28e06082488143 0x2b621186670865 0x1572059c37b0359 0x83c2ae40b98416) (w 0x30e106855c8183 0x157206dc2110ab9 0x29c2ae40e18426 0x2de05b855c814f))) (q (q (w 0x1572076c2070ab9 0x5242ae40ef843a 0x40e0f4855c8203 0x1572087c14b0ab9) (w 0x7c4112411382a2 0x45e0f88226822b 0x157208cc2530ab9 0x67c2ae411f8c56)) (q (w 0x4f630b855c8267 0x15720a2c3e90ab9 0x114c2ae41498c62 0x546308855c8297) (w 0x15720a9c5310ab9 0x173c2ae41578b2a 0x5a61ba855c82cf 0x15720b5c6950ab9)))))) (q (q (q (q (q (w 0xadc2ae4173834a 0x5de15a855c82eb 0x1572022c1f10089 0x53c2ae418b857e) (w 0x2ae055855c829f 0x15720c8c65b0ab9 0x7642ae41958346 0x67e180855c8337)) (q (w 0x1372057c0af0ab9 0x3442ae41a383e2 0x186030855c81a3 0x15720d2c4f10ab9) (w 0x10fc0bf40a38146 0x4e00a801305f2 0x19e200ac099027d 0x167c13a85e50c4e))) (q (q (w 0x5fe0a583d8827f 0x90a0d3c3390889 0x1dc2b841ab8476 0x6b622480c080ef) (w 0x5020ddc2bd0b99 0xde40dc407580ea 0xe4420f85c08283 0xb9419586ec8373)) (q (w 0x2ee1b880ba837f 0x10c20e2c23906cd 0x120cec1d3033a 0x13fc13b4005813a) (w 0x19d424f84b9086e 0x183c01885b2838f 0xbec14b81c28393 0x72e36080768387)))) (q (q (q (w 0x3ce18f80f30651 0x1cbc0ecc4ab02d5 0xc43a041dd80f2 0x10ec21c821505f2) (w 0x1542018c22f093e 0x131c1d9410f821e 0x4fa0f1c433059e 0x4ae09381e10256)) (q (w 0x30209fc1890aa1 0x1542053c0a70142 0x7c00641898e46 0x154200fc03701fa) (w 0x364346403780aa 0x69a02ac335000e 0x10242a840d9816a 0x6160c28550834f))) (q (q (w 0x7360e6875304bd 0xc6a021c29b0085 0x16cc0e48017802e 0xd6c216863683cb) (w 0x7a609182cb078a 0x1a620f5c3a70d99 0x4bc0f341ed8272 0x23e211808e825f)) (q (w 0x4a092c1390249 0x88c2a840138136 0x15420f3c46b0137 0x76c2a841ef880a) (w 0x16e02d855083b7 0x154202cc0590aa1 0x4042a8405380a6 0x58e0b185508203))))) (q (q (q (q (w 0x15420b2c1650aa1 0x5342a84147828e 0x3be0778550829b 0x1542005c00b0aa1) (w 0x5bc11441838306 0x4560b7811483e3 0x97a08bc16f022d 0xf62008c2610022)) (q (w 0x26c234416f821e 0x13320ffc45b066a 0xd941c983ad015a 0xc0a140ad88de) (w 0x12ec25b80d509ae 0x7e413a8239047e 0x1410b815f03ee 0x15ba0a1c1e1042a))) (q (q (w 0xfc2b3415f866e 0x80611f876883f3 0x47a0ffc1a703fd 0x5342d6420584de) (w 0x157a0a6c1ef079a 0x512103c5e50ce2 0x69c0f34145816e 0x2dc08080e083cf)) (q (w 0x28408780c0816f 0x5b40c240a181de 0x1c28340c1827e 0x6c00c85c48203) (w 0x105c0a383d68033 0xdc02d800c828f 0x3bc087817282db 0x82e1a287848413)))) (q (q (q (w 0x3e407e80d702d9 0xaac37980e081af 0x43c1eb83d90052 0x2e2106c3cd03de) (w 0x4e403340b98206 0x5260a4802880cf 0x1742055c0ab0321 0x1d8a0bcc04902f2)) (q (w 0x320c8c66303ca 0x36a029c05300b2 0x7c40ba405980f2 0xaa2107c45f03cb) (w 0x846172832f0b8e 0x84e12086e10b11 0xecc1b1852f0ae1 0x85e3138293098e))) (q (q (w 0xacc0eac4eb03a9 0x159c2998627042e 0x192402683b4842f 0x3c4009802d098e) (w 0x4e2c986270a66 0x752016c295098d 0x14cc01683b5059a 0xb610b82950ace)) (q (w 0x13632780830911 0xe026800301a9 0x8dc12d86190935 0x1340028660809b) (w 0x12ac186835b0762 0xeac22f875b0ae2 0x133c12d81f2809b 0x61c0d482fb023a))))))) (q (q (q (q (q (q (w 0x25c0f08529000a 0x12c2026c30d009a 0x1426482fb0032 0x25c0f081c90352) (w 0x49c026802c8033 0x11a016c567005a 0x10d42b883c708ba 0x8e41fc845f0956)) (q (w 0xd6c3308199046e 0x72400c800503fa 0xeac186875b0c1e 0x49c0094019805a) (w 0x4e2b38019013a 0x1ba200cc1c107ed 0xb61c983af039a 0x166c13a826905f1))) (q (q (w 0x12b40168171000a 0xb61868361021a 0x4340b881c90c11 0xb42568097009b) (w 0x18c251402d8026 0x150a031c1c504be 0x5f2041c56f03fe 0x26c02a816d025a)) (q (w 0xd841ae81d4812f 0xe4c03140d5824e 0x2741b0835d01aa 0x18e2b38083024e) (w 0xc0c191852f07b5 0x18e1ad856f00c6 0x15342c080b50609 0xd6c32282e5061a)))) (q (q (q (w 0x18c2c783630af2 0x3560f783d68107 0x25a02fc05f0605 0x17c32285450b86) (w 0xd8c041835b061a 0x152a031c0630ae2 0x7b40064083816a 0x1c2b6405180a2)) (q (w 0x18a078c56f012f 0x159a031c0f10e92 0x69c013405f80be 0x17e1ad805e804f) (w 0x81a078c0070625 0x18c2b5411d8ef6 0xcc4252818082fb 0x16842a4417d82fa))) (q (q (w 0x18c02f817d0ae2 0x60408081fe8303 0xf3c2b8406380c6 0x16842a5410182fa) (w 0x1c2a0c0c0070da2 0x5b407d80fd01be 0x60409d809b00aa 0x15c403183310202)) (q (w 0x17e2b7805f02fa 0xbac11884430209 0x3ee0ed829e80c7 0x117436b814d0019) (w 0x117436b40fd85ca 0xfb416380f28203 0x2ea079c45d04f6 0x2ee17286b90dfe))))) (q (q (q (q (w 0x159a082c3330d95 0x15b20a6c56f065a 0x53400385430256 0xffc293414d8ade) (w 0x15aa0bec1e10a56 0x5362b78331029a 0x107c09381d703c5 0xa7407180ba8303)) (q (w 0x61e0d384628177 0x116c05d41998952 0x19605f80648177 0x15ba05fc1eb0019) (w 0x4ac2b340bb8176 0x15b42a1814d0176 0x116c0cc856f000e 0x2ee2b783ab029a))) (q (q (w 0x15b42a1805f0301 0x15bc00380bb0592 0x2ee368854a80bf 0x15c4095c0070981) (w 0x15bc2b5845b004e 0x15bc078805f029a 0x17e0ff856e804f 0x37c35c4027804e)) (q (w 0x3c4013414d801a 0x57c04440278ade 0x3561e680d48113 0x5b2078c3870989) (w 0x124328415f8046 0x3343b2808704a2 0x1c72024c0eb010a 0x17a42b5408582da)))) (q (q (q (w 0xa2c0ed8182810f 0x21c2b440cd834e 0x2d40424087804e 0x16dc2a180c90136) (w 0x21c2b7856900ee 0x4b406b4085804e 0x153c22b80b50676 0x2162b78087010a)) (q (w 0x1252043c1b9012d 0xff4093804901d2 0x15a404b808703ae 0x15ac042856f004e) (w 0x49427c85368093 0xcec06485b3018a 0x15bc003854b0106 0x12404287490ad6))) (q (q (w 0x1dc2b340498ae2 0x12401380838ad2 0xf4c02980cc8093 0xf2407f831105b6) (w 0x110c22383270986 0x186c0c3810b02c6 0x3242528381012a 0x2161848307066e)) (q (w 0x21422780e50229 0x159c2b780490ae2 0x21e013856900ee 0xc2404280b50229) (w 0x79a042c571089e 0x2f43a4833d094a 0x15c42b68087010a 0x15bc00380270092)))))) (q (q (q (q (q (w 0x9c095856e804f 0x1260e4876e804f 0x13201dc03b0b19 0x1d2042c5b3018e) (w 0x98429581c90362 0x16cc07381e10c1e 0x9c016857680eb 0x78400a8084810f)) (q (w 0x7843428314802b 0x7240028016810b 0x9042d986630c46 0x183c0e48734800b) (w 0x126024860e812f 0x24c04b409b838a 0x10a049c09b0132 0x10cc35084730eaa))) (q (q (w 0x73c240842307be 0x71402340438126 0xf3430780750392 0x10c2b6845d07f2) (w 0xc340d140438ad2 0x5600a82010086 0x212021c3a70479 0x16cc100825f0472)) (q (w 0x1d600a81270242 0xd441d283530019 0x9f2042c2e508da 0x127c0e384a3086e) (w 0x8040d9841f0127 0x25e00a830d03c2 0x9dc1cc85010a3d 0x10dc23a83e30572)))) (q (q (q (w 0x266213849f0946 0xbe416f83990b35 0x13b400d84250a1e 0x80432f817d0126) (w 0x6e1ff809d0132 0x26601381f90ad1 0x25c04c80010035 0xfec00a8075004e)) (q (w 0x562b88015004e 0x14a404780ad0c6d 0x159a00dc6550b2e 0x159a045c5690116) (w 0x2740488569037e 0x198c03a856b0de2 0x19d200ac543002a 0x55402383ef083a))) (q (q (w 0x11e100860f0392 0x11a03ac0dd0029 0x15a41e6845d03de 0x2d400a40478ada) (w 0x2662178570812f 0x26204dc15f01ed 0x26a022c047008a 0x24413781350b6a)) (q (w 0x9040f0866309e6 0x1140da83390076 0x11c2b5830d004e 0x5c0fb4045802a) (w 0x5e00a80e503ea 0x5429d80b501e1 0xcbc17282c28133 0x26c04c85828137))))) (q (q (q (q (w 0x98425181290716 0x1240d781b1036e 0x8540e480170472 0x542d980c50402) (w 0x78417883dd008a 0x1b042b84049885e 0xf740228049007e 0x34c00b4049804e)) (q (w 0x10bc041409983c2 0xf7402280130092 0x3da022c0270092 0x8c3bb816d0b6a) (w 0x4d419c80b506f6 0x1b042b580150047 0x126013803f0ae2 0x16cc0f080e50005))) (q (q (w 0x136402480150392 0x8e413a86650976 0x8042d981c9002e 0x15fc0f0868505e2) (w 0x262001c0450092 0x9c00085b30482 0x50a024c0030106 0x1a142b9801501ca)) (q (w 0xc024857f03c2 0x112402e4003808a 0x4b407b83e502da 0xb9400a832f012e) (w 0x11400185b3018a 0x9c00980028093 0xccc08e40138092 0x6cc0a180150aea)))) (q (q (q (w 0x12400a80e503c2 0xc1868013008e 0xc02284348007 0x1d240434003804e) (w 0x4b403440138006 0x1d422f8117002a 0x11600980270006 0xb941b985ef05b1)) (q (w 0x45c00a80dd002a 0x114013800308be 0x3e4347870c808b 0xb408880dd0272) (w 0x117c08b8015008a 0x1db2022c0270006 0x143417c82870416 0x27c02682e105a2))) (q (q (w 0x19942ba851b095a 0x5c411c82130ea6 0x4343a4800502b2 0x3940f082010c1e) (w 0x16001830d002a 0x2040068281068d 0x5c413a84bb0352 0x43406e81ed02aa)) (w 0x4c08881e10c1e 0x14022832f005a 0x54072845f022e 0x16013830d0006)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,8120885333),(1,434216),(2,15034146869),(3,2040039),(4,8523382169133892935827),(5,136901613223976),(8,2147688470),(10,1245237),(11,3099323249501260668934),(12,40878588655868442839253066568552333454),(13,563007134535991340),(14,1013428127484280985),(15,65288783404191010264350866),(17,123709353566248),(18,14228693133),(19,983093),(20,1044959372592316565),(21,136903762026592),(23,999917878962077875),(24,4058666539571313049604),(25,9445746394417000472736),(27,84121834545192),(28,8523395679932774555780),(29,1035945570361876582),(31,139102516093015),(32,972895730905170073),(33,7933032301282316173457),(37,22541666271249),(39,9076843046387410387110),(40,6789090952341408071825),(41,80274080735272),(42,136903627317395),(43,84122438606985),(44,959370086669647924),(45,84121834528808),(47,118207768625192),(48,8744716073670656098356),(49,1013430327178879126),(50,118761685950597),(51,8117490733720175542417),(54,843798),(57,123709488275508),(59,8322211925),(60,14295408692),(61,990909028627644563),(65,14363033724),(66,609132998292234707023437136018),(68,1013427027905249400),(69,127008693207124),(70,10268876852),(71,563010983632257082),(73,4058752127207968456748),(74,1139547610023633084),(75,14295408693),(80,689132116713570344),(81,8117526754821082808372),(83,828752501658509364),(84,120411020501140),(85,103366442139700),(87,959370085729984564),(89,76171477234210875654135968),(91,6936804518167793008680),(92,846779546632224820),(93,126454038765592),(95,972895730904744068),(96,70126183868674899044253736),(97,846777896961998900),(104,7969822186296535294004),(106,129757875568680),(108,123709353820313),(109,846774597487591476),(112,846777896022474804),(118,103916265185332),(119,101715093651496),(120,1139527815391248529),(121,574474002033395903087248875673),(125,6457081081462711713832),(126,8523395679382884466728),(128,1040453574143393927),(129,12550823988),(130,1013428127551135879),(135,11073388584),(137,11074052148),(139,136351857418281),(140,16980090932),(143,968391031027605556),(149,2039933),(151,990909028627521670),(153,9445872477611964604468),(158,139100905914420),(159,8560118009300698333224),(160,9335047914476721348704),(162,828760198239789108),(163,1139538264241578024),(164,70125519803913641005326388),(165,1022418281489924148),(166,609131789255712106652380577924),(167,8560307161585163599924),(168,1139529467276443700),(169,14429610036),(171,77380587498732847335899188),(173,8191327264452173946921),(177,96218475716648),(178,127005338427432),(179,990910129816936500),(180,140754468692020),(181,140754468642868),(183,1044959371517657128),(185,1139511871801598004),(186,139102516609076),(187,139100570148916),(188,3837314606890198704133),(189,544991636514734105),(191,8560172056894273388596),(194,8560118003803140194344),(196,1121531561642491944),(197,9335070434673411792948),(198,220455974060076),(200,68725114314776),(202,1013430326977044532),(205,1139528917520515124),(206,7382827053),(207,70125704383946569150660660),(208,9335169523762027266236),(210,990910679573217332),(211,16712015912),(213,224858516987950),(214,1112490274037334068),(221,77379554463065167384600736),(222,999896434793955470),(225,27808430162463454560198676),(229,6510272597),(232,59380607877161),(236,1139547060200710196),(237,97318524297256),(238,1139547059596730420),(242,9335169511112810332201),(244,9445746397709628743713),(247,15638257704),(248,136351858229289),(253,136901614051380),(255,136903627317288),(257,5839044630),(258,968391028141760564),(259,972895727079194727),(260,139098488995880),(262,9298199461224117600296),(263,9335011851588667342889),(264,968391031631585332),(277,4094124070),(279,901142),(280,9076811514592278274198),(281,1153045214430625996),(291,4575067281746565644332),(294,16980091054),(295,986405429000274068),(298,8302034751048126169233),(300,1842018978516606982),(336,29017724939481407440912404),(339,499938592508919812),(342,9999646744),(344,16913375373),(349,1024060),(361,68010047306130620041863316),(363,123709689569425),(366,843817),(369,14757823148216879308818),(379,1548413),(388,1139547610023633044),(391,123709488152729),(395,1466535),(400,999917878962077846),(402,9076770979995400216723),(426,1130525566757953671),(428,463924093771915289),(436,6980165670),(439,9076798003793396162695),(441,8523368657784918974599),(449,68726456705072),(480,8744770122914773704864),(485,127558851682329),(538,15436030057),(549,7969952822022145548340),(551,1139547610023633080),(566,119861063303365),(569,999471),(571,843835),(577,1013428677710028948),(599,5839044633),(623,3252519),(636,794641),(646,27381252195),(661,204819),(662,224306882363473),(663,16980336855),(665,53332421550112),(712,1139548160517644476),(715,1024094),(722,999527),(727,1130524467246309524),(729,434198),(735,119307280056406),(739,117108257234996),(746,14832804046),(753,16980353230),(754,843870),(758,1076487318427402390),(760,335904),(764,8389361724),(771,56631359103017),(775,434214),(788,1139538264241840292),(790,1139547610023649464),(794,9335065929974743187604),(795,8389492828),(798,401455),(801,6510051353),(803,8389607469),(806,6509895705),(810,1024110),(821,770107),(826,901179),(829,217709812637772),(835,1153058408234418329),(836,9335065929974743072916),(840,7969961814928219381908),(864,8389402711),(865,6509895697),(872,1024103),(880,139102651064473),(881,1153060607593439420),(889,138554371571901),(921,1139548160517742780),(940,56630687637529),(946,491561),(960,204817)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2588501,get4 s2588501 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2588501 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0xc22f81170d21 0x1409d8333004e 0x129c1e14013802a 0x54199802708be) (w 0xf0408487330742 0xd54149811b06fe 0xc3c1d08063007a 0x2c4006810501be)) (q (w 0xccc09d8013014a 0x102002c015000a 0x1ec02b401384f6 0x9c01f83870a76) (w 0x3d42b88005002a 0x5c09680b5046e 0x16cc3618159018a 0xbc400180150c1e))) (q (q (w 0xc22f811703c2 0x25c1694017804e 0x542b581350672 0xc22f8117002e) (w 0x3940c84003804e 0xe00182f1002a 0xc2b480010acd 0x15c2001c005004e)) (q (w 0x6b40a640058dc2 0x171c08780ef0142 0xc10282e5065e 0x9ec192800c802b) (w 0x76200bc45d06e6 0x1642013c0030756 0x182016c0030232 0xb6001802d0232)))) (q (q (q (w 0x14f201ec0030411 0xc30384f901a2 0x9c003833b03f6 0x15a4001803d0b8e) (w 0x18d42d7802c804f 0x15ac19c83790d12 0x1400185c7004e 0x11dc12340058ae2)) (q (w 0x73c001864302f6 0x49c13081d703a6 0x160a013c0050a9e 0xc013858900e6) (w 0xec0f783ca804f 0x9c067830d00da 0xa9a016c0050a9e 0x12bc295821b006a))) (q (q (w 0x75c0bc80cf045e 0x9c01680358802 0x81a013c0050a9e 0xb620f822f018a) (w 0x77201dc0050a85 0xf6013800308be 0x4640a8845501b5 0xd04020c00300f2)) (q (w 0x1fa022c45f0756 0x14c1de81db00e2 0x4c403d812f0082 0x1e408c816b01e2) (w 0xc01f87810a76 0x43c022857d0282 0x9c0028003007e 0x83a01ec03d0076))))) (q (q (q (q (w 0x1124042403f8006 0xe1c03c819b01b6 0x10600180af0a5e 0xf40138005007d) (w 0xc0058188804f 0xc0878040807b 0xc2b881190ae2 0x1060398586807f)) (q (w 0xfc2b8800503c9 0xcb40a840058006 0xc2b882e5000a 0x9e013856e800b) (w 0xc2422780ed0129 0x2c0ba403f8006 0x1160018571004e 0x15ac00383590ad9))) (q (q (w 0x15a401d8045007e 0x162b88027000a 0xa4c006834b06dd 0x9e10281ad014e) (w 0x152c1c5815301f9 0xc00286d10b2e 0x59c10880268077 0x171c0778015065e)) (q (w 0x15a4001810f0076 0x9e3608004802b 0x4c40514015802a 0xac431b818f06b6) (w 0x5bc20682ab0836 0x152c1e681ef01aa 0x542b580230da2 0xc087800508fe)))) (q (q (q (w 0xe3c11d808e802b 0x165c32a86370bf2 0x14172832f0896 0x1612011c5690006) (w 0x165c1c5815b00e6 0x5c236403b8006 0xb941b9800d0012 0xc102811f065e)) (q (w 0x2401d80408013 0x260018005065e 0x120c149813b0165 0x242be8339032a) (w 0x171c00a800508fe 0xca004c0030046 0x11fc25383390276 0x120c0ca8293000a))) (q (q (w 0x9c2b583390b8e 0x262a180090006 0x15a200ac2d704a9 0x77c02c401780e6) (w 0x86c1f0856c8047 0x11bc24f83cb0406 0x8c2204033819e 0x6ac0c6850d05c6)) (q (w 0x14ac23982370476 0xaec2cb86470da2 0x1408782f108de 0x7bc2b640238006) (w 0x14067806d0066 0x15b2011c0090046 0x5c2b5403385ba 0x8c2f881270006)))))) (q (q (q (q (q (w 0x2401a80178012 0x193400440358046 0x8dc127403b8046 0x8cc29f876505ae) (w 0x33c23f84a70096 0xc098837b00f2 0xec2c380790112 0x8c0048017000a)) (q (w 0x152a004c003006a 0x2fc2ea40178b4a 0xc17281a502a6 0x8e004832d00ca) (w 0x2c01e80790359 0xd60018009021e 0xf5a011c0230ad1 0x5fc0a5826b0de6))) (q (q (w 0x1e4001800508fe 0x69c01a810f033e 0xd600180090016 0x15ac00b81fb01b1) (w 0x8c0048007004e 0x5e001800508de 0x14f403c80a90029 0x16142cb804b0716)) (q (w 0x33c00480070eb2 0xac00180050d82 0x2400280170d82 0x302002c0350046) (w 0x150a004c00d00b6 0x64a00ac00301de 0x4cc0b1813d0172 0xc01b813f030a)))) (q (q (q (w 0x6140b2813c802f 0x34004805b016e 0x5e00180a7002e 0x5408781730ae1) (w 0xbdc07040238006 0x43c0118003011a 0x562a18003002a 0xc046817700a1)) (q (w 0x191c11d801a8047 0x10042b8846f0576 0x9e00285668037 0x1b8c1e880f30525) (w 0x2340d0815700ce 0xc1e681690232 0x17b400c80428057 0x178c03783a704f6))) (q (q (w 0xcc1e6845d0056 0x4b406e85370046 0xeac255801b0d86 0x11fc0418543002a) (w 0x15bc00280150036 0x660b18184802b 0x19ec26f841f02c1 0x91c33586750456)) (q (w 0xc0cb836306c2 0x70c12c852c8037 0x6c1d983b70726 0x4412f863d0196) (w 0x9c09382610a66 0x5600a80118c9a 0xc002814901c1 0x234096801e8037))))) (q (q (q (q (w 0x15419a800302e6 0x150c001801503f6 0x9c2b880770ad2 0xeac2548686803f) (w 0x15a2011c00303f6 0x11fc00a80230396 0x562a18027003e 0x5200fc0770ad1)) (q (w 0xc06140118022 0x8e00180da802b 0x44a015c0030205 0xc15640358006) (w 0xfe001818a8077 0x5ba020c003029d 0xc00540438006 0x116001810e8017))) (q (q (w 0xc2023c00301dd 0xc05340318006 0x12e00181448093 0x2aa026c0030419) (w 0xdc00c40038006 0x12400d8009049a 0x6a004c045008e 0x3540f780170922)) (q (w 0xe200bc045008e 0x3741d08231007e 0x4c22e8333079a 0x14023804c8027) (w 0x6e01a80228033 0xd622d83310079 0xb201bc0110ad5 0xdc1998577086a)))) (q (q (q (w 0x5c00281ff0af2 0xf62b880050a8a 0xc342a185bf0059 0xb62b68011086a) (w 0x85412681df0045 0x10741f7815502ca 0x994138800f0062 0x7bc02180290c52)) (q (w 0x1401683cd08ba 0x3e01e8571008a 0xbc06f804b0019 0x10dc1f182730642) (w 0x107c2f2849f0716 0x11c004804907f2 0x18b2004c0450666 0x242c5400b8016))) (q (q (w 0x153400b800b0a9a 0xdc2b8800f0016 0x4d40dd801c8013 0xccc02384a7061e) (w 0x2ec22f847f006e 0x17c2a6400b8012 0x2e01b80350016 0x11fc00580190a85)) (q (w 0x57404940098012 0xc3420f8369033a 0x15ba005c56d086a 0x2e0058037006a) (w 0x9340c9802b0045 0x1e0429b813701f6 0xa401b8571028e 0xaac1388021004a))))))) (q (q (q (q (w 0x14021804507ae 0x2c1e681ef0012 0x10418b804e8013 0x2423f841b031e) (w 0xa41eb80430556 0x2c1e6845d03de 0xcc002c005008a 0x150c2df80128013)) (q (w 0x2e01b830d0022 0x6f403e81070029 0x1ac07184550236 0x14bc00182d70202) (w 0x2c00440038742 0xc29b400b8ae2 0x98411b81230ae2 0x75c01b87650f02))) (q (q (w 0x1c00580e503e2 0x15ba001c0050012 0x6c01c4007800e 0x2e2a1803b0666) (w 0x7c415080910029 0x15b4045800b01ca 0x8dc1c5830d0022 0x23c1a4844103be)) (q (w 0x7a428681d1081e 0x1d94130823b0356 0x165c1c184230716 0x117c2008655094e) (w 0x16940eb847f006e 0xe001846f000a 0xe00180070011 0xc01380010ad1)))) (w 0x9c00f812b0ade 0x6 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h27 h28 h32 h36 h44 h56 h58 h59 h63 h64 h78 h79 h91 h96 h100 h114 h120 h122 h127 h188
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u21 := Z1042
  have u85 := Z1043
  have u31 := (R u63 (R u32 (R u27 Z1560 27) 32) 63)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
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
  have u17 := (R (R Z3993 u36 36) u100 100)
  have u81 := (R (R Z3994 u36 36) u100 100)
  have u33 := (R (R Z4079 u36 36) u100 100)
  have u97 := (R (R Z4080 u36 36) u100 100)
  have u53 := (R (R Z4108 u36 36) u100 100)
  have u117 := (R (R Z4109 u36 36) u100 100)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2588501 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1317,(R u56 Z2665 56),(R u1 Z3 1)⟩,⟨Z406,Z1811,Z3168,Z406⟩,⟨(R u79 (R u78 Z645 78) 79),Z2158,Z3645,(R u79 (R u78 Z645 78) 79)⟩,⟨Z1037,(R u78 Z2371 78),Z4130,Z1037⟩⟩,⟨⟨(R u65 Z65 65),Z1436,(R u63 (R u56 Z2814 56) 63),(R u65 Z65 65)⟩,⟨(R Z480 u14 14),(R u37 Z1912 37),(R (R (R u63 (R (R Z3234 u31 31) u59 59) 63) u64 64) u191 191),(R Z480 u14 14)⟩,⟨(R u79 Z776 79),Z2218,Z3755,(R u79 Z776 79)⟩,⟨(R u85 Z1106 85),(R u79 Z2415 79),(R u85 Z1106 85),(R u85 Z1106 85)⟩⟩,⟨⟨(R u65 Z129 65),(R u32 Z1513 32),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R u65 Z129 65)⟩,⟨(R u78 Z504 78),(R u101 Z1987 101),Z3351,(R u78 Z504 78)⟩,⟨Z900,(R Z2274 u100 100),Z3922,Z900⟩,⟨(R u85 Z1166 85),Z2483,(R u85 Z1166 85),(R u85 Z1166 85)⟩⟩,⟨⟨(R Z191 u100 100),(R (R (R u32 (R (R Z1631 u28 28) u31 31) 32) u64 64) u160 160),Z3097,(R Z191 u100 100)⟩,⟨(R u79 Z551 79),(R u57 Z2074 57),Z3505,(R u79 Z551 79)⟩,⟨(R Z959 u17 17),Z2340,Z4041,(R Z959 u17 17)⟩,⟨(R u57 (R u27 Z1239 27) 57),Z2613,(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1328,(R u114 Z2688 114),(R u65 Z21 65)⟩,⟨(R u65 Z434 65),(R u37 Z1879 37),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u65 Z434 65)⟩,⟨(R u78 Z703 78),(R Z2168 u122 122),Z3663,(R u78 Z703 78)⟩,⟨Z1041,(R u78 Z2375 78),Z4139,Z1041⟩⟩,⟨⟨(R u65 Z70 65),(R (R Z1445 u91 91) u96 96),Z2851,(R u65 Z70 65)⟩,⟨Z489,(R u101 Z1936 101),(R (R (R Z3314 u96 96) u120 120) u127 127),Z489⟩,⟨(R u32 Z797 32),Z2222,Z3774,(R u32 Z797 32)⟩,⟨(R u85 Z1110 85),(R Z2429 u127 127),(R u85 Z1110 85),(R u85 Z1110 85)⟩⟩,⟨⟨Z155,(R u78 Z1532 78),(R u121 Z2938 121),Z155⟩,⟨Z516,(R u101 Z2000 101),Z3424,Z516⟩,⟨Z923,(R u37 Z2287 37),Z3931,Z923⟩,⟨(R u85 Z1170 85),Z2487,(R u85 Z1170 85),(R u85 Z1170 85)⟩⟩,⟨⟨(R Z296 u69 69),(R (R (R Z1735 u33 33) u36 36) u50 50),(R Z3102 u122 122),(R Z296 u69 69)⟩,⟨Z567,(R u121 Z2100 121),Z3521,Z567⟩,⟨Z981,(R Z2353 u14 14),(R (R Z4104 u36 36) u100 100),Z981⟩,⟨(R u121 Z1268 121),Z2630,(R u121 Z1268 121),(R u121 Z1268 121)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z1339 u122 122),(R u56 Z2768 56),(R u1 Z37 1)⟩,⟨Z459,(R u101 Z1895 101),Z3199,Z459⟩,⟨(R u78 Z719 78),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3670,(R u78 Z719 78)⟩,⟨(R u85 Z1066 85),(R u63 Z2388 63),(R u85 Z1066 85),(R u85 Z1066 85)⟩⟩,⟨⟨(R u1 Z102 1),(R u85 Z1481 85),(R (R (R u56 Z2881 56) u64 64) u184 184),(R u1 Z102 1)⟩,⟨(R u78 Z496 78),(R u101 Z1941 101),Z3319,(R u78 Z496 78)⟩,⟨(R u79 (R u78 Z807 78) 79),Z2255,Z3866,(R u79 (R u78 Z807 78) 79)⟩,⟨(R u21 Z1130 21),Z2450,(R u21 Z1130 21),(R u21 Z1130 21)⟩⟩,⟨⟨Z172,Z1544,(R u121 Z2942 121),Z172⟩,⟨(R u27 Z528 27),(R u56 Z2031 56),Z3441,(R u27 Z528 27)⟩,⟨(R u114 Z929 114),(R u101 Z2316 101),(R (R Z4022 u36 36) u100 100),(R u114 Z929 114)⟩,⟨(R u32 Z1193 32),(R u114 Z2580 114),(R u32 Z1193 32),(R u32 Z1193 32)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z1760 u97 97) u100 100),(R u57 Z3111 57),(R u79 Z343 79)⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z2117,Z3602,(R (R (R Z591 u28 28) u44 44) u140 140)⟩,⟨Z990,Z2361,(R (R Z4112 u36 36) u100 100),Z990⟩,⟨Z1288,Z2643,Z1288,Z1288⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),Z2799,(R u1 Z44 1)⟩,⟨Z473,(R u37 Z1907 37),(R Z3209 u122 122),Z473⟩,⟨(R u79 Z771 79),Z2201,Z3746,(R u79 Z771 79)⟩,⟨(R u21 Z1081 21),(R Z2404 u15 15),(R u21 Z1081 21),(R u21 Z1081 21)⟩⟩,⟨⟨(R u65 Z117 65),(R u32 Z1501 32),(R u57 Z2924 57),(R u65 Z117 65)⟩,⟨Z500,(R u37 Z1969 37),Z3325,Z500⟩,⟨(R u78 Z814 78),Z2262,Z3907,(R u78 Z814 78)⟩,⟨(R (R Z1154 u31 31) u151 151),Z2467,(R (R Z1154 u31 31) u151 151),(R (R Z1154 u31 31) u151 151)⟩⟩,⟨⟨Z179,(R (R (R Z1601 u91 91) u96 96) u127 127),(R u121 Z3027 121),Z179⟩,⟨Z542,(R (R Z2058 u100 100) u120 120),Z3491,Z542⟩,⟨(R u27 Z944 27),Z2325,Z4027,(R u27 Z944 27)⟩,⟨(R u56 (R u32 Z1202 32) 56),(R (R u114 Z2591 114) u122 122),(R u56 (R u32 Z1202 32) 56),(R u56 (R u32 Z1202 32) 56)⟩⟩,⟨⟨Z400,(R (R Z1788 u33 33) u36 36),(R u121 Z3137 121),Z400⟩,⟨Z614,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3637,Z614⟩,⟨(R (R Z1013 u28 28) u148 148),Z2367,Z4121,(R (R Z1013 u28 28) u148 148)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z2647,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z1319,(R u114 Z2675 114),(R u1 Z5 1)⟩,⟨(R u1 Z408 1),(R (R Z1813 u97 97) u100 100),(R (R (R Z3179 u58 58) u64 64) u190 190),(R u1 Z408 1)⟩,⟨(R u79 (R u78 Z647 78) 79),(R Z2164 u122 122),Z3649,(R u79 (R u78 Z647 78) 79)⟩,⟨Z1038,Z2372,Z4131,Z1038⟩⟩,⟨⟨(R u65 Z67 65),Z1440,(R u63 (R u56 Z2815 56) 63),(R u65 Z67 65)⟩,⟨(R Z481 u14 14),(R u37 Z1913 37),(R (R (R u63 (R (R Z3236 u31 31) u59 59) 63) u64 64) u191 191),(R Z481 u14 14)⟩,⟨Z777,Z2219,Z3756,Z777⟩,⟨(R u85 Z1107 85),(R u79 Z2417 79),(R u85 Z1107 85),(R u85 Z1107 85)⟩⟩,⟨⟨(R u65 Z130 65),(R u32 Z1515 32),(R u121 Z2935 121),(R u65 Z130 65)⟩,⟨Z505,(R u101 Z1995 101),Z3359,Z505⟩,⟨(R (R Z906 u17 17) u50 50),(R u37 Z2278 37),(R (R Z3928 u36 36) u100 100),(R (R Z906 u17 17) u50 50)⟩,⟨(R u85 Z1167 85),Z2484,(R u85 Z1167 85),(R u85 Z1167 85)⟩⟩,⟨⟨(R u78 Z284 78),(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),(R Z3099 u122 122),(R u78 Z284 78)⟩,⟨(R u79 Z556 79),(R Z2086 u33 33),Z3506,(R u79 Z556 79)⟩,⟨Z968,Z2341,Z4043,Z968⟩,⟨(R u57 Z1242 57),(R (R Z2615 u59 59) u179 179),(R u57 Z1242 57),(R u57 Z1242 57)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z1336 u122 122),(R (R Z2698 u100 100) u120 120),(R u65 Z25 65)⟩,⟨(R u65 Z440 65),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3186,(R u65 Z440 65)⟩,⟨(R u78 Z709 78),(R Z2169 u122 122),Z3665,(R u78 Z709 78)⟩,⟨(R u21 Z1046 21),Z2382,Z4151,(R u21 Z1046 21)⟩⟩,⟨⟨(R u65 Z71 65),(R u21 Z1452 21),(R (R (R Z2856 u117 117) u120 120) u127 127),(R u65 Z71 65)⟩,⟨(R u78 Z491 78),(R u101 Z1937 101),(R (R (R Z3315 u96 96) u120 120) u127 127),(R u78 Z491 78)⟩,⟨(R (R Z799 u14 14) u15 15),Z2250,Z3816,(R (R Z799 u14 14) u15 15)⟩,⟨(R u85 Z1111 85),Z2435,(R u85 Z1111 85),(R u85 Z1111 85)⟩⟩,⟨⟨Z158,Z1533,(R u121 Z2939 121),Z158⟩,⟨(R u27 Z520 27),Z2011,Z3427,(R u27 Z520 27)⟩,⟨(R u114 Z924 114),(R u101 Z2304 101),Z3933,(R u114 Z924 114)⟩,⟨(R u85 Z1171 85),(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),(R u85 Z1171 85),(R u85 Z1171 85)⟩⟩,⟨⟨(R u79 Z331 79),(R u114 Z1755 114),(R Z3104 u122 122),(R u79 Z331 79)⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R u121 Z2102 121),Z3522,(R (R (R Z588 u28 28) u44 44) u140 140)⟩,⟨(R (R Z983 u81 81) u91 91),Z2356,(R (R Z4105 u36 36) u100 100),(R (R Z983 u81 81) u91 91)⟩,⟨(R u121 Z1271 121),Z2636,(R u121 Z1271 121),(R u121 Z1271 121)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z1340 u122 122),(R (R Z2778 u50 50) u53 53),(R u1 Z38 1)⟩,⟨Z462,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R Z3205 u122 122),Z462⟩,⟨(R u78 Z720 78),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3690,(R u78 Z720 78)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u63 Z2390 63),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨(R u1 Z103 1),(R u85 Z1487 85),(R (R (R u56 Z2884 56) u64 64) u184 184),(R u1 Z103 1)⟩,⟨(R u78 Z497 78),Z1958,Z3321,(R u78 Z497 78)⟩,⟨(R u79 Z808 79),Z2256,Z3868,(R u79 Z808 79)⟩,⟨(R u21 Z1133 21),(R (R (R Z2458 u44 44) u64 64) u176 176),(R u21 Z1133 21),(R u21 Z1133 21)⟩⟩,⟨⟨Z173,(R u78 Z1545 78),(R u121 Z2943 121),Z173⟩,⟨(R u27 Z532 27),(R Z2033 u36 36),Z3469,(R u27 Z532 27)⟩,⟨(R Z930 u81 81),(R u101 Z2317 101),Z4023,(R Z930 u81 81)⟩,⟨(R u56 (R u32 Z1197 32) 56),(R u114 Z2586 114),(R u56 (R u32 Z1197 32) 56),(R u56 (R u32 Z1197 32) 56)⟩⟩,⟨⟨(R u79 Z346 79),Z1765,(R u57 Z3112 57),(R u79 Z346 79)⟩,⟨Z601,Z2135,Z3613,Z601⟩,⟨Z992,(R u78 Z2362 78),Z4114,Z992⟩,⟨Z1305,Z2644,Z1305,Z1305⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R (R (R u27 Z1366 27) u28 28) u31 31) u59 59) u155 155),(R (R Z2803 u117 117) u120 120),(R u1 Z45 1)⟩,⟨Z474,(R u37 Z1908 37),(R Z3210 u122 122),Z474⟩,⟨(R u79 Z772 79),Z2205,Z3749,(R u79 Z772 79)⟩,⟨(R u21 Z1083 21),Z2409,(R u21 Z1083 21),(R u21 Z1083 21)⟩⟩,⟨⟨(R u65 Z118 65),(R u32 Z1504 32),(R u57 Z2925 57),(R u65 Z118 65)⟩,⟨Z501,(R u37 Z1970 37),Z3326,Z501⟩,⟨(R u78 Z816 78),Z2265,Z3908,(R u78 Z816 78)⟩,⟨(R u85 Z1156 85),Z2477,(R u85 Z1156 85),(R u85 Z1156 85)⟩⟩,⟨⟨Z181,(R u32 Z1620 32),(R u121 Z3028 121),Z181⟩,⟨(R u79 Z543 79),(R (R Z2060 u100 100) u120 120),Z3495,(R u79 Z543 79)⟩,⟨(R u27 Z945 27),Z2329,Z4032,(R u27 Z945 27)⟩,⟨Z1214,(R (R u114 Z2592 114) u122 122),Z1214,Z1214⟩⟩,⟨⟨Z402,Z1808,(R u121 Z3138 121),Z402⟩,⟨Z616,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3639,Z616⟩,⟨(R (R Z1014 u28 28) u148 148),(R u78 Z2368 78),Z4122,(R (R Z1014 u28 28) u148 148)⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),(R u56 Z2652 56),(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R (R Z1314 u28 28) u58 58) u154 154)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1325,(R u114 Z2677 114),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨(R u1 Z420 1),(R (R Z1814 u97 97) u100 100),(R (R (R Z3180 u58 58) u64 64) u190 190),(R u1 Z420 1)⟩,⟨(R u79 (R u78 Z648 78) 79),(R Z2166 u122 122),Z3651,(R u79 (R u78 Z648 78) 79)⟩,⟨Z1039,(R u78 Z2373 78),Z4134,Z1039⟩⟩,⟨⟨(R u65 Z68 65),(R (R Z1441 u91 91) u96 96),(R u63 Z2823 63),(R u65 Z68 65)⟩,⟨(R u78 Z486 78),(R u37 Z1914 37),Z3302,(R u78 Z486 78)⟩,⟨(R u32 Z794 32),Z2220,Z3765,(R u32 Z794 32)⟩,⟨(R u85 Z1108 85),(R u79 Z2421 79),(R u85 Z1108 85),(R u85 Z1108 85)⟩⟩,⟨⟨Z139,Z1518,(R u121 Z2936 121),Z139⟩,⟨Z512,(R u101 Z1996 101),Z3412,Z512⟩,⟨(R (R Z908 u17 17) u50 50),(R u37 Z2281 37),Z3929,(R (R Z908 u17 17) u50 50)⟩,⟨(R u85 Z1168 85),Z2485,(R u85 Z1168 85),(R u85 Z1168 85)⟩⟩,⟨⟨(R u78 Z287 78),Z1712,(R Z3100 u122 122),(R u78 Z287 78)⟩,⟨Z565,(R u121 Z2093 121),Z3517,Z565⟩,⟨Z969,Z2343,Z4048,Z969⟩,⟨(R u57 (R u27 Z1248 27) 57),(R (R Z2616 u59 59) u179 179),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R Z1337 u122 122),Z2753,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨(R u65 Z446 65),(R u101 Z1889 101),Z3192,(R u65 Z446 65)⟩,⟨(R u78 Z712 78),Z2170,Z3666,(R u78 Z712 78)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2383,Z4152,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨(R u1 Z90 1),(R u21 Z1456 21),(R u56 Z2862 56),(R u1 Z90 1)⟩,⟨(R u78 Z492 78),(R u101 Z1938 101),Z3317,(R u78 Z492 78)⟩,⟨(R u79 (R u78 Z804 78) 79),Z2252,Z3823,(R u79 (R u78 Z804 78) 79)⟩,⟨(R u85 Z1112 85),Z2437,(R u85 Z1112 85),(R u85 Z1112 85)⟩⟩,⟨⟨(R Z164 u36 36),(R u78 Z1536 78),(R u121 Z2940 121),(R Z164 u36 36)⟩,⟨Z521,(R u56 Z2019 56),Z3428,Z521⟩,⟨(R u114 Z925 114),(R u101 Z2310 101),Z3937,(R u114 Z925 114)⟩,⟨(R u32 Z1187 32),(R u121 (R u114 Z2516 114) 121),(R u32 Z1187 32),(R u32 Z1187 32)⟩⟩,⟨⟨(R u79 Z334 79),(R u114 Z1757 114),Z3105,(R u79 Z334 79)⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u121 Z2106 121),Z3524,(R (R (R Z589 u28 28) u44 44) u140 140)⟩,⟨(R (R Z988 u81 81) u91 91),Z2358,(R (R Z4107 u36 36) u100 100),(R (R Z988 u81 81) u91 91)⟩,⟨(R u121 Z1280 121),Z2641,(R u121 Z1280 121),(R u121 Z1280 121)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R (R (R u27 Z1363 27) u28 28) u31 31) u59 59) u155 155),(R u114 Z2796 114),(R u1 Z39 1)⟩,⟨Z463,Z1905,(R Z3206 u122 122),Z463⟩,⟨(R u78 Z723 78),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3703,(R u78 Z723 78)⟩,⟨(R u21 Z1077 21),(R u63 Z2394 63),(R u21 Z1077 21),(R u21 Z1077 21)⟩⟩,⟨⟨(R u1 Z104 1),(R u85 Z1490 85),(R (R (R u56 Z2885 56) u64 64) u184 184),(R u1 Z104 1)⟩,⟨(R u78 Z498 78),(R u37 Z1959 37),Z3322,(R u78 Z498 78)⟩,⟨(R u79 Z810 79),Z2259,Z3900,(R u79 Z810 79)⟩,⟨(R u21 Z1141 21),(R (R (R Z2460 u44 44) u64 64) u176 176),(R u21 Z1141 21),(R u21 Z1141 21)⟩⟩,⟨⟨Z175,(R u78 Z1546 78),(R u121 Z2944 121),Z175⟩,⟨(R Z534 u15 15),Z2046,Z3471,(R Z534 u15 15)⟩,⟨Z936,(R u101 Z2320 101),Z4024,Z936⟩,⟨(R u32 Z1199 32),(R (R u114 Z2588 114) u122 122),(R u32 Z1199 32),(R u32 Z1199 32)⟩⟩,⟨⟨Z371,Z1782,(R u63 (R u57 Z3117 57) 63),Z371⟩,⟨Z612,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3632,Z612⟩,⟨(R (R Z1010 u28 28) u148 148),(R u78 Z2365 78),Z4115,(R (R Z1010 u28 28) u148 148)⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),Z2645,(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R Z1310 u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1434,Z2806,(R u65 Z63 65)⟩,⟨Z475,(R u37 Z1910 37),(R (R (R u63 (R Z3232 u59 59) 63) u64 64) u191 191),Z475⟩,⟨(R u79 Z773 79),Z2211,Z3752,(R u79 Z773 79)⟩,⟨(R u21 Z1085 21),(R u79 Z2412 79),(R u21 Z1085 21),(R u21 Z1085 21)⟩⟩,⟨⟨(R u65 Z127 65),Z1507,(R u57 Z2927 57),(R u65 Z127 65)⟩,⟨(R u78 Z502 78),(R u101 Z1985 101),Z3327,(R u78 Z502 78)⟩,⟨Z883,Z2268,Z3911,Z883⟩,⟨(R u85 Z1157 85),Z2478,(R u85 Z1157 85),(R u85 Z1157 85)⟩⟩,⟨⟨Z184,(R (R (R u32 (R (R Z1628 u28 28) u31 31) 32) u64 64) u160 160),(R u121 Z3039 121),Z184⟩,⟨(R u79 Z545 79),(R u57 Z2067 57),Z3500,(R u79 Z545 79)⟩,⟨(R u27 Z954 27),Z2330,(R (R Z4038 u36 36) u100 100),(R u27 Z954 27)⟩,⟨Z1220,Z2594,Z1220,Z1220⟩⟩,⟨⟨Z403,Z1809,(R (R Z3155 u117 117) u127 127),Z403⟩,⟨Z617,Z2148,Z3642,Z617⟩,⟨(R (R Z1015 u28 28) u148 148),Z2369,Z4124,(R (R Z1015 u28 28) u148 148)⟩,⟨Z1315,(R u56 Z2654 56),Z1315,Z1315⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1326,Z2682,(R u65 Z19 65)⟩,⟨(R Z429 u137 137),(R u37 Z1873 37),(R (R (R Z3181 u58 58) u64 64) u190 190),(R Z429 u137 137)⟩,⟨(R u78 Z702 78),(R Z2167 u122 122),Z3661,(R u78 Z702 78)⟩,⟨Z1040,(R u78 Z2374 78),Z4138,Z1040⟩⟩,⟨⟨(R u65 Z69 65),(R (R Z1442 u91 91) u96 96),(R u63 Z2824 63),(R u65 Z69 65)⟩,⟨Z488,(R u101 Z1934 101),(R (R (R Z3312 u96 96) u120 120) u127 127),Z488⟩,⟨(R u32 Z796 32),Z2221,Z3769,(R u32 Z796 32)⟩,⟨(R u85 Z1109 85),(R u79 Z2426 79),(R u85 Z1109 85),(R u85 Z1109 85)⟩⟩,⟨⟨Z149,(R Z1525 u14 14),(R u121 Z2937 121),Z149⟩,⟨(R u27 Z515 27),(R u101 Z1998 101),Z3418,(R u27 Z515 27)⟩,⟨(R u114 Z922 114),(R u37 Z2284 37),Z3930,(R u114 Z922 114)⟩,⟨(R u85 Z1169 85),Z2486,(R u85 Z1169 85),(R u85 Z1169 85)⟩⟩,⟨⟨(R u78 Z288 78),Z1730,(R Z3101 u122 122),(R u78 Z288 78)⟩,⟨Z566,(R u121 Z2096 121),Z3519,Z566⟩,⟨Z972,Z2346,(R (R Z4103 u36 36) u100 100),Z972⟩,⟨(R u57 (R u27 Z1251 27) 57),(R (R Z2619 u59 59) u179 179),(R u57 (R u27 Z1251 27) 57),(R u57 (R u27 Z1251 27) 57)⟩⟩⟩,⟨⟨⟨Z35,(R Z1338 u122 122),(R u56 Z2767 56),Z35⟩,⟨Z455,(R u101 Z1891 101),Z3198,Z455⟩,⟨(R u78 Z718 78),Z2188,Z3668,(R u78 Z718 78)⟩,⟨(R u85 Z1060 85),(R u63 Z2385 63),Z4165,(R u85 Z1060 85)⟩⟩,⟨⟨(R u1 Z91 1),(R u85 Z1475 85),(R u56 Z2863 56),(R u1 Z91 1)⟩,⟨Z495,(R u101 Z1939 101),Z3318,Z495⟩,⟨(R u79 (R u78 Z805 78) 79),Z2253,Z3854,(R u79 (R u78 Z805 78) 79)⟩,⟨Z1129,Z2439,Z1129,Z1129⟩⟩,⟨⟨(R Z165 u36 36),(R u78 Z1543 78),(R u121 Z2941 121),(R Z165 u36 36)⟩,⟨(R u27 Z522 27),(R u56 Z2025 56),Z3430,(R u27 Z522 27)⟩,⟨(R u114 Z927 114),(R u101 Z2311 101),Z3938,(R u114 Z927 114)⟩,⟨(R u56 (R u32 Z1191 32) 56),(R u114 Z2579 114),(R u56 (R u32 Z1191 32) 56),(R u56 (R u32 Z1191 32) 56)⟩⟩,⟨⟨(R u79 Z335 79),(R u114 Z1758 114),(R u63 (R u57 Z3106 57) 63),(R u79 Z335 79)⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R Z2112 u97 97),Z3525,(R (R (R Z590 u28 28) u44 44) u140 140)⟩,⟨Z989,(R u78 Z2359 78),(R (R Z4111 u36 36) u100 100),Z989⟩,⟨(R (R Z1282 u81 81) u91 91),Z2642,(R (R Z1282 u81 81) u91 91),(R (R Z1282 u81 81) u91 91)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R (R (R u27 Z1364 27) u28 28) u31 31) u59 59) u155 155),(R u114 Z2797 114),(R u1 Z43 1)⟩,⟨Z469,(R u37 Z1906 37),(R Z3207 u122 122),Z469⟩,⟨(R u79 Z761 79),Z2198,Z3745,(R u79 Z761 79)⟩,⟨(R u21 Z1078 21),(R u63 Z2399 63),(R u21 Z1078 21),(R u21 Z1078 21)⟩⟩,⟨⟨(R u65 Z116 65),Z1500,(R u57 Z2923 57),(R u65 Z116 65)⟩,⟨Z499,(R u37 Z1960 37),Z3323,Z499⟩,⟨(R u79 Z812 79),Z2261,(R (R Z3906 u36 36) u100 100),(R u79 Z812 79)⟩,⟨(R u21 Z1142 21),(R (R (R Z2461 u44 44) u64 64) u176 176),(R u21 Z1142 21),(R u21 Z1142 21)⟩⟩,⟨⟨Z178,(R Z1548 u96 96),(R (R u121 Z2945 121) u122 122),Z178⟩,⟨(R u79 Z539 79),Z2052,Z3488,(R u79 Z539 79)⟩,⟨(R u27 Z941 27),(R u101 Z2322 101),Z4025,(R u27 Z941 27)⟩,⟨(R u56 (R u32 Z1200 32) 56),(R (R u114 Z2589 114) u122 122),(R u56 (R u32 Z1200 32) 56),(R u56 (R u32 Z1200 32) 56)⟩⟩,⟨⟨(R Z376 u136 136),(R (R Z1787 u33 33) u36 36),(R u63 (R u57 Z3118 57) 63),(R Z376 u136 136)⟩,⟨Z613,(R (R (R Z2140 u44 44) u58 58) u170 170),Z3635,Z613⟩,⟨(R (R Z1011 u28 28) u148 148),Z2366,Z4117,(R (R Z1011 u28 28) u148 148)⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),Z2646,(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R (R Z1311 u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1435,(R u63 (R u56 Z2811 56) 63),(R u65 Z64 65)⟩,⟨Z479,(R u37 Z1911 37),(R (R (R u63 (R (R Z3233 u31 31) u59 59) 63) u64 64) u191 191),Z479⟩,⟨(R u79 Z775 79),Z2217,Z3753,(R u79 Z775 79)⟩,⟨(R u85 Z1103 85),Z2413,(R u85 Z1103 85),(R u85 Z1103 85)⟩⟩,⟨⟨(R u65 Z128 65),(R u32 Z1511 32),(R u57 Z2928 57),(R u65 Z128 65)⟩,⟨(R u78 Z503 78),(R u101 Z1986 101),Z3328,(R u78 Z503 78)⟩,⟨Z897,(R Z2271 u100 100),Z3915,Z897⟩,⟨(R u85 Z1159 85),Z2480,(R u85 Z1159 85),(R u85 Z1159 85)⟩⟩,⟨⟨(R Z189 u100 100),(R (R (R u32 (R (R Z1629 u28 28) u31 31) 32) u64 64) u160 160),Z3052,(R Z189 u100 100)⟩,⟨Z547,(R u57 Z2070 57),Z3501,Z547⟩,⟨(R u27 Z956 27),Z2335,Z4040,(R u27 Z956 27)⟩,⟨Z1235,Z2606,Z1235,Z1235⟩⟩,⟨⟨Z404,Z1810,Z3158,Z404⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),Z2152,Z3644,(R (R (R Z642 u5 5) u14 14) u15 15)⟩,⟨Z1017,(R u78 Z2370 78),Z4126,Z1017⟩,⟨Z1316,Z2656,Z1316,Z1316⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
