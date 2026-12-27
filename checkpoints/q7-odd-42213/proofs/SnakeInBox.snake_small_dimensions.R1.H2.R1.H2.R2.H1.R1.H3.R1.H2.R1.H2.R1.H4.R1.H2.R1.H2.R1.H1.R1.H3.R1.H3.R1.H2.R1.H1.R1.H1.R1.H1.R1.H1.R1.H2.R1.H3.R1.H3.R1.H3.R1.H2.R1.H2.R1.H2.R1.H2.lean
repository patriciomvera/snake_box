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
private def s2590469 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15772336214) (lf 57349) (lf 57349)) (lf 12148056197) (lf 6375989319) (lf 7449927727)) (node (lf 92919001325703) (lf 15906250925) (lf 52232641470535) (lf 68727664771132)) (node (lf 12147925139) (lf 828761849185206420) (lf 12839492374438441861196) (lf 3244331)) (node (lf 12684845205) (lf 14295801989) (lf 1892579) (lf 15771828248))) (node (node (node (lf 1089541) (lf 138555109113976) (lf 1089541) (lf 1089541)) (lf 1035923583015338118) (lf 8781650092566125265038) (lf 1007699)) (node (lf 9731956871) (lf 11879702671) (lf 9076798002144061571270) (lf 999518)) (node (lf 47830433718291) (lf 549472143847866394) (lf 14832804045) (lf 3260747)) (node (lf 12819062927) (lf 1035941177349128326) (lf 135805726957799) (lf 16912769148))) (node (node (lf 7231862348606289805445) (lf 101716168335497) (lf 114912791199888) (lf 1126035161941164210)) (node (lf 7674566190327676371080) (lf 3288670225) (lf 1117015867454570708) (lf 3350935)) (node (lf 18143619768341) (lf 11658900734477227950124) (lf 15101321431) (lf 3342691)) (node (lf 1319065) (lf 1695949) (lf 7047274537) (lf 123157382692916))) (node (node (lf 7305658333200028598407) (lf 1925293) (lf 51132995510293) (lf 2056315)) (node (lf 14161240211) (lf 12550824083) (lf 14832853147) (lf 3178785)) (node (lf 6789122479188201341064) (lf 565315) (lf 141302345490649) (lf 123154966773776)) (node (lf 1466531) (lf 7315628109) (lf 1958123) (lf 1597547)))) (node (node (node (node (lf 548883) (lf 15033262176) (lf 548883) (lf 548883)) (lf 56628003282983) (lf 7449731087) (lf 7449927727)) (node (lf 92919001391241) (lf 12684992653) (lf 51682885648454) (lf 141304224768189)) (node (lf 12147957909) (lf 409622) (lf 139103322218715) (lf 3277117)) (node (lf 12684894357) (lf 6912860231) (lf 129757943185604) (lf 12080930868))) (node (node (lf 2483200005) (lf 26940786663433) (lf 6510223439) (lf 679987)) (node (lf 113811198713999) (lf 16040452263) (lf 9076798002144061472918) (lf 141304157634784)) (node (lf 5838659603) (lf 12819325107) (lf 1826911) (lf 3178845)) (node (lf 855771900466610318) (lf 57179973926980) (lf 9076870068535266394310) (lf 116559507521576))) (node (node (lf 4764803079) (lf 6789194545579406164104) (lf 5704933395) (lf 2039929)) (node (lf 7674638256168252833928) (lf 97318524493969) (lf 1117015867454554264) (lf 3178773)) (node (lf 17593863946260) (lf 12685058221) (lf 1008928926708973774) (lf 3285391)) (node (lf 15100813465) (lf 1695939) (lf 8121032745) (lf 136351522422836))) (node (node (lf 1677795335) (lf 1532067) (lf 50583239688212) (lf 1007707)) (node (lf 46730922074131) (lf 32988906012708) (lf 14698569883) (lf 3326241)) (node (lf 7969822190145161576584) (lf 1614019) (lf 141302345474257) (lf 138548129792016)) (node (lf 29139809902597) (lf 14027432077) (lf 8389501005) (lf 16912449603)))) (node (node (node (node (lf 1335429) (lf 15435915366) (lf 1335429) (lf 1335429)) (lf 6912598055) (lf 16040730831) (lf 7449976913)) (node (lf 95117487743109) (lf 1433647) (lf 423386199232135190) (lf 1153060609606910172)) (node (lf 117110136316053) (lf 136901614280873) (lf 16980353243) (lf 3342661)) (node (lf 990879889287708812) (lf 56630687948871) (lf 129757942939812) (lf 14228414548))) (node (node (lf 10000343173) (lf 468396903785332744) (lf 6510223437) (lf 2023635)) (node (lf 927837190414786694) (lf 1450033) (lf 119311441764505) (lf 3187075)) (node (lf 118207768879251) (lf 1548349) (lf 6510338135) (lf 3162463)) (node (lf 999903581619536014) (lf 57179973926920) (lf 9076870068535266164902) (lf 11275165736))) (node (node (lf 10134560903) (lf 8560118009301034123400) (lf 14430150867) (lf 141303956185273)) (node (lf 1812127763) (lf 1466419) (lf 8255152219) (lf 3326229)) (node (lf 101715094462613) (lf 1135011022429913260) (lf 53332689952801) (lf 83572547584016)) (node (lf 15100813457) (lf 1925339) (lf 16712016041) (lf 14362001475))) (node (node (lf 2751537157) (lf 3288703013) (lf 121510599237781) (lf 16980598971)) (node (lf 46732801155093) (lf 103916265447603) (lf 53332555817045) (lf 3309861)) (node (lf 1269907) (lf 1613893) (lf 9445746397716005191888) (lf 98966247473176)) (node (lf 99517413531813) (lf 15906611405) (lf 16980484301) (lf 126458065109076)))) (node (node (node (node (lf 1597575) (lf 16643981419) (lf 1597575) (lf 1597575)) (lf 127005338443943) (lf 13893165199) (lf 60480388137008)) (node (lf 11610988677) (lf 7449468967) (lf 119311441649815) (lf 1153060608667254972)) (node (lf 117110136283269) (lf 136351858458792) (lf 139103322218701) (lf 3342663)) (node (lf 10805797015) (lf 118211393151111) (lf 495453140528414790) (lf 15436374118))) (node (node (lf 13221601413) (lf 101716168335525) (lf 663569) (lf 2056371)) (node (lf 114910844559503) (lf 3288703017) (lf 136904298930389) (lf 3260675)) (node (lf 14429642899) (lf 4094074925) (lf 12913153249393756520526) (lf 3342687)) (node (lf 53328528744465) (lf 647235) (lf 860263) (lf 12080144436))) (node (node (lf 13355835527) (lf 10994736881380318609442) (lf 14430134419) (lf 1153058410315186360)) (node (lf 12013707411) (lf 483379) (lf 4501428942933745877018) (lf 3293463)) (node (lf 119307280490633) (lf 491552) (lf 53332622835744) (lf 9664225296)) (node (lf 417827) (lf 6241787981) (lf 909419) (lf 15435874371))) (node (node (lf 2751668233) (lf 7315234853) (lf 972894631594852500) (lf 68727731888189)) (node (lf 10182981059645083369476) (lf 103916265447573) (lf 68725987057749) (lf 3309863)) (node (lf 14698373275) (lf 46734412128261) (lf 9445746397715736690848) (lf 117657945423896)) (node (lf 12148088997) (lf 1695823) (lf 1135037413930401964) (lf 138552693194836))))) (node (node (node (node (node (lf 155653) (lf 136353804124246) (lf 155653) (lf 155653)) (lf 6641602578041397330052) (lf 7449731143) (lf 909391)) (node (lf 84122371432581) (lf 12684992677) (lf 52232641470487) (lf 68726725247036)) (node (lf 14295408787) (lf 846776247694688404) (lf 12839492372788973043788) (lf 3260715)) (node (lf 12684845197) (lf 954875284410613892) (lf 15906709701) (lf 136349643374616))) (node (node (lf 1409359877) (lf 1384489) (lf 1712209) (lf 1007667)) (node (lf 113809185431687) (lf 16040468655) (lf 8191327264458147414166) (lf 901214)) (node (lf 1677910023) (lf 12819341499) (lf 16980353237) (lf 3293515)) (node (lf 14966546575) (lf 5436399685) (lf 131407277777095) (lf 98967321215016))) (node (node (lf 1105927) (lf 128104984289445) (lf 1728595) (lf 16712130791)) (node (lf 7674638247921714299016) (lf 401449) (lf 1008925627905638552) (lf 3211529)) (node (lf 13745439023113) (lf 12685107381) (lf 15101321423) (lf 3178861)) (node (lf 1319057) (lf 1679555) (lf 991337) (lf 126455917625396))) (node (node (lf 1122313) (lf 1433763) (lf 50583239802948) (lf 1024123)) (node (lf 7748434236364146507923) (lf 837768498751226002) (lf 14967070931) (lf 3211553)) (node (lf 7969714099905612644488) (lf 581699) (lf 123710025179297) (lf 126453501706256)) (node (lf 1859747) (lf 14027432133) (lf 1925347) (lf 1925315)))) (node (node (node (node (lf 9518817198302440767492) (lf 15772418144) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 2751782919) (lf 4058707078566841466894) (lf 131407143362735)) (node (lf 756683911430455428) (lf 15906349229) (lf 51682885648406) (lf 139105067180253)) (node (lf 14295441557) (lf 3355754518) (lf 15101305051) (lf 3350935)) (node (lf 12684796045) (lf 6912925767) (lf 129757943185572) (lf 548899))) (node (node (lf 4630683653) (lf 26940786647049) (lf 5436465169) (lf 67076786634802)) (node (lf 11745222791) (lf 12819226767) (lf 9076798001593970114710) (lf 17249042656)) (node (lf 5838659591) (lf 12819325083) (lf 53332690034775) (lf 3277149)) (node (lf 999887088542466190) (lf 43985163288584) (lf 9076870068535266394278) (lf 117659019165736))) (node (node (lf 2617434119) (lf 8560118009301034123428) (lf 6107619411) (lf 141303956299961)) (node (lf 1204243) (lf 97318390276241) (lf 1794139) (lf 3227925)) (node (lf 13745371906056) (lf 139100905971885) (lf 1843297) (lf 3252619)) (node (lf 15100813457) (lf 1794255) (lf 16712016103) (lf 138550545711156))) (node (node (lf 2751537159) (lf 1925307) (lf 121510330785989) (lf 1007675)) (node (lf 46732801122323) (lf 32988906012692) (lf 16846119067) (lf 3178789)) (node (lf 7969822190145161560200) (lf 1630403) (lf 141302345474209) (lf 10200834072)) (node (lf 29140078338053) (lf 14832738501) (lf 8389500973) (lf 16913031292)))) (node (node (node (node (lf 1597573) (lf 15772467302) (lf 1597573) (lf 1597573)) (lf 6912532487) (lf 14027448463) (lf 7449976881)) (node (lf 11611021453) (lf 3288719399) (lf 119311441748167) (lf 1153060609606910140)) (node (lf 12147925125) (lf 136901614280857) (lf 123709890928845) (lf 3211591)) (node (lf 990895282853200020) (lf 56630687883271) (lf 1892455) (lf 14362001443))) (node (node (lf 11074084997) (lf 468400752277372936) (lf 5436448785) (lf 2023603)) (node (lf 26940249612297) (lf 3288719401) (lf 136904298930391) (lf 3195139)) (node (lf 10268893319) (lf 4094124085) (lf 6510338127) (lf 3211615)) (node (lf 999903581216882830) (lf 57179973910536) (lf 9076870067985174806694) (lf 15771959336))) (node (node (lf 11208302727) (lf 8560118009301034107016) (lf 14698586323) (lf 141303956054201)) (node (lf 5570224147) (lf 434227) (lf 6376087635) (lf 3211543)) (node (lf 101715094462601) (lf 12819316910) (lf 53332555735073) (lf 10939924496)) (node (lf 123705863905425) (lf 1053962173398220994) (lf 136355080093864) (lf 14362894422))) (node (node (lf 22541666230281) (lf 4094042157) (lf 119311307415701) (lf 16846119099)) (node (lf 46732801122309) (lf 101716973740197) (lf 68725987057755) (lf 3326245)) (node (lf 1532059) (lf 5704884293) (lf 8302034753247350751392) (lf 10201096216)) (node (lf 95119098552453) (lf 14832738445) (lf 16980484269) (lf 14227955796)))) (node (node (node (node (lf 1335443) (lf 16644923512) (lf 1335443) (lf 1335443)) (lf 127004935774343) (lf 16040845519) (lf 60480119504944)) (node (lf 13758472325) (lf 495422350444249102) (lf 135804250415255) (lf 8255299679)) (node (lf 7822230218758660702340) (lf 136351858360472) (lf 15101305037) (lf 3162443)) (node (lf 14966595727) (lf 127007486173319) (lf 495453140528414758) (lf 1335403))) (node (node (lf 11074183301) (lf 92919941079177) (lf 123709085573265) (lf 1859795)) (node (lf 114908697043081) (lf 3288703017) (lf 123709622493337) (lf 3293443)) (node (lf 14429642887) (lf 8389107765) (lf 123710025195735) (lf 3162467)) (node (lf 6509830169) (lf 745551) (lf 7047274537) (lf 13087703092))) (node (node (lf 11208417415) (lf 1433773) (lf 14698569875) (lf 1153058410315055288)) (node (lf 10403111059) (lf 417811) (lf 14967087323) (lf 3326231)) (node (lf 119309428007061) (lf 393248) (lf 53332488618016) (lf 13087408144)) (node (lf 811043) (lf 7315529805) (lf 876643) (lf 15436636262))) (node (node (lf 79790579942186610048679940) (lf 7315365933) (lf 990909030104334484) (lf 68726792364093)) (node (lf 10268876947) (lf 101716973625493) (lf 68725987057741) (lf 3326247)) (node (lf 14698111123) (lf 11953868503918561476612) (lf 9445746396616225063072) (lf 123155503644696)) (node (lf 11342749829) (lf 5436465223) (lf 1957999) (lf 123159664394326))))) (node (node (node (node (node (lf 548869) (lf 138552827412566) (lf 548869) (lf 548869)) (lf 1368103) (lf 5302181903) (lf 909359)) (node (lf 92918464454789) (lf 11611185293) (lf 47834326425623) (lf 141304224768237)) (node (lf 117110136283283) (lf 846777897163456660) (lf 12839492374438441812044) (lf 3309867)) (node (lf 14832328845) (lf 1630279) (lf 15906709669) (lf 138548666662936))) (node (node (lf 2483101701) (lf 26940786663461) (lf 6510223439) (lf 811091)) (node (lf 11745239183) (lf 12819226791) (lf 9076798002144061571222) (lf 141304224751841)) (node (lf 47830433718279) (lf 12685107379) (lf 16980353229) (lf 3342667)) (node (lf 14966841499) (lf 4765294601) (lf 128108608413863) (lf 11274838056))) (node (node (lf 1543577607) (lf 128105521225897) (lf 5839167571) (lf 16712130775)) (node (lf 7674638256168252850316) (lf 3288670225) (lf 1117012018962530456) (lf 3260681)) (node (lf 18143619768329) (lf 139100906021045) (lf 14967070935) (lf 3309933)) (node (lf 1843361) (lf 1794253) (lf 8121032745) (lf 12080472116))) (node (node (lf 1140924423) (lf 1532079) (lf 50583239802900) (lf 8389615707)) (node (lf 1220629) (lf 1482805) (lf 16846151899) (lf 3244321)) (node (lf 7969822190145161576596) (lf 680003) (lf 123709890961617) (lf 15771762704)) (node (lf 1351717) (lf 14832771277) (lf 2056427) (lf 16643981379)))) (node (node (node (node (lf 1106053) (lf 136354475212896) (lf 1106053) (lf 1106053)) (lf 6912548903) (lf 14027448519) (lf 131407344877742)) (node (lf 756688309476966532) (lf 15906218125) (lf 47834259308566) (lf 141304224653533)) (node (lf 99516071190661) (lf 311318) (lf 139103053766869) (lf 3178821)) (node (lf 14832607373) (lf 5839052807) (lf 127558517031076) (lf 1335363))) (node (node (lf 4630814725) (lf 216195324652584968) (lf 6510223437) (lf 2056439)) (node (lf 13892706439) (lf 16040583343) (lf 123709622509781) (lf 17249009888)) (node (lf 10256777027746147745798) (lf 12550824091) (lf 6510338139) (lf 3293533)) (node (lf 999903581619568790) (lf 468418346409820168) (lf 8781695141208057757862) (lf 123156577386536))) (node (node (lf 4764917767) (lf 8560081976655523119240) (lf 5839151123) (lf 136905775325369)) (node (lf 1543675923) (lf 97318457409704) (lf 6376104027) (lf 3277077)) (node (lf 17593863946248) (lf 16980091061) (lf 53332690051153) (lf 3187075)) (node (lf 10805780625) (lf 1925327) (lf 15638257833) (lf 14227767363))) (node (node (lf 22541666164741) (lf 1053944579064430754) (lf 117112149942421) (lf 8255135803)) (node (lf 29138736029701) (lf 29140413874196) (lf 9224371956933029675162) (lf 3195173)) (node (lf 155035032051730) (lf 1728707) (lf 141302345441489) (lf 10939990040)) (node (lf 10773096719422698307588) (lf 15906480325) (lf 7315497005) (lf 117661971955796)))) (node (node (node (node (lf 1204359) (lf 136354877866086) (lf 1204359) (lf 1204359)) (lf 88859811084653856798556166) (lf 14966972615) (lf 7449747505)) (node (lf 13758505101) (lf 7449485359) (lf 122610110881991) (lf 1153060609606779068)) (node (lf 14295408773) (lf 136901614182553) (lf 139103322218709) (lf 3227975)) (node (lf 990895282853200012) (lf 98531217821735768159698950) (lf 56631493189671) (lf 14362632278))) (node (node (lf 13221568645) (lf 468400752277356552) (lf 794705) (lf 2056419)) (node (lf 114908697059469) (lf 3288719401) (lf 123709622509721) (lf 3227907)) (node (lf 14429659287) (lf 8389107771) (lf 6376087639) (lf 3293535)) (node (lf 1318945) (lf 647245) (lf 1908841) (lf 136350717116456))) (node (node (lf 13355786375) (lf 385069) (lf 14295916691) (lf 136904835801273)) (node (lf 10134659219) (lf 3959857203) (lf 8255168603) (lf 3227927)) (node (lf 119307280507017) (lf 4094042145) (lf 53332622934096) (lf 92368640737296)) (node (lf 303139) (lf 1679437) (lf 1925227) (lf 15033172035))) (node (node (lf 1677860873) (lf 7315267629) (lf 990910679573217476) (lf 1135045110511911098)) (node (lf 10182836929063844724740) (lf 101716973740181) (lf 68725718605909) (lf 3211559)) (node (lf 1794203) (lf 5167947781) (lf 9445746397716005191840) (lf 13087473688)) (node (lf 11611218085) (lf 15906480269) (lf 15906480301) (lf 15772319828)))) (node (node (node (node (lf 1597587) (lf 16912449643) (lf 1597587) (lf 1597587)) (lf 127005338427527) (lf 14966972559) (lf 59380607877168)) (node (lf 13758734477) (lf 11879702695) (lf 118211661586583) (lf 8188182622)) (node (lf 1237015) (lf 4094124083) (lf 16980386013) (lf 3195211)) (node (lf 10403111055) (lf 127008023044231) (lf 468430992672604198) (lf 1925283))) (node (node (lf 13221666949) (lf 101716705222823) (lf 123709085556881) (lf 1859763)) (node (lf 114909770817673) (lf 3288702993) (lf 136903762026649) (lf 3318163)) (node (lf 963853893275631750) (lf 8389107757) (lf 15101321435) (lf 3228003)) (node (lf 6509830161) (lf 745539) (lf 8121032807) (lf 116560312827956))) (node (node (lf 13355901063) (lf 1417379) (lf 8043744303020015894674) (lf 1121531562716496056)) (node (lf 12013723795) (lf 12550840499) (lf 14832853203) (lf 3195163)) (node (lf 119309428072601) (lf 4026925088) (lf 141302345490653) (lf 116557896908816)) (node (lf 1351843) (lf 6241755205) (lf 1007723) (lf 876611))) (node (node (lf 84122371432583) (lf 11879686309) (lf 990910679573102740) (lf 68727664902236)) (node (lf 99516071190675) (lf 846777897163571364) (lf 68725718556749) (lf 3162411)) (node (lf 12684894363) (lf 14295867589) (lf 1859683) (lf 126454038577176)) (node (lf 99517413499013) (lf 6376005711) (lf 909415) (lf 126458199326806))))) (node (node (node (node (node (lf 548871) (lf 126458870415456) (lf 548871) (lf 548871)) (lf 3154452519) (lf 7449862223) (lf 7449927759)) (node (lf 92919001325701) (lf 15906218149) (lf 52232641372183) (lf 141304224768221)) (node (lf 10268876933) (lf 409638) (lf 123709890978005) (lf 3326251)) (node (lf 14832607387) (lf 5839118407) (lf 15906414757) (lf 11275624488))) (node (node (lf 4630585349) (lf 22542605918217) (lf 663631) (lf 811059)) (node (lf 13892722831) (lf 11745419407) (lf 9076770979996205891734) (lf 17249042680)) (node (lf 5838675991) (lf 12685107355) (lf 9298167940976811344076) (lf 3277139)) (node (lf 14966841487) (lf 5436383241) (lf 127008828350631) (lf 13087604776))) (node (node (lf 2617319431) (lf 128105521160329) (lf 6107603027) (lf 16577781975)) (node (lf 7674638256168252850312) (lf 401425) (lf 1117015867454570648) (lf 3326217)) (node (lf 18143619751945) (lf 16980091067) (lf 14967038159) (lf 3342701)) (node (lf 10805780625) (lf 1925325) (lf 860201) (lf 15772057652))) (node (node (lf 22541666164743) (lf 1925295) (lf 46734747664404) (lf 8389615675)) (node (lf 29138736029715) (lf 33538661720085) (lf 14967070875) (lf 3293473)) (node (lf 7969822186296669536392) (lf 811075) (lf 123709890961569) (lf 136349106503696)) (node (lf 29140078370853) (lf 15906513101) (lf 1941613) (lf 16644595832)))) (node (node (node (node (lf 1204357) (lf 138553498501216) (lf 1204357) (lf 1204357)) (lf 56627600613383) (lf 14966989007) (lf 131407344681134)) (node (lf 9731940485) (lf 8707709976289488437388) (lf 51682885550102) (lf 141304224653501)) (node (lf 117108257235077) (lf 101716973658265) (lf 14832853205) (lf 3227973)) (node (lf 846764701211852940) (lf 6912794631) (lf 129757540286628) (lf 1597603))) (node (node (lf 9463472261) (lf 468400752277372964) (lf 663629) (lf 2023651)) (node (lf 13892968591) (lf 16040452239) (lf 136903762043093) (lf 3162371)) (node (lf 10268893331) (lf 16845856923) (lf 53332690001999) (lf 3342685)) (node (lf 999903581619568782) (lf 57179302821896) (lf 9076843046387410583718) (lf 126455112319016))) (node (node (lf 4765048839) (lf 8560118005452542083208) (lf 102157552558725185994768402) (lf 141303956185305)) (node (lf 1812111379) (lf 97318457409680) (lf 6241869907) (lf 3293461)) (node (lf 17593863929864) (lf 16980091053) (lf 53332690051105) (lf 3219847)) (node (lf 15100813465) (lf 1794243) (lf 136904835915945) (lf 14228676692))) (node (node (lf 1677795333) (lf 1417261) (lf 121510599237829) (lf 16980599003)) (node (lf 46730922074117) (lf 32988905898004) (lf 1810525) (lf 3227941)) (node (lf 155037179535378) (lf 1859779) (lf 141302345441441) (lf 92369177608216)) (node (lf 10773132750418740527108) (lf 13758931085) (lf 13429788191944845393964) (lf 123159530176596)))) (node (node (node (node (lf 1335431) (lf 138553901154406) (lf 1335431) (lf 1335431)) (lf 96218610196615) (lf 16040714439) (lf 60480388137040)) (node (lf 112711552868493) (lf 3154436111) (lf 135804250415303) (lf 1139548160517701820)) (node (lf 14295670933) (lf 101716906541208) (lf 15101305045) (lf 3293511)) (node (lf 990895282853150860) (lf 127008023109831) (lf 61029808136231) (lf 15033720928))) (node (node (lf 11074117765) (lf 97318121824421) (lf 6510223377) (lf 2056403)) (node (lf 114908697059465) (lf 401455) (lf 136903762043033) (lf 3252619)) (node (lf 118207768879239) (lf 68723570860085) (lf 6376054863) (lf 3318163)) (node (lf 2214797329) (lf 630851) (lf 8121032807) (lf 138549740404776))) (node (node (lf 11208351879) (lf 483373) (lf 14698602707) (lf 1153058410315186392)) (node (lf 10403094675) (lf 3557187603) (lf 6376087579) (lf 3277079)) (node (lf 119309428007063) (lf 491568) (lf 53332622934048) (lf 98965710602256)) (node (lf 319523) (lf 5436448837) (lf 893035) (lf 15033983072))) (node (node (lf 2751602697) (lf 4094009381) (lf 990910679573217428) (lf 2072701)) (node (lf 10182981044251920580612) (lf 103916265447589) (lf 53332555767885) (lf 3227943)) (node (lf 14698111123) (lf 5704818693) (lf 9445746397716005126304) (lf 116558433779736)) (node (lf 99517145063557) (lf 8707854109071898083468) (lf 139104127393965) (lf 136353669906516)))) (node (node (node (node (lf 873787397950718084) (lf 16913358972) (lf 873787397950718084) (lf 873787397950718084)) (lf 783718705347707014) (lf 16040714383) (lf 1007715)) (node (lf 918828891648401540) (lf 12819243183) (lf 122609976533143) (lf 999534)) (node (lf 1677910035) (lf 8254890043) (lf 139103053717709) (lf 3244363)) (node (lf 14966546583) (lf 963883583311200390) (lf 495453140528185382) (lf 16644333688))) (node (node (lf 13221798021) (lf 128104984289447) (lf 123159329751244) (lf 1728691)) (node (lf 6493974569610265067656) (lf 401453) (lf 136904298930329) (lf 3326211)) (node (lf 1253401) (lf 68723570810925) (lf 123710025162959) (lf 3309923)) (node (lf 1297089471455625232) (lf 12175328519692063703106) (lf 66527500754985) (lf 117659824472116))) (node (node (lf 13356032135) (lf 1532077) (lf 1744981) (lf 1153058409375531192)) (node (lf 12013756563) (lf 12148170899) (lf 16846135515) (lf 3293467)) (node (lf 119309428007049) (lf 1597507) (lf 123710025179345) (lf 117657408552976)) (node (lf 1368227) (lf 7315497029) (lf 1941739) (lf 1925187))) (node (node (lf 92918464454791) (lf 12685025453) (lf 1761367) (lf 68727664902204)) (node (lf 117108257235091) (lf 846777897163571348) (lf 12839366271999406669900) (lf 3195179)) (node (lf 10403094669) (lf 13758931077) (lf 13060772241828601151522) (lf 10201423896)) (node (lf 12148121765) (lf 7449747535) (lf 7449927759) (lf 14362173526))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1a5a411c38b0911 0x3c40a448258a46 0x44c0fb8304904f 0x20ae33186a09053) (w 0x63a416c4450915 0x118a417c283050a 0x1a82418c67d0c42 0x17421048338c42)) (q (w 0xa7c15185430362 0x20de1f7809e906b 0xb4c41cc0f105d5 0x19c036800a9077) (w 0x20fe1038306907b 0x1bac38081ed04b2 0x1abc35a86b10d6e 0x18f42d548418016))) (q (q (w 0x49c0a448438c66 0x211e2fe869e908b 0xc22424c0750299 0x14f41e9484b8c46) (w 0x18a4245484d8a86 0xf4081801e909f 0x11da428c47508ee 0x215634888538c6e)) (q (w 0x119242bc2d30611 0x43400f4859888a 0x4040c7485b81fa 0x4cc00f485d82e2) (w 0x18c4254485f825e 0x18b434844a38946 0x21860e481688953 0x1c72431c11108ed)))) (q (q (q (w 0x12ec3d648658e9e 0x111424448678f52 0xc3c18987b490d3 0x21b60e4816290d7) (w 0x1a72437c5410949 0x21ce24488718c42 0x21ac3d183150f91 0x21de10d806090eb)) (q (w 0x6a236ec74f0db9 0x18cc17f48798382 0x21f6369812c90f7 0x6aa14bc297060d) (w 0xb4c176487f8382 0x1af635e86d89103 0x1c8a36cc6390d25 0x9641df87050e6e))) (q (q (w 0x221616f82fe9107 0x21ca443c105003d 0x1a52202c4050812 0x1b0438344098662) (w 0x114423b470784b2 0x2226419848890e7 0x58a445c34d0d29 0x1d2c36a488d8382)) (q (w 0x42408587bc8dab 0x22462918476911f 0x224e287852107a5 0x7a36dc6c10db5) (w 0x119a3f3c79f0fce 0x5c400f4895888a 0x226627c8784912f 0x93a44dc3110cb1))))) (q (q (q (q (w 0x128a44ec1dd03be 0x19a4350489f8a82 0x228e33784ec9143 0x119a452c51107a5) (w 0x1c1412c48a78c52 0x22a62fe86a28e0b 0xf4a455c51d1115 0x1054456c4db07d6)) (q (w 0x13b2457c5790af6 0x122a458c45b02ee 0x1f4c42f48b39066 0x214242fc1350f2a) (w 0x46444348519126 0x43c07f801e910f 0x22d6161835a9127 0x11e245bc5e70b15))) (q (q (w 0x22b423b48b98702 0x19d2449c89308f2 0x22b6133826509ca 0x224e22888930949) (w 0x190245dc6630d01 0x4c423b82e30d0e 0x224e228889302a2 0x17e245ec33b1175)) (q (w 0x139c2a448bf87da 0x6c40d4841509cf 0x190434384769183 0x19ce33986409187) (w 0x6c2462c62905d5 0xcec34048c7836a 0x232e29884889193 0xe7c428c45110a1)))) (q (q (q (w 0x233602f81df06d6 0x188c35048cf8f02 0x14c4469c30711a3 0x1de41cb88ce91ab) (w 0x6c2467c20511aa 0x6f42ac48d78386 0x236e10288d491b3 0x1ad246ec2d3060d)) (q (w 0x2c38088df8e96 0x238e1b8858891c3 0x16242c682870bf1 0xa04143825291cb) (w 0xd2c13648e78bf2 0x23ae2f3861c91d3 0x1de2474c34511d1 0x233e46784af11b6))) (q (q (w 0x1c7a476c3850751 0x237e1df800b11be 0x19fa477c1710365 0x81418548f18676) (w 0x23d61c088e491e7 0xeaa47bc2d305d1 0x171c1d448f980c6 0x232a47ec76f11f7)) (q (w 0xdc423148ff888a 0xe1447f87769203 0x5d42764903919e 0x5d428884ec920b) (w 0xf4c22b866f120f 0x1de41cb878106d6 0x17c42c449099206 0x17c42c5490b86e2)))))) (q (q (q (q (q (w 0x23ec3b78239121b 0x190c1c284930cba 0x190247dc5a70b4a 0x9b4487c2e10ce2) (w 0x162c1bf81f5003e 0x864488c5f10b12 0x17c0ef864306d6 0x23f42d285a70f02)) (q (w 0xe14484890b11f6 0x240c3bc85a70b4a 0xd3c13648fb886a 0x24260cb88fd868e) (w 0xfda452c5251149 0x7c485c5f7007a 0x5cc06b83d304da 0x23f40cb819502ea))) (q (q (w 0x19bc4584913914a 0x25404783d3003e 0x162a489c8a51226 0xec147491583f2) (w 0x19c406b826d003e 0x2e434b8197032a 0x244c21f83e707d2 0x77c15380b111fa)) (q (w 0xcac1a940b9914a 0x1afa489c1b10356 0xb7c07146bf8d82 0x163414088be8d83) (w 0xc440fc858b04a6 0x245e0728468917f 0x1e0445f88bd0ee1 0x24663bb878509f2)))) (q (q (q (w 0x246245bc8b70cf9 0x19f248cc38511f2 0x124c17086410cc2 0x179c32e826d003e) (w 0x162411c81f503f6 0xdac48c83710b1a 0x13e43c0805f03be 0x19f248cc7770f0a)) (q (w 0x10d448c491b8bce 0x169c2d286430432 0x87a48cc8cf0ef2 0x247e02f891d83be) (w 0x240e47d89031232 0x118c232837701e9 0x1b24183862905b6 0xcd412c86fd0d62))) (q (q (w 0x13e433e868104f6 0x240c14888bd0cc6 0x13e43bf876b040a 0x23ec46787770f0a) (w 0x238e47184628ed7 0x221247dc2f3062d 0x20a400f88858202 0x2466294882a9207)) (q (w 0x1552490c6630cf9 0x1dac2948923886a 0x7c0898196924b 0x6a41e98171012a) (w 0xd6c3a881b50a8a 0xa9c15282c311b2 0xd34188821f0ede 0x17c0ef836b0ee2))))) (q (q (q (q (w 0x127c20a85290f02 0x81446e48d9886a 0x125432e88d9124f 0x249427c878509de) (w 0x1ddc32185a50ed6 0x1dac20a839f119e 0x19023b5c05f06d6 0x17dc13648cf8cde)) (q (w 0x1a54337867107a6 0x236645288fd0d32 0xf4a492c623060d 0x10d42ac49298be2) (w 0x24b6161835c9257 0x156a497c36b073d 0x49c1864931886a 0x24d625786569267))) (q (q (w 0xcec49bc1bb06b1 0x24ee19d83589273 0x87a49ec1c3018d 0xd7249fc29d047a) (w 0x23743df49418676 0x77c10f83111287 0xb0c1194945840a 0x1e44a4c5c7128f)) (q (w 0x171c21a83b09297 0x1eac4a7c079129b 0x17c1c289450432 0x2546093848e928b) (w 0x25424a9c2d30615 0x17ac33f49518a62 0x251646d894492ab 0x1ef24abc5c70465)))) (q (q (q (w 0x2566102831111ba 0x25224adc1c30359 0x1ea44aec079040a 0x190c4a2893512b2) (w 0x19624a2c76b0b4a 0x25142d289598c86 0x196411c88b6928b 0x169c2d286430cc6)) (q (w 0xcec41d495f89f2 0x1adc35a800a92c3 0x188c0f288b692c7 0x13e419d82eb05de) (w 0x1dac07885a70b4a 0x259e314846492cb 0x13ac071496985da 0x804320801f0cea))) (q (q (w 0x99c13282f305f6 0x19dc0ef821f062e 0x6ec0a744eb8cb2 0x179c275858a92d7) (w 0x20c2275c6630cfa 0x162c2c685e706e2 0x126427c84ea92db 0xdac32b84c30926)) (q (w 0x117c2d3854b0c86 0x17c2d2894512be 0x25160dd88b489d7 0x6ec46a88b50f55) (w 0x19ce22b867292bf 0x1aaa4b7c3df0cf9 0x25ce2a589718cee 0xbfc41482df003d))))))) (q (q (q (q (q (q (w 0x25d610c826c9053 0x6524bbc97309d5 0x3c4440497982e6 0x2386470825892f7) (w 0x156a4bec0790761 0x3c44b4497f886e 0x3c431182ea92d3 0x1e8c4c0c8c90676)) (q (w 0x261616982ea9307 0x13e44c049878676 0x262e21a83a89313 0xc1a4c6c70104b1) (w 0x1e41d746278c4e 0x1c7e38f83be931f 0x26461a4834304d9 0x1a024c9c3111052))) (q (q (w 0x265e23189958c42 0x266644586390605 0x7c1368459121d 0xe0a487c1fb03ea) (w 0xa0c101499b807e 0xe0c1f5869905ee 0x23ea4cec589007e 0x77c4ce48fb8472)) (q (w 0x19024cec23908be 0x17c41e9866f11f6 0x19641b5899d0bbe 0x169432186570926) (w 0x53a4cec3970b4e 0x234061499f81e2 0x162401f83e307de 0x252c1ad82c70eaa)))) (q (q (q (w 0xf4c10f82a7053a 0xdac32085e50cde 0x169402f81df0c86 0x6ec47d83970b4e) (w 0x26863b582050472 0x116400f803f0b11 0x17c0ef836b1342 0x24a24d0c5a70b4a)) (q (w 0x177c342864108ae 0x190c1b588fb1342 0x23ee4ce83970b4e 0x6cc2c4803f112d) (w 0x1d52494c6410d0a 0xc1a46bc2c711ae 0xa9c152892905a2 0x24a610281df043e))) (q (q (w 0x24a24d0c2c706b5 0x197424c8493092a 0x169c4ce88fb0c86 0x23ee1b5805f0b4a) (w 0xf1c2ef83830b11 0x77c321836b121e 0x117c2d385a500be 0x23ee47d81fb0432)) (q (w 0x1902487c0f105d9 0xc1a344c2fd0d12 0x1a24494c2d1040a 0x70c05c89128d13) (w 0x37e06f82e28173 0x13b4320832d04d9 0xf4c34686850be6 0x17c488c9110b16))))) (q (q (q (q (w 0x16942d3821906d6 0x37c4ad499d83be 0x17943b283530c82 0x864344899d04d6) (w 0x6ec4d081df0b4e 0x197424a84990926 0x124e32185a5072e 0xdac2c585df1221)) (q (w 0x1f1c48683d28d13 0x115c1b5820511ba 0x169402f81df0d12 0x1a2610c83970b4e) (w 0xf4a488c1bb0ab1 0x162c48685df0a8a 0xdac24983110d12 0x169447d83970b4e))) (q (q (w 0x1f1a249c76b0c86 0x124c44d88d911ba 0x77c321836b0432 0x124e1cb85a5040a) (w 0x209c1ad811d11ad 0x70c4d087548d13 0x23c0cb48d78362 0x44c3aa81c311f7)) (q (w 0x4e41ad801f058e 0x1a243d1834d11ae 0x22941b581bb1296 0xa94488852906d6) (w 0x252c3d9821f054e 0xe5c02f820503be 0x10fc0644689886a 0x124c344876a914b)))) (q (q (q (w 0x1e403a87548927 0x235e2f9858a8d13 0x118a4adc37108cd 0x1abc005499d89ee) (w 0xc4448146af8d62 0xc4446e87ca8d63 0x1aac4a586590f6e 0x1694102854b0c86)) (q (w 0x124e3b589770926 0xe14481c1270919 0x124c40284450ed6 0x256e4ad858c92ef) (w 0x268e1c284451205 0x81418384f912cd 0x264c10f496792ee 0x1884471499383be))) (q (q (w 0x238e34186810bce 0x2c4d2c1230299 0x1c0435b86b5107a 0x238c19e833504b2) (w 0x1ffc3c987d109f2 0xa4410c87ab0376 0x39407480ef1326 0x20044b287bf12ce)) (q (w 0x169402f836b1346 0x25dc249876b0b4e 0x1ade0dd88448d6b 0x5d41e9470181e2) (w 0x20f64a587aa8f27 0x238e10288d50f7d 0x238c1a686b112bd 0x8140ef836b124e)))))) (q (q (q (q (q (w 0x1dac24986b500be 0x1ad60ef893e8927 0x1ea241ec3971079 0x24bc49a88e39296) (w 0x124c02f8205107a 0x23543b585a50c86 0x53a41ec2050432 0xe5c46c493f81da)) (q (w 0x152c1b587f50986 0x124c32b883d03be 0x1d7a46cc5a50c86 0x10341ad82c7127a) (w 0x12bc49781bb0832 0x236c3b5805f11b2 0x1964120823d0cae 0x20f448f85a50c86))) (q (q (w 0x124c49387bc847b 0x20f418888e2907b 0x2366249876b040a 0x1ea43ae82190171) (w 0x125424c82c3058e 0x23543f6835b072e 0x1fd40dd88d90cba 0x8142a5864306d6)) (q (w 0x124c3b585a500be 0x14c410289428173 0x24f6277847691b3 0x250e171826b07a5) (w 0x11dc1f580dd0a1a 0x1902461c4791186 0x1a1c28f850d1286 0x35400f803d08ea)))) (q (q (q (w 0x12bc22884a51186 0x77c321836b072e 0x14a446c85a700be 0x230e0dd892a8d0f) (w 0x156246cc8d51001 0x1a1c46149438c2a 0x8f63b5823d0172 0x20a2343c4af1199)) (q (w 0x77c10c831111d2 0xfac28683d29053 0x12bc228847908ee 0x257a466c36b073e) (w 0x1daa466c8cd072e 0x1ecc466495d92ba 0x77c02f8887040a 0x12bc46c48cd86d6))) (q (q (w 0x233418888290cba 0x2e411e888712ba 0x8140ef864306d6 0x2e63b585a500be) (w 0x12bc1cf83cd1325 0x190c10c83110cba 0x77c02f88870b4a 0x18a4185423d86d6)) (q (w 0x49c1c28887891a 0x197425788cd8f56 0x1dac2d282050c86 0x49c44348d9847a) (w 0xdac1cb8850910f 0x23343d9805f03be 0x1edc27588d90ca6 0x2e411e876b040a))))) (q (q (q (q (w 0x8f61c0858c8173 0x2e2275c6290919 0x264435840b992ba 0xdac47181df0432) (w 0x1fd43b5805f040a 0x250205cc4930172 0x2e441e44938586 0x20f602f892e8d63)) (q (w 0xe7a428c1710325 0x188c34048cd8832 0x1a1c41e48d985d6 0x20f608e830a8d0f) (w 0x65c0c9808f112d 0x156244bc47308de 0xe0423d48e3886e 0x25761c0847c9283))) (q (q (w 0x81449388870f7d 0xe5c05c876b070a 0x249c3e386868ed7 0x2e6358876b0172) (w 0x23543df83971125 0x1f2c3e3821f04ca 0x197432b8313062a 0x190c0ef8205097a)) (q (w 0x169c2d2805f06d6 0x25421f46878172 0x734358c0bf018e 0x18c03b87570ed7) (w 0x23543df83971292 0x21d435a821f054e 0x77c1028313062a 0x2e42a5805f0c92)))) (q (q (q (w 0x1ef447f87be910f 0x197425b8687070a 0x2e42d28643110e 0x224e0e380c68d0f) (w 0x252403180770ebe 0xa7425b88d50f56 0xf341028829123a 0x12dc1cf8419081a)) (q (w 0x216c2d286430cba 0xdac05c805f03be 0x20a446d88049053 0x221c32e84b70d0e) (w 0x1a1e05c85a50c86 0x1eac3af80771291 0x216e25e865c9053 0x64a343c9270d0d))) (q (q (w 0x7040b2488782ea 0x252606b81aa91b7 0x6c24afc0e508c9 0xc5442d49658382) (w 0x25de22884a492cf 0xcbe197832d0c81 0x264e2f5833f0cfd 0x21961df88650e65)) (q (w 0x6aa1a8c32706a1 0x13e449849a382e2 0x26a6160835c934f 0x23324d5c4f90ab5) (w 0xc4c32e48cd86d6 0x26be0de855a935b 0x1a1a4d8c2010601 0xc5432c497392e6)))))))) (q (q (q (q (q (q (q (w 0x190c0ef821f1367 0x25cc05c85a500be 0x26d625e8656843f 0x17e4472899b0b15) (w 0x19dc1b5839f0782 0x266e4da805f08fe 0x266c3f684b70cad 0x23fc414499b936a)) (q (w 0x12dc0ae815f018e 0x12dc1cf840d0cb2 0x195c1b583850c86 0x17c4cd82a7040a) (w 0x96c133829d0432 0x169c05c8973043e 0x2e634386430b4a 0x6c40d684190f25))) (q (q (w 0x15ca10fc36b109a 0x1e44ab439f8a82 0x169e31084668b4b 0x1634343c3ed0b15) (w 0x20a625f89ac8f27 0x10544abc40d0ae5 0x1e411949738a2e 0x26d622884789337)) (q (w 0x130a4dbc4af0cb9 0x18942cc49b9872e 0xbf24dec48d1377 0x18b431986930b0a) (w 0xbf24dfc65f0cb6 0xa04349863904fa 0x270621c83b08503 0x1a724e1c0a5018d)))) (q (q (q (w 0x12e432d49c58bfa 0x172c2c085ae938f 0x14fc25049c98c86 0x190c2e586589397) (w 0x273e20b860e939b 0x220a4e8c285032d 0x1672303c6070c12 0x8342cf49d38c4a)) (q (w 0xc024ebc5fd13ab 0x2766086816b0066 0x1a724edc61f0b31 0x1f1c42649dd8cc6) (w 0x15042bc484d8f76 0x14ec285857493bf 0x278e1c285b293c3 0x27960b4803102c9))) (q (q (w 0x279e32185cb0cb9 0x279a4f4c1090609 0x10e41d949eb897e 0x1a524f7c07713db) (w 0x12b44bb49f18a3a 0xc4019830492ef 0x27d60b9819293e7 0x207a4fbc5e70b1d)) (q (w 0x17f43f849f98d26 0x27f602a85ae93f7 0x27724ffc11108f1 0x16042d94a018bfa) (w 0x281631e82fc9407 0xc02503c3710765 0x191c2d94a098c7a 0x283622889fe9417))))) (q (q (q (q (w 0xeca35fc6bf0015 0xe2c2464a0f80ee 0x284e1c5859e9423 0x285621c85fd0c35) (w 0x108250bc5fd0c31 0x17f45094a19814e 0x286e28a84769427 0x11e250ec5810b51)) (q (w 0x160c3484a1f806a 0x288e331869e9443 0x1a44512c6350b1d 0x20de01c8836944f) (w 0x19d2171c1e105c5 0x178430646758bca 0xe861b583a08c1b 0xe0a22ec36d08b9))) (q (q (w 0x77c110438386d2 0x183e2f0860e8443 0x80a2fcc5df0bf1 0x191449a420383ba) (w 0x37e19680de926b 0x2832196c645136d 0x17844e749b78962 0x17be2eb85ee939f)) (q (w 0x113a10ac1d70429 0xd841bd444f86ca 0xe561b1839486f7 0x7b22bfc5db0afd) (w 0x7540f741ed83aa 0xa061a5828083df 0x239a1a5c369115d 0x71410f48af8bbe)))) (q (q (q (w 0x101629b8404843f 0x181a473c5b91425 0xa8441a46078bb2 0x20d61b488968543) (w 0x275a44bc5b91429 0x7544204a0d8b76 0x1aee35d800a83ab 0x2a359c6b30015)) (q (w 0x1bf412c400b8d72 0x1bf637f82588d73 0xefa12cc70304b1 0x1c741df46ff8e36) (w 0x1c6e39083be8e07 0xefa38ec723077d 0x1c9c22743bf8e4a 0x1c8639e857e889f))) (q (q (w 0x15fa391c7410afd 0x1cec2bf47258e7e 0x1c9e3a687308aff 0x1bfa35cc74d0d71) (w 0x1d342bf46ff8e9a 0x1bb63a786ec8aff 0x1bf2359c74f0d65 0x1d3c38146fd8e9e)) (q (w 0x1b2e3a586ca8e07 0x1bda377c74b0ddd 0x1d2c38746f78e96 0x1c563a587148e1f) (w 0x1b12390c74b0e41 0x1d2400546c58e92 0x9663a482588017 0x1b3a38dc7490e35)))))) (q (q (q (q (q (w 0x1cdc36f46cf8e6e 0x1b9e39b86e68dbf 0x1cb238bc7370e2d 0x1cdc39a472d8e6e) (w 0x1aee39b86ba8e63 0x1bca38ec7370e39 0x1c2c37d46f38e16 0x1b1e38586c68df7)) (q (w 0x1ba2368c70b0da1 0x1f8c00f46e98e16 0xf261e4801e8e17 0x7a1b6c36d003d) (w 0x1f8400f436986d2 0xd7e1af801e8e6b 0x7a1b5c36b003d 0xf0c00f436f86de))) (q (q (w 0xf3e1e7801e8787 0x7a39bc7a7003d 0x1fac00f473b8f9e 0x1cfe3e9801e8e7b) (w 0x7a3a0c7db003d 0x1f5c00f47498eea 0x1d363dd801e8e97 0xf4a00fc75b003d)) (q (w 0x1e3c1e9401d803a 0x4e00983d28e9f 0x1d3a00cc01907a5 0x1e7438543d38f3a) (w 0x37e0f080de8e17 0xd7a39ac79b0e69 0x78c1b7435f8f1a 0x1c8e0ed872286df)))) (q (q (q (w 0x15fa392c1db0e49 0x76c390457f83b6 0x1c863c3873683b7 0x1cf239bc7910e75) (w 0x1e5439f473b8f42 0x1cfe3cc87408e7b 0x1d2a3a0c76d0e91 0x1e243a647498f2e)) (q (w 0x7e3a9801e8e97 0x22fa3a6c5c713dd 0x70c41a474f8ba2 0x18ec4fb86828ea7) (w 0x1d6e23e847909de 0x7a416b82d511c1 0x1f9a3bac2ef05d6 0x206c0098019003a))) (q (q (w 0x7e416f83008f1f 0x3fc08787208f4f 0x1f3e1c587c28f77 0xda23e9c5fd0f85) (w 0x11f443187d788aa 0xb1403982348fb7 0x1f8e1b8847a8fc3 0x16cc3f5c5fb0d3d)) (q (w 0xc2241ac6350cc2 0x6ec498484185a2 0xa7c15580be917f 0x284e01d82fc93df) (w 0x237e224844711bd 0xbaa50ac4350765 0x12bc32d48a7914e 0x47c4b14a298c8a))))) (q (q (q (q (w 0x28b629688a09457 0x10a62148431077d 0x1862517c1010e6d 0x241a518c5d70bb2) (w 0x241e337854508ae 0x28ce22c813901c5 0x28d6080817105be 0x50451bc8410605)) (q (w 0x1d142f74a3981ca 0xb6c18447458e3a 0x119a51ec11f1477 0x14b42ab4a3f81ca) (w 0x18a41844a4189e2 0x291633886949487 0xd061a082590e11 0x1a82366c00b0d99))) (q (q (w 0x8342ce47098a52 0x292608b8476948f 0x15143c74a4b8a46 0x23c0644a4d8a8e) (w 0x19ac27b8882949f 0x1a8c35085550c06 0x82c1854a51945a 0x1a5c277846494a7)) (q (w 0x295e2f3861694ab 0x2fa52cc5fd0b31 0x156a52dc0a10126 0x101c30b44318862) (w 0x28ae0918a2a94bb 0x185a52fc0790299 0xb643154a618bfa 0x29962a384a294c7)))) (q (q (q (w 0x1f9a533c6670d01 0x1a7a534c1390276 0xd842314a6b852a 0x176434f4a6d86ca) (w 0xc6c1824a6f8bba 0xa4c4928a6a94e3 0x178415488e894e7 0xa4c1864a7583be)) (q (w 0x29e618e862a94ef 0x3e2533c33514cd 0x1342ce46cd8d9a 0x29ee077814e8b3b) (w 0x167253ec4070b31 0x3a4281459d8096 0x1c7c38d89630e56 0x17742ec869c94ff))) (q (q (w 0x2a0e33586a09503 0x1a72542c45108f5 0x2a1e299855907fe 0xda2544c0cd0d99) (w 0x1e40a74a8b807e 0x5be36e816e951b 0x8c236ec4370765 0x45c23d4a8f8052)) (q (w 0x7745454a9188a2 0xe1429484a29517 0x2a5629986a09527 0x10254bc66b0d3d) (w 0xcf44704a9987d6 0x2a6e332868091c3 0x1c1254ec33506b1 0x29c254fc2b30572))))))) (q (q (q (q (q (q (w 0x1cf2550c117069a 0x200400e80130032 0x2a9619888ba9547 0x118a553ca831105) (w 0x14443c74aa9888e 0x19c434b4aab8a4a 0x23464688308955b 0x128a557c20d0461)) (q (w 0x312558c11d070a 0xdc41d74ab3811e 0x14cc296871c956b 0x14cc296871e956f) (w 0x114425784769573 0x2af6206843e9577 0x2afe0f081dd05f9 0x2b0608e83850955))) (q (q (w 0x2b0e255863b0b5d 0xf4a562c5470941 0xdbc1b581e1119e 0x16a4154891c958f) (w 0x284c17f4ac98b5e 0x2b2e106822e9427 0xdb2566c4df0ce9 0x2540cb4acf88b2)) (q (w 0x2b4e05280c495a3 0x11da56ac0a1017d 0x1d436e4ad78c62 0x29f61c48a7c8dbb) (w 0xc1a56cca6d0f99 0x84c1854adb8422 0x1c144c686bb1456 0xffc1fd859895bb)))) (q (q (q (w 0xd8c1b083a895bf 0x2b8e1f1878e95c3 0x168e2d184170741 0x2b9632284b70cb5) (w 0x8520dcc1b911c5 0x1a9432d4ae78256 0x2bae22e864095d3 0xe82576c51508f9)) (q (w 0x4d44374aef80aa 0x179c2c84af1896a 0x14e02989fc95e7 0x1c824fec08302d5) (w 0xdc44fb4af580fa 0x129420a83a095ef 0x191422c8af9894e 0x71c099816895f7))) (q (q (w 0xe242cc4afd80fa 0x3f43904aff8bfe 0x2c0e2c080529603 0x5aa582c5bd0f5d) (w 0x592583c16500a2 0x18bc2c64b09826a 0x2c36229847a9617 0x11ea4e9c9d31045)) (q (w 0x18fc34b8b0f8b0e 0x1c82588c2ff0c72 0x16aa589c0fb020e 0x23fa58ac5a90172) (w 0x11144114b178716 0x41c04181609633 0x2c762c085889637 0x11442534b1f8b96))))) (q (q (q (q (w 0x2c8e08087209643 0x190c2e585811629 0xe1c202840a964b 0x1bbc38f44058c06) (w 0x2c9e08989b08817 0x27b2594c4ad10e5 0x145434c4b2b80ea 0x2c8e0898b22965b)) (q (w 0x2cbe279852b0aad 0x2cc626684d308c9 0x2cce1b283631205 0xd841b280f108cd) (w 0x2cde2c08640966b 0x1f6259cc6630c55 0xf423b4b3b8b02 0x13e445f4b3d88ea))) (q (q (w 0x2d0627c8a6c967f 0xeaa5a1c1bb0291 0x119c3e64b458846 0x2d2606b835e968f) (w 0x18aa5a5c1c90ae9 0xd9c1b28b4d85a6 0x17ec5924b4f8cc6 0x2d2a5a9c6a316a3)) (q (w 0x2d225aac6a5097e 0x8041af4b49821e 0x2d5e17f830505be 0x218a5accb4908ed) (w 0x2ccc3e84b5b8976 0x1f425afc4ad16bb 0x170c4c54b619206 0xd7a5b1c36106c6)))) (q (q (q (w 0xd625b2c0d7022a 0x2da634b8b678662 0x2dae21185c315c1 0x24225b6c1cb0ae5) (w 0x1f7c3c6808f014a 0x2dbe10083029213 0x2dc61b283631195 0xc3c5b9c1f90609)) (q (w 0xd9418f8a6296eb 0x2d8c3ea4a6386ce 0x12d42288b5896ef 0x255e29f895696b3) (w 0x58c2b980631689 0xd8c0e481350a82 0xd9451f84b506c2 0x2d165ac87cd06c2))) (q (q (w 0x2d661b283630919 0x225407288f902c5 0x58a47cc36106c6 0x1f345a4847d006a) (w 0x23e62b9842311f2 0x21c1d785c90f49 0x2d261b0836300c6 0x1cac362843900f5)) (q (w 0xedc00380050a02 0x18ac331854b077a 0x1e9418787b905a6 0x1e09f836706ca) (w 0x23ea362c6770d4d 0x1d6416183570662 0xebc570800700ee 0x5841b083630b86)))))) (q (q (q (q (q (w 0x22540728ad91692 0x14a447c84bb0f9a 0xd841b283630912 0x1f440e48b59023a) (w 0xd7a47ccb77168a 0x2b6247cc8f902e2 0x16aa5a2c4ef0976 0x4c1af4237846e)) (q (w 0x145c47c4b49803a 0x13bc5364b7996ee 0x23e45bc87cd16f7 0x2dec28b87cc91f3) (w 0xd8c2e483ae96f3 0x191c2534b7b86c2 0xa1e143820296fb 0x291e1b38363148d))) (q (q (w 0xd7a5bfc07916f5 0x1f525c0c0d70226 0x2a1425684ef117e 0x11445c1c38108f2) (w 0x18541ae4b858ee6 0xebc3ec81470b32 0x19e42da85cd15c2 0xb4431e862b0b1a)) (q (w 0xd9c1b0836506c6 0x16342de8b3a970f 0x1040318247075e 0x2e1c4d883030306) (w 0x1e94100836106c6 0x3043ac4b3b96fe 0x2b841d7842300ea 0x2bc2e1836106c6)))) (q (q (q (w 0xdfc0cb80131322 0x1e3459d80350072 0x1f540e284ef0fbe 0x1f3456c84671682) (w 0xd940b8835f170a 0x1dcc59987d106c2 0x2e0c1af4b3b9702 0x1f342288b6502e2)) (q (w 0x1f4459d87b9166a 0x23e40ba87731666 0x16dc52c4b3b8fd2 0x25025c0c6470fb2) (w 0x11445ae494196ca 0xd7c28a89411707 0x2e1615f83409283 0xd6c1ac866b056e))) (q (q (w 0xc0c1688a390c56 0xd3408987a503ee 0x2cd43dc846716fe 0xd843ee878b06ca) (w 0x1dcc3e6867706ce 0x2cec47c87731282 0x2e1247cc17106be 0xd64539894194c6)) (q (w 0x23e45bb4a6386b6 0x148c55d8b6091f3 0x2cee1b2836316ca 0x25725c2c38115d9) (w 0x1dcc25e810f0a46 0x2dba59dc35f1676 0x284a5c3c34d0226 0x19843154a138626))))) (q (q (q (q (w 0x58a5c4c36706ca 0xbe0838197005e 0x1dcc1af84b70382 0x4d447c87e5166a) (w 0x1dcc1b188ff0fa2 0xac41ab4b8b966a 0x1d640418909017e 0x60c0be8359037a)) (q (w 0x1dcc0838b8b0662 0x13bc5c387b9166a 0x2cec3e6835f14da 0x4a0bec8f90fca) (w 0x60e2bd854307ce 0x242635284bf16aa 0x58c1f18033144d 0x15ec2a1819f0026))) (q (q (w 0x1dcc25f8b551212 0xd340c087b91076 0x1f7c19881c50a3a 0x60c2ba419f8d4a) (w 0x289e2598b5c8307 0x71448487730306 0x1a943ef851d0d32 0x1f340be87d5033e)) (q (w 0x23e43f281751676 0x1a94455417d86be 0x1e444d87a48307 0x10d41d483ab0b6a) (w 0x2d5a0cfc36106c6 0x67c455c7730626 0x60c3ea8113069a 0x24260898b56833f)))) (q (q (q (w 0x242417986510b15 0x67c1a6863d0d1a 0x1292536c6330c72 0xe42a381970332) (w 0x19442f8858d0026 0x1f4448482f30ca6 0x44c31e87df1666 0x1a5c319863f033e)) (q (w 0x22ac31c834d14da 0x5f406f834d0226 0xd7c47c87e502ea 0x66621d857882fb) (w 0x129a0cfc5d10cbd 0x1292455c4a5082a 0x65a484c645095e 0x1a944f84a6d836a))) (q (q (w 0x21be259886e93e3 0x2cee0e3808902c1 0x286a5abc6430cad 0x5c40be4b5d8972) (w 0x11dc1f5847882fb 0x20c4bf8758970f 0x2e2c0de87589717 0x2d3c3dc4b8b8106)) (q (w 0x7040b58b8d8626 0x2d940be87e91716 0x23e43f284bd06be 0x2e2c277895c9717) (w 0x1f9425e835f16ca 0x2d9445c4b8b91f2 0x2e2c3b98b8306be 0x12bc5b04b658faa))))))))) (q (q (q (q (q (q (q (q (w 0xd8c5c5877316ca 0x23e43f287d506ca 0x2d043ea4b6182e2 0x5f43f48b610f9a) (w 0x2d86160835a9683 0x198c42389e70fb1 0x2d045c684bf16cb 0x23e43f2817d0fd2)) (q (w 0x289c5b287e89707 0x2e2e2e58b5696cb 0x23c0cb84ef116d 0x5c41af82010226) (w 0xcc40da81b70eb2 0x1604331835706b6 0x1e941618b8b0ca2 0x211c3dc87d90622))) (q (q (w 0x1dcc5138b65169e 0x1fa43318b411706 0x5f647c87e502fa 0x1e92248c1270921) (w 0xd8c24848b78b8e 0x15043e8449186ca 0x289e289847c91f3 0x16d42e88a470f49)) (q (w 0x2d062e58a478fb2 0x2d96250805d0949 0x2e0e1b083631315 0x4ec5c6c3990945) (w 0x2e4659a8772971f 0xc545c84b93896e 0x2e463228b930cba 0xd8c2fe85b90b31)))) (q (q (q (w 0x12bc5b24b9386ce 0x211a5cac64508a2 0x2e663f48b978cc6 0x29625cdcb350f71) (w 0x183a52cc36706c6 0x16a410e8b9d8836 0x86c45b4b9f8b5e 0x2e8610d89c8916f)) (q (w 0x22de45b839d1391 0x2e8e33187eb1649 0x128a5d2c13b0955 0x16bc02d84b3173e) (w 0x16325d3c645073a 0x1f525d4c90d0706 0x16045d38b839706 0x2d045c987d9116e))) (q (q (w 0x16c25348b782fa 0x2eb62fa82029757 0x171c4c74baf8b1a 0xc4418987a50ee6) (w 0x263e4f3836106c6 0x1a943f48b4f0f72 0x15d25d8cb710faa 0x2ec45c54bb3838a)) (q (w 0x1dca5d8c8b70fa2 0x23fa5dac4bf1666 0x2ede3e687d106c6 0x2edc5dacbb50fa9) (w 0x232c3ea4bb78fa2 0xd941b18bb70972 0x240c3b94bb78fa2 0x22dc5b887d09773))))) (q (q (q (q (w 0x2ec445b8bb69777 0x2ede3528b989763 0x195c31681810d29 0x1f645db8bb5148e) (w 0x195a523c7d50a2a 0x2bb45dec6310b06 0x291c5aecb5d10aa 0x14543ec8bb7176a)) (q (w 0xd9451f4a478faa 0x1dca5dfc7cd06c2 0x21a4599852916aa 0x73c0b54b5586c6) (w 0x1f345aa87d49783 0x291e3ea8a470a3a 0x7245aac1330361 0x2f165bc87d49787))) (q (q (w 0x7242ba85291401 0x1fa45e28b330ee6 0x2ed43ea8bb7148e 0x2ec445b87d10fb2) (w 0x235610688d4916f 0x20aa45bcbbb116d 0x3943ad4a478a62 0x1d6e17482eb03ca)) (q (w 0xd6c1ac8a771281 0x12aa4a0c7dd0f16 0x42c4484bb18732 0x2eee22884b1176b) (w 0xd841b28a3f02c5 0x2f1631b8694947f 0x2f1e45b8b630fc9 0x2f2627484e108ed)))) (q (q (q (w 0x15da5e5c4230aa9 0xd8c244852916d6 0x73c28e87d506ca 0x22dc3f28bc70faa) (w 0x2f3e15080c6979b 0x27c0568b6b00fa 0xfd4146801904da 0x1f7c3c6868f032e)) (q (w 0x5d40e7851d001a 0xb1c1ab4bd182e6 0x1a5c0df833117a7 0x2f443ea851d16d2) (w 0x1ba407a82d31712 0x2b64280872f0da2 0x145e6889501ca 0xef41db83610012))) (q (q (w 0x19dc5e387d502fa 0x22dc3f2845f027e 0x1d643a687a4800b 0x4cc0b1807d0102) (w 0x143e684bb0216 0x1f540be8361039e 0xd941b18bb9178e 0x51c0a18940800b)) (q (w 0x2cd423385c3075e 0xd941b184ad0f9a 0x1f443b9867706c2 0x1f5445b87e5000a) (w 0x1e2c5314009978e 0x14e446846d18fba 0x1ca439386d10282 0x2cd456c84670a02)))))) (q (q (q (q (q (w 0xd841b283b908be 0x2d921dbc3bd076e 0xedc3e684511702 0x1f4433b836706c6) (w 0x18b431b8b64876f 0x1dcc00483b68773 0x22dc3f28bc7000a 0x2f1c3ea854102fa)) (q (w 0x2962004c0050fa2 0x128c1ce87d90b7a 0x242a08137096a 0x1f940be80050fa2) (w 0x165e387d5116e 0x31c04982c904d9 0x1d43ac80a10182 0x2dac2e183af00c6))) (q (q (w 0x1e341b18b7f0f4a 0x260e283610fbe 0x42c3e643bd82e6 0x4dc5ac87d08da3) (w 0x28fc36846e9823a 0x2dec3d246d182c6 0x1ba436880630102 0xef43b981c90da3)) (q (w 0x108c36285768dd3 0x12242948b4515c2 0x1f440e4836506c6 0xef43b986e9096a) (w 0x143f48bc70faa 0x170c0be88b70fca 0x582002c8b70fca 0x6dc1ac417d8266)))) (q (q (q (w 0xd7c0478759077b 0xcc41a18a350012 0x1f440e281930322 0x2d1a004c0051666) (w 0x24362c0e5022e 0x2cd43dc836106ca 0x265bc8b5f0f9a 0x88c18c89910325)) (q (w 0x6ac0b082ab000e 0x47403181c9035a 0x2b841d780e50a52 0x2b64233886916b2) (w 0xd943ef878d06c6 0x1f44324800506c2 0x2d1425d87cd096a 0x1fa2003c0090ee6))) (q (q (w 0x170c0034009969e 0x1ba60e4857a800f 0xd8c48181c90ee5 0x115423b472786ca) (w 0x1f7c00c8b488f17 0x22de09b8b8c8fbb 0xa342fc49418a7e 0x298e2c0858c947f)) (q (w 0x64a5a2c53b1145 0x140e2851d069a 0x2d2628b8476968f 0x24642b94b4f88a2) (w 0x2d3c56c81c509de 0x1fa459987d116d6 0x23425a3c007168e 0x58c2948b4f823a))))) (q (q (q (q (w 0x18c3ac81d30ae6 0xebc27784230872 0xd841b18ad915c2 0x2d1c3b980070b86) (w 0xd7c39386d096bf 0x114422a83810fa2 0x2d7c5bc886308fa 0x1b460038b470ee6)) (q (w 0x1c9e1b08363075d 0xd841b286c50da1 0x14ec29f87dc8d8b 0x15cc29484890fa2) (w 0x1b461b2836316d6 0x1b4404a8bd30eb1 0x73c0c881930662 0x2cd43b98ad909de))) (q (q (w 0x2efc3e687b9000a 0x1b42362c0070d8a 0x42c23e819107de 0x1c3628517000a) (w 0xedc081835e8da3 0x11442a08a1b167a 0x1b443b989030fa2 0x145c2a5836506c6)) (q (w 0x15ca1dbc0070d8a 0xedc3f4891916d6 0x7143628517000e 0xede29e87dc800f) (w 0x18dc34846c58a86 0x1b461f183e708ea 0x1f62431c1c90ae5 0x146c37489eb176e)))) (q (q (q (w 0x1a940044ad98626 0x2b643dc86e90013 0x174432b46e98a36 0x1ba4248877295b3) (w 0x652248c52911f2 0xcf44aa46e9812a 0x25560e2857291f3 0x1f942488b358a36)) (q (w 0x49c42b4491800e 0xb1c21c861a968f 0x1b140e2857896bf 0xa2c2fc44918922) (w 0x2e644c787d88d8b 0x124435280090f72 0x13b2248c0070fca 0xd8c1d5498f8a16))) (q (q (w 0x1244211807906c2 0x2dae22b8b6496d3 0x1ee43ec85cb1051 0x73c2ba8009176e) (w 0x1dcc28580070fca 0x1dc1d64b6996d2 0x10ec3ac85c716f3 0xd8c5b487dd8fba)) (q (w 0x2da6248842306c2 0x108c1b083630fb9 0x18b4318898e8fbb 0x12443ee8b69000a) (w 0x1f763218b36800b 0x1244002840f076d 0x1c56c87e4800b 0x19721dbc0050f4a))))))) (q (q (q (q (q (q (w 0xc443ec8b698b9e 0x1a9400487b91732 0x1e9400387e5076e 0x2e4c3ec4005800a) (w 0x1f9400280098c86 0x2c7c3ec4005800e 0xd841b18b78876f 0x2dee0048ad896f3)) (q (w 0x2dec3d285c716f1 0x1d6421180070fca 0x1d662488005087a 0xf9c3ac8bb7076d) (w 0x1f94248800507c6 0x2ee43e84005800e 0x1f9400284b3097e 0x161b28363000e))) (q (q (w 0x2ccc00489b30ee5 0x171c57040079682 0x1f5400387a5086a 0xb0c30d4007800a) (w 0x253a1dbc5fb0013 0x1f5425b877306c6 0x226c5cd4491800a 0x12dc3b984910f4a)) (q (w 0x191449a86570f9a 0x1e5a080070fa2 0x12460028b710fa9 0x1d660028971000d) (w 0x2e0a3b9c10902c9 0xf41824971800a 0x162c48683830d1e 0xc440fc832d0b1a)))) (q (q (q (w 0x129429486a29367 0x12bc2288309023a 0x1ee41698b910f9a 0x160459285fb1366) (w 0x25c42da85c70f4a 0x1d643f48b930fb2 0x191400380050faa 0xc22003c4910fa2)) (q (w 0x3944c24491823a 0x1f940028b768eb3 0x14a42ac4005800e 0x25c61d084a0800f) (w 0x444570c4b110e5 0x115c2a284a49667 0x2dc622b84a49683 0x18ec2c682870b11))) (q (q (w 0x2dde0e78164850f 0xd725bcc8eb0d2d 0x145423a4b7b837a 0x2e06088830096ff) (w 0x2e0e0fc80fd0601 0xc0a5c4c2850405 0x11cc2c64b8d869a 0x213e427830a9723)) (q (w 0x64009801d0e6d 0x43439b4b938fea 0xe745674b9981fa 0x2b3e32384a3094a) (w 0x21de1ce80a110ed 0x2e6e07d81070e6d 0x146c5dbc0950321 0x2efe151860e9773))))) (q (q (q (q (w 0x2f1e0fc82dd05f9 0x16ac2d68647125d 0xf8426683be979b 0x2f4e25c865697a3) (w 0x80a5eac1271059 0xf741d44bd7807e 0x2f662f4842f0cfa 0x2ab257fc5b915fd)) (q (w 0x1afa556c26d11fa 0x265a5edc0eb01e6 0x743a04bdd89f2 0x2f7e3c080130032) (w 0x2f8622a81050d81 0x2d124a4c0d51291 0x22ca5a2c50908ae 0xc8c1364be3824e))) (q (q (w 0xa435f8bd097cb 0xba434082eb0cfe 0x2fa6099888c97cf 0x5925f5c0ff08f1) (w 0x294c0f64bed8982 0x263435d86ef0256 0x9e43414bef8e0a 0x12325f8c33f05d2)) (q (w 0x2fce095830b009e 0x20b2459c5311165 0x75c1834bf58a62 0x7040b541d783b2) (w 0x2fde1b8859083b3 0x246a5fcc4ef1175 0x21c4245491b89de 0x2fee31f830090e3)))) (q (q (q (w 0x21da5fec1ff11ad 0x804486487780fe 0x30061ef83a897ff 0x1972601c31315c9) (w 0xfb41c14c058ba2 0x2712604c035180f 0x1a72605c6630a62 0x582606c6630a62)) (q (w 0x5c43604c0f8382 0xc3c59d4c1188aa 0x16b42068bcc9827 0x305e20b892e982b) (w 0x12fc32f4c198b56 0x240627789009837 0x10c260ec4c102c5 0x148c34a443189ee))) (q (q (w 0x270e16489c2983f 0x18aa610c40f0af5 0xdc458f4c238cd2 0x11445da4c2588ce) (w 0x14943484c27895e 0x30ae01f83829853 0x30b622884ad1435 0x37c0ba86750c81)) (q (w 0x3944404c2f865e 0x1c961b387249863 0x1c8a0edc36703b5 0xd9c2bf472386ce) (w 0xfd61fa8a3e8aff 0x2e62484c4511211 0x190c58a4a3f8222 0x1b461f286d0962b)))))) (q (q (q (q (q (w 0x21da437c64510dd 0x7445dc48778276 0x2ee62eb8bd09733 0x2bea5c1c30f1705) (w 0x4443ed4afb802a 0x1d162eb87448fb7 0x20d25e8c1b716c1 0x14dc20248358c5a)) (q (w 0x26ce2e889b2880b 0x16b62d6862f0b61 0x208a2d8c2df1705 0x109c2024b838a62) (w 0x13c427b83be880b 0x266431b8b0e9867 0xd3429186950d32 0x17245824b0f822e))) (q (q (w 0x30d6391862a960b 0x222a61bc20d0615 0x1e9a61cc66f0a22 0x1e40a547a7820a) (w 0x13142ba4c3b824e 0x30fe18e8306987b 0xa54313c6270b35 0x31061c58598852b)) (q (w 0x12241d484430fc5 0x310e093814a8fc7 0x311627e896f08c5 0x118c340802b11c1) (w 0x3d2470c1d708ca 0x3d60eb86af0d92 0x7ba5f6c30f17d9 0x4344fe4c4784e2)))) (q (q (q (w 0x4cc097874893fb 0x308661085749893 0x49c094812b01e9 0x313628e86969897) (w 0x186a627c51b0aed 0x2dfa628c2930532 0x9d43a24c53895a 0x113a62ac6170c36)) (q (w 0xcf4340444f89a6 0xaac1448be498af 0x6b443f81910326 0xc1c025812c8513) (w 0x15425142ab8612 0x14d434e405180a2 0x72c0d54be58cd2 0x316e425869e98b3))) (q (q (w 0x75c29a85371105 0x317e16a883898bb 0x318621e843b0025 0x318e2ac83d90aad) (w 0x2942303c1d70c0d 0x75c3ba4a5183ae 0x1abe0eb86ae8eeb 0x1aca005c1d70015)) (q (w 0x75c46f46b383ae 0x1afe0eb86be91bf 0x1aea4b1c1d712c5 0x75c38246bb83ae) (w 0x1c1e0eb87068e0b 0x1ae24c6c1d71319 0x75c37e46b983ae 0x9660eb82588dfb))))) (q (q (q (q (w 0x220a553c1d7154d 0x75c54f488383ae 0xd060eb8340953f 0x1b3253fc1d714fd) (w 0x75c54446cd83ae 0x28ae0eb8a2a9513 0x2f9a56ec1d715b9 0x75c5ed4be783ae)) (q (w 0x75e0eb8bee97b7 0x200a5f7c1030e41 0x1de2632c7830962 0x319663284af097a) (w 0x319e3be80890ec5 0x31a63f684b70eed 0x31ae07d81070fcd 0x31b635d86f90429))) (q (q (w 0x1c12637c71b0e55 0xaf44414c718d76 0x19246328c68857b 0x31ce21b876898d3) (w 0x31d60f686bb0de1 0x8ae487822b004a 0x31de0e6808902d1 0x186a63cc4b315d1)) (q (w 0x14c43514c7b886a 0x4c00c874898fb 0xefa63fc80b003a 0xe1c1d44c818d7e) (w 0xcc1254c83884a 0x18e43484c8584a2 0xa341458196990f 0x25d60ef8974851b)))) (q (q (q (w 0x322609b805102c5 0x322e37f872909fd 0x323656783a10945 0xba4175802918e9) (w 0x323e14c88dc98eb 0x180c34e83fd0c2d 0x86c1ce85ae9923 0x33407a4c938c8e)) (q (w 0x14bc295871e992b 0xfc41f38572992f 0x326e1b98c809933 0x278a64ec3830b1d) (w 0x179434949e3840a 0x30ac2c54c9f8bbe 0x177c1e385891857 0x8142d94ca18bc6))) (q (q (w 0x25f44f185a49947 0x16aa652c5e30bc2 0x1544974ca7840a 0x23b61b888ec9953) (w 0x4741138c3102c1 0x18c169830911ba 0x178412182369863 0x17c2d442378bc6)) (q (w 0x178c2f082438b56 0x32b60ed871e9957 0x16ca5d2c39d1749 0x8341834caf925e) (w 0x12e46504cb185a6 0x32d6078814a9967 0x25c265bc32d1941 0x25c63228b9508a2)))))))) (q (q (q (q (q (q (q (w 0x254a65cc5eb1105 0x8341194cbb841a 0x32fe1c285ac997b 0x207a503c079140d) (w 0x18a44814cc1904a 0x2f5c2c44cc38616 0x177c1308bd78b16 0x41c0b04cc58bc6)) (q (w 0x3326094848a998f 0x332e07e810d0e15 0x333602e805912c9 0x333e07e812f02c9) (w 0x59e09880ff02cd 0x32ae2d58cab1239 0x334602e80591225 0x33425fbc5df17ed))) (q (q (w 0x2f8a669c2670386 0x334c5e64cd58a62 0x41c07d836a99a7 0xb3266bc1cd02c6) (w 0x173466cc26704c2 0x3376158835a99b7 0xe145fb85c30751 0x200432382370b52)) (q (w 0x206c66e85510a62 0x33642f185e1162a 0x8de4058cd90b9a 0x15462f185df1229) (w 0x1d941e68cd30b59 0x178466d835b037a 0x245640582b10bc6 0x24545fbc20511a5)))) (q (q (q (w 0x290c4814237846e 0x154466c4915824e 0xcec626881e9487 0x177c2f283570662) (w 0x8dc52187c70562 0x24ba11bccd90b9a 0x11446294a438966 0x14542288b3c98a7)) (q (w 0xe74444880099a7 0x22261c282370a52 0x337e37a82770df9 0x81411b852911a5) (w 0x191c2f085e30b56 0xf34444892f19b6 0x178466d85ac9113 0x222411b852917ee))) (q (q (w 0x2b7c56d8882846f 0x187c33483db04f6 0x285c30d8a970c46 0x17542db85fd108e) (w 0x8dc40982b10fbe 0x330211bc2b106ae 0x177c2f283310676 0x162448086969113)) (q (w 0x222440f87f5088a 0x177c2f283310676 0x79447b49018bc6 0x2b7e2f185df0b16) (w 0x2b7e56f88891941 0x5825fbc4870619 0xc3c0848cc1826a 0x2b7c2a887c699b7))))) (q (q (q (q (w 0x338619d835695bf 0x338e19983390e0d 0x207a672c8331045 0x4241804ce7972e) (w 0x33ae0dd835a99d3 0x20025e5c4ef1795 0x2b7c1664cb7996e 0x1c6256fc26704c2)) (q (w 0x1acc43e4ced8d7e 0x274e1c589d290fb 0x1c2a677c9110f01 0x4bc59d4cf181f6) (w 0x13d433e4b3b81f6 0x14743484cf38cca 0x2b7c2e88cd899eb 0x33660da835a95bf))) (q (q (w 0x8de56f82371035 0xc3256fc63305f9 0x1e411a4cf7841a 0xcc419d89f899f3) (w 0x58a4fcc5df0bca 0x302577c4a715de 0x2fdc4694cfb811e 0x2eaa5fbc20d13ae)) (q (w 0x12043154bab80be 0x33fe27c88bc99fb 0x162a680c1e505d1 0x32aa681c5e30bbe) (w 0x2c544054cab8c86 0x1f1c658851d1026 0x178418a83130f66 0x14744054d058bc6)))) (q (q (q (w 0x207c5b38c9e9a0f 0x1e040dd8d06993f 0x207c3488c9f1a0a 0x32aa64fc5df0bca) (w 0x32ae2f182670bc2 0x2d1c3fa89351001 0x1f1c18a87811312 0x2b5a4c4cc9f0622)) (q (w 0x3945e985170972 0xb4c41d82eb0fea 0x202c18887c70676 0xc543c08c9f1312) (w 0x2b5e5cb88129313 0x327c4c48cab9956 0x327e331867e9313 0x302e3228c0b1001))) (q (q (w 0x202c4c48cb30cbd 0x11145c188129967 0x202c3fa8801162a 0x178c25f84bd096e) (w 0x34164c4865f0bc2 0x19142ab85311001 0x1794348865909de 0x1e040dd89890bbe)) (q (w 0x302c32c4d059a0a 0x2c544098d05103e 0x32cc4c485e10bc6 0x216c3188bb49313) (w 0x331242dcca1097a 0x216e42d83150626 0x202c42d8cd50f01 0x32dc605c9890d4a)))))) (q (q (q (q (q (w 0x32de16187b29967 0x14a421a885b19dd 0x194c605880112e2 0x1a944058b151966) (w 0xf342f185e11312 0xc444a287b292e3 0x216c3c086a51016 0x1192677c9891966)) (q (w 0x155c29484a50886 0x474198869709de 0x3c4169882705d6 0x177c2f28cef0f8e) (w 0x32cc329864b0376 0x216c3c089710fea 0x20044c486a51016 0x154465b485b9816))) (q (q (w 0x249c2d5497186ae 0x262425c86aa9817 0x328632e8ca110b6 0x204a659c5310d41) (w 0x198c6508643108e 0x23da650c85b103e 0xc446554cb78676 0x32ae650885b103e)) (q (w 0x331411c85ab15ad 0x32843258d031956 0x17844c4885b103e 0x216e2e5864b8bc6) (w 0x1552473c20d11cd 0x328621a89898a62 0x1d92655c0f1114d 0x42c23c4cc58112)))) (q (q (q (w 0x192c2e887b299df 0x34160f282349a07 0x16d440985fd18f5 0x172c68182c30c96) (w 0x239c4004d078c96 0x33d2685c4b31a13 0x339a67ac5df0bca 0x204c683880b15d2)) (q (w 0x3422673c64b0b96 0x172c4098d030c8a 0x342c6734d098c96 0x192c2e588131a12) (w 0x339e683880b1a06 0x72409a89e5159d 0x341e19883569a07 0x13bc45f8cf51015))) (q (q (w 0x19442ef85e50d22 0x33d63c0864b19ce 0x33d440f885b15ad 0x33d602c83a090b7) (w 0x27e4684c2c306ad 0xc5418987b30f8e 0x192c673865110b6 0x216e0378a2a8c97)) (q (w 0x15524fcca2b1319 0x47c0a44ce789e6 0x34362a887b29a17 0xc1a687c2d505d1) (w 0xac5444d1185b2 0x344e05889129513 0x34562a084ad0ae5 0x13d45544d178a2e))))) (q (q (q (q (w 0x346e35d8a9e9a33 0x10b41d983dd0ab5 0x17941a68c4c9a3b 0x341c6264d1f8bbe) (w 0x348640585df0bca 0x3292691c7b30586 0xcd462e88010c8e 0x186c2f4860506ae)) (q (w 0xb0c3ef85d50c3a 0x17143c0866311f2 0x288a652c64b1036 0x13bc33e8d258c22) (w 0x14a465284230aee 0x2b5c0da86631056 0x207c353835b0f66 0x1ecc40582c31a46))) (q (q (w 0xb6c3154ca58c96 0xff4301861a9a47 0x34a603c83b29a4f 0x1e02695cd1f0f8d) (w 0x82c4b14d2d99d6 0xb0c6964d2f931a 0x3412652c7b3194a 0x8344094d2d80f2)) (q (w 0x1994266867c9a63 0x156427984289a67 0x49435f4d358aae 0x13ec4414d378242) (w 0x34ee19c8d2a9a73 0x263269ec3311899 0x348440f4d3f8c0a 0x212c02582149a43)))) (q (q (q (w 0x17f437e86f511a6 0x175435086a31506 0xadc15f8ca50446 0x24ba690c82b1a42) (w 0x17344b84d4180ba 0x1e04652883b0f8e 0x1f1c2e6855092e3 0x154665289710676)) (q (w 0x47418482d10c81 0x178c2f2845112ee 0x25de15f835692e3 0x9d430b4d43867a) (w 0x230c3c04d458c36 0x170c40d4d219a42 0x3c46954d478c96 0x1c6c39585009a93))) (q (q (w 0x1cae1f086168e37 0x34aa6a5c3dd0e35 0x202c40f8781168e 0x18741aa8caa9a57) (w 0x35361ec83e107ba 0x2a5c15f82b70e09 0x1bfc3018d271a9f 0x353428087290e5a)) (q (w 0x348459887df0baa 0x1e0468f87c71a92 0x7526a6c80b103e 0x12c0168d3b0666) (w 0xc1c184890f05d6 0x11a468f86290f8e 0x175451e8d4d08ca 0x202c40f8d490fbe))))))) (q (q (q (q (q (q (w 0xb4c1154d4d8f02 0xd6c69d8d1f0f8e 0x48c08f87df06b2 0x1e046a48149029e) (w 0x8ae405881f1a9a 0x40c385807f15a9 0x6d40db87650316 0xd646528781046e)) (q (w 0x1a5c66984770662 0x1fd428a84ad08a2 0x179469588010456 0x8ae405881f0bbe) (w 0x1a5c56ac4ef117d 0xd6419885df0bca 0x163a695c7810376 0xdc46a4c5e30bbe))) (q (q (w 0x8ac695881e9a9b 0x1240238cc28457 0x170c1154cc3824e 0x1bd2115c64b1036) (w 0x85416c8d2b8dfa 0xc24302804f1aa3 0x24545cb8a23061a 0x88c2ea866311f2)) (q (w 0x32963c0822b194a 0x32926a9c3d90c39 0x1b32652c781024e 0x32944004d55947a) (w 0x25c42a887f4994b 0x8ac69085290c8e 0x3294405822b15ae 0x25c620083a88aa3)))) (q (q (q (w 0x25c256bc6471025 0x34ac10a497187fa 0x22fc54e8d38994b 0x1f7c2ea81bb11f2) (w 0x14b411586630f02 0x18142a88d210a66 0x8ae11586630d3e 0x17f42a8c9db108d)) (q (w 0x276e68f881e8f03 0x31742f48d530cf9 0x1f7c2ea8357066a 0x198c34f860511f2) (w 0x13f425d87f49a3f 0xcd42778c5d0aea 0x347c309867f0cfa 0x175447c86050d4e))) (q (q (w 0x1a7c33b822b0fbe 0x347e294864b0cc6 0x347a622c4451889 0x276c415822b0392) (w 0x58404080b09a3f 0xc3c1e682671826 0x8ac48981090456 0x20c5674d2184ce)) (q (w 0x332c058881302c6 0x1ecc1c28cd113ae 0x7244898d210946 0xf34133879d026a) (w 0x12d44ed882b0a52 0x2c61158d1f1002 0xe0a3cec1090455 0xe0c6a449db801e))))) (q (q (q (q (w 0x33460e4822a9997 0x6fc4c6843918a1 0xd5c1ad8d3b0666 0x8ac46e813f0baa) (w 0x347e40580b10f8e 0x2634695c66b108d 0x347c15b82bf042a 0x1acc4b186e10dea)) (q (w 0x23743ef85d50d5e 0x347e40580b10f8e 0x347c07983771129 0x4ac11584bb0fea) (w 0x1f1c16983090252 0x58a68fc80b0162 0xd5c07282c7198a 0xc2408e822b130a))) (q (q (w 0x347c662cd3d05a6 0x207c2ef85e50446 0x202c05887c719a2 0xccc0f481d49a3f) (w 0x30c41ab82351a76 0x347c3d983190586 0xb4c184812b0252 0x8ac3ef85d519a2)) (q (w 0x192c40580b10f8e 0x17946624c31903e 0x1f1c11584b50bbe 0x332a662ccd10162) (w 0x27941ab82031112 0x33143d983190586 0x12d41e3826119a2 0x192c184811d0456)))) (q (q (q (w 0x200405887c705a6 0x986405881f1862 0x1dd617781e70ee9 0x322a618c03508f9) (w 0x13345dc804b17b6 0x2614184869f080e 0xf8416988dd1056 0x198c19d867f1176)) (q (w 0x1f1c3ef85d504c2 0x2572058c80b0162 0x16c43854261822a 0x202e1158081010e) (w 0x65a662c2050619 0x17246864ccb8072 0x33462da864b1036 0x343632585c91035))) (q (q (w 0x1a4a058cd470161 0x20ac1ab881f0662 0xb0c35685df0bca 0x14c432580b10a96) (w 0x1d9268fc7b30162 0x100c631835b057a 0xa6446581b5038e 0x20cc3518a2d1a42)) (q (w 0x2a0c468811d11a6 0x152411587df0baa 0x11fc1e883cd0a96 0xaf668f80b10a62) (w 0x166a690c10917d9 0x7ac1744d398c3e 0x1bd437e86b30672 0xa642cb81eb842a)))))) (q (q (q (q (q (w 0x4ac41986a31196 0xb4c46888dd0252 0x14c454187df0baa 0x347c1118d3b8162) (w 0x331a15ec2bd0f8e 0x23c4524cc7810e 0x347e0958962914b 0x234a69eca350e15)) (q (w 0x8941744d47841a 0x355e169835711ba 0x2e155800b0dad 0xba402580cd0052) (w 0xb4c4c2885711ba 0x1d940448cdb0f8e 0x1f7c1ac81b5037a 0x2004058822b027e))) (q (q (w 0x34243d986d7857a 0x356601a838299b7 0x191c2d983851299 0x1784102820d1026) (w 0xaf440080b10bc6 0x356e27c8680929b 0x9cc15984f90681 0x2c42ea835b0aae)) (q (w 0x2f2c0644d5d8f66 0x28d4385808f032e 0xd6c3b2839d036a 0x8a403b86470b66) (w 0x8344a6881300c6 0x8dc2f185e1040a 0x1ecc0588cdb0662 0x2f2e3ce82bd1002)))) (q (q (q (w 0x8cc035807110f9 0x30fc16d8d5d06aa 0x1f7c5e5830d060e 0x1ecc66d822b027e) (w 0x34f243ec2bd0f8e 0x58c3b2803500fa 0x13bc2ab81b5037a 0x1fd425889b71666)) (q (w 0xaf4400822b10fa 0x4d43e3879d0162 0x21f615e88010456 0x336c198879d16e9) (w 0x21f611587c710fa 0x177c2f2844314a9 0x1a5c277892294ab 0x2c419885df0bca))) (q (q (w 0x21f466d833b103e 0x22040f28d4890fb 0xf1c07281070706 0x11a2444c8890456) (w 0x13bc0798bcb86ee 0x5c436981930d66 0x8ac09f87df025a 0x12544894cdb8196)) (q (w 0x6f43b280a100c2 0x215a69ec0b104ce 0x9ec30e4d49823a 0xaf451a88009abb) (w 0x32546a684689abf 0xbcc18483070096 0x8ac09f87df05a2 0x13bc0108b6f0f8e))))) (q (q (q (q (w 0x17942ef87c70d2e 0xe7469883069a9b 0x179432084ab05a2 0x14a415e88010bc6) (w 0x325451d4d3190fa 0x3586231837701ea 0x4fc3ef844314aa 0x177c34b84ef0456)) (q (w 0xe942314a558bca 0x275c18382310c52 0xc0c40981e5041a 0x295469886330c8e) (w 0x357c6a6870b0086 0x177c2f2869709de 0x1f1c15e88010f3a 0x253403b876494ab))) (q (q (w 0xb440cb8307011e 0x1794252864102ba 0xaf4400822b0bc6 0x2dba2f2c87d0a52) (w 0x18cc5b747658c7e 0x149c3ce87650bca 0x152c1e3845f07a2 0x2c43d987c714aa)) (q (w 0x1f7c6b0846487a3 0x2b5a2f2c22b027e 0x110c1838d31041a 0x1c2c02185e50c52) (w 0xaf44008d5f07a2 0x1f1c52a881f09f2 0xc1a1e8c0b10f66 0x188c42585e50096)))) (q (q (q (w 0xd3440f8681132a 0x21f419883590a9e 0x5822f2c7c70162 0x2534031822919b2) (w 0x1c468d479d8456 0x8bc16c82db00d6 0x7943ce83070462 0x4243ef85d5060a)) (q (w 0x8ac3e385e507a2 0x41c67843d18f66 0x6f45b045e58456 0x191c1ce85b28fbf) (w 0x8143ce88130bca 0xb9418c88dd1962 0x20042f185e107a2 0xf4632587b3057a))) (q (q (w 0x99c1a98ccd0741 0x8ac29483cd04d6 0x128c252864710fa 0x1fd4228822b0962) (w 0xaf4400852907a2 0x202c60743d190fa 0xf44115830f0212 0xf341e388a48bcb)) (q (w 0x21c058854b046e 0x99c3858d130456 0x336c43e8529079a 0x70446e804b0662) (w 0x1b5c44488570456 0xaf42f287c707a2 0x3ac0f68880846f 0x1b4c37582ab0006)))))))))) (q (q (w 0xd6c14986fd0d72 0x8dc0408be91a7a 0x222446e82050382 0x1b5c16983390666) (w 0x4fc2ea85e50f8e 0x88c15e88010456 0xf341d0423787a2 0xf1c1a98ccc878f)) (q (w 0x12c425184a50c8e 0x99c11b87f508a2 0xaf4400822b04d6 0x200409a887d0a52) (w 0x11bc22b057a 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,67),(3,122602056712224),(4,60480119504937),(5,25994340317125433633062916),(9,1053962173398220933),(12,1053962173398220935),(14,1053962173398220947),(15,657604719426961424),(23,66498889919009148279898245),(40,999917878961578119),(41,9076843046387410083975),(88,1925216),(92,1121523314164293729),(111,12081062043),(122,19949194593122984313012228),(179,65289927318509556509859976),(183,216060074876946),(190,6789122479188067025031),(193,1139548161390158005),(204,77379554490087314904318097),(207,1153058408301527209),(220,53332622385169),(234,2150098843603531992132915086540804),(235,17614035677211269466238532514847277060),(236,972878684850651272),(237,26643054691),(245,144296672570206817091529700672278408347654),(246,1315075283132653572),(247,1315079681447600132),(257,810742502202318980),(266,10847144907794660253702),(271,8634089648575770771606),(272,126455515504774),(277,1925272),(283,1925224),(286,1044959372659425413),(289,9076870068535266394247),(300,1806001728584532012),(304,120960776315013),(320,9445872477612233072813),(323,8560239617486827618436),(324,4746633559128831132590811559149716),(326,1067474069577007252),(330,468430989384081446),(331,3355828239),(336,68009752131199995640807559),(341,1252047978764632082),(350,1925207),(369,102266662445202),(406,1121523864994226360),(407,1108009767241474203),(416,37480611392548597437677612),(421,633896030576569881606447734944),(424,1135011022027194523),(431,80273342496835),(436,887298196832829572),(437,896305396087570564),(438,950348591616016516),(439,124804368744580),(445,1459212463857246212),(449,116561924366468),(458,12027736550504854511622),(463,8302025743849005645984),(464,126457663250566),(475,131398619496489),(476,1130525566757953671),(478,4026736657),(479,15053020595190753755202),(481,923326993851793540),(484,932334193106534532),(487,986377388634980484),(489,119860593524899),(506,16913375373),(514,712783),(516,1153060609606778941),(517,10810269458237556883522),(532,15053020599039849799746),(536,53332018831392),(551,14757823148216879308818),(558,981902380739747986),(584,1237042),(585,68723033841696),(593,999917878962077846),(596,1153060609405583580),(627,1008928926440472731),(629,47833453846550),(680,60480119693382),(703,26106183779),(718,468430992672219143),(721,131407277514886),(722,26391030841369),(723,67625669918740),(726,1071984270166769830),(728,99517144965267),(759,1639378441399271468),(764,138554371571884),(771,33551491928950896100589612),(774,16040902830),(775,16040706222),(787,60480119693350),(805,2040043),(825,9076816018191838306482),(826,138555311210682),(835,1044959372122824868),(836,92368640614409),(855,1751936540138848260),(856,67707446749699107198189704),(857,1769950938648330244),(858,101716705206406),(859,53332152623124),(860,1751958533056086060),(861,1823994134176776196),(862,3318039),(863,1842008532686258180),(864,7748447747163028619411),(866,138554371571901),(867,3350793),(869,3252501),(870,25389877416323669033009156),(871,3318037),(872,9445872495206566863053),(874,3252503),(876,1153060608666992819),(877,3350807),(878,468427692124086289),(879,3318043),(883,3318049),(884,8117490733720645353617),(886,3219749),(887,3252517),(889,3350821),(891,3252519),(893,3350823),(894,1769972931565568044),(895,14352044320389790793794),(896,436896998315434009),(897,14499618272979467206722),(898,1819512527466643500),(899,1842030525603495980),(900,1826938),(903,3252549),(906,3252551),(907,3318087),(909,307041169819187842248950251586),(910,14942340130748496445506),(911,14610298737421724516418),(912,756685010740740136),(913,27381252195),(914,27112816739),(915,6979870728),(917,495453139857178701),(918,3318109),(920,3318111),(922,80273342496875),(923,954843394345042004),(925,1134987379439861884),(926,963850593599782998),(927,1035908187637710950),(928,684627416702812184),(930,37480722203628425615786028),(932,1008886589873487968),(933,810728206269186100),(934,4563738641),(935,76171514168236915129917576),(937,65592084914381524554621062),(940,9999712309),(941,65289853454939626171441202),(946,950362887616102533),(949,67707446749695258907492488),(953,7969822201690503454870),(954,262463237818372264576912883718),(960,6980165702),(965,990910679572709523),(967,1117012568181407864),(969,127558517104804),(979,959367887847760019),(989,7859069664260307075112),(999,1035926876180766772),(1001,126455917699124),(1003,7859263343234412232836),(1005,544758907138954726934582444164),(1006,1126036811544150194),(1007,6509895697),(1008,468396903651024913),(1009,544757998046166471821327204422),(1011,1116972980930379896),(1013,1958010),(1041,56631157776466),(1042,1139548160517644476),(1043,382835107532316694),(1044,9187586561774139646105),(1045,1024094),(1046,51682885672982),(1047,779213455983067284),(1048,563009333223923780),(1049,770131),(1050,138004213055654),(1051,108313439240333),(1052,382838957232504857),(1053,46733271146521),(1054,10133848102),(1055,3355828265),(1056,1466390),(1057,1071984270166614182),(1058,47830903496724),(1059,999527),(1060,17593863946257),(1061,1007638),(1062,1013432525396541492),(1063,51682885287958),(1064,990895282853150867),(1065,1130524467246309524),(1066,77380587570808037050065044),(1067,434198),(1068,50583374045204),(1069,1787965337627713545),(1070,846776246486589580),(1071,84122774044758),(1072,8302007711854148894856),(1073,8302034753247350751385),(1074,12950091770787864870978),(1075,8006643616846426308648),(1076,51682885673030),(1077,833265447134494760),(1078,8302007694811517321352),(1079,1121520016703504534),(1080,60479448473622),(1081,990910679707459732),(1082,833250051756556328),(1083,1040449722765156487),(1084,855768601864618126),(1085,1112492474403037332),(1087,999883789940473998),(1088,3557064724),(1089,262470492037476332793191841836),(1090,103366442524819),(1091,990912327162527892),(1093,1153060609606779061),(1094,972861642219094152),(1095,84122639433780),(1096,1139529467276443796),(1097,7674638252319962153096),(1098,47834460618772),(1099,6912606225),(1100,9297843613625530097688),(1101,9445854497302006636713),(1102,1044936279962443912),(1103,1013428677844189334),(1104,770139),(1105,9335052421375286984858),(1107,382843355748802580),(1108,843870),(1109,9076770979996205965462),(1110,138555311251631),(1111,76171071437359852419358856),(1112,1126021967399051411),(1113,6510272534),(1114,335904),(1115,8191327264457945718919),(1116,972894631594459269),(1117,8389361724),(1118,8389361717),(1119,6510313497),(1120,67707742001203571661652110),(1121,6510329881),(1122,45633759518740),(1123,999903580948381729),(1124,68727664771125),(1125,53332153090118),(1126,117661100007558),(1127,9335160511064878760114),(1128,770070),(1129,770086),(1130,56631359103017),(1131,1139538264241578148),(1132,563000534983155732),(1133,972878684850667668),(1134,434214),(1135,262468981064678267941168398340),(1136,170161456337568176345753891790966115942406),(1137,53332622442513),(1138,9298212983020935807172),(1139,6912925737),(1140,9335106447525834768546),(1141,130299107868720),(1142,109414628261968),(1143,999903580948422798),(1144,68727664902197),(1145,11207589910),(1146,76170960756907506736398469),(1147,4026966052),(1148,8389607469),(1149,8117414157133011886213),(1150,1139539361270186146),(1151,53332153114694),(1152,1058473461619859509),(1153,47834259308569),(1154,1126021967399051474),(1155,16980336855),(1156,1121518367436087446),(1157,626464158473250091408106291333),(1158,1139538264241840292),(1159,382835108740366361),(1160,53332622835737),(1161,999894785526513806),(1162,5839044633),(1163,81919790981188),(1164,1826941),(1165,130306959974522),(1166,95668787273862),(1167,109413085282471),(1168,8389492828),(1169,6510329948),(1170,1007654),(1171,1368117),(1172,1466535),(1173,6510329888),(1174,4026867744),(1175,117661570228358),(1176,6510313504),(1177,5838782489),(1178,1153058409375523029),(1179,6510051353),(1180,68725986730009),(1181,8389042208),(1182,972894631594459229),(1183,238708374114467845),(1184,8302007728900203028615),(1185,499952891260706848),(1186,6509895705),(1187,57177356419080),(1188,999887088206897294),(1189,2751774745),(1191,53331011903513),(1192,53332152991769),(1193,3557081110),(1194,1013431976714764496),(1195,68010194893611054185111712),(1196,1153058409375654072),(1197,8560307153882676084756),(1198,990910679572709509),(1199,81919790981202),(1200,68725181423641),(1201,1787965337157812228),(1202,999903581149773966),(1203,9187586561773334241433),(1204,414377898519330841),(1205,53327991832584),(1206,8560307153885360521301),(1207,563017029805252677),(1208,57180980633668),(1209,8302007727800691777696),(1210,8634116660276118233255),(1211,491565),(1212,990895284665188492),(1213,46732801245209),(1214,468418346409599001),(1215,53332488224785),(1216,563000536660877337),(1217,54407860551667615931891737),(1218,4026966036),(1219,8389042196),(1220,53332488675408),(1221,57181114777668),(1222,1783483730447679532),(1223,9224385468831423414426),(1224,1053946228801650850),(1225,68727664451629),(1226,68725651431484),(1227,563000536661000252),(1228,77380587498732848476881044),(1229,468400752277372953),(1230,436895898602676292),(1231,382835107532316680),(1232,262161),(1233,999887088274006158),(1234,17593863831559),(1235,68725986992160),(1236,32988100558865),(1237,563003285440167968),(1238,9187586561773535666329),(1239,53332488618001),(1240,828761849185075333),(1241,77682819084261787967070377),(1242,972895731307806868),(1243,968391031027835033),(1244,69823731201487537983512728),(1245,495453140528291910),(1246,4058752127208035762198),(1247,77380587629352631303340213),(1248,57179302404104),(1249,7674633757517434462344),(1250,8188125278),(1251,9445854497301537136824),(1252,136904701427878),(1253,74357239914028594649227462),(1254,140754200355000),(1255,16040648878),(1256,8117414164280978440340),(1257,468430992404308006),(1258,495453140528185385),(1259,57181517430825),(1260,65288783476258500376731781),(1261,116561924366483),(1262,8389509214),(1263,9445746394417134698656),(1264,9445746396066469306528),(1265,9076870067985173766183),(1266,7969822190145161576581),(1267,136904701575352),(1268,846777897163456665),(1269,1121523315909263513),(1270,57179168186376),(1271,7047444454062500708488),(1272,1139548161390158012),(1273,846777897163235461),(1274,990895284665188500),(1275,124257968619629),(1276,262463237744553761984097738756),(1277,126458065182804),(1278,65288783476248604302254213),(1279,7969952822025031950489),(1280,8389451870),(1281,1108016365720617126),(1282,1022420481855627428),(1283,887266306565677081),(1284,1022418282630906004),(1285,8781690634858913120422),(1286,6912786473),(1287,468418346275381265),(1288,56630687973398),(1289,9187325324955051303045),(1290,57181114761224),(1291,59380608065584),(1292,8781650092566125265041),(1293,9335065929974743187604),(1294,1108016365787996358),(1295,7969952822021810364549),(1296,9445872513899606802629),(1297,1024110),(1298,138004548583588),(1299,8302007727800557535380),(1300,1153058408234655928),(1301,1787965337627713540),(1302,794715),(1303,7822234720708013883476),(1304,7181500464),(1305,968371786755506323),(1306,14429888659),(1307,846776246755033110),(1308,6936791013409513742357),(1309,180243),(1310,204819),(1311,815235655193903188),(1312,53332421550112),(1313,9187491977934352736390),(1314,1153060607593251003),(1315,8389402711),(1316,990910679573217461),(1317,1139529467276443829),(1318,1117015317564457080),(1319,7674638256168252801157),(1320,262472608247997008846717829164),(1321,27490542338055),(1323,130299510718544),(1324,6980165699),(1325,6494033124651959386247),(1326,486445940736655439),(1327,22542136057878),(1328,59380608065616),(1329,127558852575396),(1330,972895730905170070),(1331,8389361723),(1332,1117010915222388856),(1333,8187682863),(1334,990895282047778849),(1335,107),(1336,74960337607122626161082516),(1337,401455),(1338,1139542110049312935),(1339,3288719382),(1340,549493036112388155),(1341,382823562190323717),(1342,468430992672809039),(1343,168797668150216573936684183442075429158916),(1344,876638),(1345,770107),(1346,990910129817288852),(1347,67076719501344),(1348,25389988159855548839403526),(1349,108312969494662),(1350,22542136057876),(1351,3837107435808439205893),(1352,990910129817288885),(1353,972895727079120967),(1354,8188076111),(1355,901179),(1356,66800715437450194964250757),(1357,68725651497020),(1358,8389091360),(1359,1819512527466668073),(1360,76473708635052092945629336),(1361,981902380337037398),(1362,12684599388),(1363,262471701406026817888745537580),(1364,50583642480708),(1365,1139547059999326328),(1366,76473266007791356970631330),(1367,468430988847120392),(1368,999917878961037335),(1369,7674638256168252850309),(1370,108308875231240),(1371,14942340134597927993410),(1372,14610298741271156064322),(1373,1121517267924459668),(1374,123159329734855),(1375,103366442524835),(1376,9076798001593969074199),(1377,609136625549340423124380074134),(1378,9076770979996205965510),(1379,5132058759699407531524040141357188),(1380,74357498236005667501834374),(1381,468430989316923428),(1382,138555311235258),(1383,69823657410009289765077124),(1384,8117490733720645304465),(1385,7674638264415596716172),(1386,14831853593),(1388,1153058410315055273),(1389,6912622639),(1390,17614360195764927892965315670062546948),(1391,1112492474403037348),(1392,990910129816936596),(1393,9150566960191495512184),(1394,1153058408234418329),(1395,88859811269304740122779671),(1396,9335174032859279851704),(1397,619044376919506660841263349906),(1398,9335065929974743072916),(1399,40878426359450087458638480498427609236),(1400,1108009217821393049),(1401,127556503502957),(1402,50780529785106249844555816),(1403,124255820685381),(1404,74357424381469331744276614),(1405,9187514495383337353363),(1406,972878684850626695),(1407,6913015887),(1408,54710092132703402162421800),(1409,1108013067185234055),(1410,126455112474729),(1411,7969822190145161560199),(1412,7969961814928219381908),(1413,135805256892580),(1414,990912328840544404),(1415,140754468642997),(1416,626464158657640977000998150292),(1417,756688860038086696),(1418,9187550532977523703905),(1419,56631359103061),(1420,56631157776469),(1421,6789122479188201316485),(1422,129757943226564),(1423,136905037242564),(1424,9076770979996407218326),(1425,815243901531111464),(1426,136905171460193),(1427,101167217918085),(1428,1013430876867567764),(1429,57179168251921),(1430,9445872506202488479932),(1431,563003285842878496),(1432,52232909922324),(1433,990910129817165977),(1434,1013431976446263501),(1435,1126035162276708530),(1436,68726054076466),(1437,828755250437578897),(1438,990910679573217413),(1439,68725986992153),(1440,1108005919353659542),(1441,53327991848980),(1442,1139534415481462938),(1443,5838905369),(1444,1013428677710069908),(1445,9445746397716005191833),(1446,67076786634805),(1447,1237086),(1448,136904700715105),(1449,136904700600414),(1450,8191210140627440353415),(1451,1153058409375654104),(1452,5839020054),(1453,8302025742199402438809),(1454,633901773859697305627943149716),(1455,7382827025),(1456,2751725585),(1457,8120967235),(1458,9076798002144061571207),(1459,1548320),(1460,9187586561223779877033),(1461,9076798003793396162695),(1462,8302034753247350751377),(1464,9076798003793396162710),(1465,846777897163497620),(1466,846776247090618516),(1467,8302007711854148894868),(1468,76473782453557429170470960),(1469,53330340872209),(1470,8523368657784919343254),(1471,9335065929974743187652),(1472,7859141737249454194841),(1473,56631359103058),(1474,9335065929974742679685),(1475,972894631594926228),(1476,810740302977540228),(1477,140754200355032),(1478,1139510223473770644),(1479,999917878962151559),(1480,8560307183028324827285),(1481,981901280825409620),(1482,1121518367436087431),(1483,1024103),(1484,1013422626436186257),(1485,954847243642388564),(1486,16040845486),(1487,74357498236005669179801735),(1488,1121523314097201287),(1489,136904700829793),(1490,9076838537839242788999),(1491,75264192600716641195188359),(1492,9335097460669625434244),(1493,9076770979996205637767),(1494,8744680027829260558468),(1495,586853704657659565798866616452),(1496,74357129229057803783684231),(1497,1153045214564942040),(1498,1139529467276443801),(1499,8117490718327079862417),(1500,15053034108739421585474),(1501,139102651064473),(1502,9445854492353130815685),(1503,16040706225),(1504,8302007711854148878472),(1505,8302034736750447935623),(1506,1153060607593439420),(1507,846779546632364201),(1508,986407079945396372),(1509,50583239294981),(1510,71939646596776409689276550),(1511,4564057206446336809721012212007047),(1512,2751668241),(1513,9445854497302006997205),(1514,51682885672985),(1515,8707908162161353261224),(1516,563017030610559046),(1517,15089819494550180372486),(1518,563003285440069692),(1519,981897982155882520),(1520,959366236768223379),(1521,6308945945),(1522,7382720599),(1523,170161456337575601869779096912309474443270),(1525,7969952822025031721107),(1526,41210611658986026595257867047145750676),(1527,7859069662060277170216),(1528,563000534513369133),(1529,47834259144711),(1530,53332153114646),(1531,57181517570089),(1532,14832083004),(1533,950360688592978068),(1534,1139538264241643693),(1535,9335097460669155811461),(1536,490949539357368390),(1537,1153058408234393753),(1538,1121531561642492073),(1539,130306356584580),(1540,130306356584585),(1541,9076870068535266394165),(1542,68726859505751),(1543,828746454143238280),(1544,959366236499771539),(1545,6678482547142590365841),(1546,71939646596776409890603142),(1547,131406002446470),(1548,609136625549358436973200851078),(1549,9445854489604955504793),(1550,5030592243528567605032049909596296),(1551,1153060609606721724),(1552,9445746396616225054880),(1553,53882177339442),(1554,9187541525218714075156),(1555,1139547609352544409),(1556,1153060609606910157),(1557,8707908162163501007045),(1558,1139534415213011092),(1559,9298267022916855431323),(1560,8117540287059636330629),(1561,123314344747336099095494722),(1562,1837535725022232626),(1563,56628204609558),(1564,140754468692149),(1565,47831507476500),(1566,5192910944804581875748044407046296),(1567,4094124070),(1568,495453140528414807),(1569,47830433693704),(1570,563017029469773901),(1571,1315079681783144452),(1572,1008890439305035872),(1573,3210030734989714432004),(1574,1139548160517742780),(1575,9445746397715199795360),(1576,57179973738535),(1577,1139534415213011140),(1578,307042379040141845761037533250),(1579,68727664771117),(1580,8302034716959037333646),(1581,901142),(1582,262472003526792244406432153644),(1583,382838957635182617),(1584,8634089656273022886021),(1585,53332622811168),(1586,977398225181523992),(1587,8486263457566811160592),(1588,1121515609998917656),(1589,1116976830227726456),(1590,252559716987521837668862312452),(1591,12876304794493026664514),(1592,262463237744553761983627837444),(1593,1134986279256858705),(1594,163426221028544491710826299398),(1595,7969822195092963901585),(1596,9335174032859279843512),(1597,60480119644208),(1598,7382769751),(1599,1008926177124515936),(1600,262470492037476332790507159556),(1601,468427693399597124),(1602,8560118009301034123397),(1603,1153060608667254963),(1604,67103352950413652806238343),(1605,262472305979671137239970709570),(1606,549710667369995814319500083332),(1607,7449518127),(1608,67077457903695),(1609,8560329705974398263431),(1610,19949194593124084025966596),(1611,119687567288493311217205314),(1612,8744770122914773704864),(1613,2150158272886700103058918511525892),(1614,8707881132868618190980),(1615,8389492796),(1616,6510313559),(1617,9076870067985174806567),(1618,262474118076930293647676858374),(1619,9076870068535266394151),(1620,117661570228361),(1621,382843355748802585),(1622,32040297801484556246286402),(1623,609138438938087858917432672390),(1624,6912647209),(1625,8188076119),(1626,382835107062530056),(1627,8389042212),(1628,2535571103424878000936832075251758),(1629,56628405936150),(1630,468430989316923400),(1631,1071984270166507591),(1632,7932928701997742456968),(1633,47830433603591),(1634,1368086),(1635,6789163015433339715717),(1636,51682885648403),(1637,8117454704923626340485),(1638,999908531435151495),(1639,7969822201690503454867),(1640,15772065897),(1641,9335065929974877429893),(1642,6510272537),(1643,534850247008244319655849689222),(1644,1318960),(1646,1450016),(1647,10884056418588134064165),(1648,8389042224),(1649,1842030525804879918),(1650,6912983127),(1651,563003286044237904),(1652,828761849185206425),(1653,6509953049),(1654,1472713363241877508),(1655,972894631594852505),(1657,68726725238869),(1658,126457663250575),(1659,6912548886),(1660,468400752277356569),(1661,7674566190327676338309),(1662,4501446958981254275122),(1663,68725986992181),(1664,90713736257586),(1665,571996308418526274350874902681),(1666,743151116342337544),(1667,1548336),(1668,491561),(1669,17593863929875),(1670,15771443241),(1671,32989308690468),(1672,483366),(1674,8302025743299115614368),(1675,1013428127954239648),(1676,68725584339012),(1678,468427692728123400),(1679,14647106643978392584196),(1680,5030592243528567699616438848528534),(1681,67076786634771),(1682,8389501009),(1683,57180980633648),(1684,468418346275381273),(1685,843835),(1686,743151116342337561),(1687,2150098843603384418182525842767876),(1689,68726725271643),(1690,123315045764145496331927584),(1691,15089828501747556081668),(1692,554003234286264358),(1693,129198455169064),(1695,1783486482448072748),(1696,117661570228375),(1697,1024045),(1698,60480119504941),(1699,6912983081),(1700,1237045),(1701,307041169819187842248950194242),(1703,222108731654193),(1704,262474117818675876615743135750),(1705,486445940602413104),(1706,25389877416325868257591300),(1707,4026966057),(1708,116561924366473),(1709,563017030140862524),(1710,468418345805676589)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2590469,get4 s2590469 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2590469 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x206c11b85c90f65 0x240417542678c96 0x39408487c705a6 0x9ae11b85b50456) (w 0x9ac5f68d3b0f8d 0x152c115845f0382 0x88c32580b11002 0x334411b426b84ce)) (q (w 0xf460798962878f 0x16f44098c931799 0xf1c3e388dd040a 0xf342f0826704d6) (w 0x206c11b85b50bc6 0x343411b42678c96 0x474298848a84d7 0x2c6058844504ce))) (q (q (w 0x8ac05881351001 0xaf440040b184ce 0x8e411d816684cf 0x2f342c4858b1516) (w 0x1ecc1338c930962 0x1fd42de881304d6 0x8ac11b85b50162 0x177c2f1864b1036)) (q (w 0x8ca058c5e1079a 0x6dc4d04167809e 0x12240268c948457 0x8de0028445105a) (w 0x123211dc02d0469 0x49c67b42678726 0xaf6268862a84d7 0x14dc244840313b9)))) (q (q (q (w 0xeee1dd85008727 0x1afc246806702cd 0x13d454d41679a6e 0xf3628d8196878f) (w 0x19c246804f0461 0x198434e4067824a 0x177e2fe8c548bab 0x30cc23183d70ab5)) (q (w 0x1afc62380668bc3 0x34a2033c6f302ce 0x30ec230816787b2 0x178c53783be8bc7) (w 0x2d64033848d0802 0x30ec07780e9024e 0x2f54266844505ca 0x17641b983be8bc7))) (q (q (w 0x10045ac853518b6 0x2f542f2c445091a 0x3a40938b5900ce 0x118c1728c3b01de) (w 0x8ca2f1c4450bc6 0x52a118c231188e 0x119c093848d074a 0xa44470464b888a)) (q (w 0xbfc1a689910f6e 0x135431582d105b2 0x1aec35f8725077e 0x192418d838b071a) (w 0x1e1c3d887a5088a 0xc3234ec0b10802 0xdcc34e46d78b2e 0x1114246882d027e))))) (q (q (q (q (w 0x1c2e163861c8d3b 0x3bc07284610d39 0x178c093864b01d2 0xefc1c686be8d3b) (w 0x123420087b10f4a 0x10ec210479d899a 0x9b42fd80ab0032 0x5cc04f86170e42)) (q (w 0x64c0cb817502e2 0x29c410081ff038a 0xf641f087b7069a 0x13bc3ce83d509fa) (w 0x19243d6869d08c6 0x3bc0728787027e 0x20b4294864b01d2 0x1114093848d070a))) (q (q (w 0xefa34ec0b10bc6 0x53402486bf0bc2 0x1e9434e81bb0a56 0x192c07480ef0f62) (w 0x20b4222848d0802 0x118a2f0c5e3024e 0x14d42f283bf02ce 0x11144818401024e)) (q (w 0x178e0e28c3c82cf 0x1ee403387c502cd 0x19e22280e901e2 0x14dc3318c45077d) (w 0x19c5ea41678a6a 0x119a033c64b0bc2 0x111407785e586ee 0x6ec2ad406780ce)))) (q (q (q (w 0x1e8c078864a8d3b 0x1c12033c5e100ce 0x4a435f45e185b2 0x1a842688387077e) (w 0x122402683dd000a 0x192e1bb8445105a 0x1e761bb83871901 0x1114232864b08cd)) (q (w 0x1ece1618a308c97 0x8ea325ca810c95 0x8c547423b804e 0x8c01482348f8f) (w 0x19c11b82c30feb 0x1f403042378c96 0x176c31548018142 0xce4177480b8bba))) (q (q (w 0xce41ab481383ce 0x258c35d898d153e 0x100c33483be9037 0x206a40fc6a30d42) (w 0x1454188dd040e 0x20b42228489009a 0x8dc07580f31502 0x1464a42378c96)) (q (w 0x1a8a40dc04d0c97 0x79c0ea487d8c0a 0x1afc39141d585a6 0x229605080609113) (w 0x140439483870dfd 0xe2c65648e187ba 0x25363158901870e 0x29561ee88e10cf2)))))) (q (q (q (q (q (w 0x2632547c7250c55 0x17ba54dc2bb056a 0x13d438f4ad787c2 0xcdc6874b5989fa) (w 0xed61da83ba96df 0xeee11782071319 0x2fa607981e91101 0xce41998a9f0775)) (q (w 0xd5a1ddc2d305d2 0xd640df8bed8582 0x3256372833b188f 0x1e72668c6230cf9) (w 0x311a3cec373071a 0xf846a94c4785ce 0xdc5c44cdb8e36 0x349c2668cda9713))) (q (q (w 0x123409486ae99b7 0xf7428088e10e52 0x11942338b310a62 0xb4c5f9880b17d2) (w 0x311c1dd4501888a 0x1b844b186bb1016 0x2fcc28080eb0d5e 0x2fa4002844505a6)) (q (w 0x8dc2988067046e 0x140669383be8777 0x76c10486070b3d 0xec2104c71f1106) (w 0x1b86391859f044e 0xf1c34183df0a01 0x202c19d8a67153e 0x1afc3704501888a)))) (q (q (q (w 0x82409483fd080e 0x19e452a862b091a 0x13e427e81e7066e 0x119c4408b3105d6) (w 0x2fcc4058be908ca 0x3252104c44505a6 0x824075896309f2 0x1422282d317e6)) (q (w 0x1404231467997d2 0x3ac5ed86bb0cf2 0x8dc03380050412 0xb4c5f98be90776) (w 0x17f45474209888a 0x1141d843bb8d36 0x140620083fd091a 0x1ac118804b0919))) (q (q (w 0x140438e86f1071a 0x4a451d45018002 0x1a6e16182348cf3 0xefc35f802d004e) (w 0x19e453785370a02 0x119423383dd1662 0x3d2280c005088a 0x1b8600282c30fea)) (q (w 0x80a470c0230765 0xb0c30e4a3b8be6 0xc3410586e094ab 0x2a3c09586e0951f) (w 0x8dc10485010cf2 0x2c4136406780ce 0x8de058834a8413 0x1d3a136c0b111e9))))) (q (q (q (q (w 0x2c447e434b8162 0x1b8605889908a03 0x87a3a7c0b111c9 0x2c4474421f8162) (w 0x4e058801291cb 0x7200cc0b10031 0x2c4556401d8162 0x23d60588c6091d3)) (q (w 0x25d2144c0b10511 0x1f1c07a40b18162 0x9e40f740f5800a 0x4bc39d48fd845e) (w 0x264608e8a1092eb 0x19a547c0130e95 0x7439d40678446 0x7400c873e953f))) (q (q (w 0xb4c5f94aad8026 0x2a3e00c8a8e97e7 0x1941d84c47803a 0x7840ee830080cb) (w 0x4c00e872098c3 0x3941a68b72992b 0x188c680859096e7 0x33c634186810bce)) (q (w 0x1a0a686c08f0081 0x188c1744d0f8676 0x346e38387229a27 0x2a7a698c5cd14c5) (w 0xd5a54fc0130032 0x34ee1748c7504e2 0x34f619983390e09 0x35363bd80f10f81)))) (q (q (q (w 0x1232689cd130d01 0xd345ba4d53871a 0x354e0958d529abf 0x9226b0c1f91a61) (w 0x29405f4cdd99ba 0x3ec08387489ac7 0x359e0b982089acb 0x14040cb81930126)) (q (w 0x35ae1ee84669ad3 0x182690c1c11a41 0x23726b6c2170156 0xa0c34c4d6f842a) (w 0x35ce08e882c9ae3 0x2a7a144c1710511 0x32526bac43b087a 0xadc1ad4c958032))) (q (q (w 0x14044fa82089aef 0x34dc1fd83be9af3 0x3bc2ac8a4118c6 0x318e1b185310282) (w 0x5f269bc0d50e95 0x4bc144417d8102 0x25364a6848c8513 0x20404385b10e75)) (q (w 0x35f614c82149af7 0xde423182bf19b5 0x1c0c35986fd02ce 0x13c10a86f50df6) (w 0xc342cb829905b2 0x11142468c5b0612 0x119c01183ae82cf 0xddc64d4d7f86ee))))))) (q (q (q (q (q (q (w 0x36061ec871a9937 0xde4233842f11c1 0x85437a87030d66 0x19a420185970532) (w 0x1a8409486a311a6 0x1114244804d00ce 0x3bc35f4379905a 0xab40d848e181d2)) (q (w 0x14c403381669b07 0x19e400285370a6a 0x59e1ec83a880cf 0xa226c2c6050d3d) (w 0x312c23342898036 0x19e42228c9b1afe 0x1403384870256 0x308a033c5350a6e))) (q (q (w 0x7e45314c238e46 0x12241b1837894c7 0x303a033c44500ce 0x9e41744c0f81ca) (w 0x1a7c30983569b0f 0x198c19d8d898cfe 0x363653583569b17 0x7b26c7c6050c31)) (q (w 0xbb41758d9184ee 0xb4c24383089b27 0x326c0b383be9b2b 0x12346bf81290d7e) (w 0x142228bf31b2a 0x35fe29b853500ce 0x35f646e8d7d0d45 0xddc64d86bf1845)))) (q (q (q (w 0x146bf83789847 0x14d429b8c9a9aff 0x3ac0028bf308c6 0x19c2228d7f08ca) (w 0x19e537800506f2 0x173c1bccc190b5d 0x35fe50887c29833 0x16bc6cac9cf0b55)) (q (w 0x5926ccc5cf1b2f 0x12226cdc1cf097e 0x318e222882d18c6 0x130a6cec4451421) (w 0x11146bf4d9f8d4a 0x368665482509aff 0x25626d1c4f908c9 0x7d446b4da58b9e))) (q (q (w 0x4bc09987e69b4f 0x36ae285878e9b53 0x36b621d843d0f1d 0x1e3a6d7c1bd12fd) (w 0x198c4a64db18a86 0x253627a84fd088a 0x7e4084830105a2 0x20ac29485e29b67)) (q (w 0x19dc23f845f0d4e 0x210417e45e3901a 0x13bc6d985e29083 0xc122f1c067000a) (w 0x11142f18aa512be 0x21c3f345e383f2 0x16c4084817d02c2 0x47409387830392))))) (q (q (q (q (w 0x178e033880d0bc6 0x4740938d210f05 0x117c2f1854b17ea 0x296a2f1c06708fe) (w 0xd34420495f80fe 0x296e15282089083 0x19c41081f91081 0x27a61a689e89083)) (q (w 0x27a2690c5f30411 0xa7c0d84db383f2 0x36de46b82089b6b 0x21040938db30f05) (w 0x178e03385e31042 0x23945e38a051b6d 0x21061278253053a 0x2f1e04380810e75))) (q (q (w 0xcc4168894d1175 0x4240fc83050602 0x25360848d9b023a 0x28243a480870695) (w 0x7040fc85b102fa 0x17e20beca470212 0x25340be4db387da 0x162a0bec5e3000a)) (q (w 0x1b84182494d980e 0x94c127829d0212 0x17440fc85b1178e 0x5f62f1817d0f42) (w 0x16aa574c4bf15d1 0x162a6dbc69f0bf6 0x36e61828a090d1e 0x21060fc889d1081)))) (q (q (q (w 0x2ea244ec90d0705 0x2104043808106de 0x117c2e881f90b62 0x31b20bec17d0bc6) (w 0x2ea634f806f0c0a 0x162a5b4c64316d1 0x1604531834b1812 0x36ca531c1f90ba2)) (q (w 0xc142c6858b0516 0x30260fc85d11412 0x16342c5803d180d 0x1df42fe8c40980f) (w 0x326c021873e9b67 0x2c9c08085370a6a 0x205c4158a3d08ce 0x2c9e0728005088a))) (q (q (w 0x2c9c6ddc38b1205 0x18f42be84451b66 0x7e42e88c09180e 0xc022bec45f14c6) (w 0x2c9e3178633180e 0x226c26186a50af9 0x17440fc8b270cba 0x5f42f1847f08be)) (q (w 0x15f6148820882fb 0xc1416e81f10411 0x257a0f8c6e105fe 0x17a465c45e38596) (w 0x30260e9875692bf 0x306265cc12f0e95 0x146c00e4db380a6 0x2e5c3e14dbd8a16)))))) (q (q (q (q (q (w 0x370625f89e71b7f 0x1f026e1c44508c5 0x1dc46e08dc5948e 0x19c0be87c90f96) (w 0x35fe0938d7e9b83 0x16ac02e80591b05 0x16044e48d991832 0x8140e28d7f0c86)) (q (w 0x14a42e8847f1266 0x5f403387c91056 0x360e0938d9c9aff 0x5f46e08d7f0f95) (w 0x35fe0be87cb1b8a 0x1a940cfc4bf033d 0x366448187709b33 0x11143528da50f9e))) (q (q (w 0x19c0be87c91afe 0x23fc5a987ce9aff 0x1f0429880670f92 0x2fd20bec17d1afe) (w 0x10ec04f48ff824e 0x37066288c6c9aff 0x371633b86a71765 0x203423f845f098a)) (q (w 0xc4429484ef00ce 0x37263ce89029b8f 0x19c6e5cbd50f05 0x5326e3c3111b8e) (w 0x373e03a8dcd836e 0x19c2948dc51019 0x91c12280c69b8b 0x17e41a483029ba3)))) (q (q (q (w 0x37442c685910c7a 0x10ec053846306e2 0x7e40db8dd18ece 0x20340e280e50cee) (w 0x21246e84dd38622 0x19dc0fc81c51ba6 0x1e3c0728311101a 0x11146e2850b0a36)) (q (w 0xc44033880d024e 0x1314033878310b2 0x371c22f831108fe 0xc443c18127105a) (w 0x354c64d484980ce 0x6ec2ab852f08c6 0x2cbc6d180e9088a 0x111442481bb09f2))) (q (q (w 0x19c1888783000a 0x3941a68a369093 0x7e40338783024e 0x1c6c1ee8894965f) (w 0x37162668da38a6e 0x20b2665cccb0705 0x1e0c0938b2f1b8a 0x21626e3c0671042)) (q (w 0x19c4108dc7165e 0x371e47f8782965f 0xc444248b2f00ce 0x19c0be8875000a) (w 0xe1c1d748498446 0x11146a988e1077e 0xefc1c38902965f 0x1184597806911c2))))) (q (q (q (q (w 0x374627a84fd088a 0x28f42228dc91129 0x1d3a6e4c4f51ba2 0x51c1d94dd18706) (w 0x27241488d949ba7 0x28443e182150b02 0x1aec37c830d040a 0x19346e9814d00d2)) (q (w 0x49c22281c50aea 0x3a43e486a50ba2 0x19c43a877101de 0x25c438d83d90446) (w 0x13bc3e08529099a 0x1dc40028dc90f96 0x19c0be88751092 0x49c41684610446))) (q (q (w 0x5f403388750ee2 0x1c6a326c8490446 0x37246d14dd386e6 0x133403388750ee2) (w 0x1dc4093864d105a 0x88c002817d10ea 0x2382326c0671092 0x190c2328c190086)) (q (w 0x1f0c2c0858d0472 0xdc41b98d83077e 0x174400284451b86 0x14d429b864d0f92) (w 0x21243b88127105a 0x88c033817d10ea 0x14745d9464d88fe 0x49c5fa864c9b47)))) (q (q (q (w 0x88c0be88750ee2 0x12220bec0671092 0x226a326c3910a6e 0x21262e881f9164e) (w 0x21226d5c51b1b55 0x36f454748498622 0x14646234a8f8a16 0x14dc4154dc38a12)) (q (w 0x375615b8d8e9b93 0x5a46cd80fb178d 0x25d26cdc1cf097e 0x17ec2d649758266) (w 0x37660db87669baf 0x215c09581291a75 0x376e11182d30676 0x2084033817d0fca))) (q (q (w 0x215c0be4ddd80ce 0x27aa6f0c11d1bbf 0x146ed4de3862a 0xe2c4de4ddb82fa) (w 0x366a6f2c5fd137b 0x326c2334d9b862a 0x366c5a387849bcf 0x5f46ee8ddb1bc2)) (q (w 0x30ca354c6a91b37 0x2f72641cbdb1906 0x7046634de186e2 0x37a614e8220998f) (w 0x1f726f5c253049e 0x17ec63e4ded88ba 0x203c3548def964a 0x205a354cddb1b36)))))))) (q (q (q (q (q (q (q (w 0x203c3548df1962e 0x220a354cddb1b36 0x13d44414df38c06 0x14c46b94df589fa) (w 0x37de2e68a1c9ae7 0x20ea6fcc3bd0ecd 0xc540cf4dfb8662 0x37f60ba8190833f)) (q (w 0x37c26ffc3151b49 0x1aa43c283151b4a 0x376c6cd880f1bba 0x366c6ed880f0e02) (w 0x190c60c46a982fa 0xb4c0f2890e8e03 0x366e1c28dd69833 0x20526ebc1bd11c5))) (q (q (w 0x19a44e24ddb9046 0x326c6f8c5351bbb 0x2844095812908ce 0x2682700c4450c9a) (w 0x59c2314e03837a 0x121c5ed8c9b077e 0x14dc2228ddf0256 0x377e0be80eb0a6a)) (q (w 0x374e2338dd308c9 0x1aa433b84451bbe 0x35f26efc5350a6e 0x3cc6bec6b30dea) (w 0x20b4094812b0446 0x3816222882302fa 0x24342c6868f1995 0x22040f28c070b16)))) (q (q (q (w 0x20542c085cd1c0a 0x117c28e8ddf1046 0x7243f2817d088a 0x1aa4033880d0f06) (w 0x2246eb87669997 0x326c64184629c0f 0x3ac295852f088a 0x320e0be84451aa6)) (q (w 0x354c44a86791935 0x14bc03387e5088a 0x19c3f28c830a56 0x47470381629907) (w 0x7040728e07905a 0x1bac6c94e0980ce 0x2254705c3770d5e 0x3824416812b0252))) (q (q (w 0x332c2a584c11906 0x11fc11187e508be 0x5f4033878305a6 0xb2c16482089907) (w 0x4842228de69997 0x14dc29a8dd28243 0x383633b84451c13 0x19c35480f10fca)) (q (w 0x5f2707c17d1906 0x383c64181bb104e 0x384409281209c23 0x1f94707852f0a56) (w 0x5f464180f100ce 0x377a090cc8317aa 0x3812092c0670fca 0x49603381250fca))))) (q (q (q (q (w 0x256a641c331032d 0x22042c085cd03ca 0x1114700881512b7 0x5f40338e0f8fca) (w 0x1a82092c1251c23 0x39460e4e138cc2 0x7042a5847f08be 0x380c3b38089023a)) (q (w 0x19c3c1812517ea 0x13146d141259c22 0x4fc23f845f0a52 0x49c5a18bd5101a) (w 0x3c409080670d52 0x377a090c17d024a 0x48435486a50faa 0x30763ea8e04824b))) (q (q (w 0x79469885811139 0x208c40388810ba2 0x474222845f198e 0x2f543bd8315105a) (w 0x5f40928c1d0d4a 0x49635481210d4a 0x227641686a98a62 0x4a42228b831af9)) (q (w 0x1aa444e812b000a 0x5f40798223024a 0x35f260ec44508ce 0x11145c18c1d06ee) (w 0x1435481250446 0x5f444e81290256 0x197c25f8806824b 0x15e2354c3151b4a)))) (q (q (q (w 0xb1c44b489d897e 0x14c40028dde983b 0x35f40028e049afb 0x379e0028de69bbf) (w 0x2222702c12b0252 0x19a4233862b06ee 0x379c1c388689113 0x4ac6ef84451112)) (q (w 0x5f4169882d0252 0x21a66be80051632 0x87a444c3550c39 0x1c044e782ad00ba) (w 0x17c411c89c90b56 0x119c1b88b1f0b1a 0x173c321844508fe 0x2baa6bec5811b4a))) (q (q (w 0x852575c0df02e2 0x7a40ea4cdf99be 0x99e095826683ab 0x1dbc3d6864315d1) (w 0x27344034ddf8f5e 0x38561c2848c9c23 0x385e20a840d0aed 0x182c20d841f1225)) (q (w 0xabc46089c89c33 0x386e30782a9055a 0x1f0270ec437141d 0x386a70fc7c31706) (w 0x305c5644e1b9c32 0x326e1b08c9a9c43 0x220a711c12b0915 0x28ec2c64e258c0a)))))) (q (q (q (q (q (w 0x16c2d74a3b8b12 0x38a62e287a29c4f 0x20ea715c61f1389 0x1f1241dc97b1b22) (w 0x17762ee85db169a 0x80a4bdc9f1100d 0x8146cd4d91801a 0x30cc1c388ca9c5b)) (q (w 0xb4c71182eb17b6 0x2302717c4450a62 0x175434a4e31854a 0x38ce35d8d3c8bab) (w 0x34826f9c6051be5 0x17c46144d218ce2 0x17f4592877c9853 0x18d45eb4e358bf6))) (q (q (w 0x386c5924e378d22 0x38ee1ed87449c73 0x38f601a80330b19 0x237271fc1c11c71) (w 0x1aec69e8e41840e 0x39161c28ac89c87 0x3882723c1c71c71 0xedc5924e49801a)) (q (w 0x2e2a1dbc4350b8e 0xc5c4ac4e4b897e 0x2e2c2e584bf1c9b 0x1a5469086989c9f) (w 0x130c5c54d218a02 0x55c0ae8e389ca3 0x25665c585cb12b2 0x117c7288e5388fe)))) (q (q (q (w 0x19842044e5588fe 0x4a41bb86ba8813 0x2fd444a8e231a7a 0x1e6469082911c5e) (w 0x21645c184ef1022 0x39542228531000a 0x57470d8c0a912b 0x160470884c302ae)) (q (w 0x164c3218b8b0b96 0x208a605c47f08be 0x38be4038e099c12 0x22543ea88091816) (w 0x1a6244ac4450cee 0x17de28082090bee 0x3932605c3831475 0x393c44a4e4d8b96))) (q (q (w 0x395e0078c0a9cab 0x35c62f98d7111ad 0x396635d8d3d0ee9 0x1f644bd83310ee9) (w 0x11146e947759022 0x2f5429b85350e4e 0x28c42a5867700f2 0x1df2393c5c70586)) (q (w 0x28c439380051c12 0x111433b85c70586 0x384c3ba47278a96 0x208c3cc8d210522) (w 0x73c2ba85291c46 0x111428e8727097e 0x1c9e44a8e550a96 0x1dd623f845f1ca1))))) (q (q (q (q (w 0x24bc48e84191c61 0x386c2d585a900be 0x394c708815702ba 0x11fc5c585cb0b02) (w 0x1dd63ba86430b26 0xefc5ed838d1195 0x328427b84f1080a 0xb0c5188005088a)) (q (w 0x32c440348958b8e 0x1c9c3ba889512f7 0x225eace4f0eeb 0x7145edc5770846) (w 0x14742fe88230a52 0x3c4222877d0b8e 0x384e69e83569c13 0x1e6435d8d210522))) (q (q (w 0x15d429488231c46 0x3cc222851d039e 0x28c425f800501d6 0x2f5470485c70586) (w 0x1eb2393c7270eea 0x392c3bac47f12b2 0x1eba4acc7271c9a 0x1e943d889591c02)) (q (w 0x1dd43b749598e4e 0x3c43b78e4b01e2 0x12fc28e8b4a8eeb 0x2e0c41187ad0a52) (w 0x3c43b787750f5e 0x1c9e222872712b2 0x11fc0e08d731c71 0x25662e38c7a8eeb)))) (q (q (q (w 0x1c747094b4b8586 0x2d2c2ec86050c06 0x1442c84f709e2 0x29b40a74b4b8586) (w 0x1a3c34680370076 0xdc458f858d1476 0x16042e5807908ce 0x18642f38c249477)) (q (w 0x29b616185c7088a 0x70446082a51225 0x123408e8419082a 0x16ac1c2805f125e) (w 0x29b45eac5fb0b52 0x172c2c08a3b0ef6 0x1a945a5847f0c86 0x1f544048e2f088a))) (q (q (w 0x1a9433b84451696 0x1d141378bd69477 0x2430c842f0bce 0x19dc536c2c30b8e) (w 0x12225a5c405000a 0x30962fd85a9070a 0x2d2e2c084451696 0x16045a58c2517c9)) (q (w 0x208c40386430b96 0x29b25a5c895088a 0x1433b85cb0b02 0x28ec5a58535080a) (w 0x16045ea87270d4a 0x32c440386430b96 0x11fc51d88951a9a 0x28ee39386a5088a))))))) (q (q (q (q (q (q (w 0x34f23bac7750f59 0x1dd43d74a6d856e 0x111466a876f1706 0x28ec39386a50f5a) (w 0x2c942fd8c7a8e4f 0x171c2a58e1f0586 0x14746904775888a 0x196425f83169477)) (q (w 0x1f0435285cb1716 0x190c39387a30eea 0x227428c884c9697 0x72425f86a50af6) (w 0x72c28e8bda97ab 0x208c29488970eae 0x1a945a587d30f86 0x171c16187750f82))) (q (q (w 0x1c9e22287270f46 0x23ea3bac1e705d1 0x389435148fb820e 0x14c442c84f709e2) (w 0x2d2e1998339080a 0x27414280991939 0x384274845c97b7 0x13a65a58e0c81c3)) (q (w 0x20b40948c2308cd 0x10142c982d31c46 0x1f943e484e9088a 0x13a46ed87271032) (w 0x1f243f28819088a 0x1ac11944e98e4e 0x1f2427489849697 0xe6c2d744e98e4e)))) (q (q (q (w 0x308e03e87e697cb 0x20642228d531c85 0x3ac07987b50fca 0x309639387c909d2) (w 0x2bc05582af195d 0xb0c6128356993b 0x2e6a612c7270f6a 0x191463c4b9b8216)) (q (w 0x32be2568cd298f3 0x345a3d9c5c50f65 0xd9446f4cd3838a 0x237e2db8a1686cb) (w 0x2b0a50bc5bf1979 0x31840f84ac38c8e 0x340e2a08d0283e3 0x24023cec3630f39))) (q (q (w 0xd846a5436786ce 0x24062eb895e86c3 0xa524afc2a71939 0xd8c40f42958422) (w 0x207e5188cda86c7 0x2c42442c34d1109 0xd3408b83050a46 0x11d42c1865e9463)) (q (w 0x145434884b90c62 0x271e35289c70c5a 0x340a2f1c1c30bc5 0x176c1b34b11896a) (w 0xa2607d828886cf 0x21ea1b1ca8106c5 0x2ba42edc34d0212 0x14c471a86a290f7))))) (q (q (q (q (w 0x320266dc77b193b 0x582640c42f00e2 0x7043a4813300a6 0x27a444282011bde) (w 0x172c32183130212 0xe9c11a4d038b02 0x16342f381e514aa 0xb0c2e383710b12)) (q (w 0x352e71d861a9a2f 0x35ce61d8d0319b5 0x584100807d0e7d 0x71c08489e9110a) (w 0x2fd4701811d0ec6 0x239c4034ddb91aa 0x336c1898d731bb6 0xa9410f4cdb9876))) (q (q (w 0x17c42fd85ab0b52 0x147451d86990baa 0x1a94416811d069a 0x172c414876d0b02) (w 0x10ec3a8421f8c86 0x15dc2f8874d17be 0x147461c81c50d32 0x87c2948d17069a)) (q (w 0x190c2e585811052 0x87e66d86a51876 0x34222eac8e70ef9 0x12fc4df8d738662) (w 0x1a9410f85d50626 0x1d5210fcc3b19b6 0x1dbc2eace031c8e 0x1eb45fa86b7023a)))) (q (q (q (w 0x325235bc21f08fe 0x1a642bb85f10876 0x72c1a6851d1872 0x20b46e785290eaa) (w 0x1adc352812719b7 0xc4c6ef4e01843e 0x1adc2a58e010ede 0x1eba35bc21f0b26)) (q (w 0x2c5e10f86b7162e 0x87c35b8d830f5d 0x1d5403e8b009bbf 0xb1c43089d902ca) (w 0x28441ab811d0392 0x2ba431989bf0662 0x377c3b78313097e 0x1ebc58b87ad0d4a))) (q (q (w 0x1114393821f0d6e 0x6dc03a814e843f 0x270c2af81b08d6f 0x16ac029805d055a) (w 0x86405287011392 0x26fe0e585810c86 0x1a946c18d7d0f85 0x2c065a388ff0f82)) (q (w 0x4ac0948e0b08cd 0x88c22282d3105a 0x1f0a58bc531000a 0x14c458b8b5396a6) (w 0x1f044ad8806962f 0x87c22285b9162e 0x256c2ee886892b7 0x1df22eec21f088a)))))) (q (q (q (q (q (w 0x1a942a586a91afa 0x256e18a8c1a8d53 0x1dfc43485b90d51 0x2c042ee86a512b6) (w 0x367a2eec21f0ba2 0x2c9c6dc865d02b2 0xc4442081f91092 0x117c10f85d10bba)) (q (w 0x5d4575421f88fe 0x81470d85aa8bbb 0x190c42b88dd023a 0x14f46d846a98b02) (w 0x256e2dc88149093 0x13a43e488191c1d 0x105c6a044e9843e 0x2c0610f8dca95d7))) (q (q (w 0xbc0b181711845 0x13bc084834d0326 0x11fc26084e910b2 0x71c5fa811d08be) (w 0x14c45808e030ece 0x3562017c21f101a 0x7e46b08841121a 0x228464d4b178b02)) (q (w 0x119c416812b0252 0x87c2028819088a 0x306e2228e049143 0x19e4186820b1bcd) (w 0x111445085351836 0x228610f84051032 0x171c1d48c81075d 0x2c046e284689837)))) (q (q (q (w 0xe0c01a884110d6 0x16046b0890d06e2 0x7e42da85b9102a 0x19dc45087b50242) (w 0x13a43f2881908be 0xbe017854b043e 0x16d42dc8b171029 0x13a60ba81ac843f)) (q (w 0x1df2039c0731b99 0x23fc3b788d51bde 0x2cbc2178d289143 0x201c2e585811a2e) (w 0x20b42e388e70a6a 0x20243d68079024e 0xbc00288a10ef6 0x47471f8dda9143))) (q (q (w 0x14c4189847f105a 0x4742ea87ae9603 0x14c45808bf51046 0x201a2eac44508fe) (w 0x27a468181e51596 0x1eb416185c70626 0x175645087270baa 0x20640178c630f05)) (q (w 0x22543e448238a62 0xeca44ac7b5005e 0xac01184350b8e 0xb94416812b0c96) (w 0x14c4411813f112a 0xbc2ea87b5101a 0x208e04181628bab 0x15da44ac5c70469))))) (q (q (q (q (w 0x33142d548a1838a 0x2b1c5644acb8c16 0x49c5658019003a 0x72c21d85769597) (w 0x373c41687630a52 0x2b2c186820d155a 0x18d461c851d024e 0x1a940c1862d0c6e)) (q (w 0x65c6bf85768307 0x2b2e5ef81c50a86 0x2b2c093818319b5 0x8042f885851476) (w 0x266434c81dd03fe 0x1a9428e834d1872 0x1c9c2ea802f01ca 0x60c189887a8307))) (q (q (w 0x244a0c1c7270baa 0x21242bb47279b6a 0x10ec3c74849838a 0x79403c889490f7) (w 0x3943c1834d14e2 0x60c3da82c3005e 0x1fd46254895984a 0x2c062e3882d1597)) (q (w 0x28da58bc5f317b5 0x39401082011896 0x176a597c2e50fca 0x385403085b302be) (w 0x2ec1f4809e8bb7 0x2b2c2ed81630ae6 0x2ac10e8bc3055a 0x8245978da90fce)))) (q (q (q (w 0x111422f8581162e 0x5cc0b881970f3e 0x3941a681cf0326 0x2c0429485c70a3a) (w 0xb0c61282e5112a 0x175401787e50f6a 0x2b2c50840bb8306 0x11142e380bb102a)) (q (w 0x1ed416187e5005e 0x2ee61282e50306 0x1df43a881c31c71 0x2fd408e8b831c06) (w 0x3534222847f11fe 0x26fc3ab4183805e 0x16e43e18dcf1716 0x5f42da81271476))) (q (q (w 0x11fc07887c50f12 0xbc0c186a50176 0x1aec1638e128bab 0x1c044df80430ea2) (w 0x1df42c08b8b0432 0x16d451d82910b72 0x1dc443480eb01e6 0x1754002876d0efe)) (q (w 0x2ec23f81830d4a 0x38e46334183805e 0x380c08e81c102c2 0xc5409f847f17ea) (w 0x70435488068bab 0x2ec23f85b90baa 0x21a42da802f01ca 0x17560c180bb14de))))))))) (q (q (q (q (q (q (q (q (w 0x5f429885b916a5 0x2ec2ea87c10f8a 0x2ec0c183151b32 0x17565b9802e8307) (w 0x60e05d81830622 0x176e15f82b70e0d 0x3940e085311c0d 0x11fc260880d0176)) (q (w 0x1f24078878308be 0x371a260c183005e 0x2034260821f10d6 0x2ec090822308be) (w 0x237210fc1831032 0x35e41488d5318da 0x1e7c3f28223088a 0x369c28e80f301d6))) (q (q (w 0x16d42dc88150b02 0x87c0788783039e 0x39405d88190242 0x4860c187c9005e) (w 0x15cc3b383e910f5 0x65c0ba84c51b9e 0x20b429481c50326 0x1e0c1a6851d024e)) (q (w 0x39422f847f10d6 0x60c05d8223005e 0x2ea017c121043e 0xbe01781210baa) (w 0x2ee3d685bf100d 0x232c4698e2d0d45 0xf8c1c141218a62 0x87e2e180668307)))) (q (q (q (w 0x16f43e1402f805e 0x239452282088983 0x1aa631a86948bab 0x21ae12b833318e9) (w 0xbb243dc1331971 0x29b41ad42d785ae 0x26fe3528bd2912b 0x21362ba86d11099)) (q (w 0x15ca522c3851569 0x147c64a4a6d8876 0x11544484ab58a1a 0xec23e48918206) (w 0xd6a565c381047a 0x22541ac4b018566 0x23c08a8196912b 0x150c05381b0962f))) (q (q (w 0x6c420780c6965f 0xdf42c74b73814e 0xa7c1044b838be2 0x5cc04c857c9787) (w 0x1aec0c981971a7a 0x8f22bec021022a 0x20d25edc58103f6 0x13625fac6351b2a)) (q (w 0x14140b6844b0cd2 0x1b7c396871d18ba 0x375430e8d3d085e 0xccc1aa86970bce) (w 0xbc33b83310672 0x136603f88a482db 0x1416198835516f1 0x310a36fc2d505d5))))) (q (q (q (q (w 0xe3418686791752 0x49c4258005122a 0x17ec65f891496f3 0x49c662812718b6) (w 0x88c2c98b789753 0x213c716887096f3 0x40c3a5484f92a2 0x2d1c61d87a290e3)) (q (w 0x40c428495196f2 0x2de621d8b9290a3 0xce4177827106b9 0x14c4093884e9847) (w 0x309625c8b8a909f 0xa645ef83d51105 0x1a7c1cd85350a6e 0x198433788350d42))) (q (q (w 0x312e102877f000a 0x179c2e18dd51949 0x7543a08c4b189a 0x237409581290afa) (w 0x164c0e2885110ae 0xcc43bf876d000a 0x1ddc29183390666 0x1984659457d805e)) (q (w 0x312c35686949897 0x1ddc19885230ef6 0x22044c2857d005e 0xce44c2457d8f06) (w 0x25442be877098c7 0x14c441981208afb 0xc2c027848e98cf 0x1a94612430b8256)))) (q (q (q (w 0x30960178777091f 0x15f46128def0ef5 0x2b9c46e457d92a2 0x19846db495190ae) (w 0x24ba573c62d0c6a 0x170c30b4c258032 0x16ac20b8c249903 0x11ec058837d0b5e)) (q (w 0x18b431b86710cde 0x8d2612c5cd0b02 0x741b44cb38582 0xe041be83d30032) (w 0x23c0b887369973 0x241265fc193032e 0x336e291866f08a6 0x1b32681c5cd1751))) (q (q (w 0xc3433c87f50416 0x340c3d18e290586 0x1f240028127005e 0x75a366c57d168e) (w 0x33543e041d783ce 0x1b3401787bd091e 0xb4c0eb41e7968e 0x22c400e41d7800a)) (q (w 0x345e0dd814c8d9b 0x350601c80350181 0x4ac16182b718d9 0x356642b835711ba) (w 0xe340df843900c9 0x1b2436586af0dca 0x20d2032c00501ee 0xba41d7816d070a)))))) (q (q (q (q (q (w 0x19401580290046 0x215c46e8129040a 0x1dfc002857d05a6 0xbc3bb877b0a2a) (w 0x1dc43c184050b86 0x112c245406583ce 0x1bdc4a8416d8a6a 0xb0c15b86e5931a)) (q (w 0xd641ad83330672 0x79c3b8877f0b26 0x1b2407b406580ca 0x34fa364c0050d5e) (w 0x10bc30e861b0bda 0xba24a8c71f1536 0x1b2254dc6c90052 0x122c50a80cd0046))) (q (q (w 0x11f41c6844306e2 0x328427787e308ee 0x11fc2e18435098e 0x152c3c1877701ca) (w 0x1134664448b8a62 0x15f424580649993 0x35a2032c1e7005e 0x171c3fa448b8386)) (q (w 0x8146cd88ca9a7f 0x14c418388330d46 0x1ddc247877b0b9e 0x1b22465c2d3005e) (w 0x34fc0958d69819a 0x1dbc01782c310ae 0x79c3b8857d1196 0x15f6085806580ca)))) (q (q (q (w 0x232e16182c70ea9 0xe6c2d9841f00c1 0x2e160878b849a7f 0xde26bec0a10181) (w 0x77c0e48163048e 0x18ec318847f06da 0x20469f8cb89aff 0x2bb41c08d7f0436)) (q (w 0x114c22a863b0c62 0x15f403284bb1436 0x42c5bb457d8632 0x15f603284bb0afa) (w 0x2e143a54b779a92 0x2ddc25d812f0266 0x35622bec0650afa 0xb4c4c282e90052))) (q (q (w 0x11ea5bbc8570252 0x1a6431b8ae70b06 0x148c5bb83310d2a 0x237435682050216) (w 0x7525c2c0050b26 0x294a69fc8810cf2 0xb4c69f8a538256 0x120c35d83ba9a7f)) (q (w 0x2a0c18486790416 0x7a469f8c3f152e 0xeea6acc2d31102 0x2a5c18486a10906) (w 0x294c0ea86bb0cd6 0x2e143e043bb85a6 0x26122bec0650afa 0x58a54dc2d31536))))) (q (q (q (q (w 0x27c4e4807d00b6 0x1d2463f828d0736 0x18dc01c83ef104a 0x2ed4448847d1792) (w 0x42c2918193032e 0x2da204fc4bd0662 0x27c1ab4b85862a 0x12f45c287ad0586)) (q (w 0x2e143d682c319b2 0x1942be84bd091e 0x1b942e18dd4813f 0x173457386970bce) (w 0x237410287f30f52 0x147419c83330662 0x215c0958a9b0fde 0xbc2c9813f0cf2))) (q (q (w 0x15f63fa86c8891f 0x123c2e282c31a7e 0x2a6c19987f3000a 0x4fc33c88570256) (w 0x1fdc3de8065005e 0x2e2a247c02f013e 0x123c69fc4bf0d4a 0x194017809f0fde)) (q (w 0x3324105857c891f 0x2a040028d5911ba 0x2dda2bec2c30b8a 0x319a6acc0050b26) (w 0x114c23b4d7f8b9a 0x143422984749b07 0x6a427381b09b33 0x1d9a273c0a516e6)))) (q (q (q (w 0xe6c2d94b7380ea 0x2dfa6cdc60b043a 0x30c3aa4d9f8c6e 0x26fe31689be9b63) (w 0x2d7625c851516b9 0x28863378a211b31 0x2cb434a85831b3d 0xf4c1b64b2d8a2a)) (q (w 0x1a5459689be9b3f 0x28424dfc4b90a2a 0x49c0a64b2d8c52 0x32ce03b8cb29b6b) (w 0x16aa55fcabf0f11 0x33943d74db7854a 0x1e8c2988d591b73 0x35661988d09161e))) (q (q (w 0x3252625cc4b0d29 0x148c6254dc59b36 0x174c71b4c4b9ab2 0x19242c988df0bce) (w 0x2c3c1a7809f100e 0x356662587ad0586 0x35626e3c09f100d 0x237c6e34d598a46)) (q (w 0xb943d682c30bce 0x2c3c34c87c11896 0x312e6ac8c4b0a46 0x140a57ac08315e9) (w 0x1f40b04c6f98de 0x16442c085d29ab3 0xdc42f381e50b1e 0x1dc507861d046a))))))) (q (q (q (q (q (q (w 0x29c4b24a0f858a 0x312c32486ac9b8f 0x1b926e5c54b1897 0x237419c86a30532) (w 0x2a065408a831536 0xb4c1858cc919ca 0x376e35686988617 0x4fc111802f0615)) (q (w 0x1734420430b9b96 0x1f3a6efc089061e 0x13bc3f18d5f1afe 0xc2c44784350aaa) (w 0x347a185cdcb005e 0x176430b47e38252 0x9c1bd4d1f8bae 0x23ca6afc3b10752))) (q (q (w 0x14c418548f3823a 0x185c1f08c6e8617 0x17340904d7f8ab6 0x1a8c24485970efa) (w 0x372c29888d31066 0x31ba090ccd50616 0x1df2185c52b0a5e 0x170c0904dcb80ca)) (q (w 0x38061c589148243 0x201c3d680bb17ed 0x14a467240bb8242 0x310430f884697ef) (w 0x18ec5bf4c418bfa 0xea42f383710b12 0x170c6204b7f94aa 0x2ddc243857c9c0b)))) (q (q (q (w 0x12ec0178b7f10ae 0x80a2bec7d90efa 0xfdc04b8591006e 0x14f45568cb90be2) (w 0x10e42b987630a86 0x1f0c0e4857d0846 0x1ebc28a86490ba6 0x38143be84bb0b86)) (q (w 0xa8416640978176 0x1f40e9843b018e 0x1d343ed87630146 0xdc41c08bfd1972) (w 0x2d6c576863b08a6 0x1df425d80970222 0x1ebc28a86490ba6 0x25e05d8e050f32))) (q (q (w 0x7945508b470f85 0x25c09f8079046a 0x170c70287af0586 0x4643a040978c92) (w 0x2ee13888de8147 0x237a150c2d510d5 0x15f615f83391b0e 0x95415b8d4b1ba9)) (q (w 0x2a0437285350c0a 0x12c09483330672 0x101446e885716ee 0x1f64111802f0cee) (w 0x95670280971022 0x2d6c187863f1701 0x1df412a87c303f2 0x38144038515012e))))) (q (q (q (q (w 0x1b965a382558242 0x49c1a68117146d 0x95437287c303f2 0x25e2e18e05012e) (w 0x27e04b8121013d 0x1a5c12ac5870605 0x192418d8a308dcb 0x210404087488fb7)) (q (w 0x1dea435c30f0b62 0x2f6c04f886b1752 0x25c0908c4b0b9a 0x21ae0728c3a8243) (w 0x237e1b48d9b11c9 0xcc446f8d090f0d 0x114c1c08cb90dca 0x18c431b863f08aa))) (q (q (w 0x12ec0888b5b15da 0x25c3ed85150b02 0x2f923edc121013e 0x114c1b68cb90436) (w 0x286c576863108aa 0x31842e68bdb0b02 0x237e25d830f0222 0x210c51bc2a30499)) (q (w 0x2a06058820900a6 0xda2372c34d0dc9 0x18cc16f82dd1502 0x11fc61286e49503) (w 0x358454081210a2a 0x2f6c6d3809f03f2 0x25c2c087db0b9a 0x1db2372c09f022e)))) (q (q (q (w 0x237c2e686e51752 0x25c09087db013e 0x27e2708526812f 0x1282090c4351a3d) (w 0x26a2270c451095a 0x1f6e19886e5837a 0x314a46fc5cb0b51 0x32e423a49a99972)) (q (w 0x2a8627c89229503 0x34ba462c8c508c9 0x2d643644b77840e 0x29b25acc00512c6) (w 0x247c2d44a6d8a86 0x14245d9491f8b56 0x53456083b096ff 0x7144838c3c9583))) (q (q (w 0x2e0666d85090c92 0x179c52a8ddf10cd 0x11043f8848f0d22 0x19bc1e283cb1882) (w 0x12d43f6854b0a12 0x7242bb84bb0846 0x14245bf8b810b86 0x2e06156835290cf)) (q (w 0x2ece0f081e30c81 0x2f963de802f0f7d 0x309604b802f0e6d 0x2a8a433c53d10cd) (w 0xbc3c84c3b8be2 0xbc5c94c3d8f2a 0x18ec2d94c4b9546 0x347e31d84a099b7)))))) (q (q (q (q (q (w 0x314a697c58d1616 0x6400e83d306d2 0x352e21e88f51726 0x2dfa0ccc53f0331) (w 0x4d40b44d878a76 0x368e2a08da29b37 0x377e29986030d45 0x38160a680230291)) (q (w 0x381e19e833518b9 0x7ec2c680350499 0x2b740378a149c13 0x185c62a85ed07be) (w 0x237a2f6c52d086a 0x11d246fc6430b02 0x1dd2705ccb90a26 0x1c242524775867e))) (q (q (w 0x1c2631686370cc2 0x1194022802706c9 0x1160a4814f08d2 0xd6a594c1171651) (w 0x11c6384a7794ee 0xc34702814d05b2 0x29de51e8a770612 0x31c6319863f0941)) (q (w 0x38361b5836d0941 0x291c29a85371915 0x1cda707c0671056 0x385627784f91522) (w 0xcc41a68bf90e75 0x2f741a6873a9c37 0xcc470d8b330e6e 0x283a5eec3710e7a)))) (q (q (q (w 0x1d1c2f74e1b8872 0x14c46724e1f8e0e 0x38b62e5858c9c4b 0x303658a85fb1819) (w 0x1fba457c035115d 0x16ba717c02f012e 0x2f92718c1df03c6 0xf4a71ac7bf012e)) (q (w 0x31e461e4e378a16 0x17f439f4c3d938e 0x78c0ef8a0a9c73 0x7740f08ce89417) (w 0x37ac04482ce99d3 0x77400b825d0496 0x92e2e8826303be 0x92a167c31319d1))) (q (q (w 0x92e3cf8593062a 0x1d2c1258cb10e41 0x6c0088017059e 0x13ec33e424b8f3e) (w 0x92e125876c859f 0x2722674c2c30e41 0x365632185cb1b2a 0x77c3cf824b0f32)) (q (w 0x273a125c26303c6 0x191c2d585af04c6 0x443d08c250e7a 0x77c0f180170036) (w 0x38ee21e8b349bd7 0x288a71bc51b1c6d 0x390e2d58e3f8bf6 0x37ac0ef81e30c8e))))) (q (q (q (q (w 0x5c1bc4e478f32 0x15ca1bcc1e303be 0x305425d8e4b8a2e 0x17ec29487970392) (w 0x77c511882b18ce 0x2c2a60ac01703c6 0x30545e683c10706 0x1e541bc8a230bf6)) (q (w 0x77c0ee8deb1c8e 0x5c008879903c6 0x1e2444783029617 0x7740f083310676) (w 0x59e1ee8166982b 0x22ec33f83e11c1d 0x19c3d08c150cc6 0x1e6c3c68795184a))) (q (q (w 0x16d400d80170022 0x217c2524deb9616 0x114423f882b0a52 0x6c00887370962) (w 0x2e0c5634e0f802e 0x78c0ee8e0f0f42 0x6c008873708a2 0x60c2c74e0f802e)) (q (w 0x2bdc1d44e478ae6 0x1c8416184350c3a 0x5c008801b0b9a 0x39362da81e303ba) (w 0x391a553c273154d 0x2dc41e985191932 0x1e5c25a85410392 0x77400887a11c9a)))) (q (q (q (w 0xe5c1c2864703c6 0x60c11b4e4788be 0x774008858f0d4e 0x219429c423783c6) (w 0xf4c64c823690cb 0x1e5c25a81c916e2 0x217c22f83970c8e 0x14a433b847f0022)) (q (w 0x1e240848302846f 0x13e445d83310676 0x217c723882b046e 0x11fc32481dd03c2) (w 0x191c50583971c1e 0x445858deb0f32 0x128c08e8c5a846f 0x1c0a6f5c4b50a82))) (q (q (w 0xe541e9871307aa 0x212c4b2804d083e 0x1e34134826306a6 0x393425584570f36) (w 0x1a8c516853310be 0x37ac3cb847f0d3e 0x2c2c2d187990b42 0x5c00882370bf6)) (q (w 0x8dc2fd86a30a52 0x309451187a0883f 0x8dc2fd841f0f2a 0x8de00b80110036) (w 0x5c6128c9f0f41 0x218a20fc0110036 0x153429487970976 0x1894340848909de)))))))) (q (q (q (q (q (q (w 0xea421185990c3e 0x107c2f3858f06e2 0x1cdc0f181dd182a 0x30943d085bd00ce) (w 0xe2c008801b002e 0x163c1b883a90c22 0x78c0ee841f0bce 0x16f40338c150716)) (q (w 0x92c11b8c250f42 0x1db400b80110036 0x3945fc8476883f 0x12c42288c15130a) (w 0x5c00d80110e6e 0x16845dd87a08b43 0x5c00d80110e6e 0x5c008801b0e7a))) (q (q (w 0x2f7428b87968b43 0x28fc59989ff0606 0x114425885a10f12 0x1cf40ee81e10e6e) (w 0x168600b80110036 0xacc15c82d91105 0x288c20384cd09fa 0x20ac45d8357060e)) (q (w 0x1c84106834d0f42 0xc0c1808331061e 0x1e6c3c681dd03c2 0x1db420f85a1046e) (w 0x5c00887890496 0x4243c442b38036 0x163a159c76d0566 0x115c1e942b98be2)))) (q (q (q (w 0x3ac079800a8b47 0x2374109800b85a6 0xacc2d0878d130a 0x1db41258237083e) (w 0xf4607583d093ff 0xaac00580031b25 0x1af465888dd0426 0x1e344c686ef1a7a)) (q (w 0x8dc1698adb0f36 0xacc4ff83330672 0x1db4125841f0b42 0x84c1c7859e846f) (w 0xace22484648497 0x10341d0438f81d6 0x107e4ca84648743 0x16860f181dd0f25))) (q (q (w 0x2a5c3838bb90ab5 0x6ec3cd878d1152 0x185c15f85fd046e 0x16e421a85fd18f6) (w 0x14cc7158afe8edb 0x31ec15b876d0f27 0x17e23b6c5b90bfa 0x27da2d0c58b0b42)) (q (w 0x220a4cac1e303ba 0x2a7427d867b14ba 0x6ec1ac879b0f1a 0x33ac15b82bf099a) (w 0x216c0a7467b846e 0x1e2418180e50292 0x78438e871f1a7a 0x8dc3cd878d03ba))))) (q (q (q (q (w 0xdc44ca485b8662 0x10d420389710c2e 0x17ec5058e3892e3 0x13dc0b38d7f070a) (w 0x309439e897110b6 0x33ac15b867b0f42 0xd6449588bf099a 0x5c008801b0b86)) (q (w 0x6ec21a879b0f1a 0x168c563467b846e 0x4400d85b3072e 0x168e0f181df002e) (w 0x1cfa42dcce918f5 0x5c00d80110eda 0xe144a787208edb 0x6c2d585b30b9e))) (q (q (w 0x78c0ef80170022 0x173c42d4971846e 0x5c008801b0b6a 0x216c4e78e3090b7) (w 0x19143b689710bf6 0x4400d85310e7a 0x19ec3cf8263002e 0x8dc0dd84350ab2)) (q (w 0x77412e85a08cf7 0x17a441845a183c6 0x2e343c4476d86e6 0x7740f080e501e2) (w 0x216e28b847c9063 0x36524b8c3e50ae9 0x265613181e303be 0xe0c1f783e30191)))) (q (q (q (w 0xfd41f380c893ff 0x7444ff858f0bf2 0x1cfc10685a49417 0x1c841618237132a) (w 0x4400d85a10ba2 0xbe44df4a3f802e 0x15d252ec6a516ba 0x24d40c4879517ee)) (q (w 0x1cfc5ae89bf0ba2 0x5c008801b132a 0x28fc28a84b90d4a 0x297418b867b0f2e) (w 0x28fc61e8237027e 0xf4a4cac67b0f2e 0x30842bd858f07ce 0x77400881d113fe))) (q (q (w 0x1adc00f49ff83c6 0x23428e89ff14bb 0x98c12e85d1059a 0x361c11b8831027e) (w 0x1cf425986450cae 0x444ca8791005e 0x1e5c35280170036 0x1682166ca3f0cf6)) (q (w 0x141c2ba49958b6a 0x91c1228a0a93ff 0xef400f8a0b8636 0x7140c18576947f) (w 0x179c2c786a70a82 0x77420f84ef193e 0x19dc33d879703c6 0x107e3c88011059a)))))) (q (q (q (q (q (w 0x107c0728a3f18c1 0x78c0ee825d0b42 0x19dc09f867b0f2e 0x5c00d8011059a) (w 0x4fc5058a5c883f 0x168455f830301ca 0x78c0ee81e104ba 0x19dc172867b0f2e)) (q (w 0x5c00d8011059a 0x2eca12ec41f0662 0xd8220fc4570cde 0x1cfc1fc884709a2) (w 0x301c2f885cd07a6 0x2ecc221846708ca 0x1e6c0f181dd0d2e 0x443d087910cf6))) (q (q (w 0x322268c01b002e 0x91c1228095087a 0x1e642fd8bf50b46 0x77c33088470d3e) (w 0x19ec3cb81d104c6 0x1e8428e841f09a2 0x374a0efc67b0f2e 0x185c31084d507fa)) (q (w 0x179c2fe88471152 0x18b432386970e7e 0xc6c115801f03be 0x147409f879b0f1a) (w 0x19ec3cb87a11062 0x4400d82cd0f22 0xd3455f8303002e 0x7740f0825d0f42)))) (q (q (q (w 0x170c3f341df85ca 0x5c00d8011059a 0x107e28b8b2884bb 0x19ec3cb825d03be) (w 0x198c6c441df846e 0xc0c2d0c33109a3 0x26540338737022e 0x77c3ca8c250f42)) (q (w 0xb343f381dd03c2 0x77e00b801b0022 0x77c3a58b47046d 0x78600b801b0022) (w 0x2412166ce17125d 0x10ec2708cb90c5a 0x2cac1d4801f070a 0x150412e847506e2))) (q (q (w 0x108c28b8451095a 0x440f0873d19a6 0x19ec3cb80170036 0xfbc6418caa84bb) (w 0x1d2a270c3710706 0x6c00881df1b16 0xae41e945a3802e 0x1e4408d8b2f09c2)) (q (w 0x1474483825d038a 0x215c115811d003e 0x98c0f181dd06a6 0x4fc33d879704d2) (w 0x77c3a581e10e7a 0x6c00885a30f42 0x1282008c237002e 0x1cfa00dc6450966))))) (q (q (q (q (w 0x17ec2fe82050b66 0x12ac08e8c5b061a 0x441b6836b06de 0x29f40a08dd2803f) (w 0x316c30f862109aa 0x1cfc2fe88471152 0x1f9c2e1801f0c8e 0xd7c39a85410036)) (q (w 0x19dc2a5836d06d6 0x441b48c530e6e 0x12d409a889e83bf 0xf3c0ef8bdf03c3) (w 0x441e183c906d6 0x2e5c323873e83bf 0x15040ef873b003e 0xafc709874a803f))) (q (q (w 0x13dc528888b0e3a 0x1554302866109de 0x28b46ef86a30d42 0x1cdc21a882b0e76) (w 0x14a425884b70d5a 0xd7c39a84ab094e 0xf2463f836d06d6 0x77e00883cf0786)) (q (w 0x118c015800b0c95 0x187c310859d08ca 0x22a44238c5b0a9e 0x288c39d8bbb0e6e) (w 0x1f9c39f85b70bfa 0x217c0ef86450c8e 0x7c63f81bb17be 0xf0c1e483cf06be)))) (q (q (q (w 0x12aa00fc47f0022 0x7c49841df90be 0x1cec00883691c2a 0x9762fd88de83c7) (w 0x22d2131c92b18fd 0xb641844269803e 0xafc15b83590682 0x1d2c0f1867706b6)) (q (w 0x4742578737104e 0x6c2558e0d18fe 0xdac1e787350a52 0x441b683c30792) (w 0x16a200dc645003e 0x22a42fd873f0b9e 0x441b5836f0d46 0x191413487210036))) (q (q (w 0x1a8c4a18c7e8037 0x14e20f1c5290a82 0x166439884010bda 0x188c30f84d50e0a) (w 0x22a45cb8847152e 0x191c39f85b70bfa 0x29dc08e81e30956 0xd6c51e82bf056e)) (w 0xdac1e7835f0e6a 0x441b683c30792 0x6c3f3801f08fe 0x37))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,67),(3,122602056712224),(4,60480119504937),(5,25995041365473771955331078),(8,163),(9,119860593524869),(12,119860593524871),(13,968354193227153433),(14,119860593524883),(15,968354193227153441),(23,16979255381),(34,262471096758649569834780794900),(40,999917878961578119),(41,9076843046387410083975),(50,1139537711398584407),(51,66527433515093),(57,22541666271249),(75,139102516093015),(79,9298167940976408625307),(81,64381978300462753186365464),(88,1040433780048076967),(92,1121523314164293729),(93,544994935452311589),(111,12081062043),(112,117661972979867),(122,257507245719818251383861297158),(144,7181500513),(146,9482387620504831451221),(179,57180846399558),(182,6107619350),(183,216060074876946),(190,6235476935654773530676),(193,116562259910788),(204,77379554463065167384281233),(207,1153058408905384089),(220,53332622385169),(234,262463237744585285533027155974),(235,2150150837085292667578302660231172),(236,972878684850651272),(237,26643054691),(239,609133602644441523648340197462),(240,123709488152729),(243,9335092931777203462169),(245,144296672570206817091529700672278408347654),(246,1315075283132653572),(247,1315079681447600132),(248,828761848916811924),(257,810742502202318980),(260,102266259734690),(266,10847144907794660253702),(271,8120885333),(272,126455515504774),(277,204817),(280,88255421988844984502124548),(283,1335320),(285,468412297619251205),(286,1044959372659425413),(289,9076870068535266394247),(293,60480119693319),(298,8744644003431160627348),(300,1806001728584532012),(302,136904701427823),(304,120960776315013),(305,8265123243004034531360),(307,56630687973383),(309,56630687637529),(310,9298203972522273767557),(320,9445872477612233072813),(323,8560239617486827618436),(324,999920074293977235),(326,1067474069577007252),(330,57181517258799),(331,3355828239),(336,2435235959247418310662),(341,1252047978764632082),(345,50583239294995),(348,1139534964297597092),(350,441403896880578610),(358,77379554481079015601078406),(359,563017030879158349),(363,29139474219027),(369,102266662445202),(389,2515281263461092059099099814264898),(406,1121523864994226360),(407,1108009767241474203),(416,37480611392548597437677612),(421,9298280533713791295624),(424,1135011022027194523),(431,80273342496835),(432,37480611550193828399530053),(433,224306680922183),(434,32039670540121858879045636),(435,445905846972022855),(436,887298196832829572),(437,896305396087570564),(438,950348591616016516),(439,124804368744580),(444,1108013067185864867),(445,1459212463857246212),(449,116561924366468),(455,50583239565331),(457,68725315878991),(458,12027736550504854511622),(463,8302025743849005645984),(464,126457864577158),(474,1567320846489067599),(475,136904700600361),(476,1130525566757953671),(477,262469584900286167515547189252),(478,4026736657),(479,15053020595190753755202),(481,923326993851793540),(483,68725584339004),(484,932334193106534532),(486,8301958174457740820620),(487,986377388634980484),(488,14647097636781151133702),(506,16913375373),(514,712783),(516,1153060607592718397),(517,10810269458237556883522),(527,123709488275637),(532,15053020599039849799746),(536,53332018831392),(551,14757823148216879308818),(558,981902380739747986),(581,9335043388883439091857),(583,1139537711398125655),(584,1237042),(585,68723033841696),(593,999917878962077846),(596,1153060609405583580),(608,1035926878462746676),(616,1024060),(620,7305671852795540676743),(627,4543789646985258791548578461524104),(628,999919526551486614),(629,47833453846550),(640,139100905914530),(642,76473782453511248071335969),(680,60480119693382),(702,544992183317839917),(703,26106183779),(720,1548413),(722,26391030841369),(723,67625669918740),(726,1071984270166769830),(728,99517144965267),(746,77380587498728999716487330),(749,224857241894961),(750,75566940541929766276989083),(751,307040565614518935669856370754),(752,1819512526996881452),(753,95119098388615),(754,46734747271173),(759,1639378441399271468),(763,77380587498742194661343394),(764,138554371571884),(771,33551491928950896100589612),(774,16040902830),(775,16040706222),(787,60480119693350),(805,1918569482702643314692),(806,56630687973455),(825,9076816018191838306482),(826,138555311210682),(828,712723),(835,1044959372122824868),(836,92368640614409),(845,57177356402696),(846,53332488618009),(852,1153060608063275196),(855,1751936540138848260),(856,67707446749699107198189704),(857,1769950938648330244),(858,101716705206406),(859,1677885457),(860,1751958533056086060),(861,1823994134176776196),(862,3318039),(863,1842008532686258180),(864,7748447747163028619411),(866,138554371571901),(867,3350793),(868,3099161102320341663748),(869,3252501),(870,9224371956932157210771),(871,3318037),(872,9445872495206566863053),(874,3252503),(875,61029808136214),(876,1153060608666992819),(877,3350807),(878,468427692124086289),(879,32989308690452),(880,103915996954786),(882,53330340814865),(883,3318049),(884,8117490733720645353617),(886,3219749),(887,3252517),(889,3350821),(891,3252519),(893,3350823),(894,1769972931565568044),(895,14352044320389790793794),(896,75264155684703894810968198),(897,14499618272979467206722),(898,1819512527466643500),(899,1842030525603495980),(900,138003206561942),(901,59380607877137),(903,3252549),(906,3252551),(907,3318087),(909,307041169819187842248950251586),(910,14942340130748496445506),(911,14610298737421724516418),(912,756685010740740136),(913,27381252195),(914,27112816739),(915,999896434793955470),(917,495453139857178701),(918,3318109),(920,3318111),(922,80273342496875),(923,954843394345042004),(925,1134987379439861884),(926,963850593599782998),(927,1035908187637710950),(928,684627416702812184),(930,37480722203628425615786028),(932,1008886589873487968),(933,810728206269186100),(934,4563738641),(935,1135034664614461636),(937,65592084914381524554621062),(940,9999712309),(941,65289853454939626171441202),(946,950362887616102533),(949,67707446749695258907492488),(950,68725651447885),(953,7969822201690503454870),(954,562979093835259945),(960,6980165702),(965,990910679572709523),(967,1117012568181407864),(969,6913007695),(974,32039855025580842439712786),(979,959367887847760019),(985,8121049129),(989,7859069664260307075112),(995,468396903785209861),(999,1035926876180766772),(1001,126455917699124),(1003,7859263343234412232836),(1005,103910358720529),(1006,1126036811544150194),(1007,6509895697),(1008,468396903651024913),(1009,1787976885251268612),(1011,1116972980930379896),(1013,1958010),(1018,468400752277233669),(1024,7305658334849832984711),(1029,7181320242),(1033,29140078370836),(1037,2619671858843062804484),(1039,37480537763218633274179632),(1041,65287897906426778783719557),(1042,1139548160517644476),(1043,382835107532316694),(1044,9187586561774139646105),(1045,1024094),(1046,51682885672982),(1047,779213455983067284),(1049,770131),(1050,138004213055654),(1051,108313439240333),(1052,382838957232504857),(1053,10773281374154447331332),(1054,10133848102),(1055,3355828265),(1056,9335097437577800917128),(1057,1071984270166614182),(1058,47830903496724),(1059,999527),(1060,77380403053827703516528760),(1061,1007638),(1062,42540427871886548373991834366963351604),(1063,1044962113653235737),(1064,990909028627644563),(1065,1130524467246309524),(1066,77380587570808037050065044),(1067,434198),(1068,50583374045204),(1069,1013428677709955220),(1070,846776246486589580),(1071,84122774044758),(1072,8302007711854148894856),(1073,8302034753247350751385),(1074,262472306053458114634320543810),(1075,9445872500154771120212),(1076,761166618121920597),(1077,81919455076377),(1078,8302007694811517321352),(1079,1121520016703504534),(1080,7859123705255805616180),(1081,990910679707459732),(1082,833250051756556328),(1083,1040449722765156487),(1084,855768601864618126),(1085,810732055700734004),(1086,770095),(1087,999883789940473998),(1088,3557064724),(1089,262470492037476332793191841836),(1090,139100570427539),(1091,990912327162527892),(1092,486445939729866785),(1093,1153060609606779061),(1094,972861642219094152),(1095,84122639433780),(1096,139102718173331),(1097,7674638252319962153096),(1098,222108462784544),(1099,6912606225),(1100,9297843613625530097688),(1101,9445854497302006636713),(1102,77380439947316950446899353),(1104,1153045214564942032),(1105,9335052421375286984858),(1106,7305658333200229924999),(1107,382843355748802580),(1108,843870),(1109,9076770979996205965462),(1110,138555311251631),(1111,623993417214851918167220232325),(1112,1126021967399051411),(1113,6510272534),(1114,335904),(1115,8191327264457945718919),(1116,972894631594459269),(1117,8389361724),(1118,8389361717),(1119,6510313497),(1120,67707742001203571661652110),(1121,6510329881),(1122,414377898989232148),(1123,999903580948381729),(1124,68727664771125),(1125,11275468849),(1126,117661100007558),(1127,9335160511064878760114),(1128,770070),(1129,770086),(1130,56631359103017),(1131,1139538264241578148),(1132,563000534983155732),(1133,972878684850667668),(1134,434214),(1135,136905171460294),(1136,15089819494548301324294),(1137,53332622442513),(1138,1139514621721690274),(1139,6912925737),(1140,9335115471767049961634),(1141,130299107868720),(1142,109414628261968),(1143,999903580948422798),(1144,68727664902197),(1145,11208417330),(1146,1013429776952729733),(1147,4026966052),(1148,8389607469),(1149,8117414157133347430533),(1150,722989930008403560089340133380),(1151,53332153114649),(1152,37782953658532082238308398),(1153,47834259308569),(1154,1126021967399051474),(1155,16980336855),(1156,1121518367436087446),(1157,626464158473250091408106291333),(1158,1139538264241840292),(1159,382835108740366361),(1160,53332622835737),(1161,999894785526513806),(1162,5839044633),(1163,81919790981188),(1164,1826941),(1165,130306959974522),(1166,95668787273862),(1167,74357719601440902301991080),(1168,8389492828),(1169,6510329948),(1170,1007654),(1171,1368117),(1172,1466535),(1173,6510329888),(1174,4026867744),(1175,117661570228358),(1176,6510313504),(1177,5838782489),(1178,1153058409375523029),(1179,6510051353),(1180,68725986730009),(1181,8389042208),(1182,972894631594459229),(1183,238708374114467845),(1184,8302007728900203028615),(1186,6509895705),(1187,57177356419080),(1188,999887088206897294),(1189,2751774745),(1190,8560307180278472016004),(1191,53331011903513),(1192,980480551485569099576669323305),(1193,3557081110),(1194,1013431976714764496),(1195,68010194893611054185111712),(1196,60479649480745),(1197,136354877866089),(1198,990910679572709509),(1199,9076838540038198648975),(1200,68725181423641),(1201,1787965337157812228),(1202,999903581149773966),(1203,9187586561773334241433),(1204,414377898519330841),(1205,53327991832584),(1206,8560307153885360521301),(1207,563017029805252677),(1208,77379554490087315038904480),(1209,8302007727800691777696),(1210,1134991228871409788),(1211,491565),(1212,990895284665188492),(1213,1035951066040410153),(1214,468418346409599001),(1215,53332488224785),(1216,563000536660877337),(1217,54407860551667615931891737),(1218,4026966036),(1219,8389042196),(1220,53332488675408),(1221,57181114777668),(1222,1783483730447679532),(1223,9224385468831423414426),(1224,83020040822866),(1225,68727664451629),(1227,563000536661000252),(1228,77380587498732848476881044),(1229,468400752277372953),(1230,436895898602676292),(1231,382835107532316680),(1232,262161),(1233,999887088274006158),(1234,17593863831559),(1235,68725986992160),(1236,9335065931074389057742),(1237,563003285440167968),(1238,9187586561773535666329),(1239,53332488618001),(1240,828761849185075333),(1241,77682819084261787967070377),(1242,972895731307806868),(1243,968391031027835033),(1244,69823731201487537983512728),(1245,495453140528291910),(1246,495453140528324630),(1247,9445872513349314060476),(1248,57179302404104),(1249,7674633757517434462344),(1250,8188125278),(1251,1139547610023633080),(1252,136904701427878),(1253,74357239914028594649227462),(1254,140754200355000),(1255,16040648878),(1256,8117414164280978440340),(1257,468430992404308006),(1258,495453140528185385),(1259,57181517430825),(1260,65288783476258500376731781),(1261,116561924366483),(1262,8389509214),(1263,9445746394417134698656),(1264,9445746396066469306528),(1265,9076870067985173766183),(1266,7969822190145161576581),(1267,136904701575352),(1268,1139511872942538905),(1269,1121523315909263513),(1270,57179168186376),(1271,7047444454062500708488),(1272,1139548161390158012),(1273,846777897163235461),(1274,990895284665188500),(1275,124257968619629),(1276,262463237744553761984097738756),(1277,126458065182804),(1278,65288783476248604302254213),(1279,77379554490088964776173728),(1280,8389451870),(1281,1108016365720617126),(1282,1022420481855627428),(1283,887266306565677081),(1284,1022418282630906004),(1286,6912786473),(1287,9150341722477309534225),(1288,56630687973398),(1289,9187325324955051303045),(1290,57181114761224),(1291,544992182982221832),(1292,8781650092566125265041),(1293,9335065929974743187604),(1294,1108016365787996358),(1295,7969952822021810364549),(1296,77380587557297238369304789),(1297,1024110),(1298,138004548583588),(1299,8302007727800557535380),(1300,1153058408234655928),(1301,1787965337627713540),(1302,794715),(1303,7822234720708013883476),(1304,139102516609205),(1305,968371786755506323),(1306,14429888659),(1307,72241877799447149084442760),(1308,6936791013409513742357),(1309,1153060607928680610),(1310,204819),(1312,53332421550112),(1313,9187491977934352736390),(1314,109414628261896),(1315,8389402711),(1316,990910679573217461),(1317,1139529467276443829),(1318,1117015317564457080),(1319,7674638256168252801157),(1320,262472608247997008846717829164),(1321,47832111587335),(1322,59380607877161),(1323,130299510718544),(1324,6980165699),(1325,860289794953240738),(1327,22542136057878),(1328,59380608065616),(1329,9298280536464650838185),(1330,972895730905170070),(1331,8389361723),(1332,1117010915222388856),(1333,8187682863),(1334,8302025743848468381841),(1335,107),(1336,74960337607122626161082516),(1337,401455),(1338,1139542110049312935),(1339,3911007005393234894870),(1340,549493036112388155),(1341,382823562190323717),(1342,468430992672809039),(1343,168797668150216573936684183442075429158916),(1344,8117549295912521187534),(1345,770107),(1346,990910129817288852),(1347,67076719501344),(1348,25389988159855548839403526),(1349,108312969494662),(1350,22542136057876),(1351,8302030241950336450612),(1352,990910129817288885),(1353,972895727079120967),(1354,8188076111),(1355,901179),(1356,66800715437450194964250757),(1357,3099323249499515797510),(1358,8389091360),(1359,1135026966690889852),(1360,68725987065941),(1361,981902380337037398),(1362,12684599388),(1363,2150168177918171692144604450529326),(1364,50583642480708),(1365,1139547059999326328),(1366,1035947774888738918),(1367,468430988847120392),(1368,999917878961037335),(1369,7674638256168252850309),(1370,9335047913926496157736),(1371,14942340134597927993410),(1372,14610298741271156064322),(1373,1121517267924459668),(1374,123159329734855),(1376,4990022472863264538348699038982152),(1377,70126220933327874010955926),(1378,9076770979996205965510),(1380,74357498236005667501834374),(1381,8560307184677793996933),(1382,138555311235258),(1383,69823657410009289765077124),(1384,8117490733720645304465),(1385,7674638264415596716172),(1386,14831853593),(1387,1639378441399410732),(1388,1153058410315055273),(1389,6912622639),(1390,17614360195764927892965315670062546948),(1391,1112492474403037348),(1392,990910129816936596),(1393,9150566960191495512184),(1394,1153058408234418329),(1395,138004280434854),(1396,9335174032859279589529),(1397,131406002446487),(1398,9335065929974743072916),(1399,40878426359450087458638480498427609236),(1400,1108009217821393049),(1401,127556503502957),(1402,6198795139783477764136),(1403,124255820685381),(1404,74357424381469331744276614),(1405,9187514495383337353363),(1406,972878684850626695),(1407,6913015887),(1408,3154452512),(1409,1108013067185234055),(1410,126455112474729),(1411,7969822190145161560199),(1412,7969961814928219381908),(1414,990912328840544404),(1415,140754468642997),(1416,8523409190179820552345),(1417,756688860038086696),(1418,9187550532977523703905),(1419,8117526762517664243845),(1420,56631157776469),(1421,6789122479188201316485),(1422,129757943226564),(1423,136905037242564),(1424,9076770979996407218326),(1425,815243901531111464),(1426,136905171460193),(1427,9113736524086650511524),(1429,57179168251921),(1430,56630687719446),(1431,8301967182756507205777),(1432,52232909922324),(1433,990910129817165977),(1434,1013431976446263501),(1435,1126035162276708530),(1436,68726054076466),(1437,828755250437578897),(1438,990910679573217413),(1439,68725986992153),(1440,1108005919353659542),(1441,53327991848980),(1442,1139534415481462938),(1443,5838905369),(1444,1013428677710069908),(1445,468400752277372935),(1446,67076786634805),(1447,1237086),(1448,136904700715105),(1449,9187289252721886740532),(1450,8191210140627440353415),(1451,1153058409375654104),(1452,2535563671855190409825249164050436),(1453,8302025742199402438809),(1454,9445872513349314060436),(1455,7382827025),(1456,2751725585),(1457,8120967235),(1458,9076798002144061571207),(1459,1548320),(1460,1121523315305283753),(1461,9076798003793396162695),(1462,8302034753247350751377),(1463,68723436593188),(1464,9076798003793396162710),(1465,1116971880478351369),(1466,846776247090618516),(1467,262463237744544753136515039236),(1468,68010121088617062100770900),(1469,53330340872209),(1470,8523368657784919343254),(1471,9445872500154973249752),(1472,16040583354),(1473,1139534964834541732),(1474,1121523315305160857),(1475,972894631594926228),(1476,98967322140813),(1477,140754200355032),(1479,999917878962151559),(1480,8560307183028324827285),(1481,981901280825409620),(1482,1121518367436087431),(1483,1024103),(1484,1013422626436186257),(1485,84122639843412),(1486,16040845486),(1487,74357498236005669179801735),(1488,1121523314097201287),(1489,136904700829793),(1490,9076838537839242788999),(1491,75264192600716641195188359),(1492,127558851682329),(1493,9076770979996205637767),(1494,8744680027829260558468),(1495,586853704657659565798866616452),(1496,74357129229057803783684231),(1498,1139529467276443801),(1499,8117490718327079862417),(1501,139102651064473),(1502,9445854492353130815685),(1503,16040706225),(1504,8302007711854148878472),(1505,860289795288826018),(1506,1153060607593439420),(1507,9297920205609078169724),(1508,986407079945396372),(1509,50583239294981),(1510,71939646596776409689276550),(1511,4564057206446336809721012212007047),(1512,2751668241),(1513,9445854497302006997205),(1514,76473745582598280105369652),(1515,8707908162161353261224),(1516,563017030610559046),(1517,1044962121438535813),(1519,981897982155882520),(1520,959366236768223379),(1521,6308945945),(1522,1139528367697461300),(1523,170161456337575601869779096912309474443270),(1524,46732801286149),(1525,7969952822025031721107),(1526,4026867729),(1527,7859069662060277170216),(1528,563000534513369133),(1529,47834259169287),(1532,14832083004),(1533,950360688592978068),(1534,1139538264241643693),(1535,9335097460669155811461),(1536,490949539357368390),(1537,1153058408234393753),(1538,1121531561642492073),(1539,1044959372592316565),(1540,8301845569623179034640),(1541,626467785914823264191076696196),(1542,75264192600716634483335255),(1543,828746454143139861),(1544,959366236499771539),(1545,6678482547142590365841),(1547,131406002446470),(1548,90715413979161),(1549,2150158270770784766324540019195910),(1550,843793),(1551,1153060609606721724),(1552,9445746396616225054880),(1553,29140078297108),(1554,9334710100518767632471),(1555,1139547609352544409),(1556,140754468946125),(1557,8707908162163501007045),(1558,1139534415213011092),(1559,9298267022916855431323),(1560,8117540287059636330629),(1561,123314344747336099095494722),(1562,1837535725022232626),(1563,56628204609558),(1564,140754468692149),(1565,9335119974269850337366),(1567,4094124070),(1568,6980165719),(1569,47830433693704),(1570,563017029469773901),(1571,981897982156111924),(1572,1008890439305035872),(1573,9335034403677772824780),(1574,1139548160517742780),(1575,9445746397715199795360),(1576,57179973738535),(1577,1139534415213011140),(1578,307042379040141845761037533250),(1579,68727664771117),(1580,8302034716959037333646),(1581,901142),(1582,262472003526792244406432153644),(1583,382838957635182617),(1585,3557138452),(1586,977398225181523992),(1587,127558851764311),(1588,1121515609998917656),(1589,1116976830227726456),(1590,252559716987521837668862312452),(1591,307041169708493863709275947074),(1592,999917878962077875),(1593,1134986279256858705),(1594,163426221028544491710826299398),(1595,7969822195092963901585),(1596,1139547610023649464),(1597,60480119644208),(1598,7382769751),(1599,1008926177124515936),(1600,66527836340304),(1601,990879888884990013),(1602,8560118009301034123397),(1603,1153060608667254963),(1604,67103352950413652806238343),(1605,262472305979671137239970709570),(1606,549710667369995814319500083332),(1607,7449518127),(1608,67077457903695),(1609,8560329705974398263431),(1610,981897982156013608),(1611,119687567288493311217205314),(1612,8744770122914773704864),(1613,32039855016569794759639046),(1614,1121479876609237016),(1615,8389492796),(1616,6510313559),(1617,9076870067985174806567),(1618,262474118076930293647676858374),(1619,9076870068535266394151),(1620,117661570228361),(1622,32040297801484556246286402),(1623,1139534415213011077),(1624,6912647209),(1625,57177356402705),(1626,382835107062530056),(1627,8389042212),(1628,119861063303365),(1629,56628405936150),(1630,468430989316923400),(1631,544757697290703325330637111380),(1632,7932928701997742456968),(1633,47830433603591),(1634,1368086),(1635,828755250437603461),(1636,6308945939),(1637,837766848812695697),(1638,999908531435151495),(1639,7969822201690503454867),(1640,68726725247027),(1641,123709488275664),(1642,6510272537),(1643,534850247008244319655849689222),(1644,1318960),(1645,9076870067984168173734),(1646,6789163018732612681760),(1647,2150187976193350061137708989063174),(1648,8389042224),(1649,1842030525804879918),(1650,6912983127),(1651,563003286044237904),(1653,6509953049),(1654,1472713363241877508),(1655,972894631594852505),(1656,8560172024453847810101),(1657,68726725238869),(1658,126457663250575),(1659,6912548886),(1660,468400752277356569),(1661,7674566190327676338309),(1662,4501446958981254275122),(1663,68725986992181),(1664,90713736257586),(1665,127004935118873),(1666,743151116342337544),(1667,1548336),(1668,491561),(1669,17593863929875),(1670,7231862348606625349765),(1671,68726725247029),(1672,483366),(1673,563000534983155748),(1674,8302025743299115614368),(1675,53327991848968),(1676,68725584339012),(1677,3911169165218134999084),(1678,468427692728123400),(1679,9076820523440800456902),(1680,1153060607593136290),(1681,67076786634771),(1682,8389501009),(1683,57180980633648),(1684,468418346275381273),(1685,843835),(1686,743151116342337561),(1687,70125888864912949475049636),(1688,127006747730084),(1689,68726725271643),(1690,123315045764145496331927584),(1691,6641507992001781465140),(1692,554003234286264358),(1693,19949489871648497254678534),(1694,1819512527668027438),(1695,1139547610426384537),(1696,7674732831760427630725),(1697,1024045),(1698,60480119504941),(1699,6912983081),(1700,1237045),(1701,626465669999504546960073957460),(1702,8264952076524132671509),(1703,222108731654193),(1704,262474117818675876615743135750),(1705,5839142919),(1706,25389877416325868257591300),(1707,4026966057),(1708,55616491349509745386070151),(1709,563017030140862524),(1710,468418345805676589),(1711,11953958580309893677126),(1712,127006747828393),(1713,6494042131851214160008),(1714,1008890439170834528),(1715,95669055668379),(1716,3099161103420054618116),(1717,418881500093194260),(1718,7305698876042572267655),(1719,10847144911643353612294),(1720,9445872504003532390573),(1721,1548329),(1722,9298172442926566744188),(1723,385056),(1724,76472675441738631538278548),(1725,9297974257601169399932),(1726,7674566190327542120583),(1728,307041169819187842249151594562),(1729,990912329042010260),(1730,999471),(1731,9445872500154771898583),(1733,1024053),(1734,8187772975),(1735,59380607615023),(1736,810742502202318983),(1737,10773137257317103992836),(1738,1121523315976290470),(1739,9076843046387410387110),(1740,1139531116745236676),(1741,7969961814928219381896),(1742,56630687997974),(1743,65894242622850078675615876),(1744,574468863360720706075104714918),(1745,1153060607929024727),(1746,1153058409308160169),(1747,1139538264241578153),(1748,1116976830361927800),(1749,1117016417478754424),(1750,9150598490336890331256),(1751,6510313489),(1752,515036255277526834930159779856),(1753,5050929127934815293999836757803145),(1754,47830903496712),(1755,74357719601440902302130351),(1756,1035920279580893224),(1757,56630687973401),(1758,123709890871443),(1759,126455917813812),(1760,2109623162728739484342333489594372),(1761,9335065932723052249140),(1762,4990044759108813277451255473561640),(1763,8191286718313780134033),(1764,8389320783),(1765,9334863232799689334808),(1766,13745371881480),(1767,1677901841),(1768,9298203972522206658692),(1769,2515281263158676100723159224303636),(1770,7248609327),(1771,6510329873),(1772,1116971880478416921),(1773,9335169523762027266236),(1774,6912983131),(1775,794703),(1776,887277852578979900),(1777,1121523315909140633),(1778,57181517570070),(1779,262470492295757778017409187846),(1780,126455716831366),(1782,619045283798338812550239895698),(1783,136904700600407),(1784,6912958551),(1785,33551602609415338357899308),(1786,2535563671855448907461402672087084),(1787,1108016365720617129),(1788,1116971880478638105),(1789,103909553512473),(1790,990912325283381388),(1791,1153058409308037273),(1792,6912925721),(1793,794641),(1794,17593863946245),(1795,309517049860838085356178350126),(1796,8560307160485383684229),(1797,68010121106633660036661453),(1798,609133602681357510002217107588),(1800,9445854485204156858464),(1804,1076487318427402390),(1805,1116985073544273937),(1806,468427692124217361),(1807,37480722275684918933962796),(1808,609138741206458775317888958598),(1809,51682885648391),(1810,6913007703),(1811,74357498236005667501695111),(1812,810740300024455220),(1814,1121523315976470692),(1815,1139533859148005463),(1817,262463237855265752722788368388),(1818,1139528365549494324),(1819,123709890871459),(1821,1013431976446238865),(1822,127558516547717),(1823,1958013),(1824,3557154857),(1825,9076843046387410321533),(1826,74357498236005665488289863),(1828,609138741206458775317888958597),(1829,8302034751048126169248),(1835,626467785914823264191076696211),(1836,2150098842092227130141894210797572)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2590469 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x98a0f1c4fd0ed9 0x6c5ef801f096a 0x441e783c90786 0xdac09a84a684c7) (w 0xf0c00d8bdf06da 0x98c00883cf0792 0x22a439f42698a52 0x9a629482690c8e)) (q (w 0xdac1318b4f0945 0x31fa131c2690022 0x220c39b84b50862 0x10045dd82bf0946) (w 0xc242cc835b023a 0x188c30f84d515b6 0x288c39d8847152e 0xd7c39a85b70bfa))) (q (q (w 0x6c5ef801f06d6 0x441e783c90786 0x77a00fc26304d2 0x77e23f836d06d6) (w 0x1cfc00f86450f1d 0x2f7c13481df0c8e 0xf3c1e483c30036 0x109c432401b8022)) (q (w 0x3bc35d401f885e 0x145c23a40e981d2 0x16a4154860e83bf 0x12bc23c42638b5e) (w 0xf4e2e5826284d3 0x13861b4836f0e9d 0x1c822cec4ad08e9 0x172c56445a39ac2)))) (q (q (q (w 0x171c2d1873e8bdb 0x168e00883690b72 0x174400883c309c1 0x5f439b83111462) (w 0x2a8c2d182e50e6a 0xf3c1e183c90036 0xdbc2f644e18022 0x190c00884e106d6)) (q (w 0x138447387208b47 0x6c55185a30e7e 0x441e783c90786 0xbc5cb873a89c3) (w 0xf241e1801b1546 0x27422d1c011079e 0xa342c785ed8506 0x1db62e5874e8cf7))) (q (q (w 0xda41b785a30e7e 0xf2400d8aa3005e 0x168e00883cf0786 0xda43c6c4b903bd) (w 0x168c39b801106da 0x1cfc32183d28b47 0x2a8c1b5836f1c4a 0xf242d18c7f0036)) (q (w 0xf4e00883cf0786 0xb8a2d1c4bd19dd 0x2b5423a479b84ca 0xdb41b48c7f098e) (w 0x2a8c2e180670e6e 0xf3c1e183c90036 0x1d041e987e70022 0x7944fb88f09063))))) (q (q (q (q (w 0xcec17582ef0c46 0x11ec07281170e96 0xdb41b4836f0a2e 0x1cec2e180670e6e) (w 0xf2400d8aa3184a 0x1f9c00883cf0786 0x11f2177c83107a6 0x13cc63f84bb1736)) (q (w 0x12ec0ef483189de 0x10d4295855483bf 0xda441881df18fe 0x170c033873706da) (w 0x6c5518c250e76 0x441e783c30792 0x77e17783d30fce 0x240415a8c51045d))) (q (q (w 0x18ac2e6831d0e42 0xe2c24083670e7e 0x163c38781e51abe 0x17a42978c970e9e) (w 0x1a0433e85550bce 0xda41af873506de 0x309439d85c300ce 0xf0c1e4801b1546)) (q (w 0xf4c3f38011079e 0x11ea0efc43503be 0xda40ef84ef1736 0x170c033873706da) (w 0xf0c1e4801b1546 0xf4c3f38011079e 0x12ec23a41df85de 0xbbc1b681df18fe)))) (q (q (q (w 0x1f9c2e180670e6e 0xf2400d8aa307a6 0x441b483cf0786 0x1cdc0ef8c7f0a2e) (w 0x6c55185c300ce 0x441e783c30792 0x216a0efc3d30fce 0x198c0ef42ef8976)) (q (w 0xf4c3f38c250e76 0xf0c1e4801b1546 0x2d9200dc011079e 0x14ec5b241df8a7e) (w 0x534544814e86bf 0x349c30189dc86cf 0x3f4086873c86df 0x20c03e873c8787))) (q (q (w 0x204043873c87a7 0x11f45de88548903 0x1e46da473588ee 0x21561c3871c9063) (w 0x2fa42dc4fb0ab5 0x338244fc0c90826 0x114413448e78586 0x32e4290847484d3)) (q (w 0x26562a38cb89287 0x129c26d84151971 0x27463238451159e 0x191c2d4841b0941) (w 0x105c20d84a29417 0x297603c8aae947f 0x22c40bb863901c5 0x1a4025814c9163)))))) (q (q (q (q (q (w 0x2abe7138ac89513 0x2afe290850f0025 0x272e32383971395 0x66e061819b0191) (w 0xe941d180071581 0x269603489a4874b 0x2b1e06a80db031d 0x33e2585c33716ed)) (q (w 0x7041444b298b92 0x6441a881968513 0x2d3e1eb837a86a3 0x2dc25c6c4271b01) (w 0x16047164bb38a76 0x2ef625b89ac9773 0x11da5eec5451971 0x42c1774bf58a1e))) (q (q (w 0x139c14e88a485df 0x11da273c0a11182 0xdaa5fbc455020a 0x323260ac03b01b2) (w 0x20bc1014c258a82 0x30f64f38816905f 0x5ac23b80350fad 0x73c28b82ef160e)) (q (w 0x1e8425f810b0faf 0x4c42534c61938e 0x103c1f28c46992f 0x40c1344cab89b6) (w 0x1f742728cb899c3 0x190c06a80d91156 0x282a674c4af08a2 0x136c4e88c47093e)))) (q (q (q (w 0x33841be8ce908ee 0x11442578c930e96 0x127e5ed85810f12 0x117c277888f08ed) (w 0x289e1be8a2699c3 0x1a9428a884d17a9 0x311a426c1c9097a 0x36fa5eac43d0876)) (q (w 0x2f92674c4bf1716 0x213667487cb109a 0x22dc44e83a10945 0x211a44ec4bf0a7e) (w 0x311c2f886910cc2 0x2272677c7cb1b86 0x33bc09a82c319b2 0x33a43e5884d1b0e))) (q (q (w 0x2e2c3e1819f0f46 0x2e5c3e5419f897e 0x6fa426c19f0d4a 0x2b3a371c6fd0dc6) (w 0x19ec1a8489d9232 0x41c674c09b06fe 0x2ecc623851b113a 0x73c2c087cb0f12)) (q (w 0x2e9c5648397026a 0x172c2c08b850c86 0x1a9425f884d0f86 0x96c48f489d833e) (w 0x24bc2c584170bf2 0x2abc02e874f1516 0x33a2677c00f0b02 0x33a62c08cef0a36))))) (q (q (q (q (w 0xfb41fa86c5158d 0x36c4178bb90b16 0x54402e8ce90e96 0x16045c28643155e) (w 0x1f0c4f381cf0b96 0x67c35284bf109a 0x25cc1c140db913a 0x5460298ac9125e)) (q (w 0x5440b1810b0705 0x16045c286430e9e 0x21343e181cf0b96 0x22740cf86a5097e) (w 0x96c6ca415181b6 0xfb44978bd700be 0x67e1e085810b96 0x98c0cf8baf163d))) (q (q (w 0x2e1432181510782 0x1f0c2c085cb097e 0x58a0a8c89d109a 0x36c0a881071c7a) (w 0x1f0c2e58581039e 0x58a06dc4bf109a 0x4c43a54151820e 0x2bac557419f826e)) (q (w 0x67c59285cb0b02 0x2e1432180db0f82 0x12f445c819f897a 0x2abc60b8b14905f) (w 0x1f04417863b08a2 0x12f45c2864301b6 0x67e2e5819f001a 0x311a417c5d1062d)))) (q (q (q (w 0xadc1a0484d8a22 0x38945a9489d857e 0x148c59e48b98a62 0x2424250813906d6) (w 0x1e24351852916ca 0x114425786450f96 0x164c3e988b90f7e 0x16e46a78c7a92e7)) (q (w 0x17f435184f7156e 0x25cc3de87c50f72 0x4d463b49739262 0x1dc43ab84b7062a) (w 0x25cc563c1bb037a 0x2b124b9c8b90f7e 0x12dc5c24ac5872e 0x2c564e487c295d7))) (q (q (w 0x33ac1ac8c3f1139 0x29ea5a9c7c5113b 0x2a2415b8c6d00de 0x1ef45a98ceb147a) (w 0x2b1c11187b9095e 0x25cc3e18aeb0ee2 0x1ef253dc8b90f7e 0x4740778acf093e)) (q (w 0x840378e05029e 0x28f454482b718da 0x1ee43c4889d19d6 0x1dc456382230f8a) (w 0x173c45c87bf15d6 0x127e4b987c314f6 0x2b3c09d81391c19 0x25ce21a8008913b))))))) (q (q (q (q (q (q (w 0x29ee3e185c10fa6 0x1e8c2e38b510c35 0x1e8c1618435093e 0x4d418b4a89893e) (w 0x127c53d87a2958f 0x30743ab449f9512 0x14a45bf857117aa 0x2f9425c851519ca)) (q (w 0x1f043e586a50f7e 0x20bc32b4571893e 0x19142598c79105f 0x1f0406d86a50ae2) (w 0x2e2a2b8c7cb093e 0x1943df8a898966 0x36c35285710f86 0x127e3e5849f0f82))) (q (q (w 0x15c632280db105d 0x127a417cb8b0f85 0x33d25a8c7c3172e 0xfb445744198832) (w 0x22be0fd858b0b1a 0x2f725a9c2d916ed 0x5d46234b7f8a8e 0x171c15d861c975f)) (q (w 0x16ac02f82cc8577 0x190c2e5858111be 0x16ac02f86b4859b 0x38461746b58b52) (w 0x2f964e7891e97bb 0x311a60bc173031d 0x13943204c1d9c16 0x36606a80d9094a)))) (q (q (q (w 0x137c4e880dd0c81 0x114406c847708f2 0x22c206cc5810c8e 0x11cc2378cb90a8a) (w 0x2cf469b44df88a2 0x141c5d9835f08ee 0x191c22889cb183a 0x274600780d89163)) (q (w 0x16cc320879b0c1d 0x2eac5b2839d09ca 0x2cf2272c64708a2 0x2744272874b0a1e) (w 0x13962c084510f12 0x11442728943188d 0x13963238451158a 0x1e450a81bb0749))) (q (q (w 0x11443d1894f0c8e 0x1dc425687c10b86 0x2e721d2c4e50962 0x12542d785a90432) (w 0x19062e685810c8e 0xb841ea8673188d 0x16ac38680b11abe 0x1bc03485fb0d5e)) (q (w 0x117c3dc83b11902 0xe1406584350b86 0x16242f38d3103ea 0x191c255839709be) (w 0x1f04320813908a2 0x1d2c2588771095a 0x16042728c9317b6 0x22c21d2c3a50b9a))))) (q (q (q (q (w 0x4e43a544df895a 0x1bc034896289cb 0xec42d687ce8c83 0x103404582470482) (w 0x108c5ea8c470822 0x141c0318015001e 0x5940b1847707ca 0x115400781c910f6)) (q (w 0x1f2403387bd01fe 0x21ec4d1424181b6 0x20c05e807d0e96 0x16ca05bccab016e) (w 0x185c3e985f314b6 0x1a4c2f387890b86 0x61c19586370c76 0x4d40d581b10956))) (q (q (w 0x10440da8cab0846 0x128205ec413081a 0x2872123c4510962 0x1e6e2da84c10c8e) (w 0x191c34987d314ad 0x1ab40c380bd0c5a 0x6ec3b881350356 0x1e6c20986490846)) (q (w 0x38d4208854b081a 0x108c2ad81b51956 0x14743e040bd89de 0x2f61f2884d017a) (w 0x1d5a0c3c3cb087d 0xe942934413935e 0x2f41f2843f0796 0x21364e58a8e8f37)))) (q (q (q (w 0x128c03a811d1b99 0x311c5ea840d0eae 0x1e6c2b2884d08ae 0x1e6e3b883e51956) (w 0x1efc03385170f79 0x1f023cdc5c30f36 0x1dc4277879b117e 0x1efc3238af08f37)) (q (w 0x141c26e87bd00ce 0x1e6c2e183e5188e 0x192470d87a289bb 0x9045ed83c8909b) (w 0x191c3df80670f7a 0x17342d685a90436 0x103420887890b02 0x137421d8757109a))) (q (q (w 0x9063cd85c30aca 0x9043e084ef1941 0x1efc323824689bb 0x2af41e5852709ba) (w 0xf946558241087e 0x2dc2120c79b017a 0x2840d54247826a 0x1f2c1208dbe89bb)) (q (w 0x225c41740bd817a 0x15a45ea8757058e 0x142c05e87c90aca 0x26ac3de42418f82) (w 0x1f2424f84230a1e 0x15a605e82410376 0x91e32284b7048d 0x1dc412389890f7d)))))) (q (q (q (q (q (w 0x32ac27784230ad2 0x15a605e87c90482 0x67c3e187cf1419 0x2dc0b5816310ea) (w 0x704293810b097a 0xf94120854b0ad2 0x2f43e4849f0cee 0x13bc21189ae816f)) (q (w 0x2dc3ab419f8482 0x128205bc771033e 0x1efc322819f88a2 0x32ac3b884bd016e) (w 0x19dc120854b0a4e 0x103405e87c9093e 0x2de1f28569188e 0x2f632284af033d))) (q (q (w 0x2da0cfc5d10f45 0x90427784230d3a 0x9065798682816f 0x1a5a0c3c3c5030d) (w 0x2d1450d818114ae 0x108c2fe8187095a 0x16dc3378453016e 0x1f2c24f87c91c6a)) (q (w 0x24120c3c7bd172e 0x311a2b4c5590a52 0x1a7a2d6c5450a8e 0x26843ab479b8c42) (w 0x128a426c1b503a6 0x267243ac1350b5a 0x1f46be487b86e6 0xecc02483949163)))) (q (q (q (w 0x10942aa49438752 0x214527494f8a66 0x16042e68c929313 0x268609d81b0933b) (w 0x1f0c4d5c3850f01 0x81426c87a2935f 0x6e44698d470eae 0x1f0c4d784a30a52)) (q (w 0x26be1ce8b7c8373 0x30c2506c10f143d 0x2fac3a54a1d821e 0xe141d78a0d06e2) (w 0x11442d6887500a2 0x170c29080630962 0x1e00384a490eb 0x117c43a888f10e5))) (q (q (w 0x136c65c48738962 0x1d2c07f8abb04d2 0x283425388ab00aa 0x21cc3e486451212) (w 0x9a609a84b108a2 0x21b2439c51704c1 0x223c446486d8216 0x12c409a826908be)) (q (w 0x21d632384a484d3 0x67a2b8c5711451 0x1dc40dd893514be 0x1f04484811d04d2) (w 0x280424f419f8ae2 0x67e0cf8529105e 0x19dc0cf84df0d55 0x21c20cfcb51093e))))) (q (q (q (q (w 0x3541b544df822a 0x35605e8b951212 0x1f2a272c13b09c9 0xe943e18b970a46) (w 0x114423b819f0f92 0x137c4d781b88ae3 0x1f242e1857108a2 0x1f041348771033e)) (q (w 0xf141e08451183a 0x67c09d84de833f 0x143c482419f8ae2 0xe64417cc470373) (w 0x16b409d84a30772 0x67c2b8845109be 0xe1409d84a2833f 0x359c0d545718752))) (q (q (w 0x4ec05085e31ada 0xcc449b45e38386 0x1dc43c48a850ea6 0x67c25687c104d2) (w 0x178e3c485e309be 0x1d5c2f184ef0d39 0xe141d980630dba 0x1f0469487a30752)) (q (w 0x12bc3e485c3095a 0x1a760cf82690ee2 0x178a438c50f1bf9 0x29c06080b7081a) (w 0x70c0318871188e 0x9a43b880750eae 0x1d2c1cc85e2816f 0x29c0d58171030a)))) (q (q (q (w 0x23c27281c300c6 0x9a43b880750eae 0x311c2878a8489cb 0x1a741b880b709ca) (w 0xe645d781aa816f 0x137c2f1813b0142 0x1d5c0e180b708e2 0x9a43b8806300ea)) (q (w 0x9a43b8896b033e 0x2de0cf84ad0f82 0xa545158d111319 0x297450b802d04e2) (w 0x12ac32387c3041a 0x25f40a58385023a 0x1a7405b87a300f2 0x1dc422887c50f72))) (q (q (w 0x12bc3e485c304d2 0x5cc5c040b7833e 0x11c60d581b10842 0x29c0e1849b092e) (w 0x1f0421a80b6892f 0xd6a05bc19f095a 0x6ec53b893704e6 0x1f143dc811d0937)) (q (w 0x12b43e082690ee2 0x1ee46aa44e5833e 0x38140a6806908be 0x67c25687c10376) (w 0x178e05b82690ee2 0x1b741d8804d06cd 0x28b438f469d886e 0x3e41d886cb084a)))))))) (q (q (q (q (q (q (q (w 0x1f143dc8001009a 0x20ba026c0cd0286 0xe14255862d092e 0xd9c1d983af0846) (w 0x347434e8757009a 0x13942f181430282 0x114422f87b9016e 0x1f042e182690ee2)) (q (w 0x67c25787c9095a 0x2e5c6ef8c54809b 0x1f0c3dc87d3086a 0x170c1ea80b7945a) (w 0x12bc3e484ad0f82 0x1f241d2804d033e 0x2a9a026c19f095e 0x33ac51686a30532))) (q (q (w 0x1f143dc893711a6 0x10941ea85290ee2 0x12b43e0804d0b5a 0x14a44888269033e) (w 0x67c25687c1009a 0x2a12026c2690ee2 0x9cc53b40f98702 0x2cf406a8aba833f)) (q (w 0x2ec206ac451095e 0x20dc17743678276 0xfa41f98572874b 0x13961958bc2892f) (w 0x183a2d6c5fd0c4d 0x17346d345e3855a 0xfbc1c146278b02 0xc543c240398072)))) (q (q (q (w 0x9fc5e143ef8f6e 0x9444043238646 0x280a34ec93f01da 0xe1411986cb840a) (w 0x171c69483af0c2a 0x17ec651461580f2 0x20be16180090466 0x20120a5c6890295)) (q (w 0xc0a482c7f900ce 0xa2e0ff858b0516 0x24462c6823d06d1 0x244648882010035) (w 0xae2467c457119d 0xae6100801306fe 0x24fe0ba853d18b1 0x6a4a3c9470f55))) (q (q (w 0x1de2080c1010226 0x1eaa4b5c777005e 0x1eb24bec7a9005e 0x25cc4074a038012) (w 0x32e42c449738f6e 0x170c2e387b4943f 0x1f2403387be9453 0xbc4014a4f8f7a)) (q (w 0x2eb45dc4a578fee 0x172c2c08cb9143e 0x273c132867494b7 0x3754699888294bb) (w 0x144c64a4a779056 0x4140514a8f8a0e 0xc241148d508147 0x59c2438049061a))))) (q (q (q (q (w 0x8a61ec83dd0766 0x6a1ecc1331ab1 0xc1410082ff05be 0x5060a08358954f) (w 0x20ba0ffc1ff0605 0xe142cb87c30b02 0x266c03c83b10012 0x165c3e1482f8586)) (q (w 0x27da562c5fb0c2a 0x29e41ab49f783ca 0x1bfc35c84470cda 0x1f140f786eb0afe) (w 0x9dc1ab41ef8f72 0x27dc30c829903de 0x33e44cd87c30b02 0xddc1b983710586))) (q (q (w 0x170c1d88427075e 0xb0c03c8a1700f2 0x1f0c3238ac483df 0x186430e85970746) (w 0x20bc32387c28aff 0xb0c4cd86110b2e 0x238422384668b2f 0x19b638987190e06)) (q (w 0xe8c3368a170729 0x165c30d842f084e 0x266c0f7804f0afe 0x19c3dc87c50586) (w 0x19242e1845f149e 0x21920f7c77100f2 0x18722bfcd27085e 0x240421789210452)))) (q (q (q (w 0x23e426883351c0e 0x1a8420385350c0a 0x1efc3dc87c50cc6 0x3002114ce350f96) (w 0x165e0b3892107b6 0x2ef2336c5cd17b5 0x77460a482f8c8a 0x91e2a2824683bb)) (q (w 0x28a26fc11709bd 0x73447d40a38222 0x266e0e58b2e91f7 0x26fa4fbc6a516b9) (w 0x115c1af49bf8d4a 0x29e622c8c9686bf 0x6e2436c4bb10d9 0x14942fb41b988a6))) (q (q (w 0x28862868a208bef 0x387a562c43b1a95 0xe5c5054af18bae 0x2276323889c9417) (w 0x2752579c5b91881 0x16046ca49d58b7e 0xb5e07382d6965f 0x2bba5aec1c3197d)) (q (w 0x3cc2f24aef9156 0x25462e389508bcb 0x386a005c0050015 0x171c5074b7d8446) (w 0xdc42308cf0941f 0xa0c0cb4b9d8676 0xd42141cb8906a2 0x2282146c3f5051a)))))) (q (q (q (q (q (w 0x6a450c50b0a7a 0x5d40b88b898026 0x202c656862a9757 0x35840fc894c9017) (w 0x17243db494d8b02 0x327c13c88f6975b 0x13fc4904baf867e 0x13fe37f87291202)) (q (w 0x1ca633284cd0d01 0x53c0a6812311c1 0x28ac53f8b429763 0xefc5d8806f00d2) (w 0x13c427c81bb0e3e 0x23846854a7f89ee 0x2ec403780690d7e 0x14741a681969763))) (q (q (w 0x4c409b8748977b 0x2f6e18e83089787 0x37d25f5c26b100d 0x1a9c6104c01866a) (w 0x1e2e081878a982b 0x277a60ec31116d1 0x30924b8c54112e2 0x7244f2816900aa)) (q (w 0x309609a81e1096a 0x15ec617c43d1559 0x74425989e10332 0x271c08583169863) (w 0x30c43fe802f0fe2 0x1fc2618c51d0d4a 0x2b1263bc02f012e 0x74428e857b13c2)))) (q (q (q (w 0x1ff44d487f0992f 0x31dc3fe890718ee 0xbc48387fc9353 0x30be21d8c2e9943) (w 0x328e1b885f107ed 0x19a4301871b08c6 0x1f6435086a31066 0x1c6e1ea86771022)) (q (w 0x14746508c2f073d 0xe7e01787fd03a2 0x185a38dc0950e35 0xadc15f8a9715e2) (w 0x32862138d270c06 0x3940788bbd0f85 0x32b659888649957 0x1f642e1871b1942))) (q (q (w 0x147433b854b1022 0x74404a8cab07aa 0x12d43be84b3102a 0x1c6e01787fd073e) (w 0x6c421082ad0c19 0x2ef2306c13b0732 0x28d400d8101011e 0xc8c0d84ca183a2)) (q (w 0xc465a8197023a 0x23c55980c100c6 0x32d60b88c589567 0x1f0c559873f0272) (w 0x14fc053860d1942 0x1e64617871b155a 0x12d43be81d10a3a 0x241c01787fd073e))))) (q (q (q (q (w 0x15ca1cfc02f0ffa 0x26a438dc43b0a7e 0x12b464b86a5102a 0xe7c3f881d10a3a) (w 0x1fc10b824c9353 0xd1c61885871996 0x26fc51d8a210d22 0x4543378d99079e)) (q (w 0x2c3c3c58735185e 0x205435284b90af6 0x1fc44d487fd012e 0x14743cc81d1073e) (w 0x15d429e8aac868f 0x1a9425c851d1842 0xbc3f88c77102a 0x6244df439f8ffa))) (q (q (w 0x1b441cf89f7079f 0x31dc40a84b90d4a 0xe7e3fe802f0fe2 0x1a941cf83cf0af5) (w 0x31dc40a84b90a3a 0x27dc3fe802f0fe2 0xbc63b87f1102a 0x8ac3be439f8ffa)) (q (w 0x2ab420681e1079f 0x14740e289070ae6 0x1a461cf83470ec6 0x1a4429f853b1559) (w 0x15041cf4691873e 0xee40c08c4c8da3 0xe8402c887f1912 0x2cd464c81e1026a)))) (q (q (q (w 0x1a4436881c5073e 0x1d4655814e8e6b 0x1fc439a877d036e 0x2cd424b83e318a6) (w 0x1d8c34886d1038a 0xf3a03ac39f068e 0x1d8c1cf8075096a 0xff44ee4075868e)) (q (w 0x25c3d4434787fe 0x704274439f8f6e 0x19c2518804879f 0x42c39d87f9199a) (w 0x6b40b88163020e 0x7cc1bf804089d3 0x320a348c2090132 0x6f42ad835909de))) (q (q (w 0x2a7c053876918e6 0x1e8410480990d22 0x12ec25a89048133 0xf3c0d88099101e) (w 0xc54410816302e6 0x6b40b88bc702c2 0x58418a88210b86 0x2660d68171178e)) (q (w 0xd441f581fb0081 0x96c0578a9f0136 0xc3c1e781b10132 0x6b40b88bc702c2) (w 0x380c627880e8133 0x87c402409b8d4e 0x2be25d84b50ff2 0x26c1f28c8306b1))))))) (q (q (q (q (q (q (w 0xf3c0568019013a 0x5cc3d080ab0412 0x2084057880f037a 0x2f1c0b08163062a) (w 0x26439d80a10ed2 0x2660d881ad02e2 0xbb40de81e519b9 0x2f1c2e184e902b6)) (q (w 0x2843b4805701ca 0x41c39d82d30362 0x4243e581ad02e2 0x9f4128409b8132) (w 0x201443485b5049e 0x20841f78169096e 0x88c09f881d0136 0x15c08587f9178e))) (q (q (w 0x41c39d80ab0412 0x1e840d881710132 0x218202bc1ad02e6 0x87c41083ef097e) (w 0x15c40781e1100a 0x42c39d87f9199a 0x88c5e38099020e 0x15e0d68171027e)) (q (w 0x27fa04cc3130cb5 0x22a440b409b8a7a 0x16e4434409d93ce 0x31845c287f9102e) (w 0x20143db881d097e 0x56c093878482b7 0x215c3e5415b900a 0x173c2c088af129a)))) (q (q (q (w 0x1fe43db8d9d102e 0x26f213ec80502b6 0x205c2fe88050b72 0x1edc13e84b916d2) (w 0x12cc602415b82b6 0x56e3db815b0c8a 0x215c08e89ab0945 0x32213ec7cb0b72)) (q (w 0x183c54f86b507e6 0x18ec1cb85731386 0x2ecc25284a311ea 0x1e8444e80850396) (w 0x9f440b85cf0922 0x1504259864505a6 0x1edc0ad83110f96 0x9f4115876884fb))) (q (q (w 0x1f2a13ec15b07de 0x20141f78311168e 0x56e3db815b04fa 0x14a424f83130139) (w 0xd8c244409d897e 0x14f42a18a9f07aa 0x14a471181290d7e 0x111404e85e50fd2)) (q (w 0xbba04ec529105a 0x2a7c04e87f906fa 0x1e1204ec53d0a86 0x276294809d17c6) (w 0x1da213ecd0902b5 0x2c7a1e7c43d00e6 0x205c1f584e987e2 0x35f22f2c15b04d6))))) (q (q (q (q (w 0x2540cb81011606 0x15dc2b987690c9e 0xf3c41881b5036e 0x205c3218127013a) (w 0x1e142f2815b04d6 0x56a13ec27d0662 0x225c61e43cf96c2 0x2bf466784e08bcb)) (q (w 0xc4c25f81d313fa 0x146c683819689c3 0xf3c0da84970212 0x12fc27087690582) (w 0x9f604e815b04fa 0x12fc0ad82c10bc9 0x2bf4667873a879f 0xf3c3b481d313fa))) (q (q (w 0x392a1e7c4bf0626 0x1da40e5809d0846 0x30f224bc1271b9e 0xa342c544e184d6) (w 0xa0c2ba863b0ca2 0x73c085851708ee 0x2740ad82230626 0xdc42c0876c8bcb)) (q (w 0x205c2e384971a52 0x1e1418b826b04fa 0x56c11187f90bca 0xebc0068e44892f) (w 0x172c3a783710706 0x127c13e85c70b02 0x190c03c845f0446 0x2d1c0ad826b102e)))) (q (q (q (w 0x21fc4668ac884fb 0x16042e58bdd00a6 0x32c440b45e58c86 0x3940b185e50cb7) (w 0x1f2c22f847f0446 0x14d46f345e5823a 0x19362228b190c9a 0x2c7c3a783e710c5)) (q (w 0x119c42c837109de 0x193440b85810b96 0x354c40e81290bca 0x215c0e4815b088a) (w 0x1e141e787cb013a 0x13843c2427d84fa 0x9f43fc849718c2 0x874489427d82b6))) (q (q (w 0x2b2455789c90142 0x6d40db83850ed2 0x190c093814d1206 0x111440b85cb0b02) (w 0x1e143fc826b00f2 0x88c13e84bf0972 0x2a7a04ec09d02b6 0x91c4b889df081a)) (q (w 0x9f60e484bf03c2 0x9f41e7c09d1009 0x125e09a83ce84fb 0xc9c06f86750fb9) (w 0x22c04a8b99032e 0x1574454881701f6 0x22ac2528a9f0a52 0x56c111873b08b2)))))) (q (q (q (q (q (w 0x2ecc13e81cf05ca 0x22e25f8645092e 0xc9e5d3863b135d 0x16ec270c20d0b59) (w 0x1cec193865a8abb 0x58c32880fb020e 0x125c25f815b02d2 0x1632193c27d039e)) (q (w 0x279401a80330ca2 0x21bc02a863b0116 0x125c25f832703c2 0x22e1e7827d039e) (w 0x9f60ad82c319b1 0x15404e81e11009 0x5944f280fd0e76 0x127c189827d02d2))) (q (q (w 0x22e25f84970116 0xc5a13ecaaf1c31 0x279c44e8bb90402 0xc9c52289c8864f) (w 0x1694102820d102e 0x1e8416185c70a82 0x201425980790446 0x56c0458785013a)) (q (w 0x14d429b8c9a8117 0x56e0ba898e813b 0x1f2a193c0af1781 0x22cc40243cf8402) (w 0x71c0b0811d026a 0xc1419886e50ed2 0x43417287b7079e 0x27cc3ed8768879f)))) (q (q (q (w 0xf3e3db83cf0106 0x5cc22d812f0d81 0x2841048a9f0e76 0x4243d080a5014e) (w 0x65a22dc0950126 0x125e0e383e51ae6 0x2a7c29bc40f0e4d 0xc8c43c45e5838e)) (q (w 0x125c2f28175031e 0x30405f87b70f42 0x136c2934497838e 0x2a7a2f2c1950356) (w 0x2bc22f2c5e502ea 0x17941ea8a551c82 0xcc419983390a6e 0x42408587cb130a))) (q (q (w 0x2fc2a587b701ca 0x125c0e380c10846 0x2a7c0fe8a98892f 0x1cec0b981750412) (w 0x1b8442e818f032e 0x68c02b41fd8f42 0x9142c840578342 0xf941f883eb0192)) (q (w 0x6440b086490632 0x12c63a41a3838e 0xd5c42b88dd04e2 0x2a7c43887f901d6) (w 0x261447b81e50346 0x88c02b818f0662 0x7f43e5831905a6 0x2940e387e902c2))))) (q (q (q (q (w 0x15e32480a1014e 0xcc43708d570f95 0x1cec3db8171031e 0x1e8402b80830112) (w 0x15e05080a5038e 0x22c0d1c21f1041 0x43407e873a83fb 0x9c62e387b6848b)) (q (w 0xab4497805d1181 0xf964e7841712be 0x2b241e0800d1ba1 0x2b2229bc58104c6) (w 0x17ec4b945e5925e 0x7f44078817164a 0x274a326c2710346 0x1edc326820d04e2))) (q (q (w 0x9c60fe880f0a62 0x196e0fe8e25101d 0x196c348c9cd102d 0x88c1f7881d024a) (w 0x1a42092c1a304e2 0x196e11183ef0b72 0x162c01c81f506a1 0x1a462c0828d163e)) (q (w 0x9c432d81fd0d55 0x4965a381250346 0x205c2c088af1299 0x5f422f85b50b72) (w 0x49424f8311103a 0x2762092c1a304e2 0x68e4ba8a0d0c7e 0xc2a0fec16502d6)))) (q (q (q (w 0x6f42ac855b1a3a 0x1fa440e876918e6 0x304439d4271975a 0x18c22f827100fa) (w 0x1f439d42719af6 0x2abc255430b8106 0x196e22b86470a8a 0x58c185851717ed)) (q (w 0x7241898821015e 0x7fc1d246c18222 0x145c23b81970c7e 0x1da416083570662) (w 0x44418787b70d82 0x7241898821015e 0x2084057887283ff 0x2be0ff89750626))) (q (q (w 0x7fe229850716b5 0x592057c0af101d 0x4440e483270346 0x203c04588210976) (w 0x1e9c5e340af815e 0x68e088830f02d6 0x25d20fec11103f9 0x1d9423c43278702)) (q (w 0xc9e4ba8111064e 0xe0423e818d0081 0x54c4ba832705ee 0x31ba020c1fd0222) (w 0x156c68e8401099a 0x31cc0de85590762 0x18c608830b0ed2 0x1fa440e804102c6))))))))) (q (q (q (q (q (q (q (q (w 0x2eb4057811108be 0x68c0fe83131042 0x15c24b40418382 0x10344524057975a) (w 0x2a7c39d8893054a 0x5d40b884e50412 0x116c0d581b10656 0x15c04a808f0126)) (q (w 0x4443d087df0ed2 0x2bc0ae815f02ae 0x12f4410830f0f6e 0x105445241538082) (w 0x143c4698a9f040a 0x6945f081930e76 0x139c104418d8a52 0x21e40b881730e76))) (q (q (w 0x24c22d8d73031a 0x1da402b8095011e 0x152c08887a10fbe 0x12c40ae815f02ae) (w 0x208418787b7015e 0x54e0a98041097a 0x25d40aec27102c1 0x201408883cf0382)) (q (w 0x208405781530962 0x5720afc041097a 0x20840578111198e 0x1042588805097a) (w 0x22ca0a9c1c102a6 0x20140578153023a 0x1060af80410962 0x3302057c1c707b1)))) (q (q (q (w 0x1fe409288051af6 0x54e0e0830f0082 0x57622384491935 0x11920a9c10902a5) (w 0x22720aec46902ba 0x203c40b84b50a82 0x1dc16087df142e 0x275c40b40778f42)) (q (w 0x7842a0889d070a 0x22920afc4b50f42 0x8141068817073a 0x636092880511a6) (w 0xa941f48abd1149 0x244c0d880c7017e 0x63429480a10e4e 0x1dc3b4830b026e))) (q (q (w 0x20140a987b7001a 0x5402087f9024a 0x201400687b702be 0x1fe40a98bad024a) (w 0x10e43b440778082 0x18c04183b102bf 0x205c567810d02c6 0x1e84251838513ae)) (q (w 0x2eb43db8125100a 0x63602087f902a6 0x326c065830b02bd 0x18c1d883af07fe) (w 0x18ec253415f903a 0x58c0af83850b66 0x8342fd88170c8e 0x1a8c334804b040a))))) (q (q (q (q (w 0x14a435088d111a6 0x9140928805031a 0x54c3db8bad00ee 0x15a0afc0410ff2) (w 0x28d439d830b011e 0x12d440787df0ed2 0x914092880502be 0x1fe40a987b700ee)) (q (w 0x49440281350082 0x1dca02bc0410ff2 0x15c41084b70626 0x1043fc8125100a) (w 0x1fe40928805026a 0x38ca020c1c10082 0x31b202bc0050d3a 0x1de09180050586))) (q (q (w 0x1cec1ce8cdb0955 0x14a42fd80770042 0x30fc5418a97040a 0x9cc51e8341146a) (w 0x47440b8647103a 0x126c09180570f96 0x24dc002881d100a 0x6ec1ad8a73147a)) (q (w 0x59c2ad407799aa 0x1c0c38b83950852 0x85437a86f90df6 0xd0418f8c3f152a) (w 0x15c1398a2d19aa 0x29cc002849b0246 0x6ec49b8a3d06b6 0x240416741538b26)))) (q (q (q (w 0x198c19a8a951106 0x29cc002815302bf 0x6ec1ad8273145a 0x140af4153926e) (w 0x57e1398a2d14e6 0xb1c1cc84d90ec5 0x1cfc38183d5155a 0x31b410a80210dea)) (q (w 0xc7c61f8a95040a 0x57c03b8341120e 0x1ff43e187af146a 0x4741398a2d19aa) (w 0x1424d812300ae 0x24dc51e835b14e6 0x2a4203bc1530376 0x1b6c15541538a46))) (q (q (w 0x18a42238449077e 0xefc214885a82bf 0x63669a852f0a56 0x68e27c804d0f79) (w 0x273c15782ad035d 0x12e44e485ab17ba 0x16044f385cb040a 0x19dc23f82c30b4a)) (q (w 0x190c09f8223062e 0x1f04294826b0f86 0x72c24f882b0a62 0x14c403987c10eae) (w 0x7f6093849f1056 0x632122c2b719d5 0x6ec54e8d430e0e 0x1f143dc849f048a)))))) (q (q (q (q (q (w 0x49c661814c831b 0x1bdc1c58214848b 0x2a741ad82b7131a 0xcf40fe87c5048a) (w 0x13ac1844245893e 0xc34093824504e3 0x2c52122c359024e 0x24fc0c3805d00b6)) (q (w 0x12e428b857317aa 0x1f3a0c3c0a108be 0x111424683851742 0x20ac29481870f7a) (w 0x127c0fe87a3024e 0x1d5c0da818d0f82 0x1c02160c245036e 0x16e43e18581198a))) (q (q (w 0x1f14093817d08fe 0x5f616081fd0f46 0x15cc26f8d8317a9 0x246428b84b9030e) (w 0x6dc3ab817d0f7a 0x6343e08245036a 0x5f606d8771093e 0x12cc5a8831713cd)) (q (w 0x36e06d817d0f7e 0x301c2c5891b0d21 0x19dc0e2889d03f6 0x61e2c084b30ba2) (w 0x198c3c485411b7e 0x1efc06d804d093e 0x1aac56c40db82fa 0x191406d849f0cee)))) (q (q (q (w 0x1f040d1849e82fb 0x68e498818d81b6 0x104a0fec919093d 0x129457d836d0106) (w 0x1f040c686450f12 0x4d40fe805101b6 0x10d40c688bf0ee2 0x1f02041c0db0f82)) (q (w 0x1daa0d1c0db0346 0xe6402c82458e4e 0x6d40de875719ae 0x1e2409a84a30346) (w 0x20c0fe80db0f82 0x22fc3b840838b96 0x36c3e0818d0106 0x110c0c684628107))) (q (q (w 0x1ef40fe8645094a 0xec44641a384d2 0xdc42c682870066 0x1914252863b0346) (w 0x1dc404181fd02fa 0xa0c1f885268077 0x18ec22b858d0b12 0xf041e585268347)) (q (w 0x1dc409a803a84d3 0x70c4bf87568077 0x118c07283710346 0x2b1c252844308ca) (w 0x6ec02687bd0cba 0x5f40fe80830076 0x1f0433b8645031a 0x2a3201dc49f01b6))))) (q (q (q (q (w 0x22e43e0408381ca 0x68e3df817d81b6 0x12dc0d1403b8076 0x288c24f403b8076) (w 0x1f0459285fb0347 0x10942ac41fd81b6 0xcd419e8606850f 0x155c29681a31176)) (q (w 0x6ec3dc855b085a 0x36c3e0803b0ee2 0x1efc0c681fd0f86 0x1efa01dc49f02fa) (w 0x1bb447e40db948e 0xe542d98713040a 0xea4038806b070a 0x5f621a8593142a))) (q (q (w 0xecc38c83fb0729 0x6360a188e1075e 0x220a0d1c1071045 0xdcc2a7874514ce) (w 0x181413d817d14a2 0x295432385810bf6 0xd6c21a8a7b18f6 0xb0c1ab8ddf145a)) (q (w 0x19c52787b90f8a 0x1e8c3e08e290f7a 0xaea0bec03b0f92 0x13406d41fd8bd6) (w 0x38d206dc17d0f82 0xaee01d87c9009a 0x5f415d80db0f95 0x17346538c3e81b7)))) (q (q (q (w 0x181448086470b02 0x248451185fb0fa6 0x36c3dc86630d02 0x5f63e08a2d129e) (w 0x16042d488ed0b11 0xaee2fd87d30c8e 0xb0634f862110f5 0x1ef43dc82bb18aa)) (q (w 0xaee21a8a2d009a 0x17343e982c1016d 0x1ef406d85c30576 0xec3e4804d129e) (w 0xb062f3817d0f82 0x233a13dc27b06ad 0x311c167c30705a2 0x16ac2f88397040a))) (q (q (w 0x16042e682bb0b52 0x32042fd87d30c8e 0x1f2c16085c3086a 0x1f244a780db02fa) (w 0x1f220bec7c10076 0x2da160c03b0b86 0x1ef416084f70b9a 0x1f0402680db02fa)) (q (w 0x2de2c980b68617 0x34c40ee81b50325 0x115c467856902f2 0x311c280867106e2) (w 0xe5c10c80b10752 0x17ec2d485ab070a 0x377c15d8c550be2 0x191c4ce85810c4e))))))) (q (q (q (q (q (q (w 0x1ee43c480b70f86 0xb043e584f109ee 0x5f427787bd09f2 0x1f0421a804d01b6) (w 0x291c3e540b78616 0x1f0405b87bf1c6a 0x1efa05bc03b0f92 0x12ec25a87bd043e)) (q (w 0x36e05b803b0f92 0x16fc4eb8ab10619 0x1b5c48a4179841a 0x48c0c685a682fb) (w 0xeca0eecc5b0d3e 0x145c5b642bb80de 0x17a4444867e8617 0x7bc3e4431f885e))) (q (q (w 0x542193c13f0076 0x4d444e8319010e 0x71405b41519622 0x191c365830c8657) (w 0x38d462d85fb0fa6 0xe963e5803b0f92 0x16cc3a5823f1311 0x12ac31d84590b52)) (q (w 0x17ec3e9864710ee 0x2f540f787a30656 0x1dc41158757120e 0x4742a084a3096a) (w 0x1343de80b7074a 0xec3e487cb1c6a 0x1e8c2e68ac2847f 0x150425184b503de)))) (q (q (q (w 0x81405b83a5023a 0x1ef411f869f124a 0x1f243e58e35009a 0x238439c432b8076) (w 0x29f429c8dd3079f 0x187c334832b0f86 0x8fc3cd869f0d46 0x128c25a87710246)) (q (w 0x152c3dc87c50a82 0x1343de847f016e 0x1f243e585c31c6a 0x8fe1d2811d0076) (w 0xc9e02683270f79 0x17ec1938df70f45 0x78405b43278c8e 0xcac19387708657))) (q (q (w 0xcae6df823e864f 0xb0451183270451 0x1f2411f832b0b26 0xb6440542298076) (w 0x165c13884ff0906 0x1f143df821f0a6a 0xe1405b854b0f72 0x181433185930452)) (q (w 0xec3e4882b0c06 0xc9e09a8162847f 0x19040a18bdb1319 0x724193432b947a) (w 0x18c195877101b6 0x17ac30880e50762 0x21946798b310e52 0x2dc2a587b90f8a))))) (q (q (q (q (w 0x11fc41586030c0a 0xe1402687bd0b2e 0x1f242e1823f0452 0x2aa211fca230076) (w 0x25443284cd1946 0x241c6238bd507aa 0x152c62d88d10c06 0x8a41cb8dc308fe)) (q (w 0x1ef41158757016e 0x8fc3e58e35009a 0x1f143dc803b0f92 0x311c0bd8b44864f) (w 0x16240fd85f10e96 0xdc42c085cd0b1a 0x8a41ce8397016e 0x1ef409f81ef0f46))) (q (q (w 0x8fc3e58e35009a 0x119a0bdc03b0f92 0x10bc03781ef86ca 0xea41d7818d0c06) (w 0xc9c091817b03ba 0x8a41c287b90f8a 0x1343de847f0b26 0x8fc3e582c11c6a)) (q (w 0x15ca026c03b0f92 0x370c21184391812 0x150406d8229072e 0x1f2471a804d0ee2) (w 0x2dc11f87cb0076 0x134426877082f7 0x17342c4418d816e 0x11045be83e70f46)))) (q (q (q (w 0xea42c083710eae 0x6342b9838502f6 0xe5c6e182c10a82 0x8a401d87c91c6a) (w 0x36c05b823f0f96 0x233a0bdc04d0ee2 0x5ec5ea8b4501be 0x15042c0818d0ae6)) (q (w 0x370c026877101b6 0x1f2c71a8647072e 0xec3e480b7047e 0x187c34f404d8452) (w 0x1f4c2608550816f 0x8a41c2804d0f86 0x2a8a01dc03b0f92 0x25ba026c5090a32))) (q (q (w 0x47c56e40db87ba 0xd7c0ef801881bf 0x6364b1895082f7 0x77633582d90641) (w 0x77e5028b910609 0x58c0b280890631 0x1b3c33c80f68453 0x3de01481ed0de2)) (q (w 0x221a11fc43b179d 0x361444142c18a1e 0xc86415869f080e 0x26ba193c3151675) (w 0xb6c5a9432b826e 0xe96097801a86bf 0xf6640281250ff1 0x40e08a81030035)))))) (q (q (q (q (q (w 0xa6a0adc53d02b5 0xa5c3048211052a 0xa6e539829a87d3 0x6a60d6841d0351) (w 0xfee3fe821f0fe1 0x1ff21ffc0410f09 0x38bc3fd441398ee 0x116e00a8a42883b)) (q (w 0x2ee42c5837d0bf1 0x65a23cc5cb0b02 0xfb45dc82fb05ee 0xfc61fa85f907e2) (w 0x2f5a246c2e3119d 0x2f5a24bc60f04b6 0x17e41c1858b0402 0x87449783c10e9e))) (q (q (w 0x247c2d585a904b6 0x1740d8449f8b02 0x178c52182af094f 0x2532260c417139e) (w 0x160460644df8b96 0xccc62f44e58b96 0x1e40dd899e89cf 0x149e1db87aa89d7)) (q (w 0x2b2c136838109d1 0x31d2136c5cb0b02 0x265a295c2eb01ce 0x1d343ae4551973a) (w 0xdfc00945698f52 0x19435287fa86ff 0x16fe045880e8b4f 0x1fea303c74d0ec1)))) (q (q (q (w 0x7141a84609805e 0x2c5c428801a86a3 0x1b0655b88948cff 0x2aba365c43d0af5) (w 0x14fc4e584a30c76 0x4ec4d746cf872e 0x1b5e19e87068da3 0x12aa36dc5231575)) (q (w 0x297a372c3970a8e 0x4a003c007023a 0x65a376c51b0a16 0x2afc59e46f18dc2) (w 0x1c4e0898a2e8df3 0x123204fc09f031d 0x1a945ab448d801e 0x1ca63558b8a8e2f))) (q (q (w 0xd2a39acc190b15 0x25346b089b3006a 0x172c2c086431136 0xb7c08283028697) (w 0x18ec029836c820b 0x68c03e836c8e73 0x12bc23a41a382c6 0xe940b2473b88a2)) (q (w 0x160445784de8e7f 0xb1c5bd44df8b9e 0x3de15f80f68e97 0x1b123abc1f903bd) (w 0x1d5c1be858b0d1e 0x173c2c08d6103f2 0x1d5e3bb8b691b4a 0x173c19684e50ef1))))) (q (q (q (q (w 0x1ddc5b484b90ef6 0x1de43ab80650f0a 0x1d5e3bb85cf065a 0x1b6c44881150035) (w 0x31a43bc84510da2 0x24d2032c77700ca 0x152c3bb87790d56 0xc442e7831500ca)) (q (w 0x88c03283ef09ca 0xba2032c3150622 0x2614169835701ee 0x2f7a07bc03b0676) (w 0x272c55d8b870a0e 0x39407b877908a2 0x1a942df833b130a 0x1943bd84b917a6))) (q (q (w 0xc5418887770076 0x1962e782230c86 0x19dc35584bf13ce 0x1944e680650eae) (w 0x190c4b3875681ef 0x31a236dc0650b9e 0x2ba45c287ef1bde 0x3dc36d87770ff2)) (q (w 0x1dea032c0650c86 0x3de33b86ab1bfe 0x22ec27781c50d21 0xcec33b845f0b9e) (w 0x2614032803b01ca 0x298c07b803b0676 0x3de33b806508be 0xbc4b58de30ff5)))) (q (q (q (w 0x19422f80f70b7e 0xcec2a888d881ef 0x291c07b455189f2 0x19dc2c088ae8db7) (w 0x1a446f084e88eaf 0x173c3ab85811ba2 0x2364072867708be 0x73427c803b0676)) (q (w 0x13e418a8daf0ebe 0xc5422f84de89d3 0x19436d84e90cee 0x16c424044e981ee) (w 0x2a36dc02f1082 0x2374176800b8096 0x217a3abc2d310ae 0x7340b0818f011e))) (q (q (w 0x1d960f28756831f 0x1dae0178089049e 0x5cc0ce8ccb017d 0x41c0478cc7031e) (w 0x86410d85010e7a 0x2240e683270ed6 0x1b6c01d8e030ebe 0xbc18a85cf046e)) (q (w 0x117c27483d901ee 0xce46f9418f80ca 0x25ac2728784833b 0x1de407b806508be) (w 0x117c1a540f7831e 0x2f7a0c7c0f700ca 0x340448644e5920e 0x1404305890717be)))))))) (q (q (q (q (q (q (w 0x13a62c082370662 0x13942f88ae70d2d 0xb4c274860f0432 0x13a649389c889cb) (w 0x1e1459284e5072e 0x3dc03285cf09f2 0x1396277818f0076 0x1c5c34881b506b1)) (q (w 0x261407285cf0966 0x3dc277806508be 0x1c5c2df803b0676 0x1dec2e780f70966) (w 0xea272c18f09ca 0x1396272818f117a 0xb4c184800b060d 0x19c417087dc8017))) (q (q (w 0x173c3b2890c85c3 0x1940c7803b08fe 0x13943c280f70b02 0x11fc3b280648d23) (w 0x16aa36dc0f70076 0x1d960588209146e 0x1d9413289271b2d 0x2ee44ed8741006a)) (q (w 0x267431386910db6 0x117c2e786430b02 0xec032823701ee 0x1962728785031e) (w 0x237408e82051585 0x2bac032418f90ae 0x4dc00d406581ee 0x139630487ee81ef)))) (q (q (q (w 0x2e7c304c43b0615 0x32e4145839b106e 0x11f44888bc90c7e 0x1e2c0c98477032e) (w 0xcc40da8517022e 0x279c18b835706b6 0x12e416185810b96 0x1943b782370c86)) (q (w 0xbec1e68dd08d23 0x2c7c2c580390402 0x2f921e6c5cb0b02 0x14dc1e683f104b6) (w 0xf362e585810c86 0x129a1f8c9e700ca 0x273c15682af0ac2 0xf3424f89cd1c42))) (q (q (w 0x7141f884b30a6e 0x1dec34880650c86 0xec19885cb0b02 0x1dba1e6c7850676) (w 0xf361e680651a12 0x14184835f0619 0x25ac3528a8886bf 0xf363bd83cd0d22)) (q (w 0x96c1f8c60f123d 0xec1898e10894f 0x1aac1e685930676 0x1943d68d090cee) (w 0x8439c81628d23 0x42c2918851176a 0x215c46e8b77023a 0x26b401d83330672))))) (q (q (q (q (w 0xbc33c87ef097a 0xcc440480050c86 0x1b6e3d685cb0382 0x284a1cac3950759) (w 0x215c184803b05a2 0x2b3a1d6c11d1786 0x14a42f88b710026 0x17ec12d86a317ae)) (q (w 0x27242d58d97072e 0xec46e82050b02 0x12dc1d685cb135a 0x190c19886db0ff6) (w 0x1a442df87ad1a12 0xeb61e6823700ca 0xeb207bc0f7159d 0xa0a348c3cd13d6))) (q (q (w 0x16042e5858b039e 0x23c434085e709de 0xc4c01d833b0cc6 0xcec4c280e50b7e) (w 0x16fc34883130076 0x1941e683ad1a7e 0x3fc19583688507 0x114455d873b167a)) (q (w 0x1419f8b0a875b 0x3dc0988ace879b 0x1a4609a8a6481ef 0x2f61cb85470179) (w 0x2fd236dc0131815 0x71c458473988a6 0x1a1e3438bb88e83 0x71c57e89fd0e7d)))) (q (q (q (w 0x1dae5d182828e7f 0x19414183b70edd 0x71c465835a8edb 0x2abc3b68e19036a) (w 0x172c20b86430b02 0x1dc61418b2500ca 0x168e65c84510b45 0x2e4c3fc85f1092d)) (q (w 0x1dac032882f0b46 0x172c2c087710eda 0x1d722d1c283164a 0x31f43f647738fbe) (w 0x1e261418b250bf6 0x1e2425e89ad14b5 0x168c2f2800d0032 0x1dc43b680650c86))) (q (q (w 0x125a2d1c5cb0b02 0x172c2c08643135a 0x178c6668262892f 0x152c32185490bca) (w 0x16043b8876d00ca 0x15261418b250b96 0x19435585f1092d 0x2e2c1418b250a96)) (q (w 0x2a7a3c4c76d096e 0x152441787890db6 0x16042e585a308be 0x1db43b580650ee2) (w 0x99417187dc8a93 0x19bc605860f08a6 0x172c2c083c50796 0x168c63e88048b47)))))) (q (q (q (w 0x17ec3b6876b135a 0x3400a8283164a 0xf2c2c085cb0bca 0x168e32180650a92) (w 0xb0c1ad81b507c9 0x12f41ec897d04c6 0x1942a586430b46 0x15241e5876d0ed6)) (q (w 0xa0c59285cb0b02 0xeb472b82e287cb 0x233c307868d04ca 0xf2c11b8643092e) (w 0x2c942c08549078a 0x172c41780650506 0x1db41f284b71716 0xf9425b8b8b0d56))) (w 0x196141854b0eda 0x8de3768dbd06d5 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,67),(3,4990007617582793082260203461935129),(4,60480119504937),(5,387356300755009557),(8,163),(9,119860593524869),(12,119860593524871),(13,9798992004),(14,119860593524883),(15,32040076422541273759096898),(23,16979255381),(28,14228693133),(29,1474612),(32,138550613057660),(34,262471096758649569834780794900),(38,9335065932723589333078),(40,999917878961578119),(41,9076843046387410083975),(43,262461726402811796363464032262),(50,16711999512),(51,66527433515093),(57,22541666271249),(58,139103657795686),(59,3911178174069274378265),(65,81916367994905),(69,138555177050236),(75,139102516093015),(76,9445854497300932894873),(77,9445746396066469290144),(78,32040039493021579400593414),(79,5111721884058794669231065699352716),(81,959366236432547864),(87,828746454008995975),(88,1040433780048076967),(91,901219),(92,1121523314164293729),(93,544994935452311589),(94,1121523315238412495),(106,9187478468785342161058),(108,571994494808431418821982707844),(109,68727664648261),(111,17614360195764927892965315670062587908),(112,117661972979867),(116,14942245541958624911366),(122,257507245719818251383861297158),(123,69823657410009289765101700),(124,990910129816895621),(128,12147925126),(129,14295408774),(130,959370086870974611),(144,7181500513),(146,138546787311701),(160,32987026743317),(165,756683903913345044),(168,41210753663090956627257499036870246553),(169,1139528917520515253),(173,137454054760658),(174,3911124121526621863942),(175,262469283369942666991620341784),(179,57180846399558),(182,6107619350),(183,216060074876946),(188,8191327264452173946921),(189,74357239914028594649202823),(190,499956189325631510),(193,116562259910788),(195,338959623475724870242004795175517006307450),(198,2150158270770637147322208630128644),(199,8560329703775375245365),(204,77379554463065167384281233),(205,8228184702363708260488),(206,274854728576330451828112572469),(207,32038969464751920242696214),(209,4381522934052738583677898633396369),(212,932349587209011350),(220,137453853434069),(234,262463237744585285533027155974),(235,2150150837085292667578302660231172),(236,972878684850651272),(237,26643054691),(238,4027015194),(239,70125704383946569150800036),(240,123709488152729),(241,8389304397),(243,9335092931777203462169),(245,144296672570206817091529700672278408347654),(246,1315075283132653572),(247,262468980880201815603684622340),(248,828761848916811924),(254,68724845813801),(255,1013430326977274009),(257,810742502202318980),(260,102266259734690),(266,10847144907794660253702),(271,8120885333),(272,126455515504774),(276,614083548121356332923924676753),(277,204817),(280,88255421988844984502124548),(283,8302030241950000758918),(285,468412297619251205),(286,1044959372659425413),(287,557135586046667262227242877063),(288,8560172045896539406396),(289,9076870068535266394247),(290,4543809458861000241196445144825992),(291,136903896260761),(293,60480119693319),(298,8744644003431160627348),(300,1806001728584532012),(302,136904701427823),(304,120960776315013),(305,9076843046387410649286),(307,56630687973383),(308,1135030266232471759),(309,56630687637529),(310,9298280536464919535749),(312,5839044630),(317,7315259437),(318,4990064567963310287400300071682208),(320,9445872477612233072813),(323,53332622827552),(324,122060555886739),(325,8560307163234766790804),(326,9298226487219660783764),(330,57181517258799),(331,3355828239),(333,60476293955598),(336,2435235959247418310662),(341,1252047978764632082),(345,50583239294995),(348,9335070434673412186245),(349,468418346275250181),(350,441403896880578610),(352,986405429000274068),(358,633900564528076345723970044064),(359,9335160511064878800934),(363,29139474259987),(368,9335174024611935772819),(369,102266662445202),(375,123709353918617),(389,8302034751048126169233),(399,563017030610559009),(400,309521885969958424293369397292),(401,105016045478050),(403,1121489226216661137),(405,8523368657784918974599),(406,1121523864994226360),(407,1108009767241474203),(416,37480611392548597437677612),(419,8389271631),(421,9187518998433007837353),(424,76170628661445692916662412),(431,477405752508727300),(432,37480611550193828399530053),(433,224306680922183),(434,32039670540121858879045636),(435,9076798001593970188423),(436,887298196832829572),(438,950348591616016516),(439,68726456705072),(444,1108013067185864867),(445,1459212463857246212),(447,119860593467525),(449,116561924366468),(455,50583239565331),(457,68725315878991),(458,6612323053149397517788560641556486),(463,6198664521646495924264),(464,126457864577158),(466,84122774061188),(474,1567320846489067599),(475,136904700600361),(476,1130525566757953671),(477,262469584900286167515547189252),(478,4026736657),(479,15053020595190753755202),(481,7896021699202881994838),(483,68725584339004),(484,932334193106534532),(486,309517048606306346713332465668),(487,12949997181997993336838),(488,14647097636781151133702),(489,7895895594564756512854),(492,138552828133500),(500,57181517266991),(503,9298280511169976664088),(504,74357498236005668038754472),(506,16913375373),(509,1035945576267456614),(511,138550612819992),(514,712783),(516,1153060607592718397),(517,10810269458237556883522),(521,1139537163924217958),(524,15436669071),(526,1139533865389334624),(527,123709488275637),(532,15053020599039849799746),(536,53332018831392),(551,14757823148216879308818),(557,9187491977934352736403),(558,981902380739747986),(568,67103057766500567625154702),(572,9298280536464717873316),(576,7895967656007152246870),(581,9335043388883439091857),(582,626472017155223446638296465541),(583,1139537711398125655),(584,1237042),(585,68723033841696),(589,477434891244609558),(591,623996137519433099450655604904),(593,999917878962077846),(595,74357498236005668038746280),(596,1153060609405583580),(608,75264450828109875804430496),(616,1024060),(620,7305671852795540676743),(622,8191075029339883053191),(623,76171514154718419867836585),(624,6980165673),(626,1139533865390080096),(627,46733204037657),(628,136904701427765),(629,436895896656224281),(639,20771337607268989064325592602590527534),(640,139100905914530),(642,76473782453511248071335969),(659,9187518997880298545238),(661,163426221028544491710826356742),(667,76171403478768024477548712),(680,1044903839536947253),(686,843817),(692,954855489643642948),(696,67103352950399905621999684),(702,544992183317839917),(703,2150192938532973381531943561609264),(715,68726456688710),(718,8302025743299115630788),(720,1548413),(722,26391030841369),(723,636377653938295084474554318944),(726,6980165670),(728,99517144965267),(735,138555176222816),(746,77380587498728999716487330),(749,224857241894961),(750,75566940541929766276989083),(751,307040565614518935669856370754),(752,1819512526996881452),(753,16040706239),(754,609136625549358436973670629510),(758,990887036851585172),(759,1639378441399271468),(763,9445872489157440684194),(764,138554371571884),(771,1008885487811199017),(772,8302034751048126161041),(774,569519521387300352600585650311),(775,16040706222),(778,74357719596871321372663833),(787,139103724478633),(800,1787965337627672585),(805,1918569482702643314692),(806,9297915686063578996821),(813,70126220951344472684806312),(822,127007888580741),(825,9076816018191838306482),(826,138555311210682),(828,712723),(829,8338919220998489505940),(831,8117526762517664243846),(835,9187523510829667950756),(836,92368640614409),(840,972895730905170073),(845,57177356402696),(846,29139205824517),(852,1153060608063275196),(855,1751936540138848260),(856,67707446749699107198189704),(857,1769950938648330244),(858,74357719601440902302081201),(859,1677885457),(860,1751958533056086060),(861,1823994134176776196),(862,3318039),(863,1842008532686258180),(864,32040113316021723254399008),(866,138554371571901),(867,3350793),(868,3099161102320341663748),(869,77379554481080115515359377),(870,9224371956932157210771),(871,609136625549353934474159186088),(872,1040450275608510599),(874,3252503),(875,15089999660526044921902),(876,1153060608666992819),(878,468427692124086289),(879,32989308690452),(880,103915996954786),(881,262472304688200871703444914192),(882,9076838533990616522902),(883,3318049),(884,8117490733720645353617),(887,3252517),(888,66497598583874693809471628),(889,3350821),(891,3252519),(892,972894631594934405),(893,3350823),(894,1769972931565568044),(895,14352044320389790793794),(896,75264155684703894810968198),(897,14499618272979467206722),(898,1819512527466643500),(899,1842030525603495980),(900,138003206561942),(901,59380607877137),(903,3252549),(905,954862636805177428),(906,3252551),(907,9335174025163101184216),(909,68010194893611054184792209),(910,14942340130748496445506),(911,14610298737421724516418),(912,756685010740740136),(913,27381252195),(914,27112816739),(915,999896434793955470),(916,1135044010799005912),(917,495453139857178701),(918,3318109),(920,3318111),(922,8707908162154976944153),(923,954843394345042004),(924,120411020501140),(925,1121517267924459716),(926,963850593599782998),(927,7969822201690033651857),(928,936832844864520327),(930,37480722203628425615786028),(932,1008886589873487968),(933,6510051345),(934,4563738641),(935,1135034664614461636),(937,65592084914381524554621062),(939,387356300755107864),(940,9999712309),(941,65289853454939626171441202),(946,40878466961410819600947843893285896328),(953,954842292349993001),(954,562979093835259945),(960,6980165702),(965,120960776315027),(966,1121520016569286852),(967,1117012568181407864),(969,6913007695),(974,32039855025580842439712786),(985,8121049129),(989,7859069664260307075112),(995,468396903785209861),(1003,68010047306130620176081044),(1006,1126036811544150194),(1007,6509895697),(1008,468396903651024913),(1009,1787976885251268612),(1011,1116972980930379896),(1013,1958010),(1018,468400752277233669),(1024,7305658334849832984711),(1029,302088200514816231442559287346),(1033,29140078370836),(1037,2619671858843062804484),(1039,37480537763218633274179632),(1042,1139548160517644476),(1043,382835107532316694),(1044,9187586561774139646105),(1045,1024094),(1049,770131),(1050,138004213055654),(1052,382838957232504857),(1053,10773281374154447331332),(1054,10133848102),(1055,3355828265),(1056,9335097437577800917128),(1057,1071984270166614182),(1058,47830903496724),(1059,999527),(1060,77380403053827703516528760),(1061,1007638),(1063,1044962113653235737),(1064,990909028627644563),(1065,1130524467246309524),(1066,122407650351096630683951170),(1067,434198),(1071,84122774044758),(1072,8302007711854148894856),(1074,262472306053458114634320543810),(1075,9445872500154771120212),(1077,81919455076377),(1078,1013427024415604872),(1082,8523395679932775022742),(1083,1040449722765156487),(1084,855768601864618126),(1085,53332018872397),(1086,770095),(1087,999883789940473998),(1088,3557064724),(1089,262470492037476332793191841836),(1090,139100570427539),(1093,1153060609606779061),(1095,84122639433780),(1096,139102718173331),(1098,222108462784544),(1099,6912606225),(1100,9297843613625530097688),(1101,9445854497302006636713),(1102,8523395679932774629508),(1103,7637744768020833730696),(1104,140752589643984),(1105,9335052421375286984858),(1106,7305658333200229924999),(1107,382843355748802580),(1108,843870),(1109,9076770979996205965462),(1110,138555311251631),(1114,335904),(1115,8191327264457945718919),(1117,8389361724),(1119,6510313497),(1121,6510329881),(1122,414377898989232148),(1123,999903580948381729),(1124,68727664771125),(1125,11275468849),(1127,9335160511064878801074),(1128,770070),(1129,770086),(1130,56631359103017),(1131,1139538264241578148),(1132,563000534983155732),(1133,972878684850667668),(1134,434214),(1135,136905171460294),(1136,15089819494548301324294),(1137,53332622442513),(1138,1139514621721690274),(1139,8389042217),(1140,9335115471767049961634),(1141,130299107868720),(1143,999903580948422798),(1144,68727664902197),(1145,11208417330),(1147,4026966052),(1148,8389607469),(1149,990895282383364229),(1151,53332153114649),(1152,37782953658532082238308398),(1155,16980336855),(1156,1121518367436087446),(1157,626464158473250091408106291333),(1158,1139538264241840292),(1159,382835108740366361),(1160,70126036425336046155350150),(1161,999894785526513806),(1162,5839044633),(1163,81919790981188),(1166,95668787273862),(1167,74357719601440902301991080),(1168,8389492828),(1169,6510329948),(1170,1007654),(1171,1368117),(1172,1466535),(1173,6510329888),(1174,4026867744),(1175,117661570228358),(1176,6510313504),(1177,5838782489),(1179,6510051353),(1180,68725986730009),(1181,8389042208),(1182,972894631594459229),(1183,1013430322749120654),(1184,8302007728900203028615),(1185,98531291680774055686422596),(1186,6509895705),(1187,7895963125465462652936),(1188,999887088206897294),(1189,2751774745),(1190,8560329698275535167620),(1191,6510313551),(1193,3557081110),(1194,1013431976714764496),(1195,68010194893611054185111712),(1196,60479649480745),(1197,136354877866089),(1198,990910679572709509),(1200,68725181423641),(1201,1787965337157812228),(1202,999903581149773966),(1204,414377898519330841),(1205,1139528367697231896),(1206,8560307153885360521301),(1211,491565),(1212,990895284665188492),(1213,1035951066040410153),(1214,1139528367697362984),(1215,53332488224785),(1216,563000536660877337),(1217,54407860551667615931891737),(1218,4026966036),(1219,8389042196),(1221,57181114777668),(1222,1783483730447679532),(1224,83020040822866),(1225,68727664451629),(1226,1004422578101199045),(1227,563000536661000252),(1228,77380587498732848476881044),(1229,1013423728363749521),(1230,127008022798471),(1232,8191322747111268794503),(1233,999887088274006158),(1234,2147688455),(1235,68725986992160),(1239,8523368657784918950023),(1240,828761849185075333),(1242,972895731307806868),(1243,968391031027835033),(1244,69823731201487537983512728),(1245,495453140528291910),(1247,1139547610023633084),(1248,57179302404104),(1250,8188125278),(1251,1139547610023633080),(1252,136904701427878),(1253,8523409190731657134287),(1254,140754200355000),(1255,16040648878),(1256,69823546729544850930417811),(1258,544996034964144169),(1261,116561924366483),(1263,9445746394417134698656),(1264,9445746396066469306528),(1265,9076870067985173766183),(1266,7969822190145161576581),(1267,136904701575352),(1268,1139511872942538905),(1270,57179168186376),(1271,7047444454062500708488),(1272,1139548161390158012),(1273,846777897163235461),(1274,990895284665188500),(1275,1139547610023633044),(1276,262463237744553761984097738756),(1277,126458065182804),(1280,8389451870),(1281,8264898010239397003344),(1282,1022420481855627428),(1283,887266306565677081),(1284,1022418282630906004),(1285,70126220951342823417462991),(1287,1116985071933661201),(1288,56630687973398),(1290,57181114761224),(1292,8781650092566125265041),(1293,9335065929974743187604),(1294,8117540287059971874949),(1295,8707908162163903733966),(1297,1024110),(1298,138004548583588),(1299,1013428677710028948),(1300,16644374633),(1301,1787965337627713540),(1302,794715),(1304,139102516609205),(1305,968371786755506323),(1306,14429888659),(1308,6936791013409513742357),(1309,1153060607928680610),(1310,204819),(1311,1076479072627450006),(1312,53332421550112),(1313,9187491977934352736390),(1315,8389402711),(1316,990910679573217461),(1317,1139529467276443829),(1318,1117015317564457080),(1321,47832111587335),(1322,59380607877161),(1323,1139547059529613432),(1324,6980165699),(1326,1135045110847455431),(1328,59380608065616),(1332,1117010915222388856),(1333,8187682863),(1334,8302025743848468381841),(1335,107),(1336,74960337607122626161082516),(1337,401455),(1338,1139542110049312935),(1339,2535568627545315939010346144448556),(1340,9076770979995400216723),(1342,468430992672809039),(1343,32040113307019472607395865),(1344,8117549295912521187534),(1345,770107),(1346,990910129817288852),(1347,67076719501344),(1349,108312969494662),(1351,8302030245798761267240),(1352,990910129817288885),(1353,972895727079120967),(1355,901179),(1357,3099323249499515797510),(1358,8389091360),(1360,68725987065941),(1361,981902380337037398),(1362,12684599388),(1363,846777897163325574),(1365,1139547059999326328),(1366,1035947774888738918),(1367,74357498236005667501834391),(1370,9335047913926496157736),(1371,14942340134597927993410),(1372,14610298741271156064322),(1374,123159329734855),(1375,121510330744965),(1376,4990022472863264538348699038982152),(1378,76472860107361394892087380),(1382,138555311235258),(1383,69823657410009289765077124),(1384,8117490733720645304465),(1385,7674638264415596716172),(1386,14831853593),(1387,1639378441399410732),(1389,6912622639),(1390,17614360195764927892965315670062546948),(1391,1112492474403037348),(1392,990910129816936596),(1393,9150566960191495512184),(1394,1153058408234418329),(1395,138004280434854),(1398,9335065929974743072916),(1399,4990042280206309504203040901742740),(1400,4575283464424686731308),(1401,843863),(1402,6198795139783477764136),(1403,124255820685381),(1404,74357424381469331744276614),(1405,9187514495383337353363),(1406,972878684850626695),(1407,6913015887),(1408,3154452512),(1410,126455112474729),(1411,7969822190145161560199),(1412,7969961814928219381908),(1414,990912328840544404),(1415,140754468642997),(1417,756688860038086696),(1421,6789122479188201316485),(1422,129757943226564),(1423,136905037242564),(1424,9076770979996407218326),(1425,815243901531111464),(1426,136905171460193),(1427,9113736524086650511524),(1428,544961945942655001),(1429,57179168251921),(1430,56630687719446),(1431,136904701231270),(1432,52232909922324),(1433,990910129817165977),(1435,1126035162276708530),(1436,68726054076466),(1438,990910679573217413),(1439,68725986992153),(1440,1108005919353659542),(1441,53327991848980),(1443,5838905369),(1444,1013428677710069908),(1445,468400752277372935),(1446,67076786634805),(1447,1459212464192790532),(1450,8191210140627440353415),(1451,1153058409375654104),(1452,2535563671855190409825249164050436),(1453,8302025742199402438809),(1454,66498742345049960996716628),(1455,7382827025),(1456,2751725585),(1457,8120967235),(1458,9076798002144061571207),(1459,1548320),(1461,9076798003793396162695),(1462,8302034753247350751377),(1463,68723436593188),(1464,9076798003793396162710),(1465,1116971880478351369),(1466,846776247090618516),(1467,262463237744544753136515039236),(1468,68010121088617062100770900),(1470,136346421501969),(1471,122609976647877),(1472,16040583354),(1473,1139534964834541732),(1475,972894631594926228),(1476,981897982155833478),(1477,140754200355032),(1478,37480611550193828399554626),(1479,999917878962151559),(1481,981901280825409620),(1482,1121518367436087431),(1483,1024103),(1485,84122639843412),(1487,74357498236005669179801735),(1489,136904700829793),(1490,9076838537839242788999),(1491,75264192600716641195188359),(1492,127558851682329),(1493,113263389139078),(1495,8389042221),(1496,1842018981268160537),(1497,9076811514592278274198),(1498,1139529467276443801),(1499,8117490718327079862417),(1500,136904701411492),(1501,139102651064473),(1502,9335065910729732423820),(1503,16040706225),(1506,1153060607593439420),(1509,50583239294981),(1510,71939646596776409689276550),(1512,2751668241),(1515,8707908162161353261224),(1516,563017030610559046),(1517,4094124054),(1521,6308945945),(1523,170161456337575601869779096912309474443270),(1524,46732801286149),(1525,8486511133005321674777),(1526,4026867729),(1527,7859069662060277170216),(1528,563000534513369133),(1529,47834259169287),(1531,990910679572979859),(1532,14832083004),(1533,950360688592978068),(1534,1139538264241643693),(1535,9335097460669155811461),(1536,2535563671855448907461402873413676),(1537,1153058408234393753),(1538,1121531561642492073),(1539,1044959372592316565),(1541,626467785914823264191076696196),(1543,828746454143139861),(1545,6678482547142590365841),(1546,76171477234213074878718112),(1547,846779545021481100),(1548,90715413979161),(1549,2150158270770784766324540019195910),(1550,1121523315305259177),(1551,1153060609606721724),(1552,9445746396616225054880),(1553,29140078297108),(1554,8302003220351229903001),(1555,1139547609352544409),(1556,140754468946125),(1557,8707908162163501007045),(1558,1139534415213011092),(1561,123314344747336099095494722),(1562,1837535725022232626),(1563,56628204609558),(1564,140754468692149),(1565,9335119974269850337366),(1567,4094124070),(1568,6980165719),(1569,47830433693704),(1570,563017029469773901),(1572,1008890439305035872),(1573,9335034403677772824780),(1574,1139548160517742780),(1576,57179973738535),(1577,1139534415213011140),(1578,307042379040141845761037533250),(1579,68727664771117),(1580,8302034716959037333646),(1581,901142),(1582,262472003526792244406432153644),(1585,3557138452),(1586,977398225181523992),(1587,127558851764311),(1588,1121515609998917656),(1589,1116976830227726456),(1590,252559716987521837668862312452),(1591,307041169708493863709275947074),(1592,999917878962077875),(1593,1134986279256858705),(1596,1139547610023649464),(1597,60480119644208),(1599,1008926177124515936),(1600,66527836340304),(1602,8560118009301034123397),(1603,1153060608667254963),(1604,67103352950413652806238343),(1605,262472305979671137239970709570),(1606,549710667369995814319500083332),(1607,7449518127),(1608,67077457903695),(1609,8560329705974398263431),(1610,981897982156013608),(1611,77380587521266242058068052),(1612,8744770122914773704864),(1613,32039855016569794759639046),(1614,1121479876609237016),(1615,8389492796),(1616,9335065929422839357574),(1618,262474118076930293647676858374),(1620,117661570228361),(1622,2150173131189781296628164591108116),(1623,1139534415213011077),(1624,6912647209),(1625,57177356402705),(1626,8302034714759812751502),(1627,8389042212),(1628,119861063303365),(1629,56628405936150),(1630,468430989316923400),(1635,828755250437603461),(1636,6308945939),(1640,68726725247027),(1641,123709488275664),(1642,6510272537),(1647,2150187976193350061137708989063174),(1648,7969952822022145548340),(1649,1842030525804879918),(1650,6912983127),(1651,563003286044237904),(1653,6509953049),(1654,1472713363241877508),(1657,68726725238869),(1659,6912548886),(1660,468400752277356569),(1661,7674566190327676338309),(1662,4501446958981254275122),(1663,68725986992181),(1665,127004935118873),(1666,743151116342337544),(1668,491561),(1670,7231862348606625349765),(1671,68726725247029),(1673,563000534983155748),(1674,8302025743299115614368),(1675,53327991848968),(1676,68725584339012),(1677,3911169165218134999084),(1678,468427692728123400),(1679,9076820523440800456902),(1680,1153060607593136290),(1681,67076786634771),(1682,8389501009),(1683,57180980633648),(1684,468418346275381273),(1685,843835),(1686,743151116342337561),(1687,70125888864912949475049636),(1689,68726725271643),(1692,554003234286264358),(1693,19949489871648497254678534),(1694,1819512527668027438),(1696,7674732831760427630725),(1697,1024045),(1698,60480119504941),(1699,6912983081),(1700,1237045),(1702,8264952076524132671509),(1707,4026966057),(1709,563017030140862524),(1710,468418345805676589),(1711,11953958580309893677126),(1712,127006747828393),(1713,6494042131851214160008),(1714,1008890439170834528),(1716,3099161103420054618116),(1717,418881500093194260),(1719,10847144911643353612294),(1720,9445872504003532390573),(1722,9298172442926566744188),(1723,385056),(1724,76472675441738631538278548),(1726,7674566190327542120583),(1730,999471),(1733,1024053),(1734,8187772975),(1735,59380607615023),(1736,810742502202318983),(1737,10773137257317103992836),(1739,9076843046387410387110),(1741,7969961814928219381896),(1743,65894242622850078675615876),(1744,574468863360720706075104714918),(1745,1153060607929024727),(1748,1116976830361927800),(1749,1117016417478754424),(1750,9150598490336890331256),(1751,6510313489),(1752,515036255277526834930159779856),(1753,5050929127934815293999836757803145),(1755,74357719601440902302130351),(1756,1035920279580893224),(1757,56630687973401),(1758,123709890871443),(1760,2109623162728739484342333489594372),(1762,4990044759108813277451255473561640),(1763,8191286718313780134033),(1764,8389320783),(1765,9334863232799689334808),(1767,1677901841),(1768,9298203972522206658692),(1769,2515281263158676100723159224303636),(1770,7248609327),(1771,6510329873),(1772,1116971880478416921),(1773,9335169523762027266236),(1774,6912983131),(1775,794703),(1778,57181517570070),(1780,126455716831366),(1782,619045283798338812550239895698),(1784,6912958551),(1786,2535563671855448907461402672087084),(1788,1116971880478638105),(1789,103909553512473),(1792,6912925721),(1793,794641),(1795,309517049860838085356178350126),(1796,8560307160485383684229),(1800,9445854485204156858464),(1804,1076487318427402390),(1806,468427692124217361),(1808,609138741206458775317888958598),(1810,6913007703),(1817,262463237855265752722788368388),(1819,123709890871459),(1821,1013431976446238865),(1823,1958013),(1824,3557154857),(1825,9076843046387410321533),(1828,609138741206458775317888958597),(1836,2150098842092227130141894210797572)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2590469 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2572009c0131b3d 0x4665fb801b0232 0x1f742c586850d55 0x2d5c23b82f505f6) (w 0xa0e2c086430cba 0x95631f846d04a9 0xbd623e82fb1771 0x1aac1a282550d2d)) (q (w 0xbd4236828b0412 0x87414186370c7e 0x19745ab85811392 0x46400b86430b96) (w 0x279c65c82f4802f 0x46400b839b08a6 0x5c2e58282802f 0x11dc17d8478802f))) (q (q (w 0x32e4597845304b6 0x1604488839b00be 0x279c17a801117ee 0x255202fc5cb0e2e) (w 0x98c46f8b9f0822 0x16042e5891100be 0x5c0088bf70c86 0x99456640178076)) (q (w 0x388416f891f0fba 0x172c2c086430036 0x90c1cd827c80bf 0x11ac65c89cb00be) (w 0x16042e5826d0e9e 0x141c60e86430ad6 0x2e2202fc5150a26 0x17c5c541198032)))) (q (q (q (w 0x17c291872880bf 0x46200bc03b002e 0x17e28d8dbd0a16 0x1b2a00ec01d0231) (w 0x66400e411983a2 0x4660e8811913c2 0x160424f8e491ba1 0x14a43aa8e3b0333)) (q (w 0x49c321882b1b9e 0x1ea43d5864d00ca 0x1eb2136c97d0b26 0x25f4326826d167e) (w 0x1942c987a90f56 0x1ca41db84e484db 0x307400b85cb04da 0x1fac24f426d8076))) (q (q (w 0x5c1ec86630c86 0xec1368717183a 0x2abc251426d8b96 0x8041bf8bb884fb) (w 0x345c30387ac8507 0x297448f42f58d12 0xb7c22c87dd115a 0x2ecc141801b191a)) (q (w 0x190c60e86cf0022 0x247a17dc581174e 0x1f7452e867504ca 0x6c6e882df078a) (w 0xd1632185370b02 0x162c1e284a70bf1 0x12741a282010506 0x14dc3678ba705f6))))) (q (q (q (q (w 0x307432185810d56 0x23c220428396ae 0xbee0068bab0322 0xec2e580170505) (w 0xe5c12e428384da 0xf542178c7f0012 0xae400d425d8b8e 0x190c46f8243072e)) (q (w 0x19a443243458b02 0x1a7c351842706d7 0x9741a285fb1406 0x20242e38a35120e) (w 0x9b423f8005076e 0xec60e8b570d4a 0xbd212ec5cb0506 0xd45b880c3023a))) (q (q (w 0x2efc15783710072 0x273c5dc8abd0572 0x9f41008bff072e 0x17ec3518529113a) (w 0x190c12e87ad164a 0x160413680650022 0x172c5ab82830d4a 0x5e01d8c1d002e)) (q (w 0x9761cb8aaf147d 0x9f2136c1711465 0x1604343427d9a3e 0x297429b42838b96) (w 0x117414182f30fba 0x388400a8199078a 0x190c2e585810622 0x146417b86988333)))) (q (q (q (w 0x312a17ac90d0be2 0x175434a860b0cde 0x14243458dec868b 0x2c7c17982f7068a) (w 0x2ff417a83831772 0x388400a800d0332 0x172c32183790b02 0x3840d741998622)) (q (w 0xb342b3868b0fba 0xe0c16f81c5163e 0xa9c15282f50036 0x290c20a891f0b56) (w 0x127c46f85810486 0x4fc26186530332 0x172c188801700ca 0x1d7a179c6430076))) (q (q (w 0x30c2b4802f0e9a 0x2ee41b88039006a 0xa9c20682f30402 0x16ac35a897d1486) (w 0x127c46f8243123e 0x190c18886530332 0x130c2e585810076 0x30e00b8065027e)) (q (w 0x137c29b84c1093d 0x2734352856f0ac2 0x4fc32184c30186 0x172c00b803b00ca) (w 0x1604682858a8187 0x66603280790b96 0xd6c15282a7118d 0x16ac48f8499092a)))))) (q (q (q (q (q (w 0x179c30c85fb11be 0x1eb42e382c30332 0x172c06184b30696 0x5c01d86430b02) (w 0x6663298b0e8187 0x28c400b80c30076 0x3842179c0c30076 0x12e417985930d56)) (q (w 0x19217ac0170186 0xbde16185c719f2 0x18f42d282051c85 0xcc417b81e50606) (w 0x45c16186550c86 0x19417a83110f5a 0x5c25c82f30b7e 0x31fa17bc03b0186))) (q (q (w 0x16bc16084170506 0x190c31e82f11086 0xd2423c42f1822e 0x79410282f10606) (w 0x171c0328cf90b4a 0x45c18887ad0586 0x1eb417b892d036a 0xbcc17a83110caa)) (q (w 0x5c01d80c30972 0x273432a884e8187 0xbc6061801700ca 0x194178864f109d) (w 0x28c2178c0c3002e 0x29fc49841998332 0x1ea46ef81bb000a 0x30c03283b70f62)))) (q (q (q (w 0x66600b803b0332 0x1ea2179c3b70185 0x1eac3db84af134e 0x5c0cc81bb05e6) (w 0x66603282f10186 0x45c0808c930985 0xe74442801a85e3 0x16bc1288ca90d56)) (q (w 0x864151860b190a 0x160459282f103e2 0x152c00b8065027e 0xec44d83110186) (w 0x5e0cc85cf0c86 0x3342009c0190025 0x30e184835f0bd6 0x302a0ccc6031201))) (q (q (w 0x116c17141f1891a 0x1a543ee8263064a 0x106c625866f09c6 0x172c2c08563059a) (w 0x5c17284c30d4a 0x9463218065027e 0x90c02c85e30365 0x17741318a4300ba)) (q (w 0x172c2c08c4b0cde 0x4fc00b82e50986 0x6ce128864300ca 0x1fb4128cdfb0d29) (w 0x4fc00b82e503ce 0x86418b42cd80ca 0x19c4104860b0b56 0x27343ca81b3059a))))) (q (q (q (q (w 0x172c2c086a51ae2 0x5c17281e70986 0x6ce3218065027e 0x1a641b88331114d) (w 0x3c40d985f1163e 0x5c17281e70fda 0x19409f84c30d4a 0x16046158b1e8367)) (q (w 0x30643f642cd8b96 0x4fc00b82e503ce 0xca40d442f180ca 0x117409e87dd05c6) (w 0x2ee41c1800f001a 0xb3434585dd05e2 0x142428c8567009a 0x79c32184c30366))) (q (q (w 0x19409f801705ca 0x364448e400f8b02 0x2734026c9c90472 0x17cc34684170c16) (w 0x147c58f8bb91546 0x1fec592846f0a1a 0xb940f3800f0972 0x4f6032813f002e)) (q (w 0xb9420b860b0099 0x19b42f2404d802e 0x2cda0d4c581001a 0x287a0d9c4530cde) (w 0x6ce17181b31876 0x1c0400a860f04ca 0x1340d482030472 0x79c32189cd1ae2)))) (q (q (q (w 0x19409f801705ca 0x3682026c5cb0b02 0x183c5df82630552 0x8e622a82e08353) (w 0x2724104821b0792 0x7ec0d484170c16 0x194c1db87ab0c4e 0x16043ca8643009a)) (q (w 0x12e43fd8b250b96 0x5c17281e7001e 0x13609e8065027e 0x1fec592841709d1) (w 0x5c17281e70972 0x4f60078065027e 0x5c17281e70a4d 0x183a0d4c065027e))) (q (q (w 0x36cc3b242a984ca 0x4f40d482a90162 0x1fec592804d11ae 0x16042e5800f0972) (w 0xb940f386430f2a 0x3e032813f002e 0x126424a88ef0035 0x1444292801c809b)) (q (w 0xabc704804c827b 0x2f345df85e304c6 0x189c4ce80b10412 0x442e585810c86) (w 0x7c400e404d801e 0x17c42538bd68163 0xb94321804d0162 0x160400784af002e))))))) (q (q (q (q (q (q (w 0x190c1f8404d8b96 0x2c613285cb0b02 0x98c24a813d09d9 0x16043218457065e) (w 0x3c02686710b96 0xda422c82e08353 0x17c41418b1f03f6 0x2c44ce81a9003a)) (q (w 0x136008800f009a 0x4fc25989b909d1 0x13400b84af00ca 0x1365c5800f801e) (w 0x2c6286851f0039 0x1d2406cc0d91971 0x2c44ce866d0e76 0x172c4f38a0b062e))) (q (q (w 0x1a942d384510b02 0xb94032813f009a 0x6a60078011002e 0x24bc13280150365) (w 0x6ce2c082630c1e 0x82410d82390e79 0x190c0d9860b1b2e 0x4fc00b82e503ce)) (q (w 0x172c2c0801100ca 0x1cea0d9c66d0c4e 0x2674058801b01b2 0x19b40d984511416) (w 0x172c4f38b25062e 0x19409f81a90b02 0x3c008801705ca 0x1a8c294889c8163)))) (q (q (q (w 0x98c5df80b91c12 0x79c3f680110c86 0x5c17283170b02 0x17ec032813f13ce) (w 0x172c38b87ef164a 0x63a06cc0b1001e 0x2c9406c83970836 0x1fb42e587170fde)) (q (w 0x5c17281e70162 0x2c60078065027e 0xe5c51f88f31391 0x366007801705a6) (w 0x117c4ed8c190505 0x2e45df8e090036 0x2c459280d904c6 0x26742c085cb0c86))) (q (q (w 0x279c00b82e5062e 0x63e0078065027e 0x743ee80dd1681 0x63c58f85f10d0a) (w 0x2e4704801b08b2 0x267406c8263177e 0x172c59285810c86 0x5c1728b8b062e)) (q (w 0x19409f800f13ce 0x32941488d968173 0x237406ec593040a 0x20e441383330246) (w 0x1ffc0dd818f98c6 0x279c18b82230172 0xb4c32185810b96 0x3c09f82e503ce))))) (q (q (q (q (w 0x194058801701e2 0xe5c06c88de801f 0x241c60c828318fe 0x2c4172813f0b4e) (w 0x1a940078065002e 0x35c1b4400f809a 0x13623a8b3d09da 0x114425780bd0df1)) (q (w 0x3c25787288163 0x190c0c740b98a96 0x6ec00b80f105a6 0x20743fc83b700ca) (w 0x172c05c800f0b02 0x26741b440b99746 0xcb439d878b062e 0x25843f784af0162))) (q (q (w 0x1e5c19d88bb09de 0x16fc03282e5027e 0x2c62e58017001e 0x2f6336878b0035) (w 0xc5c0088541030d 0x5c17284b313ce 0x35e3318065027e 0xc5c06b85170179)) (q (w 0x2c42598ba713ce 0x2e42df85810b96 0x5c1728065027e 0x258440240b1801e) (w 0x1943f68017001e 0x38fc12140b98162 0x16042e582610e7a 0x2e428b84b90f16)))) (q (q (q (w 0x3c05888050c86 0x3c5d188048173 0x3e05880b90ff6 0x1940938857002d) (w 0xc4401d400f801e 0x19628b878a802f 0x2c622c81390949 0x16fa05cc6a50cad)) (q (w 0x1ebc2a5802f172e 0x4d43b740bd801e 0x36628b8c2081af 0x3520c3c5210e75) (w 0x14b462a418f96fe 0x6a621a894f0aaa 0x6ce0078e250f5d 0x5920f8c3811369))) (q (q (w 0x325211cc10b0962 0x14cc2aa426387aa 0x17f462d4265868e 0x48c02b803a8507) (w 0x24dc24d8a3114e6 0x1e9418d835b147a 0x6ec324813f0f62 0x1ea403387aa80af)) (q (w 0xb3655f80f88553 0x2b82170c11517dd 0x1c82178c7bb0a2e 0xea179c1310702) (w 0x45c01d42f5883e 0x1eba188c33b05ef 0xca60078325972e 0xdf423e432d8f6e)))))) (q (q (q (q (q (w 0x42401d432f8a42 0xd1e19d88d8868b 0x2bec1a4c1a315dd 0x1d543b78135096e) (w 0x1e1c0da81bd0376 0x32521a5c645001e 0xea1b4c4db0a8e 0x13cc2ab42df85be)) (q (w 0x6bc19180be86f3 0x38ec0508baa817f 0x6b64cd81ad0362 0x186a08bc1170de1) (w 0x14aa1bfc60514d6 0x198c4c9833705aa 0x207404b87f285ab 0xeb626887f88737))) (q (q (w 0x1c4c05a813b127d 0xeb41988193032a 0x2e4c0ba8d8b0076 0x1a9c2bb843d0876) (w 0x150432487f90396 0x65419180c4816b 0x69c0d2801d012a 0x72c53685730a7a)) (q (w 0x123c57987f0834b 0x241c1d6c7ed034f 0x29b40d2843d1726 0x14740e5854b0f22) (w 0x152c17281a6834b 0x223c26241a78fda 0x69c01d834d0326 0x5d448388a10d4a)))) (q (q (q (w 0xd4a1dbc1cb0a3a 0x6840b980c5053e 0x147401d834d032a 0x46a1a9c0950396) (w 0x30414f848b0062 0xa7e0b881a1018a 0x2e4c1cc82ad0841 0x5fc04a801b0916)) (q (w 0x6840b8829f011e 0x352462c41a18f22 0xa7e04a8b93014e 0x654280832315a5) (w 0x1e4426281a1053e 0x15842b6851d0396 0xeb20d0c6a505ca 0xb942a581a1096a))) (q (q (w 0x2d7403e823e8343 0x72c3c881090916 0x426053834d0a3a 0x4ec3068e190841) (w 0x4242628ca10732 0xec1a98b93014e 0x1a942b685610342 0x4ec0d881098396)) (q (w 0x2b1465085770142 0x14740e58541120e 0x15845aa84c48343 0x10f45bc429f8d4a) (w 0x3c3a084c48647 0x339400e87f1012a 0xc8c3f685290a86 0x15dc084829e86a7))))) (q (q (q (q (w 0x14740e5832306a6 0x686050803b0342 0x68461c856d076d 0x4045ae41a18076) (w 0xec1a681a1075b 0xd4c2bb41a18a3a 0x14740e5829f1142 0x15044d0429f8142)) (q (w 0xa7e05081cb053e 0x4242bb854106a5 0x14740e5829f076e 0x123c50887f0853f) (w 0x228c3f6811d0886 0xc8c0ba8907127e 0x152c050829f0abe 0xa7e0d082e50a3a))) (q (q (w 0x140401880a5017d 0x6c4f8808f05f6 0x19bc43386cd0fee 0x10ec2af83231756) (w 0x72c3c8843d0ada 0x69a05fc29f0a3a 0x720d3c1a1120e 0x29405385010dd2)) (q (w 0x242c00e42fb835e 0x294053848b0412 0x35240d84353811e 0x5cc0b8801b06a6) (w 0x1e440d3810905f6 0x72c28e8577053e 0x1fc205fc1a1017e 0x15043f6848f19ca)))) (q (q (q (w 0x68417280bf0a52 0x18c62140bf8a96 0x3944478d7d0eee 0xb941a68bbd075a) (w 0x25467287f1091e 0x1504191801d0fda 0x29b42a585290a7a 0x4260e5851d017e)) (q (w 0x178c2d98e010fe1 0x6bc3bb805d00b6 0x64c050888f127e 0x29b401d834d075a) (w 0x18ec31889070fda 0x15cc19181751146 0x4240e5851d017e 0x1fc44c881ac80b7))) (q (q (w 0x16c172848f034a 0x241c45187ed0886 0x4242b9832302ea 0x72c2a5851d017e) (w 0x184467e8d5e80b7 0x1a0433e870f063a 0x1c74645871f0e4a 0x170c202853518ba)) (q (w 0x17633186050bfa 0x220c27f843503f9 0x36c21783b2817f 0x2fc12b805c81b7) (w 0x14d429884050c0a 0x4263318d8480bb 0x1ecc05f842f14a9 0x10142e481091202)))))))) (q (q (q (q (q (q (q (w 0x14d441540bf800a 0x145c60a40bf817e 0x68617282e28213 0xea0d2c3130075) (w 0xc0401d41a785fa 0x6be17f803a835b 0xea088c1110075 0xc1401d41fd8606)) (q (w 0x46e172811a84af 0xea089c1130075 0x43401d40fd81fa 0xa7e17c803a821b) (w 0xea171c30f0075 0xb7401d41f783ee 0xbe61a1803a85bb 0xea0fcc1f90075))) (q (q (w 0xb9418b42018402 0xbf6172831885f7 0xea101c2e50405 0x222c01d42ff869a) (w 0xc0e17289828603 0xea182c6e10075 0x27cc01d430f9052 0xc5e4db803a8627)) (q (w 0xea140c2810075 0x26c401d431991ca 0xc8e502803a863b 0xea1a1ca090075) (w 0x28d401d434d9496 0xeb651c803a86a7 0xea1dbca910075 0x266401d43e594e2)))) (q (q (q (w 0x104653a803a87e3 0xea20acb230075 0x2d6c01d441796ea 0x107e601803a8837) (w 0xea22dcb330075 0x304c01d445d8b62 0x11b661c803a88d7 0xea237cb0f0075)) (q (w 0xb946a6447995be 0x125e6b0803a891b 0xea24dcb270075 0x210401d449d93d2) (w 0x1296518803a893f 0xea253c2e517ad 0x221401d44c197fa 0x79e17281e689bf))) (q (q (w 0x372a247c2e5091d 0xae401d44e385ca 0xa2e145803a8573 0xea274c94d0075) (w 0x40401d40a38146 0x141e553803a8203 0xea146c2e50519 0x2ef401d41ff83fe)) (q (w 0x106020803a8a13 0xea0a9c1530075 0x328401d450d97f6 0xffe1ff803a8a33) (w 0x5421e1c3c30075 0xb94114415185ca 0x77e0ef803a8453 0xea082c1050075))))) (q (q (q (q (w 0xb941a8451f8e26 0x26604c803a85cb 0xea1a8c73f0075 0x292401d425584aa) (w 0xee08b803a8a4f 0x942338629121d 0x3c3f84117804e 0x101c432452b8fee)) (q (w 0x198c34f882b0a6f 0x170c3248b7c8a7b 0x8cc4f183b08a87 0x143c290801c8a93) (w 0x158629488a88abf 0x47c34f84091a75 0x32c446e8c5b0426 0x14542fe82d30fa2))) (q (q (w 0x1c12204cb97100a 0x135429c87310422 0x1a7c54b88a90afa 0x1ffc40188dd15fe) (w 0x9422b1c5fd05a6 0x1fb428e88470cc2 0x1fec5cb88050812 0x23742ca878084a3)) (q (w 0x942204c5b90ac6 0x20143fd84090d4a 0xdd450a4251972e 0x2a5c56e888300de) (w 0x14cc16985b9147a 0xafc2fe86a30a5a 0x16e40dd8d7718f6 0xbc3fe406f8bfa)))) (q (q (q (w 0xbe40fe44098a56 0x114454042f985ba 0xd0c2c64563895a 0x15ae25d87d68ad3) (w 0x1aea2bec3350dad 0x2f8a2cacb771696 0x198c03c80db00ba 0x1f3468187a91446)) (q (w 0x170c70087f10fe6 0xb8c12b405d8fda 0x350468645a3821a 0x29c21d81f7010a) (w 0x21dc02f87370a3e 0xd4c115875d016a 0x1dc6c587ef038a 0x88c02e86770fe6))) (q (q (w 0x2dda05ac5c30fe2 0x169430a83350476 0x1ea42e48d090586 0x1f343f9805d0c8e) (w 0x23e451e8a230bf6 0x2d63f880b50cc6 0x164c28fc9fb1445 0x49205ac0b50b4f)) (q (w 0x15040a84125805e 0x6b20a8c4b5001e 0x10344ef45b18c66 0x11a41ef815e8b97) (w 0xa840f543df88ca 0x3c65887fc83d7 0x173e54388828543 0x1eac007855d0ff9)))))) (q (q (q (q (q (w 0x20122eec8030bab 0x174432f86a5172e 0x1ff425f85dd062a 0x1ff22eec803001e) (w 0x179600785e3972e 0x7e424e46079006 0x1cf230ac803062a 0xe1408e84d9198e)) (q (w 0x1d7c3c0832710ae 0x16e446e8e03040a 0xc5430a800f0ffa 0x201440185dd0ff6) (w 0x17f400443278c0e 0x200a2eec43509b3 0xa8619387ab0542 0x181e3d582d1186d))) (q (q (w 0x8342dd8063128d 0xc9c00787fd0f56 0x181c18e46159006 0x18540b0811d10be) (w 0x70400787fd068a 0xa841938803034a 0xad4647861a8543 0xd1420b43278b8a)) (q (w 0x181e100885e882f 0x1cf40578cb30ebd 0x6bc0f2820105be 0xa842e4833104ae) (w 0x105c3d54615868a 0x11aa20bc3310c2a 0x9243af8205107a 0x117424082b1058e)))) (q (q (q (w 0x7e41a281ad05a2 0x92420b83568493 0xb1e006885e8493 0xf0c0d682d10921) (w 0xd62163c607058e 0xd14057445d882e 0x6b40f2869a88d7 0x18c1e982df0b92)) (q (w 0x6d412487ab02c2 0xf0a163c2a1058e 0xb1e22e82c708d6 0x105c1638bed0ebd) (w 0x203a124c2490f56 0x1072163c33b0a2e 0x114c00943c38a2a 0x26ec244401388aa))) (q (q (w 0xe4629785ff0722 0x1a7a1cfc125073d 0xe7c331812702fa 0x218417e811082fb) (w 0x4d417880511912 0x12b432481c90a82 0x105e2118b6c85e3 0x11d402683710ae1)) (q (w 0xb82026c4510c5a 0x10f400e804d16ca 0x52c0da8d150846 0x12b422887870292) (w 0x1362a080e5151e 0x2cac1d484170ea9 0x128c1c2847506e2 0x11442a0804d023a))))) (q (q (q (q (w 0x1dbc2e18a8f095a 0x1144547847705e2 0x12b45a4404d895a 0x18243aa414b88a2) (w 0x12b4178876f0d6e 0x52c072804d0a7e 0x145c0e28c14809b 0x1343d580970c92)) (q (w 0xf8c00984768297 0x2a3c085801388fa 0x74353809a85c3 0x1adc3aa843d0396) (w 0xb843b7801301ca 0x52c54780970c92 0xbda009c04d0f56 0xe7c0728311130a))) (q (q (w 0x15ea170c04d0f56 0x1d540e882f18d4e 0xb8423e83711656 0x52c54780970c92) (w 0x4c02687ab0b86 0x1dbc0e782f085c3 0x2a3c04b864905c2 0x4c02687ab0296)) (q (w 0xa4465289328027 0x5cc39082090086 0x21441f28037050a 0xc4419d81970326) (w 0x1e1c3d88331066a 0x5f447c84d10ede 0x71428b86490cc6 0x1eac25d876f073e)))) (q (q (q (w 0xe7a009c013009a 0x13600987ad148e 0x13cc13a8a9d0b9d 0x6ec6c6835d09f6) (w 0x198c19d88bb11e2 0x5f629683788297 0x52a170cc8f0d3d 0x4c3d687a50f62)) (q (w 0x42c228893c85e3 0x1eac178876f0962 0xbc633188c9009a 0x14a464483531515) (w 0x22ec19881fd0d42 0xbca188c6330cc6 0x1343d58317026e 0x22ac0e0831085e7))) (q (q (w 0xc5c39c8c9505e6 0x4442588b8719c2 0xbc402687ab08a2 0xc462908ad085e7) (w 0xd6410482910af9 0x65c1df8173050a 0x5f427784fb0326 0x220c5358cea86f3)) (q (w 0x24842ad8c5707b6 0x198c54e817d06f2 0x6ec3d287870f62 0x4c3d6864907ca) (w 0xbc417b82f30ede 0x6ec5b38c9507f2 0x4c3d682f30ede 0x14841be83b682fb))))))) (q (q (q (q (q (q (w 0x1343d582f102fa 0xdc42e186dc82fb 0x1eac00987ad076e 0x13bc4bf4379809a) (w 0x5f40e1875506f2 0xbcc3b781bb05e2 0x196a0bec0130f5a 0xeac2da8b05070a)) (q (w 0x1d5434486dd086e 0x4c3d6804d0f56 0x1c8409d84dc86f3 0x18d41bc81c3059a) (w 0x5d458681b906e2 0x5f41e5850f0a8a 0x1dbc02687ab06a6 0x5f617882f705e6))) (q (q (w 0x1dbc00980570f59 0x1eac0be87b71776 0x2ad45404013809a 0x12bc22885450a8e) (w 0x352026c0130f6a 0x1ed43c3804d0a46 0xcb43da404d8026 0x136026801300af)) (q (w 0x5f600983290f69 0x72c46588970ea9 0x22c35285150aea 0x12e400787af02fa) (w 0x1ed20bec0130f6a 0x1343d580130366 0x36e20bec17d0f5a 0x14a400987b5001e)))) (q (q (q (w 0x4e02687ab02fa 0xafc17482790c31 0xccc36f404d8672 0xafc13d861882fb) (w 0x6e607886b68367 0x1ea410f80bd0f69 0x3bc23340bd8026 0x12c3018c6d1936)) (q (w 0x1a8c4198a3d0cd2 0x21f435088d311a2 0x4c3d487a50f62 0x318a13dc8a90ede) (w 0x12c0f58ca5019a 0x2344183887d1506 0x22a43d287b105a6 0x17c46e28720859b))) (q (q (w 0x241c6ed88fb0916 0x1d5417f834506a6 0x16043c3854b1bae 0x28a4154864704f6) (w 0x1ebc00787b50026 0xbc641587b71152 0x1bd41cb82630e05 0x81410a8bb30b66)) (q (w 0x12c33485fb0c06 0x1a8435188d3023a 0x1eb425a88d110fa 0x1e943d882cd05e2) (w 0xaa4323827b0b02 0x3c3da80131452 0x1eda131c8a90f5e 0x262a13dc5fb1446))))) (q (q (q (q (w 0x179c2c483711452 0x9ec2d483851242 0x13e400786470b02 0x9ee00987a90f6e) (w 0x1d1413a85c318f5 0x162c01f838307aa 0x3202166c5e70b12 0x14b416682f1886a)) (q (w 0x1ed400987a50cee 0x14cc13d8581001e 0x1322179c5fb04c6 0xfc545889d0512) (w 0x14a43c385890b16 0xbcc13185810486 0x4c00786470a96 0x17c41678c9486f3))) (q (q (w 0xe5c1028379059f 0x9ec17985a90b56 0xb3a13dc6470b02 0x14da167c6470b02) (w 0x1edc2cb8a2319e6 0x98c3d287b1059e 0x1ea451485e708fe 0xb3e102800f0026)) (q (w 0xb3a179c4270c2d 0xe5c1c285ab04f6 0xb3e32385810b52 0xebc21c80631b61) (w 0xa741538a290752 0x16ac121800f123a 0xfc0c185a9070a 0x16242c583710072)))) (q (q (q (w 0x191c2c08013059e 0x60e3db8e3f007f 0x1cd42f3801f0c2d 0x1e943d880f11662) (w 0x129a14ec0130f52 0x108c12d86170bce 0x74c38d85730c1e 0x1dbc25a8b5f0eaa)) (q (w 0x98c2948a29053a 0x1eb4007858108fe 0x74e01f85fb04f6 0x4746468bb30571) (w 0x9f412e839d18b6 0x191c2c08787096a 0x28a40d9425d8bf6 0x188c091830701ba))) (q (q (w 0x16043d8869f18b6 0x9743b7800f152e 0x1eb432382630a52 0x74c01f85fb04f6) (w 0x18441d8403f8306 0x23e46528a77008e 0xae444e404783c6 0x126402387b7119e)) (q (w 0x8142d98385072e 0x17ec20382d105b2 0x212c184830d1b0a 0x1ec408e8c5b10ae) (w 0x98c29487a50f0e 0x16d432385810b26 0x11e00987a9007e 0x60e09f831b09bd)))))) (q (q (q (q (q (w 0x1dbc25a82ff1bb5 0x323439085f10306 0xe741cb82b9192a 0xb4410288cf0b66) (w 0x215c184830d0bf6 0x98c294878718b6 0x11c00786470b02 0x1a642c283f08307)) (q (w 0x74e35682ff068a 0x2b3c5d983970571 0x1e1c0e984b50946 0x191c2c082630a52) (w 0x74e023803f001e 0xab412ec2a50b65 0xe7405081b11226 0x1eb43aa81cb0a32))) (q (q (w 0x74c3b780770456 0x164c13185290f62 0xfc2da86470b02 0x31343564047808e) (w 0x361469085e70cc2 0x7ac19882911baa 0x17bc6ea41d39a76 0xccc65283730e8e)) (q (w 0x261463184670de6 0xc06684491b26 0x2374169804b03a6 0x1ec43db8183008e) (w 0x16d42c987a50f0e 0x3c00987a9007e 0x6bc25a831a807f 0x3940e282d10aea)))) (q (q (q (w 0x111c59887ad0c56 0x1c144418723156e 0x101c19883350afa 0x134447c86a71b0a) (w 0x362c0f186631446 0x1e943d8803f0cee 0x1ea42c982630a52 0x2a01fc00f0026)) (q (w 0x1124691404781e2 0x8c059807a8307 0x1b0c2348a1501d2 0x1c1427b843106e6) (w 0x240413a8c550dfa 0x1ed412582f118f6 0x17f42dc87a50f62 0x4c3d484350f5e))) (q (q (w 0x2c4c45b8c948167 0x6ec3b784b7048e 0x30cc1ea89310696 0x1e943d8870715e2) (w 0xcb433b80130f52 0x3a415f8c7a81d3 0x2cc30b85fd0b72 0x10d43d785fd0b72)) (q (w 0x14a429685330167 0x185c13a86fc81d3 0x14e421787330c36 0x11fc3d287b110ca) (w 0x1a7a0e9c5fd0b72 0x1ebc2fe826309aa 0x3a40e981eb807e 0x3a601f87af04c6))))) (q (q (q (q (w 0x98c07480b714f9 0xfc3d785fd0b72 0x3a669587ae816f 0x17f42dc82b718f5) (w 0xdfc6288d3883a7 0x9ee0e987ae848f 0x2192123c5fd048d 0x91c1fe842f03d6)) (q (w 0x16e423f87a50f62 0x3a405b827b0f5e 0xea201fc263007e 0x1eaa05bc373085a) (w 0x4c3d4803f043e 0xfc009897d00ae 0xe5c2fe87ae807f 0x14743db8a2303c2))) (q (q (w 0xfc28d850b192a 0x11c202bc0bd0f56 0x159c29f813b015a 0x2a941f240bd8aca) (w 0x2f420a87210402 0x146c2858c9506a6 0x13bc28e87b70606 0x1dbc10f87ab007e)) (q (w 0x2f600987a90f6a 0x39420a804302b9 0x3a600987a90f62 0xf9410083530e41) (w 0x2f41cc81eb954a 0x1ed4074821f0f56 0xfe402b876f0606 0x1edc28d850b192a)))) (q (q (q (w 0x13bc00987a90a3a 0xc0c0f540bd807e 0x1ea401f84ef0ede 0x3a405e8b8f0026) (w 0x1ed410f87ab0a7e 0x146c2858c9507f2 0x13bc28e87b70606 0x1ea402b876f007e)) (q (w 0x14743db83290026 0xdcc2054057807e 0x11a401681ed088e 0x2f6078896908ca) (w 0x3a646e804b10ad 0x10942aa82b71a4d 0x7b437586b90dfe 0x1544689887b0b6a))) (q (q (w 0x356c31086650cce 0x7ae1a380f30676 0x356c0f5862317e1 0x1ea43d287b10676) (w 0x1eb401f84ef0026 0x2fe401f41eb80ae 0x1f4050824484c7 0x179c2c782010e42)) (q (w 0xd5430e8353026a 0x2a84154855b0a52 0x7341348a29086a 0xcb43da8daf0eaa) (w 0x19dc3d684ef0f52 0x1dbc0098057007e 0x91613181eb0b02 0x91401c83eb013d))))))))) (q (q (q (q (q (q (q (q (w 0x7341a282630662 0x13bc0f58daf0eaa 0x15c01f86770f5a 0x2cfc192876f0026) (w 0x4c3d480570f5a 0x74c54b80b2813f 0x1eac00787af0bfa 0x15542968529024a)) (q (w 0x14442928c9507f2 0xfc277809f0f6e 0x1eb400987a9086a 0x35c25540b380ae) (w 0x18bc31d80bd070a 0x31ec1668275016e 0x174c2fe8c810352 0x1eac3d287b10f5e))) (q (q (w 0x15542968529024a 0x10d401f84ef013e 0x15c3d687b51452 0x33b205ec0130f52) (w 0x250c224804901e6 0x21ec05b8469142a 0x16ca06bc43506e6 0x35c0d485fb124e)) (q (w 0x164c2c083970c8e 0x1e940598a29017a 0x1eac02b87ad09de 0xfe400987a9024a) (w 0xfc2888525192a 0x27ba059c09f0f6e 0x21fc489818515ea 0xda409a80a70362)))) (q (q (q (w 0x36bc0e0875506a6 0x2cc09287ab09de 0x4c3d480570f5a 0xfc2888525192a) (w 0x24c2009c09f0f6e 0x1dbc0dd803f09de 0x4e02b87ad0026 0xfe23483d70089)) (q (w 0x7f2022ca470249 0x10d45c64057922e 0x1e3c0078aac813f 0x142ca87048167) (w 0xb4c0668308817b 0x61602d875c81af 0x16e04b802f00b5 0x192402d8b7d0eb9))) (q (q (w 0xbe01785c9012e 0x7e427485a312d5 0xd5c198848f1752 0x16e04b854b0b9a) (w 0x4c02d8c410825 0xb8c129405b805e 0x7e424b803512d6 0x173424784e91752)) (q (w 0x16c1588af30826 0x4c2e180970a96 0x49c6f2402f805e 0x12840ab84aa80b7) (w 0x88c3248a0e82af 0x74e356846e8353 0x192a0f5c2f7185a 0x188418384670096))))) (q (q (q (q (w 0x91662d869f0c46 0x98e08f81230d5d 0x9a641d86eb0612 0x1c7c5ac826703b5) (w 0x31145a688bb078e 0x3cc222833b0cc6 0xcec4c28dc901d6 0x9d60fc801281d7)) (q (w 0x175400b81f904ad 0x3014239838284f7 0xc8c486858d0626 0x17440fc849f08f2) (w 0xbfc2ea801704f6 0xa84037877883f3 0x1f4400787fd0c92 0x7e412881f90ffe))) (q (q (w 0x19243fe82a10ef2 0x10e4385406f801e 0x946129801283f3 0x3f607e82df0359) (w 0x57e002826502bd 0x4a129c9fb18f5 0xcc00d4265980a 0x2052019cb0702d6)) (q (w 0x8d410685b5163a 0x1714033422d845a 0x9f62db806684f7 0x2bea040c0810025) (w 0x4c625b800f0262 0x4a14ec10b0ad5 0x93c00942a78ba2 0x2d3c2428c1a849f)))) (q (q (q (w 0xc9c3868953084e 0x7a40eb86af079a 0x112c22682d314a6 0x21541d742a9866e) (w 0x1c14038802b01b6 0xaa4440883f0d92 0x11342258a9b066e 0x294c2e480050c42)) (q (w 0x1c72154c2d30eea 0xe1c217862b0cca 0x8341d783b30e46 0xab603887c70056) (w 0x1f8c50886631869 0x26343828707055a 0x1724440883f16de 0x2ce2156c2d30eea))) (q (q (w 0xb36169898d03b6 0xb3e2a3854518fd 0x2c04181cce306b1 0xc962f48a608627) (w 0x3a4193c0291ad1 0x3c3fe432990ae 0x16e42e18814865b 0x13d427e853c868f)) (q (w 0x1d9c10f875c8697 0x6ec3b043698ebe 0x6f43bd43798ea2 0x34944904387836e) (w 0x6d4211857709de 0xe7e51286968733 0x2e00580e902b9 0xe6a1d5c75908ed)))))) (q (q (q (q (q (w 0x4fc0f3439b824a 0xede2a38b8e83cf 0xb3a1e3c4130811 0xe1c1bc42cf8a82) (w 0xe1e0e68b1a86f3 0x49211bce37046d 0x4407b43cb988a 0xf360e1867e81ef)) (q (w 0x492054c0a9047d 0x18140cc423f9b92 0xf5e3318d8c8333 0x75a0d1c1cd0345) (w 0x2b430641d783d2 0x45e077811687b7 0x197c18ac3150025 0xb2e165801287c7))) (q (q (w 0x4a0f9c1f30025 0xb2400943e58b9a 0x22604480128593 0x4a043c0870025) (w 0x1fc0094085810a 0x7de0fb801280ff 0x4a10bc2170025 0x86c00942198432)) (q (w 0x7d60fa80128437 0x4a0fdc1fb0025 0x5c00942e385c6 0x4e1268012802f) (w 0xc6a101c2230405 0x88c046424d8446 0xbee11182fa811b 0xc82111c22305f9)))) (q (q (q (w 0x67c1ac42fd8bae 0x9d42c6419f86b6 0x12dc18a865c8637 0x1743fc43218c8a) (w 0x11fc017841c80bb 0xb2c04280c887d7 0x3c40840918122 0x14cc61943fd9032)) (q (w 0x220a204c55b0ab2 0x13ec299854d06fe 0xc0f6437f8cc6 0x1af435c812d0dd6) (w 0xbb469e83330672 0x11c184821305d6 0x1672205c2d3060e 0x32dc410441588a2))) (q (q (w 0x171c2f881e504ea 0x16d42c085890b1a 0x256c25c85c306fa 0x270220bc4b90b86) (w 0x36b4212c76716e6 0x1e0c04a8424885b 0x205425d84170716 0x144c1be84151006)) (q (w 0xe2c21683f70972 0x200c25d8783102a 0x105c289837d082a 0xbca212c3c50972) (w 0xbdc0cb42f38bfe 0x7443418d0f0662 0x7e417987671916 0x1f9440c845f0a96))))) (q (q (q (q (w 0x10b61648ad285e7 0x2084179844b1b75 0x10942f385f107ea 0x12ec3c1841707aa) (w 0x105425c8803102a 0xb92179c51306fa 0x17d43c1884501ca 0x287c18d85f107ea)) (q (w 0x160440183c107ca 0xbcc1e28513082a 0xb961be84b90976 0x1e0c0f384931041) (w 0xcc417b82568783 0x8d41ae81e5084b 0x1e416183c1049a 0x1054401841705ca))) (q (q (w 0x12ec3c1851306fa 0xeba172c4b905e6 0x16bc388838506f6 0xdb4021821b0d7e) (w 0x39c23d863108aa 0x117c072814701da 0x1f943cf82d305da 0xc6c2c681e503f6)) (q (w 0x16041be83d507ca 0xb140f2822c828f 0x36b41f387670b1e 0x80a116c079078a) (w 0xfdc1428037806e 0x21ac14642858b1e 0x200c0f3822d050a 0xb940a381b50b02)))) (q (q (q (w 0xdf420a841705e6 0x12e425d87830a26 0x11ec126850c83cf 0x14c6be8dd8845b) (w 0x115410085850036 0xbdc23d822d0c62 0x51c0da85f107ea 0x105c25d878305ca)) (q (w 0x12e417981e70b02 0x1d9a029c51306fa 0xb940a380950fc2 0x12e425d8783082e) (w 0xbcc2c0858f03ca 0xdf4289805307ee 0x14c6d68dd880a7 0x12ec1e2878305ca))) (q (q (w 0xc404640538972 0x23610f805c8063 0x51e3c280970eed 0xe920f3c33912ed) (w 0x7ec009422d8266 0xb961538320858b 0x8f2176c381062d 0x8f61f2858103f6)) (q (w 0x61e167837d030d 0xbce4548a930f01 0xc72190c2991949 0xa9c1f1431d821a) (w 0x4340fb825686bb 0xdb613a81ac821b 0x114457c80551641 0xdb202ac645001e))))))) (q (q (q (q (q (q (w 0x35921b6c2e305be 0xdee0b281690102 0x31246b2808702d5 0xc540e0837b0266) (w 0x9446f4824e86f7 0x4cc62481fb074b 0xc540078155054e 0xfb46e8413386f6)) (q (w 0x684153858b0636 0x5600a825f0c7a 0x9fc0d38c0f130d 0x5418a82a704a2) (w 0x139400782210102 0x12f43f7812508fe 0x5612d813306f6 0x18c04489c10ec1))) (q (q (w 0x3c40385b90716 0x556153824e8267 0x5618a80150266 0x6a0d0c2a70cb1) (w 0xb7416f8209042e 0xc543cb8345035a 0x3ae0758124835b 0x4fc40487d5035a)) (q (w 0x541bd84bd0fde 0x4cc18a8154802b 0x32dc0924015802a 0xdec25e87ef04ea) (w 0x5600a813383ca 0x21c09982a70749 0xc540078015001a 0x326c07a8466801b)))) (q (q (q (w 0x8fc50882670252 0x8342e08df1088a 0x71c5b08760802b 0x30da07ac165036a) (w 0x44407a811d165a 0x69400a87ef097a 0x201c006813f1012 0x3c4bd4015801e)) (q (w 0x36006801501eb 0x203420e8b97101d 0x2f9a00ac47f001a 0x198c54183370cf2) (w 0x362c407413385a6 0x34406847f083a 0x16c4121801a82ab 0x8f4171827501fa))) (q (q (w 0x6b6088858107ca 0x6b42688335017d 0x1fbc0aa869f0bf6 0x203c00a88070cc6) (w 0x34406847f083a 0x13bc0e089f482ab 0xf5c33e82090662 0x1c1c14582fd0522)) (q (w 0x202c1df82d105b2 0x1a8447c83450a6a 0x160440487970faa 0x198c1e58015100e) (w 0x11141c980670b6a 0x203420e880f02aa 0x346a0d6c47f001a 0xb845f98b4d0266))))) (q (q (q (q (w 0x11141c981ad175e 0x198c40487d502aa 0x11fc20e880f002a 0x2202006c00d101a) (w 0xab200ac02d0056 0xcdc36f402b8552 0x4ce19a86e2805b 0xa3a0aac3970b51)) (q (w 0x6b60fa80930596 0x7d62f981f50b15 0x88604080870035 0x90e17182750939) (w 0x1fea12fc6bb1129 0x176c1df4267801a 0xb4c56d840a84ff 0xb861398d5c855b))) (q (q (w 0x94223809f0765 0x54440846908ce 0x97a079c00501e6 0x7f212fc005147a) (w 0x40400d82d103ee 0xd4c08e813b0612 0x23c04280c083ef 0x37e61180de8183)) (q (w 0x205a15ec4cf0579 0xb8c124437b80ea 0x10f421d801c8493 0x9401188808727) (w 0x6b2011c015142a 0x18f402b40258be6 0x179c2c8858b06e2 0x265c1b8824080af)))) (q (q (q (w 0x15e1988056835b 0x227c14783e7087d 0x1dea120c0930192 0x10d46e0428f84ce) (w 0x8821d7c0050046 0x4be0b2816b025e 0x301c1f686c504ad 0xf9413a858b0b1a)) (q (w 0x9d44b643bf8b02 0xb740d343c18b02 0x24c16580c8878b 0xf941e040c98386) (w 0x1fc09d88a48783 0x2b421e5c39d0436 0x199c6ad43d7839a 0x79417c43e3866e))) (q (q (w 0x8141528209045e 0x346457b8cf287cf 0x6c2648b6487ef 0xc8e1918c06882b) (w 0x19ca20bc1010a0d 0x1fd45e5441d85ba 0xec42018008886f 0x8c2201c079084e)) (q (w 0x1f1c13181430dd6 0x1b43fa8c428287 0x8c6169877480db 0x2d0a131c329196d) (w 0x6ec1698adb01be 0x98e131898681bf 0x1fe03f80850035 0x37a042c2f703f9)))))) (q (q (q (q (q (w 0x6ec34e89850666 0xca612684a481bf 0x43c00d443d8c92 0x10fe65c8a84821f) (w 0x11442588111170d 0xcec5dd880e8897 0x1fe421886c088a7 0x24ec090892b120e)) (q (w 0x13dc360445d800a 0x24ac21a855b0242 0xbc41f086c088d7 0x484235847193f6) (w 0x10d4002892b0ab6 0x17ec1f285a888d7 0x4d42558c550c76 0x191c21a84f909ee))) (q (q (w 0x35ba239c4cd0a52 0xbc438c86050df6 0x34741f089430092 0x12621a83dd02ce) (w 0x12463786631015 0x4d416984ab0886 0x14a4266812108e6 0x191c1cb892b0ab6)) (q (w 0x1423f846b0b26 0x1df2024c43507f2 0x59e21a80050bbe 0xdc41f281fb1a5d) (w 0x164c1cb889d1286 0x13dc55c871502ce 0x156c29484cd09f2 0x1ddc3bf84c91256)))) (q (q (q (w 0x11fc32484350092 0x441fc80050a96 0x2252024c45d003a 0x7b416b41678e3a) (w 0x1bcc08b82e10c82 0x10240a789851572 0x2d8c21a80f10862 0x1a416a41179256)) (q (w 0x264c316837f1582 0x5d43fc84ed0cc6 0x2d8c21a8457120e 0x24ac266852909de) (w 0x11c20bac1171262 0x45c495893116c6 0x1a41d78952822f 0x4740a4814d01ce))) (q (q (w 0x45c2c983970946 0x24ac2948175003a 0x152c324813f0992 0x1b02024c0490242) (w 0x1241ea892b0242 0x3346c94049800a 0x4b2066c96300d3 0x52a001c0cd0006)) (q (w 0x1a6208bc7cd0fe6 0x4b6198835511d6 0xab46478cdf1309 0x237402586a3008e) (w 0x2a0c16983090eae 0x52623f8a6f0a9e 0x29bc0a4894f0015 0x1a8a005c04908fe))))) (q (q (q (q (w 0x543594149991e 0xaac02386d308d2 0xe3c169800501d2 0x1240dd800a802b) (w 0x1260f38ca48017 0x77442380d1075d 0x2374025866b0666 0x1a2068c2d30612)) (q (w 0x1c1435c86bb0dd6 0x8c0f38c5101a2 0xc2446e804b086a 0x12e16987cd0fe6) (w 0x85406986fb1869 0x19ac54b85fd075e 0x12a034cc5105a6 0x30ca005c5c30016))) (q (q (w 0x12e299854f0626 0xe433d8037073d 0xde34b81970c6a 0xd6c1b185530761) (w 0x355c113822519c6 0x390446e804b0eae 0x13dc002847f0242 0x52069c00b09d6)) (q (w 0x2c06984eb08fe 0x355c0748e3281a7 0x536537814b9c82 0x5d630282b512b1) (w 0x13dc2788ddf02cd 0xd5c3028ce283db 0x377c619827f0d46 0x7ee2a784f709e2)))) (q (q (q (w 0x5f41ac819d0d45 0x6760e08d9a82fb 0xc54112c1310442 0x153c54181fa844f) (w 0x48400281ed03f7 0x9fe5d88c3283db 0x6ec27b84f102cd 0x13c4360817c82cf)) (q (w 0x14cc0be42d589ee 0x3c427b84f102ce 0x2240ce41678376 0x18e434b417d862a) (w 0x377c1818c32833b 0x348216bc7e51032 0xc0e00882f18d5a 0x1d9c3c180890d61))) (q (q (w 0x6ec1cb82a3055e 0x16bc2d581b5037a 0xc0c148821905ae 0x13bc1a385810c8e) (w 0xabe0f685b50a96 0x20440b382e50ef9 0xabc002800f0b72 0x14cc143416783da)) (q (w 0x238c3b341ed98de 0x140c3968894850f 0x20542fe872b055f 0xb5e21a81bb1032) (w 0xe5c255823d14d1 0xf545268907003a 0x1f9440c867703da 0x2eec3c181bb08a2)))))))) (q (q (q (q (q (q (w 0xb5c32381670fee 0x1fdc5dd87830cee 0x14b42ac41ed82ce 0x1e0c0dd843503da) (w 0x7b60b387f71776 0x10fc0bb84951145 0xe74081801b08ee 0x191c10c85af072e)) (q (w 0xd1c11e85810606 0x1fdc22881ed0b6a 0x5de0b3854b09de 0x1cac157852d1bb9) (w 0x5f20f6c4350fe6 0x6ec3ae877718d2 0x7b20bec47f037a 0x3c4fd852b0cee))) (q (q (w 0x5f60b3817702fa 0x1cec06a89071329 0x13bc0bb817d0022 0x7b62dc852a82fb) (w 0x230c157c5b90ef9 0x7b406a85291776 0x59c0bb800f02fa 0x11da0b3c01109de)) (q (w 0x11fc3c18c650216 0x13bc49c817788a2 0x59c41084f90fee 0x7b61f2858a82fb) (w 0x63e008818f0e75 0xfbc3c284b70449 0x45e27c8116844b 0x45c3bb8c69044d)))) (q (q (q (w 0x5f4277847f031e 0xf5400e411789f2 0x28b463785470a8a 0x13bc22f80d50f26) (w 0x3c40b881d0fd2 0x1e4c13f42278022 0x1fa40dd82270ff2 0x8940078817103a)) (q (w 0x45e0b3817d022e 0x45a0b3c10b0ef9 0x6ec496417d91ce 0x70c0418310844b) (w 0x29341128331050e 0x20e08b85290376 0x40c21a8a071509 0x191c0418ba50b8e))) (q (q (w 0x114408b84ef102a 0x31bc1ee8d288107 0x230c296854d0a66 0x1f9440c81170b82) (w 0x20e041845f02fa 0x45c04184eb0fed 0x20845dd87f68107 0x896041878302fa)) (q (w 0x5c405783870035 0x73404a81910446 0x182c12e4191826a 0x29343c78965072e) (w 0x4d424580a50322 0x442c08647120e 0x1f9440c804a8323 0x229410e82f08097))))) (q (q (q (q (w 0x644635839d00fa 0x12c49581bd0ece 0x45c2a584ef026a 0x20c3c1817d1042) (w 0x32c440a8011044a 0x4d41a4404b822e 0x12dc0988763039a 0x3c4230877d1c3a)) (q (w 0x3c2e3864501ca 0x7ec16a407d8022 0x13bc0c7852b00fa 0x3c3ec8811022e) (w 0x32c408b404b8096 0x16ec2ee404b8096 0x1d603a880680fb 0x1d7421c89fb0011))) (q (q (w 0x16ec25986a5192e 0x3c03a818f0fde 0x12cc15380b88107 0x20c322818f0fde) (w 0x14aa041c04b09de 0x20c2df818f0b4e 0x1d2041c04b09de 0xbca08bc00f1962)) (q (w 0x63e2dc817d9a92 0x6a012c34f0049 0x31c047840d114a 0x5c403f89ef0d62) (w 0xb240e181ab0362 0xb1400d4191814a 0x64409c813b00fe 0x46a09cc2a70592)))) (q (q (q (w 0x654053808f1292 0x8242f88173003a 0x4e42808d7911d2 0x237410289070386) (w 0x6e43b080250ac2 0x13bc08b877b08be 0x96008800f00ea 0x20c012811705c9)) (q (w 0x1a946d140258096 0x9601281178966 0x942df89610ef5 0xb9209cc04b0106) (w 0x3d6025813901ea 0x12c01288e70b7d 0x2e5c4b0877c8273 0x41c00d4191801e))) (q (q (w 0x8840b4816b026e 0x6440e783150262 0x16fc07a84b30272 0x960258083004a) (w 0x32bc44886d10035 0x20343fb84ad08a2 0x2052041c04b004a 0x20c07ac34702fa)) (q (w 0x12c40687f7095a 0x4646fc4083804a 0x12b43c184ef0d4e 0xcec025880d0fee) (w 0x20e01280831042 0x5cc1528b810b65 0xe7462c81b11226 0x7142a0813b0142)))))) (q (q (q (w 0x5c408d41198c8e 0xa1401b8195007a 0x33ea01bc5f1012a 0x38642458a690062) (w 0xe5c05384210c16 0x36b408c8037003a 0x26145e883310ece 0x241c65888150b02)) (q (w 0x3c422f8541038a 0x20c018c0110f06 0x94277804b101a 0x29a465a801a806f) (w 0x29c1ed803d8182 0x24410440c183a2 0x6540b881730236 0x25421685010916))) (q (q (w 0x241c6d680c1003a 0x1504048c01103a2 0x1e0c22f81b90ece 0x203401b84ef0106) (w 0xf2060c0250096 0x82201ec1c50a82 0x5c40b9807f0192 0x140400e8095032a)) (q (w 0x36b401e80a5014e 0x4448381c50796 0x3260dc8766807b 0xdc060803d807a) (w 0x20c025880d09de 0x1e0a01bc0250f06 0xdc410808312c2 0x37804a)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,540416921131019244860352932539134466252806),(2,67),(3,4990007617582793082260203461935129),(4,60480119504937),(5,7933054781343073214504),(6,123155570753623),(7,2040039),(8,163),(9,8560081975006121230376),(10,414378450422767640),(11,136901613223976),(12,119860593524871),(13,9798992004),(14,14631420108),(15,32040076422541273759096898),(17,57181114638341),(18,1121514512769065013),(21,20771641868170937930670790495871205400),(22,68723436593172),(23,1139534415145148503),(24,42041865961419186626132530323769434153),(25,65288783404191010264350866),(27,968357490822193205),(28,14228693133),(29,66498779175495411220709428),(30,344406966077652815377062129030325575417881),(31,262471096758663081733174534164),(32,138548733771828),(34,6510272597),(35,47284704682005),(36,262474118076961819944580079622),(37,968339897092644917),(38,495453137172578349),(40,999917878961578119),(41,1013429227465842808),(42,9187451444438664134793),(43,70123748560647611488903220),(45,57181517570073),(46,9298122900026224705561),(47,15101305038),(50,123709555384467),(51,66527433515093),(52,2109610783328088434669898885685254),(54,3837314606890198704133),(55,139104932773974),(57,22541666271249),(58,139103656788064),(59,3911178174069274378265),(62,6913007657),(63,80274080735272),(64,84121834545192),(66,959370086669647924),(67,84121834528808),(68,84122371432488),(69,138555177050236),(70,9298122900026224730137),(72,23112760245796686799249844607163401893615711461416),(75,139102516093015),(76,9445854497300932665396),(77,9445746396066469290144),(78,32040039493021579400593414),(79,4575269962973801226306),(81,959348643239198744),(84,68009715093587312283549831),(87,828746454008995975),(88,1108007568621101203),(89,981897982155620454),(90,954831848600141849),(91,468427693265363014),(92,9335174032859749687512),(93,544994935452311589),(94,2150192927046443903068561670815748),(95,4612231001816693162025),(97,4612163450568175697924),(100,9150233644882681307161),(102,8052839589581887424102767588851716),(104,468427691520335912),(105,64987584768766307017072693),(106,9187478468785342161058),(107,3556941843),(108,9445746394417000472736),(109,563017030610558984),(110,40878466961410816648955313014438158342),(111,32040334685952308592975892),(112,117661972979867),(116,434183),(117,3911101603527679975448),(121,4575269969020779405317),(122,9150621007235918004277),(123,8523395679932774555780),(124,990910129816895621),(126,828752501658509364),(128,10000318516),(129,14295408774),(130,959370085729984564),(132,76171477234210875654135968),(134,6936804518167793008680),(135,959350843269857414),(136,117108257234996),(137,10000310324),(139,139104932864215),(144,7181500513),(146,8322211925),(150,77380587498686662209675297),(151,7969822190145161560104),(152,136903627317395),(153,2535563672761257684329552112975888),(158,16980353230),(160,32987026743317),(161,257511477366028790703314886677),(163,5608368711287790272536),(164,6308667439),(165,3911007010341641142276),(166,297266715216199684),(168,69823768085940995202687029),(169,1139528917520515124),(170,74357719601440902302326991),(171,74357129229057803179991193),(173,137454054760658),(174,3911124121526621863942),(175,2535563673064633017532307837911064),(179,1035945022283628568),(182,6107619350),(183,216060074876946),(186,6509944873),(187,9150575970689754267672),(188,8191327264452173946921),(189,74357239914028594649202823),(190,972895723992178741),(193,67076786659347),(194,1139534415010627600),(195,1121518917191901280),(198,2150158270770637147322208630128644),(199,118761685049397),(204,4612185977915450081338),(205,8228184702363708260488),(206,1139540462862303411),(207,477417846532677654),(208,1153058410314793000),(209,534853873785703163543575216273),(210,136901614051380),(211,846777896962129972),(212,66525822525457),(214,8560027909265772159036),(215,846777896961998900),(217,7382827053),(233,1139547060200710196),(234,262463237744585285533027155974),(235,262469584605138265085242023954),(236,972878684850651272),(237,26643054691),(238,4027015194),(239,70125704383946569150660660),(240,123709488152729),(241,8389304397),(243,434221),(245,1139547059596730420),(246,1062976520820391976),(247,262468980880201815603684622340),(248,972895731307413637),(249,95118829854760),(250,1139538264241578024),(251,968377284111532072),(252,7248609297),(254,846774597487591476),(255,1013430326977044532),(256,11074052148),(257,774709854475821097),(260,102266259734690),(266,10847144907794660253702),(267,96218475716648),(268,127005338427432),(269,127004801294376),(271,8120885333),(272,84122438541352),(273,136351857418281),(276,614083547383455043128749334581),(277,204817),(278,10268893316),(280,68723033874473),(283,1013431426019287174),(284,7933059319581545537686),(285,468412297619251205),(286,127007888285736),(287,5839167567),(288,554653963607405377578008191112),(289,139098488995880),(290,4058666539571313049604),(291,57181517512751),(292,963854438668599336),(293,60480119693319),(294,136351858229289),(295,8560118003803140194344),(296,8560118009300698333224),(297,8486457094208511180848),(298,8744716073670656098356),(299,846777896022474804),(300,1806001728584532012),(303,3910948452000539394052),(304,120960776315013),(305,68725114314776),(306,1121531561642491944),(307,123159664861280),(308,25692108875746870349209604),(309,56630687637529),(310,118209446576275),(312,5839044630),(314,11073388584),(317,66526292647977),(318,66527366406229),(320,9445872477611964604468),(321,843798),(324,122060555886739),(325,8560307161585163599924),(326,9298226487218318508085),(327,123159664394264),(330,57181517258799),(331,3355828239),(333,60476293955598),(334,1013427026496077977),(335,103916265185332),(336,117658012811350),(339,16712015912),(340,2535600813985710196624432579289112),(341,1252047978764632082),(342,32040334636423158052487192),(343,126454038601752),(345,50583239294995),(348,9335070434673411792948),(349,468418346275250181),(350,53882311630898),(352,986405429000274068),(355,9298154425771694202933),(356,97318524297256),(357,97318390079528),(358,309517050119069974493498032172),(359,122609976574048),(366,12550823988),(367,12013690932),(368,57179973853229),(369,101715093651496),(370,136903627317288),(374,968391028141760564),(375,123709353918617),(377,972895727079194727),(378,123709488275508),(379,14295408692),(380,102815344263220),(381,101715026550825),(382,309521886080638888735626706988),(383,16980090932),(384,1153060609606778932),(386,103915527094324),(389,8302034751048126169233),(391,9187586561774139416628),(392,7859236316688711581841),(394,136901614051368),(395,968391031027605556),(396,1139514621251829812),(397,1044959371517657128),(398,828760198239789108),(399,563017030610559009),(400,274854729018971232707811794950),(401,70125519803913641005326388),(402,563007134938824781),(403,3099219650765100589062),(404,9335169511112810332201),(405,8523368657784918974599),(406,136903559790678),(407,118761551667348),(416,37480611392548597437677612),(417,1022418281489924148),(418,10268876852),(419,16644882537),(421,37782843005097485424828482),(422,1139529467276443700),(424,7969822186296535294004),(425,14429610036),(430,1153058408301273128),(431,477405752508727300),(432,37480611550193828399530053),(434,32039670540121858879045636),(435,9076798001593970188423),(436,1117010369560313872),(437,304565289740626086699383488578),(438,689132116713570344),(439,68726456705072),(444,123155504037921),(445,126458937704550),(447,20771337627078145718971933914634338348),(449,116561924366468),(451,828746454143213701),(455,50583239565331),(456,468430992605634639),(457,123709689569425),(458,6612323053149397517788560641556486),(460,9445746397709628743713),(461,68177841971287),(464,126457864577158),(466,70126183868674899044253736),(469,8117540287063796449333),(470,6936714390643197288469),(471,257522359358666333295726444550),(474,1567320846489067599),(475,118761685901447),(476,1130525566757953671),(477,262469584900286167515547189252),(478,4026736657),(479,9298199461224117600296),(480,8522958762590473715752),(481,9335047914476721348704),(482,846779546632224820),(483,1139537163924963430),(484,932334193106534532),(485,1040449721154461736),(486,990909028627521670),(487,12949997181997993336838),(488,14647097636781151133702),(489,7895895594564756512854),(491,8117490733720175542417),(492,138552828133500),(495,2211045117894827650794531774988308),(497,563003285439995957),(498,15638257704),(499,3874366136149613602369063178600489),(500,57181517266991),(501,139096341872727),(504,77380587498732847335899188),(506,16913375373),(507,1017903684128563285),(509,1035945576267456614),(510,8053940326),(511,138546787024920),(513,57179906580505),(514,712783),(517,262474421341578510766377861144),(520,1139542110049198132),(521,1139537163924217958),(522,41211057896759131286836115241543286916),(523,103366442139700),(524,15436669071),(525,8302025742199402209332),(526,9076816018191838306356),(527,1153058408234164276),(530,959367886706024500),(532,15053020599039849799746),(534,7674633752568625463336),(539,3837337145229770563589),(542,9335011851588667342889),(549,968391031631585332),(551,14757823148216879308818),(553,67707778957721768603131957),(557,990910129816936500),(566,140754468692020),(567,140754468642868),(572,1112492474402897972),(581,9335043388883439091857),(582,8264825944947502260245),(583,1139537705760907317),(589,9113736524086650372148),(590,1139511871801598004),(593,999917878962077846),(594,139102516609076),(596,1153060609405583580),(608,1139538264241578036),(616,1024060),(620,57181517512745),(624,6980165673),(625,9334737104521325355032),(627,46733204037657),(639,20771337607268989064325592602590527534),(640,139100905914530),(642,76473782453511248071335969),(644,9335065899184054960180),(655,126458065297492),(659,990910679573217332),(661,116556286443604),(670,37782843005095836157313090),(673,8120508433),(676,4990062091780815244786372289306632),(686,843817),(687,14832804046),(689,8302025744948517314766),(692,8560172056894273388596),(702,1842040974185308206),(703,2150192938532973381531943561609264),(720,1548413),(722,26391030841369),(726,6980165670),(728,1112490274037334068),(735,138555176222816),(741,77379554463065167384600736),(750,57181517652009),(752,1819512526996881452),(753,126458199515222),(754,136903559979094),(758,990887036851585172),(763,9445872489157440684194),(764,138554371571884),(775,16040706222),(800,1787965337627672585),(805,1918569482702643314692),(828,712723),(840,972895730905170073),(846,29139205824517),(852,1153060608063275196),(856,67707446749699107198189704),(860,1751958533056086060),(861,1823994134176776196),(862,3318039),(866,138554371571901),(867,3350793),(868,3099161102320341663748),(874,3252503),(876,1153060608666992819),(882,9076838533990616522902),(883,3318049),(887,3252517),(891,3252519),(895,14352044320389790793794),(898,1819512527466643500),(899,1842030525603495980),(900,138003206561942),(910,14942340130748496445506),(913,27381252195),(915,999896434793955470),(920,3318111),(924,120411020501140),(925,1121517267924459716),(930,37480722203628425615786028),(932,1008886589873487968),(933,6510051345),(934,4563738641),(935,1135034664614461636),(937,65592084914381524554621062),(941,65289853454939626171441202),(953,954842292349993001),(960,6980165702),(965,120960776315027),(966,1121520016569286852),(967,1117012568181407864),(974,32039855025580842439712786),(985,8121049129),(1007,6509895697),(1009,1787976885251268612),(1011,1116972980930379896),(1018,468400752277233669),(1024,7305658334849832984711),(1029,302088200514816231442559287346),(1033,29140078370836),(1037,2619671858843062804484),(1039,37480537763218633274179632),(1042,1139548160517644476),(1045,1024094),(1050,138004213055654),(1059,999527),(1060,77380403053827703516528760),(1064,990909028627644563),(1065,1130524467246309524),(1067,434198),(1072,8302007711854148894856),(1074,262472306053458114634320543810),(1078,1013427024415604872),(1082,8523395679932775022742),(1084,855768601864618126),(1086,770095),(1088,3557064724),(1089,262470492037476332793191841836),(1096,139102718173331),(1100,9297843613625530097688),(1102,8523395679932774629508),(1106,7305658333200229924999),(1108,843870),(1109,9076770979996205965462),(1114,335904),(1117,8389361724),(1119,6510313497),(1122,414377898989232148),(1129,770086),(1130,56631359103017),(1133,972878684850667668),(1134,434214),(1136,15089819494548301324294),(1139,8389042217),(1147,4026966052),(1148,8389607469),(1149,990895282383364229),(1151,53332153114649),(1155,16980336855),(1156,1121518367436087446),(1158,1139538264241840292),(1161,999894785526513806),(1162,5839044633),(1168,8389492828),(1169,6510329948),(1170,1007654),(1172,1466535),(1179,6510051353),(1180,68725986730009),(1184,8302007728900203028615),(1186,6509895705),(1189,2751774745),(1195,68010194893611054185111712),(1196,60479649480745),(1205,1139528367697231896),(1212,990895284665188492),(1213,1035951066040410153),(1216,563000536660877337),(1218,4026966036),(1219,8389042196),(1221,57181114777668),(1222,1783483730447679532),(1233,999887088274006158),(1234,2147688455),(1235,68725986992160),(1239,8523368657784918950023),(1247,1139547610023633084),(1250,8188125278),(1251,1139547610023633080),(1256,69823546729544850930417811),(1258,544996034964144169),(1265,9076870067985173766183),(1266,7969822190145161576581),(1270,57179168186376),(1271,7047444454062500708488),(1275,1139547610023633044),(1276,262463237744553761984097738756),(1280,8389451870),(1290,57181114761224),(1292,8781650092566125265041),(1293,9335065929974743187604),(1294,8117540287059971874949),(1297,1024110),(1299,1013428677710028948),(1301,1787965337627713540),(1302,794715),(1309,1153060607928680610),(1310,204819),(1312,53332421550112),(1315,8389402711),(1322,59380607877161),(1323,1139547059529613432),(1324,6980165699),(1335,107),(1337,401455),(1339,2535568627545315939010346144448556),(1340,9076770979995400216723),(1345,770107),(1346,990910129817288852),(1355,901179),(1360,68725987065941),(1365,1139547059999326328),(1371,14942340134597927993410),(1372,14610298741271156064322),(1376,4990022472863264538348699038982152),(1386,14831853593),(1387,1639378441399410732),(1389,6912622639),(1390,17614360195764927892965315670062546948),(1393,9150566960191495512184),(1394,1153058408234418329),(1395,138004280434854),(1398,9335065929974743072916),(1399,4990042280206309504203040901742740),(1401,843863),(1406,972878684850626695),(1411,7969822190145161560199),(1412,7969961814928219381908),(1428,544961945942655001),(1432,52232909922324),(1439,68725986992153),(1440,1108005919353659542),(1443,5838905369),(1446,67076786634805),(1458,9076798002144061571207),(1461,9076798003793396162695),(1467,262463237744544753136515039236),(1471,122609976647877),(1473,1139534964834541732),(1482,1121518367436087431),(1483,1024103),(1485,84122639843412),(1490,9076838537839242788999),(1492,127558851682329),(1497,9076811514592278274198),(1498,1139529467276443801),(1499,8117490718327079862417),(1501,139102651064473),(1506,1153060607593439420),(1509,50583239294981),(1516,563017030610559046),(1517,4094124054),(1524,46732801286149),(1525,8486511133005321674777),(1536,2535563671855448907461402873413676),(1539,1044959372592316565),(1547,846779545021481100),(1551,1153060609606721724),(1552,9445746396616225054880),(1554,8302003220351229903001),(1555,1139547609352544409),(1556,140754468946125),(1558,1139534415213011092),(1567,4094124070),(1573,9335034403677772824780),(1574,1139548160517742780),(1576,57179973738535),(1577,1139534415213011140),(1581,901142),(1585,3557138452),(1587,127558851764311),(1588,1121515609998917656),(1589,1116976830227726456),(1590,252559716987521837668862312452),(1592,999917878962077875),(1593,1134986279256858705),(1596,1139547610023649464),(1597,60480119644208),(1599,1008926177124515936),(1603,1153060608667254963),(1604,67103352950413652806238343),(1607,7449518127),(1608,67077457903695),(1612,8744770122914773704864),(1614,1121479876609237016),(1615,8389492796),(1618,262474118076930293647676858374),(1622,2150173131189781296628164591108116),(1624,6912647209),(1628,119861063303365),(1629,56628405936150),(1630,468430989316923400),(1636,6308945939),(1641,123709488275664),(1642,6510272537),(1648,7969952822022145548340),(1649,1842030525804879918),(1650,6912983127),(1651,563003286044237904),(1653,6509953049),(1659,6912548886),(1660,468400752277356569),(1663,68725986992181),(1668,491561),(1680,1153060607593136290),(1685,843835),(1686,743151116342337561),(1689,68726725271643),(1694,1819512527668027438),(1697,1024045),(1698,60480119504941),(1699,6912983081),(1707,4026966057),(1711,11953958580309893677126),(1713,6494042131851214160008),(1717,418881500093194260),(1722,9298172442926566744188),(1724,76472675441738631538278548),(1730,999471),(1733,1024053),(1735,59380607615023),(1739,9076843046387410387110),(1748,1116976830361927800),(1749,1117016417478754424),(1750,9150598490336890331256),(1755,74357719601440902302130351),(1763,8191286718313780134033),(1767,1677901841),(1769,2515281263158676100723159224303636),(1770,7248609327),(1773,9335169523762027266236),(1775,794703),(1786,2535563671855448907461402672087084),(1792,6912925721),(1793,794641),(1795,309517049860838085356178350126),(1804,1076487318427402390),(1810,6913007703),(1821,1013431976446238865),(1824,3557154857),(1836,2150098842092227130141894210797572)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2590469 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x115c5d9862d02b5 0x31344c388208107 0xee40d580e50302 0x5441d084191912) (w 0x255c041801d1932 0x15040f081350ae6 0x30600881cf096a 0x9440684ef006e)) (q (w 0xb246b140258096 0x12e44c8776806f 0x191c5d2823d0035 0x191c5d2411988a2) (w 0x14ec29f85628237 0x5461bb82ba8273 0xa6a0b4c3890a71 0x26320b9c29718a2))) (q (q (w 0x22fa0c8c337067e 0x1e0c4068195804a 0x6e600882088363 0xc120e8c0110a01) (w 0x443a941fb8022 0x87600883188413 0x28ea112c0110791 0x442fb42278022)) (q (w 0x9fe0088d2084bb 0x122a142c0111af1 0x4444e42878022 0xa6e00889d0852f) (w 0x309206ac01101a9 0x440d142a58022 0xee008803a8347 0xf9a14ec0110539)))) (q (q (q (w 0x191c07a40118022 0x30b409c810316ca 0x14743fb8451095a 0x24406440f58362) (w 0x14743c18541007a 0xf607a845f0362 0xeaa048c9810fed 0x145c25684510676)) (q (w 0x2084048c0910362 0xf63c18025007a 0x6c428e803101e9 0x940484031807a) (w 0xc601888210f06 0x23c20688a50fcd 0x1c9c0b889ef018e 0x29c6e381ab1226))) (q (q (w 0xf609a81c10a8e 0xdc0e8897904b9 0xf4555878f012a 0x8143b389070112) (w 0x33fc46e8e031042 0xc425887f70382 0x205440685b902fa 0x20542dc85dd0d5a)) (q (w 0x11640d1403d901a 0x33fc410409195de 0x2bc1c387e6812b 0x58c1db8c6a814f) (w 0x12d406081351b56 0x882057c031039e 0x78405784191346 0xf40e781350a82))))) (q (q (q (q (w 0x12d44a0403d8062 0x2054658803c815f 0x183c35485b2807b 0x2b4055813d03a2) (w 0x31ac1ce821b00c2 0x6e2030c64702b2 0x2b601b81d1182e 0x74416581f30481)) (q (w 0xde0478037015a 0x23e09e8bb70f1d 0x23c1cb854702ad 0xdc3f3845902e2) (w 0x58470187670796 0x23e483880d0c8e 0xc40448e030ecd 0xf4030808e815b))) (q (q (w 0x2b401881c10d5a 0x12c43fb8095101a 0x1d9a030c80d0062 0x58c6358e030796) (w 0xc403081c1015a 0x26ba030c80d007a 0x39463584650886 0xc409a8060811f)) (q (w 0x5dc455855e80c3 0x1144323813f026a 0xdcc6ef8882812b 0x11942348333088e) (w 0x11a056c813118a 0x9472080ad08fe 0x1fdc40688190fca 0x592064c0310962)))) (q (q (q (w 0x2543fb8223011e 0xc401281c1026a 0x18603080c9007a 0x3040f083971b55) (w 0xc6030803d0062 0x12bc01288bf0eed 0x11fc156403d8062 0x22fc3bf800f0efa)) (q (w 0xf60188025007a 0xb4c51e84e715b9 0x1f5446e8c630422 0x1fbc3bd80f11012) (w 0x12cc0078807095e 0x1fbc3bd80f11796 0x9401e84b3095e 0x1f43be403d8062))) (q (q (w 0x201a030c00f117e 0x23e00784b309b2 0x25623286211389 0x109c04a847f1959) (w 0x1f542e3808f085e 0x1fbc3bd80f11012 0x12cc0308807095e 0x83c2cf4061801e)) (q (w 0x109c234815d0746 0x94030803c811f 0xa9c32b403d8062 0xabc01e817c80c3) (w 0x654018800f0efa 0x30608a81f0812b 0x1df2064c3b70449 0x63c40340f19962)))))) (q (q (q (q (q (w 0x191400782a70172 0x2e6018803d012a 0x3562a0851701a9 0x2e432280610d56) (w 0x1fc207ac031007a 0x16fc0078b971302 0x55e5cb877c822b 0x16fc0078025022a)) (q (w 0x3d401880950172 0x1d2408181f08173 0x19140c38b950162 0xc404a803d01aa) (w 0x17f40478008807b 0x201c3f7848d1012 0xc2047c00f0b8e 0x2e401e808f022e))) (q (q (w 0x4540188025012a 0xf40188095004a 0xc400780b901e2 0xf41728030807b) (w 0x89409b88aa811f 0x309c4738816812b 0x2b2058ccb1001e 0x1d8c09a809101ca)) (q (w 0x1fc47208e030382 0x12dc322800f1022 0x25ec0588cb1000a 0x239c1bd4091801e) (w 0xc40478cb1001e 0xc401e808f0122 0x10a41924025804a 0x16a018c52d156e)))) (q (q (q (w 0x169201ec815068e 0xcba02dc2b5040e 0x16040f6405380a6 0x945a38802811f) (w 0xa2400d40918f06 0x1ac4206840f114a 0xdc1648219018e 0xa1c05281c70112)) (q (w 0x321c2c18db68113 0x11ec43c86330c7a 0x17ec22a817101c6 0x22411186a3014e) (w 0x148c0858287014a 0x380c40a811d0ece 0x14c40488e2510ae 0x94401882114ae))) (q (q (w 0x200c523854b0d5a 0x3fc0874089804a 0x29e2918286814b 0x26c2bd8c2115c5) (w 0x8846d4886c815b 0x2b4353889104c2 0xbbc28b84bb039e 0x2b60488089101a)) (q (w 0x1f9405680eb0fed 0x9409f88031032 0x19411040ad8122 0x2b4111829c8163) (w 0x2260488089101a 0x4fc40c87e501d5 0x200c04487f70122 0x170465e4089804a))))) (q (q (q (q (w 0x1d8c71287608123 0xad46c740ad8ebe 0xa843bc40b98e8a 0x1be037880481ab) (w 0x12f4448822103b1 0x33543be8167062a 0x38e0078807102e 0xb2400940f19c02)) (q (w 0x1ba07ac2a704fe 0x3c6012808901e2 0x2240378e2501c5 0x38e01280f1051e) (w 0x1ba078c1c1025d 0x3fe044802519aa 0x94037800f17d5 0x3fe07180ff0112))) (q (q (w 0x4740d18e030159 0x12f45da889110ae 0x224007877d02ce 0x38c6588025051e) (w 0x1b2472c40ad81fe 0x4a44ac80710c02 0x14161812b0122 0x3c65d88168123)) (q (w 0x3c40b81250122 0x3fc14780ad103a 0x94044806f01c6 0x3c71283c68123) (w 0x22403781250ff2 0x49404887ef004a 0x246012808900de 0x3d2056c31501e1)))) (q (q (q (w 0x1e34220858700fe 0x12a4610857b1852 0x62410b862d0c62 0x14744df822700c2) (w 0x40c25c88910d4a 0x380403a406193ee 0x244045800f0a96 0x38e012808900de)) (q (w 0x27dc030810b05f5 0xd72030c08b138e 0x25ac65884bf0d4a 0x22c03a80e300c2) (w 0x3c01280910a96 0x1d649c80618112 0x1840078b97100d 0x2b203ac08900ea))) (q (q (w 0x3c3be8167097a 0x354298828e8117 0x1bfa048c075004a 0x146af870d0722) (w 0x10d4673838b0efe 0xabc3be892309f6 0x354048845f001e 0x12f40308025051e)) (q (w 0x1ea056c0750112 0xec438880270d8e 0x6c021898b1abe 0x1e2c21a845f04c2) (w 0x16e427784fb0e96 0xcec04589230716 0xa3c03080d50112 0x2b4048802500ea))))))) (q (q (q (q (q (q (w 0x9c4738060804f 0x3c01285e2804f 0x2d1c012c0610112 0x1ee18a829c80eb) (w 0x1ec045c00f02ad 0x9c030808900ea 0x162c2f6820280f7 0x98465c8c210ca2)) (q (w 0x145c23b863b0e72 0xbbc14e828d0972 0x19dc045810b039e 0x18403d80750a2e) (w 0x147a013c0270112 0x1840138089001e 0x204400280ea804f 0x1d40138b97001e))) (q (q (w 0x960448061004a 0x9e1698c8f02e5 0x29cc030c0e91949 0x6ec46e8a6f06b6) (w 0x6ec1ac83390666 0x1ee0a082ea80eb 0x52462884d50afd 0xccc6528d8514e6)) (q (w 0x1ee07481e700f6 0x170c1848b4711ba 0x1416980751012 0x3a40244075804a) (w 0x10d406888dd004e 0x1d42e1877f0ef6 0xa5463d4049804a 0x1d601285bd191e)))) (q (q (q (w 0x269435d8d3d126d 0x2b6c0dd80ed01ce 0x14169812101be 0x2ea044c0250b7a) (w 0xa40738add04f2 0x9416988f705d6 0x307c2644029800a 0x5f4356880f0cc2)) (q (w 0xa41988b970d3e 0xfa47008a970ff6 0x192404488090bfa 0x9402485bd05a6) (w 0xc60188a008053 0x263437780cd0611 0x1d46a2824b152e 0x1dec21a80230bfa))) (q (q (w 0x1242de80290efe 0xa601282d3000a 0x7a442b811f0299 0xa400282c31652) (w 0x34c3bb4049804a 0x151c1b34075804a 0x241c291801d079a 0x16040d48b830ea2)) (q (w 0x2614440833103ca 0x11443be8647086a 0x1de401285c900ea 0x1b22044c78509c6) (w 0xdc450a806b01ae 0x2240728523150a 0x138c3bc807508be 0x942e480230f0a))))) (q (q (q (q (w 0x362c02480290ef6 0xa42e4877b0bba 0x205a014c049004a 0x1a7412f40498826) (w 0x108c669406b934a 0xecc0a2885680eb 0x942e18c5306e2 0x1da404d8d748113)) (q (w 0x192404486a719a6 0x6d401484ad004a 0x1ac0148075036e 0xb4c079826880eb) (w 0x614044c0250b86 0x2243fc408b836e 0xa403a806b0116 0x19a400f406b800a))) (q (q (w 0x7e6c280270292 0xb4c183807b10ad 0x1f4401285c30a96 0x52a035c02900d6) (w 0x2ca40f48857023e 0x29bc03580050586 0x2e4441406b804a 0x1ae6c5806a80eb)) (q (w 0x145c1308139052d 0xdac454407b895a 0x91c6c28427085e 0x19a40b440898b86) (w 0x1cc42fe869f0f02 0x2a5c35187050117 0x6143fc40918b86 0x17f404880248137)))) (q (q (q (w 0xa42a580890366 0x17f401285c314b2 0x1ae5a38a6f00d6 0x261406784d702dd) (w 0xccc0ee8a830dea 0x3a400f8ca5042a 0x7e169830703ce 0x170c00280290a96)) (q (w 0x226012806b0efe 0x2462718d8b0f09 0x22a2044c06b0112 0x2b6c02687050116) (w 0x2a5c3bf854b05a6 0x942fe85c30052 0x51a026c08900d6 0x1ac044827d172e))) (q (q (w 0x1df2026c04d004a 0x2b5c0fc407b80f6 0x2fa40a5838f037e 0x1b9c3a3807b0eee) (w 0x79c1ad8d3d19c6 0x142a58e4106ae 0xb0c012877f0b86 0x226035804d0052)) (q (w 0x1b540ed81830555 0xb4c33189850322 0x1ec3bb80471c82 0x1de4044877f0052) (w 0xb32014c06b009a 0x3904118802d0552 0x5b4405402d804a 0x7a41dd844d0252)))))) (q (q (q (q (q (w 0xb4c64f88f70bd2 0xb9c015407b8cc6 0xb403d8005004a 0xa2015c005080a) (w 0x134658806b0122 0x1fbc00587ec8053 0x34c3f8402d804a 0xdec403404d804a)) (q (w 0x1ee0bd801a80d7 0x23dc0748047064d 0x11e19d8857130e 0x22646e80e918d9) (w 0x6a030c06111b9 0x3e45bf808b86ce 0x1ffa048c4511972 0xdfc49040ad8736))) (q (q (w 0x288c4158a2d0332 0x942db80308173 0x2ee09281468063 0x3742d585fb152d) (w 0x79c46e80e9040a 0x33e2e18024819b 0xa409f804700d5 0x35e09a802881a3)) (q (w 0x33c3ff8005003d 0xf9453780cc803f 0x34400f85810c8e 0x3360858028803f) (w 0x18c3b4837113d9 0x289c0b182290e9e 0x170c06681c9045a 0x16041f286491b16)))) (q (q (q (w 0x12ec11e8025012e 0x18e014801f001a 0xf62058c0b102c5 0x11fc031848f1b16) (w 0x8b40584063803e 0x1d6c07283810392 0x12419d82d3130e 0x9403183fb0976)) (q (w 0xa400f800d08fe 0xba419382ea80c7 0x29a058c029027e 0x33e014875f0216) (w 0x346258845110e9 0x14a406880cf1009 0xa641ad86a3037a 0xccc03082910526))) (q (q (w 0xc1c0748a6f0162 0xa442b811d03ce 0xb4c22f859300c6 0x16d41d740619b16) (w 0x319c094812b11a6 0x18c03088570a62 0x4ac05840618b26 0x21f404440cf85a6)) (q (w 0x14c433c85c30046 0x2260128063000a 0x1a427b80271105 0x542e184351bbe) (w 0x3a45168089005a 0x2b40f38857060e 0xa409f80051b16 0x164c031854b05a6))))) (q (q (q (q (w 0x18c005802500c2 0x9e01280610b26 0xa409f83270611 0xb647b82d305d6) (w 0x984110822d02c5 0x12ec085851700ca 0x99c01480618392 0x882031c029148e)) (q (w 0x58c19882c710a2 0x99c25d81c9005a 0x9c42988213023a 0x3341c58ce511ba) (w 0x9c01480630092 0xb6012809708be 0xb4c09f80050005 0xb401480e910ae))) (q (q (w 0x34f44c686bd0dde 0x215c07480b10666 0x2b6c3ff845f03ce 0x9c01687fd05a6) (w 0x215c19d80ce8007 0xfaa016c025043e 0x941ec80491c4a 0xb60138003005a)) (q (w 0x1fb4014813f0815 0x1ff41698adb0ffe 0xe0138003005a 0x2bbc110863304d9) (w 0x12c406681c102c6 0x215c08e84510052 0xa013c0270006 0x2e01380250016)))) (q (q (q (w 0xa43f784b502f9 0x4fc16983e90816 0x2c00f80270052 0x170c001847f14de) (w 0x32c40264003804a 0x70411c400b8006 0x35c32482230052 0x7e00580250006)) (q (w 0x114419580a511b5 0x88c01481350052 0x7c01280030c92 0x59457e8b9a803f) (w 0x34c3b98135039a 0x19241118029003e 0xd8200fc0250006 0x1c8c23383b5057a))) (q (q (w 0xf440a684490566 0x26343f7872f17d2 0x355c199845319c6 0x390465880470416) (w 0x202416981e711ba 0x11fc014813f000a 0xe7440040278006 0x1af415580cb0036)) (q (w 0xe1c1028d571a7a 0xb4c46e8e41026a 0x34c00587f30ee6 0x88c013801f0962) (w 0xc014813f0c92 0x62005c02508fe 0x1494288815d07f2 0x2c2200fc04309de)))))))) (q (q (q (q (q (q (q (w 0x9400186490446 0xa400581cf096a 0x19243538574804f 0x150401484b5004a) (w 0x146c64c8181189a 0x1641dc80190356 0x4dc0f085410106 0x3ec083801b015e)) (q (w 0x2c25a81cf004e 0x3ec112400b8052 0x5944f282a500a2 0x4d425a854110c2) (w 0xc2e4800a8033 0xe5c348400b804a 0xb62038cac804f 0x148c3af885107a5))) (q (q (w 0x2c0148025012e 0x201401187e28087 0xccc0b0898d0086 0x2c40e0810b0662) (w 0x215c3ef820b023a 0x1472081e711ba 0x2b422f80030052 0x88c005802505a6)) (q (w 0x8e01280030c92 0x5ac11685171439 0x72425d80cd02ca 0x8c014800b04ce) (w 0x9400186490446 0xa409f82628047 0x1d2011c02308be 0x377c00a833309ee)))) (q (q (q (w 0x140f38d57145a 0xa41338003027e 0x2c01187ed0ffe 0x17a40af8b4c802b) (w 0x1c1c49080310e46 0x198c27c83e30e0a 0x1fb472080150462 0xc09f80050ffe)) (q (w 0x2c011802904ce 0x52c3fa8880802b 0x2a0c66481d70586 0x9ec3f98e410a62) (w 0xa40028267002a 0x9400580230006 0x10cc2158074802b 0x6fc33086690a0a))) (q (q (w 0x22040ea87230306 0x14744c686e707a2 0xd6c1998ce31a7a 0xb0c1ec820b1aae) (w 0x11c0f38cb111ba 0x4fc00287ff0fda 0x54720854b0052 0xc6001800b0046)) (q (w 0x2c2a583eb07b1 0x17f4015400b804a 0x9ec3f9800b1446 0x4fc01180150062) (w 0x2e01280030052 0x5616083110039 0x9400185c90015 0xc5dd80408007))))) (q (q (q (q (w 0xdb42d880948017 0x12c4088827505c6 0x8e00182ed08a2 0xcac1cb8a790035) (w 0x152c0e940258c8e 0xbfc41240298006 0x1924014402b8006 0xac17f82548063)) (q (w 0x214c23e802b8006 0x99c1e1841b0976 0x2c02081110062 0xc12140318006) (w 0x380c1a887628087 0x12f40d2800311aa 0x10c0888029001e 0xaa014c2a10006))) (q (q (w 0x14545768a1b10a6 0x44401482670976 0x10400580310006 0xc20e400b8006) (w 0x34ac1a040298372 0xadc001893700ee 0x170c1ad82c3057e 0x2c3c281bb103a)) (q (w 0x203c17a88048057 0x2ea2015c0030056 0x11fc141804907ca 0x2c3c2802b024e) (w 0x2f6c027818c8063 0x245451e830d0c06 0x49c62d835702da 0xc42e282c300da)))) (q (q (q (w 0x1e14015881d0fd2 0x474179402b8016 0x74a018c5fd18b6 0x1df2020c0030c92) (w 0x4e40188b650c8e 0x30b428a84ad0146 0x25c3bc84510082 0x2c01585c30006)) (q (w 0xc32481ea8083 0x132c43240478056 0x18fc0fe4049885e 0xc17b82ff069a) (w 0x19242a584c7009b 0xb2405580c6809f 0xf34026807f0ada 0x11bc05381c510a2))) (q (q (w 0x8ac3af82f705fe 0x1fec1e18003012e 0xc04b8275009e 0x11c020802b0016) (w 0x11e001843c8083 0x54c0fe86330121 0x414483852305ee 0x2c023404f8006)) (q (w 0x992015c0410056 0x1cea020c003002e 0x2dfc0cd801d07e6 0x2d0448480551156) (w 0x108c63982b1023a 0x11440038ceb061a 0x12bc3228041041a 0x1e140dd800f102e)))))) (q (q (q (q (q (w 0xac41085bf0016 0xc13a804e800f 0xc00382ff000e 0x13e17a880c808f) (w 0x11c003800b0651 0x12bc1a640478006 0xc0038451008e 0x11e32386e4800f)) (q (w 0x54142807f0151 0xbfc02688510412 0x9d400181cb0a2a 0x16041f284c10636) (w 0x373c3b382f70006 0x203401e81270006 0x200c005878319aa 0x560158821000e))) (q (q (w 0x5400583291041 0x16fa00ac0030056 0x1e14003806f19aa 0x26fa015c0150016) (w 0xc4fb89c7053e 0x2c64e806e807b 0xac00a803d051e 0x5c252400b800e)) (q (w 0x136001802b002a 0x3c0268cd517d5 0xf4003806f0016 0x682003c02b002a) (w 0x2daa005c003002e 0x3f400e801b09b6 0x46200ac2ed0b62 0x20ac3be852906a6)))) (q (q (q (w 0xae0018007172e 0x12c422d844b0029 0xac08882e30046 0x1de200ac00304ea) (w 0x54011c0030492 0xae5238006802b 0x71401d403d802a 0xfd4490825b09de)) (q (w 0xc6c2f383ed0bf2 0x1df42c083e5011e 0xf41478061172e 0x11fc13a80070cee) (w 0x66200ac003002a 0x248445d852d066a 0x3384002882b1446 0xc00384510962))) (q (q (w 0xf619a8d088077 0x1ffc2e488f90172 0x198c002803b0542 0x201a01dc007002a) (w 0x20ac294817905ea 0x9465c404d8006 0x1144195801b0536 0xc17683170962)) (q (w 0x94026804e804b 0x9600180070962 0x289c00e81cf0211 0x943fd84bb03fe) (w 0x44400a80070cee 0x362012c0030076 0x19dc35384bb039e 0x289c0ff801d000e))))) (q (q (q (q (w 0xac00684bb0222 0x1dea006c0250006 0xc7c38282f5156e 0x23e4684835b066a) (w 0xb0c4158a230c0a 0x198c00287790b8a 0x9600180070efe 0x34241ad831f1c0d)) (q (w 0xb0c4158a230c0a 0x1dfc3c180250b8a 0x1c3318005001a 0x120c405400d802a) (w 0x1427f82d90612 0x2fa00ac5350cc6 0x2f6464f848717b6 0x198c41580150bd2))) (q (q (w 0x288c3028405172e 0xe4c18540158b8a 0x9c44f1830c804b 0xc2410385e08077) (w 0xb44042404d861a 0xb641c68320809f 0x9c447c830d0bb2 0x198c700869f0612)) (q (w 0x13c3154051824e 0x15f412c8723089e 0x28f46c28331066a 0x134441588f9172e) (w 0x9d422f866314de 0x156001804f800e 0x3402a8051000d 0xc212835680a3)))) (q (q (q (w 0x9341618b2903ca 0x156006813f00a2 0x17041868143029d 0x6ec03c8005041a) (w 0x251400640598006 0xbd4406806180a2 0x154401800300aa 0x36b419882c080c7)) (q (w 0x1cc42487671a12 0xbdc09386770d4e 0x14c00181c50a2e 0x1c030880d05ee) (w 0x154028800d00c6 0x1c74026400d8006 0x5b41af8375000a 0x146423877c809b))) (q (q (w 0x4c4225807b0d55 0x19dc33180510132 0x1144060800f000e 0x354001800d0c8a) (w 0x34324845f18d2 0xd4c064855e80a7 0x30400184510a4e 0x16c202ac00d095e)) (q (w 0x9d400b804105ee 0x252a030c003001a 0x1543fe8061041a 0x18e006800f00a6) (w 0xd0c1be86c50b15 0xc00386770ad2 0x13c029406585ee 0x12e43fd80590006))))))) (q (q (q (q (q (q (w 0x3c02a87fd00c6 0x77a027c053001a 0xa9c030827500ca 0x14e001800d002e) (w 0xa3c02881a50539 0x11fc006800f0056 0xc0038663009e 0xbdc39c80248057)) (q (w 0x20ac03985290ec6 0x34007826b100e 0xc0038a47024e 0x9425c8bea804b) (w 0x3c003802b148e 0x1e029804f001a 0x360d680571241 0x9600d80870749))) (q (q (w 0xf943238e1902a9 0x1a543be813d0b02 0x13242e187090062 0x1e0c35682ff03ee) (w 0xae00181c3000e 0xffc02583c102ad 0x1ddc70187510056 0x152c00382e30057)) (q (w 0xf140dc404b8006 0x93c1408217043a 0x13e001808104a2 0x43412782190439) (w 0x13c00d8025010e 0xffa027c00301fa 0x8c0258275093a 0xc00640538006)))) (q (q (q (w 0xd142d08256801b 0x12c13a80530006 0x8c01580030046 0xae001854b000e) (w 0x134447c83350171 0x141ff87b30cc6 0x11a025c0030b8a 0x179c349813d0c6e)) (q (w 0x94c1ad8331025a 0xb0c684813514aa 0x11e00385c5086a 0x2f6c21b881b07bd) (w 0x1d141a084ef016e 0x5d452a82e1025a 0xc1618677086a 0x14e6848ddf06b6))) (q (q (w 0x28b43d980558586 0x1ab402580470b8a 0x11e002802b0a96 0x28b402380550eed) (w 0x1ecc2a586ad000a 0xac02580070b8a 0x151c100808a808f 0x4f40fe862d0c6e)) (q (w 0xd4c6ed86d90d26 0x156001834505fe 0x14a02bca550bce 0x11c3f682c3145a) (w 0x142e287b30096 0x152c00386ad0056 0x198c19a82fc808f 0x14b468485e90bd6))))) (q (q (q (q (w 0x12e27c8aa11242 0xffc2a586ad00ad 0x171c3c180050096 0xc21a80070fee) (w 0xae01580471006 0xf62023c217049d 0x9d423f8007093a 0x12e523800305c6)) (q (w 0x2a0c21a82e10681 0xb0c469820706ae 0x14c4523839b0b8a 0x12e015804b0006) (w 0xac0258a470175 0x12c02287f68097 0x1052015c02b000e 0x17c4089801d0a8e))) (q (q (w 0x376c5e283f10c5a 0xd4c48382ff0602 0x4fc025c003000e 0x2d43fc854b0d5a) (w 0x2b540018275000e 0x6ec00387ed116a 0x1bdc2fe821480a7 0x2a0c54b8c3f1572)) (q (w 0x9cc27c84f70682 0x238421440578006 0x155c2ad8533007e 0xd64539812300ae) (w 0x29bc1ad8a41033e 0x33544a280530376 0x6a01fc02b000a 0x12c4104037806e)))) (q (q (q (w 0x1ab409f84ef09f2 0x1fdc47f88030a96 0x25140154053800e 0xac02988be80af) (w 0x15c001803f04ea 0xfe19182568057 0x38943f6807d05c9 0x1ddc32480070a56)) (q (w 0xfa029c02b000e 0xbfc01fc003000e 0xffc13a8017054e 0x70401940578006) (w 0x22d402b4033868a 0xcc24e40578056 0x69409884b70006 0x14c4d380568067))) (q (q (w 0xc019802a80af 0x5c153803e8067 0x177402cc00304ea 0xcc3be82af05fe) (w 0x3c1ff812501aa 0xc029802b0c92 0x152c3558ae48067 0x352030c003034a)) (q (w 0xac3248061008a 0xce02980330cee 0xb241a9807f04a1 0x126c32e81fb0986) (w 0x9d400b82a700b2 0x1774022c003000e 0xcc3be82af06f2 0xac007854b00ae)))))) (q (q (q (q (q (w 0x1141de875c8067 0x152c09f80590662 0x14e0158033000e 0x1da202bc2ff0d55) (w 0xcc409f8045077a 0xc2a5805905fe 0x14c0158033167e 0x15a015c033128a)) (q (w 0xc1a940338006 0x14e00181a6808b 0x7f202bc003035d 0xc12b40618006) (w 0x19600182de80c7 0xbfa034c00305b9 0xc0fd406d8006 0x1d6001830e80e7))) (q (q (w 0xd0203bc0030759 0xc208407b8006 0x20e001841e80fb 0x11e2042c00308d9) (w 0xc32540878006 0x22e001849a8113 0xa2a048c0030571 0xc28440958006)) (q (w 0x26600183fe812f 0xd12051c0030349 0xc08040a58006 0x2ae00182f8814f) (w 0xc6a056c0030ad1 0xc00b40af8006 0x2c60018274802f 0x91205bc00305c5)))) (q (q (q (w 0xc07e40b98006 0x2fe001831c8177 0x105a060c003077d 0xc00840c78006) (w 0xe00181428023 0x940e88081008d 0x2c405b80bb007e 0x13c347803e804b)) (q (w 0x2c405b808f07ca 0x2ecc04880f6807f 0x12d42c081350a82 0x11e25a80270c8e) (w 0x13e00380b70181 0x1a82040cd6b08c9 0x32047c669099a 0x2d451185d90696))) (q (q (w 0x360158005000e 0x24651185d90a79 0x18bc3198c0700c1 0x18f405740b5800e) (w 0x1c04b80610072 0xb2060c06d0162 0x184350869f01ca 0x17c4626819d0cc2)) (q (w 0x1474015800507aa 0x12cc020402d80da 0x18fc08d40c98c8a 0x14e0318053014e) (w 0x8d4103827700f5 0x442d940638466 0x31fc2fd8dc7072e 0x17cc2f88619059e))))) (q (q (q (q (w 0x21402a81350bce 0x16042e382c3014a 0x191c2a187610d5a 0x1574403800f101a) (w 0xac3bd80990086 0xb0c099835a8023 0x350c268804f0a86 0x2e5c51188070c0a)) (q (w 0x19dc3558083101a 0xac404877b0022 0x1fc60380368023 0x70c2c083e50796) (w 0xc43b08807008a 0x19242e184c90456 0x2c409f802b000e 0x1b402c40378022))) (q (q (w 0xde0158037101a 0x1b40638077003d 0x8d41ad81e50096 0x201c00786ad049a) (w 0xb0c03c85c70aba 0x4fc40480070fde 0x44015880f006e 0x18940408864803f)) (q (w 0x27542cd8b310802 0xc2e285fd1a8e 0x201a001c20d19ee 0x11fc006803107ca) (w 0x7c01585c30162 0x4fc00386490992 0xcc32c40378022 0x191402c82a7002e)))) (q (q (q (w 0xce0158037101a 0x14f411a81e507ed 0xc40385810586 0x202403c847f0b8a) (w 0x4401981e3000a 0x7c01580070fde 0x3c42388068007 0x7c3318003101a)) (q (w 0x87c3f740038056 0xac00380030ff6 0x130c04580408023 0x5c15380b1000e) (w 0xac1338011101a 0x33dc40340118006 0x4413d880d001e 0xc3fd828f024e))) (q (q (w 0xe01580070fde 0x12d43f885c30061 0x1c17287f70006 0x2640038777007e) (w 0x185c56b84628023 0x1ae421783730e86 0x19a41c482111106 0x211c3c085ad0c42)) (q (w 0x7e2fe8a970366 0x442e18a6f000a 0x182018c02b00d6 0x86418381d105a2) (w 0x2e42fd85ab040a 0x24341b883830042 0x191c1f280af180e 0x2c400380310b02))))))))) (q (q (q (q (q (q (w 0x6a008c0110132 0x128c6388137017e 0x14a430f8599070a 0xc62fe88a90d3e) (w 0x2dc01280bb0b6a 0x31e2012c0b1096a 0x9440a4033802e 0x1e0c01f80330f06)) (q (w 0xc04c80110066 0x7242e582a48023 0x12d405b86a703c2 0x55c32486770006) (w 0xd1c01840258022 0x2dc17280bb102a 0x943c180b1096a 0x3002012c0030192))) (q (q (w 0x327c648826f0c0a 0x17e42e18a231242 0x1dfc3c185e707da 0x2bc027858b0eee) (w 0x198c012858107ca 0x1400380110cee 0x4600180c90162 0x8ac537801f0135)) (q (w 0x1c0018005172e 0x9600885c3003f 0x1dc317863b1581 0x32b41fb86410c22) (w 0xcd429e898d14ee 0x20ac6c286030662 0x288c26881e31a86 0x28f42a0806b0cc6)))) (q (q (q (w 0x11fc001802b000a 0x204400885c30162 0x9600380250fe2 0x14e46e98213079d) (w 0xb43c783f90b36 0x2064058847f120e 0x188430f88a90bfa 0xd1c41088470cd2)) (q (w 0x4400387f7102a 0xc06480050056 0x9440a8b97004a 0x182012c0030192) (w 0x234a016c1b900d2 0x8141d4801d0092 0x16a42d58385072e 0x191c23f85fb0c06))) (q (q (w 0x316c54b89f88063 0x29bc6ea80310366 0x4401580050b86 0xe0c01083710bce) (w 0x1c058858b07da 0x942c083e5015e 0x86401480b28023 0x164c2d485ab072e)) (q (w 0x86401640218c8e 0xa8c009402980fa 0x7d401080291b2e 0x191c06480111042) (w 0xfb41c18035180e 0xc00380b10b16 0x942c083e5015e 0x2544948d968023))))) (q (q (q (q (w 0x4433b85f904b6 0x301c2c580af07da 0x942c0864707ca 0x1aa008c0070162) (w 0x4e008802b0aba 0x27a010c5bf1041 0xe9c1b28463011e 0x180c03d82e1085e)) (q (w 0x11c00940258c0a 0x5fc02b40298006 0x18fc0d58727018a 0xe4c08d80a10276) (w 0xcc42a08907018e 0xd6c3a881b51a12 0x3c014824d0a86 0x4416180030026))) (q (q (w 0x180c00440298132 0x3612004c5c7084e 0x1e0a016c207124a 0x3c04c8029008e) (w 0x572014c0030026 0x2a0c03b8031903e 0x100c031820b03ca 0x26c03c85a519f2)) (q (w 0x8ac1ad8a6f0662 0x1400385c51a12 0xa416180030056 0x34b402940338022) (w 0x171c09f824d00da 0x3c00882c30a82 0xa401980210006 0xe52009c0130056)))) (q (q (q (w 0x2f400080710476 0x664269862b05b6 0xe6438c872314aa 0x350c1ad83350afa) (w 0x176430285291a12 0x288c353882b06de 0x11fc00286490b8a 0x211c16186770006)) (q (w 0x600986630022 0x660e280a30031 0x32b40778a2b0185 0x23e40f18df5131a) (w 0xb4511882b0c06 0x1df4010c03d0cc6 0xac00288150032 0x429583fd08fe))) (q (q (w 0x4c3318847000e 0x8da00cc0030022 0x78401385751912 0x7142a084b5014a) (w 0x9c0108782804f 0x14ac00c800f0d4e 0x1c423800107fa 0x4423f802b000a)) (q (w 0x4c33186770006 0x184430985488003 0x20ac04885fb1a66 0x171433180db1446) (w 0x4e19688028023 0x1ddc5cb804f07f5 0x1c1f5821f07b2 0x6600080230056)))))) (q (q (q (q (q (w 0x1e0c0278af31029 0x1c011801914ae 0x3041ec40198002 0xf940e28c07001a) (w 0xc00f83fb0b02 0x170c00380b10002 0xfac046400d8032 0x40158007001a)) (q (w 0x10ec02f400d8032 0x14a42bc857506d2 0x20ac3538dcf038a 0xf64093813f098a) (w 0x64006880314ae 0x360008003000e 0x10b401c818b0159 0x373c700876300e6))) (q (q (w 0x179409380b1000e 0x15bc2b683d902ae 0x2c02080750d4a 0xa9c00b80590116) (w 0x1c058800d001e 0x7ba005c0010006 0x8d403883a70112 0xe4217858d03ca)) (q (w 0x29428e81970a0a 0x6d416185c7000e 0x8141058ae70662 0x2468482c306b6) (w 0x171c27083fb0b02 0x9dc05e400d800e 0x8bc61f807105b6 0x9200bc233060e)))) (q (q (q (w 0x79400cc23500e2 0x2f6c2fd85ab016a 0xcc4002800d18b6 0xc27083fb0b02) (w 0x342400b820b040a 0x2c2e382c3005a 0x36003800107b2 0x6c054815b1895)) (q (w 0x6e431c806507a6 0xf5c47d80ab00c2 0x150c3af80970126 0xf6428e819301c2) (w 0x6d40528d090662 0xc00582c306b6 0x1a8200dc0070002 0x1c433080890062))) (q (q (w 0x7942c28235189a 0x2401580050036 0x342400b820b0662 0x2c2e382c3005a) (w 0xc3bc800d07b2 0x1c00087ed0ffe 0x316c5ed80188013 0x1400d800903ca)) (q (w 0x342400b820b0ef2 0x2c16185c7005a 0x1c00087ed0ffe 0x246a181328013) (w 0x150c1ad802d1a12 0xac3ff88030586 0xf62004c00b0002 0x19c1f587f3002a))))) (q (q (q (q (w 0x171c000802b000e 0x274231400d8016 0x111401686a11bea 0x4a4095823f0cc6) (w 0x2064002833d066a 0x452b83d90016 0x24003800d0fee 0x1346fa8462802b)) (q (w 0xcd419e8015005a 0xf64222823f1a12 0x3452b87f71032 0x400280070012) (w 0x207c54140098016 0x1dc008815d00c6 0x34242018331010e 0xfec0f2820b0b02))) (q (q (w 0x93411a835b0466 0x1ffc40182c30aba 0x401580050fda 0x1e4003813f0b8e) (w 0x295a006c00b0012 0x19c02e4011805e 0x741c98a18802b 0xda43188e3b02b6)) (q (w 0x17ec41a874d0076 0x288c1c2879d040a 0x14a429a8271061a 0x4fc2628a3d1056) (w 0x16041ec8819024e 0x543fb826b102a 0x171c004800d0022 0x400380030016)))) (q (q (w 0x4c5cb806e8013 0x15741e3400d8c92 0x2c004800f07b2 0x31a008c0070002) (w 0x70419880a5160e 0x14405184bf1a12 0x243318003001e 0x542001c0110016)) (q (w 0xcd419e8b77085e 0x342451e85a51c0e 0x171c02d82c31056 0xc13587f11022) (w 0x24007800d0022 0x400280070016 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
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
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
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
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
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
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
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
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h27 h28 h32 h36 h44 h56 h58 h59 h63 h64 h78 h79 h91 h96 h100 h114 h120 h122 h127 h188
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2590469 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4128,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u114 Z929 114),(R u37 Z1969 37),(R u56 Z2813 56)⟩,⟨Z175,(R u85 Z1106 85),Z2181,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u78 Z491 78),(R Z1338 u122 122),(R Z2353 u14 14),Z3521⟩,⟨(R u78 Z703 78),(R u114 Z1758 114),(R u121 (R u114 Z2516 114) 121),Z3935⟩⟩,⟨⟨⟨Z35,Z4165,Z35,Z35⟩,(R Z988 u91 91),Z2009,(R u57 Z2924 57)⟩,⟨(R u79 Z331 79),(R u85 Z1158 85),Z2217,(R (R (R u63 (R (R Z3234 u31 31) u59 59) 63) u64 64) u191 191)⟩,⟨Z516,(R (R Z1470 u31 31) u157 157),(R u78 Z2373 78),Z3666⟩,⟨(R u79 Z764 79),(R Z1814 u100 100),Z2625,Z4014⟩⟩,⟨⟨Z87,Z1023,(R (R Z2060 u100 100) u120 120),(R (R u121 Z2945 121) u122 122)⟩,⟨Z401,(R u32 Z1199 32),(R Z2270 u100 100),Z3328⟩,⟨Z566,(R Z1525 u14 14),(R u79 Z2415 79),Z3774⟩,⟨(R u79 (R u78 Z804 78) 79),(R u101 Z1889 101),(R u36 Z2657 36),Z4041⟩⟩,⟨⟨Z139,(R u85 Z1064 85),Z2135,Z3105⟩,⟨(R u65 Z450 65),(R u121 Z1280 121),(R u101 Z2311 101),Z3469⟩,⟨Z612,(R u37 (R u1 Z1666 1) 37),Z2467,Z3909⟩,⟨(R u85 (R u65 Z873 65) 85),(R u37 Z1913 37),(R u101 (R u85 Z2742 85) 101),Z4093⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4135,(R u1 Z16 1),(R u1 Z16 1)⟩,Z943,(R u37 Z1974 37),(R u63 Z2824 63)⟩,⟨Z184,(R u85 Z1110 85),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3188⟩,⟨(R u78 Z497 78),(R (R (R (R (R u27 Z1364 27) u28 28) u31 31) u59 59) u155 155),Z2358,Z3602⟩,⟨(R u78 Z709 78),(R u36 Z1771 36),(R (R u114 Z2588 114) u122 122),Z3984⟩⟩,⟨⟨(R u1 Z43 1),Z995,(R u56 Z2019 56),(R u57 Z2928 57)⟩,⟨Z336,(R u85 Z1168 85),Z2221,(R (R Z3313 u96 96) u127 127)⟩,⟨(R u27 Z528 27),(R u85 Z1484 85),Z2382,Z3742⟩,⟨(R u79 Z771 79),(R (R (R u36 Z1839 36) u44 44) u164 164),Z2641,Z4023⟩⟩,⟨⟨(R u1 Z92 1),Z1036,(R u57 Z2074 57),Z3052⟩,⟨Z405,Z1214,(R Z2275 u100 100),Z3412⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R u78 Z1543 78),(R Z2429 u127 127),Z3823⟩,⟨(R u79 Z810 79),(R u101 Z1894 101),(R u36 Z2667 36),Z4047⟩⟩,⟨⟨(R u36 Z150 36),(R u85 Z1069 85),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u63 (R u57 Z3117 57) 63)⟩,⟨Z463,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u101 Z2320 101),Z3475⟩,⟨Z616,(R u101 (R u65 Z1692 65) 101),Z2475,Z3916⟩,⟨Z897,(R u101 Z1935 101),(R u56 Z2767 56),Z4099⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4148,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u27 Z954 27),(R u101 Z1987 101),(R u56 Z2862 56)⟩,⟨Z285,Z1129,(R (R Z2196 u59 59) u171 171),(R Z3205 u122 122)⟩,⟨Z501,Z1435,(R u78 Z2365 78),Z3641⟩,⟨(R u78 Z719 78),Z1782,(R (R u114 Z2593 114) u122 122),Z3996⟩⟩,⟨⟨(R u65 Z63 65),(R (R Z1013 u28 28) u148 148),(R u56 Z2025 56),(R u121 Z2937 121)⟩,⟨(R Z349 u69 69),Z1182,Z2253,Z3318⟩,⟨Z542,Z1500,(R u63 Z2388 63),Z3750⟩,⟨(R u79 Z775 79),(R (R (R u36 Z1843 36) u44 44) u164 164),Z2645,Z4028⟩⟩,⟨⟨(R u65 Z116 65),Z1040,(R u121 Z2093 121),Z3096⟩,⟨(R u1 Z417 1),Z1235,(R u37 Z2284 37),Z3420⟩,⟨Z594,(R Z1548 u96 96),Z2444,Z3895⟩,⟨(R u78 Z818 78),(R u101 Z1901 101),(R u114 Z2688 114),Z4083⟩⟩,⟨⟨(R u36 Z157 36),(R u21 Z1077 21),Z2156,(R u121 Z3138 121)⟩,⟨Z475,Z1315,Z2330,Z3495⟩,⟨(R u79 (R u78 Z645 78) 79),Z1712,Z2482,Z3923⟩,⟨Z920,(R u101 Z1939 101),(R u114 Z2796 114),Z4117⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4156,(R u65 Z27 65),(R u65 Z27 65)⟩,Z969,(R u101 Z1997 101),(R (R (R u56 Z2881 56) u64 64) u184 184)⟩,⟨(R u78 Z290 78),(R u21 Z1142 21),Z2205,(R Z3210 u122 122)⟩,⟨Z505,(R (R Z1442 u91 91) u96 96),Z2369,Z3651⟩,⟨(R u79 Z751 79),Z1809,(R (R Z2615 u59 59) u179 179),Z4004⟩⟩,⟨⟨(R u65 Z68 65),Z1017,(R u56 (R u36 Z2030 36) 56),(R u121 Z2941 121)⟩,⟨Z389,(R u32 Z1193 32),Z2261,Z3323⟩,⟨(R u79 Z551 79),(R u32 Z1511 32),(R Z2404 u15 15),Z3757⟩,⟨Z795,(R u37 Z1878 37),(R u56 (R u36 Z2653 36) 56),Z4036⟩⟩,⟨⟨(R u65 Z127 65),(R u21 (R Z1059 u5 5) 21),(R u121 Z2106 121),(R Z3100 u122 122)⟩,⟨(R u65 Z440 65),(R u57 (R u27 Z1248 27) 57),(R Z2299 u173 173),Z3428⟩,⟨Z606,(R (R (R u32 (R (R Z1629 u28 28) u31 31) 32) u64 64) u160 160),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3904⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 Z1907 37),(R u37 (R u21 Z2716 21) 37),Z4089⟩⟩,⟨⟨(R u36 Z161 36),(R u21 Z1083 21),(R Z2167 u122 122),Z3168⟩,⟨(R Z484 u14 14),Z1326,Z2341,Z3505⟩,⟨(R u78 Z654 78),Z1730,Z2486,Z3930⟩,⟨(R u114 Z924 114),Z1958,(R Z2803 u120 120),Z4122⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4130,(R u1 Z5 1),(R u1 Z5 1)⟩,Z930,(R u37 Z1970 37),(R u63 (R u56 Z2814 56) 63)⟩,⟨Z178,(R u85 Z1107 85),Z2183,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u78 Z492 78),(R Z1339 u122 122),(R Z2354 u14 14),Z3522⟩,⟨(R u78 Z705 78),(R Z1760 u100 100),(R u114 Z2579 114),Z3937⟩⟩,⟨⟨(R u1 Z37 1),Z989,Z2011,(R u57 Z2925 57)⟩,⟨Z333,(R u85 Z1159 85),Z2218,(R (R (R u63 (R (R Z3236 u31 31) u59 59) 63) u64 64) u191 191)⟩,⟨(R u27 Z520 27),(R u85 Z1475 85),(R u78 Z2374 78),Z3668⟩,⟨(R u79 Z765 79),(R u36 Z1819 36),Z2626,Z4017⟩⟩,⟨⟨Z88,Z1028,Z2064,(R u121 Z3027 121)⟩,⟨Z402,(R u56 (R u32 Z1200 32) 56),(R Z2271 u100 100),Z3352⟩,⟨Z567,(R u78 Z1532 78),(R u79 Z2417 79),Z3810⟩,⟨(R u79 (R u78 Z805 78) 79),(R u101 Z1890 101),(R u56 (R u36 Z2664 36) 56),Z4043⟩⟩,⟨⟨Z141,(R u85 Z1065 85),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u63 (R u57 Z3106 57) 63)⟩,⟨Z455,(R Z1282 u91 91),(R u101 Z2313 101),Z3470⟩,⟨Z613,(R u37 (R u1 Z1672 1) 37),Z2468,Z3911⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1932 101),(R u101 (R u85 Z2745 85) 101),Z4094⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4136,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u27 Z944 27),(R Z1983 u167 167),Z2851⟩,⟨(R Z190 u100 100),(R u85 Z1111 85),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3192⟩,⟨(R u78 Z498 78),(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),(R u78 Z2359 78),Z3613⟩,⟨(R u78 Z714 78),(R u36 Z1773 36),(R (R u114 Z2589 114) u122 122),Z3989⟩⟩,⟨⟨(R u1 Z44 1),Z1001,(R u56 Z2021 56),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R u79 Z343 79),(R u85 Z1169 85),Z2222,(R (R (R Z3314 u96 96) u120 120) u127 127)⟩,⟨(R u27 Z532 27),(R u85 Z1487 85),Z2383,Z3746⟩,⟨(R u79 Z772 79),(R (R (R u36 Z1840 36) u44 44) u164 164),Z2642,Z4024⟩⟩,⟨⟨(R u1 Z102 1),Z1037,(R u57 Z2076 57),Z3085⟩,⟨Z406,Z1220,Z2276,Z3415⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z1544,Z2435,Z3854⟩,⟨(R u79 Z812 79),(R u101 Z1895 101),(R u114 Z2675 114),Z4048⟩⟩,⟨⟨(R u36 Z151 36),(R u85 Z1073 85),Z2148,(R u63 (R u57 Z3118 57) 63)⟩,⟨Z469,(R (R (R Z1311 u28 28) u58 58) u154 154),(R u101 Z2322 101),Z3488⟩,⟨Z617,(R u101 (R u65 Z1698 65) 101),Z2477,Z3920⟩,⟨Z900,(R u101 Z1936 101),(R u56 Z2768 56),Z4100⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4149,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u27 Z956 27),(R u101 Z1988 101),(R u56 Z2863 56)⟩,⟨(R u78 Z287 78),(R u21 Z1130 21),Z2198,(R Z3206 u122 122)⟩,⟨(R u78 Z502 78),Z1436,Z2366,Z3644⟩,⟨(R u78 Z720 78),Z1785,Z2594,Z3997⟩⟩,⟨⟨(R u65 Z64 65),(R (R Z1014 u28 28) u148 148),(R u56 Z2027 56),(R u121 Z2938 121)⟩,⟨Z370,(R u32 Z1187 32),Z2255,Z3319⟩,⟨(R u79 Z543 79),(R u32 Z1501 32),(R u63 Z2390 63),Z3752⟩,⟨(R u79 Z776 79),(R (R (R u36 Z1844 36) u44 44) u164 164),Z2646,Z4029⟩⟩,⟨⟨(R u65 Z117 65),Z1041,(R u121 Z2096 121),Z3097⟩,⟨(R u1 Z421 1),(R u57 (R u27 Z1239 27) 57),(R u37 Z2287 37),Z3424⟩,⟨Z599,(R (R (R Z1601 u91 91) u96 96) u127 127),Z2450,Z3899⟩,⟨Z821,(R u101 (R Z1904 u69 69) 101),(R (R Z2698 u100 100) u120 120),Z4084⟩⟩,⟨⟨Z158,(R u21 Z1078 21),Z2158,(R u121 Z3150 121)⟩,⟨Z479,Z1316,Z2332,Z3496⟩,⟨(R u79 (R u78 Z647 78) 79),(R u36 Z1723 36),Z2483,Z3926⟩,⟨Z921,(R u101 Z1940 101),(R u114 Z2797 114),Z4118⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4157,(R u65 Z31 65),(R u65 Z31 65)⟩,Z972,(R u101 Z1998 101),(R (R (R u56 Z2884 56) u64 64) u184 184)⟩,⟨(R u78 Z291 78),(R (R Z1154 u31 31) u151 151),Z2206,(R u63 Z3225 63)⟩,⟨Z509,(R (R Z1445 u91 91) u96 96),(R u78 Z2370 78),Z3661⟩,⟨(R u79 Z759 79),Z1810,(R (R Z2616 u59 59) u179 179),Z4007⟩⟩,⟨⟨(R u65 Z69 65),Z1018,Z2046,(R u121 Z2942 121)⟩,⟨Z392,(R u56 Z1195 56),Z2262,Z3325⟩,⟨(R u79 Z556 79),(R u32 Z1513 32),Z2409,Z3765⟩,⟨(R u32 Z796 32),(R u37 Z1879 37),(R u56 Z2654 56),Z4037⟩⟩,⟨⟨(R u65 Z128 65),(R u85 Z1060 85),(R u121 Z2109 121),(R Z3101 u122 122)⟩,⟨(R u65 Z443 65),(R u57 (R u27 Z1251 27) 57),(R u101 Z2304 101),Z3430⟩,⟨Z607,(R (R (R u32 (R (R Z1631 u28 28) u31 31) 32) u64 64) u160 160),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3905⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 Z1908 37),(R u37 (R u21 Z2719 21) 37),Z4090⟩⟩,⟨⟨Z162,(R u21 Z1085 21),(R Z2168 u122 122),Z3178⟩,⟨(R u78 Z486 78),Z1328,Z2343,Z3506⟩,⟨(R u79 Z657 79),(R Z1737 u50 50),Z2487,Z3931⟩,⟨(R u114 Z925 114),(R u37 Z1959 37),Z2806,Z4124⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4131,(R u1 Z7 1),(R u1 Z7 1)⟩,Z936,(R u37 Z1971 37),(R u63 (R u56 Z2815 56) 63)⟩,⟨Z179,(R u85 Z1108 85),Z2185,Z3186⟩,⟨Z495,(R Z1340 u122 122),(R Z2355 u14 14),Z3524⟩,⟨(R u78 Z706 78),Z1765,(R u114 Z2580 114),Z3938⟩⟩,⟨⟨(R u1 Z38 1),Z990,(R u36 Z2016 36),(R u57 Z2926 57)⟩,⟨(R u79 Z334 79),(R u85 Z1166 85),Z2219,Z3302⟩,⟨Z521,(R u85 Z1478 85),(R u78 Z2375 78),Z3670⟩,⟨(R u79 Z766 79),(R u36 Z1822 36),Z2630,Z4020⟩⟩,⟨⟨(R u1 Z90 1),Z1033,(R u57 Z2067 57),(R u121 Z3028 121)⟩,⟨Z403,(R u56 Z1201 56),(R Z2273 u100 100),Z3355⟩,⟨Z570,Z1533,(R u79 Z2421 79),Z3816⟩,⟨(R u79 (R u78 Z807 78) 79),(R u101 Z1891 101),(R u56 Z2665 56),Z4044⟩⟩,⟨⟨(R u36 Z148 36),(R u85 Z1066 85),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u57 Z3111 57)⟩,⟨Z459,Z1288,(R u101 Z2316 101),Z3471⟩,⟨Z614,(R u37 (R u1 Z1677 1) 37),Z2472,Z3913⟩,⟨Z883,(R u101 Z1933 101),(R u101 (R u85 Z2746 85) 101),Z4097⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4138,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u27 Z945 27),(R u101 Z1985 101),(R (R Z2854 u120 120) u127 127)⟩,⟨(R Z191 u100 100),(R u85 Z1112 85),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3198⟩,⟨Z499,(R (R (R (R (R u27 Z1366 27) u28 28) u31 31) u59 59) u155 155),Z2361,Z3632⟩,⟨(R u78 Z717 78),(R u36 Z1774 36),(R (R u114 Z2591 114) u122 122),Z3991⟩⟩,⟨⟨(R u1 Z45 1),(R (R Z1010 u28 28) u148 148),(R u36 Z2022 36),(R u121 Z2935 121)⟩,⟨(R u79 Z344 79),(R u85 Z1170 85),Z2250,(R (R (R Z3315 u96 96) u120 120) u127 127)⟩,⟨(R Z534 u15 15),(R u85 Z1490 85),(R u63 Z2385 63),Z3747⟩,⟨(R u79 Z773 79),(R (R u36 Z1841 36) u164 164),Z2643,Z4025⟩⟩,⟨⟨(R u1 Z103 1),Z1038,(R u57 Z2080 57),Z3088⟩,⟨(R u1 Z408 1),(R (R Z1230 u96 96) u120 120),(R u37 Z2278 37),Z3417⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u78 Z1545 78),Z2437,Z3866⟩,⟨(R u78 Z814 78),(R u101 Z1896 101),(R u114 Z2677 114),Z4081⟩⟩,⟨⟨Z155,(R u85 (R Z1075 u69 69) 85),Z2152,(R u57 Z3124 57)⟩,⟨Z473,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2325,Z3489⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),(R u101 (R u65 Z1703 65) 101),Z2478,Z3921⟩,⟨(R Z906 u50 50),(R u101 Z1937 101),(R u56 Z2769 56),Z4114⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4151,(R u65 Z25 65),(R u65 Z25 65)⟩,Z959,(R u101 Z1995 101),(R u56 Z2869 56)⟩,⟨(R u78 Z288 78),(R u21 Z1133 21),Z2201,(R Z3207 u122 122)⟩,⟨(R u78 Z503 78),Z1440,Z2367,Z3645⟩,⟨(R u78 Z721 78),Z1791,Z2610,Z3998⟩⟩,⟨⟨(R u65 Z65 65),(R (R Z1015 u28 28) u148 148),(R u56 (R u36 Z2028 36) 56),(R u121 Z2939 121)⟩,⟨Z383,(R u56 Z1189 56),Z2256,Z3321⟩,⟨(R u79 Z545 79),(R u32 Z1504 32),(R u63 Z2394 63),Z3755⟩,⟨Z777,(R u37 Z1873 37),Z2647,Z4031⟩⟩,⟨⟨(R u65 Z118 65),(R u21 Z1044 21),(R u121 Z2100 121),Z3098⟩,⟨(R u65 Z434 65),(R u57 Z1242 57),(R u37 Z2290 37),Z3425⟩,⟨Z600,(R u32 Z1620 32),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3900⟩,⟨(R u21 (R u1 Z836 1) 21),Z1905,Z2700,Z4085⟩⟩,⟨⟨(R u36 Z159 36),(R u21 Z1080 21),(R Z2164 u122 122),(R Z3155 u127 127)⟩,⟨(R Z480 u14 14),Z1317,Z2335,Z3500⟩,⟨(R u79 (R u78 Z648 78) 79),(R u36 Z1725 36),Z2484,Z3927⟩,⟨(R u114 Z922 114),(R u101 Z1941 101),(R u114 Z2798 114),Z4119⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4158,(R u65 Z32 65),(R u65 Z32 65)⟩,Z981,(R u101 Z1999 101),(R (R (R u56 Z2885 56) u64 64) u184 184)⟩,⟨(R u78 Z293 78),(R u85 Z1156 85),Z2211,(R (R (R u63 (R Z3232 u59 59) 63) u64 64) u191 191)⟩,⟨Z512,(R u21 Z1452 21),(R u78 Z2371 78),Z3663⟩,⟨(R u79 Z761 79),Z1811,(R (R Z2618 u59 59) u179 179),Z4008⟩⟩,⟨⟨(R u65 Z70 65),Z1020,Z2052,(R u121 Z2943 121)⟩,⟨Z397,(R u32 Z1196 32),Z2265,Z3326⟩,⟨(R Z562 u91 91),(R u32 Z1515 32),(R u79 Z2412 79),Z3769⟩,⟨(R u32 Z797 32),(R u37 Z1882 37),(R u36 Z2655 36),Z4039⟩⟩,⟨⟨(R u65 Z129 65),(R u85 Z1061 85),Z2112,(R Z3102 u122 122)⟩,⟨(R u65 Z446 65),(R u121 Z1268 121),(R u101 Z2307 101),Z3443⟩,⟨Z610,(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),Z2464,Z3907⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 Z1910 37),(R u37 (R u21 Z2720 21) 37),Z4091⟩⟩,⟨⟨Z172,(R u85 Z1103 85),(R Z2169 u122 122),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z488,(R Z1336 u122 122),Z2346,Z3517⟩,⟨(R u78 Z700 78),(R u114 Z1755 114),Z2488,Z3933⟩,⟨Z926,(R u37 Z1960 37),(R u63 (R u56 Z2811 56) 63),Z4126⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4134,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u27 Z941 27),(R u37 Z1972 37),(R u63 Z2823 63)⟩,⟨Z181,(R u85 Z1109 85),Z2188,Z3187⟩,⟨(R u78 Z496 78),(R (R (R (R (R u27 Z1363 27) u28 28) u31 31) u59 59) u155 155),Z2356,Z3525⟩,⟨(R u78 Z707 78),(R u36 Z1770 36),(R u114 Z2586 114),Z3982⟩⟩,⟨⟨(R u1 Z39 1),Z992,(R u56 (R u36 Z2017 36) 56),(R u57 Z2927 57)⟩,⟨(R u79 Z335 79),(R u85 Z1167 85),Z2220,(R (R (R Z3312 u96 96) u120 120) u127 127)⟩,⟨(R u27 Z522 27),(R u85 Z1481 85),Z2376,Z3703⟩,⟨(R u79 Z770 79),(R u36 Z1831 36),Z2636,Z4021⟩⟩,⟨⟨(R u1 Z91 1),Z1035,(R u57 Z2070 57),(R u121 Z3039 121)⟩,⟨Z404,(R u56 (R u32 Z1202 32) 56),(R Z2274 u100 100),Z3359⟩,⟨Z576,(R u78 Z1536 78),(R u79 Z2426 79),Z3817⟩,⟨(R u79 Z808 79),(R u101 Z1892 101),(R u56 (R u36 Z2666 36) 56),Z4045⟩⟩,⟨⟨Z149,(R u85 Z1068 85),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u57 Z3112 57)⟩,⟨Z462,Z1305,(R u101 Z2317 101),Z3473⟩,⟨Z615,(R u37 (R u1 Z1678 1) 37),Z2474,Z3915⟩,⟨Z894,(R u101 Z1934 101),Z2753,Z4098⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4139,(R u65 Z21 65),(R u65 Z21 65)⟩,Z946,(R u101 Z1986 101),(R (R Z2856 u120 120) u127 127)⟩,⟨(R u78 Z284 78),Z1128,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3199⟩,⟨Z500,Z1434,(R u78 Z2362 78),Z3635⟩,⟨(R u78 Z718 78),(R u36 Z1775 36),(R (R u114 Z2592 114) u122 122),Z3992⟩⟩,⟨⟨(R u65 Z62 65),(R (R Z1011 u28 28) u148 148),(R u56 (R u36 Z2023 36) 56),(R u121 Z2936 121)⟩,⟨(R u79 Z346 79),(R u85 Z1171 85),Z2252,Z3317⟩,⟨(R u79 Z539 79),(R u85 Z1493 85),Z2387,Z3749⟩,⟨(R u79 Z774 79),(R (R (R u36 Z1842 36) u44 44) u164 164),Z2644,Z4027⟩⟩,⟨⟨(R u1 Z104 1),Z1039,Z2086,Z3095⟩,⟨(R u1 Z411 1),(R (R Z1232 u96 96) u120 120),(R u37 Z2281 37),Z3418⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u78 Z1546 78),Z2439,Z3868⟩,⟨(R u78 Z816 78),(R u101 Z1898 101),Z2682,Z4082⟩⟩,⟨⟨(R u36 Z156 36),Z1076,Z2154,(R u121 Z3137 121)⟩,⟨Z474,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2329,Z3491⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u101 (R u65 Z1704 65) 101),Z2480,Z3922⟩,⟨(R Z908 u50 50),(R u101 Z1938 101),(R Z2778 u50 50),Z4115⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4152,(R u65 Z26 65),(R u65 Z26 65)⟩,Z968,(R u101 Z1996 101),(R (R (R u56 Z2880 56) u64 64) u184 184)⟩,⟨Z289,(R u21 Z1141 21),Z2204,(R Z3209 u122 122)⟩,⟨(R u78 Z504 78),(R (R Z1441 u91 91) u96 96),(R u78 Z2368 78),Z3649⟩,⟨(R u78 Z723 78),Z1808,Z2613,Z4000⟩⟩,⟨⟨(R u65 Z67 65),Z1016,(R u36 Z2029 36),(R u121 Z2940 121)⟩,⟨Z386,(R u56 (R u32 Z1191 32) 56),Z2259,Z3322⟩,⟨Z547,Z1507,(R u63 Z2399 63),Z3756⟩,⟨(R u32 Z794 32),(R u37 Z1874 37),(R u56 Z2652 56),Z4032⟩⟩,⟨⟨(R u65 Z126 65),(R u21 Z1046 21),(R u121 Z2102 121),(R Z3099 u122 122)⟩,⟨(R u65 Z437 65),(R u57 Z1245 57),(R u37 Z2291 37),Z3427⟩,⟨Z601,(R (R (R u32 (R (R Z1628 u28 28) u31 31) 32) u64 64) u160 160),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3901⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1906 37),(R u37 (R u21 Z2710 21) 37),Z4086⟩⟩,⟨⟨(R u36 Z160 36),(R u21 Z1081 21),(R Z2166 u122 122),Z3158⟩,⟨(R Z481 u14 14),Z1325,Z2340,Z3501⟩,⟨(R u78 Z651 78),(R u36 Z1727 36),Z2485,Z3929⟩,⟨Z923,Z1957,Z2799,Z4121⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4159,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z983 u91 91),(R u101 Z2000 101),(R u57 Z2923 57)⟩,⟨(R Z296 u69 69),(R u85 Z1157 85),Z2214,(R (R (R u63 (R (R Z3233 u31 31) u59 59) 63) u64 64) u191 191)⟩,⟨(R u27 Z515 27),(R u21 Z1456 21),Z2372,Z3665⟩,⟨(R u79 Z763 79),(R Z1813 u100 100),(R (R Z2619 u59 59) u179 179),Z4012⟩⟩,⟨⟨(R u65 Z71 65),Z1022,(R (R Z2058 u100 100) u120 120),(R u121 Z2944 121)⟩,⟨Z400,(R u56 (R u32 Z1197 32) 56),Z2268,Z3327⟩,⟨Z565,Z1518,Z2413,Z3773⟩,⟨(R (R Z799 u14 14) u15 15),(R u37 (R Z1888 u5 5) 37),Z2656,Z4040⟩⟩,⟨⟨(R u65 Z130 65),(R u85 Z1062 85),Z2117,(R Z3104 u122 122)⟩,⟨(R u65 Z449 65),(R u121 Z1271 121),(R u101 Z2310 101),Z3447⟩,⟨Z611,Z1659,Z2466,Z3908⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 Z1911 37),(R u101 (R u85 Z2736 85) 101),Z4092⟩⟩,⟨⟨Z173,(R u85 Z1104 85),Z2170,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z489,(R Z1337 u122 122),(R Z2351 u14 14),Z3519⟩,⟨(R u78 Z702 78),(R u114 Z1757 114),(R Z2511 u50 50),Z3934⟩,⟨(R u114 Z927 114),(R u37 Z1961 37),(R u56 Z2812 56),Z4127⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
