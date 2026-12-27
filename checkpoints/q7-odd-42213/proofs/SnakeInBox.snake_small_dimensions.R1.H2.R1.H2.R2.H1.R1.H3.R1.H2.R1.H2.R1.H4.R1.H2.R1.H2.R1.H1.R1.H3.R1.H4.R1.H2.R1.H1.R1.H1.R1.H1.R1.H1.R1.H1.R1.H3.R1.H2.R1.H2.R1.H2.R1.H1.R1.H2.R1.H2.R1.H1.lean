import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s2676384 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 11275165736) (lf 57349) (lf 57349)) (lf 483375) (lf 15101206733) (lf 139104127525053)) (node (lf 11611021453) (lf 12282405043) (lf 12839492374438441861196) (lf 3244331)) (node (lf 14698143899) (lf 16845856923) (lf 13134568224772871192612) (lf 3424599)) (node (lf 88255274378863047984037892) (lf 5436383241) (lf 17248919729) (lf 3359103))) (node (node (node (lf 4630585349) (lf 123157516910646) (lf 4630585349) (lf 4630585349)) (lf 7315234853) (lf 186923151409220) (lf 3187075)) (node (lf 7674566190327676371080) (lf 103915996881045) (lf 6376054863) (lf 3359031)) (node (lf 990895282853200020) (lf 16980091053) (lf 127008828350631) (lf 3473761)) (node (lf 30239724216359) (lf 1925327) (lf 2023651) (lf 9664552976))) (node (node (node (lf 2617434119) (lf 126458199326806) (lf 2617434119) (lf 2617434119)) (lf 11142328842871013425166) (lf 9076798002144061571270) (lf 3547567)) (node (lf 12147925139) (lf 105015777091735) (lf 1585320401457348688) (lf 3473729)) (node (lf 8191210140627843104918) (lf 1859779) (lf 2056427) (lf 3506535)) (node (lf 100617059360903) (lf 14832738501) (lf 2039929) (lf 16644292728))) (node (node (node (lf 1140924421) (lf 15435915366) (lf 1140924421) (lf 1140924421)) (lf 3288670225) (lf 14967087323) (lf 3326235)) (node (lf 118208171532423) (lf 136901614280873) (lf 8302034753247350751392) (lf 3260747)) (node (lf 417827) (lf 6912925767) (lf 1957999) (lf 3375481)) (node (lf 1333091880732491784) (lf 14966972615) (lf 1024123) (lf 15435874339)))) (node (node (node (node (lf 1106053) (lf 100067638165556) (lf 1106053) (lf 1106053)) (lf 1532077) (lf 1008921229322190992) (lf 1139548160517701820)) (node (lf 87420906365063) (lf 12282388627) (lf 139103322218701) (lf 3178801)) (node (lf 981886983952621714) (lf 8389107771) (lf 125909249589412) (lf 3178845)) (node (lf 125905692598437) (lf 180325276237832) (lf 130857723101360) (lf 3506559))) (node (node (node (lf 10000343173) (lf 15772074038) (lf 10000343173) (lf 10000343173)) (lf 15906250925) (lf 1761367) (lf 3260675)) (node (lf 7674638256168252833928) (lf 846776247694688404) (lf 123710025162959) (lf 3506487)) (node (lf 88521357615255) (lf 105015844192430) (lf 1071983720075411622) (lf 3228003)) (node (lf 56627600613383) (lf 1679437) (lf 2056403) (lf 1294371))) (node (node (node (lf 11208302727) (lf 138552827412566) (lf 11208302727) (lf 11208302727)) (lf 16040468655) (lf 9076798002144061472918) (lf 3326221)) (node (lf 3691175955) (lf 105015642742935) (lf 1585320401457250336) (lf 3211591)) (node (lf 1318945) (lf 827461) (lf 13429720636300764741676) (lf 3309933)) (node (lf 6715398561535624495238) (lf 15906480269) (lf 3080313) (lf 12080021539))) (node (node (node (lf 2751602697) (lf 16643981419) (lf 2751602697) (lf 2751602697)) (lf 97318390276241) (lf 16846151899) (lf 3326245)) (node (lf 963857191810515078) (lf 136351858458792) (lf 9445746396616225063072) (lf 3178833)) (node (lf 1466531) (lf 56630687883271) (lf 13503516619794991923246) (lf 3473785)) (node (lf 97318121824393) (lf 16040714383) (lf 1007675) (lf 1925283)))) (node (node (node (node (lf 1204359) (lf 125356405981236) (lf 1204359) (lf 1204359)) (lf 1925307) (lf 679955) (lf 25636585566)) (node (lf 113811198828687) (lf 1387141674136125476) (lf 1135030266232520908) (lf 3277107)) (node (lf 12684845197) (lf 8389107757) (lf 61029808365607) (lf 3211615)) (node (lf 99517413499013) (lf 745551) (lf 1007715) (lf 92368640737296))) (node (node (node (lf 13221601413) (lf 15033983072) (lf 13221601413) (lf 13221601413)) (lf 15906349229) (lf 1540282755446358038) (lf 3350935)) (node (lf 5570224147) (lf 170427993702438) (lf 122609976598687) (lf 3440955)) (node (lf 87421577519247) (lf 4094042145) (lf 1925227) (lf 3424613)) (node (lf 88859811084653856798556166) (lf 5436448781) (lf 1728691) (lf 12215107638))) (node (node (node (lf 11208417415) (lf 15772418144) (lf 11208417415) (lf 11208417415)) (lf 12819226767) (lf 16644776150) (lf 3326231)) (node (lf 5838921751) (lf 9076653869361651925158) (lf 123709890961617) (lf 3408201)) (node (lf 6509830161) (lf 5167947781) (lf 15906676909) (lf 3309935)) (node (lf 26940786663461) (lf 6376005711) (lf 136905775325369) (lf 1597475))) (node (node (node (lf 92918464454791) (lf 138555109113976) (lf 92918464454791) (lf 92918464454791)) (lf 797232803100295312) (lf 1810525) (lf 3326247)) (node (lf 2214780937) (lf 11585104750433446281242) (lf 15504023779) (lf 3375445)) (node (lf 55528357437477) (lf 127007486173319) (lf 131407143362735) (lf 3219847)) (node (lf 6789194545579406164104) (lf 6510223437) (lf 1135045110511911098) (lf 16912769148)))) (node (node (node (node (lf 1597587) (lf 136351522422836) (lf 1597587) (lf 1597587)) (lf 4094042157) (lf 14430134419) (lf 17249050849)) (node (lf 114908697059469) (lf 103916265447603) (lf 53332690001999) (lf 3424565)) (node (lf 14832607381) (lf 16980091067) (lf 1612345298024710182) (lf 3342687)) (node (lf 6641602578041397330052) (lf 1794253) (lf 811059) (lf 117657408552976))) (node (node (node (lf 1105927) (lf 16644595832) (lf 1105927) (lf 1105927)) (lf 3288719399) (lf 122610110881991) (lf 3482023)) (node (lf 10403111059) (lf 1396146124410372118) (lf 53332690051153) (lf 3350935)) (node (lf 122608365592727) (lf 175925887369248) (lf 1007723) (lf 3359079)) (node (lf 127005338443943) (lf 100344827939109294114897932) (lf 16712130743) (lf 15302115428))) (node (node (node (lf 1122313) (lf 15301697636) (lf 1122313) (lf 1122313)) (lf 1450033) (lf 8255152219) (lf 3473689)) (node (lf 100615985488019) (lf 9076653868811560468630) (lf 141302345441489) (lf 3539273)) (node (lf 15100813457) (lf 125357547602052) (lf 139104127590605) (lf 3391859)) (node (lf 10920688686960707141640) (lf 7449862223) (lf 1153058410315055288) (lf 15033172003))) (node (node (lf 1207006484530069517) (lf 3557187603) (lf 6510321741) (lf 3457321)) (node (lf 18790744072) (lf 12819325107) (lf 55531981545509) (lf 3490133)) (node (lf 55528894341157) (lf 1035945575395639430) (lf 16040960177) (lf 3441021)) (node (lf 828759099802173576) (lf 12396644407632502292496) (lf 1711436586065690684) (lf 117659019165736))))) (node (node (node (node (node (lf 155653) (lf 15771959336) (lf 155653) (lf 155653)) (lf 876603) (lf 123709085556881) (lf 1153060609606910172)) (node (lf 13758505101) (lf 12550840499) (lf 139103322218715) (lf 3309867)) (node (lf 14698111123) (lf 9224227824150620029082) (lf 1603340847750348836) (lf 3473751)) (node (lf 88255274414894044026257412) (lf 180325276237892) (lf 17248690353) (lf 3383707))) (node (node (node (lf 4630814725) (lf 125356540198966) (lf 4630814725) (lf 4630814725)) (lf 7315365933) (lf 22817767506) (lf 3195139)) (node (lf 7674638247921714299016) (lf 846777897163571364) (lf 12913153249393756520526) (lf 3408183)) (node (lf 990895282853200012) (lf 1135011022429913260) (lf 131407143297191) (lf 3490145)) (node (lf 56628003282983) (lf 1794243) (lf 2023635) (lf 15771762704))) (node (node (node (lf 4764917767) (lf 14362173526) (lf 4764917767) (lf 4764917767)) (lf 11879702695) (lf 8191327264458147414166) (lf 3383707)) (node (lf 12147925125) (lf 101717107859607) (lf 12986944728738600452128) (lf 3506497)) (node (lf 8191210140627843104910) (lf 1613893) (lf 1941613) (lf 3539303)) (node (lf 127005875364007) (lf 15906480325) (lf 3080313) (lf 16912728188))) (node (node (node (lf 2751537157) (lf 15772467302) (lf 2751537157) (lf 2751537157)) (lf 11215841098488869093392) (lf 14832853203) (lf 3178789)) (node (lf 118209782210711) (lf 101717040857256) (lf 9445746397716005191840) (lf 3293515)) (node (lf 811043) (lf 5839052807) (lf 7449927759) (lf 3408249)) (node (lf 97318121824421) (lf 16040714439) (lf 8389615707) (lf 15436374118)))) (node (node (node (node (lf 1204357) (lf 13087703092) (lf 1204357) (lf 1204357)) (lf 1925293) (lf 1728595) (lf 1153060608667254972)) (node (lf 96217938927759) (lf 12550824083) (lf 15101305037) (lf 3211569)) (node (lf 12684894363) (lf 68723570860085) (lf 1062975421309026468) (lf 3277149)) (node (lf 99517145063557) (lf 180325276221448) (lf 1153052362329948336) (lf 3539327))) (node (node (node (lf 11074084997) (lf 136351656640566) (lf 11074084997) (lf 11074084997)) (lf 12684992677) (lf 52232641470535) (lf 3293443)) (node (lf 1204243) (lf 846777897163456660) (lf 123710025162911) (lf 3522871)) (node (lf 122606352326811) (lf 105015844192414) (lf 1108012517094375590) (lf 3342691)) (node (lf 56628540203047) (lf 5436448837) (lf 2056371) (lf 1335454))) (node (node (node (lf 13355786375) (lf 125359358771296) (lf 13355786375) (lf 13355786375)) (lf 12819226791) (lf 9076798001593970114710) (lf 3227927)) (node (lf 5838659603) (lf 135802505322663) (lf 1585320401323032608) (lf 3227975)) (node (lf 270353) (lf 565253) (lf 13429788191944845393964) (lf 3342701)) (node (lf 8486285992611741450374) (lf 8707854109071898083468) (lf 3080313) (lf 12080930868))) (node (node (node (lf 139273) (lf 16644923512) (lf 139273) (lf 139273)) (lf 11879686313) (lf 14698569883) (lf 3211559)) (node (lf 963870386419851410) (lf 1531963) (lf 1859683) (lf 3211601)) (node (lf 1859747) (lf 12027736550504854511622) (lf 16040911055) (lf 3506553)) (node (lf 101716168335497) (lf 8781650092566125265038) (lf 16980599003) (lf 16643981347)))) (node (node (node (node (lf 1335431) (lf 126455917625396) (lf 1335431) (lf 1335431)) (lf 1053944579064430754) (lf 6107619411) (lf 25636487262)) (node (lf 927837190414786694) (lf 169328817643570) (lf 1826911) (lf 3309875)) (node (lf 14832328845) (lf 11658900734477227950124) (lf 61029808136231) (lf 3277151)) (node (lf 125906229502117) (lf 1486246157188972620) (lf 1007699) (lf 98965710602256))) (node (node (node (lf 11074183301) (lf 15302418532) (lf 11074183301) (lf 11074183301)) (lf 15906218125) (lf 1540278906820018198) (lf 3416479)) (node (lf 10134659219) (lf 170427993702422) (lf 1008928926708973774) (lf 3178813)) (node (lf 105014032031887) (lf 21475328048) (lf 893035) (lf 3457381)) (node (lf 88859811120685952352403462) (lf 6241755205) (lf 1126035161941164210) (lf 1597598))) (node (node (node (lf 13355901063) (lf 136354475212896) (lf 13355901063) (lf 13355901063)) (lf 16040583343) (lf 16644833497) (lf 3375385)) (node (lf 47832446984211) (lf 9076653869361651925142) (lf 123709890961569) (lf 3424585)) (node (lf 10805829777) (lf 6778560517) (lf 16980484301) (lf 3342703)) (node (lf 22542605918217) (lf 7449747535) (lf 141303956054201) (lf 1597603))) (node (node (lf 92918464454789) (lf 1466419) (lf 6510321755) (lf 3375401)) (node (lf 18790744086) (lf 12819341499) (lf 8634112179769926238370) (lf 3391829)) (node (lf 29139809902597) (lf 127008023044231) (lf 1076488969238724782) (lf 3375485)) (node (lf 828759099802173604) (lf 5436448785) (lf 2072701) (lf 98967321215016)))) (node (node (node (node (lf 873787397950718084) (lf 138550545711156) (lf 873787397950718084) (lf 873787397950718084)) (lf 3288702989) (lf 14698569875) (lf 17249018081)) (node (lf 114908697059465) (lf 101716973740197) (lf 6510338135) (lf 3473717)) (node (lf 14832607373) (lf 12685058221) (lf 1612349146650951718) (lf 3375457)) (node (lf 8412526040113757855906) (lf 1925325) (lf 679987) (lf 123154966773776))) (node (node (node (lf 1543577607) (lf 16913031292) (lf 1543577607) (lf 1543577607)) (lf 7449485359) (lf 119311441649815) (lf 3490053)) (node (lf 14161207443) (lf 101717107957927) (lf 53332690051105) (lf 3375425)) (node (lf 122608365592719) (lf 1614019) (lf 1941739) (lf 3408231)) (node (lf 100616656707719) (lf 14027432133) (lf 16577781975) (lf 15436333158))) (node (node (node (lf 2751537159) (lf 15772450916) (lf 2751537159) (lf 2751537159)) (lf 3288719401) (lf 6376087635) (lf 3490073)) (node (lf 118208171532435) (lf 101717107974313) (lf 123709622460577) (lf 3162443)) (node (lf 1335331) (lf 1630279) (lf 139104127590573) (lf 3506547)) (node (lf 1333091880732508196) (lf 14027448519) (lf 136905708208312) (lf 15033720928))) (node (node (lf 9731940485) (lf 3959873587) (lf 8389402717) (lf 3522857)) (node (lf 155037179535378) (lf 12819325083) (lf 1603340847750594628) (lf 3539285)) (node (lf 55528894275589) (lf 5436399685) (lf 17248936145) (lf 3473789)) (node (lf 828759099802157192) (lf 15101206735) (lf 1711436586065559612) (lf 123156577386536))))) (node (node (node (node (node (lf 155655) (lf 136350717116456) (lf 155655) (lf 155655)) (lf 10994736881380318609442) (lf 14027432081) (lf 1153060609606910140)) (node (lf 13758472325) (lf 12148170899) (lf 15101305051) (lf 3326251)) (node (lf 120407194820755) (lf 1548349) (lf 129757741859012) (lf 3490135)) (node (lf 99517413531813) (lf 1477224662940811272) (lf 140753462198480) (lf 3408255))) (node (node (node (lf 9592613182895642705925) (lf 126456051843126) (lf 9592613182895642705925) (lf 9592613182895642705925)) (lf 11879686309) (lf 22817685572) (lf 3227907)) (node (lf 7674638256168252850316) (lf 846777897163571348) (lf 123710025195735) (lf 3424567)) (node (lf 990895282450497676) (lf 105015911309471) (lf 1108016365720846534) (lf 3514795)) (node (lf 30239321546759) (lf 1925339) (lf 2023603) (lf 136349106503696))) (node (node (node (lf 4765048839) (lf 15772336214) (lf 4765048839) (lf 4765048839)) (lf 12819243183) (lf 9076798002144061571222) (lf 3195149)) (node (lf 98966046916740) (lf 135802102669463) (lf 1585320401457348640) (lf 3522881)) (node (lf 8191210140627843072142) (lf 630853) (lf 68726792429645) (lf 3178861)) (node (lf 127005338427527) (lf 13758931085) (lf 3080313) (lf 11274616867))) (node (node (node (lf 73733) (lf 136354877866086) (lf 73733) (lf 73733)) (lf 11879702697) (lf 14832853147) (lf 3227941)) (node (lf 118209782145159) (lf 136351858475188) (lf 9445746397716005126304) (lf 3342667)) (node (lf 1351843) (lf 6912794631) (lf 7449927727) (lf 3424633)) (node (lf 101716168335525) (lf 13893165199) (lf 8389615675) (lf 1925155)))) (node (node (node (node (lf 1335429) (lf 117659824472116) (lf 1335429) (lf 1335429)) (lf 1532079) (lf 712787) (lf 210014909087838)) (node (lf 113810124972175) (lf 1482805) (lf 16980386013) (lf 3309873)) (node (lf 10403094669) (lf 4094074925) (lf 129757741613220) (lf 3293533)) (node (lf 125906229469349) (lf 647245) (lf 140753461969072) (lf 10604380176))) (node (node (node (lf 13221568645) (lf 138550679928886) (lf 13221568645) (lf 13221568645)) (lf 11611185293) (lf 52232641372183) (lf 3318163)) (node (lf 1812127763) (lf 1499191) (lf 123710025097375) (lf 3359035)) (node (lf 88521357582479) (lf 105015844126878) (lf 1108016365720617126) (lf 3375461)) (node (lf 56628540137479) (lf 6241787981) (lf 1859795) (lf 11275583528))) (node (node (node (lf 11208351879) (lf 126458870415456) (lf 11208351879) (lf 11208351879)) (lf 11745419407) (lf 136904298930391) (lf 3277079)) (node (lf 3691175943) (lf 135801968320663) (lf 123710025179345) (lf 3260743)) (node (lf 6509830161) (lf 6778560517) (lf 16980484325) (lf 3211631)) (node (lf 8486322024707295297670) (lf 1695823) (lf 3080313) (lf 12214255651))) (node (node (node (lf 2751602697) (lf 16912449643) (lf 2751602697) (lf 2751602697)) (lf 11879686289) (lf 16846119067) (lf 3227943)) (node (lf 963870385950048390) (lf 4094124083) (lf 6913040483) (lf 3293521)) (node (lf 1351717) (lf 127008023109831) (lf 16040911023) (lf 3539321)) (node (lf 101716705222821) (lf 1712209) (lf 16980598971) (lf 16644333688)))) (node (node (node (node (lf 1597575) (lf 12080472116) (lf 1597575) (lf 1597575)) (lf 1417261) (lf 5839151123) (lf 17249050873)) (node (lf 1187857) (lf 169328347856932) (lf 53332690034775) (lf 3375413)) (node (lf 12684796045) (lf 12685107381) (lf 1612349146651181126) (lf 3293535)) (node (lf 125905692565637) (lf 1695949) (lf 1007667) (lf 100065222246416))) (node (node (node (lf 13221666949) (lf 15436636262) (lf 13221666949) (lf 13221666949)) (lf 8707709976289488437388) (lf 1540282755446259734) (lf 3449251)) (node (lf 10403094675) (lf 1396146124410372118) (lf 1008928926708908190) (lf 3244349)) (node (lf 122608365592731) (lf 21475328032) (lf 909419) (lf 3506533)) (node (lf 100617059377319) (lf 7315497029) (lf 16712130791) (lf 14362591318))) (node (node (node (lf 13356032135) (lf 138553498501216) (lf 13356032135) (lf 13356032135)) (lf 16040452239) (lf 1794139) (lf 3408153)) (node (lf 47832446984199) (lf 9076626847213796245654) (lf 141302345474257) (lf 3457353)) (node (lf 15100813471) (lf 125907840311429) (lf 16980484269) (lf 3482023)) (node (lf 26940786663433) (lf 6375989319) (lf 140754200477912) (lf 14362001443))) (node (node (lf 79174032212100) (lf 3691421747) (lf 68725987057755) (lf 3408169)) (node (lf 18790662152) (lf 12685107355) (lf 1876069) (lf 3424597)) (node (lf 55528894308389) (lf 963883583311200390) (lf 17248936173) (lf 3391869)) (node (lf 792726454291169416) (lf 53331750395921) (lf 68726792364093) (lf 100066832859176)))) (node (node (node (node (lf 1089541) (lf 13087719478) (lf 1089541) (lf 1089541)) (lf 7315267629) (lf 981902380672499858) (lf 141304157634784)) (node (lf 114908697043081) (lf 103916265447589) (lf 6510338127) (lf 3506485)) (node (lf 846764701211852940) (lf 139100905971885) (lf 131407143526599) (lf 3408225)) (node (lf 8412490009117514285188) (lf 1695939) (lf 1666398938913718322) (lf 125353990062096))) (node (node (node (lf 2617319431) (lf 123159664394326) (lf 2617319431) (lf 2617319431)) (lf 3154436111) (lf 118211661586583) (lf 3514795)) (node (lf 14161240211) (lf 101717107957911) (lf 53332689952801) (lf 3408193)) (node (lf 7010483411371519295630) (lf 1630403) (lf 1958123) (lf 3424615)) (node (lf 127005875314855) (lf 14832771277) (lf 16577781943) (lf 1294443))) (node (node (node (lf 73735) (lf 136354743648356) (lf 73735) (lf 73735)) (lf 3288703017) (lf 8255168603) (lf 3522841)) (node (lf 118209782145171) (lf 136901614297269) (lf 141302345375905) (lf 3195211)) (node (lf 303139) (lf 5839118407) (lf 139104127393965) (lf 3539315)) (node (lf 1333088032240467976) (lf 14966989007) (lf 140754200232120) (lf 15301640227))) (node (node (lf 95117487743109) (lf 3691405331) (lf 68725987057741) (lf 3162411)) (node (lf 10671579283) (lf 16845889723) (lf 1603340847750594596) (lf 3359063)) (node (lf 88253503491431971867082756) (lf 4765294601) (lf 17248936113) (lf 3506557)) (node (lf 385069) (lf 123709085573265) (lf 14020088513050138345532) (lf 125355600674856))))) (node (node (node (node (node (lf 1161947396767268868) (lf 138549740404776) (lf 1161947396767268868) (lf 1161947396767268868)) (lf 1433773) (lf 15101206673) (lf 1153060609606779068)) (node (lf 13758734477) (lf 12550856883) (lf 16980353243) (lf 3457327)) (node (lf 120409073901723) (lf 4094124085) (lf 129757741858980) (lf 3539287)) (node (lf 95119098552453) (lf 180324605132808) (lf 140753462198448) (lf 3441023))) (node (node (node (lf 9463472261) (lf 12214689846) (lf 9463472261) (lf 9463472261)) (lf 12685025453) (lf 22817767492) (lf 3252619)) (node (lf 7674638256168252850312) (lf 828761849185206420) (lf 123710025195679) (lf 3473719)) (node (lf 990895282853150860) (lf 105015642808479) (lf 1108016365720846502) (lf 3539297)) (node (lf 56628540153895) (lf 1053962173398220994) (lf 2056419) (lf 138548129792016))) (node (node (node (lf 10134560903) (lf 136353804124246) (lf 10134560903) (lf 10134560903)) (lf 11879702671) (lf 9076770979996205891734) (lf 3293453)) (node (lf 1237015) (lf 105015642841255) (lf 12986944728738600452128) (lf 3547567)) (node (lf 8191210140077751713934) (lf 6778626117) (lf 68726792429613) (lf 3244397)) (node (lf 127005875298439) (lf 15906611405) (lf 3080313) (lf 11275624488))) (node (node (node (lf 2751537157) (lf 138553901154406) (lf 2751537157) (lf 2751537157)) (lf 11879702673) (lf 14967070931) (lf 3309861)) (node (lf 819742003734659206) (lf 136351858475176) (lf 9445746397715736690848) (lf 3391821)) (node (lf 1368227) (lf 56630687948871) (lf 7449731119) (lf 3449251)) (node (lf 101716705222823) (lf 16040845519) (lf 1007707) (lf 1335403)))) (node (node (node (node (lf 1597573) (lf 123157382692916) (lf 1597573) (lf 1597573)) (lf 1925295) (lf 745555) (lf 25636585582)) (node (lf 113810124955783) (lf 33538661834789) (lf 16980353229) (lf 3326257)) (node (lf 14832328853) (lf 8389107765) (lf 1892455) (lf 3342685)) (node (lf 125905424130181) (lf 745549) (lf 140753327751344) (lf 10939924496))) (node (node (node (lf 11074117765) (lf 14362894422) (lf 11074117765) (lf 11074117765)) (lf 15906218149) (lf 1540282755446358086) (lf 3326211)) (node (lf 3422740499) (lf 30239992635415) (lf 122610245099679) (lf 3391803)) (node (lf 105014166282391) (lf 105015575691422) (lf 9076870067985174806694) (lf 3391845)) (node (lf 88858040197222780681601030) (lf 7315529805) (lf 1859763) (lf 12080889908))) (node (node (node (lf 13355835527) (lf 15033262176) (lf 13355835527) (lf 13355835527)) (lf 16040452263) (lf 15034163414) (lf 3293463)) (node (lf 5838659591) (lf 7010591510958326464662) (lf 141302345490641) (lf 3375433)) (node (lf 794657) (lf 6778626117) (lf 15906676941) (lf 3285391)) (node (lf 1384489) (lf 5436465223) (lf 141303956299961) (lf 12215148598))) (node (node (node (lf 335881) (lf 16913358972) (lf 335881) (lf 335881)) (lf 11879653521) (lf 9224371956933029675162) (lf 3309863)) (node (lf 963870386419851398) (lf 8254890043) (lf 13060772241828668530722) (lf 3342673)) (node (lf 29140078370853) (lf 118211393151111) (lf 16040714415) (lf 3187075)) (node (lf 101716168319113) (lf 6510223439) (lf 16846119099) (lf 16912449571)))) (node (node (node (node (lf 1335443) (lf 15772057652) (lf 1335443) (lf 1335443)) (lf 3288703013) (lf 14698602707) (lf 141304224751841)) (node (lf 44533509529617) (lf 169328817643556) (lf 6510338139) (lf 3391797)) (node (lf 14832279693) (lf 139100906021045) (lf 1612349146651181094) (lf 3318163)) (node (lf 125906229436549) (lf 1679555) (lf 811091) (lf 13087408144))) (node (node (node (lf 13221798021) (lf 1597547) (lf 13221798021) (lf 13221798021)) (lf 1433647) (lf 119311441748167) (lf 3457285)) (node (lf 14161191059) (lf 170427993604118) (lf 1843297) (lf 3309885)) (node (lf 105014031999119) (lf 21475229728) (lf 876643) (lf 3539301)) (node (lf 96218610196615) (lf 7315628109) (lf 16712130775) (lf 15033679968))) (node (node (node (lf 7305658333200028598407) (lf 126459138850916) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 8781505959783715618958) (lf 6376104027) (lf 3424537)) (node (lf 10256777044238822162438) (lf 9076653869361651826838) (lf 123709890896033) (lf 3490121)) (node (lf 123705863954577) (lf 112163408068740) (lf 15906480301) (lf 3359091)) (node (lf 26940786647049) (lf 7449731143) (lf 140754200477880) (lf 14362632278))) (node (node (lf 92368171745412) (lf 3959857203) (lf 8389369947) (lf 3424553)) (node (lf 153933775552520) (lf 16845873339) (lf 59930162520101) (lf 3473749)) (node (lf 55528088969221) (lf 1035941177349128326) (lf 16040960209) (lf 3416479)) (node (lf 828755251310133384) (lf 6510223377) (lf 1711436586065690716) (lf 13087604776)))) (node (node (node (node (lf 2483101701) (lf 117659958689846) (lf 2483101701) (lf 2483101701)) (lf 4094009381) (lf 6241804357) (lf 3162371)) (node (lf 6493974569610265067656) (lf 101716973625493) (lf 6376087639) (lf 3522869)) (node (lf 990879889287708812) (lf 16980091061) (lf 131407143526567) (lf 3440993)) (node (lf 1368103) (lf 1794255) (lf 2056439) (lf 126453501706256))) (node (node (node (lf 4764803079) (lf 125358687682646) (lf 4764803079) (lf 4764803079)) (lf 7449468967) (lf 122609976533143) (lf 3522821)) (node (lf 7748434236364146507923) (lf 105015777091751) (lf 53332555735073) (lf 3440961)) (node (lf 8191075032088930599054) (lf 1728707) (lf 1925347) (lf 3457383)) (node (lf 127004935774343) (lf 15906513101) (lf 16577650871) (lf 1925278))) (node (node (node (lf 2751537159) (lf 138553766936676) (lf 2751537159) (lf 2751537159)) (lf 3288702993) (lf 6376087579) (lf 3162395)) (node (lf 100615985488007) (lf 136901614297257) (lf 9445746397716005191888) (lf 3244363)) (node (lf 319523) (lf 6912860231) (lf 9298226494919463764140) (lf 3252619)) (node (lf 1333091880732508168) (lf 16040730831) (lf 2056315) (lf 15302156388))) (node (node (lf 112709673787525) (lf 92484965266054652776169490) (lf 8389369933) (lf 3195179)) (node (lf 12550660251) (lf 12550824091) (lf 1603336999258325028) (lf 3408215)) (node (lf 88255274414894044227608610) (lf 5436399625) (lf 17248919761) (lf 3539325)) (node (lf 483373) (lf 14027448465) (lf 1711436585126035516) (lf 126455112319016))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xb5a439c361085d 0x1c7a167c2cf0b4a 0x131416bc6570ece 0x64418d82aa90eb) (w 0xa0416948778186 0x30c0c582aa90f3 0x21f62f0861090f7 0x47243fc40d0861)) (q (w 0x1082440c22b045a 0x22162fb88838b26 0xfaa443c5930c21 0x424256814500a6) (w 0x222610682450492 0x10d2445c7770e5d 0x3dc32986430dfa 0x223e13a8292911b))) (q (q (w 0x1b3c448c7830df9 0x22563c186a09127 0x3cc15988978ca6 0x1ddc3ba489984ea) (w 0x17dc44ec71d1137 0x151423e889f898a 0xf141e081249143 0x16c03180069147)) (q (w 0x16942d78526914b 0x22a606880f2914f 0xaca455c8910ca5 0x1aa4456c6110b2a) (w 0x1c1431a863d0f0e 0x129c1d348af8e02 0x166c21848b1895a 0x22d613a82b29167)))) (q (q (q (w 0x22de14582890651 0xdda45cc40d0845 0x22ee22184450b76 0x1dcc45ec7830f01) (w 0x3f4060811c917f 0x110c2d184489183 0x190c3c086128887 0x206c2a688108893)) (q (w 0x23162cf86029187 0x1d82463c4ed0a29 0x23262e387810f06 0x232e31a87650b91) (w 0x1e0c37848cd8e3e 0x1ddc35e48cf8dfa 0x234e3b886dc91a3 0x1e0446ac7830e35))) (q (q (w 0x109246cc4c911af 0x1d5c2ce48db919e 0x1e0430847578c86 0x1a6246ec6bb0c86) (w 0x1d5438148df8ece 0x225434a48e18e7e 0x23962cb84fe91c7 0x1c74473c7770de5)) (q (w 0x23ae2a6850491d3 0x10bc46ac8d50df9 0x23be224871a91db 0x1b0c478c7250e45) (w 0x23d6468869691e7 0x1bd247bc5e10c19 0x1a7414a48f98ece 0x111247dc6f90c7a))))) (q (q (q (q (w 0x164c30648fd8956 0x240631e878891ff 0x18cc481c71d0995 0x1d8c2e449058de6) (w 0x1bcc484c633120f 0x243620684251217 0x84a487c5e10c1d 0x5940c2818d10b6)) (q (w 0x244e0df80569223 0x1afa48ac7830d75 0xcda465c3371196 0x245e3c086430d76) (w 0x225435d49198c1e 0x247619b82b11237 0xa9248fc1850425 0x242434b49218b4a))) (q (q (w 0x248e13a82951213 0x8f41584925803e 0x249e35082b0847b 0x182a494c2750529) (w 0x18b4327492b8a9a 0x1a0c38b86e28c5b 0x1762327c2050726 0x6ec16a492d8b6e)) (q (w 0x24c62dc85d8925f 0x181a499c2850549 0x18c43424935860a 0x1ddc3b14685840a) (w 0x221c21749378d2e 0x24ee2cc84fe9273 0x192a49ec31f0c0d 0x1afc19b464b8ebe)))) (q (q (q (w 0x19463188650927f 0x1a5a4a0c2250425 0x20e400d49438eee 0x154c30548398fda) (w 0x1a724a3c48f128b 0x10924a4c6f90e4a 0x1d5437b48fb91f6 0x13fc212894b8e66)) (q (w 0x6f42de852c929b 0x254618f82a4929f 0x25424a9c1b5059d 0x24543c049518502) (w 0x245e48b8612922b 0x1be2482c905084d 0xb842eb49558e4a 0x25662a1860a92af))) (q (q (w 0x1afc4adc7670ec9 0x257e473876292bb 0x184239cc7830e71 0x15342c249618bce) (w 0x168c2d882d492c7 0x259e2ca861092cb 0xb524b4c5eb08dd 0x121c1d3496b84e6)) (q (w 0x25be2cd842492db 0x7e2341c6830409 0x123449e4971837e 0x25d6080813e92e7) (w 0x11ba4bbc3e30ae5 0x184a081c41b0206 0x221c21849798ac2 0x1eac3d9801a92f7)))))) (q (q (q (q (q (w 0x25f62df82d48f67 0x25fe0b381690f9e 0x1de248dc91b0669 0x1d9c3bc48df91be) (w 0x260e35e83349303 0x261614986970c66 0x17842fd498784ea 0x262e2f085f89313)) (q (w 0x17ec15888950ee5 0x124c308498d8bc2 0x249e3218926931f 0x1dd248dc91b0561) (w 0x1ddc33a48d191a2 0x19dc3b386be9323 0x16ca4cac3391327 0x126c21749978bde))) (q (q (w 0x266e32186fd1333 0x1d324cec59b0525 0x15a44cfc39311a6 0x1e1c38289389343) (w 0x1a9435486350c7a 0x1c024d1c49b0562 0x269e3c389a58ece 0x166c4d4c611085e)) (q (w 0x268e24d89a30b2a 0x1b4a4d5c1530289 0x26be38f89ad8ece 0x26ce26489b18712) (w 0x26d63c387670d49 0x18924dbc6110562 0x1c34089b98ebe 0x19de3b386769377)))) (q (q (q (w 0xe4c00389b90dbd 0xb4c17e85f09373 0x17c24dec2890b66 0xa142d980bf0602) (w 0x18cc3ba85fa937f 0x227644e85fa9383 0xa4248fc91f054d 0x164427e49c384ea)) (q (w 0x271e14082a6938b 0x1b424cdc99b0de1 0x10824e4c6f30eee 0x121c23749cb91d2) (w 0x273e03981fa939b 0x27324e8c9270d9d 0x17b42d949cd8202 0x166415849d38516))) (q (q (w 0x275e13a82b093ab 0x276618c83210425 0xca24b6c48f12d9 0x276e0a2813f05f6) (w 0x2fa317c6310c5d 0x16040fd4631850a 0x2776170818d0a0e 0xa0c2d982f70545)) (q (w 0x277e0fd826b0426 0x2786210859b0561 0x10844f1c59709f5 0x1cbe31986f30e5e) (w 0xa94192822b0425 0x27961408879054e 0x30c4f3c0c10035 0x16ca4f4c281054a))))) (q (q (q (q (w 0x105c2f789eb850e 0x1e1c2b4860e93db 0xac424e86a50c6a 0x22443b949ef936e) (w 0x27ce392870493e3 0x30449949f58d52 0x21ec4fbc01b1267 0x27ee143821293f3)) (q (w 0x21f24fec0c312a1 0x10bc38086350f0e 0x17842fb4701881a 0x28062cb842493ff) (w 0x84a501c5eb0b65 0x17ac2f683a70aba 0x25b44ec860b0c0e 0x281e22785d4940b))) (q (q (w 0x2612476c8ed0989 0x282613a814f061e 0x161c1ed8557074d 0x1312505c33d0b1a) (w 0x8a42c2489d913a 0x16142af82298b1a 0x90c0f381c8941b 0xce446885f8941f)) (q (w 0x26540ef4a11861e 0x27d64fa82b4932b 0x284e321878110f9 0x1c9436b4a158e36) (w 0x1976320865c8daf 0x1bc1c44a1781f2 0x286e06380f69433 0x109a50ec5b50bad)))) (q (q (q (w 0x150c2c34a1f8692 0x288e1a484209443 0x1c74512c3ed0995 0x17dc3ba86330b1a) (w 0x79c51085e1029e 0x11ec29185b50bae 0x289e47c87789443 0x150c1a185f7084e)) (q (w 0x108a514c5070a12 0x1de437c85fb0b26 0x1a6434e86350c7a 0x1be650f88228d33) (w 0x28ae3138625000d 0x166c31a86f50845 0x1a642fd82930ef2 0x109c4e48384945b))) (q (q (w 0x10344cd8422945f 0x7744c886f29337 0x84a4c8c349084e 0xefc2a883a70bde) (w 0x3e2518c58d0b0e 0xc3c516487590ea 0x28d62f0847b1467 0xe0c51bc3ed0b09)) (q (w 0x1b443bc85f70a86 0x1bcc37a86330c6a 0x28a43fe8349084e 0x17845194a3982da) (w 0x17c423680be9477 0x16cc00d820d147b 0xa6c14f81970392 0x59c40187f305ba))))))) (q (q (q (q (q (q (w 0x16cc51e801a947f 0x83414d829f032e 0x7241718a3d841e 0x29062eb85f302ce) (w 0x18e412c867903b1 0x53c07c86591462 0xaec16e85b3102e 0x28fc0378a410386)) (q (w 0x113c21b843b06da 0xcf451485d50bae 0x67c0b384b70b6a 0x17cc290852300aa) (w 0x178451a8a2108f6 0x204403789909463 0xe1a4c8c2dd0fe6 0xefc2af4a3f9392))) (q (q (w 0x90c2afc5870b1a 0x724103820f1483 0x16d451885d71322 0x148c02a819f02ce) (w 0x28d4510847b0be6 0x11ec2f08a289323 0x290e1a483869463 0x1954522c14f01f1)) (q (w 0x81c5204a4780de 0x204442d82dd0392 0x178451c4a4182ce 0x109c3798633148e) (w 0x28c42eb8a410692 0x16d41ad899102da 0x17cc290852300aa 0x264651a8a2108f6)))) (q (q (q (w 0x113a510c0ff0281 0x1bd44f04a31896e 0x1de432186350d42 0xeec1ab4a398ee6) (w 0x141c2c481971483 0x28e4523c5f70a86 0x31c15b4a498686 0x105c3218a3d0d42)) (q (w 0x153c2fb83a70ee6 0x292428285090a86 0x292610785e10be6 0x18cc51e86551435) (w 0x17dc1d38775082e 0x141428485430a9e 0x286e10785e10be6 0x31c249840b1175))) (q (q (w 0x1bd407b84c50842 0x18cc31a86550e3a 0x291c51ec7750ef2 0x1fd40378a1b0686) (w 0x59c0e482e31492 0x53c23d85e1033e 0x162401b8a409437 0x105c4cb4a418a0e)) (q (w 0x153c10983a7148f 0x1412524c53b0aa2 0xaec5248a4b9482 0x286e0b38a1b0386) (w 0xb7411280370331 0x16040e485070a0a 0x59c2da8a1b0486 0x1bc1c34a1b8ba6))))) (q (q (q (q (w 0x17ec18787f3149b 0x18cc31a86d10ef2 0x293e21086f30dea 0x1312528c3491021) (w 0x22ec31a84930e3e 0x293c1c3840b0da6 0x1fcc52882c300de 0x1541ad833d05c6)) (q (w 0x294e23d8a33029e 0x18d42c4871f1449 0xe1c2fb86d30a86 0xd6c19e806f147a) (w 0x1a143a94a2588f6 0x246c4f783110612 0x17843e288010fea 0x28f62a1858893df))) (q (q (w 0x132c2fb8a5587da 0x18d438e877914af 0x11ec37986f50c66 0x296e06380f294b3) (w 0x124c32184450ca6 0x1be415889b70d42 0x295a52ec40b0b36 0x297e23d871b0ee6)) (q (w 0x1c3a687710c45 0x33424e85350ad2 0xadc308860f02c2 0xd24411474d8562) (w 0x296452e842294c3 0x294c16e81c90486 0x59c2da833d1436 0x14842918055033e)))) (q (q (q (w 0x53c23d836d0bc2 0x294250dc9910ba6 0x166c21083430a12 0x297c32186a10562) (w 0x7940f3880914b2 0x28cc50d81bd05c2 0x17842908523033e 0x17da50dc14f08f6)) (q (w 0x29642114a53876a 0x166c0a7847b0bc2 0x108a531c2b114bb 0x1af4532c6330de6) (w 0x166c5318259066e 0x11ec0a7819f0562 0x297c12c833694c7 0xd242a44a5f8d76))) (q (q (w 0xe4c36d86210e8a 0x14cc1da8497093a 0x17ec2fb84c50622 0x18cc31e87750e46) (w 0x178419b86bd0d86 0x1c8c52b4a6788f6 0x1b0c319863d0eea 0x279a52bc47b0d7a)) (q (w 0x27a453049e78066 0x59c28289e994a2 0x59c4f44a698686 0x27de0cb89f693d3) (w 0x6f41c081dd0fe5 0x14240b689f71012 0x19d438e84cb13d2 0x150c2fb87750c66)))))) (q (q (q (q (q (w 0x295c19a830514d2 0x1a845318a6704b2 0x67c0b38a5f0c86 0x11ec5198343029e) (w 0x27ec16949e98bc2 0x27a24fbc1670386 0x14842918055067a 0x27dc1638a4893d3)) (q (w 0x14ec2a881670386 0x295e52c8426858f 0x299e23d8a638b02 0x141428381e31481) (w 0x26ac3d84a4194ce 0x1b441c283f70f2a 0x150c2fb87750c66 0x92c121806f1496))) (q (q (w 0x29040e487f5049a 0x1540b3835b067a 0x11ec2f085210a46 0x90c0f181c89483) (w 0x17dc2a185071496 0x59c19e8a411472 0x14842918055033e 0x29060a7847b0bc2)) (q (w 0xd5c1cc839b1379 0x141428380370036 0x10dc52082c7858e 0xcf42ed84390876) (w 0x148402a81670b6a 0x26f64f485f306da 0xe0a520c03706b1 0x132c38f86350da6)))) (q (q (q (w 0x11ec2c483ed1497 0x150417e821294cf 0x66c14085b310f2 0xa04151419b844a) (w 0xc3c1fb879294d3 0x1bd431a87790bf6 0x29a423d8905084e 0x1bd60a7826d044e)) (q (w 0xa1c535c2fd0b65 0x70c0b3821313ee 0x28cc140881694db 0x1bd453685410b66) (w 0x10ec21b8a670336 0x148c0b385b506b6 0x6f40a7847b0a42 0x190433d419b8386))) (q (q (w 0x96436c81df0cf7 0x1fcc0378a25070e 0x1aaa37ac14f06b6 0x289615886ab8c82) (w 0x1bc40489d1070d 0x1bd43f9859b0336 0x1540cf835b149e 0x26f44f4836d0a46)) (q (w 0x1bd62f0847b1466 0x18cc12c86bd066d 0x166c21086f314b2 0x297c32186a10562) (w 0x67c37a81bd1012 0x28cc4f4814f0a46 0x277a37ac5e108f6 0x295c0b381e303d2))))) (q (q (q (q (w 0x29620f4c47b1052 0x166c151842103c6 0x1a8418282b104e6 0x297c51c86430bf6) (w 0x17840cf81b903d2 0xe120f4c14f08f6 0x1c7c31a86d300de 0xfb42cd84cb13de)) (q (w 0x90c52c85890842 0x66c0f481c9046e 0xd6c37a85db086e 0x67c0b385b50a1e) (w 0x1784290852300aa 0x26f44f4814f08f6 0x7a60dc82128337 0x286c4f48a630335))) (q (q (w 0x17844c88523029e 0x190434f419b88f6 0x1a7e4dd82048c83 0x17da369c6d10705) (w 0x64c53446f58a86 0xb41e183569323 0x6344ee85070a12 0x26f616e89c69377)) (q (w 0xa4a4e8c9af0995 0x1fca34cc5950d32 0x1a0410249df9476 0x17dc51384228d03) (w 0x108c2c985f693d3 0x27a24f7c6f10ee6 0x13ea50dc5950b36 0x52407c4a338b22)))) (q (q (q (w 0x293e36f83929473 0x295e18d83150425 0x247a52cc8d10bfd 0x247e2a085ab05ee) (w 0x1dd421085930bf5 0x27aa531c6330de6 0x79c10981c90bda 0x59c2c682290486)) (q (w 0x24f42d582a894cf 0x1952537c31f14db 0x1b42538c6970eee 0x25bc14a4a739116) (w 0x29de36b838294eb 0xa9253cc88b0ce9 0xac03b4a7b8066 0x29fe11582a494fb))) (q (q (w 0x1a5c14a82b11011 0x1c7432186330d42 0x11c40a784cb0e36 0x16cc13982ff08de) (w 0xfb410983a70bda 0x163429d85550aa6 0x10e421b81e70b0e 0xcf430a85d50bae)) (q (w 0x2812540c19f02ce 0x164c3074a058c2a 0xd2411d8a83884a 0x198c344818104c6) (w 0x1ac003861f0c42 0x1e1c07c8337003e 0x18d432986bb0de2 0x1a9406680c90c86)))))))) (q (q (q (q (q (q (q (w 0xac444c830d0d42 0x5740e782751236 0x20a45024a85829e 0x67c0b3833d150a) (w 0xdb40de81b91502 0x2a062da85230a42 0xcf454088171409 0x28160dc836d02ce)) (q (w 0x2a0613983050545 0x16d4502861512ad 0x2a163aa86d4940b 0x20411a4a878cb2) (w 0x2a2e54380f89513 0xac2546c9c90849 0x1a843c08a8f92ce 0x1c6c549c6431523))) (q (q (w 0x29a254ac14f0992 0x1ac3c84a9785ba 0xb5c2654a9980de 0x21e254ec0f91537) (w 0x156c2834a9f85ba 0x2a8e1a184249543 0xef450582270c15 0x84c2ae805514ce)) (q (w 0x15042f585ed074e 0xcf42e982bb0b66 0x18542eb455d82ce 0xcf445d855d1417) (w 0x148429180550b6a 0x17522aec1c306da 0x2a9621b8a678c2a 0x299c21c843b0ab9)))) (q (q (q (w 0x3e22aec5b5154a 0x282a553c9d7112e 0x25b43034aa98b6a 0x17ac2d982e30532) (w 0x174c2c38553074e 0xdb429185b5067a 0x59c0e48243041e 0x28142ae8aa900aa)) (q (w 0x225c07b42998a42 0xa64533455d856e 0xa662da8aa50b6a 0x106408280b5137d) (w 0x1d340a3801d0036 0x59c11b824d0496 0x31c158827d0b2a 0x1952082c19f056e))) (q (q (w 0x3e4212896d91ce 0x11e421049bf80ca 0x1b7c31983930de6 0x189419b86270d7a) (w 0x26fc3a680070476 0x7244dd885f0692 0x206c066860f020a 0x1f0c2ca859b04fa)) (q (w 0xadc2498497093a 0x1e0454882b113ae 0x59c2da850f0d42 0x1fbc437886d033e) (w 0x1a36fc82d029e 0x217a30fc6210c3e 0x1bc1a488071376 0x9d440d80f9084a))))) (q (q (q (q (w 0x1bc0ee46218b36 0x206c4dd88070e9b 0x217c284816d052a 0x27e24ddc3430692) (w 0x3e4037880705c2 0x53c02a8167067a 0x7ec2e988ba937f 0x102c44388070926)) (q (w 0x16403780c702da 0x2a9c44c8295084a 0x1e1c4dd89bf1036 0xcf415886a50c6a) (w 0x20b40a78055033e 0xcd412c83050c42 0x1a5435d86f1066e 0x1b7c32186530ce6))) (q (q (w 0xdb42908055067a 0x4fa310c82d029e 0x48c04c85d50876 0x11c43e181530202) (w 0x132c20483a70926 0x16341f683bf152a 0xcd412c83050b0e 0xcf435d871b066e)) (q (w 0x2660a7886f096e 0x206c4ab81050391 0x2a444eb84930f86 0x26432186a10f02) (w 0x143c19e882d0c42 0x1540cf81670b6a 0x21bc1b685210a46 0x4161ad8a4c8133)))) (q (q (q (w 0xd2442f8a490a09 0x18e436a81050686 0xcf415d80f90cb2 0xb1a082c06f02ce) (w 0x293215dc1670b6a 0xaec42f83491516 0x4142ed843b086e 0x6f40e1880700de)) (q (w 0xd6c19e814f0132 0xdb429080550b6a 0x195204cc19b0532 0xada082c0f914ca) (w 0x10cc382863d0d52 0xd6c416819b81a2 0xa9214cc40d033e 0xb7452b8a9713ce))) (q (q (w 0x21bc15dc1c30502 0xb1e19e816700aa 0xa62310c0bb0b65 0xa6604c8849058e) (w 0x24a421988910d29 0x19e2163c40d01a2 0x18e632c86358eaa 0x3e231ec35b1331)) (q (w 0x190c329867980de 0x201c0a7863d0dfa 0xd6c163882d037a 0x22ac21942c7881a) (w 0x103406888a90c7b 0x1b5632a86788d4b 0xd0c21286f30c66 0x201c0ba885f0a12)))))) (q (q (q (q (q (w 0x53c352882d037a 0x5b4206852106b6 0x212414c881b058e 0x240430642998132) (w 0x10344cc42c78e0a 0x1bce22785da8dbf 0x1c0245dc9f50865 0xa52480c35b0936)) (q (w 0x25b407949bb8c82 0x58414a49bf8846 0x225452f49e782ba 0x1bca4fac14f0562) (w 0x203425b85b505c2 0x26414c8901146a 0x29742f089f493f3 0x207c4fc81c90486))) (q (q (w 0x148c02a819f02ce 0xaec04c82991202 0x211402a8167067a 0xa644808a35101a) (w 0x1dd44c442998132 0xaee19a86bd0c66 0x1c480c0cd01ed 0x18963138625114a)) (q (w 0x195a313c101074d 0x229635f86578ece 0x27e619b89f581e6 0xa62476c49b11d9) (w 0x59c50742998c2a 0x26414c8a06940b 0xdd204cc4b70b6a 0x229407b4299867a)))) (q (q (q (w 0x292603780f6941f 0x772446c0691119 0x1a8415a4a5d82ea 0x20405246438c86) (w 0xa4c2ca85fa8d43 0x18ce31986970eea 0x132232fc76f0cbd 0x3da34bc43511aa)) (q (w 0x9b40524775950e 0x29760378a5c91ab 0x23b252fc49b0ff1 0x132a476c4750826) (w 0x18542c648f391e6 0x2a1e05a813e94cb 0x16ca1bac3e106e9 0xdd217fc30105fe))) (q (q (w 0x132a180c33d087e 0xdd639283f70e46 0x10fe1c988d30e21 0x24a17ac2f50645) (w 0x98419c4323849a 0x1c8e24d887c8e23 0x189a469c2dd0bad 0x22c40a2814107ca)) (q (w 0xf0c2834627867a 0xce2548c5091517 0x1e0c39649f593ea 0x16341df8586954b) (w 0x77c31c80f8954f 0x113a556c06f1557 0x1bc0ef4aaf86da 0x2ace220880c9563))))) (q (q (q (q (w 0x29a496c44d1259 0x2a943c04ab58116 0x2ade3b387868f03 0x16d455cc61b0bad) (w 0x81c104832c9577 0x16d4278852a957b 0x2b064e4838a957f 0x2a5a561c9810e61)) (q (w 0x110253dc28114f6 0x111a562c417094a 0x2b1e2df80dd0832 0x2b2627d85910bed) (w 0x2b2e43f88cf0845 0xb523bac7750711 0xe1a566c05300aa 0x15943274a7394e6))) (q (q (w 0x224c1c34acf8ac6 0x2b4e278852695a3 0x2594169824b0395 0x1e1c3074ad58b62) (w 0x145a56bc73d0ece 0x233c2194ad9833e 0x2b6e20683611172 0x166439287410a31)) (q (w 0x1c1621988bb0e0a 0x1082398c7670e61 0x1c9439a48bb86f6 0x252e4a584fa95bb) (w 0x1eba55bcab70e79 0x22c640588171162 0x109239fc7550e7d 0x2b862068adf94a2)))) (q (q (q (w 0x139a571c4ab09cd 0x17f2572c3fb0952 0x1cca2fec5031586 0x16d42ed47338eaa) (w 0x2ba630d85dc95cf 0x1d92575c1c305a1 0x1d962e185fb1302 0x22443b049818bc2)) (q (w 0x150c1a183ca95db 0x170c576843095df 0x12343034af1881a 0x2bd607f830295e7) (w 0xaaa57bc8c910f9 0x48257cc0290056 0x257c2114afb81fe 0x18124afc40d0b86))) (q (q (w 0x2a9437e4afd8a9a 0xd841a4843309fe 0x9144a046fd89da 0x2a96025852a9283) (w 0xa8a576caed0b85 0x16bc1534aff8b5e 0x18be31780069603 0x2c0e27885bb0a55)) (q (w 0x1c12582c1c705a9 0x22c0a24b0786c2 0x2c2e179832c9613 0xb52586c197054d) (w 0x2c3e14088790496 0x2c462cf85ed0426 0x21e2589c4ed0a2d 0x2c3c5854b158b7a))))))) (q (q (q (q (q (q (w 0x29fc1534b0b90f2 0x2c5e546838694ff 0x1b1258cc2f70b65 0x9340a246c58d8e) (w 0x2a258dc327059e 0xbc0934b1d880e 0xd842768518963f 0x2c8e2ef86089643)) (q (w 0x2c2a4d3c9a70861 0xa041528b0f13ca 0x2c96117860a93cb 0x196a593c08d07d5) (w 0x13404f4add95ba 0x2dc2d94b298092 0x3bc00880ea9657 0xd84206870481d7))) (q (q (w 0x2cb602882d081df 0x1cf2597c37d0849 0x13c4292473d8ece 0x2b2e2068aca8ecf) (w 0x2cc630185a70a15 0xc8a599c34910bd 0x15042f84323809a 0x15ce29e85728be3)) (q (w 0x13ca1bbc33d06ed 0xcfc20e44f38682 0xd5e19d8356883b 0x7221acc33b06b1) (w 0x59c0e641c982ce 0x72e0b381ca839b 0x6721bcc33d06f1 0x5940cc419d82ca)))) (q (q (q (w 0x25de29e89768333 0x290254fc5b9153d 0x16e44694a418676 0x25060b2894091a7) (w 0x15222a5c5330a95 0x57c0d745498a66 0x6ce0af81b2835f 0x9fa0d8c15f0361)) (q (w 0x5740be427f82c2 0x15a629a856882fb 0x602277c53709dd 0x5740c1418182ba) (w 0x5fe0ae817e8307 0x27da53dc2dd14f5 0x55431349f78b7a 0x2b562d18ad48c4f))) (q (q (w 0x2222567c535159d 0x18ac0034247848e 0x188e31180068c57 0x92003c629000d) (w 0x18dc01246298c76 0x9631f80248c6f 0x81231dc67d0409 0x1a1c12042058cfe)) (q (w 0x18fe348827e8483 0xbc213fc69304fd 0x1abc178467d8d5a 0xbc635882f08cff) (w 0xe4a343c6db0725 0x1b841c946918dba 0x1ab637183928d27 0xee21c9c6e50725))))) (q (q (q (q (w 0x1ca427743b98dce 0x13be39584ee8d5f 0x1672358c7590b39 0x1d6c2ce46db8eba) (w 0x19f63c1867c8b3b 0xee233fc7770cfd 0x1ddc35843b98eee 0x18de3aa86368d63)) (q (w 0x196a120c7550481 0x1c94314465b8e4a 0x9636380248c53 0x1a1a31dc76f0c75) (w 0x1dc432246878ede 0x188e3b886228c8b 0x1a42102c7710409 0x1d7c33246918ee2))) (q (q (w 0x19b63af866c8ccb 0x1aba363c75f0d95 0x1d3c36646af8ebe 0x1e3a780068d97) (w 0x191a349c74f0d25 0x1c5c37646478e2e 0x1b7638b870c8d9b 0x18aa370c7170e29)) (q (w 0x1c5c356462b8e2e 0x19a635c86688d5b 0x19c2330c6b90cc1 0x1ae432446718d72) (w 0x1a3e35c868e8c93 0x6a1cec39d0035 0xcec00d433f867e 0x1ae63e8801a8677)))) (q (q (q (w 0x6a371c8370035 0xd0400d433d867a 0xe5e1cb801a8683 0x6a1d1c3a30035) (w 0x20cc00d46e58fee 0x1bb641d801a8dcf 0x6a386c82f0035 0x20d400d4715903a)) (q (w 0x1c96418801a8e2f 0x6a394c80b0035 0x641d3401b8f2e 0x1cae3e983a68033) (w 0xe9a007c00f074d 0x1fa43954015802a 0x13ce0b584f2874f 0x1b8a35cc15b0d71))) (q (q (w 0x5ac1a046e38fce 0x13be0b184ee8683 0x1b92357c1630d5d 0x1f7c37346e58f8e) (w 0x1bb63f886ec8dcf 0x1c52386c7d70e19 0x1f8c38b47158f9e 0x1c963ed87248e2f)) (q (w 0x6a394c7cb0e51 0x27dc167401b8f1e 0x91e00882468e57 0x1d3e0ba893b0521) (w 0x1d5613c82770d3d 0x1d6614b829302e6 0xa9c53f802b0339 0x250c445874e8eb7)))))) (q (q (q (q (q (w 0x5400c88388e9f 0x14aa3aec86b001e 0x1dbe0de875f8b7a 0x1e2c3b8c6ab0565) (w 0x153c20085848eef 0x171449b82928f07 0x1e5e4ae83348f1f 0xd8440947d18b8e)) (q (w 0x10541b18a2a8fa7 0xa9a3f4c431086a 0x6ec19f47f78316 0x22bc43f480b92ca) (w 0x20be0de8526903b 0x16fc0728b2905a9 0x20ce2b0860e9063 0x26e241ac0330545))) (q (q (w 0x109a41bc411081e 0x222607c883b92da 0x13fa49bc9d10715 0x239c213493b82da) (w 0x26e6249844a92bb 0x250c473896f0525 0x1a6634c8a2c93a3 0x27de0d181a90d3d)) (q (w 0xa94019822f0339 0x182c30385ab0546 0x2cd60cf81da945b 0x48a59bc0c91455) (w 0x125c4b04b39891e 0x2b605680fa92c3 0xada07dc5ab0c11 0x69c5894b3b83aa)))) (q (q (q (w 0x1a7e13d869e967b 0x2cfe0ee82b102ee 0x1ace31d86b30625 0x27325a0c14f066d) (w 0x27362f584af082e 0x2d0e20c80db017d 0xa1606080fd050a 0x193606b80070c99)) (q (w 0x18ba5a2c0c901e5 0x3e45a3c06300b6 0x235c2624b49968a 0x11cc24b89611697) (w 0x9ec06482b2969b 0x6940d086850c5e 0x7840ef817702e2 0x2d4613e82b2969f))) (q (q (w 0x2d1c5a74b538192 0x18d43b44b4796a6 0x10922e6c5cd169f 0x11cc2104b5591ce) (w 0x11cc24b84c496af 0x22f4443842296b3 0x131438e871b11ce 0x2d762cd82b296b7)) (q (w 0x3e25afc5ed0c0d 0x177c4c74b618cae 0x14625b1c445131f 0x2d1c1c94b65834e) (w 0x2da603781e096cf 0x2dae355867b168d 0xac25b6c07b0151 0xd241c54b6f8b2a))))) (q (q (q (q (w 0x20404f4b7180de 0x1fc0544b738112 0x2cde0668b3680ff 0x194a59dcb3b01ed) (w 0x22f44564b75917a 0x2dde23d84ca915b 0x14cc29c85f910d9 0x2dee3628b4096f3)) (q (w 0x17da5bec5cb0eda 0x17942fd4b7f8a72 0x2e0e44d89fe9703 0x183a5c2c23b0c1d) (w 0x2e2629c8b878a6a 0x2e2e154828105cd 0x1d142a54b8d8556 0x8745c7c5330d0e))) (q (q (w 0x2e4e0b681dc9723 0x2dbe11c8b6f1709 0x152a5cac6870dd1 0x19441c94b97843a) (w 0x2e6618283348ca3 0x172c3b6865d0cf1 0x14625cec14f1737 0x8e415b4b9f8b32)) (q (w 0x2dfe2998b7e9743 0x2e8e0af815d03b9 0x1cba2ffc2190bfd 0x2e025d2c545069e) (w 0xeac5644b818612 0x53c2624ac98a8a 0x2ea60218518974f 0x2eae11d82391625)))) (q (q (q (w 0x1da25d6c06301f1 0xd3c41b4baf8e66 0x14525d8c423084e 0x3e25d9c3d507b2) (w 0x1045d441d783ae 0x2ed632e876c9753 0x2e5a5dbc5c901ee 0x13b427d4bb9875e)) (q (w 0xecc1db85029777 0x2e461db8b90977b 0x2efe29c85350c19 0x18425e0c06f1745) (w 0xedc27d4bc38bd2 0x2f1e5da85ca978b 0x18325e4c4ed1751 0x2f2e24e84c907a6))) (q (q (w 0x2f362a382190bf1 0xcea519ca330bf1 0xfdc1c54bcf806e 0x151c4e28bcc97a3) (w 0x240602d8900938b 0xe4a058c0b10845 0x543734bcd87e2 0x17da5e9c00f0032)) (q (w 0x8742ff4bd58a92 0x5dc03181e08bff 0x2f1e5e380f297af 0x7825ecc5cd03bd) (w 0x7825a7c5cb169e 0x1daa5edc0f90c72 0x16445e54bdd8dae 0x2f861f784c897bf))))))))) (q (q (q (q (q (q (q (q (w 0xb625e7c165179d 0xc144c04be381c6 0xeac1d7872e97cb 0x2fa624e861097cf) (w 0x2fae299853709f5 0x2925f6c5e90c1d 0x12c41ff813f0226 0x44e0708089002a)) (q (w 0x2fbe04683ff0149 0xffc2b5836d07d5 0x22125f8c4b1011a 0x15225f9c3ab075e) (w 0x15a25fac6ad0e92 0x155411a4bf78ea6 0x3c3734bf98102 0x2ff6184833497f7))) (q (q (w 0x2ffe12d825d0d05 0x30062b681c30a4d 0x6400780150e19 0x26bc1c54c03908a) (w 0x1b145fe49af8992 0x2e044688bfc980b 0x2d865b086be980f 0x302e0378c09866e)) (q (w 0x2aaa606ca150989 0x18c31b4c0f8342 0x28ac1d583b102ee 0x23c45a989010996) (w 0x1dec3be86ab0cba 0x193c2a285f70efe 0xec612d825d0d02 0x17dc5a385450725)))) (q (q (q (w 0x1afc44a889b0cee 0xec419b86bb0d7a 0x301c2f0849d092e 0x18de5a586108763) (w 0xec62f0847b0762 0x1dee50b86d916e1 0x2d1e037885d0972 0x14624d8c9b10995)) (q (w 0x28fc2104b4b8352 0x1114221840b06b6 0x38c5a384530692 0x217425b84930f82) (w 0x211c41585bf00de 0x237419a4a3f973a 0x285c3c5861091bb 0x26bc1f7864f0bd2))) (q (q (w 0x97423c84730692 0x217443487eb04b6 0x30460378c0900de 0x193a609c06f10e9) (w 0x103c2104c159786 0x28fc6088874982f 0xcd251fcb9d00de 0x1892608c6570d7e)) (q (w 0x1aac32e8a4f16a6 0x24dc393834d068e 0x2d22312c06f0996 0x1fac1a4895d0caa) (w 0xfc4434839310ba 0x127424b8b470c4a 0x2d1e42e88690fd6 0x2d2260cc349135d))))) (q (q (q (q (w 0x30541c9878b0cba 0x11cc60dc25d04b6 0x2d9a60ec8690fd6 0x25845b3c8950cee) (w 0xcdc3c586bb0d7e 0xeb41f78c1d142e 0x217443487eb1832 0x2d1c43a8b4700de)) (q (w 0x21d65ce806f147e 0x28fe24784870eb9 0x22b25a3c5ed0c11 0x22b619b86bb112a) (w 0x77260cc34d070d 0x13b40d384ff14f2 0x125c24e8624983b 0x2cf41eb85188c4b))) (q (q (w 0x1c7259ec1a709da 0x102c2104c1f92ba 0x2a409680a29843 0x31c1ad84428147) (w 0x14941278212825b 0x15542d385ed0a56 0x292611c60b0c0e 0x251c3ae4c2580f6)) (q (w 0x21d60a78874984f 0x1312614c5ed0c09 0x225c5a94c2b87a2 0xe4c5158b49185b) (w 0x2e4c5344b49949e 0x18d435f8335060a 0x2e4e07c86590cae 0x2a145b884b91111)))) (q (q (q (w 0x21e406380f70cb2 0x2222617c34905ba 0x6745344c3188f6 0x2af43e189fd063e) (w 0x73c1a48c2f1862 0x3052617c2dd0b6e 0x131412d825d08e6 0x1c7c5f58ba303be)) (q (w 0x195c44588bd0c6a 0x3dc32a86530cb2 0x21e416880c7033e 0xfc41f782dd0502) (w 0x672619c349135e 0x67616e8a6914f6 0x283a61ac56d0a59 0xc145858335018e))) (q (q (w 0x73c6198abd033a 0x1ee42db8c2f05ba 0xb540cf8b92941f 0xa0416e8a0f01c6) (w 0x151c2fe4a0f8b6e 0x2d622fec1710622 0x17f4327840f1396 0x178449b83ef07e2)) (q (w 0x239421049cb88f6 0x150c0b885029727 0x285c305864f0e6e 0x30be444847108e6) (w 0x301c4e5825b1811 0x1f3430a882d08f6 0x1e2c60a49cb904e 0xfbc6178a1703fe)))))) (q (q (q (q (q (w 0x84c11b877b0972 0x24f430585ed0aaa 0xc7c238847308f2 0x272c618882d1112) (w 0x20a43e7882714c2 0x1bc50788230f9a 0x178444e477b90ea 0x2c2c55e819c913b)) (q (w 0x1aac3a149cb953e 0x127424b86ac941f 0x2dac0eb81dc957b 0x303a0ebc65d0cf6) (w 0x125c5274b0b84b6 0x1e2c3074c0f893a 0xe4c3a881d70ad2 0x75e24b849d157a))) (q (q (w 0x222c27f8171167d 0x1e142cc86ab0cf6 0x2cfe30889b70f16 0x2cdc5158c2d01ed) (w 0x22f45f68bfe985b 0x293436c86cf16d6 0x1d44363856906d6 0x127455e8c0f0726)) (q (w 0x1acc48d4b6b892e 0x11c4444491b8bd2 0x30c61a48c30985f 0x2dc25abc40f16ad) (w 0x222c54284fb1772 0x9ec15886a30d4e 0x5dc61687470d02 0x3341a484ed183a)))) (q (q (q (w 0x249c3394bb98aba 0x1a040ef827b124f 0x5dc61681711772 0x15740668349183a) (w 0x96c18989949773 0x30b435a8bb90402 0xd2460e817702e2 0x189235ac55d019a)) (q (w 0x2cfc0eb847907e2 0x157406680c90692 0x75c2ca891a83af 0x2c2c55586b504ba) (w 0x1cda0ebc28d0762 0xd240eb8beb142e 0x2e8c53c84fe83af 0x306a312c15d02c6))) (q (q (w 0x11e45b589af07de 0x2d9a48dc3490c4a 0x26bc35d86bf07de 0x11e448d8b6b066e) (w 0xd243128b4d1112 0x6940d081a71237 0x75e1a4862503ae 0x1cb4312c8bd0c1d)) (q (w 0x75c29c853517d6 0x249c0ee41d78692 0x1a040c1827b124f 0x216430f8b370cc6) (w 0x265606680c90fba 0xe2c1f784b91835 0x2224542847308f2 0x26541a58bad0cb2))))) (q (q (q (q (w 0x2c2c2ae8aab04ba 0x26563ee8859051a 0x285e42d801517f5 0x26cc26483d711dd) (w 0x30b45a48c0f07de 0x23be5a6834b068a 0x17ac142836d142d 0x24f43dc89471846)) (q (w 0x11ec42f8615063e 0x16dc477888908e2 0x1f7442c885b0fbe 0x69c0d2885710ea) (w 0x24da0ebc1d7132a 0x1bc0eb47dd88e2 0x22f454741d78ef6 0x23be3c586128ef7))) (q (q (w 0x265630a831f128d 0x1ad231cc63901ed 0x1ad6618891b034e 0x1ad406681a50ab9) (w 0x4bc05046b59616 0x11ec262412f826e 0x285e1fa84ca9237 0xa8a4d7c3f7135d)) (q (w 0x112a547c16902ca 0x1322585c0c706b6 0x14aa59fc0f905ae 0x20b25a4c44b0b5a) (w 0x53c0eb4b6788f6 0x2dae13380a483af 0x2ee635d88950565 0xce252cca590671)))) (q (q (q (w 0x93c0e448d191a2 0x24fa5fdc52b0a4a 0xc7c154493f8cae 0x13ce29f84f29837) (w 0xab421e897f15a9 0x13144748422887b 0x20d641a82a492ff 0x1832616c419067d)) (q (w 0x29246bc4c511ae 0x2baa618c2670116 0xb743794aeb864e 0x75c43a84b70b72) (w 0x30cc1d8881e9867 0x20fc0a788430faa 0x1ad440f43b183ae 0xec4424861511a6))) (q (q (w 0x210c3ea8875051a 0x75c41f806f029e 0xec60358bd083af 0xfbc1c183d50991) (w 0x21d65d583368d6b 0x2eae1a3854509f5 0x2f461c1805d06d5 0xe2a619c35b0709)) (q (w 0x2ecc2644bd197a2 0x30ae61584ca986f 0xad261cc1ab0561 0x18ac59b8c3b835a) (w 0x145261ec6830d02 0x30dc61fc3d3079e 0x97e12f8338986f 0x5f2620c1b505a1))))))) (q (q (q (q (q (q (w 0x12dc30e4c438442 0x311e1a98426988b 0x1312624c5930ec9 0xc3c2fc48cd919a) (w 0xc0602983009897 0x1daa626c2fd0be1 0xfdc2644c4f91e2 0x9440494c51829a)) (q (w 0xe7c2538141027e 0x315630b85d898a7 0xcae195820d065d 0x10ba197c6190c05) (w 0x15343014c578926 0x241e4ae890698b3 0x16f45824c5b8692 0x31762a1850c960b))) (q (q (w 0x26ca552c0491549 0x22442184c5f86c2 0x13ea630c4c50e36 0x18542ec4c638a86) (w 0x319604c82d48bb3 0x111c22283e106ed 0x141a633c5b70832 0x149a634c5510326)) (q (w 0x141a635c5250132 0x13c42824c6d89e2 0x22c121809e98df 0x1b92639c1c918e3) (w 0x1b9263ac0d901be 0x2cb454f4c778182 0x72a596c2810b72 0x13c46354c7980a2)))) (q (q (q (w 0x8845c74c7b8b6a 0x32c067862e98fb 0x31fe52783930fd2 0x23162a688c51415) (w 0x320627683491299 0x1092641c6250ee5 0xc6c4c84c859296 0x321e0618b0c9323)) (q (w 0x39422184ab1395 0x16e41408acd089a 0x32264f184249397 0x318263bc0c318ed) (w 0x322e23a84950826 0x17fe18885ff0671 0x1784646c8c90c1d 0x2d4c0d5869e991f))) (q (q (w 0x108a34fc2b70566 0xac222dc45708b6 0x3442194c9182c2 0x32562b0890e9927) (w 0x325e2e388950ec1 0x326e13a8c998566 0xe1a64ec4f10b65 0x20ec0794c9f950a)) (q (w 0x328e0a780f29943 0x13ea652c49b115d 0x13825d7c5c5175e 0x101c2724ca782b2) (w 0x512655c6191953 0x2f741c34cad8122 0x17843ab4caf8b8e 0x2bb657684329963))))) (q (q (q (q (w 0x32b2659c3f7126d 0x1dc43834cad895a 0x32de30b8972996b 0x111a65cc6410e6d) (w 0x23f265dc44507c2 0x16d42ea48fd889a 0x32fe3bf8988997b 0x2932660cbb90669)) (q (w 0x1382661c7410dae 0x1112662c3ed08e2 0x138a663c44100a6 0xdbc2214cc98916) (w 0xc3c4474ccb81c2 0x113430d85d4999b 0x5344d74ccf8b6e 0x33462a68506935f))) (q (q (w 0x324a669c3570a11 0x5542714cd59126 0x3366249887c99af 0x32da66dc29d0a0d) (w 0x34415a4cb78b3e 0x337e03580f699bb 0x3262512ca250e85 0xdbc2254c998b2a)) (q (w 0x338e2d4860699c3 0x33962cf85a9198d 0x30a2673c2490b09 0x13c42844c298a9a) (w 0x33ae06888b499d3 0xa42676c48508dd 0x1aac4774cef861e 0x33c646c861291df)))) (q (q (q (w 0x2a2679c49b10e5 0x24aa67ac4050106 0x67c1584cf7863e 0x163c1ef858699f3) (w 0x33f603d811c99f7 0x149a67fc56f0b0d 0x105c2224d018392 0x341630c892a9a07)) (q (w 0xdda683c5bf05b1 0x6f416a4d0980aa 0x343624984e09a17 0x662687c4710c11) (w 0x6344e34d11845a 0xc3c19a4d1385b6 0x345e45982b49a2b 0x110c22283731859))) (q (q (w 0x2244894c2d8b76 0x20c08f491386e6 0xa0c1514d198916 0x9942c34d1b831a) (w 0x347630589d90ada 0x347e0dc826503f1 0xa62576c40d15d9 0x348629385290b76)) (q (w 0x2c841b081d3070d 0xedc22b839283a7 0x27ae2de89ea9a47 0x227e23d85e1113d) (w 0x8ac692c0370331 0x34a62838d278a0a 0x24ac695c6030b4e 0x6ba696c6150a9a)))))) (q (q (q (q (q (w 0x6be28a8519047e 0x235a697c4f10edd 0x2d1a698c47b0bc2 0x2a1a5a3c21313b2) (w 0x22cc1594a878166 0x34ce448889501a2 0x7d23aac7550525 0x61e039818704d2)) (q (w 0x27cc3c5849b12f5 0x268a69ac6a90d56 0x10346494d3786c2 0xac41b086a913e6) (w 0x5840af85b50fc2 0x5740b08cee8fc3 0x34e630d892c99df 0x103437e4d3b8fb2))) (q (q (w 0x34f631a8ba28dfb 0x34fe16e85b91415 0x21f43c488f11235 0x126c69f87ef1a83) (w 0x1ea269fc1d7029e 0x37c3d44d43864e 0xbf45954d458d72 0x6f410986b909e6)) (q (w 0x1f940ad81850376 0x1ea2595c5b90502 0x1f626a3c213064a 0x30c35c4d3f9a7e) (w 0x2cc3d480df1a93 0x304660880f29a97 0x2e8a6a6c61b11a5 0x1f640a7806f0c72)))) (q (q (q (w 0x3e231cc0c71a9a 0x7e432b8ba380b2 0xbcc19a89410d7e 0x16e414087e505a2) (w 0x18826a7c30505ba 0x6f435c891f09e6 0x62c6a78051036a 0x56c31c87c51a26)) (q (w 0x35343ec814f0b72 0xb746a589bd054a 0x56c52b46218502 0x16e458786398fca) (w 0x2caa48fc62105ba 0x9846044b2b831a 0x56c6a34c0980d2 0x1f9416e85b9161e))) (q (q (w 0xa8c0c98621153e 0x351e16e8281123e 0x175c6a3861b1a7d 0xa8c16a8b2b0f8a) (w 0xa0448f82a514f6 0x2a7c16e85b9161e 0x11c44c046218c42 0x2cae1a484fe923f)) (q (w 0x2f02497c0e5125d 0x2ed407c45cd8b9a 0x3046a44bb58b8e 0xb6c14082d50376) (w 0x62c01481f69a7f 0xb246a2cd451a8f 0x3522164c0b305b6 0x2cc16482d100a2))))) (q (q (q (q (w 0xb2616d82811a7e 0xb6c05982cd1a89 0x18e415142cd8592 0x7ca69fc2db0502) (w 0x34fc0da82cf048a 0xb3a69fc2cd05b6 0x1ae26a1c1b51a86 0xb3c18181bb016a)) (q (w 0x350c10987a9064a 0x34fc01982a1030a 0x56c164859f059a 0x2d616d82810fca) (w 0xb3c06c80df0d71 0x62c31c81b5064e 0xb6c14082a5054e 0x2b4a05ac7a9016a))) (q (q (w 0x23fc218415b8386 0x18842e687ea8593 0x3e205ac0b50f8a 0x57c48e42cd80d2) (w 0x325c15845cd82c2 0x18e60b0815f0c43 0x1fac35cc0b50f9a 0x185c31087ea8f53)) (q (w 0x2d43e6816102be 0x175c3f087d48fcb 0x65c1ab47e1925a 0x5840af892691ff) (w 0x1f8417087c502ba 0x1fac05a87cd0fca 0xb843e2806f0d72 0x1f9405a87cd0fc2)))) (q (q (q (w 0x324235cc6b90fd6 0x1bc0ee8673112a 0x1f343f2c15d02be 0x113c2ee4927816a) (w 0x1ae41708429125b 0x1f542db85d68d73 0x1f1235cc2e10d72 0x2d43e686b90fca)) (q (w 0x1bc69e86a68d73 0x2b4e0c98aa08fcb 0x244a35cc6b90f51 0xed41c147a980e2) (w 0x1ae630a86b89227 0x1ae431cc6390fd5 0x1f1235cc0b50f9a 0x183a493c2e1124e))) (q (q (w 0x17841588c91936a 0x2d43e6816102be 0xd5a69ec6b90fde 0x96452a4d3f8786) (w 0x11ec2e684cb0bee 0x34f42b085e1029e 0x1a8c44d86b90fde 0x1f3415886a911e2)) (q (w 0x34ec0af8161016a 0xd6c4dc45cd924e 0x1f3430d87e08d73 0x18d45e047e1816a) (w 0x3443f282b4924f 0x57c3f082e10f8a 0x1f5405a87cd02c2 0x57c66e47e18b9a)))))))) (q (q (q (q (q (q (q (w 0x126c30647e582c2 0x34d43f249b98bc2 0x1f543f087d901a2 0x173605a87cd0b9a) (w 0x18e23f0c5490bf1 0x2d605a87cd0b9a 0x132a2e6c54f06ad 0x6e461a463987ee)) (q (w 0x2f06063844a94ab 0x149c61ac3e30531 0x2d467787c899bb 0x16e416f85da99df) (w 0x24a447187e49a6b 0x57605a87c902ba 0x2d43e4869513cd 0x10340b181611962))) (q (q (w 0x1f2448489e682c3 0x275a0b1c7eb016a 0xb7c2eb47e5912a 0x249c34d47eb8b72) (w 0x1f343f587c513ce 0x2d43e4816302ba 0x2d44f387c882bb 0x249e2278d349213)) (q (w 0x5740b086150fdd 0x1f9434a415d82c6 0x1f961ee84e882c3 0x2f2c1e785931331) (w 0x56e2de815a9963 0x17ec3bf864119dd 0x1fbc187847b0bc2 0x1f6405a87c90c2a)))) (q (q (q (w 0x33be0ae87d5199e 0xb7c4f381610f99 0x1f240af8cef0bae 0x5743ea85b7016a) (w 0x1f640a7867882bf 0x17540ae87d5089a 0x1f542db869d0cb6 0x279c0af87c502ba)) (q (w 0x32fa0aec0b50f92 0x1f64320830f08f6 0x185430d89090fde 0x2d605a87c902ba) (w 0x161c2c783df0ae5 0x2d605a816282bb 0x2b8a0afcc9713ad 0xdc1ab4161880e))) (q (q (w 0x141c282848f02c7 0xf7e57e85a70c16 0x1f162a984010b1d 0x31aa3e4c2dd1659) (w 0x16f457547cd8b6a 0x1f662db88fc8fab 0x23123f7c5b51939 0x16fc49748c58c2a)) (q (w 0x1ea607087a891fb 0x348a484c1591a31 0x11fc5d2492f8a66 0x2bae0088c6693cf) (w 0x3022123c39f048d 0x85c4e24b2d8296 0x44e0a98112938b 0x14a629485a10a59))))) (q (q (q (q (w 0x2b22296c3ad17cd 0x11fc5f94ac9875a 0x272e16e89ca974b 0x48a491c1751245) (w 0xe4a5f3c3c1078a 0x33da5f9c47308f2 0x27443b14c09891a 0x1aac4eb4c678b92)) (q (w 0xdf427f4c6b834e 0x14640ee8c6b0e6e 0xa52635c4ed034e 0x2b042104c9782f6) (w 0x163a64ec40d0692 0xa5a677c55504da 0xc1421189499292 0x33de301860508e2))) (q (q (w 0x24f62f584871279 0xf7e30a854d07bd 0x13fa68cc4f30b65 0x1ce4542873303a6) (w 0x103451186f10dee 0xb7449841d389da 0x22544488d169263 0x3d44558c929a2f)) (q (w 0x348e068806f06c2 0x141c69dc3c102c5 0x34f62a688c50a0a 0x350e20a80cb0865) (w 0x32e427f4d4586c2 0x11442714cb9852a 0x3cc455887e9a93 0x352e0688ada9157)))) (q (q (q (w 0x145a6a6c2ed0561 0x353e11d89d593aa 0x13b46a8c3610a29 0x355606880f49aa7) (w 0x182a5e9c85b17a5 0x10c26abc555063a 0x313c26544318196 0xd842194c4f8b86)) (q (w 0x11fc52984209ab3 0x152a6adc89b11ce 0x165c27f84fb0442 0x1f963f284e28a97) (w 0x13926aec48d0c11 0x17ea6afc4010916 0x52c12f4d618622 0x9d45dc833284bf))) (q (q (w 0x14402a84429773 0x11c02584429ac7 0x12ac06d8c2c9acb 0x183a6b3c0170016) (w 0xd442124c999932 0x127c250864e86a3 0x29dc3b54d69816a 0x9dc1494a778b8e)) (q (w 0x100c1fe800e9ad7 0x13241d684c49adb 0x299e2db8a669adf 0x2b3a6b8c72f0ec5) (w 0x2d43ac4acf816a 0x27de05a89f68eb3 0x1a30fc0b50c3d 0x2d43114007816a)))))) (q (q (q (q (q (w 0x20de05a88368c47 0x28aa317c0b50c5d 0x2d43154a2b816a 0x1a0e05a86828c57) (w 0x1a02342c0b50d09 0x2d431d4681816a 0x81605a82048c77 0x2ec23f4c0b50fd1)) (q (w 0x2d43264bb1816a 0x305605a8c148c9b 0x2ffa327c0b50c9d 0x2d43594bff816a) (w 0x2cde05a8b368d67 0x1a7a61ec0b51879 0x2d463f469f816a 0x2d605a875498ff))) (q (q (w 0x20923aac3490a01 0x35ce69a85db0b6a 0x1a0a6bac6150fd5 0x13c44174d778c56) (w 0x35ee2b985889af3 0xcc01781090249 0x113462a41098016 0x35f624d8b5a98ab)) (q (w 0x6400780150e49 0x18bc1c94d7f90a2 0xfbc1ae83829b03 0x16fc06e84449b07) (w 0x4ac0934d858832 0xac0f9412b824a 0x8c40934d8783f2 0x59c0f442338466)))) (q (q (q (w 0x29ce53984fa83d3 0x10ba6c4c1950a19 0x29a26c5c4a106ba 0xdcc2954d8d85b6) (w 0x15a26c7c5bb037e 0x6d44fd4d918476 0xb7c2dc82cf05a6 0x364e1a28d8093f7)) (q (w 0x1762685c5bd1a15 0x20dc21245d98b72 0x365e246860a9b2b 0x141a6ccc1bd0a5d) (w 0x14ec1cd850502c6 0x67c2974d9b8a7e 0x367e0cf85269b3b 0xa626bcc5bd1af1))) (q (q (w 0x143442d4da18096 0x20be2de882e9b47 0x14926d2c17503c1 0x14f46d3c52700aa) (w 0x69c4eb4da98a7e 0x36b6567860e9b57 0x35426d7c65d01e9 0x69c0ef4db18b32)) (q (w 0xb4463c82d29b67 0x36d61a481d298f3 0x211424d80d11a2d 0x14a4292819f0b76) (w 0x2f6268bc53f0a7a 0x67c0de880300de 0x14fc29e85bd0a4e 0x36de01a835697b3))))) (q (q (q (q (w 0x36e629d85410c05 0x36ee2838d250a09 0x36f629f853b0416 0x16126dfc0510391) (w 0x3706428861b080e 0x14fc29d853d0f9a 0x371620585b29b87 0x370c435825917b1)) (q (w 0x36a40e4820b04e2 0x14fc5ecc527041e 0x3445764dc78a7a 0x16f42dd8829108a) (w 0x370c435835b1b8e 0x2bb6107820b04e2 0x1efc249814913b5 0x21f4028804d1196))) (q (q (w 0x149429485bd0392 0x1d8445e82590a7e 0x161430c886f0b8e 0x21ac29e853b080e) (w 0x83c10582711b86 0x14c02789da9b87 0x2bb65768dc29b8f 0x14ec1a183491b45)) (q (w 0x1344d587be9b47 0xca40e484b300a2 0x149429485bd0b76 0xe941d082110a7a) (w 0x82c1388aed0a7e 0x54c6e349ab841e 0x3444564dc3841e 0x10d2456c49b029e)))) (q (q (q (w 0x348221ac49b194a 0x12cc0cf87bf1b86 0xe8429e84291346 0x2bb4428853f074a) (w 0x26ac1ad820b04e2 0x34021d2c20f1052 0xe9442285bb06e6 0x26ac29f820f0a7a)) (q (w 0xe942de8bd8874b 0x29321d2c53d0a7e 0x172c3b586d70692 0x232c43544b386b6) (w 0x14fc29e814f0f9a 0x141a4d1c85104b2 0x844107885b1222 0x20ba108c53f0a76))) (q (q (w 0x1dea417c53f0a7a 0x1dee3b687610d56 0x2a0415849118b8e 0x67c0f381e30666) (w 0x1aac36283a504b2 0x2d7464941e38eda 0x1db435580d11357 0x3482540c7611122)) (q (w 0x232c3df81491b8e 0x83c29e81e30a52 0xab412c853f0742 0xc3c6ae886e83c7) (w 0x14ec2a08333060a 0x1db440b86c504b2 0x78e4d185c703c6 0x176c2a0c44d0531))))))) (q (q (q (q (q (q (w 0x149c6d4852503ce 0x14f40f1886b0b6a 0x268c1d2853f0742 0x268e4b2844483c7) (w 0x78c576c82f1051 0x22f449c41e3874a 0x21ac2e187611122 0xdcc42285270b6a)) (q (w 0x124c29f853d00aa 0x244249cc35b03c6 0x149c0cf81e30926 0x2f662dd853d0a7e) (w 0x79c5ec85db10d5 0xe9429f853d0a4e 0x2bb40f184390b76 0xe941d089390532))) (q (q (w 0x14f42de8d989273 0x14f42944aed8a7e 0x16d4488886a97b3 0x20a45ec819f0a4a) (w 0xe9429f853d15da 0x78e49c81e30926 0x1e8a1d2c26f0f45 0xcdc49cc26f0296)) (q (w 0x171c3b686c504b2 0x4d609a812095db 0x21ac5ecc61b0fd5 0x186c51b4d0195da) (w 0x205c10883490706 0x1c0c3558a8519d6 0x34044148c930e0e 0x1134422840d06c2)))) (q (q (q (w 0x2bb4435853b0a7a 0xe92108c1e310c6 0x1afc4d683490762 0xe9612c814f066e) (w 0xe94680cd9b10b5 0x1a12108c21110a2 0xcca1d2c307061a 0x186c42848f591ea)) (q (w 0x16dc42288ad1a43 0x357612c85dd0bb6 0x250c6cccc971879 0xc3406481ab112a) (w 0x247435d86bd060e 0x14c419b89851132 0x9d40f1886304b2 0x141c40b885b1272))) (q (q (w 0x14ec6ae81ed05c2 0x84469a88290a7e 0x75a108caed10d6 0x175430d8851115a) (w 0x200c156825905c6 0x214469b8844915b 0x17742ed861b0b6e 0x2a5248ec1e310c6)) (q (w 0xfb420388510936 0x16dc2e788450b0a 0x14ec29e891d115a 0x69c107820b04e2) (w 0x366c40181e310c6 0x9dc13c89f68b9f 0x19dc1488bd703b6 0x1af435f85471286))))) (q (q (q (q (w 0xc3c0ba83391422 0x21bc42d814f0bc2 0x186c30a8dbd10a2 0x78c43182590a62) (w 0xb742ea88171006 0x176c2e788290b72 0x8442e788290b72 0x19de5158c0e8b9f)) (q (w 0x1bc42d817517b5 0xb7440b8dbd029e 0x2ab2456c80304b2 0x20a40d3891d829e) (w 0x16142038851115a 0x96429d853d0ba6 0x9c440181e310c6 0x317a456c20f0416))) (q (q (w 0x1d3c36849398936 0x2dc41a48817061e 0x282c42d81d710de 0x24e442285b71b36) (w 0x1bc0f18863029e 0x11ec51d88168e9f 0x113a40bcd9b03ae 0x21bc40b885b8852)) (q (w 0x1d3c1f685850c2a 0x12dc456853b0a7a 0x370410885cf1006 0x844138853b0a7a) (w 0x323a2e7c20f0416 0x5b46d183870a26 0x96403781df03c2 0x1dac36b876d0cf6)))) (q (q (q (w 0x21bc0f188630b8a 0x14ec20385850c32 0x173c43588510a7a 0x200c107820b04e2) (w 0x2e7c15841e38422 0x1ce43b686ab034e 0xc44327420b8ec2 0x200a40bc3090e9f)) (q (w 0x173c4358211173a 0x11dc2fb41e383c6 0x1bc44442118bc6 0x259422545cf829e) (w 0x169415148ad81c6 0x259634287529273 0x3ba508c2591681 0x78c2c340ef81a2))) (q (q (w 0x184a54ac53b0a7a 0x34465288b30eee 0x185454a4aad8936 0x2e7e0cf89d695db) (w 0x22f42ff8b4d1b59 0x1c6c362889b13ce 0xfb426587270e3a 0x11ec4318c070b12)) (q (w 0x14ec29e87cd029e 0x21bc2f081e30a7e 0x340454a8d2115da 0x22cc28989b695db) (w 0x2ab424d8ca5086a 0x5b414b443581a2 0x22bc4598776955b 0x288a3bbc0d110fa)))))) (q (q (q (q (q (w 0x317e2fb88af944e 0x3542690c3050665 0x5d41484d378e7a 0xce44c981e09aa3) (w 0x357620584229327 0x10926cdc04f06ed 0x110c4224da38692 0x316e23d8c5a9b53)) (q (w 0x310e27f8c4309f5 0x18326dec27b0561 0x31126e0c49d0ac6 0x36a2622caed0be6) (w 0x36a61c4835b06c2 0x1efc6c7809313b5 0x20bc41480d1108a 0x3dc0638da910c6))) (q (q (w 0x101c3d1806b0296 0xfb426784dd09b2 0xe84107853d0b12 0x24e0f1853f0a76) (w 0xc3c107c34913a1 0x13662e38763099f 0xd2426ec477182d 0x104c24f842e8a7f)) (q (w 0x197404947bf86c2 0x171c3b586d70eda 0x24e576886b10a2 0x1e8c130814b1195) (w 0x2116576886b080e 0x19326d4c63b0e89 0x9740f04dc384f2 0x2e541fc4dc982e2)))) (q (q (q (w 0x16226e5c3cf172b 0x24c422c803108a 0x14ec29e8c4510a2 0xd4c27f409383c6) (w 0x12841c94c4582ee 0x214420387a29b9b 0x2a523d1c14f0296 0x2e7442840938126)) (q (w 0x21bc576886b0c32 0x2112401c8030126 0x21160f1853b0a7a 0x23c426584711b71) (w 0x211442885cb0ed6 0x200c2c583ed0f46 0x21ac0f1853b0a7a 0x1e8e049886f15da))) (q (q (w 0x14c4401c8371b45 0x14c607c806500ba 0xfc41a38bc50995 0x13b461b8531068f) (w 0x239c3b6865d029e 0x1d8439c87631116 0x21ac2e5876b11e2 0x188c345453195da)) (q (w 0x2116131806500ba 0xd6c5b782190712 0x25419b833516a6 0x20a41f684091a2e) (w 0x14c4431882f0b12 0x1aac45e86d71a02 0x1db43b0876b0d8a 0xe841cd853d0b96))))) (q (q (q (q (w 0x53c0e781e30a76 0x21ac437861910a2 0x24c3d1858715da 0x24e0f1853b0a7a) (w 0x1d32058c0b10c99 0x1bc1c541e3834e 0x1a040d28a2a8737 0x178c22b85f6834b)) (q (w 0x32c067862e8743 0x14ee182860a8a63 0x345229ec0530531 0x1c2c24047a3829e) (w 0x20a61d9870b8d26 0x132a417c3770895 0x814335485188f2 0xf441ea838290c7))) (q (q (w 0x218e43181b090d7 0xe4a437c40d1ab5 0x8fc6b44a9587ae 0x2d645c74aed8c1e) (w 0x145e2c885169a03 0xa4250bc47d142d 0x190419989d703a2 0xd5a0e8c6c50d56)) (q (w 0xd244724d15805a 0x13c09f48e59446 0x16c06780f49a2f 0x30c06086e69b73) (w 0x18bc1b484329b9f 0x115c60b4dd18a62 0x375630c89729ba7 0x375e1a78bc50841)))) (q (q (q (w 0x14e4101863f0ead 0x18642468a6e8407 0x29be22c87568c7f 0x10bc6ecc3d711ed) (w 0x30405f4ddb8942 0xe461c884809bbb 0x368a6ecc3d51bb1 0x37864738ddf881a)) (q (w 0x37326f1c5c90ec6 0x14dc1014dcd8a62 0x37962c8860e8407 0x17e26f3c1550f59) (w 0x239c6d14de98a8e 0x78411c81b29bd7 0x14c45f941b383ba 0x12ec24c8bc71bdb))) (q (q (w 0x1d8c473840d0846 0x16c07a4def8b92 0x37ce298862f1be3 0x9fa6fac7090901) (w 0x6cc3ab818303fe 0x31fc335866708b2 0x18ac277806f06ba 0x32c06885310c46)) (q (w 0xecc448842f019e 0x18242ef860c83ff 0x302630c8c089bef 0x8e4336825d0d01) (w 0x8c0ee81b303c2 0x2efc5e181ff0042 0x37e606780d1117a 0x344003820303fd)))))))))) (q (q (q (q (w 0x1f820ffc0cf0196 0x193c3f0c7450bca 0x17e26fdc4770d0e 0xd846fc45e58bca) (w 0x19ec1468423084a 0x10bc3b188e70eda 0x17243b08891081a 0x10344394dfd95e2)) (q (w 0x37f66f18dfc9bff 0x2244217836103fd 0x28641e8839283ff 0x34429880070406) (w 0x1a1a003c42d0196 0x120438484a11712 0x37d2101c4bb0be6 0x37d625086871bf6))) (q (q (w 0x80c198825d16f2 0x226c11c84bb117a 0x19ec01181e103ba 0xecc0038bad0042) (w 0x1b5c212845b1b72 0xa346f187610ed6 0x1034211876d0cba 0x37f42e4876311ce)) (q (w 0x80e03780f4800f 0x17243b6865d000e 0x37ee270884e800f 0xd8424084ef14dd) (w 0x14c4315870f04fe 0x33c06580d10766 0x2bdc146840d0696 0x109445e8de31786)))) (q (q (q (w 0x10bc3b188e70846 0x17243b08891081a 0xdf407c814f15e2 0x22443b6865d085e) (w 0x239c20684250ec2 0x373213fc5c90ec6 0x108c21283b31002 0x1d8c473845b081a)) (q (w 0xd2c003827f0b92 0x1d8c473840d084a 0xdf407a40078b92 0x8407c427f8866) (w 0x1db432e8def0976 0x239c20684250846 0x9fa277c5c90ec6 0x22443b6865d000e))) (w 0x239c20684250ec2 0x3c5c90ec6 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,99517077594199),(7,1053962173398220933),(10,1053962173398220935),(12,1053962173398220947),(13,657604719426961424),(18,15975186632399147565061),(63,62871706577752443080212613),(73,235),(76,1121523314164293729),(81,62870636590030026458628232),(86,155037179535383),(88,102762089255492298718887940),(90,762603102947862041928107343876),(117,117659959279767),(119,56630687752230),(125,1139540462862303411),(129,1126021967399051411),(130,50583038066696),(132,66498963705999737574637701),(137,4746631082646245205065239020839047),(149,8228238752157246062732),(150,999917878961037335),(151,62871189992352237745176712),(154,67405731871198902352076948),(173,1071983720276615343),(174,1153051262415405230),(175,66524144902182),(176,77379554463065164230156433),(177,13691822245),(190,10773132750418941878276),(191,10773348927599370633253),(192,10773348923201055662084),(193,10773348927599370608644),(195,779215655408902277),(204,810742502202318980),(205,391858252256043046),(206,75264044833085625088704680),(210,2150079035656061487387155575750660),(215,886453927976544622506294968326),(216,10847144907794660253702),(217,732949363068065805943653335046),(228,819750800968704134),(229,1035923583082487942),(230,1035927981531652230),(232,15975150614050240872489),(233,3800484193329905958953),(235,1026920227353051177),(241,1333122118241820708),(244,8634116660276118233255),(255,4605506794436264793965202596388679528168480772),(257,18790817814),(258,1769972931565568044),(261,1697913689065578537),(263,229254952878133),(264,208915598770267),(276,140753461969069),(281,1067474069577007252),(286,1396146124410445839),(288,15680227885003563122702),(291,557135889458790364289495687303),(303,175925887344657),(319,12618834002147256344598),(322,118209647992979),(332,117661570228358),(349,68725651243040),(355,188574432346206),(356,14094852763866106617878),(358,153934379614225),(359,855785096552431766),(363,2892057),(376,15495814494059871223834),(378,1135011022027194523),(383,1108009767241474203),(384,14966907031),(401,113260906021007),(405,12819284126),(407,1139548160517742812),(413,887298196832829572),(414,896305396087570564),(415,950348591616016516),(416,124804368744580),(419,107607384908447333017559072),(424,186922480279557),(427,13691822212),(428,15302434948),(442,1932097572630167569),(443,126457663250566),(444,126458200121478),(456,12839492374438441771084),(457,1837526928123871308),(459,923326993851793540),(461,180325276221481),(462,932334193106534532),(464,1711436585126060123),(465,986377388634980484),(466,1842030525804879918),(467,119860593524899),(472,180326417072145),(476,126034501605920164077404172),(495,139104932896956),(526,119861130453138),(536,1540282755446358035),(538,549495785898303543),(542,569517405619501529370367164550),(543,1580821749363753036),(545,999917878962077846),(548,27716862046),(557,22817792091),(601,109409527963689),(615,229256563826741),(620,68727597735989),(622,186925366075460),(631,544993835538440279),(633,15436906723),(651,1612356293946564646),(660,130857387475110),(662,229254953050189),(664,224855966539780),(669,1153060608667254845),(670,117661570228375),(671,186925366157403),(672,9187491977934352736390),(676,1639370194458083372),(677,110025384225213620800815172),(686,247718872373968904),(687,77380550686334786272100524),(692,1648378493358686254),(697,131407076245678),(718,1927607717301207090),(742,130307497435268),(743,53332488519721),(748,1139547609419415735),(754,1711436585125773371),(760,138555311210682),(766,37783433323425291303231529),(767,14020966716625668907040),(783,213856219611140),(784,66524144877606),(785,216055242866692),(786,27716960366),(787,70730462401132714161070230),(788,15827612679809471152133),(789,222652312633348),(790,3318039),(791,224851335888900),(792,7748447747163028619411),(793,1878069770264739893),(794,3481897),(795,549492487162134560),(796,1585320401322639377),(797,1751958533056086060),(798,1265559329550417942),(799,1139534412930908308),(800,3547445),(801,1860016886029533206),(802,3219725),(803,3318029),(804,3350797),(805,3252503),(806,3173083187703512612868),(807,32039854985043497118449708),(808,1256562576193077324),(811,3449113),(813,3514649),(814,3547417),(815,3186971),(816,3350811),(818,3252517),(820,3350821),(822,3252519),(824,3350823),(827,32040113316021720032788484),(828,18790817824),(829,3547433),(830,15237560077027937501210),(831,15385134029617613914138),(832,1783483730447679532),(833,1819512527466643500),(834,1842030525603495980),(835,1751958535203831884),(839,3350833),(840,1769972933713313868),(841,1806001730732277836),(843,29319919505397767626555414),(844,68725651243061),(847,767554864691432559464991997956),(848,7674638263316085088398),(850,47833453879328),(853,3547447),(854,1824016129241759820),(855,218259904036963),(856,1878068121400131634),(857,37480611392548597437677612),(858,12987985061900917964832),(860,9076766473643772076103),(866,3547457),(867,3252551),(869,3285319),(870,3318097),(873,228703787860036),(874,27917623328),(875,3514697),(877,1945622115810689074),(878,3318109),(879,188022998622278),(880,3318111),(881,80273342496875),(882,756685010740740136),(883,1026900988382969956),(886,1134987379439861884),(889,1121531562179608760),(890,1711498158918287452),(892,1531349229846102070),(894,463926292795129878),(896,68725785681990),(898,31133049957879182753316886),(901,37480611550193828399530060),(902,963850593599782998),(904,1441184868859117585),(906,819735405523927094),(907,1035908187637710950),(913,210015110307927),(914,1008886589873487968),(916,810728206269186100),(917,70730683699002957085638806),(919,1878060425020145732),(920,3449189),(921,3481957),(924,3383655),(926,3449191),(927,3481959),(934,162730472685604),(935,309517049676330112222100930606),(938,1603340847750594596),(939,1860053722890649650),(940,762603102947862041928107630598),(941,68915560935102388437680265),(942,1117012568181407864),(943,1040455772025577638),(946,563017031751532604),(947,1108016365720871110),(951,1040455772025577641),(952,238047958810646),(954,360326455244275720),(955,68725785681975),(957,207264250519590),(960,3137893),(961,1153052361860325581),(967,66524480446514),(971,25300533280),(977,175930249846837),(980,8523364128893101547655),(985,86871217586308),(991,188023401308247),(994,1153060607928934576),(996,1121500773102297223),(998,1121527164602957921),(1000,8120664096),(1001,1035926876180766772),(1002,8523224525002509770911),(1004,9187491976835109216406),(1006,8153897773728505528328),(1008,960756323050454903268911308844),(1010,9445746396616225054880),(1012,14648255077280829849604),(1013,140754199961769),(1015,9224493560170953719986),(1019,6789217068525546537093),(1025,102762605831893554693193732),(1029,522466313918402277334697787524),(1035,37782842978067640652111918),(1038,51682885427222),(1044,37480611550193828399530053),(1047,609136020754357694537386868870),(1048,4361173682034490242070852326752391),(1049,25637544058),(1050,846777897163571333),(1051,3911083585281550499844),(1052,1116972980930379896),(1053,18858344516),(1058,14811038588914363713847305),(1064,1585320400517701664),(1069,15034163287),(1073,262474118076930293647676858374),(1077,180326282944580),(1079,1878069772278227021),(1081,1540287703718486098),(1082,13209309965288424726560),(1083,101167217877125),(1084,9076653869361651949718),(1085,846777897163497605),(1086,25636610142),(1087,188022797295638),(1088,779213455983067284),(1089,186925231865924),(1090,14021056788619290443844),(1091,25636356179),(1092,50582098542600),(1093,3416421),(1094,28412966809687127119544337),(1095,169328817659957),(1096,3383639),(1097,2810185),(1098,3383607),(1099,2547993),(1100,30240126795798),(1101,3416445),(1102,4612122919274463854624),(1103,563009333559541792),(1104,37783433323428041827393568),(1105,923346238124015764),(1106,2629913),(1107,130857387319462),(1108,153937466810400),(1109,51682885238806),(1110,609133602644387472758243901599),(1111,209463743840338),(1112,1013432525396541492),(1113,1540282755446104086),(1114,170427993726998),(1115,105015374364819),(1116,22817767511),(1117,1531274456344436807),(1118,3383679),(1119,3137917),(1120,6936791011218947203212),(1121,1067452076055625780),(1122,1139547610292125880),(1123,1612349146651205702),(1124,3137657),(1125,8120565792),(1126,544988887534764064),(1127,2810197),(1128,209460992016416),(1129,140754199961781),(1130,7674624745369370738828),(1131,4501501003276764282912),(1132,1724931989905735712),(1133,23019012164),(1134,67076518019104),(1135,3121461),(1136,2941271),(1137,2548021),(1138,1603468391099367460),(1139,3416405),(1140,2892117),(1141,139103590695108),(1142,4612122917624860950560),(1143,20871757918),(1144,3514721),(1145,1445708812874547232),(1146,20737130544),(1147,210015110414430),(1148,3449173),(1149,369332556396904484),(1150,7932928714643804070023),(1151,1031436478075805861),(1152,1261038134985228295),(1153,1873550777474744352),(1154,436899746759082016),(1155,8120926276),(1156,1013422626436186257),(1157,2793593),(1158,8120885316),(1159,25636610158),(1160,66526762164262),(1161,1477240606530576454),(1162,3137857),(1163,60479448154144),(1164,67077591662624),(1165,1585335794821480480),(1166,53329535508518),(1167,121504424468540),(1168,1112492474403037332),(1169,544991083940454441),(1170,544965795038437381),(1171,1121519466880360617),(1172,169328482099236),(1173,1153060608197492924),(1174,1153058408838643896),(1175,1837528577726980174),(1176,1153058408301519029),(1177,103366442524819),(1178,1153060609606778941),(1179,3579082725450399875080),(1180,1112492474403037348),(1181,1603372183831986244),(1182,140754468692149),(1183,18857984032),(1184,1053947328648847525),(1185,3416373),(1186,1153060607593390268),(1187,140754468577468),(1188,187470759501860),(1189,1535786853340037188),(1190,454917443937665060),(1191,1071983718196240553),(1192,1139511873076895892),(1193,7010591510958125162646),(1194,3514709),(1195,1153058410314768553),(1196,1153060607593250925),(1197,3449209),(1198,27985150020),(1199,8120926295),(1200,25636380763),(1201,1153060608801546448),(1202,1652879341253935148),(1203,25636356147),(1204,9335052421375286984858),(1205,9076626847212990808115),(1206,2793753),(1207,22817570867),(1208,8523224521153614774407),(1209,1153060609606820021),(1210,8191340745017036816526),(1211,131407076188334),(1212,25637544030),(1213,1720563080452825110),(1214,7932928714643804045462),(1215,436900847076130848),(1216,68727597662268),(1217,27917778976),(1218,32988906012704),(1219,32989040255008),(1220,208915598639164),(1221,208915598770236),(1222,4612100382582146220070),(1223,25637642463),(1224,1031425482020004013),(1225,2213825484169664528392),(1226,139104932700341),(1227,9076816018191502762162),(1228,1540284404713799750),(1229,53332488675398),(1230,169330361204789),(1231,1652879343401680972),(1232,33551602663466231273193518),(1233,609133602681357522099328303254),(1234,3449175),(1235,1724930340168548374),(1236,549490837424848966),(1237,12618969110135272038422),(1238,3449161),(1239,436900845464985608),(1240,3579082725450534092808),(1241,3579091732649788833800),(1242,3137847),(1243,549490835277103142),(1244,1720443784515035223),(1245,238047824592932),(1246,1121496924677243028),(1247,50583038066710),(1248,1878069772278267964),(1249,1387141674270367780),(1250,14021128846212858257453),(1251,828762948898160788),(1252,2793801),(1253,616563056637840618469367021703),(1254,139102919516319),(1255,6789194545579271790725),(1256,229252738285621),(1257,9335160511064274591891),(1258,13209264933140576002086),(1259,170427993727014),(1260,1139539361270186146),(1261,67102098387169056237207694),(1262,77682671420237203461447816),(1263,810740300292784168),(1264,12545182136589078683686),(1265,1603340847750471748),(1266,609137228278080628430688403604),(1267,229256563826765),(1268,563017030879117394),(1269,9224412492627606724791),(1270,9076816018191838306487),(1271,226507784814684),(1272,3121495),(1273,3514711),(1274,32988570320918),(1275,262474420308376188456381071364),(1276,3221487638),(1277,616564868735153834017265303702),(1278,1139511873076895877),(1279,208915598770268),(1280,22817824836),(1281,9335160511064878760114),(1282,833265998501306502),(1283,1153058410315120854),(1284,68725986746421),(1285,139104933036216),(1286,77380550686334786272362700),(1287,2941239),(1288,21476286561),(1289,27716984926),(1290,23690453086),(1291,12987070831176427241489),(1292,180325276237865),(1293,68726725247027),(1294,140754200355000),(1295,22817841244),(1296,8191210155471317229718),(1297,186923755470930),(1298,197366028582950),(1299,3121493),(1300,8449626689443103457372),(1301,218254266122244),(1302,633901773084911518939671339176),(1303,414375150881374216),(1304,14564376673),(1305,114861087508179586625601596),(1306,8389402677),(1307,140753462198353),(1308,18791800840),(1309,8389361717),(1310,130855843790957),(1311,1139547059999326328),(1312,15302434981),(1313,180326685523976),(1314,18791276552),(1315,9076816018191838306482),(1316,153934379614230),(1317,3579082725450534387744),(1318,180324605132841),(1319,1783483732595425356),(1320,125356405727284),(1321,14020088513049064480837),(1322,1108012515215138985),(1323,1053946228801650850),(1324,4612172457768705720352),(1325,18791718944),(1326,1333121018595975206),(1327,963862685744357416),(1328,125356539945014),(1329,1878069770264805436),(1330,1139547610896007344),(1331,139104932790487),(1332,846777897297813668),(1333,9076816013242425368754),(1334,77380587498732848476881044),(1336,2531609),(1337,3984951637364395507720),(1338,1531393202660483108),(1339,66525822763076),(1340,2924841),(1341,1121499673590669445),(1342,92370050818182),(1343,828761849185280148),(1344,207263780880439),(1345,210029538820164),(1346,3481929),(1347,8191075032088595030158),(1348,8707709976289488437393),(1349,1031448573240713380),(1350,22079488068),(1351,103366442524835),(1352,125909249663140),(1353,227055459819558),(1354,15053043121985788936263),(1355,1121499673590669476),(1356,11275468809),(1357,1265564827779727392),(1358,436899746758787080),(1359,1121500773102297238),(1360,1139536614974136484),(1361,22818627666),(1362,1108012517093875847),(1363,140753461944496),(1364,139104932913336),(1365,216195324652552200),(1366,169335864131637),(1367,1040454673789214919),(1368,162730942472230),(1369,609133602681335011797570863156),(1370,62870636662092569238446216),(1371,3137895),(1372,136905708282040),(1373,136904701649080),(1374,1824016129711661132),(1375,1121523316177813670),(1376,187472101801992),(1377,3121509),(1378,9076811514592278274246),(1379,972895730301067411),(1380,14021128846212858519629),(1381,51683221233686),(1382,9076694401758298259591),(1383,4095641104608263618604),(1384,188570942341128),(1385,1139536614974202029),(1386,569516195697485668369336287366),(1387,24093081710),(1388,1612380483202375778),(1389,56631023558678),(1390,2924825),(1391,1531349229711802420),(1392,1531349229711843380),(1393,77379554463065167451390111),(1394,9445746394417134690464),(1395,136904701575352),(1396,136904298922168),(1397,9187514495383337353363),(1398,7748182558004563227751556237852711),(1399,8117504253864033755205),(1400,66526762426390),(1401,1153060609606820028),(1402,9224227824150620029087),(1403,8389599326),(1404,846777897163235461),(1405,8117414171977224282260),(1406,1153060609606852796),(1407,1022420481855627428),(1408,1022418282630906004),(1409,1040457422433992870),(1410,8523224525002509566087),(1411,3800421137435416903702),(1412,67102393539577835217404049),(1413,9076798001593969074199),(1414,8449437547608159715461),(1415,9076626847213997645974),(1416,5132071146352543551689834926194838),(1417,1612349146651205670),(1418,8523251547150365401238),(1419,45084674916360),(1420,9076816013242291151026),(1421,67102172214685994126139542),(1422,8301827554674377588872),(1423,8117414159882596286597),(1424,1612345298226176038),(1425,1139540462862303355),(1426,9445872497403912102053),(1427,71939277558301698171330705),(1428,6494006103054195196039),(1429,195719848542244),(1430,335889),(1431,186922480230409),(1432,77380587570812985120686244),(1433,138553766936645),(1434,1333157302144147492),(1435,218256749289476),(1436,9334975842585475760268),(1437,93702081444539958680616982),(1438,13208332683068297371689),(1439,436900846270414856),(1440,21475631152),(1441,7932901679850289528979),(1442,153935319138323),(1443,76473266007791356970631330),(1444,74357461301979076122427542),(1445,13208332681418425835527),(1446,6510305312),(1447,544961945942654984),(1448,170427993473043),(1449,20804198419),(1450,27985068100),(1451,186923487027268),(1452,193520556793888),(1453,53332622934048),(1454,170429872791574),(1455,1153060607593251003),(1456,21542207496),(1457,115461677146726358398419094),(1458,13208332681418425950249),(1459,1135007168165814326),(1460,162730942472228),(1461,7674633752568625479820),(1462,7674638256168252801157),(1463,1720545485649223727),(1464,180326685605929),(1465,53199119357156548477517959),(1466,3137817),(1467,1585335794821365792),(1468,208924121587772),(1469,29058932784),(1470,8120967216),(1471,208915598762076),(1472,208915598639163),(1473,229256563884124),(1474,210014908588079),(1475,25636585579),(1476,3129451),(1477,74960337625144171764678804),(1478,9150431836806961201300),(1479,4575283472122610548780),(1480,4575283473772683313201),(1481,13135613059886018494500),(1482,32040076400018327283007504),(1483,1639378441399271473),(1484,21476384800),(1485,8120508448),(1486,8120967209),(1487,170435509936181),(1488,1396146124343336982),(1489,18791604256),(1490,1711554783766782029),(1491,193520556818524),(1492,1612345298024325127),(1493,1603350193599430733),(1494,153934379614213),(1495,544994935318528068),(1496,102762605831901251408805892),(1497,1612345298024915023),(1498,8120434696),(1499,66522601144328),(1500,270246217769156630),(1501,1603340847884836932),(1502,1603336998922854436),(1503,25636462686),(1504,9076798001593970114583),(1505,25636356155),(1506,13134536697925876686916),(1507,8120434710),(1508,1612345298225651719),(1509,14094897806459651350560),(1510,15053020599039849799758),(1511,108312969494662),(1512,99143944944950097314693188),(1513,1026940575633997924),(1514,940944446718709452741915803692),(1515,1333121018260430853),(1516,136904298651817),(1517,216195324518334472),(1518,3088713),(1519,14094897793815267631136),(1520,1585320401457242144),(1521,74356870862035935812698271),(1522,103912238424156),(1523,923346238124064922),(1524,210014908981327),(1525,195720251220036),(1526,25636487227),(1527,7637744768021773295756),(1528,1040449725315408017),(1529,1837526928593756238),(1530,32947139744651717431099436),(1531,1837529677708247086),(1532,9334899274795613192337),(1533,74357461319984127709347974),(1534,175930249535520),(1535,1819512527466668073),(1536,1108012517094252719),(1537,981902380337037398),(1538,238052656504864),(1539,68725651234848),(1540,139103590686901),(1541,3221561376),(1542,563003286044246048),(1543,1783483733065326668),(1544,4026794006),(1545,436900847075794976),(1546,945818230016643570405973803052),(1547,186923151482948),(1548,1477236207812411397),(1549,1139510223473770644),(1550,31133566403654604560826376),(1551,23690182724),(1552,186931137445956),(1553,5192923330552278053928259091398818),(1554,7674638256168252850309),(1555,77380587624850132395589752),(1556,1153060608197230779),(1557,1585320401323024416),(1558,69823657410009289765077124),(1559,121500598534152),(1560,7674633752569565028492),(1561,1477290084553752584),(1562,131406002446470),(1563,108211847827261846859669536),(1564,1396172513025081391),(1565,11437445226701466550279),(1566,51509735027116656698627264127892078596),(1567,1612345298024800335),(1568,74355948497810652570968233),(1569,881501563282706316697627066372),(1570,1603336999258103813),(1571,186923755470853),(1572,563016480049487932),(1573,1711436586065690677),(1574,138555311210687),(1575,544988887400448032),(1576,193520556818449),(1577,557139212270719285252192338054),(1578,9335174032859279843512),(1579,1540353673946349638),(1580,1153060609606852828),(1581,68727597736033),(1582,125907236061293),(1583,4612235516962333753426),(1584,29319919527919614859411478),(1585,1603411766250586180),(1586,5050929127631403058307235876880481),(1587,66525017374773),(1588,125909249466541),(1589,886454532439467932373360123940),(1590,129757876101284),(1591,129757876101316),(1592,52896666541324006669254792),(1593,3691814546196360548097185681571974),(1594,6752265023136403062824),(1595,815243901531111464),(1596,609136019573626447386241253544),(1597,1121527164602982497),(1598,4575283472122610548773),(1599,846783026873813153361980653572),(1600,56631627497508),(1601,25569476718),(1602,486444291670556740),(1603,1031425481885761669),(1604,1603468391569203268),(1605,4612122917624860639254),(1606,8188272750),(1607,8389599342),(1608,20871856238),(1609,1540278906820018231),(1610,25637544061),(1611,1387164214124494853),(1612,1720441585491435542),(1613,66524144902166),(1614,454914145738424328),(1615,233650919079944),(1616,50582098542614),(1617,18791276566),(1618,1544788004340949014),(1619,8302034753247350751377),(1620,9445746397716004733073),(1621,9335065933273747423377),(1622,68009715161149554038136982),(1623,66525151657992),(1624,945892588104166460805685567520),(1625,3579082718850914066440),(1626,188569935560726),(1627,1139547611500126389),(1628,3726683693039764258852),(1629,9076770979996205965462),(1630,140754200355032),(1631,237502900961340),(1632,270246217567698966),(1633,197367035363369),(1634,8302034751044568457297),(1635,9076798002144061571207),(1636,9445746397715736666272),(1637,8191327264457945768071),(1638,169333179736117),(1639,16711950551),(1640,139103590695076),(1641,1031448573173334148),(1642,1481732111664201783),(1643,9445746397716005191839),(1644,25637412989),(1645,8707894651363075236021),(1646,74357461319992924943204486),(1647,153933775552529),(1648,74357129229057803783684231),(1649,1153060607593439420),(1650,1130525566757953671),(1651,1153051260939018415),(1652,127008962543780),(1653,170430141227061),(1654,9224385468831423414426),(1655,1153060606787821713),(1656,495449291633590304),(1657,1540287703919812690),(1658,923334691372802184),(1659,77380587633867218932375588),(1660,170435509936178),(1661,140753327743152),(1662,6936696432327499325573),(1663,1153051260871901359),(1664,871547268379142867151990652960),(1665,9076798003793396162710),(1666,1139536614907412668),(1667,7932955736241568268438),(1668,126457663250599),(1669,8523224525002509721750),(1670,8302025743848535490655),(1671,1139548160517439581),(1672,810740302977540228),(1673,1031424932129874068),(1674,13691822217),(1675,67102725513416617487417479),(1676,9224480048822248685746),(1677,8449455565305607004329),(1678,633901773380122498155723169954),(1679,1040432680737775752),(1680,21476384816),(1681,463918595878346793),(1682,887308094182588581),(1683,71335072983966311997833381),(1684,8707894651363075195048),(1685,633901773380099974108192080040),(1686,9335174023513095176360),(1687,1040457421293019305),(1688,563010433071169568),(1689,227055460081719),(1690,136903694672041),(1691,1896075923175522391),(1692,136904298913976),(1693,14832672933),(1694,1139547610292175032),(1695,15906414724),(1696,68725987065888),(1697,188022327394323),(1698,188023401275411),(1699,6789217063577542893701),(1700,77380403053828803833544864),(1701,56631023558711),(1702,1396149423549374502),(1703,108210298300736012535848998),(1704,11363649245956354228265),(1705,1612349146651205719),(1706,153937466810376),(1707,1153060607593193645),(1708,1540287703248683030),(1709,1878069772278186061),(1710,22818742364),(1711,1153045214564819104),(1712,1711436586065559597),(1713,999917878961823879),(1714,999917878961578119),(1715,8523409190731656716435),(1716,32040039493016630860300332),(1717,169328817692725),(1718,8634089656273022886021),(1719,1585320401457225760),(1720,1697916439925325892),(1721,9187451427393280720950),(1722,139104932520105),(1723,32038674249289996760563716),(1724,1071983720276615337),(1725,8707899145068238733486),(1726,53332488675360),(1727,1008926177124515936),(1728,32039854985043494433767428),(1729,1477234009930588228),(1730,999917878961954963),(1731,828759099802173573),(1732,1062975419295572101),(1733,188022327492687),(1734,846777347407683748),(1735,1040455773166313607),(1736,1648378493358686257),(1737,32039854985039646143070212),(1738,102762605728309663215173636),(1739,1153060608667295932),(1740,3457034751262653465545754037217756119296213010),(1741,126457663250575),(1742,9076870067985174806567),(1743,1108016365720846375),(1744,117661570228361),(1745,22817841234),(1746,10920927384338698674184),(1747,1108016365720846471),(1748,1643872141999194156),(1749,1396172513025105961),(1750,115456917242671316058193964),(1751,29058318344),(1752,1612349146651090995),(1753,10920936392637465042952),(1754,463926293131092009),(1755,13691822229),(1756,153937466695687),(1757,8707894651362471149736),(1758,170428262178854),(1759,819750800968704151),(1760,1720442134777831503),(1761,25993897608793307228454916),(1762,1126035161940901971),(1763,67102725612504056029503623),(1764,1333121018059104264),(1765,32040076400018327148748816),(1767,1026920230843105380),(1768,123625283092460846325055492),(1769,186923352809540),(1770,139104999973045),(1771,13135613059886421262413),(1772,210015110160455),(1773,14094852772111974023247),(1774,7748447760357436604563),(1775,22817841239),(1776,27985223767),(1777,8121000023),(1778,25636487267),(1779,123706333732904),(1780,14020088513049668321325),(1781,27985223762),(1782,32040113307020572118671364),(1784,153934379532295),(1785,15090697708021584379908),(1786,4237285884061690168670412224629107525400510508),(1787,115461750888668854173417566),(1788,4605506794768693489846747126463354349145104407),(1789,67103500528896230858514528),(1791,188023401332823)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2676384,get4 s2676384 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2676384 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x103413fc27f0849 0x373628982b694df 0x22f424084590c21 0x32c32e8df30e1e) (w 0x239c21284230766 0x17243b0876d0ec6 0x312a6f7c40d15e2 0x11dc63f85330a72)) (q (w 0x378c0ff835d1bde 0x2bc444d876d0cf6 0xecc3b08891085e 0x239c2068423084a) (w 0x184a0ffc5c90ec6 0xcc414b8df90a26 0x1d84448842f117a 0x2bc43b686410cf6))) (q (q (w 0x239c20684250846 0x7740f085c90ec6 0xd4c0108023175a 0x1974206842503fe) (w 0x1d8c473876d0cf6 0x37ec1c941ff8b92 0x3e41f683d10292 0x14c40378a1908a2)) (q (w 0x29bc2498429085a 0xecc238845b1122 0x1b5c2068423084a 0x19743b188e70ed6) (w 0x17042e487610eda 0x21bc1c94de383fe 0x37be24f84a10bc2 0x205412e83311be9)))) (q (q (q (w 0x7fc5d6845b1136 0x19741a984230766 0x8c0ee81e10472 0x1d8c473840d084a) (w 0x1c2e4876d0cf6 0xa5a0ffcde300c6 0x8c0f081ff0662 0x378c0318bad084a)) (q (w 0x190433d865d081a 0x17243b188e70eda 0x14c41ae839283ff 0xdf61be8a449bc7) (w 0x1974206842f084a 0x22443b188e70eda 0x291624d85c90ec2 0x5e414b41ff83fe))) (q (q (w 0x116454a4df3861a 0x200429886110c26 0x259c14a44598766 0x1db432084590046) (w 0x1fcc2118425117a 0x1034217876311ce 0x2bc42e487611122 0x120222cc1ff000e)) (q (w 0x1c240118297061e 0x12841c986870a62 0x1db4320865d14de 0xecc40087611122) (w 0x116c2068423084a 0x239c0ff87f308b2 0x1e00385c90ec6 0x1c277837d085d))))) (q (q (q (q (w 0x22440ff8801084a 0x1d8c3b0865d11ce 0x1e20685c90eda 0x1d5a0ffc3111bd1) (w 0xc242f2437d855e 0xd2c1ae8d8088b3 0x2a56177875689df 0x14aa588c0931621)) (q (w 0x177c3084d81838e 0x37d65ca838a9bd3 0xa5a0d9c66b0365 0xe4a6fcc16f061a) (w 0x8740f04dfb8bce 0x179c1eb870a83c3 0x15a6fec6110c26 0xf3c2644e018112))) (q (q (w 0x1c241ae86869c07 0x293a384c3b30902 0x212a702c47f08ee 0xe341c84e07891a) (w 0x382624687c28723 0x2cc61828aad1661 0x382e2a68d050c32 0x2cc62a68b311255)) (q (w 0x13be1a2836309dd 0x1d5a688c02f1a21 0x59c168428f851e 0x169c2824e0d82d2) (w 0x384630c88209c1f 0x31ba5a8c0d316a1 0x384e40888131186 0x1caa109c0930425)))) (q (q (q (w 0x24c2af472b8126 0x276604989d88abf 0x189a52bc09314ad 0x24c50646278126) (w 0x25060498940941b 0x3a4f2c09313c9 0x24c00a400f8126 0x660498018802b)) (q (w 0x44a611c0931845 0x24c68e41138126 0x2d1e0498b469a3b 0x27ea6b6c0931ad9) (w 0x24c0f449fb8126 0x7a61d683828127 0x2a5270ac1cf000d 0xd8c2194a9584f6))) (q (q (w 0x88c2a4436381aa 0x37be3178dee9c2f 0xb3a70cc00f0e51 0x239c5114e1b81be) (w 0x387e1a48bea9c3b 0x388600780190e29 0x1bb2711ccab0f29 0x5438b4e258032)) (q (w 0x10ca713c00f0032 0x233c6ac4e2986b6 0x386600a8e189c57 0x15442834e2d8032) (w 0xa9a718c1891c5f 0x1432719c16902ca 0x38de0c48e358aa2 0x38e600780190dc9)))))) (q (q (q (q (q (w 0x6ba71dc3bf0c05 0xfc2194e3d9752 0x3c00a8e24807f 0xc1c18686829c4b) (w 0x39062a6850c9c7f 0x33a2721c4ed09fd 0x9ac1094e45831a 0x3fc1094e4784ca)) (q (w 0x276409381210102 0x392e0c68d8c9c93 0x393619383250425 0x1092727c4ed035d) (w 0x6146c64e518766 0x394e115860a9b1b 0x39564268d2f1095 0x395e18681790521))) (q (q (w 0x38e20f8c04703e1 0x547104e39802a 0x396e1408d0a9cb3 0x254a72ec1bb1c35) (w 0x230c2c34e5f9c9a 0x398e11f81b09cc3 0x1140d8867117ed 0x326415b8513047e)) (q (w 0x364a732c40d0866 0xeb43854d938696 0x1a441a886229ccf 0x144c11f81b10cd6) (w 0x184c3bd85e707ae 0x239c70a861101a6 0x10bc02188bd0ec6 0x170c3b08891081a)))) (q (q (q (w 0xa043fb435195e2 0x36406f87248cd7 0x1db432e827e9cd3 0x10343b0889111ce) (w 0x1f0a735c5c30ec6 0x364c2124e6d92a2 0x1d8c473840d1cdf 0x32c250849f0b86)) (q (w 0x3992735ce6b019e 0x1d8445e88911c2a 0x170c3b686ab0942 0xc9c4a94e1581a2) (w 0x129c2568e2c92a7 0xd4670a83509ccb 0x38563078d910665 0x39c630c83fb09c9))) (q (q (w 0x28867268a210425 0x3812739cb850665 0x39ac57b4e759456 0x5a468587e29cef) (w 0x31642a68e0e9cf3 0x22f41d98dfc9c1f 0x170c3b08891085e 0x39dc25b8e6b081a)) (q (w 0x378c2174dfd921a 0x39de56786129bc7 0xd8472a847318fd 0x10342178d8b06b6) (w 0x22441d9834b0692 0x24346fe85c30ec2 0x11cc2774d8b9cd6 0x32c2178dfd1042))))) (q (q (q (q (w 0x17243b08af11122 0x39ac206890d1b16 0x602003c00712be 0x12846c9490d843e) (w 0x1e1a8800692bf 0x170c3b088bd170d 0x1e00383518a72 0x5943e589bd0fd9)) (q (w 0x295c7268c4095e3 0xa042dc82a514fe 0x37c06c8838970f 0x248472688789883) (w 0x2c6c52b82ab030a 0x362e3358b871882 0x23866ac88e11641 0x1eea590ccdd0a55))) (q (q (w 0x1ee406386fd1576 0x26f468989e502da 0x2bc43e087af0b72 0x344e73687ae99bb) (w 0x4d26c5c1551b15 0x4d6587887914ae 0x248453f8e5f14ad 0x129c3ae848b026a)) (q (w 0x19ac6c58c41095a 0xa045788cdd02aa 0x19ae23d8d7c826b 0x4d44298d7d829e) (w 0x4d6003895110e2 0x36326c5cc410f81 0x36361938e4d14ae 0x6ec6c582cf0f82)))) (q (q (q (w 0x4d406080c31072 0x1eda09ac0070fda 0x2e1c6898cdd1afa 0x3a25c3c00715e2) (w 0xb446c6824503e2 0x16e41408a57036a 0x150c28586e683e3 0x10942fc83430692)) (q (w 0x356437f88e71136 0x1c9455d87e3081a 0x5ac00985e11afa 0xc7c15081f10fe2) (w 0x3040638429060a 0x320438b41f18186 0x393437382d1037a 0x5b42dc840d01be))) (q (q (w 0x2534275852a8543 0x2b3464083490f76 0xa8407487b90376 0x16e4140840d0852) (w 0x113a150c18502da 0x2a3c1504cdd8c2e 0x30c0f88a971c96 0x7c609a8b870182)) (q (w 0xcb4405834114d5 0x27946c680c10186 0x2c3c16a81670376 0x16e414081f1153e) (w 0xcfc2d94135826a 0x11ec56541f18682 0x9946c342a18936 0x10a45ec844e970f))))))) (q (q (q (q (q (q (w 0x1c40c85b90bb6 0x2bce30b8af29a27 0x84c1358da103f1 0x229c3b7825307c6) (w 0xb5414385af059e 0x4d468948a78b72 0x344e0c48aa0826b 0x4d416f82db1031)) (q (w 0x1ac3d24135800e 0x36365aa86a29b17 0x5b44a64da1881a 0x15b42934dfd8546) (w 0x397e242875c9cab 0x139c2718d5f07f6 0x224471485289cd7 0x13fc432872d0ada))) (q (q (w 0x10340f9816d0dfa 0x295c1328349000e 0x67c6fe80070fda 0xacc15b82730b32) (w 0x10341a480d11b42 0xa826fec0071056 0x4d46fe42a181a2 0xff4201875c9bfb)) (q (w 0x10944b688a89c53 0x54431c48a9881a 0x39b620384e88c73 0x12b46134e7b8c32) (w 0x12b43ae4c278bd6 0x18646138d489cfb 0x554438831f1baa 0x39fe2568e70984f)))) (q (q (q (w 0x3a0624d8ca510fd 0x38ac5114e8381a2 0x2c1c4324e2b881a 0x9940f9819f0126) (w 0x1fb452b83150636 0x7cc0248838960f 0x21ec72380c103f6 0x1fb45838d1b0556)) (q (w 0x27cc5374b07831a 0x1aa4473865b14df 0x10345834d1b8d46 0x344003885d1056) (w 0x37f409a80071056 0x2dce0388b72960f 0x5126fec61918b1 0xf041ab4e85848a))) (q (q (w 0x22be45785fa9d0f 0x2244744c0d11ab1 0x10341b083830d9e 0x3a36150884a9d17) (w 0x1424747cd3f0a0d 0x183c2b085269d23 0x1bc44488c929d27 0x10341a48361084a)) (q (w 0x2c1c30d89569d2b 0x36366c682b29d2f 0x1bca746ce8d10bd 0x3a6658384291d2e) (w 0x354c1c18561146d 0x8dc2b44a3786c2 0x1ab43a8860f14ae 0x324c457835d08ee))))) (q (q (q (q (w 0x28dc41287e30bc2 0x103451985430a8a 0x1f8e1a483050b6a 0x1f8c4168e8910cd) (w 0x22f454287330efa 0x1bdc4aa88910e72 0x10341a484250de2 0x4d449c861b0b6a)) (q (w 0x1a7a3f1cb071d32 0xd2c01c8333043a 0x226c21285f91b9e 0x1bfc36286ab11ce) (w 0x17840688d590e0e 0x1034411885f10ae 0x33cc6b9469f860a 0x3a244264a339042))) (q (q (w 0x219c1b086de946f 0x22445198a370542 0x10341a484250de2 0x1a7c3f1844f0b6a) (w 0x16942da8939054e 0x2c1c09a84291d32 0x1bec2cc87708d3f 0x1f8e6d787068ee3)) (q (w 0x28ce2068c811049 0x19c43078e630571 0xd7424f85450726 0xd8c649887f0a06) (w 0x1aac44888bd0e66 0x1bec37886f70b32 0x1bf42f08425129a 0x5b42068a3301a2)))) (q (q (q (w 0x1bf215cc3490b6a 0xae4416886701a2 0x73c15cc5b502da 0x2c1c74b869f026a) (w 0x127c0d68e6e9467 0x18445a982b70942 0x27cc35588e70f12 0x17846ac87070dfe)) (q (w 0x208c42f885701a2 0x103474b85b51466 0x176a519cb07026a 0x2c1c09a81cf0572) (w 0x10a4519844f0d3e 0xae474688228573 0x282a15cc1351466 0x18542ee469f996e))) (q (q (w 0x2c1c214869f089e 0x167c50542b98572 0xa9c2d28ab88d3f 0xd469f4a33831a) (w 0x2ae251bc5090a0e 0x6345198a370b42 0x169451b82a69467 0x28cc2274cb78b42)) (q (w 0xae40c68cb70bb6 0x1c1215ccb070852 0x84a382c369035a 0xa941558283030a) (w 0x9a45b94a3394ae 0x2dce23d89be960f 0x3212679c35b1925 0x1c92642c34f076e)))))) (q (q (q (q (q (w 0x368415b4d3f8182 0x2b446ac4d5381a2 0x62568c8130fa6 0x204a6b9c4850916) (w 0xa844074daf9576 0x1946f786fe9b9f 0x204c5688d590e0a 0x36845a880d1081a)) (q (w 0x202455d8def8eee 0xae40038819026a 0x364c3558b529cc7 0x10346ac87050e0e) (w 0x398c6d7870581a2 0x206c3bb84a1093e 0x1c40c81351012 0x4d44048dcf0572))) (q (q (w 0x10826d7c2b91036 0x1640fb494b9296 0x2384568816d033e 0x10344088a510dfa) (w 0x39942724dcf9026 0x180c0ac87af0ab2 0x1ac23883ed0f26 0x185c56884210706)) (q (w 0x239c06880071032 0x324c3818a850dfe 0x1412568c40d0fa6 0x2b4427a83431186) (w 0x373c2eb859f0b42 0x202430b8a1d01a2 0x20646d785f3026a 0x2022461c0070572)))) (q (q (q (w 0x230c4078ad19d06 0x3a2a15cc1350572 0x11441a48e2b198a 0x1f040aa80d10852) (w 0x1c068881d0926 0xb8400381351056 0x14c68b48c38572 0x1d7429481010532)) (q (w 0x5541fd857b0802 0x151445e8aec998b 0x22bc4a586f10622 0x331427084711446) (w 0x67c159859904f6 0x21c42f08d531b42 0xd240aa8e6b0c32 0x1f04206842908a2))) (q (q (w 0x1c068881d0926 0x2bb62468c269297 0x20ac461894b10c9 0xae41708007026a) (w 0xae4170885d10a6 0x233c1b148c3800e 0x13fa467c40d1446 0x230a3b8c4210ee2)) (q (w 0xb8441580d11d02 0x230e09a80070572 0x252e1ae8cd510d5 0x10042868d1503e9) (w 0x3524270857f0b06 0x13bc3524c2788a2 0x10a461381491152 0x11dc238818d0d4b))))) (q (q (q (q (w 0x346c15b8b53033e 0xb84429882b01a2 0x20ac3bb8493000e 0x3da613c00705c2) (w 0x13c45144cd5927e 0x2b6c15988650b2a 0x1c0c680d11a36 0x1c170882b05c2)) (q (w 0x53c5b94c27984e 0x20ac068840d184e 0x1a925b9c00705c2 0x346c5a982b7033e) (w 0x124c238885301a2 0x34440e818d08ae 0x28dc15446a5800e 0xc7c432827309e2))) (q (q (w 0x34468d8adb0566 0x1c43886a5031a 0x3444618b731d02 0xae409a82e11056) (w 0x124c3bb42b9800e 0x252c0328e748d4b 0x34cc5a980f506c6 0x1bc4355865d1122)) (q (w 0x10341a48ae10df6 0x4d4404881101a2 0x7f40be43638572 0x19bc15b87710362) (w 0x18ac35587330cce 0x288c46786fb0dee 0x19420683491c56 0x1aac32e8b5301ea)))) (q (q (q (w 0x10341b184230df6 0x4d440481cf01a2 0x20721b1c2b91022 0x1664642477181a2) (w 0x252c355870b0566 0x2b843b886fb08ae 0x2044068840d0692 0xae41b181351012)) (q (w 0x1e4c2468caa8ee3 0x2b2c0a4814b0926 0xd8c40d8771137e 0x4d440480d1081a) (w 0x33ca1b1c2b9101e 0x1bc43b8cabf1122 0x206420684251bde 0x1744af48c3800e))) (q (q (w 0x324c383865d01ea 0x34420688c309de 0x2d4c15b8777033e 0x230e23b80d11a36) (w 0x5240a58cab0f25 0x230c40d8471119f 0x20a44548493101e 0x207422b88c30942)) (q (w 0x4d4404836301a2 0x67c3b848c38572 0x10846a98def0de2 0x1dc60038819081a) (w 0x204c637854313d1 0x17843b883430e0a 0x12844618363081a 0x2024068881d093e)))))))) (q (q (q (q (q (q (q (w 0x32823b8c2b9026a 0x34440e8493119e 0xd0c3828e12919f 0x127c250836309ea) (w 0x4d440480d1103a 0x233a1b1c2b90ee2 0x1dc440d8363091a 0xae440781351012)) (q (w 0x123466b43639186 0x34474083628e0b 0x4d609a82b91012 0xae60c68cb712ad) (w 0xae21b1c48b1cbd 0x35cc70c42b985c2 0x1ac3c94771890a 0x84c0498e549187))) (q (q (w 0xaca049c5a70bda 0x1c0c355873f1b62 0x38b2381cd590e0e 0x3562467c4830912) (w 0x252e1a4840d11b6 0x21fc2498cc509c1 0x9d46c649bf8dfe 0x12841ae87009597)) (q (w 0x2b2e2068aca8e03 0x6f4228820f137d 0x21940aa8acb1056 0xd24214894b0f82) (w 0x178418788af08e2 0x39cc05a49bf881a 0x190414b8df302f6 0x109435e87850df6)))) (q (q (q (w 0x26fc0678b73841e 0x1784187840d0692 0x1c42e8007026a 0x3d24dfc00710e2) (w 0x32160678c2780ba 0xd241078b730caa 0xc3c2f08cc5881a 0x238c6754cd7826a)) (q (w 0x158429448e3911e 0x345e0de88a699e7 0x10944a6828f0de1 0x26fe30d89be851f) (w 0x35260688d1b19d5 0xd0c62e4d539046 0xc3c44d89d11896 0x1c1c37f8641155a))) (q (q (w 0x27443694aad861e 0x12842708d9307da 0x351421780cf0926 0x1b4e20683611ab2) (w 0xd6c2bd8d0d085d 0x1b4c4328d2f1af2 0x178455687c102aa 0x11c418789bf081a)) (q (w 0x21c409a8a3b08ee 0x1b4e2148451000e 0x1aba62ec0fd1071 0x1ac44f98a4f1ab2) (w 0x1aa41a284a1093e 0xacc565881d0d46 0x1abe2f08275081a 0x364a40ec6410525))))) (q (q (q (q (w 0x1dfc212898908ee 0x34c380881d0df6 0xc3c20686af01aa 0x35627a80d384ea) (w 0x1b4c00381351056 0x1b4e4df800710e2 0x312a380c1bd1641 0xd0c2a18425144e)) (q (w 0x1e1a40ec5090a0e 0x39344fd49bf9a6e 0x289e4aa8e6e93f7 0x1b4a565cd491059) (w 0x168428446d38c36 0x34de369861c9a1b 0x1ac414884f70bf1 0x2c4a27bc9431136))) (q (q (w 0x335c4254ad795ae 0x335e09a8a350da6 0x22aa6c6cacd0679 0x21540a780c70936) (w 0x21ca6d0c6d319ae 0x219c206834911b6 0x1fc42148d170936 0x1b4c66b885510be)) (q (w 0x236e6d08d3705be 0x22626d0c42d0a31 0x236c6d7c82d01a2 0x335c42a814f026a) (w 0x216c69a48db8da6 0xa4a66bc6d31a6e 0x1cec3208e3d0b32 0x34de21289d10df6)))) (q (q (q (w 0x1b4c41080d50269 0x4d206accd711b6 0x20b206ac0d5146a 0x35442a8cd71d06) (w 0x1aac67540d58da6 0x11fc23b864e8da7 0x13e627c842491b7 0x1a8a66bcda90a91)) (q (w 0x103435782b309ee 0x13de13a85e1061e 0x1d72357c40106ad 0x138c3f284a70802) (w 0x20723f2c45109d2 0xc9c16c4da98b42 0x11c40aa87e49b63 0x1c2148a3b0f82))) (q (q (w 0x21c406a8853026a 0x21c409a8a35000e 0x100427447e5800e 0x129c256875d06c6) (w 0x16e43804dcf9cd6 0x2d865b083348e03 0x1faa6f7c13b0149 0x289a70cc7e501aa)) (q (w 0x10bc067869d0942 0xd846a28d59052e 0x28746d4882502da 0x34c4118aad1572) (w 0xc3c51d8cc508ee 0x1f9406a85e1081a 0x19b469b4a27826a 0x33c2508d931c0a)))))) (q (q (q (q (q (w 0xd846ac8d45085e 0x11dc09a81cf081a 0x371c1ad8c569a6f 0x10a472a8b210a56) (w 0x13c440e81e50b6a 0x208c5568d37104a 0xc3c51d8cc501a6 0x289c09a85e1081a)) (q (w 0x13da069ce190fca 0x38643d884f781a2 0x55409a80d3103b 0x2b2a069c135103a) (w 0x4d43f280d50fd6 0xb7c50e40d381a6 0x109436986fa903b 0x2082369c40d0692))) (q (q (w 0x34c09a8a3509ee 0x1fac6d744f79c32 0x34c27b8855029e 0x34e3f280d5026a) (w 0x3560b2816703e5 0x33ca27bc5b51641 0x169c68947e586b6 0x10944148422944f)) (q (w 0x9d465a887e955b 0xa5418681809597 0x1c242194c578526 0x239c4f984250846) (w 0x103415986a30d52 0x1864069470984ea 0x16541478b72996b 0xfc07a428f8b32)))) (q (q (q (w 0xfe06786550dfe 0x2dce0038cb510a5 0x109421183531bd9 0x126c5b94cb5881a) (w 0x33ce1a4828e998b 0x1c7464b8ded0989 0x32d437d88e70c82 0x380c36f4cb5829e)) (q (w 0x1bc447388910e3a 0x33144558cb51bbe 0x33cc09a8b73029e 0x53c20688ab019e) (w 0x33ce09a8cc516e6 0x132269bc14f1155 0x1c7407c86df06fe 0x1bc4473865d1122))) (q (q (w 0x6d416c4da98df6 0x39345a385a10b5e 0xd0c2388e370a0a 0x15346d484250846) (w 0x21740a787ed081a 0x1f04068882b018e 0x33145b98cf31a6e 0x1c225b9c00701a6)) (q (w 0x391c67f4709893e 0x33ea18cc31913b2 0x153418c8c291c8e 0x5542288dce8633) (w 0x1c4298b730852 0x360a662c0070f82 0xa3c37b8cb5150a 0x33c2068349084a))))) (q (q (q (q (w 0xa3e0a7849b1156 0x16bc1438e550425 0x32d62de8e4d05b2 0x33ce662828f0269) (w 0x10347078da91545 0x25fa551c85d029e 0x103424d8aa308e2 0x1c6798cc5029e)) (q (w 0x2b2a551cb7301a6 0x53c44c4acb81a2 0x34c30a8aa296e7 0x20a64148b54998b) (w 0xa52679c0d10e11 0xfdc1c44cfb82da 0x345e16f8d169a6f 0x29546c1c9d91845))) (q (q (w 0x36be3f588249b53 0x1ac0a4848d1c45 0x382a6e7c0f501e6 0x108c1a18a6108e2) (w 0x37b64a188e7084a 0x120c2b580891c41 0x32ac53280a70f8a 0x1ac3ca815704de)) (q (w 0xe0c1c383ed00b2 0x373c065842d1b26 0x37b432a86d1007e 0x36bc3f588210f62) (w 0x33140698aa3081a 0x4d424f84a10926 0x2b6c41486fe885b 0x315a414c40d1ab2)))) (q (q (q (w 0x19bc0d7859909da 0xe1c032862b0cce 0x1bdc3208739150a 0x364c21286fb0de2) (w 0xd8441480cb019e 0x4d40e7840d085a 0x127c25080d30be6 0x34c2f9813519e6)) (q (w 0x10b62468c22835f 0xd6c52a848d1b05 0x1f3c6f686ff085e 0x36bc3f585b51042) (w 0x2082333cacb081a 0x10bc37f8d751bda 0x6bc565866706c2 0x2a8c0698135081a))) (q (q (w 0x5b467b41af998a 0x1684411854d19a2 0x113c2ea828f0b3e 0x4d420684291aea) (w 0x12dc0698aa3198a 0x126c09a8acb035e 0x19bc71e40d3835e 0x32c067862b0e76)) (q (w 0x13b44a5817b16aa 0xd842068c810692 0xa3e0688b72835f 0x23ea333c16519a1) (w 0x1392337c1750692 0x276a414c3e107b6 0xfa62b883e707d2 0x175c50e85b91049))))))) (q (q (q (q (q (q (w 0x204452881d295b7 0x2dce61a8bfa83a7 0x19be33785991299 0x1f8c43f4cc582ea) (w 0xd6c0cf8abe99e7 0x5d41a4866e99ef 0x360e3f18d588cdf 0x20240d380d111c1)) (q (w 0x1bc6c148e19026 0x1d6411b89d89b5f 0x37b62b087cc9b9f 0x84a3a6c67b0e99) (w 0x4a40924e0395ea 0x386653880f49c17 0x1612710c56b0b19 0x1442954e238ad6))) (q (q (w 0x18d439f8c6a9c57 0x217239fc1750d4e 0x24344474c6b8a1a 0x29c414b4e5f9252) (w 0x39ae137858e9cc7 0x84a73ac5530b1d 0x30043058e898aaa 0x181c745c5a70bda)) (q (w 0x2ad61338ab49d1b 0x14a465a80df0531 0x27640aa81c31cfe 0x25fe0a7897e9d2f) (w 0xb6412782430b19 0x36aa74cc2131c9a 0x24544b3473f8e7e 0x3a6e112858e9b57)))) (q (q (q (w 0x167c2d08d2915f9 0x141a57ec6150a9a 0x141a694cdbb1d36 0x1f9274dcdbb044a) (w 0x16e450347e5833e 0x12dc30a84291d3b 0x19be206866e9d3f 0x2b44337828f1045)) (q (w 0x30041094ad19d3e 0x3a8e2d385ed1d43 0x215c74c80c71b05 0x17b42d587df1d46) (w 0x15542a98bd307f6 0x381c303860b0bd6 0x19bc425806f0f72 0x3a662dc8615081a))) (q (q (w 0x190401f8df91b9d 0x216418286fb11ce 0x15b474b403f8fbe 0x339a6e7c9d90642) (w 0x2f4c2a987c50802 0x14c4387848108aa 0x10a46e788571b06 0x39fc3ef89d90be6)) (q (w 0xecc1a5884b02aa 0x381c01f8423084a 0x3a64337806f0f72 0x354a01fc615081a) (w 0xfe568803f0cde 0x18542468e8b15e5 0x29ca240c5b90f96 0x74c276847112b2))))) (q (q (q (q (w 0x185424088130fa6 0x74e037881114a2 0x18042688e23119d 0x12046e787ae8903) (w 0x1f2c30a8429197a 0x12043e98b168903 0x2944206806f03a6 0xb8c55d41d3901e)) (q (w 0x204440781d311c2 0xfe2068ad1007e 0x1854214848d1d39 0x2bf42eb82e31a5a) (w 0x512240c61503a7 0x74c01f46019c9a 0x373c746403f8c2a 0x1eb43e38429091a))) (q (q (w 0x3a7c3fd81af0ffe 0x6be30a82ad0b72 0x1fcc0d786d30fe9 0x6bc24087fc835f) (w 0x2d543c2403f807e 0x123c2c485611bee 0xd0c01b83570776 0x14142838e9b0642)) (q (w 0x153420684f11b76 0x11c44bf41af8936 0x30520e9c49b081a 0x266c6fc847908e6) (w 0x158c2b284818936 0xd842a681d31bee 0x27cc3c487070c82 0x21740d7886510e6)))) (q (q (q (w 0x21a440c88050cde 0x103401f88530936 0xa4c2ca8dc083a7 0xc144ec82370902) (w 0x27cc320878903a6 0x21941b088730e0e 0x1034429849b035e 0x19bc42e87ed10d2)) (q (w 0x6be01f8819100a 0x19bc42e848d1255 0x123469541d38c32 0x1864337885d0a9a) (w 0x206440281af03a6 0x3934395403f807e 0x1a40a58bda835f 0x12063158e3e83a7))) (q (q (w 0x2cfa02dc05b01ed 0x24d2337c14f00de 0x70c6d846d38bbe 0x156c7298aa08e57) (w 0x23866d58984919f 0x1072395c5bd0e55 0xc0c235c0bd08d6 0x2742181c28713d6)) (q (w 0x17c0ef49358686 0x25fe2db8c5480bf 0x1f124cdc2db1cb5 0x5ac33347c58c32) (w 0x2a862de8c008ccf 0x22b2568c5bb1691 0x16fc4d148ad8b7e 0x2bf62f98e129347)))))) (q (q (q (q (q (w 0x2792519ce331465 0x6ac6a749e59c66 0x2d5618f89329693 0x3552583c153160d) (w 0x168469e4bdb80de 0x12345164c019416 0x339e30b8c55863e 0x21cc4698cbd1049)) (q (w 0x53c07c86531122 0x1762695c40d0936 0x113c695882105ba 0x31522ecc6150852) (w 0x315630a82dd1802 0x2c5c1ad831f0859 0x10b63e7806f14c2 0x15341ef829d18d9))) (q (q (w 0x16d4554842d1a57 0x298458b442d8c2a 0x10b441283611812 0x1bc20685d918aa) (w 0x216455f8860885b 0x67c212835b09de 0x368c15b8b511926 0x127c47388951122)) (q (w 0x348c67986550ca6 0x1bc21680d117b6 0xb74554442d881a 0x1ff2277c42d0fea) (w 0x1bfc4738c011b46 0x1766206849b10e6 0x17643fd86170bad 0xb742dc84ef0ffe)))) (q (q (q (w 0x1fea277c42d0fea 0x1766277842d1d06 0x123449e8e7f1c71 0xd244548149132a) (w 0x34ac3fe48a98c2e 0x10b455487ad1152 0x13ba2ecc5d909de 0x15343fe48a99d06)) (q (w 0xc7c2468da30c16 0x103464986ff11ce 0x17643ff836109de 0x10b445487fb0c2e) (w 0x17b4744442d807e 0x13be4ec86070c16 0x1b6a2ecc8150269 0x1c2435585390a6e))) (q (q (w 0x103413a8acb19d6 0x1c262ec80d11d02 0x1bdc3998beb01a5 0x22a620683491b46) (w 0x2b2e0a5806b01f1 0x34d258bc4071cd5 0x34c41387eb19ba 0x10b42f987090852)) (q (w 0x32dc66e85da8e13 0x2d46170818d0572 0x2d44454885901a5 0x10b621687090852) (w 0xfa384c4a71cf9 0xfe21688691546 0x84a454c5a70c11 0xc7c7518e4d0606))))) (q (q (q (q (w 0x13c42de872b15a6 0x21cc42e88650502 0x194c47388911b46 0x10a403780f90caa) (w 0x20ac01f87ed081a 0x10b43e0814f0936 0x126c0a788ab018e 0x20125a8c42d10a6)) (q (w 0x10b44348b511546 0x1f042f98aec9547 0x2a8c01fc03f0852 0x2c245104aa3885a) (w 0xfc4294aed9c9a 0x10b455180d11d02 0x10b63218652807f 0xa52321c1010281))) (q (q (w 0x238419a417382e6 0x2a8e2b7821291c3 0x2c26034814b19a9 0x1aca5a8c4711939) (w 0x96c12e8c559786 0x32760a78b41066a 0x139266ac15509c9 0x3a144ed4cdd87fa)) (q (w 0x15944778c3899e7 0x348e30a8cbc91df 0xd5a695c5531a39 0x1c01f4d3d8776) (w 0x13c46938c6c807f 0x41e083846e9a4f 0x26641ad89790a51 0x25e624d8891117a)))) (q (q (q (w 0x2d7e18f8b5f0425 0xd026a7c0190f65 0x354e00a8019001e 0xa4a6aac5a70c0d) (w 0x5ec05a4dab860e 0x193a6d8cdf3052e 0xb5c0794dcf84b6 0x37ce1838bfe85af)) (q (w 0x5a60b4816705a9 0x6ba658ccb10991 0x2820d7c5bd02d2 0x4c608081311ada) (w 0x2340a24d6d823e 0x11442744e13895a 0x1eb4034878c9c47 0x39e4453406981f2))) (q (q (w 0x229e0de850f05be 0x1c0638080530edd 0x84a163c2c7085d 0x15841644e53848a) (w 0x1c6c2948891117a 0x126c34b84c906b6 0x126c44389788593 0xcf43b74979917a)) (q (w 0x5540984e5b8682 0x34464d413180f6 0xa5c10b83389937 0x177c7494e6b861a) (w 0x32aa73cc59f0b4e 0x70c2774cab82b2 0x25e60de89789cfb 0x1f4273ec1671cf9))))))))) (q (q (q (q (q (q (q (q (w 0x3a261828e85829e 0x6ca745c35b07d5 0x33c02d41b38c46 0x32944da897a80b7) (w 0x337a4bdc49b116a 0x40c00c49b58296 0x3a3606887b099bf 0x3a5e018802d0141)) (q (w 0x275a724c1531c91 0x16547394e998342 0x3a7604480a09d37 0x2fda27ec17509f9) (w 0x23d46a84bf78d0a 0x2244459829291eb 0x3cc32a86531286 0x3a962a68d269d3f))) (q (q (w 0x3a9e2d185b105a1 0x3e2754c597085d 0xfdc3ca4e639cc6 0x3ab61ff879a9d57) (w 0x336a757c1a701dd 0x23144958d2d0b4e 0xb8a462c54d18b2 0xe9c19f4cdb855a)) (q (w 0x355e6ab8b5e9d63 0xcda759c23f0c9d 0x99c1094eb584b6 0x3ae61b08a4c9d6f) (w 0x14c2547ca8f0f95 0x22446584ebb80c6 0x26944cc4cb1917a 0x13245e583cf0f0e)))) (q (q (q (w 0x38fc19a49998936 0x165c21585149d7b 0xefc1dd85048857 0x3afe2b98586877f) (w 0x39fa760ce4d0f59 0x55c2724ec382aa 0x3b1e06f82d89d8b 0x10c2764c0651831)) (q (w 0x9dc6d54415882a 0xc7c5928b5e8863 0x2d7e0bb8024964b 0x3b1a6d5c3c30c11) (w 0x18ec3444ec7838e 0x283c159468984c6 0x1842215c59b0856 0x1b1445e83350da6))) (q (q (w 0x1392369c7270e36 0x13f442c4a0f82b2 0x32e42cd894c89fb 0x3b2e0ba8349129b) (w 0x5400780190dc5 0x3b3e62588149d9b 0x1ef2768c9150c1d 0x38c3de4ed382aa)) (q (w 0x3b5e2b587669dab 0x2b0e70f8ac316f1 0xfec30d8ed309cd 0x210c1a88869089a) (w 0x1de43988e1e9da7 0x29ec18788149db3 0x2b0e4368ac3060a 0x268c16e8ed91d9d))))) (q (q (q (q (w 0x2b0c37180e51ac6 0x11346c285390a66 0x22fc6254ac390da 0x268c16e88150c1e) (w 0x14cc37180e51ac6 0x358e6c285350a72 0xa5c6c2c16d0a11 0x3422767c2dd102a)) (q (w 0x113422189a315ce 0x1dfc3208ece9347 0xb7440a8c4b061e 0x16b476683551346) (w 0x1ef407187d91a06 0x113456188591ac6 0x21b42df85390a66 0x2b0e1a888689347))) (q (q (w 0x3b4c41388431346 0x120c2448ecc9347 0x38ee71d8ecc9ac7 0x3b362228d030b52) (w 0x38ee2d484171c75 0x11041ad806f0ee9 0x52476680c71c76 0x137c271880107da)) (q (w 0x25fc226861705be 0x268c6b1835110d2 0x210c41385bf1da6 0x268e46488f68eeb) (w 0x210c3ba84ab0f79 0x37407286e28eeb 0x64c72687bc9ac7 0x2b0c54f831f152e)))) (q (q (q (w 0x358a3f3ced50fce 0x2e22561c2db13fa 0x21840cf8b13156e 0xb6c5618d0b05aa) (w 0x1f9c42c81d71002 0x213c14085bf0a6a 0x11ec4f747e79086 0x21b42998b89117a)) (q (w 0x14523f3c84f0fce 0x110a4f7c5370a6a 0x26742114ab788a6 0x239c2388305133b) (w 0x195469683df1286 0x1bc76580f910b2 0x205429b8d751002 0x53c40a8a3510da))) (q (q (w 0x213c3f3835110d2 0x6921a8c8270eea 0x150c62541a58342 0x1f9e30d88548eeb) (w 0x3aa2561c3b50a91 0x62589cc3f07a2 0x2b3414c4d6388de 0x14ac16a856b0876)) (q (w 0x6ac56b4e3b8a4e 0x149402a81c895af 0x169457a4ea98a4e 0x25545374ecd8b3e) (w 0x9d46e14a6f8cb6 0x2ed43c7803b00ca 0xec07c4dc3978e 0x294464488109d9f)))))) (q (q (q (q (q (w 0xca612983289da7 0x203276ac14b0f19 0xfc3eb4ed9807e 0x361c03a81f89db7) (w 0x3b761a48bba80eb 0x8b6283822d1b75 0x77a76fc4ab0f81 0x150c4f149f793ee)) (q (w 0x239c445860b084a 0x3b8e25587b29dc3 0x1102772c03f1805 0x12ac3824ee78b5a) (w 0x111c25580e69dd3 0x3e4010842681cf 0x1c7447387270cba 0xde621d83789dd7))) (q (q (w 0x3bb607280dd0675 0x53c12e83111325 0xc441848d689327 0x3e401d8bb09ddf) (w 0x7d2778cc4701e6 0x3bce0c78509005a 0x2d8a3b3c5b50ecd 0x20da5b1c59f0b52)) (q (w 0x109c211803b0042 0x1d3a01dc0f301f2 0x1d3e44d8a631702 0x1102464c8c916dd) (w 0x1102531c5a50b62 0x32f277ac33d067e 0x3be62268ef78c36 0x23da77dc03f103d)))) (q (q (q (w 0x52c3884ded9bda 0x158424988f69dfb 0x361c1358e4c9dff 0x1d0436b8ec89e03) (w 0x1dd428647419c7a 0xa5c149816d0b2a 0xeec6bd4775861e 0x75c3fc4d7b872a)) (q (w 0x1fca781c80d1c7b 0x368a782ca510736 0x14aa783cecb0b2e 0x31b2784c16702d6) (w 0x4c5904f0b8a9a 0x7a2590c16b02ce 0x10fc25141e98766 0x262a786c53f087f))) (q (q (w 0x262e2e187631136 0x30fe61f835f0705 0x5ac0b2854d0a15 0x3c4620884229e1f) (w 0x3122789c3db06ed 0x31265478423060a 0x5ae0b581651521 0x1d8a548c0071071)) (q (w 0x11ec5c1c5cb1706 0x1de43988edc9e2b 0xf141dd80a88e63 0x242c62443bb86ae) (w 0xb360a582cc9217 0xa62624c0070fad 0x256427d48299052 0x3c5e5d98aac92b3))))) (q (q (q (q (w 0x3c662c8859308ba 0x110278dc0e315d9 0x17ea78ec5b7089a 0xc3c6604f1f88ee) (w 0x195c0794f2184ea 0x11fc21f4f23818e 0x25b46d14f2588ae 0x300a793c40d17b6)) (q (w 0x12946634f29800e 0x3cae2d687cc998f 0x36ae2d383c11b55 0x1c42446c14b1119) (w 0x13b461b471182a2 0x239c4458b929e5b 0x3cbe43a864e9727 0x132a4b8c07112e1))) (q (q (w 0x3b5a798c3f108fa 0x8bc0ae4f3386da 0x14120aec207044a 0x12bc6814f358a9e) (w 0xfdc47987109e6f 0x12641f786968e23 0x6b421680f68d2f 0xf9c220442d80ba)) (q (w 0x3da1f3c5bb0a4a 0x2fea479c05d0082 0x13c43af4e2b9c56 0x2cc05c811c9e73) (w 0x47c17a81269e77 0xc142cb895885eb 0x239c44589d1084a 0xfec30d84de92b3)))) (q (q (q (w 0x86410b82969e7b 0x11ec5d28c4e9e7f 0x3ad466b85f69e83 0x17fc5c088150bc2) (w 0x20da7a1c47b029e 0x2dc41c383ef0086 0x29247a183491446 0x1b1432e89ad00de)) (q (w 0x2054393871f1dd6 0x226c473847b029e 0x3ad455e86829e87 0x3d1e2a7858e9e8b) (w 0x38b244ec49b1139 0x3d2623083dd077a 0x84a7a5c2e30bad 0x121c7164f4d84a6))) (q (q (w 0x3d4601f881a9e9f 0x163455383ff1c59 0x20c2028c309ea7 0x54c2b78e2d1eab) (w 0x12c404689da9eaf 0x54c7a98f570ae6 0x294449b4f5984de 0x11c42478e2d0632)) (q (w 0x150c3974f5b8f96 0xf7c3058d931022 0x2d4c07b8305019a 0x1aac32e849d066a) (w 0x1c9c38e86d30d8a 0x18545a688150996 0x1b4e1fb806b1036 0x1b647aec65d1595))))))) (q (q (q (q (q (q (w 0x3d7e1fb806b0716 0x383e1a18e0f14a1 0x1ac1fb8f5b1ebe 0x143c4e68f590f26) (w 0x206c0a786151aea 0x3d4a7accf51101a 0x3d7c3c94f579eae 0x13bc70782651eae)) (q (w 0x1ebc4e687cb08e2 0x3d44406881b0c2a 0xfdc7ad86d29ebf 0x18543d789cd00d6) (w 0x53c40d8d751012 0x1b4e7af8f51101a 0x3d4c7ab8bef0ae5 0x1e4c137815300f6))) (q (q (w 0x36c07087290da6 0x1ebc28789cd1eb2 0x3d44406881b0c2a 0x39d62028e748da7) (w 0x2a6e1fb8a9b1595 0x3bd27a9c0e30f5d 0x3bd661680e101b6 0x3d5e5f88e751c59)) (q (w 0x11c47078c331b51 0x1f2c03583f70996 0x3d5a6d4c7270db2 0x3d746d44f5784de) (w 0x206c4e68f570f26 0x53c30a87af1026 0x20342db881b0da6 0x29e40ef46d39ea2)))) (q (q (q (w 0x13ac12c819f09f6 0x1f342c685290a86 0x123c7a74a798b0a 0x1f2c2b5856d09de) (w 0xfb43ee8e7c9b53 0x1f7630a8a790a52 0x150c3628b990c09 0xd6c5268a730db2)) (q (w 0x3d2c4088a510fba 0x1b4c3f9806f0b6e 0x1f3427585a7029e 0x3d4440686151b52) (w 0x18546d48c7b1036 0x1cf44ea47dd9036 0x38c17149d58d56 0x29e62a6881a94e7))) (q (q (w 0x121c1338cff1c59 0x11c4388848f0f26 0xf7c696830513b2 0x1b4c3f987cb029e) (w 0x206c30a8a791036 0x3cb41a38b8e8e23 0x1c846e48b571dba 0x19ec473888b0e72)) (q (w 0x1b6436886cf150a 0x152c6d1434789da 0x1954473888b0e43 0x29e6356874901f2) (w 0x29e45ac88e916ad 0xd1c78283ef07e2 0x2054528806f029e 0x1b4c3f987dd1026))))) (q (q (q (q (w 0x14621a3c7111022 0x38b2369c4ed1986 0x3ba2388c3fb0802 0x206c3d7844d0c2e) (w 0x206c76c8347101e 0x357c3b884e2868f 0x12ac0aa877195ca 0x8c47a647dd8f5e)) (q (w 0x23a6179858f0b1a 0xe1a53cc3e51b35 0x18943784b9986ca 0x34b6032838a99ff) (w 0x6926cdc46b05fd 0x2cf441b4da984f6 0x1e2c4ea8786967b 0x239c29f49d58c1e))) (q (q (w 0x124c24d8ab29cfb 0x3ba62028e2c9567 0x1d9c29380551051 0x2812796c5b509e2) (w 0x3d36292852700aa 0x17c27a7c1350fe5 0x3d4617f85b308da 0x25b65ed896d1171)) (q (w 0x1c8a7abc0ff0239 0x172c3b08f59917a 0x3cce2dd8f329eb7 0x132a7afc54f18dd) (w 0x16fc22542d785ae 0x1745154f6181c6 0x53c6274f6380ca 0x340a627c47107da)))) (q (q (q (w 0x1c4064f6588a6 0x14c044813e9ecf 0x13443b84f699e26 0x203c26a84d71e92) (w 0xe7c24844d5989e 0x135626a8f6689af 0x1dc640784850e21 0x178413788330b0d)) (q (w 0x30cc7b04c4f868e 0x175c3d7834505c6 0x313c3f9806f1e86 0x22f44d685f70a86) (w 0x1c7438d871f1136 0x11c41f684cb0812 0xe7c25b83bd1e92 0x53c1a385e108c6))) (q (q (w 0x135440c85b70ee2 0x126c50a84c6989f 0x53c627880d098f 0xd1c3b8847107da) (w 0xef424884d51032 0xd1c3b884b70be6 0x21ba50ac4d51032 0x11c42634c4f8bc2)) (q (w 0xd1c3b8814f07da 0x135a263c4d51032 0x296c68144d7877a 0x1c9c32e85b70ba6) (w 0x3c8c38f4a5b8996 0x7e47824f238996 0x3da404d8c7b0132 0x15ec2c18153027e)))))) (q (q (q (q (q (w 0x102452d871f135a 0x132c791844b08ca 0x118c1f68471142a 0x1dc425b84d71c5a) (w 0xef47a483470be6 0x203426a88190b6e 0x356a04cc7af098e 0x183c1598acf0b36)) (q (w 0x53c04c44098bc2 0x2ea461d40998ee2 0x18242ba860688cb 0x135606d8728898f) (w 0x135e2498f530885 0x10922bdc0850795 0x39da2c1c1830696 0xf5c1c147719786))) (q (q (w 0xf5e24e83ef0c1a 0x12fe02184bf176d 0x1d8c473888b1da5 0x17cc1a388190b86) (w 0x296e0a98f1a942b 0x30ee24e83ef0981 0x363a5b6c07316d9 0x2642714e7789e2)) (q (w 0x37416a44e389ce 0x1352769c5bf0512 0x9ec75944d581c2 0x125c64782b3056e) (w 0x13543d74eb390fa 0x2e9e4788ba689ab 0x2fba78dc5c30ed6 0x3fc1944f438102)))) (q (q (q (w 0x3d2609f814507d6 0x61e0de81871969 0x3a147a9c219066d 0x3dae0a78bc69ed3) (w 0x3cba7b6c0890149 0x3d8c52749c5938a 0x344e2788d129e5f 0xc601883c506ad)) (q (w 0x32c2589c3cf1625 0x89c7294cb18936 0x351c4de422785e6 0x351e0c581bd05b6) (w 0x4f2492c92501f1 0xa1c07f82d90646 0x394e2cb8cb88647 0x18c24cbc41b132d))) (q (q (w 0x3dbe14082a50586 0x70c0ad825305b1 0x30d43af42538b7a 0x30d620c801109e2) (w 0xa0417982bf0549 0x2c5414e8e90857f 0x16a400584f10606 0x149a05dc0bb0832)) (q (w 0x2dc05d82bf186a 0xa6205dc4f10b7a 0xb641f182bf81ba 0xbf4008875f0a4e) (w 0x13c414080bb0b66 0xa7c51b43038b7a 0x3dbc0598b15186b 0xbfc17b82fd0606))))) (q (q (q (q (w 0x13c42de80bb0b66 0x30415440bb8502 0x84c0c985070462 0x5c14084f10386) (w 0xa7c71743038176 0x2cc12982d50426 0xc0c05d80170502 0xaa2717c5bd09e2)) (q (w 0x3dbe0c985070462 0x3dbc10982bf04a5 0x1d7c29383e31c5e 0x4400b80bb0606) (w 0x2ee14084f10b7a 0xafe0cb8a371619 0xaa4109841d1631 0xa6451b8551073e))) (q (q (w 0xc0e00481970a0e 0x3a8c2638e870a09 0x71c293831f0a9a 0x131e2788ad30b7a) (w 0x2ec263803f0e19 0x65c51b8c1a898f 0x131e14084f1098e 0x34c2569c1651e15)) (q (w 0x214c24d8b19829e 0x323c4234c1b800e 0x2b4c3f84c1b9836 0x212452288549c5f) (w 0x306c71784c710e2 0x71c181833c898f 0x149c292815b02ce 0x2ec14084f10b7a)))) (q (q (q (w 0x64c51b8f6e8607 0x137a522c28109e2 0xd5c28285750aee 0x107423384630732) (w 0x114426382fd0b66 0x2b3402982dd05b2 0x13c42de81c70ebe 0xc0c2b080bb0502)) (q (w 0x15d44698a90838f 0x71c386833b0a0a 0x84c18180bb09e2 0x118c26f41c7948a) (w 0x15dc2d9800f08ce 0x114417b856b0aea 0xb741aa82a9098e 0xafc2848507146e))) (q (q (w 0x16f410981c7032e 0xc0c2b0828109e2 0x14f43af41c7948a 0x71c0e1857104a6) (w 0x71e181828109e2 0x15d44698c8f0fd9 0x71c0b28e2f0a0e 0x71e27883030ac2)) (q (w 0x94e2e2874d0ed9 0x32ba15fc6e51072 0xdcc6c0430380de 0x15ac00744c78b7a) (w 0xafa29ec33b06aa 0x5b40cb857511a6 0x291c29e85090a0a 0x67c0e18a450426)))))))) (q (q (q (q (q (q (q (w 0x14ac69785251e12 0x131c05d82810b7a 0x3a8215fc4f1038e 0x14241aa800f148e) (w 0x16f4522833d032e 0x13c426380bb0502 0x2ee0e382bf06da 0x340b2816b19a5)) (q (w 0x280a05dc4f10176 0x197416641c7882e 0x1c3da42bf8db2 0x1d362de8ec68a7b) (w 0x1fe2501c0e51609 0x3d9c40c4a45807e 0x306e01f88469523 0xf161e483c518dd))) (q (q (w 0xf261a48d710b95 0x8ec1ec84571341 0x1b1419986110c1e 0x2de43b088bd0eda) (w 0x178462583b70be6 0x1d8c44d830f1312 0x31bc69d8f0a995f 0x16543104cd38a9a)) (q (w 0x38541db899e8c43 0x115c2f089810bf2 0x1db436285e10bf6 0x1d8445e87631136) (w 0x323c57b83d90b8a 0x283e2038a0e933f 0x34be59b82370d01 0x198c30f84111b45)))) (q (q (q (w 0x259269dc05d00ca 0x17e24b2cd911192 0x35c61888333043a 0x7a44ff83af1225) (w 0x1dac36b87631136 0x252421249138b86 0x66e206819a9293 0xde26c0c0ff0285)) (q (w 0x55c709437980a6 0x32ae2468caa9c27 0x331a592c1651649 0x16fc5f14cc7882e) (w 0xc66333831897c7 0xf9a049c59f0125 0x16ec77a43e786da 0x23a611388e88ccf))) (q (q (w 0x2bb25fbc53517ed 0xf0c6bd4aed82a6 0x1a5e1ae86968787 0x61a5c9c3491725) (w 0x9840e94187801a 0x2c261308b0883a7 0x308a54dc14d1535 0x16f471d4c239e12)) (q (w 0x10b6066842c9af7 0x344417a822b024d 0x149c1218ea88457 0x129c66a4e158b12) (w 0x3bbc3f04cd5890a 0x159429a8687159e 0x97e188825e8fc3 0x25d271dc3fb07d5))))) (q (q (q (q (w 0xa6614c8015009e 0x13c4722818d1d1d 0xe4c24f861092eb 0x115c2fd4dfb9bf6) (w 0xfec5e94e878bc6 0xfc41f4e8f8802 0x39b630d8e6c9d43 0x11ec2f08d7117a9)) (q (w 0x1e1444d878b0d8a 0x303c7b180f897ab 0x21461f888509d47 0x3e40328b371945) (w 0x11e4239814f149e 0x1745a2862e9d8f 0xf2a5a2c0f900ca 0x31822abc0870aae))) (q (q (w 0x20ba77ac14f01a2 0x20be2df801101ba 0x3b5a176c2ed0565 0x13c479a801506e2) (w 0x34f470a43718b6a 0x13c42dd8197031a 0x84a76bcc6f18da 0x89c122826d1852)) (q (w 0x3c2630c84070b16 0x3d27b3c2e115cd 0x35c40d2406380c6 0x3dbe13e827b0b2a) (w 0x20925b5c40716d5 0x12ac3dd4f718b7e 0x3dd622d843e9ee7 0x21027bbc1550f75)))) (q (q (q (w 0x39c47134f79807e 0x3de44e6848d0802 0x3df64ac86549ef7 0x3dec3dd4f7f8692) (w 0x3dcc30c848d09ca 0xada7b9cf791eee 0x23da7b7c2b31ede 0x84a7bbc3d307a2)) (q (w 0x16bc1438f7b9c62 0x3a467798e909f03 0x3f408e82270285 0x122c7124a87950e) (w 0x20dc7b18b989f07 0x103c2088c3f149e 0x3e1607187c29733 0x1c0a7c3c86d01a5))) (q (q (w 0x3e1c424442b8856 0x2f6a381c807199e 0x1c0c2498d330ca6 0x2240e289da97b7) (w 0x1e9c5fd8e2b157e 0x324c0a4814b06b6 0xab432d89f301ee 0x3de27885b501a2)) (q (w 0xadc2ca819f1d25 0x3dc35487890566 0x1f0c2da80d109e2 0x3dc793885e81ef) (w 0x3abc037840d10ce 0x3de5ed8703039e 0x3de07b8ccf1091 0x2a1475c8abb10cd)))))) (q (q (q (q (q (w 0x217c5998ddf0dee 0xb7422688490e06 0x2f6e07b882d068e 0x21e43e189911c99) (w 0x219c6c187f1018e 0xd1c16e8bdb0176 0x1bc07b882d0b72 0x1134424840d0e06)) (q (w 0x34ce2068dae97b7 0x286422d83d11b25 0x2244542842510e6 0x1954329865911ce) (w 0x3ae26c1c361081a 0x257a546c40d151a 0x224445c887308ae 0x103436886cf11ce))) (q (q (w 0x22e41c883f89f13 0x103421786ff11ce 0x127c4af4f8b86c2 0x3e2450c8f8b12bf) (w 0x34cc06780cb06c2 0x1c3c5658a8d068a 0x2a341a585310dde 0x34cc06580cf1b06)) (q (w 0x1c0c25b886d10ce 0x34a2387c44d1092 0x101c66a8e250a9e 0xa3438181cf0c36) (w 0x360e5ed870f09e2 0x8a429382c315d9 0x16e430d8abb0ad6 0x360c7c4c3fd095a)))) (q (q (q (w 0x1fc40a587a70f86 0x1c3c27880f7105a 0x1fbc23681089b07 0x8ac23582ff02aa) (w 0x9cc1828033024a 0x8bc14a82970332 0x33a4637816d1a22 0x109445c834308e2)) (q (w 0x3e432a894311ce 0x73c38784f11b06 0x1bc07b882d0b72 0x1134424840d0e06) (w 0x3312084cbdb051a 0x2f6c084885f1666 0x1c0c2268849081a 0x1bec2cc89ba8213))) (q (q (w 0x8ae0ba8f071d96 0x175221ecacd0879 0x16e425b81090fce 0x1fda07bc0f7105a) (w 0x33b2084c28105b6 0x118424847038202 0x35ea387c123027e 0x1c9c65847e7837a)) (q (w 0x2f823fbc6530cba 0x2cbc36f49bb8936 0x1c7438d88e71122 0x21c236fc40d1376) (w 0x3e24ddc0f7000e 0x26ec42a87f70dbe 0x26ec24d88548dbf 0x2cbe1308aaa8fef))))) (q (q (q (q (w 0x21540a787f71155 0x11cc6c947f79376 0x239c21288b90dbe 0x3e406580cf0caa) (w 0x21b43fb814f00de 0x201c4dd8855081a 0x1fde16e85da8dbf 0x38aa36fcf870dbd)) (q (w 0x16ec257844b1ec2 0x10446c948ab882e 0x26ee2138423081e 0x12024bec28112f9) (w 0x1d4c6c84b33924a 0x2fb45f481b10ce2 0x6c635982ef1a9a 0x323c1848be912c9))) (q (q (w 0x22f43b686ab0bc2 0x6c410c85cb0ec2 0x2ccc10c8761117a 0xcdc4648f6b019a) (w 0x19743558b530d8a 0x53c74285cb0eda 0x1d4e2768bae8363 0x109c6d183ad1731)) (q (w 0x1ce436b895516e2 0xd24276872d0e6a 0x368c1db883692cb 0x2622599c349084e) (w 0xa8c51583051c0a 0x1df407a8273015e 0x1bc44aa865d0eae 0x210c59988370df6)))) (q (q (q (w 0x231a057c5e109da 0x1d5e2b1835f1986 0x259476e8bab015d 0x8ac406806f1086) (w 0x5b41a4875709da 0xd942768e43188a 0x1e2057c349149a 0x2f5c0e9821b0c92)) (q (w 0x9423f83930cf6 0x25540bb84270a7e 0x2bc39b873512ca 0xd245b88a4d079e) (w 0x210c55d884100de 0x1932012c451089e 0x31142088ba9167a 0x279c39c80f51b46))) (q (q (w 0x1b3c32e88e71116 0x13b401286d90da2 0x1bc4218abb1082 0x2122012c451089e) (w 0x114427a802519ce 0x73c227822b101a 0x1e641ad8e00804b 0x2a943da819f018e)) (q (w 0xac415982cd149a 0x1aac32e8a850e1a 0x1bec37b80c30182 0x165c0b68da314da) (w 0x13ec28188410b32 0x150c6aa83491dba 0x8ac406831f0c16 0xeb4207870a815f))))))) (q (q (q (q (q (w 0x29342138da3079e 0x1cd436b895516e2 0x174440f848d015e 0x212430b802505ba) (w 0x203425b83491086 0x2be228844f0456 0xf3c0e9c47f1729 0x2dc452684270a7e)) (q (w 0x197436b8955059a 0x140e1a487370e6a 0x2cdc3758b0907f1 0x29341e78e050d22) (w 0x174623f834916e2 0x5242038cd909c9 0x22f477e80f90f32 0x1b6436786c50cba))) (q (q (w 0x13ec62285f50ba2 0x368c29f84710b2e 0x140c0378349084e 0x74a2e8c843096e) (w 0x1e45af41d388ee 0xfe437586450c46 0x207c06486239592 0x10c1e7802505ba)) (q (w 0xb346e48b71149a 0x19ec542877d01ea 0x1bec37b89550cba 0x2034228806f0692) (w 0x12dc05785030456 0x92322c843089e 0x19142e8881f05ba 0x8ac40684510c36)))) (q (q (q (w 0x2e52012c0af089e 0x14fc5b883cf059a 0x1dac47389e70dae 0xd242e583030ec6) (w 0x2ffc0d28ab0815f 0x139c2568c028ba3 0x39b430d848b090a 0x2bc3da8407108e)) (q (w 0x3e416681490f32 0x20f40378843004a 0x13d4115880d03ae 0x123473d44e78cba) (w 0x3e416681490f32 0x75c41e806f004a 0x197427a822b101a 0x1ed2166c4e71092))) (q (q (w 0xfcc38544e782aa 0x2dc4526840f079e 0x19644738a851b46 0xd2407c88890caa) (w 0x210c0a584b700de 0x1e640ac8e7a87e7 0x2124012848d07e6 0x203427a81d7107a)) (q (w 0x10c4fa40258456 0x18bc0a582610bea 0xe4c0e98c4509f6 0xf3c1d685970822) (w 0x29346d184270a7e 0x1b6437d873716e2 0x941a48843059a 0x8ac40684f503ae))))) (w 0x4b 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,991319),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,657604719426961424),(18,117654522871849),(24,1613965),(29,102769025321356900470194208),(31,2072663),(45,1261055727171272711),(47,1333091880732508167),(49,153934379532293),(52,1261100265244852256),(58,6789194545579406000262),(63,62871706577752443080212613),(73,9335183031808640229538),(76,121510062096436),(81,62870636590030026458628232),(86,155037179535383),(87,84629419604036305424220201),(88,102762089255492298718887940),(90,762603102947862041928107343876),(93,127008962437301),(105,11342266455),(106,101166882300067),(115,40878324964733532166222064296324644998),(117,117659959279767),(119,56630687752230),(123,138555177050236),(125,1139540462862303411),(129,1126021967399051411),(130,50583038066696),(131,75566055071195379099197599),(132,824258248953725061),(137,547235391754325861582219911303),(149,8228238752157246062732),(150,999917878961037335),(151,62871189992352237745176712),(152,68007944116079295816859781),(154,92915846799412),(173,1071983720276615343),(174,140752924811429),(175,66524144902182),(176,77379554463065164230156433),(177,13691822245),(180,1107986675685154966),(181,15369609379),(185,1387137825644027909),(190,10773132750418941878276),(191,10773348927599370633253),(192,10773348923201055662084),(193,10773348927599370608644),(195,69822218352271570802712709),(204,810742502202318980),(205,47833453879334),(206,75264044833085625088704680),(210,262460819782225059435908317188),(215,8523224525002106986646),(216,4464589503479815790632),(217,6003845798770920023015486570676228),(227,9335160511064878801074),(228,819750800968704134),(229,1035923583082487942),(230,1035927981531652230),(232,15975150614050240872489),(233,37782843005097485089226768),(235,1026920227353051177),(240,10920963408737201324040),(241,1333122118241820708),(244,180326148710470),(248,75566940325728392431321220),(255,1711436586065633325),(257,18790817814),(258,1769972931565568044),(261,1697913689065578537),(263,229254952878133),(264,208915598770267),(265,102266259734690),(275,105016045478050),(276,140753461969069),(277,6778429481),(278,8707894651362471116941),(281,1067474069577007252),(286,1396146124410445839),(288,15680227885003563122702),(291,557135889458790364289495687303),(297,66523205255204),(303,175930249420817),(319,12619104324228106305558),(322,118209647992979),(327,53332152868917),(332,549710062575035626820522467478),(336,68725987008567),(348,1153058409173917865),(349,68725651243040),(351,22079152145),(355,4501501001627026997318),(356,69821590838674304390135830),(359,855785096552431766),(363,436899746758787094),(374,1396149423549374486),(376,15495814494059871223834),(378,76170444013856571874508940),(383,1108009767241474203),(384,14966907031),(385,66525151658025),(396,1153060608197386409),(401,4989982851225372839189438836949136),(404,131404458836150),(405,12819284126),(407,1139548160517742812),(413,887298196832829572),(414,896305396087570564),(415,950348591616016516),(416,124804368744580),(419,136901278269492),(424,7181353014),(427,13691822212),(428,15302434948),(433,1117016417478754424),(440,9187519006129992007815),(442,1932097572630167569),(443,126457663250566),(444,126458401448087),(446,124826092322162294569361431),(456,1567320846489067599),(457,1837526928123871308),(459,923326993851793540),(461,180325276221481),(462,932334193106534532),(464,1711436585126060123),(465,986377388634980484),(466,1842030525804879918),(467,119860593524899),(472,180326417072145),(476,126034501605920164077404172),(477,7268809886546642665604),(479,125909249695949),(481,1035940627458949294),(482,127008962617485),(484,66527702065244),(491,14094789720068594458692),(495,139104932896956),(499,8523413694331284504783),(500,72241841050081336164081814),(516,69293757928317941902446253506430337046),(522,188022797295635),(526,119861130453138),(533,4058747619210361757718),(534,463901001544630279),(536,20670013493),(538,549495785898303543),(542,4990042279903930425820394183606440),(543,32040076422541273759072332),(545,999917878962077846),(548,27716862046),(556,208915598770235),(557,22817792091),(562,108210298300759652438523911),(565,14363025563),(576,32038784961280735921094660),(601,109409527963689),(607,36573585130572132519051271),(611,1040455773166428295),(615,229256563826741),(618,968372886065676340),(619,65289927250955014155001908),(620,68727597735989),(622,186925366075460),(625,77379554490087313092378676),(627,123709420740694),(631,1153060607593136290),(633,15436906723),(635,9187519004480455884934),(636,1531279405287620645),(638,107602810147447198309589033),(641,13171538276862936219689),(651,1612356293946564646),(660,130857387475110),(662,229254953050189),(664,224855966539780),(669,1153060608667254845),(670,14362591353),(671,186925366157403),(672,9187491977934352736390),(676,1639370194458083372),(677,110025384225213620800815172),(683,990906280989720749),(686,247718872373968904),(687,9445868003702573760684),(692,1648378493358686254),(697,131407076245678),(701,8707854109071898083461),(705,102769468016187572431978533),(718,1927607717301207090),(742,130307497435268),(743,53332488519721),(744,8194826372417206086219824751591428),(748,98967388610612),(754,1711436585125773371),(760,138555311210682),(766,37783433323425291303231529),(767,14020966716625668907040),(768,549700692145365843807275499662),(783,213856219611140),(784,67628085731366),(785,2654566659058083967825949469000597621335740462229333540870),(786,27716960366),(787,8301953676907440758934),(788,15827612679809471152133),(789,222652312633348),(790,3318039),(791,224851335888900),(792,7748447747163028619411),(793,1878069770264739893),(794,3481897),(795,549492487162134560),(796,193520556802065),(797,1751958533056086060),(798,1265559329550417942),(799,1139534412930908308),(800,3547445),(801,8191340761509778415766),(803,3318029),(805,3252503),(806,3173083187703512612868),(807,32039854985043497118449708),(808,1256562576193077324),(811,3449113),(813,3514649),(814,3547417),(815,3186971),(816,3350811),(818,3252517),(819,69823657410009289765150852),(820,3350821),(821,68725987008544),(822,3252519),(823,53332622835753),(824,3350823),(827,32040113316021720032788484),(828,18790817824),(829,3547433),(830,15237560077027937501210),(831,15385134029617613914138),(832,1783483730447679532),(833,1819512527466643500),(834,1842030525603495980),(835,1751958535203831884),(836,32038674262801896899411984),(839,3350833),(840,1769972933713313868),(841,1806001730732277836),(843,436896997912608790),(844,68725651243061),(847,139105067278520),(848,7674638263316085088398),(850,122603935817783),(853,3547447),(854,1824016129241759820),(855,123709085491332),(856,1878068121400131634),(857,37480611392548597437677612),(858,12987985061900917964832),(860,9076766473643772076103),(866,3547457),(867,3252551),(869,3285319),(870,3318097),(873,3800484181234002763814),(874,27917623328),(875,3514697),(877,1945622115810689074),(878,3318109),(879,16912449623),(880,3318111),(881,80273342496875),(882,756685010740740136),(883,1026900988382969956),(886,1134987379439861884),(889,1121531562179608760),(890,1711498158918287452),(892,1531349229846102070),(894,463926292795129878),(896,75264155684703895750516887),(897,9224385468831423414431),(898,9445872500154973225119),(900,9150598493085333971064),(901,37480611550193828399530060),(902,963850593599782998),(903,41875225632112429416276186913444053132),(904,1013429776953016372),(906,819735405523927094),(907,1035908187637710950),(912,110025385198003785904521284),(913,210015110307927),(914,1008886589873487968),(916,810728206269186100),(917,8523220018653901873302),(919,1878060425020145732),(920,209464213692517),(921,3481957),(924,3383655),(926,3449191),(927,463926290647785513),(928,5963283469650676715366618245554181),(934,8523251546600273862791),(935,8458074321772496737918816772194350),(937,544994935452770372),(938,1603340847750594596),(940,762603102947862041928107630598),(941,68915560935102388437680265),(942,1117012568181407864),(943,1040455772025577638),(946,563017031751532604),(947,1121527164602982598),(951,1040455772025577641),(952,14093776394758803521580),(954,14020912730611725082677),(955,68725785681975),(957,207264250519590),(960,3137893),(961,1153052361860325581),(967,66524480446514),(971,25300533280),(977,175930249846837),(980,8523364128893101547655),(985,86871217586308),(991,188023401308247),(994,139103322087600),(996,1121500773102297223),(998,1121527164602957921),(1000,8120664096),(1001,1035926876180766772),(1002,8523224525002509770911),(1004,9187491976835109216406),(1006,9445746394417134469172),(1008,517249969158863115654922507787913310863404),(1009,23018520584),(1010,127001042673703),(1011,69823804988448438048145577),(1012,14648255077280829849604),(1013,140754199961769),(1015,9224493560170953719986),(1019,1121531561642483893),(1025,102762605831893554693193732),(1029,522466313918402277334697787524),(1035,37782842978067640652111918),(1038,1153058409308151977),(1044,77379554481079015601078406),(1047,69521425950599287018021011),(1048,4361173682034490242070852326752391),(1049,25637544058),(1050,846777897163571333),(1051,3911083585281550499844),(1052,1116972980930379896),(1053,18858344516),(1058,14811038588914363713847305),(1064,193520556679200),(1069,15034163287),(1073,262474118076930293647676858374),(1077,180326282944580),(1079,1878069772278227021),(1081,1540287703718486098),(1082,13209309965288424726560),(1083,101167217877125),(1084,9076653869361651949718),(1085,846777897163497605),(1086,25636610142),(1087,188022797295638),(1088,779213455983067284),(1089,186925231865924),(1090,14021056788619290443844),(1091,25636356179),(1092,50582098542600),(1093,3416421),(1094,3468379737510635552785),(1095,169328817659957),(1096,3383639),(1097,2810185),(1098,3383607),(1099,2547993),(1100,30240126795798),(1101,3416445),(1102,4612122918174616682528),(1103,563009333559541792),(1104,37783433323428041827393568),(1105,923346238124015764),(1106,2629913),(1107,9187518997881305768086),(1108,1139540463332327612),(1109,69823804997472680739668127),(1110,67103315980377507874783391),(1111,4612235513113438994492),(1112,1013432525396541492),(1113,1540282755446104086),(1114,170427993726998),(1115,105015374364819),(1116,22817767511),(1117,1531274456344436807),(1118,3383679),(1119,3137917),(1120,6936791011218947203212),(1121,98965710602249),(1122,9445872513349582553256),(1124,1396182408629723183),(1125,8120565792),(1126,544988887534764064),(1127,9445872502354264948909),(1128,209460992016416),(1129,140754199961781),(1130,7674624745369370738828),(1131,4501501003276764282912),(1132,1724931989905735712),(1133,37782842991578438326140972),(1134,67076518019104),(1135,3121461),(1136,51681073471520),(1137,47832782790709),(1138,1603468391099367460),(1139,3416405),(1140,1153035866635477154),(1141,139103590695108),(1142,4612122917624860950560),(1143,463922442357063727),(1144,3514721),(1145,153934245396487),(1146,3726512548007385628713),(1147,210015110414430),(1148,3449173),(1149,369332556396904484),(1150,7932928714643804070023),(1151,1031436478075805861),(1152,1261038134985228295),(1153,1873550777474744352),(1154,436899746759082016),(1155,8120926276),(1156,1013422626436186257),(1157,6789135974591974047796),(1158,10773348932546904498180),(1159,25636610158),(1160,66526762164262),(1161,68727597539398),(1162,3137857),(1163,60479448154144),(1164,67077591662624),(1165,1585335794821480480),(1166,53329535508518),(1167,121504424468540),(1168,1112492474403037332),(1169,544991083940454441),(1170,10330721647072387530757),(1171,1121519466880360617),(1172,169328482099236),(1173,1153060608197492924),(1174,1153058408838643896),(1175,1837528577726980174),(1176,1153058408301519029),(1177,103366442524819),(1178,229261395329077),(1179,3579082725450399875080),(1180,1112492474403037348),(1181,1603372183831986244),(1182,140754468692149),(1183,18857984032),(1184,105015844151461),(1185,3416373),(1186,1153060607593390268),(1187,140754468577468),(1188,369332556866691108),(1189,56631627538454),(1190,454917442998018084),(1191,1071983718196240553),(1192,1139511873076895892),(1193,6789226074075533926550),(1194,3514709),(1195,1153058410314768553),(1196,126039962567322489535889461),(1197,3449209),(1198,27985150020),(1199,3911137633424411607046),(1200,25636380763),(1201,1153060608801546448),(1203,25636356147),(1204,9335052421375286984858),(1205,9076626847212990808115),(1206,50583373799465),(1207,22817570867),(1208,8523224521153614848135),(1209,1153060609606820021),(1210,1040457420152053892),(1211,131407076188334),(1212,15238051037014668353623),(1213,436896996302168086),(1214,7932928714644005372054),(1215,1139547610023649464),(1216,68727597662268),(1217,27917778976),(1218,32988906012704),(1219,32989040255008),(1220,208915598639164),(1221,68727597793340),(1222,4612100382582146220070),(1223,25637642463),(1224,1031425482020004013),(1225,4612122892333006225416),(1226,139104932700341),(1227,9076816018189959184531),(1228,106389973568538350619058208),(1229,1040432131384615062),(1230,1531393204271153205),(1231,563016480989167676),(1232,33551602663466231273193518),(1233,68727597809758),(1234,3449175),(1235,1724930340168548374),(1236,549490837424848966),(1237,12618969110135272038422),(1238,3449161),(1239,436900845464985608),(1240,3579082725450534092808),(1241,3579091732649788833800),(1242,18790662161),(1243,549490835277103142),(1244,1720443784515035223),(1245,1531282153596895238),(1246,1121496924677243028),(1247,1724939137335443543),(1248,1878069772278267964),(1249,1387141674270367780),(1250,284382463628203978257951073531477404851529613813620768),(1251,828762948898160788),(1252,2793801),(1253,616563056637840618469367021703),(1254,139102919516319),(1255,6789194545579271790725),(1256,229252738285621),(1257,9335160511064274591891),(1258,549499634591391782),(1259,170427993727014),(1260,139100905914530),(1261,67102098387169056237207694),(1262,77682671420237203461447816),(1263,810740300292784168),(1264,12545182136589078683686),(1265,1603340847750471748),(1266,9076626847213997441172),(1267,229256563826765),(1268,563017030879117394),(1269,9224412492627606724791),(1270,9076816018191838306487),(1271,196819762864198),(1272,3121495),(1273,3514711),(1275,49183586034493053662764160392179548164),(1276,3221487638),(1277,75262384554053699334561942),(1278,1139511873076895877),(1279,208915598770268),(1280,22817824836),(1281,8523364137141049639047),(1282,833265998501306502),(1283,1153058410315120854),(1284,68725986746421),(1285,139104933036216),(1286,9445868003702574022860),(1287,1153045214564941969),(1288,21476286561),(1289,27716984926),(1290,1139536062130782260),(1291,12987070831176427241489),(1292,180325276237865),(1293,68726725247027),(1294,140754200355000),(1295,22817841244),(1296,549700692219197857197966221462),(1297,186923755470930),(1298,197366028582950),(1299,1139548709803368617),(1300,8449626689443103457372),(1301,218254266122244),(1302,633901773084911518939671339176),(1303,414375150881374216),(1304,14564376673),(1305,828761848916811924),(1306,8389402677),(1307,125909249327253),(1308,18791800840),(1309,8389361717),(1310,130855843790957),(1311,1139547059999326328),(1312,15302434981),(1313,180326685523976),(1314,139102583586856),(1315,9076816018191838306482),(1316,153934379614230),(1317,3579082725450534387744),(1318,180324605132841),(1319,1783483732595425356),(1320,125356405727284),(1321,14020088513049064480837),(1322,1108012515215138985),(1323,103915996954786),(1324,4612172457768705720352),(1325,67103315912816914985115793),(1326,1333121018595975206),(1327,963862685744357416),(1328,125356539945014),(1329,999917878962077875),(1330,1139547610896007344),(1331,139104932790487),(1332,846777897297813668),(1333,9076816013242425368754),(1334,77380587498732848476881044),(1335,28790415382),(1336,2531609),(1337,7932933216593492828311),(1338,1531393202660483108),(1339,66525822763076),(1340,15436669071),(1341,1121499673590669445),(1342,92370050818182),(1343,828761849185280148),(1344,207263780880439),(1345,210029538820164),(1346,3481929),(1347,549698878387692532639506481292),(1348,8707709976289488437393),(1349,1031448573240713380),(1350,56630687858729),(1351,103366442377268),(1352,136353804615732),(1353,227055459819558),(1354,15237452002731642806327),(1355,1121499673590669476),(1356,11275468809),(1357,6510313489),(1358,436899746758787080),(1359,1121500773102297238),(1360,127008761110703),(1361,1076474122878681250),(1362,1108012517093875847),(1363,140753461944496),(1364,139104932913336),(1365,216195324652552200),(1366,102763269937208102918701134),(1367,1040454673789214919),(1368,162730942472230),(1369,609131789071190607872591126580),(1370,7674633752569565028488),(1371,9150593988936689303702),(1372,136905708282040),(1373,136904701649080),(1374,1824016129711661132),(1375,1121523316177813670),(1376,187472101801992),(1377,1639370194458026028),(1378,9076811514592278274246),(1379,972895730301067411),(1381,2293777),(1382,9076694401758298259591),(1383,4095641104608263618604),(1384,8523395679381877997718),(1385,139103724937379),(1386,569516195697485668369336287366),(1387,4501501006575768625199),(1388,1612380483202375778),(1389,1153058406153371702),(1390,2924825),(1391,1531349229711802420),(1392,1531349229711843380),(1393,77379554463065167451390111),(1394,9445746394417134690464),(1395,136904701575352),(1396,136904298922168),(1397,9187514495383337353363),(1398,67102135271651103913197713),(1399,8117504253864033755205),(1400,824248351939559476),(1401,1139548161390158012),(1402,9224227824150620029087),(1403,8389599326),(1404,846777897163235461),(1405,8117414171977224282260),(1406,9334935305786890158132),(1407,1022420481855627428),(1408,1022418282630906004),(1409,1040457422433992870),(1410,8523224525002509566087),(1411,779215654939140231),(1412,2751643665),(1413,9076798001593969074199),(1414,8449437547608159715461),(1415,9076626847213997645974),(1416,626473526762809314453939830934),(1417,13209409044479287631951),(1418,8523251547150365401238),(1419,1153051262079803537),(1420,68726859505758),(1421,67102172214685994126139542),(1422,8301827554674377588872),(1423,8117414159882596286597),(1424,135255434117283),(1425,1139540462862303355),(1426,9445872497403442348197),(1427,71939277558301698171330705),(1428,6494006103054195196039),(1429,195719848542244),(1430,335889),(1431,184668477590741000),(1432,93096733982828800314474549),(1433,102762716534888639605293060),(1434,1333157302144147492),(1435,218256749289476),(1436,9334975842585475760268),(1437,93702081444539958680616982),(1439,436900846270414856),(1440,21475631152),(1441,7932901679850289528979),(1442,224868918812704),(1443,9335115471767049961634),(1444,13209264929289064030255),(1445,13208332681418425835527),(1446,6510305312),(1447,544961945942654984),(1448,995351048825208840),(1449,20804198419),(1450,139100570427539),(1451,186923487027268),(1452,193520556793888),(1453,53332622934048),(1454,170429872791574),(1456,4026793992),(1457,1720513060862091414),(1458,13208332681418425950249),(1459,1135007168165814326),(1460,162730942472228),(1461,8301823051074750234764),(1462,7674638261117061832837),(1463,1720545485649223727),(1464,180326685605929),(1465,609138741169542762573115752582),(1466,3137817),(1467,1585335794821365792),(1468,208924121587772),(1469,29058932784),(1470,8120967216),(1471,208915598762076),(1472,208915598639163),(1473,68727597793372),(1474,210014908588079),(1475,828758550046359685),(1476,3129451),(1477,74960337625144171764678804),(1478,9150431836806961201300),(1479,4575283472122610548780),(1480,4575283473772683313201),(1481,229254953140260),(1482,32040076400018327283007504),(1483,1639378441399271473),(1484,7261914758813403911698705398923268),(1485,8120508448),(1486,8120967209),(1487,170435509936181),(1488,1396146124343336982),(1489,18791604256),(1490,1711554783766782029),(1491,235851754487900),(1492,1612345298024325127),(1494,153934379614213),(1496,102762605831901251408805892),(1497,1612345298024915023),(1498,8120434696),(1499,66522601144328),(1500,270246217769156630),(1501,1603340847884836932),(1502,1603336998922854436),(1503,25636462686),(1504,9076798001593970114583),(1505,25636356155),(1506,13134536697925876686916),(1507,8120434710),(1508,1612345298225651719),(1509,14094897806459651350560),(1510,15053020599039849799758),(1511,108312969494662),(1512,99143944944950097314693188),(1513,1026940575633997924),(1514,14131845339452067815500),(1515,1333121018260430853),(1516,136904298651817),(1518,3088713),(1519,14094897793815267631136),(1521,7932955736241568268447),(1522,103912238424156),(1523,923346238124064922),(1524,210014908981327),(1525,195720251220036),(1526,25636487227),(1527,7637744768021773295756),(1528,1040449725315408017),(1529,1837526928593756238),(1530,32947139744651717431099436),(1531,4095636594410358423596),(1532,9334899274795613192337),(1533,74357461319984127709347974),(1534,175930249535520),(1535,1819512527466668073),(1536,139104932896952),(1537,981902380337037398),(1538,238052656504864),(1539,68725651234848),(1540,139103590686901),(1541,3221561376),(1542,563003286044246048),(1543,1783483733065326668),(1544,4026794006),(1545,436900847075794976),(1546,945818230016643570405973803052),(1547,186923151482948),(1548,1477236207812411397),(1549,139104865665144),(1550,31133566403654604560826376),(1551,23690182724),(1552,186931137445956),(1553,77380587615850080906035388),(1554,7674638256168252850309),(1555,18790662151),(1556,1153060608197230779),(1557,1585320401323024416),(1558,69823657410009289765077124),(1559,121500598534152),(1560,7674633752569565028492),(1561,1477290084553752584),(1562,1031448571898405013),(1563,108211847827261846859669536),(1564,1396172513025081391),(1565,193520556802127),(1566,51509735027116656698627264127892078596),(1567,13209345994085242626116),(1568,9150409306713055330424),(1569,881501563282706316697627066372),(1570,1603336999258103813),(1571,186923755470853),(1572,14362632313),(1573,1711436586065690677),(1574,138555311210687),(1575,229256563712077),(1576,193520556818449),(1577,557139212270719285252192338054),(1578,945823670625571699057339252780),(1579,93098061459254595981475844),(1580,1153060609606852828),(1581,68727597736033),(1582,9150301218121834332280),(1583,4612235516962333753426),(1584,29319919527919614859411478),(1585,1603411766250586180),(1586,5050929127631403058307235876880481),(1587,66525017374773),(1588,125909249466541),(1589,9150648017835143397476),(1590,129757876101284),(1591,129757876101316),(1592,52896666541324006669254792),(1593,3691814546196360548097185681571974),(1594,6752265023136403062824),(1595,815243901531111464),(1596,609136019573626447386241253544),(1597,1121527164602982497),(1598,4575283472122610548773),(1599,846783026873813153361980653572),(1600,56631627497508),(1601,25569476718),(1602,18791194631),(1603,1031425481885761669),(1604,1603468391569203268),(1605,4612122917624860639254),(1606,8188272750),(1607,8389599342),(1608,20871856238),(1609,1540278906820018231),(1610,25637544061),(1611,1387164214124494853),(1612,1720441585491435542),(1613,66526292402229),(1614,945882908654869665530000080937),(1615,233650919079944),(1616,50582098542614),(1617,18791276566),(1618,1544788004340949014),(1619,8302034753247350751377),(1620,9445746397716004733073),(1621,139103322226833),(1622,68009715161149554038136982),(1623,207266331279413),(1625,3579082718850914066440),(1626,69822218365786218780942486),(1627,1112515014391406756),(1628,3726683693039764258852),(1629,9076770979996205965462),(1630,140754200355032),(1631,237502900961340),(1632,270246217567698966),(1635,9076811514592278274183),(1636,9445746397715736666272),(1637,8191327264457945768071),(1638,169333179736117),(1639,16711950551),(1640,139103590695076),(1641,139103724937437),(1642,1153045214363517087),(1643,32947139744644019507281964),(1645,101716906541111),(1646,77379554490089513927573649),(1647,9224371956932157210771),(1648,74357129229057803783684231),(1649,1153060607593439420),(1650,1130525566757953671),(1652,127008962543780),(1653,170430141227061),(1655,1153060606787821713),(1656,495449291633590304),(1657,67102098400679855119319182),(1658,923334691372802184),(1659,1121523316176773159),(1660,170435509936178),(1661,169335864074290),(1662,6936696432327499325573),(1663,22885122158),(1664,871547268379142867151990652960),(1665,9076798003793396162710),(1666,1139536614907412668),(1667,7932955736241568268438),(1668,126457663250599),(1669,8523224525002509721750),(1670,135805055565988),(1671,1139548160517439581),(1673,1139537714687090857),(1674,13691822217),(1675,75264155630643656852258966),(1676,9224480048822248685746),(1677,20871569430),(1678,77380587570814084632092834),(1679,1040432680737775752),(1680,21476384816),(1681,139104932913368),(1682,887308094182588581),(1683,8707903660211597377704),(1684,77379960349987631531458728),(1685,77380587548290038174654626),(1686,180325276221445),(1687,52894415579122670728568836),(1688,563010433071169568),(1689,56630687637526),(1690,136903694672041),(1691,1477234008789229576),(1692,136904298913976),(1693,186936640446473),(1694,14027366532),(1695,8264956578477043122272),(1696,68725987065888),(1697,188022327394323),(1698,188023401275411),(1699,9187518980838741319813),(1700,5838921781),(1701,56631023558711),(1702,1396149423549374502),(1703,8043708269821393158276),(1704,11363649245956354228265),(1705,124809201172684),(1706,1153060608063275196),(1707,9445872497403442348194),(1708,1540287703248683030),(1709,1878069772278186061),(1710,22818742364),(1711,1153045214564819104),(1712,1711436586065559597),(1713,619037123143192010986097950867),(1714,999917878961578119),(1715,8523409190731656716435),(1716,32040039493016630860300332),(1717,169328817692725),(1718,37388999907752435237147534172206727301),(1719,1585320401457225760),(1720,1711543788650840109),(1721,123709890871443),(1722,139104932520105),(1723,32038674249289996760563716),(1724,1071983720276615337),(1726,8389402711),(1727,1008926177124515936),(1728,8191210155471317229710),(1730,125909249589285),(1731,828759099802173573),(1732,1062975419295572101),(1733,136349106503689),(1734,609126650177158998776142250116),(1735,1040455773166313607),(1736,1648378493358686257),(1737,3911115110478472429574),(1738,102762605728309663215173636),(1739,1153060608667295932),(1740,3457034751262653465545754037217756119296213010),(1741,1108009767509909659),(1742,9076870067985174806567),(1743,1108016365720846375),(1744,108202661326193491427246103),(1745,22817841234),(1746,10920927384338698674184),(1747,1108016365720846471),(1748,262459912940286395874350874628),(1749,1139535514053419196),(1750,115456917242671316058193964),(1751,463918595878232086),(1752,93091199274966624147718150),(1753,10920936392637465042952),(1754,463926293131092009),(1755,13691822229),(1756,153937466695687),(1757,8707894651362471149736),(1758,170428262178854),(1759,819750800968704151),(1760,1720442134777831503),(1761,544982837938790432),(1762,1126035161940901971),(1763,67102725612504056029503623),(1764,1333121018059104264),(1765,32040076400018327148748816),(1766,11437481281888174137366),(1767,262470492037476328394541334569),(1768,123625283092460846325055492),(1769,186923352809540),(1770,139104999973045),(1771,13135613059886421262413),(1772,210015110160455),(1773,14094852772111974023247),(1774,7748447760357436604563),(1775,22817841239),(1776,27985223767),(1777,6936846556150277352343544537473028),(1778,25636487267),(1779,123706333732904),(1780,25637642334),(1781,27985223762),(1782,115461603292201560667070558),(1783,552184128711348520985161769100),(1784,153934379532295),(1785,14905446626656480796713),(1786,6652892822303616835679901888675848),(1787,115461750888668854173417566),(1788,169328347815977),(1789,15054263597484605030476),(1790,1139548160047980764),(1791,188023401332823),(1792,59847953106111429574983815),(1793,619027450555899340452879679647),(1795,1139536064882180192),(1796,123709890478204),(1797,66497856779743280715956364),(1798,1107989974287311011),(1799,9445872497403374379060),(1800,1157564204669730870),(1801,8301967182756440096913),(1802,609138439122577824249869156520),(1803,1639370194458083389),(1804,20736819208),(1805,7010591510957521100935),(1806,229254953140306),(1807,23891632229),(1808,1153048512160194736),(1809,77380403053827703919214752),(1810,1135026966690889852),(1811,1035947774888738918),(1812,9150598490336890331256),(1813,74357461319984127709347991),(1814,981897982156111924),(1815,127008962273404),(1816,125909249401001),(1817,101167217795220),(1818,125907236135076),(1819,125907236135081),(1820,981897982156013608),(1821,8781663611061588770958),(1822,8412679167448890220630),(1823,1819512527668027438),(1824,139103590449316),(1825,1603338098971279396),(1826,1040457421158785193),(1827,102266461036706),(1828,76472675441733133778714769),(1829,1031427681043259561),(1830,860288145685758111),(1831,886453927976558133305177079814),(1832,186923218518093),(1833,3726616139045353701412),(1834,1108012517094187174),(1835,1387164214124494893),(1836,981897982156128310),(1837,69822218352273219801628804),(1838,7010591510957722427527),(1839,93098061459255695694430212),(1840,77380033916260051200016436),(1841,270245117116547080),(1842,8302039248048468779060),(1843,37480611550193828399554638),(1844,8264965591174996852832),(1845,1441321209106374688),(1847,102762605782356157949689862),(1848,9335065933273747808416),(1849,1720550987703746607),(1850,1153060606586519697),(1851,1040457422433755271),(1852,210023567122598),(1854,229256563826779),(1855,9335065932173363380383),(1856,53332152868886),(1857,6510272567),(1858,8120967228),(1859,1711436584253612092),(1860,12684566625),(1861,8781650092566124806215),(1862,100066162040855),(1863,1026944424730042468),(1864,8449626696043126374564),(1865,14094420484831191548026),(1866,56631627538487),(1867,7674732831760427630725),(1868,1396146124611772457),(1869,1720550983542923311),(1870,62870046294216368882516103),(1871,3468379732013882802198),(1872,139103523487844),(1873,84628718519669064412168210),(1874,9335092958717722132648),(1875,950363987329343654),(1876,74357719596934550942761128),(1877,819734303528853558),(1878,1008921229388414992),(1879,56630687752233),(1880,65894242622850078675615876),(1881,520002966775631451648190527159788540100630),(1882,175925014896672),(1883,837766849014022289),(1884,1477237308465381417),(1885,1842020079101992969),(1886,14906410421715749683232),(1887,9445795941709012926638),(1888,7047480489458133123112),(1889,1139534415548506271),(1890,77379554490089513994674321),(1891,10330654116170405888055),(1892,180326685523973),(1893,55531914305577),(1894,1112493574183149727),(1895,153933775560711),(1896,21542944878),(1897,968375087236694163),(1898,10604380193),(1899,71939794170730649237242037),(1900,139102583685172),(1901,16980295843),(1902,195720318345317),(1903,1117016417613045880),(1904,126039962567322495374630980),(1905,8302039254093500825732),(1906,1139530566855147724),(1907,9076820523440800456902),(1908,8043721781721263382580),(1909,194069976580101),(1910,7932987261437885997188),(1911,37782843000590586591289390),(1912,102769025321361849212059680),(1913,8449626696043126374533),(1914,3579091739247999860791),(1915,136904701649112),(1916,136904701649111),(1917,139102583701558),(1918,175925887311889),(1919,210022761750653),(1920,472948712346987068538561486981),(1921,8412679160297299820596),(1922,12102091032035827777588),(1924,626469599672564140348305326225),(1925,139103724937380),(1926,6896328782291650183699149479329868),(1927,139103590449315),(1928,22817767443),(1929,126457864577158),(1930,68727597793377),(1931,59489849137681396957854288591679340626),(1932,886467831398346051622787612767),(1933,66526963810396),(1934,9187491980683735875782),(1935,1711436586065551420),(1936,562980193548107798),(1937,680096876221562912),(1938,37782843005098585406226510),(1939,55531176124457),(1940,981902380337037433),(1941,1121527164602835041),(1942,5192913424614001442187910292619424),(1943,3911115110478942191625),(1944,1585335794821341216),(1945,127008962699471),(1946,125909249663172),(1947,9076784491345179041942),(1948,1040457421293019302),(1949,846764701010518156),(1950,9187491980684071469263),(1951,169328347848749),(1952,114860497212376374477168672),(1953,7637744775168666099857),(1954,6490633545776819385615621797781536),(1955,1153047412648550576),(1956,4503209977636230447764000377847950),(1957,9445854497298651185320),(1958,74357719596934551144153265),(1959,810706212881858600),(1960,9298267022916855414939),(1961,175925954453536),(1962,923334141617102993),(1963,6936818032816711434380),(1964,227057540538455),(1965,68727597703255),(1966,3547153),(1967,127008962617540),(1968,8191322758108935544991),(1969,26642366473),(1970,74962477623119650951454870),(1971,1121523315305259177),(1972,1441218407721967648),(1974,62870636594538024132509831),(1975,7708108024709140588039879178502148),(1976,1112515566226948150),(1977,139103657795686),(1978,102762605809384903076855884),(1979,210015110176847),(1980,139103657705574),(1981,8449626701541020082338),(1982,84936484700425097595879477),(1983,10368223230032360546357),(1984,8449433042908752453794),(1985,9298172444576438665340),(1986,1135025315879510140),(1988,5050891987920026556655325687308433)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2676384 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2d02166c62b0ba1 0x125424c86ad17fe 0x1c7424d891a875b 0x1c721f9c14f11ce) (w 0x10841d58b77189e 0x1b7c206814f07e6 0x20321f9c80d1db2 0x2e041d644959172)) (q (w 0x1b1438e877d1236 0x125437d88e712aa 0x205476c86df07e6 0x3e21d6c80d029e) (w 0x29621f9c0f31d76 0x125612e83110a8e 0x2dda1d6c47b0759 0x29445464499829e))) (q (q (w 0x11343ee454789ea 0x186c2a3880d0ba3 0x186c2e846459032 0x372429f8dce8ba3) (w 0x1e1433d88e71562 0x67c307806f0f16 0x1784292852b0ac2 0x14c407a464986b6)) (q (w 0x140c37d8c450cba 0x1bc27a881515c2 0xe4c73e87848dd7 0x192427586eb1bf6) (w 0x317a324c813102a 0x2b82375c54508fe 0x192452686d111ce 0x103437584f514a2)))) (q (q (q (w 0x224c21746498bc2 0x19241ae84a1149a 0x29442e8880d081a 0x206432288130b6a) (w 0x1842322c4b709ea 0x1a4c2f087130946 0x279c29f8b71079e 0x1bc40a80071486)) (q (w 0x22f43b188e7096e 0x17243b586d70ec2 0x36740ee46458c8a 0x1926622817709d6) (w 0x1ddc24d8abb101d 0x20241a38eaf1026 0x3302349c1cf05c6 0x26aa3abc30904f6))) (q (q (w 0x3d3a3eec8951122 0x189a449c8150d26 0x9b475b4627872a 0x158464185e49173) (w 0x22e42c7858d0a86 0xc245968793080e 0x1fcc30d87cb05d6 0x17961a385e10bb2)) (q (w 0x153c66a8f891c59 0x186c3d784f10f96 0x186c2038d29080e 0x38b2463c4f10bb2) (w 0x15442a782711c42 0x9c62788cd51a52 0x349c1168db7024d 0x264796857718de))))) (q (q (q (q (w 0x231c0aa82710802 0x191440884f11542 0x10a41a387af0bca 0x8b62ec87f30c36) (w 0x101c50c82bf0f25 0x412138c7d307da 0x1bc0aa84e508e2 0x41645887af081a)) (q (w 0x19ec12f8bad13ed 0x32c2f286c50cba 0x124c439888d0e0e 0x1ebc0aa81051abe) (w 0x204c3e9861b102a 0x52c1308271081a 0xd1c2ec87f300de 0x97e1368f42820b))) (q (q (w 0x33545768d5f1c5a 0x204215fc1570f96 0x30c42a385730f06 0x186c73284ad0106) (w 0x4143c9815704e2 0x17643f988130f5e 0x15e453e850c8a8f 0x309474b8e3b0142)) (q (w 0x1ca4046881100f6 0x37c06c8e2d1b6a 0xafc6af847106f2 0x33542a384e309ca) (w 0x1ebc082879302ae 0x17643f9861b04e2 0x1fcc349822d1026 0x121400a41058bb2)))) (q (q (q (w 0x4142e8880c845b 0x9c62498636820b 0x22f420442bf8bc2 0x1c9c38e871b0d56) (w 0x9bc0a98b6c86f3 0x3c8c1f683f70f26 0x18dc24984450f5e 0x16dc1a385e108f6)) (q (w 0x414407814f082e 0x340c23d82708813 0x16dc1a385e109aa 0x1024082880f029e) (w 0x1e4c1ba86c284e3 0x53c12c826f066e 0xbd21bac105101e 0xa40138cbb1c16))) (q (q (w 0x63c74881f50b5a 0x1aac69782b6804f 0x9c3bf819f039a 0x17cc2a185510bee) (w 0x9e00e8009055a 0x49c09281291975 0x141c0188db70b5a 0x38b424880270a1a)) (q (w 0x63c13885f3102a 0xaec1888305180e 0xdd42f0814f0f5e 0x203c1a3847b0b6e) (w 0xd542864027820a 0x9e0c780270a9e 0xc443278acf15ad 0x18dc15d8c07093a)))))) (q (q (q (q (q (w 0x178440a814f169a 0x414407834708f6 0x279c0a789028253 0x9c408812907e2) (w 0x203c1a3847b1026 0x3cac5594027820a 0x414407836d0ad6 0x19745a241cd8b6e)) (q (w 0x11ec2058a230df6 0x1026082880f068e 0x102422280c71941 0x11ec2db881114a2) (w 0xe4c082880f068e 0xd546374409902a 0x3c1d484090a9e 0x18dc249849d039a))) (q (q (w 0x178423d8271169a 0x9c082880f068e 0x9e082880f029e 0x414407847b068d) (w 0x9c69a8808839b 0x4a45fa89e8804f 0xcfc1b780150752 0xc4424e88130816)) (q (w 0x30b42228aeb0886 0x135415d8637169a 0xd1c40a87cb0bc2 0x9c401381cd0b6e) (w 0x203c0a78d351012 0xd1c0a782bf020a 0x9e082880f039a 0x4a643e8ba70f11)))) (q (q (q (w 0x7341a38105101e 0x3d1215fc49304e3 0x246c4288b810bfe 0x2554362871d0efa) (w 0x53c0e686fb11ce 0xd1c082880f102a 0x102c21180270fe6 0x1ebc2ed8a73088a)) (q (w 0x16dc0e68027057e 0x203c1a383ad004f 0xa8440442bf820a 0x9c449880c875b) (w 0x9e15f87f31a6a 0x3052094c49b0251 0x22f475a81ff1bb6 0x1c6c362889b1122))) (q (q (w 0xafe2f087270e3a 0x30543278c050f15 0x97446881fe8813 0x245475a44918622) (w 0x266420484d590fa 0x20540948475057e 0x1784248849b1142 0xd1c082880f029e)) (q (w 0x3ad448a87228253 0x138e0a783f2857f 0x138c3f987011a2d 0x23c426483ef0726) (w 0x1e2423a847d0cba 0x15844dc88d70f16 0xa8424d88090f9a 0x20543e5880d0bc2))))) (q (q (q (q (w 0x414407814f068e 0x1c6c45e8dec89c7 0x203c2a3c14f1236 0x21422bbc347020a) (w 0x17666ad85d18e3a 0x3b4c1358d870e51 0x38c16f81bd13f6 0x2d141c945e58f96)) (q (w 0x1e1432e89e70c8b 0x2054404860f0f16 0x1784082880f029e 0x1b147a24693868e) (w 0x183c15d878b0612 0x1bc24a893707e2 0x1a4c26385e50fe6 0x20541a487cd0ac2))) (q (q (w 0x12741a385e1029e 0x7342bb87af092e 0x2f5224ac105101e 0x2af430787838e92) (w 0xd1c2f088150fa7 0x30ca446c105101e 0x38b438f88ab135a 0xea41f8834510a2)) (q (w 0x1bc3e98105101e 0x17840a788150fe6 0x15842bb87af068e 0x3ccc082880f18f6) (w 0x3a8a3e9c4951022 0x19744788b5310a2 0x183c3c587890d56 0x17840a788151012)))) (q (q (q (w 0x224e082880f068e 0x131c3d785e50fa5 0x203c63d85611126 0x12544088577020a) (w 0x24ec0f9449589c6 0x26943f4826f069a 0xfdc3c38a4f0f26 0x21f464588a10e5a)) (q (w 0x178424d89790592 0x6f468b80c70d2e 0x203c40a87cb05be 0xb264068347020a) (w 0x10241f7835d1365 0xafc24888a10826 0x20542f0849b0252 0x414407814f068e))) (q (q (w 0x53c16487f300de 0x20344088105101e 0x203c1a3880d075a 0x2e1419b4129820a) (w 0x279c3a788bd057f 0x1c9c38e871b0d8a 0xd1c2f081cd102a 0x39341ba8f4a8593)) (q (w 0x7343e582290b1a 0x14747b08692869b 0xfb41a683758ac2 0x125c3d782c90932) (w 0x53c1388493093a 0x20442d68105101e 0x16321a6c34709e2 0xfdc3c988b906ea))))))) (q (q (q (q (q (q (w 0xb2457a849907da 0x124c24e84970f5e 0x1f2c15d8271060a 0x16bc082880f029e) (w 0x13c440881cd0b5a 0xd361a685a7068e 0x1a4c5a2823b127d 0x414407814f1012)) (q (w 0x38c6328f6086eb 0x21441c9864f06ea 0x127424b87af0592 0x9c418483110926) (w 0x20541a685d30576 0x16bc082880f029e 0x204401381cd0b5a 0x4a4528834709e2))) (q (q (w 0x4a624a84eb09e2 0x17c47b0839f1a11 0x2b3c67f42718b52 0x11ec2f085d91446) (w 0x85418482711b8a 0xb5472683250576 0x11ec2f980e305a6 0xb264f385d084e3)) (q (w 0x20243a786551689 0xe4c138834d86ea 0x3034249849d092e 0x294422787af0592) (w 0x9c40a87cb08f6 0x2044082880f029e 0x4a4409834709e6 0x1fcc16f834c84e3)))) (q (q (q (w 0x127424b83930b9e 0x73452882c9181a 0x53c1a3881504e2 0x9c64088105101e) (w 0xd361f7835f1495 0x13121bacc1f0931 0x2a1438e8a4d0d72 0x31c21386f711ce)) (q (w 0x7ca1d6c14f1942 0x16242e9856115b2 0x13fc2a1816d0b1e 0x1bdc39c87331776) (w 0x1fcc13784270de2 0xfb41fb8793075a 0x9c0e68a5106ea 0x13b41a38105101e))) (q (q (w 0x16c409488131022 0x9c082844f04e2 0x41442d802684e3 0xf0c68a81fa804f) (w 0x27ec0c48e3704d6 0xdd616f80e312a6 0x1d5c1bc8851159d 0xd145174379969a)) (q (w 0x2b3c3408f6307e2 0x15941bc80c90612 0x2d3431b83111126 0x1ebc1ba88090576) (w 0x53c40a87cb0bc2 0x4a44098105101e 0x9c40681cd04e2 0xc445674027868e))))) (q (q (q (q (w 0x125c44682bb0612 0x1bc4d883f1181a 0x203c0a780270fe6 0x13d40948813020a) (w 0x9e1a381cd04e2 0x1df42fb8d6117e9 0x3034213849712aa 0xd7c0a783f106f6)) (q (w 0x239c4dd43758bc2 0xdd41bcc4990e3a 0x8421bac35f06ca 0xeb63a583930a92) (w 0x203c27a81cd06e9 0x9c40a8347020a 0x9e094881304e2 0x204c40685e10869))) (q (q (w 0x16e42da85b71012 0x4144078347004e 0x41604088d4804f 0x4a601380071031) (w 0x13ea0e6c157014d 0x29dc44583ed147a 0x32d413585c90ec6 0x149c27587cb01c6)) (q (w 0x20641ad85bd037a 0x13d44a78a51004e 0x114c22342718f5e 0x2b442d683478956) (w 0x9c521835b0a56 0x37945288c428813 0x38c20480651a76 0x222c45e86d70f5e)))) (q (q (q (w 0x1d8c3b0876b11ce 0x13d413885610b8e 0x20640de81cf0b7a 0x29ac16c4271804e) (w 0x84c20c80dd0512 0x1f2c0c781890e52 0x10d6647881a8813 0x39542b084091e16)) (q (w 0x20442788d791cee 0x20342de81bd04e2 0x9c601388190252 0xe1c1a18afd0869) (w 0x1724037876b0dae 0x20642878f3906b6 0x102640880270fe6 0x1ca46dd819518d9))) (q (q (w 0x3d8471684190a9e 0x13c42638f331156 0x22f447b84930f5e 0x9c40c85c70ec2) (w 0x34142298ac6886b 0x3c2c7528cd3179e 0x131c287802715fa 0x206a24ac81109e2)) (q (w 0x10242918495086a 0x4a440685611022 0x3ddc1d6440984e2 0x3c2c0c1881b0cd2) (w 0x5b410b83450696 0x7740ef8a19070e 0x149c292819f06b6 0x19ec44d88bd0dae)))))) (q (q (q (q (q (w 0x1db43b187610ed6 0x13c420485c900de 0x20642de88151022 0x60e01382710fe6) (w 0x77c25e809707f1 0xdac0218045176e 0x1a1c36386e90c22 0x14fc52683cf149e)) (q (w 0x19ec1a4806f16e2 0x1d8445e88e70eda 0x279c2f0876b0dae 0x143c40a85c90ec6) (w 0x288a021c0271032 0x1b1c2a5836b097e 0x2d5c3568a4f0e92 0x14b41e7888b11ce))) (q (q (w 0x1842022c5c90ec6 0x1c2c04bc5e708ae 0xf2460b8b8e8813 0x14b40228dc90812) (w 0x3c140378a4d079e 0x22f436b804314a2 0x1d843b5867b11ce 0x13d42e4876d0ec6)) (q (w 0x4a413887f30306 0x9c40c850f102a 0x1160168d888087 0x19469d85971885) (w 0x3062094c0f91b46 0xd6c324418380ce 0x8d2033c18300ce 0x2fd44ff41838062)))) (q (q (q (w 0x2d646e08f410bfe 0x1db4362814f08f6 0x22f43b1889b11ce 0x171c3b588f10ec2) (w 0x3d743b642718bc2 0x9c40c84358b8e 0x55c03f8e2c892b 0x1ca424a87931c26)) (q (w 0xba40dd81e703d6 0x105c68382d30e22 0x38c2df85b10832 0x1fe3d780271522) (w 0x5140ab8acb0f25 0x112c3138377009e 0x171c3b6865d00fe 0x38c2df88190086))) (q (q (w 0x1ebc0138a910956 0x294471b87f280ff 0x232c1c382610686 0x1dac36b814b00d6) (w 0x79e01388190b8e 0x310a0f5c5510b11 0x13b47648a431a76 0x73c0f5881114a2)) (q (w 0xeb45c0868483d7 0x323c7bb856503a6 0x29442a88f091036 0x28641818a430756) (w 0x9b40f587f300de 0x25dc0f38793080e 0x20543e5844b06b6 0x1d8c44d888b11ce))))) (q (q (q (q (w 0x1dac36b8761117a 0x2a4440c88130b8e 0x79e10a880f004e 0x16c42df82e90879) (w 0x10f472381ea887b 0x204c3e5835b12ee 0x2a4420b87110086 0x38c456f4495804e)) (q (w 0x9840e68792897f 0x1340cf8ab104b2 0xba456a88ad0092 0x1c4424a84bf0fe6) (w 0x79c20585ad082e 0x1fc19283271c9a 0x19ec3e5880f0956 0x1d8c44588e70eda))) (q (q (w 0x10c2e3876b0dae 0x2a4407185bf1032 0x1dc2026c7af004e 0x114c42884450926) (w 0x2d6425b8761117a 0x171c3b588f1029e 0x271203fc0271032 0x9c44f38bfd1b82)) (q (w 0x222c3b686c50bc2 0x22f439c87631136 0x23c40a78b590ec2 0x10f20e6c5c70ed6) (w 0x2641ad897703d6 0x2d8c3b8860909ae 0x1554229807f10a2 0x96418281cd1036)))) (q (q (q (w 0x39345be8e85042a 0x239c40a87cb064e 0x1d8445e87631116 0x2a4407185bf0dae) (w 0x53c5ac84b70f5e 0x171c3b588f1009a 0x9c40c80431026 0x6d40f582128133)) (q (w 0x2bd41ad8f1307c6 0x135c02a8d0905d2 0x16c43b88d0705a6 0x114c03f885116c6) (w 0x3a1412c83050432 0x222c47387cb16fa 0x1b5c3b088bd0ec6 0x1ebc54880e30b7e))) (q (q (w 0x1340a78b59096e 0x204c2e3876b11e2 0x26401388190086 0x35c424f87e08087) (w 0x1362b185e110fa 0x15611c823b0a35 0xe6a03fc6850759 0x2cdc7594099868a)) (q (w 0x125c0218809149e 0x9c40c88151e36 0x79e1f88098839b 0x125c5fa8c470399) (w 0x11ec40a8f1b093a 0x109a0e6c0271032 0x73423d88e7076a 0x22f4473876d0d56)))))))) (q (q (q (q (q (q (q (w 0x17ec2fb82230ec2 0x171c3b1889b0bc2 0x73623d80271032 0x165c15a8b0b0a31) (w 0x3a8a0f5c59b0816 0x53c64e81e716a6 0x1b140218809102a 0x22f43b6865d0d56)) (q (w 0x171c3b586d70ec2 0x7343f980271032 0x8c5a741cd901e 0x1044dd42718042) (w 0x108c2cd82b10566 0x239c3b686ab102a 0x1dac4788c3b0ec6 0x10c404880f0b8e))) (q (q (w 0x51215ac0271032 0x31c0a386090216 0x32643d784930bbe 0xca412a86130c1e) (w 0x202401388190ac2 0x3ba2085c20d0086 0x1274763425587fe 0x273412a879318a2)) (q (w 0x99408585890f5e 0x22f43b6865d102a 0x170c3b588f10ec2 0x10c40480271032) (w 0x11c4407847b1036 0x1822085c1cd056a 0x42c4ec8b47144e 0x206c23881cd0f96)))) (q (q (q (w 0x42e40782b508f6 0x29440a786b51d8d 0x1db432e88150216 0x170c3b588f10dae) (w 0x10c404880f056a 0x2852085c0271032 0x11ec40d85430a9a 0x42e40782b50216)) (q (w 0x206c0138f5b1031 0x203c085880d1db2 0x2fdc11b8ea88217 0x15841ec830909e2) (w 0x35c443e899f1022 0x20542f080af191e 0x1db432e86c5096e 0x1d8445e87631136))) (q (q (w 0x204c2dd80430b8e 0x20643f98007101a 0x24aa057c10b004e 0x102421341cd9d4a) (w 0x220c307425587a6 0x9541e78409056b 0x29447828a430a5a 0x186424681cd1022)) (q (w 0x205440980af1036 0x1d8c473810b096e 0x1dac36b8761117a 0x1bc01388190b8e) (w 0x31142c140af8fe6 0x18ec3408663166e 0x96c2cc859b04f6 0x36cc15882b7042e))))) (q (q (q (q (w 0x1bc05781a703c6 0x19ec3558809102a 0x1d8c44588e70eda 0x206402187f30b8e) (w 0x4b415b40af804e 0x1db435581a70416 0x101c461838a825b 0x150c2c5821787da)) (q (w 0x42c4088a511dba 0x27fc22c88da84ab 0x150c6b885650ac6 0x39842c385e1191e) (w 0x204c40a825509ea 0x226c445876d0d8a 0x171c3b586d70ec6 0x1e4a12ac0271032))) (q (q (w 0x96413783370296 0x14fc1d643b5815e 0xf4e38c84a3071e 0x1a1413183090665) (w 0x158c21a83d30d1e 0x323c43e8d710aca 0x95430c881b0bc2 0x73c08584b7102a)) (q (w 0x239c2148813015e 0x1d8445e87631136 0x171c3b686c5076a 0x3732057c0271032) (w 0x323c3b68a810d56 0x3b64068881b0b8e 0x20240138819101a 0x383c54142558086)))) (q (q (q (w 0x239c45e8619091a 0x323c3b187611036 0x95405785610b8e 0x9c40c810b1026) (w 0x158410b858c815f 0x22f436b83b51506 0x1d843b586c511ce 0x1234707876d0ec6)) (q (w 0x206408586190b8e 0x116c737410b804e 0xac415b859b019a 0xf645a98bf7047e) (w 0x11fc23b89a0842f 0x85c12ac2011702 0x22f46b8887d07b2 0x1b1435588e71136))) (q (q (w 0x323c3b687630ec2 0x42c40d85e10b8e 0x20640218809102a 0x9e057850f004e) (w 0x5f2021c0cd184d 0x18644b140af9a76 0x120c2448c028217 0x85e1d98a5282fb)) (q (w 0xece0d3862113a9 0x31a21dac0c91879 0x9ec33f43d389e2 0x44461844098bd2) (w 0x10d604581530286 0x2f4a21ec5c710b9 0x2f4a222c4a7095a 0x330224ac4b1095e)))))) (q (q (q (q (q (w 0x53c652849b1166 0x27604e83ea897f 0x91e1fe8247014d 0x3bd204ec04b0139) (w 0xfc42f847b081a 0x31c54f843c89af 0x9c38f895b18c2 0x39340a78a351236)) (q (w 0x2043ef84d71046 0x217c23d840d0926 0x212c24a883f007e 0x2bd221ec083088a) (w 0x17bc081828b0236 0x2245e982130dce 0x2043ef808d0116 0x40e21e807b0106))) (q (q (w 0x20fc1238e811095 0x37c07080471046 0x84c0638bd30dce 0x36040a2810101fa) (w 0x54c3ef81030286 0x10f403d80830102 0x384741883e8207 0xf6c1fe80571096)) (q (w 0x92c122809d014e 0x393441182130652 0x29bc3c440578fbe 0xff41f585610c1e) (w 0x3a0c42f884b0bc2 0x31c070883f007e 0x15c1068dc713b6 0x15e3ef8e4d1046)))) (q (q (q (w 0x1c42e861b19a9 0x212c2038e831096 0x40c72688231d06 0x20c5e987df0102) (w 0x40409f80e1107e 0x20c0a9805717a6 0x15e0408103087a 0x216475781350ff9)) (q (w 0x183c11f8bf6813b 0x1b0c3be87891ae2 0xadc13d809d14de 0x128468d8ceb0566) (w 0xfc42f85e10eee 0x4fc06380db107e 0x54c02b86e701fa 0x3934411843d00f6))) (q (q (w 0x15e3ef80810206 0xbe405f811708dd 0x84c373841b05fa 0x22c044813317a6) (w 0x40c02b8137011a 0x204041807b087a 0x28d442f40578fbe 0x1c0c243809d9096)) (q (w 0x84c17982fd0246 0x22c02b81530fbe 0x35cc04e40bf8276 0x40e0608027090e) (w 0x183c5c283d911b5 0x1b1445e833310fa 0x2fd208bc77f0ee6 0x21f4307811b87b2))))) (q (q (q (q (w 0x12846f1887e826b 0x21743ec883f17ea 0x256c4d280230b8e 0x4d43c2878713a2) (w 0xa4c2cd81171896 0x28d442588591ad6 0x312a08bca3b08fe 0x1dfc43e860f0236)) (q (w 0x46e34a8641117a 0x11fc08d8117052d 0xc1408bc8591476 0x337c091885f0bbe) (w 0x2fc10a810312d2 0x15c0a98bd308aa 0x2dc09d808d01fa 0xf2a05bc0c1004e))) (q (q (w 0xbcc109823106b2 0x2fe6b984030246 0x2ce2081ca35004d 0x212c081885f13b2) (w 0x1f7c06080b7017e 0x23407e805702a6 0x1c8c41f40b78116 0x22dc3b98b43117a)) (q (w 0x35cc42f884b1312 0x47c18289d908e2 0x23404580b7023a 0x3f402b81530fbe) (w 0xef41ee8bd2816f 0x47c1138461014a 0x1c3a05fc7df023a 0x15c22284951d42)))) (q (q (q (w 0x217a09ac153027e 0x122c247884b0206 0x4fc05f8119026a 0x2cfa08cc15300ae) (w 0x100c2224135829e 0x1641f681351096 0x48c113809f014a 0x124c05f80c10232)) (q (w 0x54c3ef80b7027e 0x35ca05bc0fd00ae 0x12fc42540bf87fa 0x20fc18280a5017e) (w 0x3cec5438823023e 0x4e406c80b301b6 0x1f7c05b80c7026e 0x2de07e805702a6))) (q (q (w 0x50a05fc305097d 0x212c6b9808d095a 0x208c08f883f017e 0x31c06c80b301b6) (w 0x2dc07e805702a6 0x35cc51a884a8167 0x217c52b8027011a 0x3f409e808b13b2)) (q (w 0x109205fc7df02a6 0x1dcc3788c4b15de 0x100c20685e11426 0x212c2558445107e) (w 0x9c42f80bf146a 0x124c0458a5713b2 0x1f7c0598141027a 0x2dc07e805702a6))))))) (q (q (q (q (q (q (w 0x35cc247809c8167 0x1184013808d17a6 0x48c4608141027a 0x3f405b80b31e76) (w 0xbd204ec05702a6 0x122c1ac8557018a 0x28d44258445080e 0xa3404e805702a6)) (q (w 0x154c1e5409d8be6 0x2de1ac80b3880a 0xfc41f8495091e 0x27602b809d10be) (w 0xaac6b2844d1715 0xfa47578856817f 0x1c42e89bd1046 0x28ec01380bf107e))) (q (q (w 0x89c08780ff1282 0x51409f83eb0ffa 0x1f7c023804b00e2 0x294050844508e2) (w 0x122c5e9808d07fa 0x22e205fc155090a 0x1f7c22280a51b02 0x2f4c046815507fa)) (q (w 0x36e02b84850916 0x89c08e80ff1171 0x284373802901b6 0x15c1fe80a5150e) (w 0x11142428bd3011a 0x2fc3ef81550916 0x296246885f00ae 0x212205fc27d1b51)))) (q (q (q (w 0x311c5d840db8dbe 0x46623d8422821f 0x57a09acacf17ed 0x129c3814137834e) (w 0x6ac5a482408277 0x902106c23d0aca 0x8f42b281ab16de 0x9063558b5c847b)) (q (w 0x108a123cc2b1de1 0x11c16742f991b6 0x1c42043db8092 0xfa673487b687bb) (w 0x32321fec03f0f69 0x20f220dc58b0ac2 0x1c41f443d807e 0x31400884f688ab))) (q (q (w 0x13c451b803303ca 0x445b98ea888df 0xcc0cc80c5040e 0x11bc51b84f10b6a) (w 0x13c42148c3509e2 0x208414f81028067 0xcc40f844d146e 0x237c14b403389e2)) (q (w 0x28d4410446f9896 0x9c30a861b105a 0x12565738cbd05c2 0x186c410849b0a8d) (w 0x20b465e84f1103e 0x15d43e68820897f 0x141c26bc4f10c36 0x36ea271c4f1197a))))) (q (q (q (q (w 0x138c0cb819509ae 0x65624a8cbd09e2 0x71438a8d670f61 0x1f3475485271042) (w 0x125425f84f10b6a 0x4ac33341c5832a 0xb8c3d8829f053a 0xc41ab83c10f9e)) (q (w 0x7142ba85050a0e 0x32f427884bf032a 0x32f430a849515ce 0x24c6698c58832b) (w 0x16d47a581c59a26 0x231224ac6150f9e 0x18544ab84bf99a6 0x2bea24ac5b5092a))) (q (q (w 0x3cb42b6821314ae 0xcc30d87cf02aa 0x1ec455d82e318d2 0x113424a882d09e2) (w 0x1632019c1951042 0x121472c44d79e9a 0xf0447f43c7878e 0x15ac1e385050a0e)) (q (w 0xb8c01984d109ae 0x2aec30d81950b6a 0x1aba019c4f11042 0x136c26b43c7806e) (w 0x207c069803289b7 0x6544138821089a 0x16d44ab81028067 0x6560198495105a)))) (q (q (q (w 0x15d4283818d0205 0xcc3e68495105a 0x109a0cac19509e2 0x40c41644e39392) (w 0x222227bc033092a 0x291c72c8f5f0686 0x15b463482130506 0x16d4037814f0ad6)) (q (w 0x13c401987cd0f9e 0x65627b81950fea 0x15840a7849b11ad 0x207c27880330f9a) (w 0x125441685e1032a 0xcc24a882d08f6 0x193c1f7866e8067 0x10c40a78eb51e8a))) (q (q (w 0x1c9c6fc885116b2 0x196c32e89430d86 0x1bc0a780f90caa 0x125675a8ebc832b) (w 0x2ec013886d0329 0x3e043f344f7900e 0x13dc16f8d350a3b 0x13de2788aa11c5e)) (q (w 0x1fac2be80d50a39 0x14762788aa105be 0x15842f08ed10f45 0x2ec01384f10f9a) (w 0x152e4cb80188a8f 0x17c227bc54709ed 0x1c04453446988d2 0x18546ba84be8a8f)))))) (q (q (q (q (q (w 0x13de01984f70aef 0x2f3c14484190fdd 0x34d22c1c4f1098e 0x1784237451d8a3a) (w 0xd54007446f861e 0x16c62ca8c4a8b17 0x1df428382930a86 0x1bec4aa816d0c82)) (q (w 0xc3c20684251292 0xfc30b883c8b9f 0x176607b88548ba3 0x173a2f2c3e30a81) (w 0x11bc01345ff8686 0x31bc674854302da 0x11be2bb85d90176 0xf1e28383c71a51))) (q (q (w 0x1a2310c0bb05e9 0x5540ac89d10caa 0x4940a48027060a 0xc41a185770c42) (w 0x84c6cd854f1b6e 0x2ec30d83c70aa2 0x13c42268b211542 0x118c3f740698b6a)) (q (w 0xbdc08e41258bde 0x134c092841d13d6 0xa1c0058d9b00d2 0x153c1098db706ae) (w 0xc459083c70aa2 0x2ec2da844d0c36 0x20f2034c4f11542 0xd0c03484f10b9e)))) (q (q (q (w 0x9c2bb85d908de 0x154417a41258176 0xeea1e3c507146e 0x349401b822514fa) (w 0x3e43cd8149078e 0x1bc35e86551dfa 0x494263803113a2 0x1fec1878a3b08e2)) (q (w 0x9c237834300d2 0x15dc2ec84f10176 0x3bb42348c2c80d3 0x141428380370b06) (w 0x49627882090aa2 0x153c1438a471afd 0x3ccc0928dbb0426 0x13c455080bb0b6a))) (q (q (w 0x1a477b87db0aee 0x27ac2338aec824b 0x366c0a342098bde 0x8246bf83e107ca) (w 0xb0c3628efd0f36 0x312c29385250efe 0x39342a1854f0aea 0x13c45508dbb0426)) (q (w 0x9c18787fb0fb6 0x17fc28242098176 0x2b9c2da82090aa2 0x20f43db85e1197a) (w 0x15dc2ec84f1024a 0x1a477b80bb004e 0x35e2034c4f70066 0xce01980690a3a))))) (q (q (q (q (w 0x16bc3b7843b0a8d 0xb7c2da82d1059e 0x1092034cd35037a 0x32146d8412594c2) (w 0x29844f181248413 0x100c27441259046 0x19542388ee0844b 0x1a121ddc0f91112)) (q (w 0x16c414943c78622 0xf96115883e87c3 0x11ec472441d948a 0x1a744aa869b0e66) (w 0x119e01f841c88c7 0x9a234c22b10bd 0x13de115846f83ae 0xcc28ec22b1095))) (q (q (w 0x38c0c38e5a8a8f 0x2b2c3db879b0f52 0x3b4c3ed820f0caa 0x176416f830f037a) (w 0x3c0473441879aea 0x61c68b80690f6e 0x6f4019884b0fb6 0x20842a387fb05be)) (q (w 0x61e1f4882080d3 0x29ec52b87d50f6d 0xb7414087db030e 0x61e4108069004e) (w 0x279458280c31a7d 0x61c14082dd0b6a 0x1a64108069004e 0x15041ca83fb1419)))) (q (q (q (w 0x124c4d388f6830f 0x16b409d800f1abe 0x1d7c2b0856b0b4e 0x61a1cac1550a52) (w 0x1bfa0c3c61b0bca 0x20a421984711382 0xf94206839506b6 0x2c06380e902aa)) (q (w 0xc3c16185e10012 0x186c46980271576 0x3a1f4cccf0066 0x3b2219c48b090a) (w 0x3b6004800b199e 0xf9401343e987d2 0x333c07682dd007e 0xcc1f480f71416))) (q (q (w 0xb7c52243e58b6a 0x16d45058ccf01da 0x3a4206839487d3 0x32f466781870ff2) (w 0x2400580c70066 0x3dc16f861b0586 0x3b455d83e507d2 0x14a40288a048017)) (q (w 0x3a626683010b1a 0x2a9c1fd84d11ac5 0x1c5450280b90b1a 0x14c0c3405180a2) (w 0x3a4028852880a7 0x209c06982e280a3 0x155c09c8e028173 0x39642008d5f0916))))))))) (q (q (q (q (q (q (q (q (w 0x55405c8a570276 0x14c028856b0ada 0x16b450e8cbd06b2 0x1f3c00585a70b5e) (w 0x3bec40f80eb0066 0x38aa028c0690c36 0x32f402980b905c2 0x3a62da861b0066)) (q (w 0x2ba402980d31c55 0x16d4019882701d2 0x1a440f8efb00a2 0x1ee2028c069199e) (w 0x1d34074c7ad1d96 0x14c3af84eb0682 0x234c013800b0be6 0xb0c16082bd05be))) (q (q (w 0x2e019861b197a 0x3a2075c467004d 0x2c3af80d909d6 0x333c07580f700a6) (w 0xcc16f82c3197a 0x2aec30d88d3004e 0x1a2005c06900a2 0x3a6c14940519576)) (q (w 0x19543c286410412 0x377c10786fb0d7a 0xc3c3fc88010ffa 0x11ac474812280a7) (w 0x1e7408b84070102 0xc3c7268b2d042a 0x28ec23b84710bc2 0x1e12074c7b902aa)))) (q (q (q (w 0x111447b8557126a 0x8a427285610926 0x111432140ed82aa 0x45e0aa84011d1e) (w 0x150c6258a130ee5 0x27448480350796 0x84c07f832300ae 0x12b42228cb50386)) (q (w 0x45c27280ed0926 0xc3c3dc815501d2 0x14c51d84710bc2 0xb7c07580f7004e) (w 0x186c469800b00a2 0x8ac03480330b6a 0xcc07580f700a6 0x1a430d88d3004e))) (q (q (w 0x1eb2005c05105be 0x333c00540358456 0x8ac3ef400b80d2 0x14416f800b0f8e) (w 0x186c01988d3004e 0x2e440f400b80d2 0x1460058069199e 0x209c1878e730411)) (q (w 0x190445e85e1004e 0x1bec37886c50cba 0x34e407b881f1bbe 0xcc41180511552) (w 0x188a028c0690016 0x29345b880cb06ba 0x36e456580f51b92 0x197433d8a850efa))))) (q (q (q (q (w 0x140c37d86f712aa 0x3bec07b806f1bbe 0x255c66787f5103e 0x208c4138a6100a2) (w 0x1a430d800b0066 0x13dc411400b8b6a 0xc3c231829080a3 0x10340eb802702ea)) (q (w 0x1842029c8230b36 0xc3c01381d70936 0x255445e877d0bf6 0x178402984210de2) (w 0x208c1a4800b08f6 0xc3c47040538066 0x1a60a7849b00af 0x1c5204ecf590ee5))) (q (q (w 0xe4137815316da 0x20dc3ca87b1050a 0x311c31c8c3b07da 0x11ec16484991446) (w 0x23e4478809d103e 0x53c41387790efa 0x241204eca35004e 0x14a42be89711d56)) (q (w 0x24cc38a81bf06e6 0xd242fd830510f6 0x255c2f0814f08f6 0x2742da8a35004e) (w 0xcc41180530fea 0x12dc573844f0016 0xb84081409d8016 0x2c02987f5013a)))) (q (q (q (w 0x27601f882c80a7 0x27343d840b980a6 0x14c41680b9103e 0x180c2388a9a81d3) (w 0x9ac13780930f2a 0x1ac59f40eb8f9e 0x39d42c7879507da 0x3b60a7855301d6)) (q (w 0x3b472c84b10f61 0x11c427740ed8926 0x112c0638ca1022f 0xdb43e68a550b5a) (w 0x53c1a487cf0ad6 0x1443fa80e901da 0x2e440f80331046 0x14c41686150b6a))) (q (q (w 0x15b427740ed8016 0x3ac2c78aa7077a 0x3a40768e590aa6 0x185405c80510fea) (w 0xcc3e78053105a 0x14e40e80518016 0x2e642f822b100d 0x296a074c7c7022d)) (q (w 0x1c7467784c50926 0x2414473879107da 0xd40748a1f1536 0x8ac3e38349029e) (w 0x10ec395803481d3 0x15b40e185af0a52 0x1ff201ac0e91542 0x10a41a88035032a)))))) (q (q (q (q (q (w 0x9c0298cbd0016 0x2e4019805111a6 0x144469802700a6 0x99c2af40358066) (w 0x28c465e4053840e 0x6ca01ac00b006a 0x28d400540b991e6 0x1444698027006a)) (q (w 0x15ac1b68528806b 0x2c25b892681d3 0x361c19e40eb80a2 0x1f343b784c70afa) (w 0xb7c76980350016 0x943fc40ed80a2 0x3ae019883f01d6 0x2c0198a3508dd))) (q (q (w 0xc1463b82a4822f 0xb741408a030576 0x14408b89df029e 0x1f9a08bc00b08f6) (w 0x351c69a8a030682 0xb7c0de8ed30502 0x45c005810300a2 0x13dc42f40eb81d6)) (q (w 0x2c01a86150066 0x16bc7c28d0a8067 0x201c16f81bd01da 0x3ac3f888490066) (w 0xce01a861500a2 0x10a401a861501b5 0x2c01980690066 0x176c518800a806b)))) (q (q (q (w 0x9c2da805105ba 0x2e0198429006a 0x141c6cd88a311fd 0x15d41098a570a0a) (w 0x13c42da8c690ada 0xd60aa81428067 0x3952028c615097d 0x3b66aa80eb8372)) (q (w 0x25d4722802d13b9 0x40e27885b512ae 0x3a4a08bc5750a0d 0x26343b9819f117a) (w 0x3cb209cc5e11312 0xab42da84d709a2 0x32f450e84f10016 0xacc05f82b6830f))) (q (q (w 0x70e13a81d08367 0x7f412d88f50a91 0xf6435689a10e92 0x21f43078457076e) (w 0x1e2c4c48b790bf2 0x9d42f081c30efe 0x117c33e41d1861e 0x7f61ec8bf71342)) (q (w 0x33a2104c57d0151 0x17cc0e842299516 0x99e23d895c83a3 0x3dba15ecbd70349) (w 0x194c355830180c6 0x1f7438386bb0ee6 0xc8e20680d11926 0x1ed20d9c0630365))))) (q (q (q (q (w 0x3c758435d81a2 0xf961b98528872b 0xaf655883090579 0x20fc3ce80d11611) (w 0x111671e883c87d3 0x117e42581d70ff9 0x892231c025107d 0x100c653422582b2)) (q (w 0x11ae715844288cf 0x13360cb858b19d1 0x3a8c1c983ef19e1 0x3d1226bcb4d168a) (w 0x2fb43098b4104ba 0x194c32d88bd0d86 0x32426b44f7829e 0x13de0a784f71492))) (q (q (w 0xa844258f270ff5 0xa8601380db088a 0x10fa222cee708d5 0x14fc307846b87b2) (w 0x1b3c47389e7117a 0x11141ad8a4d0da2 0x178421482ad0926 0x52c5a244458692)) (q (w 0x2dc41e78b950726 0x279c4d6853f149a 0x1e143c3865d11ce 0xd24222887d0f16) (w 0x16d42ec884f0ff6 0x2e845a044458016 0x196c59b88950d86 0x199c5a2801d0ca6)))) (q (q (q (w 0x303c3d6864f0726 0xc441848493093a 0xb245a682bb0c6e 0x201c0a7847b0bc2) (w 0x11140eb87c71002 0x3bdc150842908be 0x2c0138f671a46 0x1eb43de84f6803b)) (q (w 0xd5c33383a90543 0x31bc6368165032e 0x3d9c63d85610aea 0x11162498cbd0016) (w 0x31c0518b090f35 0x15fc2c08031005a 0x13342838ce91a06 0x3ccc2788667032e))) (q (q (w 0x11143fd87db0926 0x32f47b385b51dee 0x28e77b84450f6e 0x31b414f829d0255) (w 0x153c1e28f5f0782 0x3cdc2668d7f0cce 0x226c3db8301018e 0x1e1436286ab0cba)) (q (w 0x213c3fd887d0f16 0x348c77b87db0bb2 0x2c7b385b50bb6 0x12d2222c0a31e66) (w 0x31c59d412b8256 0x1aac32e812b185a 0x53c30989170f16 0x4ae1ab83c10062))))))) (q (q (q (q (q (q (w 0x291c0958b19100d 0xa7c14d829d0426 0x31bc6368165032e 0x31ec2b0856d0aea) (w 0x3bdc79980a3088a 0x3d9c2da85db1a46 0xf4c278800b197a 0x31b414f80328147)) (q (w 0x32f42ed8c7b0aea 0x7405185b51642 0x30d4019412b804e 0x1fec191835b0ece) (w 0x36c095883d109e 0x7427880a31642 0x3bdc6918cbd0bb6 0x9c00585b51ece))) (q (q (w 0xadc67b8c92803b 0x1e2c3c386ab134a 0xce00580d10c1e 0x183c01982410f15) (w 0x8b2019c00b01a2 0xd740aa81210916 0x1aac32e889b0602 0x183c3c587850d8a)) (q (w 0x2c01987f91086 0x2dcc1098d9b0bc2 0xab42b0856b0ada 0xf4c2da8b210016) (w 0x113c55d8c3505c2 0xce01384f1003a 0xab42da84db030d 0x28e30d84f10016)))) (q (q (q (w 0xa7428385cd19d1 0x28c5b980330012 0x186c17084bf0bb2 0x2c15685b51576) (w 0x7422784f1004e 0xce27882288013 0x153c051c1011afd 0x9343db81471dae)) (q (w 0x2abc21d84390496 0x16d43b385271d52 0x40c278800b055a 0x4ae00e844d004e) (w 0x295c07f8a390245 0x3d7c1e0865d0f6e 0x183c6bf878b078a 0x84c2f08283148e))) (q (q (w 0x15841e98f330ada 0x13c42da85d90256 0x40c3fd806f0fb6 0x14400e844d004e) (w 0x2601380090206 0x1cbc3cd814b0da9 0x18143db854317e2 0x308c29284710b4e)) (q (w 0x24f46bf8aaf0ad6 0xb843fd831f132a 0x9c2da8aa90c2a 0x1134004884b0692) (w 0x19c1664103803a 0x1cb413e827b03fe 0x26dc3b986730d9e 0xe422584931526))))) (q (q (q (q (w 0x147c02981c91b7e 0x1784156819f0a42 0x372c5b840538b5a 0x279c4d6853f149a) (w 0xd243c2878711ce 0x1ec3ad8c7280cf 0x174c07083410186 0x16bc2d680530896)) (q (w 0xab42da85290a4a 0x9c142801d0016 0x4ae4f38f0c80a7 0xd6c1c386d111ce) (w 0x124c2b083d900a6 0x10a42f0887d0c1e 0x1edc0a4806f0692 0x1fec0a580670f36))) (q (q (w 0x1134427884b0bb2 0x2f042ae4053803a 0x14a4292819f0b5a 0x24045d68d7680cf) (w 0x19745fe8eb516a6 0x19a0a3c6c50d56 0x183c1ad84930ac2 0x1b643c58a4d10fa)) (q (w 0x14c2f08491028e 0x213c2da87fb00de 0x74226884b0692 0x10fa029c5d90016) (w 0x8ec19b86bd13ce 0x183c1ec825517ee 0x1e2c29f81ff10fa 0x61e2f086fb0efe)))) (q (q (q (w 0x1c944b88acb0f35 0x964182893310f6 0x1b1432e8337066a 0x213c214850f030e) (w 0x1c940c589ce830f 0x1e6c142826f12e2 0xb840c3814b0f6e 0x1134425802700a6)) (q (w 0x2408185d9003a 0x14c227801c80a7 0x28342b58e388207 0x101c2728d5f090a) (w 0x17cc00586a502b2 0x378432a41878c36 0x34c0c387908453 0x34411489b51e4e))) (q (q (w 0x378437f41878016 0x37843c2860e8453 0x61e0c385390a6a 0x1fe4116c2e11575) (w 0x61e0138187004a 0xfc01289570ff1 0x16d40c385d90c2e 0x8b40134187804e)) (q (w 0x124c0528ca8845b 0x1ee43bb815507d2 0xfc36f800b0c36 0x61c41f822d0ffa) (w 0x2602980090206 0x72029ca57004d 0x29600484b710b6 0x2a6407c8b750c19)))))) (q (q (q (q (q (w 0x124c25a814902a6 0xbfc22585df17ce 0xdc452b85610b66 0xa0c5238f33002a) (w 0x15b401383d30426 0x113c1b98e2b18f6 0xab400484b7003a 0x40e27885b50016)) (q (w 0x40c2d48af50541 0x3ccc00580150752 0xa0c5238a570ac2 0x84c25b801d089e) (w 0x31ec2b6802707a6 0x40e2da84f10012 0x10ec19e82ff1bb9 0x13340818bfb086e))) (q (q (w 0x16d41098283148e 0xf4c278800b055a 0x742278f33004e 0x2463d856d096e) (w 0x5ac1ab8ce88207 0x40e081800d02ca 0x196c45e86c3057d 0x193c1c98b450ca6)) (q (w 0x18dc1888309093a 0x17841648b4d0576 0x2004403814f08f6 0x9c08181d70ffa) (w 0x40e052800b0012 0x194c473889513c1 0x353435941878caa 0xcdc19a821b16de)))) (q (q (q (w 0x1b1435583b9117a 0xfc4393871d0e36 0x61c5a2839310a2 0x11c42d386050a86) (w 0x3a46118525033e 0xd241e68aaf0ad6 0x1ff471c8801169a 0x265449e814f03ae)) (q (w 0x17cc0288615063e 0x9c2da844f0206 0x29400484b7003a 0x1d543dc40518016) (w 0xcd42a186bd1116 0x24cc04d83050b12 0x113c1a08075050a 0x7cc12b804b02da))) (q (q (w 0x15b468f8b8709d6 0x6e452a80eb04ca 0xb842da84b7003a 0x24028814f004e) (w 0xd040df83e480eb 0x124c224409b8f9a 0x11c07c8ad10ca6 0x6fc1b981f900b2)) (q (w 0x3247b18c0e814b 0x11ec6508d311112 0x1bb437183490592 0x15842be80a50dce) (w 0x30c060844f0136 0x12dc00e80751466 0xb842da8a0b12ae 0x144005814f004e))))) (q (q (q (q (w 0x45c63d40758012 0x255c00484f1031a 0x14403a85b5004e 0x30404d844e80a3) (w 0x12dc00e80270186 0xa1404d40758012 0x1d4580818b089e 0x2425b801d0f9a)) (q (w 0x7c203ac02705c2 0x30c060844f014a 0x28cc06a828305fa 0x15842b6857d0652) (w 0x74156832b00ea 0x255c1708051096e 0x53c00585b5004e 0x53c00440758012))) (q (q (w 0x29620b844e8137 0x152c06ac0150729 0x54c54c80f88207 0x2940818f3517ce) (w 0x742da84f10fde 0xab41958009096e 0xa0c03a809b0016 0xbec17e82f3004e)) (q (w 0xb2426b418780a2 0x61c0eb845f1002 0x1e2c355865d16a6 0x15842b583290c1e) (w 0x2c15684b7004e 0x2402880750136 0x20ec5a241878bc2 0xb2431b849d0726)))) (q (q (q (w 0x20041a48b4d08f6 0x61c63d81d708be 0x2c25b80270bc2 0x61e00480750136) (w 0x291c1d481030fdd 0xca427b828305fa 0x3ccc2788c7b0ac2 0x201c436884903ae)) (q (w 0x1d402880270b6a 0x61c004800b055a 0x12c454c80668207 0x38e4557856b17e2) (w 0x12fc49e844f03ae 0x16d40818615132a 0x2425b801d004e 0x26c00582ad0656))) (q (q (w 0x7442d805100ea 0x1312004c009096e 0x1c747b18e1f181e 0x239c06483f10e66) (w 0x328444489050dee 0x218a00ec349143e 0x3e41868b6f03aa 0xac419a8307066e)) (q (w 0xa62028c275029e 0x154c52a8c03094e 0x55468e84ef1cfe 0x107445a80c7091a) (w 0x1ed451885d1107a 0x2401f87d70b6a 0x11c44ac40678016 0x17441a4842700eb)))))))) (q (w 0x239c004803f107e 0x13bc07682e28137 0xab42da8aa90c2a 0x3b6004828d0016) (w 0x19c3518a310135 0xcf 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(3,991319),(4,16711999540),(5,16711999542),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,657604719426961424),(14,454916894852833312),(18,117654522871849),(19,1474612),(24,1613965),(25,127008962617508),(26,8302034736750850687118),(29,102769025321356900470194208),(31,2072663),(33,18790932487),(34,1062975417751773317),(38,7748821399743472746101724888621132),(40,63477127937410354541170408846906531846),(41,103915527094324),(42,1612345296145489967),(43,68725785403424),(45,1261055727171272711),(47,1333091880732508167),(49,153934379532293),(51,9335174024613143978198),(52,68725987008565),(58,126039962567257068057165877),(63,7707625166437680026093651579224108),(73,9335183031808640229538),(75,25636347995),(76,180325276295209),(78,100063880339510),(81,8265069198705975058528),(82,123160000930003),(86,155037179535383),(87,841829754009663420360179130372),(88,102762089255492298718887940),(89,9335043405928150999180),(90,762603102947862041928107343876),(91,76472970796827534550990980),(92,402940847483183102285829031993510476185604),(93,127008962437301),(95,32038563591343554183880708),(105,11342266455),(106,981900731069595794),(109,16913186940),(115,40878324964733532166222064296324644998),(116,127008023109798),(117,1108012517094187177),(118,9335174024612606869666),(119,56630687752230),(123,138555177050236),(125,1139540462862303411),(130,936843840987472014),(131,75566055071195379099197599),(132,824258248953725061),(133,1139541562978214096),(135,12544263407214508228614),(137,547235391754325861582219911303),(139,1157556511243518116),(140,186925366124626),(141,6267574089414336164467687542923308),(146,13135613129711046983734),(148,881516076996489581434625130528),(149,8458606641732303652990068623851598),(150,113949449825943250681651241),(151,62871189992352237745176712),(152,68007944116079295816859781),(154,33551012259561783586832428),(155,544992183452082217),(156,609136323132981161936908902450),(157,1126023616599310495),(163,130870832136713835574009888),(173,1071983720276615343),(174,140752924811429),(175,66524144902182),(176,77379554463065164230156433),(177,13691822245),(180,1107986675685154966),(181,15369609379),(185,1387137825644027909),(190,9335065932723589333078),(191,10773348927599370633253),(192,10773348923201055662084),(193,8707750515283405938852),(202,58280626266153),(204,810742502202318980),(205,47833453879334),(206,75264044833085625088704680),(210,262460819782225059435908317188),(215,8523224525002106986646),(216,4464589503479815790632),(217,93702081674226838412795926),(225,1950091627691679785),(226,9445872503453977485474),(227,9335160511064878801074),(228,819750800968704134),(229,1035923583082487942),(230,77380587548294986983702696),(232,563006032205750313),(233,37782843005097485089226768),(240,10920963408737201324040),(241,1333122118241820708),(243,180326417145897),(244,180326148710470),(245,7261870235288784176542525006733350),(254,562166743131936001733334176064983022288940),(255,1711436586065633325),(257,18790817814),(258,1769972931565568044),(260,77682302390743850795761800),(261,1697913689065578537),(262,128461577598983638876569647),(263,229254952878133),(264,208915598770267),(265,102266259734690),(267,1711436586065436741),(274,9445746396616225038481),(275,105016045478050),(276,23019167831),(277,6778429481),(281,1067474069577007252),(286,128462463042699176935047215),(291,871612556682229075378531172384),(297,66523205255204),(303,932340241360216209),(307,229256563793988),(312,544973491284549637),(319,12619104324228106305558),(322,118209647992979),(327,53332152868917),(346,1720561982014980164),(348,1153058409173917865),(349,68725651243040),(350,49183971407716159712440243665362034706),(351,1720550987703640096),(355,4501501001627026997318),(356,563005485268705312),(359,855785096552431766),(363,436899746758787094),(374,1396149423549374486),(376,15495814494059871223834),(378,76170444013856571874508940),(380,841837009557000625773829537836),(385,66525151658025),(396,1153060608197386409),(401,4612163447821343055913),(407,1139548160517742812),(413,887298196832829572),(414,896305396087570564),(415,950348591616016516),(416,124804368744580),(419,614092616651671162300564496534),(422,3800466178930859606048),(424,7181353014),(427,13691822212),(428,15302434948),(433,1117016417478754424),(442,37782843036626531845374023),(443,126457663250566),(444,37782843009600534893674502),(446,124826092322162294569361431),(456,1567320846489067599),(457,1837526928123871308),(458,8043730788922128744582),(459,923326993851793540),(461,180325276221481),(462,932334193106534532),(464,1711436585126060123),(465,986377388634980484),(466,1842030525804879918),(467,119860593524899),(470,1010273924621897149057988132908),(472,180326417072145),(473,544996034964021289),(474,51509735027116656698627264127892119556),(477,77380587354569824060833800),(479,125909249695949),(481,1035940627458949294),(483,15089999660526044921902),(484,66527702065244),(489,127008962420909),(491,14094789720068594458692),(493,855785096552194183),(494,126458199482470),(495,139104932896956),(496,14020912673431214325813),(499,8523413694331284504783),(505,1842126185061228576),(510,16980295838),(516,1878034033922203674),(522,188022797295635),(525,9445795929612371312761),(526,9335079439671092756533),(533,4058747619210361757718),(534,463901001544630279),(536,20670013493),(537,123709890871429),(538,67103057689934427164237969),(542,139103255052384),(543,32040076422541273759072332),(545,999917878962077846),(554,125358687854692),(556,208915598770235),(557,22817792091),(561,125358687567913),(562,108210298300759652438523911),(563,8302034753247350726801),(564,1135032458744864809),(565,33551602636447383093428300),(567,1026874047126208553),(576,32038784961280735921094660),(584,4612235513110284541984),(586,14906410421715749642272),(588,193522435891280),(601,109409527963689),(607,9445872513349716844712),(611,1040455773166428295),(615,229256563826741),(618,563001633622269984),(619,693279671370998990821226971154),(620,68727597735989),(622,186925366075460),(625,22079569988),(627,123709420740694),(631,1153060607593136290),(633,15436906723),(636,1531279405287620645),(638,107602810147447198309589033),(651,1612356293946564646),(654,1026943866785669161),(662,229254953050189),(664,224855966539780),(669,1153060608667254845),(670,14362591353),(671,186925366157403),(676,1639370194458083372),(677,74357276762474696936931475),(683,990906280989720749),(686,247718872373968904),(692,1648378493358686254),(697,131407076245678),(701,8707854109071898083461),(718,1927607717301207090),(748,138555176222816),(760,138555311210682),(766,37783433323425291303231529),(768,549700692145365843807275499662),(783,213856219611140),(786,27716960366),(788,15827612679809471152133),(789,222652312633348),(790,3318039),(791,224851335888900),(792,7748447747163028619411),(793,1878069770264739893),(794,3481897),(795,549492487162134560),(797,1751958533056086060),(798,1265559329550417942),(799,1139534412930908308),(800,3547445),(802,84628718488134521171927072),(803,3318029),(805,3252503),(806,3173083187703512612868),(807,32039854985043497118449708),(808,1256562576193077324),(811,3449113),(813,3514649),(814,3547417),(815,3186971),(816,3350811),(818,3252517),(819,69823657410009289765150852),(820,3350821),(821,68725987008544),(822,3252519),(824,3350823),(827,32040113316021720032788484),(828,18790817824),(829,3547433),(832,1783483730447679532),(833,1819512527466643500),(834,1842030525603495980),(835,1751958535203831884),(836,32038674262801896899411984),(840,1769972933713313868),(844,68725651243061),(847,139105067278520),(848,7674638263316085088398),(853,3547447),(854,1824016129241759820),(856,1878068121400131634),(857,37480611392548597437677612),(858,12987985061900917964832),(866,3547457),(869,3285319),(870,3318097),(873,3800484181234002763814),(875,3514697),(877,1945622115810689074),(878,3318109),(879,16912449623),(880,3318111),(881,80273342496875),(882,756685010740740136),(883,1026900988382969956),(885,563017030409273421),(886,1134987379439861884),(889,1121531562179608760),(890,1711498158918287452),(892,1531349229846102070),(894,463926292795129878),(898,9445872500154973225119),(900,9150598493085333971064),(901,37480611550193828399530060),(902,963850593599782998),(906,819735405523927094),(907,1035908187637710950),(912,110025385198003785904521284),(914,1008886589873487968),(920,209464213692517),(921,3481957),(924,3383655),(926,3449191),(927,463926290647785513),(928,5963283469650676715366618245554181),(937,544994935452770372),(940,762603102947862041928107630598),(941,68915560935102388437680265),(942,1117012568181407864),(946,563017031751532604),(954,14020912730611725082677),(955,68725785681975),(957,207264250519590),(960,3137893),(961,14906694158940789022796),(967,66524480446514),(971,25300533280),(977,175930249846837),(985,86871217586308),(991,188023401308247),(994,139103322087600),(996,1121500773102297223),(1000,8120664096),(1006,1860034479557894166),(1009,23018520584),(1010,127001042673703),(1013,140754199961769),(1015,9224493560170953719986),(1019,1121531561642483893),(1025,102762605831893554693193732),(1029,522466313918402277334697787524),(1035,37782842978067640652111918),(1047,69521425950599287018021011),(1048,4361173682034490242070852326752391),(1049,25637544058),(1050,846777897163571333),(1051,3911083585281550499844),(1052,1116972980930379896),(1058,14811038588914363713847305),(1064,193520556679200),(1073,262474118076930293647676858374),(1077,180326282944580),(1079,1878069772278227021),(1081,1540287703718486098),(1082,13209309965288424726560),(1083,101167217877125),(1084,9076653869361651949718),(1085,846777897163497605),(1086,25636610142),(1088,779213455983067284),(1090,14021056788619290443844),(1091,25636356179),(1092,50582098542600),(1093,3416421),(1095,169328817659957),(1096,3383639),(1098,3383607),(1099,2547993),(1100,30240126795798),(1101,3416445),(1102,4612122918174616682528),(1103,563009333559541792),(1106,2629913),(1108,1139540463332327612),(1111,4612235513113438994492),(1114,170427993726998),(1116,102266460979345),(1117,1531274456344436807),(1118,3383679),(1119,3137917),(1122,9445872513349582553256),(1124,1396182408629723183),(1125,8120565792),(1126,544988887534764064),(1127,9445872502354264948909),(1129,140754199961781),(1132,1724931989905735712),(1133,37782842991578438326140972),(1134,67076518019104),(1136,51681073471520),(1137,47832782790709),(1139,3416405),(1141,139103590695108),(1142,4612122917624860950560),(1143,463922442357063727),(1144,3514721),(1145,153934245396487),(1147,210015110414430),(1148,3449173),(1149,369332556396904484),(1150,7932928714643804070023),(1152,1261038134985228295),(1154,436899746759082016),(1155,8120926276),(1157,6789135974591974047796),(1158,10773348932546904498180),(1159,25636610158),(1160,66526762164262),(1161,68727597539398),(1163,60479448154144),(1164,67077591662624),(1165,1585335794821480480),(1166,53329535508518),(1167,121504424468540),(1168,1112492474403037332),(1169,544991083940454441),(1170,10330721647072387530757),(1172,169328482099236),(1173,1153060608197492924),(1174,1153058408838643896),(1175,1837528577726980174),(1176,1153058408301519029),(1177,103366442524819),(1180,1112492474403037348),(1182,140754468692149),(1184,105015844151461),(1185,3416373),(1186,1153060607593390268),(1187,140754468577468),(1189,56631627538454),(1190,454917442998018084),(1192,1139511873076895892),(1193,6789226074075533926550),(1194,3514709),(1195,1153058410314768553),(1196,126039962567322489535889461),(1197,3449209),(1198,27985150020),(1199,3911137633424411607046),(1200,25636380763),(1203,25636356147),(1205,9076626847212990808115),(1206,50583373799465),(1207,22817570867),(1209,1153060609606820021),(1213,436896996302168086),(1214,7932928714644005372054),(1215,1139547610023649464),(1216,68727597662268),(1217,27917778976),(1218,32988906012704),(1219,32989040255008),(1220,208915598639164),(1221,68727597793340),(1222,4612100382582146220070),(1223,25637642463),(1224,1031425482020004013),(1225,4612122892333006225416),(1226,139104932700341),(1229,1040432131384615062),(1230,1531393204271153205),(1231,563016480989167676),(1232,33551602663466231273193518),(1233,68727597809758),(1234,3449175),(1236,549490837424848966),(1238,3449161),(1239,436900845464985608),(1242,18790662161),(1243,549490835277103142),(1245,1531282153596895238),(1246,1121496924677243028),(1247,1724939137335443543),(1249,1387141674270367780),(1251,828762948898160788),(1253,616563056637840618469367021703),(1254,139102919516319),(1256,229252738285621),(1257,9335160511064274591891),(1258,549499634591391782),(1259,170427993727014),(1260,139100905914530),(1263,810740300292784168),(1266,9076626847213997441172),(1267,229256563826765),(1270,9076816018191838306487),(1271,196819762864198),(1272,3121495),(1273,3514711),(1276,3221487638),(1278,1139511873076895877),(1279,208915598770268),(1280,22817824836),(1281,8523364137141049639047),(1283,1153058410315120854),(1284,68725986746421),(1285,139104933036216),(1286,9445868003702574022860),(1287,1153045214564941969),(1288,21476286561),(1289,27716984926),(1291,12987070831176427241489),(1292,180325276237865),(1293,68726725247027),(1294,140754200355000),(1295,22817841244),(1296,549700692219197857197966221462),(1297,186923755470930),(1298,197366028582950),(1300,8449626689443103457372),(1301,218254266122244),(1302,633901773084911518939671339176),(1306,8389402677),(1307,125909249327253),(1309,8389361717),(1311,1139547059999326328),(1312,15302434981),(1313,180326685523976),(1314,139102583586856),(1315,9076816018191838306482),(1316,153934379614230),(1319,1783483732595425356),(1322,1108012515215138985),(1325,67103315912816914985115793),(1326,1333121018595975206),(1327,963862685744357416),(1328,125356539945014),(1329,999917878962077875),(1330,1139547610896007344),(1331,139104932790487),(1332,846777897297813668),(1334,77380587498732848476881044),(1336,2531609),(1337,7932933216593492828311),(1338,1531393202660483108),(1339,66525822763076),(1340,15436669071),(1341,1121499673590669445),(1343,828761849185280148),(1346,3481929),(1348,8707709976289488437393),(1350,56630687858729),(1351,103366442377268),(1353,227055459819558),(1354,15237452002731642806327),(1355,1121499673590669476),(1356,11275468809),(1357,6510313489),(1358,436899746758787080),(1359,1121500773102297238),(1361,1076474122878681250),(1362,1108012517093875847),(1364,139104932913336),(1365,216195324652552200),(1366,102763269937208102918701134),(1367,1040454673789214919),(1368,162730942472230),(1370,7674633752569565028488),(1371,9150593988936689303702),(1372,136905708282040),(1374,1824016129711661132),(1375,1121523316177813670),(1376,187472101801992),(1377,1639370194458026028),(1378,9076811514592278274246),(1381,2293777),(1382,9076694401758298259591),(1383,4095641104608263618604),(1384,8523395679381877997718),(1385,139103724937379),(1387,4501501006575768625199),(1389,1153058406153371702),(1390,2924825),(1393,77379554463065167451390111),(1394,9445746394417134690464),(1395,136904701575352),(1397,9187514495383337353363),(1398,67102135271651103913197713),(1400,824248351939559476),(1401,1139548161390158012),(1403,8389599326),(1404,846777897163235461),(1407,1022420481855627428),(1408,1022418282630906004),(1409,1040457422433992870),(1411,779215654939140231),(1412,2751643665),(1414,8449437547608159715461),(1415,9076626847213997645974),(1416,626473526762809314453939830934),(1417,13209409044479287631951),(1418,8523251547150365401238),(1419,1153051262079803537),(1421,67102172214685994126139542),(1422,8301827554674377588872),(1423,8117414159882596286597),(1425,1139540462862303355),(1426,9445872497403442348197),(1427,71939277558301698171330705),(1428,6494006103054195196039),(1429,195719848542244),(1430,335889),(1431,184668477590741000),(1432,93096733982828800314474549),(1433,102762716534888639605293060),(1434,1333157302144147492),(1435,218256749289476),(1439,436900846270414856),(1440,21475631152),(1442,224868918812704),(1443,9335115471767049961634),(1445,13208332681418425835527),(1446,6510305312),(1448,995351048825208840),(1449,20804198419),(1450,139100570427539),(1451,186923487027268),(1452,193520556793888),(1453,53332622934048),(1456,4026793992),(1458,13208332681418425950249),(1459,1135007168165814326),(1460,162730942472228),(1461,8301823051074750234764),(1463,1720545485649223727),(1464,180326685605929),(1466,3137817),(1469,29058932784),(1470,8120967216),(1471,208915598762076),(1472,208915598639163),(1473,68727597793372),(1474,210014908588079),(1476,3129451),(1478,9150431836806961201300),(1479,4575283472122610548780),(1480,4575283473772683313201),(1481,229254953140260),(1482,32040076400018327283007504),(1483,1639378441399271473),(1484,7261914758813403911698705398923268),(1485,8120508448),(1486,8120967209),(1487,170435509936181),(1488,1396146124343336982),(1489,18791604256),(1490,1711554783766782029),(1492,1612345298024325127),(1494,153934379614213),(1496,102762605831901251408805892),(1497,1612345298024915023),(1498,8120434696),(1499,66522601144328),(1500,270246217769156630),(1501,1603340847884836932),(1502,1603336998922854436),(1503,25636462686),(1505,25636356155),(1506,13134536697925876686916),(1507,8120434710),(1508,1612345298225651719),(1509,14094897806459651350560),(1510,15053020599039849799758),(1512,99143944944950097314693188),(1513,1026940575633997924),(1516,136904298651817),(1518,3088713),(1519,14094897793815267631136),(1521,7932955736241568268447),(1522,103912238424156),(1524,210014908981327),(1525,195720251220036),(1526,25636487227),(1527,7637744768021773295756),(1528,1040449725315408017),(1529,1837526928593756238),(1530,32947139744651717431099436),(1531,4095636594410358423596),(1532,9334899274795613192337),(1534,175930249535520),(1535,1819512527466668073),(1536,139104932896952),(1537,981902380337037398),(1540,139103590686901),(1541,3221561376),(1542,563003286044246048),(1543,1783483733065326668),(1544,4026794006),(1545,436900847075794976),(1547,186923151482948),(1549,139104865665144),(1550,31133566403654604560826376),(1552,186931137445956),(1553,77380587615850080906035388),(1554,7674638256168252850309),(1556,1153060608197230779),(1559,121500598534152),(1560,7674633752569565028492),(1563,108211847827261846859669536),(1564,1396172513025081391),(1565,193520556802127),(1566,51509735027116656698627264127892078596),(1567,13209345994085242626116),(1568,9150409306713055330424),(1569,881501563282706316697627066372),(1570,1603336999258103813),(1571,186923755470853),(1572,14362632313),(1573,1711436586065690677),(1574,138555311210687),(1576,193520556818449),(1577,557139212270719285252192338054),(1578,945823670625571699057339252780),(1579,93098061459254595981475844),(1580,1153060609606852828),(1581,68727597736033),(1582,9150301218121834332280),(1585,1603411766250586180),(1587,66525017374773),(1588,125909249466541),(1589,9150648017835143397476),(1590,129757876101284),(1591,129757876101316),(1592,52896666541324006669254792),(1594,6752265023136403062824),(1595,815243901531111464),(1596,609136019573626447386241253544),(1597,1121527164602982497),(1598,4575283472122610548773),(1599,846783026873813153361980653572),(1600,56631627497508),(1603,1031425481885761669),(1604,1603468391569203268),(1607,8389599342),(1608,20871856238),(1609,1540278906820018231),(1610,25637544061),(1611,1387164214124494853),(1612,1720441585491435542),(1613,66526292402229),(1615,233650919079944),(1616,50582098542614),(1617,18791276566),(1621,139103322226833),(1622,68009715161149554038136982),(1623,207266331279413),(1625,3579082718850914066440),(1626,69822218365786218780942486),(1627,1112515014391406756),(1628,3726683693039764258852),(1630,140754200355032),(1631,237502900961340),(1635,9076811514592278274183),(1636,9445746397715736666272),(1637,8191327264457945768071),(1638,169333179736117),(1639,16711950551),(1640,139103590695076),(1641,139103724937437),(1642,1153045214363517087),(1643,32947139744644019507281964),(1645,101716906541111),(1646,77379554490089513927573649),(1648,74357129229057803783684231),(1649,1153060607593439420),(1650,1130525566757953671),(1652,127008962543780),(1653,170430141227061),(1656,495449291633590304),(1657,67102098400679855119319182),(1658,923334691372802184),(1660,170435509936178),(1661,169335864074290),(1662,6936696432327499325573),(1663,22885122158),(1664,871547268379142867151990652960),(1667,7932955736241568268438),(1670,135805055565988),(1671,1139548160517439581),(1674,13691822217),(1676,9224480048822248685746),(1680,21476384816),(1681,139104932913368),(1685,77380587548290038174654626),(1686,180325276221445),(1689,56630687637526),(1691,1477234008789229576),(1692,136904298913976),(1694,14027366532),(1696,68725987065888),(1697,188022327394323),(1698,188023401275411),(1700,5838921781),(1701,56631023558711),(1702,1396149423549374502),(1703,8043708269821393158276),(1704,11363649245956354228265),(1705,124809201172684),(1706,1153060608063275196),(1707,9445872497403442348194),(1708,1540287703248683030),(1709,1878069772278186061),(1710,22818742364),(1711,1153045214564819104),(1712,1711436586065559597),(1716,32040039493016630860300332),(1717,169328817692725),(1718,37388999907752435237147534172206727301),(1719,1585320401457225760),(1720,1711543788650840109),(1721,123709890871443),(1722,139104932520105),(1726,8389402711),(1727,1008926177124515936),(1728,8191210155471317229710),(1730,125909249589285),(1733,136349106503689),(1734,609126650177158998776142250116),(1735,1040455773166313607),(1736,1648378493358686257),(1737,3911115110478472429574),(1738,102762605728309663215173636),(1739,1153060608667295932),(1740,3457034751262653465545754037217756119296213010),(1743,1108016365720846375),(1744,108202661326193491427246103),(1745,22817841234),(1746,10920927384338698674184),(1747,1108016365720846471),(1749,1139535514053419196),(1750,115456917242671316058193964),(1751,463918595878232086),(1755,13691822229),(1756,153937466695687),(1757,8707894651362471149736),(1758,170428262178854),(1760,1720442134777831503),(1761,544982837938790432),(1764,1333121018059104264),(1768,123625283092460846325055492),(1769,186923352809540),(1770,139104999973045),(1771,13135613059886421262413),(1772,210015110160455),(1773,14094852772111974023247),(1775,22817841239),(1779,123706333732904),(1780,25637642334),(1781,27985223762),(1783,552184128711348520985161769100),(1784,153934379532295),(1785,14905446626656480796713),(1786,6652892822303616835679901888675848),(1787,115461750888668854173417566),(1788,169328347815977),(1790,1139548160047980764),(1791,188023401332823),(1792,59847953106111429574983815),(1795,1139536064882180192),(1796,123709890478204),(1798,1107989974287311011),(1800,1157564204669730870),(1801,8301967182756440096913),(1802,609138439122577824249869156520),(1803,1639370194458083389),(1804,20736819208),(1805,7010591510957521100935),(1806,229254953140306),(1807,23891632229),(1809,77380403053827703919214752),(1810,1135026966690889852),(1811,1035947774888738918),(1812,9150598490336890331256),(1817,101167217795220),(1818,125907236135076),(1820,981897982156013608),(1821,8781663611061588770958),(1823,1819512527668027438),(1824,139103590449316),(1825,1603338098971279396),(1827,102266461036706),(1828,76472675441733133778714769),(1829,1031427681043259561),(1830,860288145685758111),(1831,886453927976558133305177079814),(1832,186923218518093),(1833,3726616139045353701412),(1834,1108012517094187174),(1835,1387164214124494893),(1838,7010591510957722427527),(1839,93098061459255695694430212),(1841,270245117116547080),(1843,37480611550193828399554638),(1844,8264965591174996852832),(1845,1441321209106374688),(1848,9335065933273747808416),(1849,1720550987703746607),(1850,1153060606586519697),(1851,1040457422433755271),(1852,210023567122598),(1855,9335065932173363380383),(1857,6510272567),(1859,1711436584253612092),(1860,12684566625),(1861,8781650092566124806215),(1862,100066162040855),(1863,1026944424730042468),(1866,56631627538487),(1868,1396146124611772457),(1870,62870046294216368882516103),(1871,3468379732013882802198),(1872,139103523487844),(1875,950363987329343654),(1878,1008921229388414992),(1879,56630687752233),(1882,175925014896672),(1884,1477237308465381417),(1887,9445795941709012926638),(1888,7047480489458133123112),(1889,1139534415548506271),(1890,77379554490089513994674321),(1892,180326685523973),(1894,1112493574183149727),(1895,153933775560711),(1897,968375087236694163),(1898,10604380193),(1899,71939794170730649237242037),(1901,16980295843),(1902,195720318345317),(1903,1117016417613045880),(1905,8302039254093500825732),(1906,1139530566855147724),(1909,194069976580101),(1911,37782843000590586591289390),(1912,102769025321361849212059680),(1913,8449626696043126374533),(1916,136904701649111),(1917,139102583701558),(1918,175925887311889),(1919,210022761750653),(1921,8412679160297299820596),(1925,139103724937380),(1927,139103590449315),(1928,22817767443),(1929,126457864577158),(1930,68727597793377),(1931,59489849137681396957854288591679340626),(1932,886467831398346051622787612767),(1934,9187491980683735875782),(1935,1711436586065551420),(1936,562980193548107798),(1938,37782843005098585406226510),(1939,55531176124457),(1940,981902380337037433),(1943,3911115110478942191625),(1944,1585335794821341216),(1945,127008962699471),(1947,9076784491345179041942),(1950,9187491980684071469263),(1951,169328347848749),(1952,114860497212376374477168672),(1955,1153047412648550576),(1956,4503209977636230447764000377847950),(1957,9445854497298651185320),(1960,9298267022916855414939),(1961,175925954453536),(1962,923334141617102993),(1963,6936818032816711434380),(1966,3547153),(1967,127008962617540),(1968,8191322758108935544991),(1969,26642366473),(1970,74962477623119650951454870),(1972,1441218407721967648),(1974,62870636594538024132509831),(1976,1112515566226948150),(1977,139103657795686),(1978,102762605809384903076855884),(1979,210015110176847),(1980,139103657705574),(1981,8449626701541020082338),(1982,84936484700425097595879477),(1983,10368223230032360546357),(1985,9298172444576438665340)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2676384 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x113c77285eb1bf9 0x367c4eb409b80ce 0x2e7c55f410387c6 0x223c34a88950206) (w 0x2c2da8607060a 0xb8a081c00909e2 0x84c2b885270372 0xab404d81030bda)) (q (w 0x233c50e87d70016 0x19c22784f10c2e 0x16d4004828d007e 0x27443c28e788137) (w 0x180c0f28343060a 0xcc6dd8c6f0c16 0x13c4467809b0ab2 0x185c50e8009051a))) (q (q (w 0x19c6698067089e 0x26e312865280cf 0x2b4c30a81c5097d 0x52c0358c2e8207) (w 0x2fc452a879b09de 0x34aa0c3c7db155e 0x61c6bf81c5891e 0x61e3db87db139a)) (q (w 0x154c55783a70125 0x182c61185eb0aaa 0x261423883050c0e 0x61c13a814f003a) (w 0x19c22685b50692 0x2c15682e30c2a 0x24e5548009051a 0x11c45f88a9b0f39)))) (q (q (q (w 0x27340e280ed17a6 0x53c3dc8985060a 0xb8c04987df1096 0xa341568aa90c2a) (w 0x19c226800b04ea 0x325a033c0090206 0x24e03280f914e2 0xacc2088deb0d45)) (q (w 0x23ea076cb371456 0x159c67841039ca6 0x293c340818787de 0x5ec08141c5981e) (w 0x1aa432d80f483ab 0x2cdc07688b500ba 0xc1c4c240ed84ea 0x19e0338d2283af))) (q (q (w 0x22f432d86bd00a1 0x796145854a80a3 0x7c62f08c911169 0x241468cdb0015) (w 0x177c04d84d68437 0x79414583a90fde 0x1584278800b0b6a 0x3dec055814f18f6)) (q (w 0x86c6c786ed01d6 0x21b43f885b507ce 0x26e57384f100ce 0x106419f8e770435) (w 0x2b9c03387f10136 0x2ae10d8ae68137 0x26c055818f022d 0x26e2788c7b197a))))) (q (q (q (q (w 0x11e4183830d0389 0x3b400e8985169a 0x7613a814f0126 0x24033886d0016) (w 0x217a055c06710be 0x21b4005809b003a 0x14200ec00900ce 0x1a5434e8943112a)) (q (w 0x3bcc291844a80a3 0x38942bc80a5095e 0x33a4019850706ae 0x201c028892902da) (w 0x22640ca80c7019a 0x16d4287856b0f86 0x19c43684b70016 0x31ec278801d0012))) (q (q (w 0x2200ec0ab029e 0x7600e8033946a 0x39cc0ff81fd0c1d 0x1e143bf887d08fe) (w 0x1a5432086990d7a 0x143c2f0888f041e 0x212c427800b04ea 0x19c2ec8009061e)) (q (w 0x1dfc6b840519df2 0x250c320811b0d7a 0xc3c447847f08ee 0xc3c09c809b8bc2) (w 0x2c13a85b5109e 0x13d400480670bb2 0x7477c805109e2 0x210c04d8a3a803b)))) (q (q (q (w 0x2400580671092 0x1632028c01d09ea 0x186c13784071066 0x118c6d187f90b26) (w 0x2b2c3cc8051107e 0x1a7445e865b12aa 0xc3c005888f0d2a 0x19c00e88490012)) (q (w 0x19c019884880a3 0x7600e8051107a 0x19c004897b0bb1 0xce005801d01a2) (w 0x197437f895504fd 0x103436d86b10b3a 0x2c06882750a6e 0x2622028c01d0012))) (q (q (w 0x226c4d08c4b076e 0x1a8c24f84a10476 0x2ee4675877703e2 0x143c2f080d1061e) (w 0x1784028800b0012 0x9a004c01d0066 0x12ac41f400b85c2 0xd0c3ba401d8f72)) (q (w 0x5b4514403393a2 0x19e2db8ac480a3 0x72a052c48b0449 0xa2416982d5064e) (w 0x3092055cc750dca 0x2a6469b40eb9172 0x12bc08341178f22 0x182c4034107882e)))))) (q (q (q (q (q (w 0xc1423885430bea 0x222c10784271dba 0xbdc2f8411b91ce 0x6565728e388273) (w 0x7961a9817b1971 0x1fe20f8c835004d 0x4ec3d641fd800e 0x165c27c82948437)) (q (w 0x239c3b686410b32 0x3d9471c42258ec6 0x9b45f780a9080a 0x1fd42df8a5b0102) (w 0x2a640638b3702a6 0x3e4079805900ca 0x170424984b70f8e 0x200460787ad14be))) (q (q (w 0x29c6128076845b 0x27c0258f128483 0x12e53c80810d42 0x1741f783f11005) (w 0xd247648a430706 0x95e25c861084ab 0x3d7c1a186b51b29 0x38e407c806500ba)) (q (w 0x1eb43fe8807139a 0x20041b6825508f6 0x239c3b6865d029e 0xd6c0f488f10ec6) (w 0x20142e5876b0dae 0x2440281fd0012 0x1974400803a84ab 0xfbc3b188e70eda)))) (q (q (q (w 0x53c12a84cb07e2 0x20142e5876b11e2 0x197411642558012 0x53c47888510eda) (w 0x29a116c5cb0ed6 0x29e402c81531422 0x45c3b686c504aa 0xfb43d6835b0dae)) (q (w 0x23c40a7822d0992 0x53c07c85cb0ed6 0x45e2e5876d0cba 0x91a116c4a91e79) (w 0x1e0c32e88e711e2 0x183c3c587850f12 0xaec1888309159e 0x2af423d814f0bc2))) (q (q (w 0x95623d8c0d092e 0x1e8a13ecd451e5d 0x9a13fc65b0d86 0xfc4482428b953e) (w 0x200402e83788533 0xdd41c2429b88f6 0xfc438f89ad0536 0x2004164834510a2)) (q (w 0xe3423d80090ffe 0x9543ff429b900e 0xa6c40388010012 0x12c471c4255829e) (w 0xaea150c4610537 0x29ec01342cd861e 0xbce18d802685c3 0x9a0c8c191004d))))) (q (q (q (q (w 0xa8c0134185830a 0xa9e15380268547 0x9a17ec877004d 0xa9401342ff90f2) (w 0xb7616e8026854b 0x9a154c2a9004d 0x21ec01342ab8556 0x31614680c48603)) (q (w 0x9a061c0c3004d 0xa7c01340c18182 0x62e0c58026853f 0x9a16dc2db004d) (w 0xa0c01342818502 0xc5618a80268507 0x9a18bc317004d 0x64c013418d831a))) (q (q (w 0x65e0cb80268327 0xb8a174c28d05d1 0xa3417242e3851a 0x666146819885cb) (w 0x9a14ec29d004d 0xc74013431b863e 0xc7e4a88026863b 0x9a194c957004d)) (q (w 0x2a5c013432b94d2 0xdc614689de86bb 0x9a1bac9fd004d 0x234c0134379937a) (w 0xe9e57c80268707 0x9a1dcca7f004d 0x2c3c01343c593ca 0xf96586802687c7)))) (q (q (q (w 0x9a1f3caff004d 0xa1401343e99602 0x10de3ad8026850b 0x9a21ccb8d004d) (w 0x2654013419d833a 0x111653680268877 0x9a224c973004d 0x28b4013445f8f92)) (q (w 0x12fe4e5802688c3 0x9a266cc77004d 0x321c01344d79322 0x13ae318802689b7) (w 0x9a27bc9c7004d 0x24f401344f99812 0x147e49c80268a07 0x9a290cb11004d))) (q (q (w 0x18fc01345239baa 0x14e658a80268a53 0x9a2a0c99b004d 0x392c01345479266) (w 0x157e49080268a97 0x9a2b3ce33004d 0xae40134571996e 0x15de5aa80268573)) (q (w 0x9a2bccb25004d 0x24c4013457d9aae 0x16061468a728aff 0x3d2a17ac28d05e9) (w 0x31a40134583851a 0x2ee05d80268b17 0x9a0e6c28d0399 0x25f4013428d9dae))))))) (q (q (q (q (q (q (w 0x42608480268b3b 0x9a2d8c7f7004d 0x25bc64b402787a6 0x7c53a43d386a6) (w 0x3346f840218042 0x183c235887c8b6b 0x37641c4446b8bc2 0x36438645cd9eee)) (q (w 0x3c6a745cf81be 0xc5415445d1802a 0xfa428445e58506 0xf1e18483c687d3) (w 0xf864a1889b07c1 0x1d143158ec90a91 0x2b3c31d86830742 0x144c0d6827b1226))) (q (q (w 0x323c2b282b70566 0x1dac36b87631136 0x21f43b686ab16a6 0xe862e38761117a) (w 0x2d922f8c1551abd 0x17fe39c82b10b32 0x7c2310c03f0dbd 0x188e14082db0636)) (q (w 0x9022d2c5a5054d 0x239c4ce4625880e 0x5bc0f046279286 0x166c08c86b283c3) (w 0x22541598ba105da 0x86432a865311ce 0x210c6088ca313f2 0xedc2a44119829e)))) (q (q (q (w 0xbb618785fb1896 0xc141878d971091 0x165451285168c63 0x69c4ea463993aa) (w 0x18fe3998e428c77 0x57a0edc33103b5 0x55c270415f847e 0x19260418c308c87)) (q (w 0x11d624b84750989 0x17d461d896117e9 0xa6e257829a8cdf 0x19ce2e58bdd0761) (w 0x23122d8c5b90b61 0x3d5414d467d8c2a 0x1f1c19089d915da 0xa6e31087f9100e))) (q (q (w 0x19fe66782550ff5 0x19f433f8dff0ff1 0x256c4d285c7100a 0x1a4e2038ec48d1f) (w 0x1a3c3c3887d100d 0xc14149831a8d2f 0x1a6e3068df70b2a 0x35bc34d8f69159d)) (q (w 0x1c7c35f814f16b2 0x1a3c3c38bc30a9a 0x20142e3876d0c82 0xcba352c6970cfa) (w 0x153435287fb1bd2 0xcbe34787870d2e 0xca347c0e10f59 0x49a019c89b061e))))) (q (q (q (q (w 0x2c8a34bc07b0186 0x1324618825713b2 0x31440a78791098a 0x22f43e387fb096a) (w 0x171c3b588f10ec2 0x12d63ff8009100a 0x42c0e682490af9 0x13c41df86190f8a)) (q (w 0x199c0a984b4839b 0x114c62887ad0f22 0xe641df81cd0ff6 0xdc3b5835711e2) (w 0x3ccc63785c70062 0x1f1c522854d1e16 0x1ffc004880509e2 0x2bdc40241cd865e))) (q (q (w 0x1ffc0e688070012 0x323c40241cd865e 0x158440382498012 0x201c51a80ba865f) (w 0x2e0c2a1828c8733 0x20141978399146a 0xcbe403847b0012 0x1b5c287842917a1)) (q (w 0x1a4436483430ed6 0x3c2c01b83570752 0x200424b854d0a0a 0x13c400488050b8e) (w 0xe660e6849d065e 0xd0c1cc84b90569 0x239c45e854d0a0a 0x7342e387630ec2)))) (q (q (q (w 0x13c41978561100a 0x114c33342b58012 0x1f1c2828507006e 0x7343d684f10926) (w 0x1fd21ccc009096e 0x9cc109815b0562 0x38e40e385eb020e 0x1aac1cc855b0ab2)) (q (w 0x67c2e387ad0eda 0xad4292852706da 0x16ec27887c7065e 0x84a0e3c009100a) (w 0x16ec278815b13da 0x86e2d5821a82b7 0x16cc23680350f59 0x724125824d0436))) (q (q (w 0x153c71c841702b6 0x73424987c70aa2 0xdb46d381c70ff6 0x16ec27885270a4a) (w 0x19044738a74806b 0x2ec2e1876d0ec6 0x5b401b8d3d1c2a 0xd428285070686)) (q (w 0x16ec2788009100a 0xd0c0b68a74806b 0x37f20adc5050a0e 0x22f4307821b8bbe) (w 0x2440285c70ec2 0xd42b081c70ff6 0xd42b08248838f 0x1e4201ac1c7100e)))))) (q (q (q (q (q (w 0x1b245e841c79596 0x19c66383768493 0x201a033c5b7089a 0x22f4647860f0436) (w 0x333c40285c30ec2 0x86e01a87ff0aca 0x153430482391a41 0x183c40385df0a2e)) (q (w 0x1b1439c88bd191e 0x20142e3876d0ec2 0xad601a87ff0aca 0x1fec15a867d04a9) (w 0x19f433f421b8436 0xcbe7a987d0856b 0x201422981170881 0x124c2d4859f096e))) (q (q (w 0xdb4744860886db 0x153415a81cd100a 0x1fec65581c686db 0x19740e6849306da) (w 0xad440285c30eda 0x2e0c5618426838f 0xdb62e1876311ce 0xdb423f84571b59)) (q (w 0xc2418883c70e96 0x17842e18761117a 0xe662f08d7086ef 0x2fd466b83d917d9) (w 0x260423f8399077f 0x201c1bb898b1d0e 0x1b1444d88bd038e 0x1db43b187610436)))) (q (q (q (w 0x200415a88050b86 0xd43ff81cd09ea 0x2e1411c8516806b 0x86e0a9829a838f) (w 0x1320fec03503f9 0x1aec3b98d5b0f12 0x35643ee86ff13e6 0x178420683610856)) (q (w 0x243ff80d10c42 0x1fe40fe880509ea 0xca026c1cd006a 0x1e4456586551286) (w 0x1fd430d8a0f0706 0x1fec3108493009a 0x29140fe880504aa 0xce0e680350ff2))) (q (q (w 0xd6004839f00cd 0x12a4070808f1e91 0x10e2026c4d109a6 0x1334372819717ca) (w 0x38e43d68285009a 0x201c1b8848b090a 0x1fe40198471091a 0x26ea026c805000e)) (q (w 0x200426680398072 0x106406e844a80cf 0xe437241cd8b7e 0x2f9421c8197039a) (w 0x1fe42548801009a 0x1d8c4738067000e 0xf341b888050b86 0x201c24584851c72))))) (q (q (q (q (w 0xe60198471091a 0x65c37282850f59 0xdbc026cbe50872 0x19c00387f90072) (w 0x20142e1876311ce 0x121471c83cd06e2 0x11c424688070916 0xdc402640398066)) (q (w 0x136402803308e2 0x7361b7868f0885 0x239c0338039009a 0x1fe425485c30ec6) (w 0x38e41e68805000e 0x201c1b8848b090a 0xe60198471091a 0x136254844d0399))) (q (q (w 0xb7422f84d71d81 0x1343fc8d4b0fea 0x122c2428e390f8e 0x11c4246880706e2) (w 0x13600487ff0066 0xb7426d80ab0f59 0x201c1b885b90502 0x240198471091a)) (q (w 0x352c3fa404d809a 0x243ff87f9009a 0x333c01984710072 0x10445a40398072) (w 0x3d04337404193ae 0x226c45e88f1029e 0x1d8c3b0876b11ce 0x26045c185c70446)))) (q (q (q (w 0xcc23884f51002 0x1fec2f98255100a 0x2adc3fc404d8072 0x1304249804d0c42) (w 0x1dac478803308e2 0xe43fd88050b8e 0xe43fd8805022e 0x26ec02087f501c6)) (q (w 0x123c71c83cd1002 0x18843fc8807090e 0x239c3b686ab009a 0xcc23887ad0ec6) (w 0xea055c8050b8e 0x19741e68801097a 0xfc43b188e70eda 0x23408b83ea839b))) (q (q (w 0xfdc3c887ad0962 0x1fe42b080ab07da 0x121c2478e390c42 0x201402688070066) (w 0x1452055c0390ff6 0x18342c885931176 0x1ce43b188e7039a 0x26ea0e6c761117a)) (q (w 0x38e41e6880106ca 0x1d8c4738487091e 0x7f640285c708e2 0xe2428d803d1375) (w 0x1b5c05581cd03fa 0x1d843b588e70e72 0x200440285c70ec6 0xf3401c87fb08e2)))))))) (q (q (q (q (q (q (q (w 0x123c71c8f330ffe 0x1fe44038033090e 0x86a01ec04d0c42 0x2a6c3d687910b02) (w 0x300430a83df0b06 0xcc238803d0b6e 0x18843fc80390ff6 0x298a01ec04d100e)) (q (w 0x1b940cb82a9022e 0x1eb414282a11996 0xc6c31087f908a6 0x1d8c473803d00ce) (w 0x171c3b588f11876 0x11c401c87fb100a 0xcc243848f1c72 0xf7a019c04d100e))) (q (q (w 0xf401980398636 0xea019c04d100e 0x3da201ec4270756 0x1a44124404d829e) (w 0x11ec48388048157 0x1ff41a4880704aa 0x318c30441178066 0x1c820e6c5df0b22)) (q (w 0x7341eb86870e8a 0x2d5c2f9847108f2 0x222c4738427060a 0x164412b8bd083fb) (w 0x1a4476e84fb0d92 0xf5a10dc479171e 0x2574238821b039a 0x239c5ab888b0be6)))) (q (q (q (w 0xf5c12b80aa8437 0xf242c884790157 0x22f44458edd09f6 0x2d5c3b586d70ec2) (w 0x9262e5876311ce 0x2aa10dc2210435 0x390c5c98bbd0b22 0xc6c124821b09fe)) (q (w 0x1b5c5ab81fd18ce 0x1dac473888b117a 0x20042e587630ec2 0xcc3fe83490852) (w 0x21445cc40ab822e 0x53c6238a2303fb 0x200418d860b08e2 0x13b408b86150692))) (q (q (w 0x2ac40280090ffe 0x1cb439c80330ffa 0x86e39a88f112aa 0x243ff84ed1299) (w 0x1fd2124c0330ffa 0x53c0ce88510c8a 0x92418d821b0aaa 0x25544788c3f16ae)) (q (w 0x1cb439a865d0e72 0xd2440084ff0e6e 0xcc3fe84ed022e 0x2ac40280090ffe) (w 0x2d144288392833b 0x1cdc39a865d11e2 0x2e3c23882988437 0x3b742a182210c16))))) (q (q (q (q (w 0x1fd40a78b4d0436 0x140c71c835d079a 0xd24400843b0636 0x1ff408b86150be6) (w 0x201400487ff0066 0x2e3a10dc16d0156 0x1cec61b8b5910a2 0x13b408d814f0e3a)) (q (w 0x18542f980330ffa 0x1092124c0090ffe 0x2554478814f03fa 0x3b7439687350e72) (w 0x86c0bd81790492 0x45c1a48801033a 0x1ffc01987fd09da 0x67605588050012))) (q (q (w 0x222c721811b0435 0x18543ff819d0da2 0x45c05588050012 0x2ae01987fd0692) (w 0x11c42468a3b100d 0x113471c84a91e7a 0x45e05587fb006a 0x1ff41a483b712b9)) (q (w 0x20142e587630066 0x222c64483a9022e 0x20142e5876311ce 0xcc3fe8349022e) (w 0xb0c17341178752 0x15b4254852f0896 0x11842be85a91c72 0xc6c1ad8d550a06)))) (q (q (q (w 0x29dc30c848d0892 0x1d8c4f3852d100e 0x242dd88050b96 0xcc3fe83490f8e) (w 0x46e1d480ab0ff6 0x19c5c9816d0a51 0x15141db88e7100e 0xd242e587530ec6)) (q (w 0x2ac3fd80330ffa 0x379c5724067871a 0x186c01a844d1c72 0x46c3ff8067100a) (w 0xea405587fb022e 0x5542f8819480cf 0x113401a861b0956 0x45e3d680ab0ff6))) (q (q (w 0x1094078840f1be9 0x3c62768c3f0252 0x109407a801f1731 0x2ac4008acb01e2) (w 0x239c3b6865d00ce 0x1b5c27687610e72 0x1d8c4458e430ed6 0x45c40283490b96)) (q (w 0x1092078c0330ffa 0x200407883d31732 0x1ff427680670692 0x239c3b686410066) (w 0x1b5c3b087390ec6 0x45c40285cb0ed6 0x7c1b58a4281e3 0x19a43648c430002)))))) (q (q (q (q (q (w 0x2cac20783930d22 0xf3c52141178b2e 0x7c057411b8716 0x13ec11081170236) (w 0x10a440085971656 0x19c01987fd0692 0x1b5c3b1888b11ce 0x2440285cb0ed6)) (q (w 0x1ff46d180f10ffe 0x172c3b188e70066 0x3c43ff8009100a 0x186418d860a803f) (w 0xcc26787fc80cf 0x2440285cb0ec6 0x2be00f80f10ffe 0x201c30c848d12b1))) (q (q (w 0x172c3b1801f015e 0x3c43ff8009100a 0x1fec01987fd0692 0x17d4213401f8156) (w 0x19c43a08dd08157 0x127c25086eb0726 0x10bc6ac8d430bc2 0x20041b082291926)) (q (w 0x1ffc276840d0c42 0x1fe400388050012 0x7e01987fd003e 0x3372019c4891289) (w 0x117425140af895a 0x2fac5e2880281e3 0xd24112817b12ba 0x45e3b1888b11ce)))) (q (q (q (w 0x4a63ae80091c4d 0x2bca0bdce1f10b1 0xff20cac00b0d3e 0x73430884930e0a) (w 0x1d8c4458349091a 0x11442e48761117a 0x18640ca8ea11836 0x124c34941958636)) (q (w 0x39fc2538c02833b 0x391c0ab86931cea 0x30f456582eb0f32 0x1a8c32a8c3916a6) (w 0x7943eb884312b2 0x40c0bc87b509da 0xfc24682750692 0x306c00486171ef2))) (q (q (w 0x45a0f2c1951d42 0x19041a48929187e 0x1aac232876b0dae 0x1ce413a84ed0eda) (w 0x6542e481178ec2 0x181a0fec1e508aa 0x57c30785df0c32 0x12344eb804110c6)) (q (w 0x22f43558305060e 0x1db43208e570ec2 0x1e3c42182750b92 0x115413a81cf03fa) (w 0x79464d819503ca 0x3abc7bc415f832a 0x7c60d84630012 0x118c00f419582be))))) (q (q (q (q (w 0x1bda0f2c03f02be 0x7f650f83490c7e 0x86e5d6862b0929 0x14c2a381f11071) (w 0x397414087ed12a6 0x30c084422585b6 0x20e2084c2251882 0x89600f807300e2)) (q (w 0x3940e083271a0d 0xf1c3a5836c8383 0x152c00f42298bea 0x9562f18f1e8493) (w 0x187a036c06d165d 0x198c15980c9019a 0x1db435586411cbe 0x226c44242578b8e))) (q (q (w 0x1c40f429991ce 0x95e13a82568537 0x185428385a70c09 0xad618d82a18a9a) (w 0x300475042c39e06 0x73c156873f05c6 0xdb415a819486db 0xad62e080091082)) (q (w 0x2a8a0cac5c10329 0xc6c0ae810b1852 0x5f41b682b507f6 0x18543eb81950cfa) (w 0x42e0048841039e 0x196c5658b170f31 0xae4318888f0d3a 0x42c00f815f0a9a)))) (q (q (q (w 0x123433e410b8c2a 0x35d430a8383083a 0xb8a085c10b103e 0x113c2ea85dd0b72) (w 0x5760e7810b0c2a 0x73c08582c31079 0xa74600415f82ba 0x574237815f07be)) (q (w 0x281a0aec10b107a 0x1854303815f8b3e 0x8f46cc417d8216 0x1bdc3558641117a) (w 0x65613a86fb0de2 0x226406680c9021e 0x123c2438c03079a 0x53c4218307061a))) (q (q (w 0x35d440f80091082 0x42c41e815d003e 0x43e182817d08e2 0x303c399834f0a01) (w 0x12745d88b370dee 0x1ccc280423d819a 0xa7662383530dee 0x150c14e823d0231)) (q (w 0x147c5ad860502da 0x43c00583290b3e 0x53c30a884309da 0x57400f8d75103e) (w 0x42c41e80091082 0x43e182817d08e2 0xc1408783df107d 0x46630a815e821f))))))) (q (q (q (q (q (q (w 0x3d1c2d081ed1415 0xf041de8e410a0a 0x300a0afc54d0c2a 0x31640af8319090e) (w 0x7c08586150232 0x2554778411982ba 0x223c313869d0caa 0x57c005892c82bf)) (q (w 0x123c2438c03079a 0x207c0a786151086 0x20f40ae801f1aea 0x46441f810f0216) (w 0x261c18d411988e2 0x207c087811902fa 0x53c0ae801f1aea 0x388a085c10b107a))) (q (q (w 0x1ed473f8c030802 0x42c30c8c590bd6 0xf1a087c4e7091a 0x11d41c987d1057e) (w 0x1b142f08151142e 0x23c43b088bd0eda 0x7a08cc5c70ed6 0x356c03f415183f6)) (q (w 0x5760c6801e80ff 0x35fa0afc1f7003d 0xcd20bec4b1095e 0x31720c6ceb5074a) (w 0x5060a281410112 0x183c0a2c3d917ed 0x21020f6c59512ce 0x6d402941f78012)))) (q (q (q (w 0xb6c1408e0d05a2 0x8f645e846a83f7 0x171c23b847f0ec2 0x1ef43e180071302) (w 0xad60a787b6853b 0x1c3d242b981c6 0x16e41e242bf8f32 0xf8c30c85788587)) (q (w 0x1ecc1fe80e50b7e 0x15dc1ba831b0656 0x3572171c7c31c12 0xf642b2844b11b6) (w 0x323c6b882eb0926 0xbfc1f1832d15ee 0x280c0728acd0f76 0x1b142f087bd0502))) (q (q (w 0x1d8c44d88e70eda 0x2ac400f42eb8b8e 0x67c2e3876d0cf6 0x30420c84ea8633) (w 0x167418c83010f66 0x33f218cc0070f6a 0xc6406e87b30186 0x3b540a4832d05f6)) (q (w 0xcc418280070f6a 0xb8c2f984b7053a 0x1ec1d3809e85f7 0x94412280dd0f66) (w 0xa7418282fb07c6 0x17cc76a84b70292 0xb8c00387b505d6 0xbee1268b6a813f))))) (q (q (q (q (w 0x11c40b681db1301 0xc0434b82ab003e 0x30c03d82fb00a6 0xb4406e819f0f66) (w 0x19ec175809f05fe 0x1c2e387b50eda 0x3b543d581490502 0x16fc29e409f85c6)) (q (w 0x35b415f409f813e 0x1c340a5802b005e 0x52406f80d9000e 0x124c57b402f8b82) (w 0xba0edc1491636 0xc1402981db123e 0x157c2d2856701b6 0xbe2df809f063e))) (q (q (w 0x1c320edc0070b9d 0x100c74e42e3800e 0x384c09e8015021a 0x167c09d82cb0092) (w 0x118a165c0890b46 0x2c1c26b801f000e 0xafc16582cf1c9a 0x76c17180130296)) (q (w 0x16fc01780c30182 0xbe04f85c10292 0x1ec1d381310239 0x4746188052823b) (w 0xbf403d8e4d05fe 0x3a72098c7d70186 0x151c38682cb8092 0xf8c72680530102)))) (q (q (q (w 0x4c42e782ff05aa 0x101c14080070fae 0x27c2e08149057e 0x94a098c14b005e) (w 0x202c195801f02da 0x14c17e8d8d1ec2 0xbfc1f1819f1c9a 0x12ac14281690b3a)) (q (w 0x27c017813101c6 0x53c3cd402f8502 0x1c941368830813f 0x393417e8081029e) (w 0x38c142816905fe 0xad40a482810b7e 0x4c6017814b013e 0x53c129c0071079))) (q (q (w 0x2ca2017c02f0262 0x204392835d1282 0xc9406180c100a6 0xb0c16a83e31c9a) (w 0x1f6c42985b90516 0xbc0a4814f0502 0x4c60a5809f056a 0x14c0158c7105a1)) (q (w 0xa94153807b1c9a 0x39a42dc80c30772 0x4c40a787db10a6 0xa0415a814b013e) (w 0x2daa098c02f0292 0x1892152c08b00f6 0x22c06f81b50486 0x1ec21b80a085d7)))))) (q (q (q (q (q (w 0x38a408480c307ca 0x167c2dc813b1882 0x22c17582d11d4e 0x472050c281064e) (w 0x313463c411d8186 0x16e45ec85b31dca 0xe5c1ce83410012 0x47462083a3067e)) (q (w 0x37c071828100a6 0x1dc097411d81b2 0xd7408a87eb18f2 0x101c30d80090b72) (w 0x340b287ed15e2 0xa0406f80a1023a 0x1eec6d7801e8143 0x1ed420680d30012))) (q (q (w 0xb842a387b301ca 0x2843e087bd018e 0x34e01781490262 0x101c05380470481) (w 0x524128824517b2 0x90c1268624808f 0x11c22f82d103f6 0x1eac14080d300a6)) (q (w 0x4c405087c10b72 0x1bf2023c02f0292 0xf941bc879d02da 0x1e6400d879f0186) (w 0x38c06f80d90012 0x11c0a58ed50f4a 0x11e0178281018e 0x12fc3cc840d1901)))) (q (q (q (w 0xd743ce81bb02da 0x30402984d70036 0xb541f18e4d0186 0xa2c161879f02d2) (w 0x3b543d280090b72 0x4c401782810296 0x16e455c40a1808e 0x20c74e40d38262)) (q (w 0x393457683db0e12 0x101c3f68089020a 0x30c4041875c822b 0x167c2d181cb0276) (w 0x14e41678e130212 0x42608a840705fe 0x14c17e85471071 0x45408483271c9a))) (q (q (w 0x28406987c10fda 0x5240178131008e 0x11e1c784a2805f 0x3d82050c4151455) (w 0x6400a833d0956 0x17ac2a9800f1dca 0x148c0338e7f0b52 0x32aa033c48d0292)) (q (w 0x6c3eb80d38956 0x5c0068013007e 0x11aa033c14b00ce 0x4264ff821108fe) (w 0x11aa04cc3af0131 0x1844084809908b6 0x239c44d88bd0dae 0x171c3b187610ed6))))) (q (q (q (q (w 0x10a43f687f10bc2 0x3c19e8f608133 0xc14743411d872a 0x30c042812708d6) (w 0x21f41d4848b072e 0x296c040811e810b 0x4041d18c530186 0x12ac14280e3090a)) (q (w 0x14c7268cac825f 0x32b4510413185e6 0x64421c41fb9c9a 0xe74061813103f6) (w 0x12ac042812f023a 0xa14156842906a2 0xdbc71d408581c6 0x1372047c4ab011e))) (q (q (w 0x122c20085570686 0x356c06a811d88d6 0x12ac7b0840b082e 0x239c156842906a2) (w 0xea408e40d58bc2 0x13c09f8101002a 0x704510808f01aa 0xa046478561010a)) (q (w 0xd44255828501c6 0x226c47382ad0852 0x1dc2198696809f 0x4140548bef0112) (w 0x204203826d05e6 0x13a042c4ab14b6 0x171c3b18761117a 0xd4404c80850f4e)))) (q (q (q (w 0x53c03382ad0852 0x7c0a4814b05ba 0x2143d2802f05b6 0xab421483510132) (w 0xb6c00f82dd0292 0x19c0a7814b005e 0x2bb41798696809f 0xb2c41c40858282)) (q (w 0x20c61880530d2e 0x384c1b180850e12 0x216203828105b2 0x2fbc09983630245) (w 0x14c040826d020a 0x23e20383271c9a 0x3b340418c310425 0x2240428709020a))) (q (q (w 0x1a5c41c8c410282 0x1c22042c08f080e 0x10d40458b6b0106 0x3aa04cc40700a6) (w 0x384c0468c411b02 0x101c24583630e12 0x3f4060812081ab 0x26406a8085023b)) (q (w 0x4f2042c7a5011e 0x1a5c17181db0112 0x4347b6408f823a 0x384c00a409985c6) (w 0x20c17180d581be 0x3fc45c8099024e 0x1a5c203808f0202 0x264091408f823a))))))))) (q (q (q (q (q (q (q (q (w 0x3934040826d024e 0x101c34b811d011e 0xcfc16285b2811f 0x354c09c813d0032) (w 0x129c0888083002a 0x22c5b582a5095a 0xbcc0298e4d086a 0x4fa045c4070502)) (q (w 0xcf204cc1430582 0x3f407f80d501d6 0x38ec08280991c9a 0x15842498f29011a) (w 0x1d8445e8c8f10fa 0x121424580db0b8e 0x19c203808b011e 0xbc16e814b010a))) (q (q (w 0xb7415f804f0292 0x19e027814b005e 0x13c0338c490fd9 0x2da027c02f05ba) (w 0xc6c24780830d2e 0x35fc12f8a5a80cf 0x1f6c4e6806702fa 0x21342b18aac80cf)) (q (w 0x215442780670176 0x184c30888870bce 0x1d8c3b088e7117a 0x2bdc42a843d0b96) (w 0x214c0a5809f0292 0x53c01782dd009e 0x35fc2478e4880cf 0x9b411a8bef053e)))) (q (q (q (w 0x296c10385550102 0x1f6c18d843d139a 0x220420280a2810b 0x150c11a841b053e) (w 0x2fbc17985e113fe 0x22e0a4826d0102 0x22400a84050209 0x1a5c09187250202)) (q (w 0x9b45f7808b08e2 0xa1452d82f30102 0x1d8c44d861d0fb6 0x124c04288550b8a) (w 0x5240a5809f00ce 0xbc16e804f10a6 0x13c4298253029e 0x13e0a7802f05ba))) (q (q (w 0x239c3de853f08d5 0x279c0038761117a 0x8a2033c5c50ec6 0x35c4084829d0aca) (w 0x17842f987bd191e 0x1d8c44d876d0d8a 0x1c2e28761117a 0x19c3dc80bb0f76)) (q (w 0xbc16e87c1029e 0x251c2e8402f809e 0x32ac30c84a50952 0xc6c01f87b500cf) (w 0xad476a802f0f86 0x2e6c00f402f809e 0x16e416e8a0a809f 0x1f04017804e810b))))) (q (q (q (q (w 0x84a027c7c3010a 0x152c0c284f313a6 0xf8c2a0831b0656 0x188c3d980dd0832) (w 0x16fc02782db11fa 0x1f0c3d5803f0f6a 0x1864019404f8502 0xcec0b583568067)) (q (w 0x15cc2c2408586b2 0x6c06987aa8117 0x8ac2378725165a 0x1c340428f0f0dce) (w 0x23e376801f0c42 0x266362873910e9 0x101c13785430835 0x164c2cb801b09f6))) (q (q (w 0x18641a48da31596 0x222c473876d0cba 0x3c3c37385c70ec6 0x2ccc76e40a3810a) (w 0x16413781f4816f 0x5945658bb50036 0x171c3b6865d02ce 0x23c0518725029e)) (q (w 0x11e450f40a38dda 0x32459b8195038a 0x261c5a68899060e 0x40c0bc814f0126) (w 0x1c54392834904ea 0x35d466787170652 0x1fb400486150b6e 0x3c3c37386e30146)))) (q (q (q (w 0x3b6c04786ed010a 0xd04475408f8dda 0x31c65140a3810a 0x34e2e5876d0cba) (w 0x1c5c05181170dcd 0x111c2df85bb0e2a 0xcfc19e85cb01a6 0xe5c37683a31dca)) (q (w 0x12dc229808f073a 0xd244ac40a38b82 0x123459886e701a7 0x19043b18619010a) (w 0x28c39285c90eda 0x1d432a40a38dda 0x53c1a480f31942 0x261c4778e3e80eb))) (q (q (w 0x324225862b0926 0x24c2168075018e 0x1c543928275029e 0x8ac00f8d75199e) (w 0x4a419f833d0dc6 0x28c3ae85b70c2a 0xe5c37683a31dca 0x23ac373808f073a)) (q (w 0x1d637680850682 0x1c92051c00b1415 0x18844bf80d588de 0x3b942db80a3003e) (w 0x23c1ce83970746 0x3c7206fc6ed00ea 0x11bc392844d01ce 0x28c00f80df05ba)))))) (q (q (q (q (q (w 0x3b9419f833d0b6e 0xe741cb86ed0746 0x28e03a8621011e 0x41a047c017011d) (w 0x38c2e740df8bde 0x3ce255817c81cf 0x2baa04fc14b013d 0x19ac31040ff8012)) (q (w 0x41e24584668207 0x1882057c157015d 0x1064417410990de 0x4461908bf8821b) (w 0x335a075c00d01d5 0x159456b41178a66 0x49e29a89a0823b 0x71a097c53317e9))) (q (q (w 0xc3c1f041318476 0x4e623d81d28267 0x7a09ec5e11ce5 0x9ac00f414184d2) (w 0x55e0c2801e8287 0x7a0b3c2df003d 0x99400f416b84de 0x1ce039801e82fb)) (q (w 0x7a038c071003d 0xb6c00f41858316 0x6460da801e8317 0x7a0cac1b7003d) (w 0x6fc00f41b58372 0x6e60de801e836f 0x7a0c4c189003d 0x7bc00f418f831e)))) (q (q (q (w 0x6ee0dd801e837b 0x7a005c00b003d 0x7e400f41bf83e6 0x7e0fa801e8383) (w 0x72a0e2c1cf0391 0x73c0cc41c7839e 0x7260e782e68333 0xba203bc1cf00ed)) (q (w 0x2e4421341cb839e 0xea0e7c8e70ea6 0x2a540e7841f069e 0x112c2dd871709da) (w 0x17a45e18be90926 0x2dbc5e386b3018e 0xcdc19a8b59009a 0x3b9419f833d029e))) (q (q (w 0x23c1cb839d0746 0x1b8c03a86ed0dce 0x1db432e86ab0d8a 0x1d8445e876311ce) (w 0x20e42e3876b11e2 0x167c291403b8146 0xcfc19e80c70896 0x1c9403a87b30956)) (q (w 0xe741d18ee50076 0x136376808f072e 0x2f1c0a58cab0035 0x1c943d984ab009a) (w 0xe741d18ee50076 0x20e4376808f072e 0x3d843d9403b8146 0xe741d18ee5067a))))) (q (q (q (q (w 0x1bb4047833f072e 0x22f44c7803b0e2a 0x16fc2d985c70ec2 0xe5c1ce83a31dca) (w 0xd0401d87150502 0x1bb403a808f067e 0x3d8201dc0a31072 0x1362df80e7068e)) (q (w 0x2141a088eb0075 0x36140f1403b8dda 0x1db433d80850682 0x13438a40758b92) (w 0x10a419f833d00ea 0x268a026c5c10f66 0x93c0e28f610926 0x16ec29585250ac2))) (q (q (w 0xcfc19e803b0682 0x1d4026871680eb 0x574284404d8f66 0xd040428a3500eb) (w 0xc3c3c740a38076 0x3cc7b0871504ea 0xd0402680750146 0xcfc19e803b010a)) (q (w 0xb4a026c7b3072e 0x1c540738e4d02ce 0x190414889c304e6 0xc3c2f085f90efe) (w 0x1ecc21480750076 0x141411785430b6e 0x13441c850902da 0x1c52051c0850682)))) (q (q (q (w 0x124c3bf8f61028e 0xcf4371889f0bee 0xec2f0814f067e 0x28c23d806f1326) (w 0x14246bf854302da 0x13441c8ccf0a0a 0xec04283410f66 0x1361ce83a3072e)) (q (w 0x1414284822f0331 0x1422051c22b0dce 0xd04042804d02ca 0x3b74055820e839f) (w 0x2ae44588e70692 0x73c37384d90075 0x76e51a803a83a7 0x20e40ed8ccf0e49))) (q (q (w 0x52c19a41d383a6 0x74c471870c83b7 0x175a0f7c03b061e 0x1c540f9c5b902ce) (w 0x28d4392861b03de 0x74c17141ef8076 0x20e405181ee83a7 0x28e1a0808503a6)) (q (w 0x28c75783830e29 0x74e00487170c36 0xe0c3738e950e29 0x21430d81d300ea) (w 0x2438b80a30682 0x16c4741871483a7 0x10a422787250146 0xcf20e9c83903a6))))))) (q (q (q (q (q (q (w 0x1ecc0718f6102d2 0x99c38e891b0926 0xd0403a86e70692 0x53c01d800b010a) (w 0x28c66787250b6e 0x7be0e9870d1072 0x38c0f78169067d 0x2d641c98b450e2a)) (q (w 0xd3413386550e3a 0x53c16483490f66 0x333c373872508f6 0xec371800b00ea) (w 0x1c5c0518341010a 0x74c38685b70012 0x73c38641699072 0x34e406a41cf83a6))) (q (q (w 0x74c051870d05ba 0x35641c81cf02d2 0x52c00d81610f65 0x1c94226861b0292) (w 0x1c340e7816908de 0x6e051883903a6 0x11340638ee30885 0x1c941a486d306b6)) (q (w 0x28c0e9870d08de 0x1c540d381cf0dce 0x20e4004871701aa 0x1bc00d855d02d2) (w 0x5a406a8715034e 0x6e41c80090e2e 0x172c00d40d5976a 0x5a65c2868882c3)))) (q (q (q (w 0x2ff40ff81cf9196 0x1b9c01d86e30bc2 0x6c042834100ea 0x354037806b0146) (w 0x1d8c44d876d0d8a 0x3560b08761117a 0x3347ba847f1375 0x9ec11f81ec82c3)) (q (w 0x5841d082b3056e 0x21f46478d7107b2 0x1db435586c50bc2 0x22f43b1889b11ce) (w 0xbc38a85c70ec2 0xec00d80a30dc6 0x35606a84b70852 0x1d40b0cc5b0dcd))) (q (q (w 0xec0518341010a 0x74e00d80d50e4a 0x74c237890b0099 0xec051847b0852) (w 0x74e00d80d50e4a 0x59428585431e29 0x74c0c5846f009a 0x10a40518341010a)) (q (w 0x6c06a87250076 0x5942e081c882cb 0x53c12341658036 0x1b8c0b280750dce) (w 0x28c23d8341010a 0x1d8c473876d0cba 0x1c942e3876b11e2 0x21601d801b01aa))))) (q (q (q (q (w 0x6c06a81610e49 0x53c3cb403b8076 0xec0268a8f060a 0x35439285c7010a) (w 0x6a01dc01b0146 0x13601d870d000e 0x5ac042c1591639 0x6e400f40a380f6)) (q (w 0xea0b0c16b02b3 0xae01581bd1da6 0x2a201dc35f016d 0x1f603e814100e6) (w 0x218205bcf110c55 0x84a0b2c8690012 0x6a0dec14302fa 0xd400c8015001e))) (q (q (w 0x186c2e08cc915ca 0x1134116401b889a 0xa6014807683a7 0x5420f6c2790529) (w 0x124c3bd41ef82d6 0x92c0e3412d825a 0xa2406e8ed305a6 0xc140b682a083eb)) (q (w 0x3334149829510aa 0x57427b41f984ea 0x7060dc81c083f7 0x35aa011c0231251) (w 0x36f45ff42298616 0x39a472682fe845b 0x8be3ed818502ae 0x243a0f7c07303dd)))) (q (q (q (w 0x386414b423b8aca 0xda431e8db88483 0x17846d640cf819e 0x34009808e8487) (w 0x390c61f8c7c811f 0x542122c4ed1dba 0x654024821302ae 0x6560da8e548093)) (q (w 0x3c00a801901a9 0x58a06ac4890906 0x6f42828cd10f8a 0x24ac62c82f70b4e) (w 0x23e2a685f3011e 0x2cc4182834318cd 0x14ec10741639256 0x58c09288230a86))) (q (q (w 0x1d8c32088e71116 0x26ea092c5c90eda 0xdc0cc4163835a 0x153405d828c806f) (w 0x91e0ae850c8333 0x132024c049037d 0x3e00c8015001e 0x29e409f401587f6)) (q (w 0x104c0b98c7e8033 0x8d2125c8730b36 0x9360c480810282 0x1672127c1570655) (w 0x3960c581bb01ca 0x93e0c5831d049d 0xe4a128c59918ad 0x19943a3425f874a)))))) (q (q (q (q (q (w 0x39ac1da41818302 0x9a67b9886684cb 0x3a0c0c18105d9 0x43c0f2426b811a) (w 0x9362ad824c84df 0xa462868343084d 0xa0c15142938a86 0x2040a080a8852b)) (q (w 0x38470040a982a6 0x5061b981b700e2 0x6de4658df30fa1 0x9a202fc1a900bd) (w 0x2c7c15441a9999a 0xa0c523429d8186 0x64c2ad8a88853f 0x88c2fb42a18636))) (q (q (w 0x45c2fb42238eca 0x18ac0648ca2854b 0x30e41328ca2857f 0x3382132c14f04ea) (w 0x1ac42242c181c2 0x223c18382648587 0x7a132c14f124a 0x4c02642c582ba)) (q (w 0x3a006c017001a 0x18ac0db4013879a 0x53c52489010192 0x1db432081730cba) (w 0x3d8200bc2750b92 0x24340f6404b8096 0x303c40186651ec6 0x8602e8021093a)))) (q (q (q (w 0x13241f783811b29 0x2ff408c8168836f 0x29e13580a68597 0x841a88e1f04ad) (w 0x222c32084291b86 0x23c4428876311ce 0x1942e5876d0ed6 0x2efc0db4257976a)) (q (w 0x2ed4032805d04ae 0x22f43b188e710a2 0x172c3b588f10ec2 0x54c67a80a6836f) (w 0x29c1ff800e814f 0x6da053c16b19ea 0x22a466841b7829e 0x9ae5ce81b684af))) (q (q (w 0x23408284b10c01 0x340a980e307fe 0xb6e0c68bf285b3 0xe4a16fc49d0976) (w 0x125c1f884bd031a 0x112c6c98c20831b 0x1202171c35b06ca 0x1aac74c81c30082)) (q (w 0x70e13b81d68083 0x1cf407c837f00a9 0x1e2c3c3864f0cba 0x33c448b861307de) (w 0x70c470830d159e 0x225c61c4055829e 0x2af45f98e3f168a 0x75e02a8987093a))))) (q (q (q (q (w 0x9d423c8473029e 0x1ce45d480d685cf 0x304435d859904f2 0x38fc3258335130a) (w 0xd4402a8abd181e 0x4c32742e9829e 0x4e182830d128e 0xbae36286411cd5)) (q (w 0x164176c153014d 0x2b2c07c879505ef 0x10a4174882485f7 0x2e243c0817a85d3) (w 0xf7c30385eb0026 0x53c4c281c3060a 0x3430a84ef046e 0x59c11b82e904ea))) (q (q (w 0x16dc30a8a0b09de 0x2cfa009c00d0012 0x1a0455e83ef1ec6 0xc340a78e3f0c9e) (w 0x19641b58c9e82f7 0x364c5a286c91ec6 0x11cc5f98691149e 0x12740c342e988f2)) (q (w 0x11cc173817b05d2 0x70c13a898508f2 0x53c44c80cd0192 0x61e1a981d482f7) (w 0x4c434842902f5 0x5ee238847308f2 0x20aa0eac9cd0f81 0x11cc23c801302f6)))) (q (q (q (w 0xbdc3d2417b88e2 0x3902173cacb01f2 0xa5c42e834302da 0x1af44a1820f13a2) (w 0x98c5bd42e9866a 0x2cfc264806b0e4e 0x81455e83ef0d16 0xba41868e3f0c9e)) (q (w 0xe2217bc8690386 0x250c4738a850042 0x110c32a865906b6 0x12e43e080e305ce) (w 0x8643484790926 0x22f411a896719f5 0x194c0a180871286 0x38c1738cb50caa))) (q (q (w 0x340dc80e90eba 0x3a43ae85530f82 0x8402a88650372 0xbdc174823713b2) (w 0x11e4009886902f6 0x754006847108e6 0x11c423984790026 0x11e400984b708a6)) (q (w 0x33c2009c47108e6 0x8624e83ef0ac6 0x1d0c3c58bdf186d 0x195c76740558e4e) (w 0x304413c86bf01ae 0x4a043c985066a 0x221c6d14013829e 0x21a0bdc8e7117a)))))))) (q (q (q (q (q (w 0x21e1a880210ca2 0x756009847b10e1 0x15440c481830a19 0x26439641838286) (w 0xb4a04ccedd0e6e 0x347268213050e 0x60c04c885e846b 0x2e3c3278237046a)) (q (w 0x840e18305061a 0x20b40b380e3010e 0x219c43685b70852 0x75a043c14f0012) (w 0x11e43e1808704ea 0x219c436814f08e6 0x4c0ea847b0012 0x13c42a6815a8027))) (q (q (w 0x21744a188e7010f 0x53c33c822b0caa 0x4c432847b10e2 0x2b3c16f869a8133) (w 0x1b0c2a684311bf2 0x196c42e8943117a 0x19e411586550ca6 0x11cc0a7886908e2)) (q (w 0x11ec438809908f2 0xdc28240998026 0x153462c85a719a2 0x81c1158857006f) (w 0x11c4433861509de 0x264004847b0026 0x23cc10d415b801a 0x1b0c02a82da8307)))) (q (q (q (w 0x19e40a7865b0cba 0x185401b4055829e 0xdc42c8054806f 0x11c430a84ef040e) (w 0x21b402a41c3801a 0x2640ad822b0386 0x1472009c01308f6 0x29c45654037806e)) (q (w 0x39d4182879b111e 0x3dfc5654055928e 0xffc2a6879b1096 0x3c2b78a650b0e) (w 0x20843db89cd00aa 0xdc505817d02ce 0x185427782070b6e 0x11345334055801a))) (q (q (w 0x93202ac0550133 0x63c00f415b8642 0x4c2388054803f 0x9b406282f482fb) (w 0x30c41e583c306aa 0x3c2a784050106 0x3bf2062c2d902a6 0x3120c7cacb114a)) (q (w 0x2407180ff1e6e 0x63c3cd87b70b6e 0x8ac425809b1042 0x1764427830f08e2) (w 0x70e39f809a81ff 0x20c2a78c310115 0x3afa045c153080a 0x296c103826d0aa2))))) (q (q (q (q (w 0x3416c808b01e6 0x2400881f483ab 0x647b040118b6e 0x31420b84af0202) (w 0x38c0ea85d30022 0x1e6c3db800902a6 0x11c40e1818f1042 0x213442785d9061e)) (q (w 0x3fc115884b0012 0x20c6f782d28023 0x3c0868289080a 0x38c2db8009018a) (w 0x296a00cc2d902a6 0x54c20b84af0096 0x155c11a404b801a 0x20c0398c3106b2))) (q (q (w 0x3c0538019080a 0x5ac0a982d90096 0x38c0b385b70012 0x12e1a581808033) (w 0x2744062c6c31cd6 0x196c4a1889b0156 0x1ac5658e630caa 0xc3c00c879b013e)) (q (w 0x17642f08009109a 0x333411e86948033 0x10a400c88210157 0x11c43db85d9109e) (w 0x442ec847f08ee 0x15a008c01302fa 0x137c27484930292 0x186c01a800f0802)))) (q (q (q (w 0x1764008844d03a6 0x46009847102fa 0x212c30185a7119d 0x185401b822b0aaa) (w 0x17c4738800e8033 0xde30c84ab02aa 0x217462c85eb0f82 0x32aa07fc6190456)) (q (w 0x3df456587a51dbe 0x3fc047885d0692 0x214c23880ff8c32 0x1da0bec0110026) (w 0x224022c085008a 0x41413680810aa2 0x1e94415840714b6 0x8ac0c7885d0136))) (q (q (w 0x4c42984ab02aa 0x5f4438830f10d2 0x443e0800d0022 0x606038804c820b) (w 0x296c08680a900fa 0x2aa086c00d05b2 0x432055c47f08ee 0x4360aa84ab080e)) (q (w 0x226c4e8820f0189 0x398c32a865b1286 0x1e946c5814b1596 0x2ac41540c5861e) (w 0x3144348429021a 0x1784082801310a6 0x2ae008817d10e2 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(3,991319),(4,2040039),(5,136901613223976),(6,163),(7,14631420108),(8,1121514512769065013),(9,968339897092644917),(10,123709689569484),(11,4464589500728218132521),(12,76473745578101271909802025),(13,1121520017173307552),(14,1026944425064693846),(15,8449401510561984847912),(16,56631359037472),(17,1387146622072692741),(18,117654522871849),(19,127008962355252),(20,81922811281449),(21,64986515060305552884154408),(23,12281348129),(24,1613965),(25,139103322087612),(26,136904298946775),(27,9335065932174102028447),(28,139104932896820),(29,881516070577031669126172557316),(30,102769025321356900671537184),(31,2072663),(32,130870130930754353902010372),(33,18790932487),(34,4787215711008358310656751466233897),(35,12913153249393488019533),(36,460569311695856328558663598120),(37,7707625171273383264007126308421669),(38,9798992004),(39,100615918157876),(40,8449626668002425143333),(41,103915527094324),(42,9335174018564956618805),(43,68725785403424),(45,1261055727171272711),(47,1333122117772058631),(49,153934379532293),(51,9335065929423309226129),(52,68725987008565),(54,22542538768401),(56,79723788034088),(57,79723788017704),(58,1031448572635545640),(59,75325540171817),(62,7674624745369370665000),(63,567654128889528430427140149752503820730412),(66,1013406682913538184),(67,12545173217911450148917),(69,77379738989047751699062929),(71,9445872502354197839912),(73,454892702778261509),(75,25636347995),(76,139104932864215),(77,4612163454969712140341),(78,100063880339510),(79,15033565217),(80,14648255077280829718532),(81,1013389639879270440),(82,1153045214162165905),(83,8043501079498650091560),(84,7674624744819614875688),(85,8486470635245506633781),(86,155037179535383),(87,9445746396615620681873),(88,102762089255492298718887940),(89,9335043405928150999180),(90,762603102947862041928107343876),(91,1824144772235837444),(92,402940847483183102285829031993510476185604),(93,127008962437172),(95,32038563591343554183880708),(96,10000425012),(97,10000310324),(98,74958714041417268866752552),(103,463918595878232071),(105,15385737618081358585909),(106,1139534415615680718),(109,16913186940),(111,990912328974688415),(114,968374534258720808),(115,824246153117728854),(116,127008023109798),(117,7674683292164526555269),(118,1787984581094711300),(119,56630687752230),(120,12913274847133786882126),(121,1004420928095117408),(123,138555177050236),(125,1139540462862303411),(127,76473708689116732104572981),(129,6510272544),(130,968339896823881769),(131,1013431976446238865),(132,229256362385485),(133,139104932773974),(135,1139536614907363414),(136,1139507474359156881),(137,547235391754325861582219911303),(138,41210631867110462402804975848762957944),(139,4021840609816753848364),(140,4612231012262926204945),(141,1477236208416882696),(142,549495786166476847),(146,77380587498729545914564661),(147,4095636601008770613294),(148,981897982155620454),(149,8458606641732303652990068623851598),(150,113949228460449190667165734),(151,4021840617514677665836),(152,1720571877149515823),(153,229256563884085),(154,33551012259561783586832428),(155,544992183452082217),(156,4612163451120616325136),(157,1126023616599310495),(158,1720550987905073199),(160,8523364123394603802664),(161,11879686184),(162,4095636603756207259692),(163,130870832136713835574009888),(168,828759099466383400),(171,95118829191208),(172,8523220017553651859496),(173,1139536611417137192),(174,125905154768936),(175,828753601908244520),(176,8523220010955307024424),(177,102762605840908450663948327),(178,8053940326),(179,136901614297128),(180,945823066162499755558559875088),(181,11879456808),(185,1387137825644027909),(189,229275891179614),(190,1139528911278546997),(191,10773348927599370633253),(192,657605269384101928),(193,792366253860964856926950391826),(194,90718635196456),(195,55528894382085),(196,125905692565544),(197,101717106917416),(198,792313665255959400408278278185),(199,4026867729),(200,100617059360808),(201,125905692565556),(202,1108012517094187048),(203,125905155432500),(204,9335124485017309995060),(205,47833453879334),(206,9445746396612399341663),(210,262460819782225059435908317188),(212,11364230301021282689077),(215,8523224525002106986646),(216,4464589503479815790632),(217,93702081674226838412795926),(218,127005338427432),(219,968340446848131112),(220,127005875298344),(221,100616522227752),(222,102266460979240),(223,828759099600830504),(224,8523224525002375233576),(226,819750800901324841),(227,1035923583015108649),(228,136351858475049),(229,136351857418281),(230,107603732989098573951705156),(231,7748182562538440749054054665289744),(232,563006032205750313),(237,21475328017),(240,10920963413135516311560),(241,1333122118241820708),(242,1139536065151549495),(243,180326417145897),(244,180326148710470),(245,7261870235288784176542525006733350),(246,169328347742227),(247,828752501121523752),(248,846777896961876020),(249,140754199961640),(251,136903559790678),(252,93096475620322620222136373),(253,8449437548705657290792),(254,56631627579428),(255,1711436586065633325),(257,18790817814),(258,1769972931565568044),(260,77682302390743850795761800),(261,1697913689065578537),(262,128461577598983638876569647),(263,229254952878133),(264,208915598770267),(265,102266259734690),(267,1711436586065436741),(273,14020088513051010760749),(274,9150242665829321605160),(275,105016045478050),(276,169333179768885),(277,6778429481),(278,122112945239815046927032358),(279,4990027415253250728439454489804840),(281,1067474069577007252),(282,74355727132373220223869078),(285,210015110357039),(286,124826203038663232776224844),(288,270245117116465160),(289,115457027923135758315503660),(290,7261984150551761667385009428332612),(291,1062975419294580776),(292,1031427681042202664),(293,56830744064437499917863764471274971177),(295,1139511322648936488),(296,93098061459279884950241284),(297,123159664599136),(298,208915598630972),(299,9335115476717939425444),(303,32039854985043497319833646),(306,53175408141029460405740483468774006837),(307,229256563793988),(308,126458937704550),(309,118205620953141),(311,1139534415144861751),(312,544973491284549637),(318,846783027205854546688752582665),(319,154489773105205),(320,12282388532),(321,12550823988),(322,118208171499572),(325,1121500773102043188),(326,71939794170730649237241908),(327,53332152868917),(328,1531353631047319644),(329,1531349778394095708),(330,846779546632224820),(332,1878069771338743876),(333,117659958976566),(334,8117414167029421744180),(335,9076816018191838306356),(336,9335083922380335226932),(337,846777896962129972),(338,7707625171273383367602563061235756),(339,828760198978109492),(340,846774597487591476),(341,846777896022474804),(346,15033679905),(348,1008924526313136161),(349,68725651243040),(350,49183971407716159712440243665362034706),(351,14943123760930405531652),(352,74357129229057803783757959),(353,1807988108998335414281),(354,8449401510561984184360),(355,4501501001627026997318),(356,563005485268705312),(357,4259877915120670008991040947788528802783887392),(358,68725651185696),(359,855785096552431766),(363,436899746758787094),(364,968387731620356241),(366,136901614297140),(368,1121499673590276148),(369,3791461558489694110019372769463258873753821202),(370,136351858475061),(371,84633957939956740161601568),(373,238047824551968),(374,981872139673075752),(376,15495814494059871223834),(377,12684992564),(380,841837009557000625773829537836),(381,84632850973182726573981728),(382,101166680678452),(383,9076653869361651695668),(385,66525151658025),(394,12685107252),(395,139100906020916),(397,16980090932),(401,4612163447821343055913),(407,175929980985376),(422,3800466178930859606048),(424,7181353014),(427,13691822212),(428,15302434948),(430,1121499673590530100),(433,1117016417478754424),(442,1139511873076502580),(444,1121496923536261172),(446,124826092322162294569361431),(449,140754199961652),(456,1567320846489067599),(457,1837526928123871308),(461,180325276221481),(470,1010273924621897149057988132908),(472,180326417072145),(473,544996034964021289),(477,77380587354569824060833800),(479,7748150371563726311341640764473388),(481,1035940627458949294),(482,9076626847211917049908),(483,1842040974185308206),(493,855785096552194183),(494,126458199482470),(495,139104932896956),(499,1022420481855488052),(500,8449491592452016078900),(505,1842126185061228576),(516,1878034033922203674),(536,20670013493),(541,139104932700212),(542,139103255052384),(543,32040076422541273759072332),(545,999917878962077846),(546,77380587498732847335899188),(556,208915598770235),(561,125358687567913),(564,1135032458744864809),(565,115457027936649856672251980),(567,1026874047126208553),(584,4612235513110284541984),(588,193522435891280),(601,109409527963689),(611,1040455773166428295),(618,563001633622269984),(619,1031425482019938356),(621,1031425481684066356),(625,22079569988),(636,139103590686772),(638,107602810147447198309589033),(641,140754468692020),(655,1112492474402897972),(656,626473526762809309505466318900),(662,229254953050189),(664,224855966539780),(671,186925366157403),(675,103366442246196),(676,1639370194458083372),(683,990906280989720749),(686,247718872373968904),(687,1112492474402766900),(692,1648378493358686254),(696,1112515014391267380),(699,139100570148916),(701,8707854109071898083461),(703,1153058408301518900),(709,125909249400884),(730,153935319212039),(742,1720555385951739912),(748,138555176222816),(754,102815344263220),(760,1153045214564819103),(766,37783433323425291303231529),(767,124833028320445410427871270),(784,1015895),(787,229254348898357),(788,15827612679809471152133),(790,3318039),(791,224851335888900),(793,1878069770264739893),(794,3481897),(795,549492487162134560),(796,60480052191270),(797,549499634591391785),(800,3547445),(801,68010268698602297355395217),(802,84628718488134521171927072),(803,3318029),(804,7674768868804790575249),(806,3173083187703512612868),(807,32039854985043497118449708),(811,3449113),(813,3514649),(814,3547417),(815,3186971),(816,3350811),(818,3252517),(822,3252519),(825,66526963597329),(827,32040113316021720032788484),(828,18790817824),(829,3547433),(832,1783483730447679532),(833,1819512527466643500),(834,1842030525603495980),(840,1769972933713313868),(841,9445746397716004724881),(844,68725651243061),(848,7674638263316085088398),(853,3547447),(854,1824016129241759820),(857,37480611392548597437677612),(866,3547457),(869,3285319),(870,3318097),(873,3800484181234002763814),(875,3514697),(878,3318109),(880,3318111),(885,563017030409273421),(889,1121531562179608760),(890,1711498158918287452),(892,1531349229846102070),(900,9150598493085333971064),(901,37480611550193828399530060),(920,209464213692517),(921,3481957),(924,3383655),(926,3449191),(940,762603102947862041928107630598),(942,1117012568181407864),(955,68725785681975),(957,207264250519590),(967,66524480446514),(991,188023401308247),(1006,1860034479557894166),(1009,23018520584),(1010,127001042673703),(1035,37782842978067640652111918),(1051,3911083585281550499844),(1064,193520556679200),(1077,180326282944580),(1081,1540287703718486098),(1086,25636610142),(1092,50582098542600),(1093,3416421),(1095,169328817659957),(1096,3383639),(1098,3383607),(1099,2547993),(1101,3416445),(1102,4612122918174616682528),(1111,4612235513113438994492),(1114,170427993726998),(1116,102266460979345),(1118,3383679),(1119,3137917),(1124,1396182408629723183),(1125,8120565792),(1126,544988887534764064),(1132,1724931989905735712),(1133,37782842991578438326140972),(1134,67076518019104),(1137,47832782790709),(1139,3416405),(1142,4612122917624860950560),(1144,3514721),(1147,210015110414430),(1148,3449173),(1152,1261038134985228295),(1154,436899746759082016),(1159,25636610158),(1160,66526762164262),(1164,67077591662624),(1166,53329535508518),(1169,544991083940454441),(1172,169328482099236),(1175,1837528577726980174),(1185,3416373),(1187,140754468577468),(1189,56631627538454),(1194,3514709),(1198,27985150020),(1199,3911137633424411607046),(1200,25636380763),(1205,9076626847212990808115),(1206,50583373799465),(1217,27917778976),(1219,32989040255008),(1220,208915598639164),(1221,68727597793340),(1222,4612100382582146220070),(1231,563016480989167676),(1234,3449175),(1236,549490837424848966),(1238,3449161),(1239,436900845464985608),(1242,18790662161),(1243,549490835277103142),(1245,1531282153596895238),(1247,1724939137335443543),(1254,139102919516319),(1256,229252738285621),(1258,549499634591391782),(1259,170427993727014),(1260,139100905914530),(1267,229256563826765),(1271,196819762864198),(1272,3121495),(1273,3514711),(1279,208915598770268),(1280,22817824836),(1284,68725986746421),(1285,139104933036216),(1286,9445868003702574022860),(1287,1153045214564941969),(1289,27716984926),(1292,180325276237865),(1293,68726725247027),(1295,22817841244),(1296,549700692219197857197966221462),(1297,186923755470930),(1300,8449626689443103457372),(1301,218254266122244),(1306,8389402677),(1307,125909249327253),(1309,8389361717),(1311,1139547059999326328),(1312,15302434981),(1313,180326685523976),(1325,67103315912816914985115793),(1326,1333121018595975206),(1328,125356539945014),(1329,999917878962077875),(1331,139104932790487),(1340,15436669071),(1346,3481929),(1348,8707709976289488437393),(1350,56630687858729),(1353,227055459819558),(1358,436899746758787080),(1362,1108012517093875847),(1365,216195324652552200),(1368,162730942472230),(1370,7674633752569565028488),(1371,9150593988936689303702),(1374,1824016129711661132),(1376,187472101801992),(1381,2293777),(1383,4095641104608263618604),(1384,8523395679381877997718),(1389,1153058406153371702),(1390,2924825),(1393,77379554463065167451390111),(1394,9445746394417134690464),(1398,67102135271651103913197713),(1403,8389599326),(1409,1040457422433992870),(1412,2751643665),(1417,13209409044479287631951),(1425,1139540462862303355),(1427,71939277558301698171330705),(1429,195719848542244),(1430,335889),(1434,1333157302144147492),(1440,21475631152),(1442,224868918812704),(1443,9335115471767049961634),(1445,13208332681418425835527),(1446,6510305312),(1448,995351048825208840),(1449,20804198419),(1452,193520556793888),(1453,53332622934048),(1456,4026793992),(1459,1135007168165814326),(1460,162730942472228),(1463,1720545485649223727),(1464,180326685605929),(1466,3137817),(1470,8120967216),(1471,208915598762076),(1472,208915598639163),(1474,210014908588079),(1476,3129451),(1481,229254953140260),(1482,32040076400018327283007504),(1483,1639378441399271473),(1485,8120508448),(1486,8120967209),(1489,18791604256),(1490,1711554783766782029),(1492,1612345298024325127),(1494,153934379614213),(1497,1612345298024915023),(1498,8120434696),(1499,66522601144328),(1501,1603340847884836932),(1503,25636462686),(1505,25636356155),(1507,8120434710),(1508,1612345298225651719),(1509,14094897806459651350560),(1510,15053020599039849799758),(1512,99143944944950097314693188),(1521,7932955736241568268447),(1524,210014908981327),(1526,25636487227),(1529,1837526928593756238),(1531,4095636594410358423596),(1534,175930249535520),(1535,1819512527466668073),(1536,139104932896952),(1541,3221561376),(1542,563003286044246048),(1543,1783483733065326668),(1545,436900847075794976),(1547,186923151482948),(1549,139104865665144),(1550,31133566403654604560826376),(1556,1153060608197230779),(1560,7674633752569565028492),(1565,193520556802127),(1566,51509735027116656698627264127892078596),(1567,13209345994085242626116),(1568,9150409306713055330424),(1570,1603336999258103813),(1578,945823670625571699057339252780),(1579,93098061459254595981475844),(1581,68727597736033),(1589,9150648017835143397476),(1590,129757876101284),(1591,129757876101316),(1607,8389599342),(1610,25637544061),(1612,1720441585491435542),(1621,139103322226833),(1623,207266331279413),(1625,3579082718850914066440),(1626,69822218365786218780942486),(1628,3726683693039764258852),(1631,237502900961340),(1639,16711950551),(1640,139103590695076),(1641,139103724937437),(1642,1153045214363517087),(1649,1153060607593439420),(1650,1130525566757953671),(1657,67102098400679855119319182),(1660,170435509936178),(1663,22885122158),(1664,871547268379142867151990652960),(1670,135805055565988),(1671,1139548160517439581),(1674,13691822217),(1676,9224480048822248685746),(1686,180325276221445),(1689,56630687637526),(1692,136904298913976),(1696,68725987065888),(1698,188023401275411),(1700,5838921781),(1702,1396149423549374502),(1704,11363649245956354228265),(1708,1540287703248683030),(1709,1878069772278186061),(1712,1711436586065559597),(1716,32040039493016630860300332),(1720,1711543788650840109),(1721,123709890871443),(1726,8389402711),(1733,136349106503689),(1736,1648378493358686257),(1737,3911115110478472429574),(1744,108202661326193491427246103),(1745,22817841234),(1746,10920927384338698674184),(1747,1108016365720846471),(1749,1139535514053419196),(1755,13691822229),(1760,1720442134777831503),(1764,1333121018059104264),(1769,186923352809540),(1771,13135613059886421262413),(1772,210015110160455),(1773,14094852772111974023247),(1775,22817841239),(1795,1139536064882180192),(1800,1157564204669730870),(1803,1639370194458083389),(1805,7010591510957521100935),(1806,229254953140306),(1810,1135026966690889852),(1818,125907236135076),(1823,1819512527668027438),(1830,860288145685758111),(1831,886453927976558133305177079814),(1832,186923218518093),(1834,1108012517094187174),(1843,37480611550193828399554638),(1844,8264965591174996852832),(1861,8781650092566124806215),(1862,100066162040855),(1863,1026944424730042468),(1871,3468379732013882802198),(1878,1008921229388414992),(1879,56630687752233),(1882,175925014896672),(1884,1477237308465381417),(1889,1139534415548506271),(1897,968375087236694163),(1898,10604380193),(1902,195720318345317),(1909,194069976580101),(1911,37782843000590586591289390),(1917,139102583701558),(1918,175925887311889),(1919,210022761750653),(1925,139103724937380),(1928,22817767443),(1931,59489849137681396957854288591679340626),(1932,886467831398346051622787612767),(1936,562980193548107798),(1938,37782843005098585406226510),(1939,55531176124457),(1944,1585335794821341216),(1945,127008962699471),(1947,9076784491345179041942),(1951,169328347848749),(1960,9298267022916855414939),(1963,6936818032816711434380),(1966,3547153),(1969,26642366473),(1976,1112515566226948150),(1978,102762605809384903076855884),(1980,139103657705574),(1985,9298172444576438665340)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2676384 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe1430983d10271 0xc3c4e886d10f0a 0xd0c1a48c6a821b 0x8c42c48561021a) (w 0x1341ad80fd0246 0x204568802b00b2 0x296c0dc80a900fa 0x254255886901c6)) (q (w 0x2ac0a0816b080e 0x4c4298155018a 0x5f443885e108e2 0x1f600681050022) (w 0x26c107878508d5 0x4c214807d1056 0x11fc23b830f10d2 0x1f04008817d10e2))) (q (q (w 0x64416740118022 0x11ec4334013846a 0xfbc46c8dc080fb 0x4fc53c844a812b) (w 0x105c09d81010b3e 0x2ae1a58d2c8137 0x2a72062c1bb05a9 0x3f63d28d8b07ee)) (q (w 0x2c2082c3f1181d 0x2c638e8eeb11ce 0x30ec11c83f104bd 0x258419a83370996) (w 0x22f4361872713ae 0x194c32d865d112a 0x2734173410d829e 0x21a4008810d0f82)))) (q (q (q (w 0x214c51a8871029e 0x22241a180b28247 0x28fc3ae80590106 0x3cdc0a982d9014e) (w 0x3f443887c101c6 0x53c0088453146a 0x48c41585bf10a6 0x132c1f7818c814f)) (q (w 0x196c32e86c30e4e 0x1bc07ecc1301f2 0xb6479b800e8247 0x21a409141398b7e) (w 0x29c4298011029e 0xd2c27180aa814f 0x48e00682128157 0x14a0bec00d13b1))) (q (q (w 0x345a34053801a 0x70e0068520831b 0x28820e9c00d1c99 0x3465a41d5801a) (w 0x7d60068aec83af 0x89a109c00d14b5 0x3445c421b801a 0x6f600681bc844f)) (q (w 0x84a006c00d0091 0x28ec43840498956 0x123430c808e8463 0x29c24680fe846b) (w 0x2eea053c0110462 0x1ccc38e83f11a02 0x1bdc4738905069a 0x7f450f834902f2))))) (q (q (q (q (w 0x275c010816281ff 0x3e402e80b082c7 0x1aac32e88e702c6 0xb5c26587270e3a) (w 0x10c461e40b1829e 0x9d4355864116a6 0x68c09881de82c7 0x10441b286768347)) (q (w 0x1c9c2118a190986 0x196432e88e7150a 0x222407c83450caa 0x2d2a055c0ab00de) (w 0x1ce421189bb0b2e 0x195432983ef11ce 0x222407c80ab06f6 0x2b0421340ab80de))) (q (q (w 0x7f651d85d883bf 0x3452118ca0910cd 0x6240a8850d0786 0x62610381430aa2) (w 0x26ea103c22b10ad 0xc141ef42398df6 0x24166898710ce 0x109c1c084ca849b)) (q (w 0x195438e895501f2 0x53c44786270d3a 0x845a28bcc84bf 0x2c608680b1169a) (w 0xc3c086c14f10da 0x93412f830507be 0x282c433424d829e 0x244128167146a)))) (q (q (q (w 0x273432a82fa84bf 0x59c18287b10c4e 0x53c2db8a0b07be 0x4a143c429049a) (w 0x6243e181d301c6 0x16dc004882d02ce 0x10a41268287059a 0x158c3074013829e)) (q (w 0x10c21189bb0b26 0x1a7445e865b12aa 0x213442781f90d2a 0x7f2021c009199e) (w 0x10c41081671416 0x4e66785b70026 0x10e037814f01f9 0x10a412683510026))) (q (q (w 0x6261a8804281fb 0x15bc5658ead0b09 0x121c313800f0caa 0x64182817d091e) (w 0x333c30a83df0a9a 0x4e00980fd03fa 0x2414076810516b5 0x53c42b83490126)) (q (w 0x53c21480b104ea 0x218407f88588033 0x208c07f825e8127 0x53c00480930032) (w 0x16dc50581670be6 0x43411840198026 0x217a058c14f059a 0x2c412f8a3501fe)))))) (q (q (q (q (q (w 0x10a400c814f0012 0x58a00cc0130b6e 0x1aac39c820d02f2 0x1bc437b81871972) (w 0x13b41a482750df6 0x21344278821143e 0x282c22681671096 0x4c2db800914ce)) (q (w 0x6600c81fd0032 0x2400880930085 0x4c2f9814f014e 0x10e05380110032) (w 0x10a402180b10311 0x4405380190012 0x8ac70380548087 0x10c0fe80190026))) (q (q (w 0x219a008c011014e 0x18844234013946a 0x190a021c0110033 0x1cc02640558e12) (w 0x19413f80f88127 0x11f41c98e9f0a62 0x178424d889d012a 0x362a053c30f029e)) (q (w 0xbb2058c05905da 0x23b405340ed844a 0xfc0348870814f 0x1a64298011108e) (w 0x20ac07ec0d11e41 0x3fe0218011108e 0xce4497821d0d09 0x26242fc8bfd027a)))) (q (q (q (w 0x196c44d88bd0d86 0x128407c86550ca6 0x4442388690bc2 0x752082c043061e) (w 0x4360548ab51882 0x1646c580a3080e 0x55424980ff020a 0xc3c47140ff80d2)) (q (w 0x88409e868482c7 0x22f43618229125e 0x196c4a186330266 0x3d412086550ca6) (w 0x11442704179861e 0x1a84112808d1ae6 0x31c0bec1f50152 0x12840b1882b02f2))) (q (q (w 0x10c008884710d2 0x1a420381550926 0x3fc0a587a502d6 0x20ac051810c830f) (w 0x101c0c3816300b2 0x55407f814b0f4a 0x10c0348011108e 0x74207fc7c10926)) (q (w 0x15ec3ae410d9d5e 0x8cc08f802d0202 0x2141b1802900ee 0x9b43508081011a) (w 0x31c0fa81150053 0x101c086882b02f2 0x554082814b0f4a 0x4442388690942))))) (q (q (q (q (w 0x1bc249804300d2 0x1de3e080ff0396 0x28a042c04300ae 0x36606c8c41044a) (w 0x12a07fc15502f9 0x274410782970442 0xc3c4a1889b0266 0x41609388f68097)) (q (w 0x1e1409e88731bb6 0x12c086c6bd0dfe 0xea451d840d08ee 0x5ac06c80ff0e12) (w 0x2140a587a5080e 0x211c2f087771056 0x1dc021830f0022 0x194a042c7c100d2))) (q (q (w 0x55401440ff9426 0x19240e34029880e 0x7d40d782cf0e12 0x55408a802903a6) (w 0x3fc07a4029880e 0x52c3d28029018e 0x1ddc3e0882b00ae 0x10c0348011108e)) (q (w 0xa604281cb00ee 0x2a406c84a703e9 0x1ddc3e0882b05da 0x1dc0218011108e) (w 0x362c203806f00b2 0x75a014c0690052 0x6ec16740438372 0x1a6085884880af)))) (q (q (q (w 0x213203bca351079 0x58c41240138026 0x25624e8094810b 0x5ac5078eff0b19) (w 0x1e145658799080e 0x28ec02584710caa 0x1a403b861b0bc2 0x3a06cc0290022)) (q (w 0x1ed405784a70116 0x63c2388799141e 0x186c18780091476 0x364231806900ee) (w 0x60203bc0290022 0xbb43d340d980e6 0x208207fc05900d6 0x188451a811582c6))) (q (q (w 0x376c13e411f80ee 0x195437f878501f2 0x11fc2f0840d0096 0x49e3108a3b08ee) (w 0x52c24986930f29 0x1ec40258127021a 0x11dc6a48825104e 0x178451d847108fe)) (q (w 0xc3c20680290012 0x7cc08f80770c42 0xa3c2ec410d8052 0x24042411f905a) (w 0x1dc0868615023e 0xd8405340858052 0x3f44138821014f 0x43430a861b023e))))))) (q (q (q (q (q (q (w 0x216042802900ee 0x47c042814f0229 0x1dc086861b0c2a 0x4437940858052) (w 0x59c2dc810d0c36 0x1882042c029010a 0x26fc5df40a7814e 0x29c07ec5350a6e)) (q (w 0x1d62053c14f0936 0x4cc3c481e1027a 0x27cc362867b0c82 0x43618787070dfe) (w 0x440538f790025 0x12dc03b80290012 0x22c66a800e8023 0x1e7c30d80af080e))) (q (q (w 0x2400982070f76 0x11c40c7803f0052 0x1dc310830f0d32 0x4344394013810a) (w 0x22e206862112be 0x3f43d0861b0339 0x32c045884f0f7a 0x4c6998a8d019e)) (q (w 0xc3c0c7869908e2 0xa40378621081a 0x46008808500ee 0x12842b18367058d) (w 0xa60718ab68027 0x4203bc26b0021 0x32bc2e440859736 0x12c4160408b8022)))) (q (q (q (w 0x2be7bc8866814f 0x102065c5bb1ee1 0x10635588b50192 0x3e402e80650169) (w 0x4205ac6410cba 0x178402540fd800e 0x4360d8879a8097 0x4340b58cf9037d)) (q (w 0x1aac494816d1eba 0x442e5876d0c82 0x6dc420410d84ea 0x1e6208ac011109a) (w 0x47e008879b036e 0x442e082e50219 0x1ac0a680f8821b 0x20840db881e80d7))) (q (q (w 0x2122086c011021a 0x37c3c6412784de 0x35400781bd02d6 0x2b2c0cf80e9037e) (w 0x9d432e80330562 0x5b444783050d56 0x172c3b686411252 0x5ac0df40338022)) (q (w 0x2b2c15887a7033e 0x1974494816d0066 0x1db435582750c82 0xda019c0110b96) (w 0x37e2468037939a 0x49c0d482e50065 0x172c3b686410b82 0x1be2019c10d0022))))) (q (q (q (q (w 0x3844092847119a6 0x12dc019882d104a 0x172c3b188e7021a 0x10c3c640338022) (w 0x5b40ac81610286 0x194063864d03da 0x3e45e3805900ba 0x1db4320865d00d6)) (q (w 0x17615680110b96 0x123c2028a410aad 0x10c09c815b0222 0x47c3db816b01c6) (w 0x4540db88551596 0x1db432e85c108a6 0x10e00880330b96 0x20f4057814f00b9))) (q (q (w 0x1e72021c0330086 0x1d8c069801d1956 0x2b2c30c80110b96 0x172c3b6865d003b) (w 0x35430c808f0022 0x38d202ec1b901d2 0x290c1c3885f0686 0x2b4402c802b06b6)) (q (w 0x38c10981410152 0x1f0c20381b90956 0x197402e8acb0f4e 0x172c3b586d70eda) (w 0xcc02182690022 0x20fc24680d28057 0xac424810f0c32 0x442e587630086)))) (q (q (q (w 0x172c3b088bd1712 0x60a015c6210022 0x29740ba81ed029e 0x10e03b88408067) (w 0x10c02ec2691099 0x67c1ad8b028087 0x5b41a181dd0606 0x1bc2a68f0b18de)) (q (w 0x1962e4876d0cf6 0x13f200bc0170021 0x208a035c5330a6e 0x197436280170066) (w 0x1ac3b686410cf6 0x442e487631116 0x212c49188208067 0xce01580110066))) (q (q (w 0x19740378bad0171 0x5d40f6867b14ba 0x442e4876d0c82 0x25ac6a8406b829e) (w 0x67c0e583310572 0x2144258a5d1b4a 0x16ec032803300ee 0x190433d806f0b82)) (q (w 0x4401585c90eda 0x190404340338086 0x17243b188e70eda 0x210c00b40858022) (w 0x10f4042883f00d6 0x5e021802b0066 0x1db432e8e070039 0x8ac25b80110b92)))))) (q (q (q (q (q (w 0x118a00ec01100ca 0x10c00b801d021e 0x1dc42a40178056 0x10200ec0171092) (w 0x1904416827502e6 0x204022403390da 0x1e9c0d7826d0aa2 0x31c56581cb0f86)) (q (w 0x170427884c70406 0x1db442480330cba 0x7423480110b92 0x1884015801710ce) (w 0x12c3b140178116 0x5200ec0110b8e 0x11c30940158802 0xe1c1af851307f2))) (q (q (w 0x1b847b180230716 0x9943408c3d0d9a 0x2d4c10f83071c7e 0x834494888f13ae) (w 0x1aac362876904ea 0x1dac36b87390c82 0x2b2c3b088bd1712 0x442e1876d0cba)) (q (w 0x1a2c1318b7c8047 0x2df2015c011040a 0xaa019c0110262 0x2b2c5c480b5060e) (w 0x53c3b682eb0cba 0x1d8439c88bd0066 0x2ea2015c0110b86 0x35c0008bc904a2)))) (q (q (q (w 0x190432e8f6301ea 0x170c3b087390eda 0x393a000c6650022 0x1413c8c570076) (w 0x199433680010006 0x190434186810c5a 0x1ce43b1888b11ce 0x5c2e1876d0ec2)) (q (w 0x3c6430740018022 0x1d8c47385650c26 0x22f45c4802b0e72 0x4400b85c30ec2) (w 0xc1c13b878e8007 0xc00040058022 0x170c3b088bd1712 0x4400b80050046))) (q (q (w 0xc3479f83328003 0x1db432086c50002 0x3f400e80110b86 0xe09b80108003) (w 0x760b78f3f16d1 0x183a011cb9d0021 0x2ac4289861301e2 0x1d6471f83310dc2)) (q (w 0x745cd836506be 0x68c00183510c82 0x1d8439c88bd00de 0x442e1876d0cf6) (w 0x16645d4402b8046 0xce00887590f1e 0x28ac1fc83911e21 0x1b3436e805f04e2))))) (q (q (q (q (w 0x1471f83310d02 0x286418183ab1596 0x1b5c3b188e70056 0xcc0118b9b0ed6) (w 0xc1a888bd0346 0x197407a867b003a 0x19043b0873900de 0xc3c00885c30eda)) (q (w 0xc1a881a30066 0x3d43b088bd0e72 0x190400e806f0cba 0x442e1876d0cf6) (w 0xfca001c001002e 0x126c1c98b950296 0xeac125865d0f7e 0x2c4c3b686411d72))) (q (q (w 0x22443b586d71432 0x1d8439c836113de 0x400180110b86 0x74c5f14001802e) (w 0x85c2a28bba8007 0x4606e804c800b 0x5e23f847708d5 0x1b5c3b088bd0b99)) (q (w 0x4b42e5401d8ed6 0x414f4023834e 0x418b8c288057 0x400585d68067) (w 0x10644a85fe8077 0x35c45f482cb1681 0x226c3b686c5029e 0x171c3b088bd0ec6)))) (q (q (q (w 0x3cc440b40438bc2 0x1c9c11d8961066a 0x196c32e88bd0d86 0x1162f080950ca6) (w 0x1646c5816b0589 0x684558404b8002 0x1961d7812e80bf 0x4bc1d782170735)) (q (w 0x1ae2f089ff0446 0x6fc0af821b07b5 0x1de00081bb0316 0x169c18d8d0f0521) (w 0x27fa040c54d19a2 0x36ac6db40858526 0x2e8c16240878552 0x10c3598d4d033e))) (q (q (w 0xcd412c88c90432 0x1b140a783371712 0x22f43b6865d0d56 0x10e00085c70ec2) (w 0x206000815d0101 0x204416408b96ce 0x239c44d808b010a 0x57402185c70ec6)) (q (w 0x2f2c6c840438002 0x8b41778bed034e 0x2e2419b833517fe 0xf2045c751029e) (w 0x10a01ec4cb093a 0x98a021c14f1736 0x28ac34680f900c2 0x1acc5e18c0f157a)))))))) (q (q (q (q (q (q (q (w 0x410c847b08f2 0x18401e88cc80c3 0xcd45a988c9019a 0x53c5c48337178e) (w 0x1db432e86ab0d8a 0x1d8445e876311ce 0xf62e3876b11e2 0x1314265849700c9)) (q (w 0x16d44dd40619796 0x23e5ac864480cb 0x21c42a6831b04ad 0x40ae847108f6) (w 0x226c37a8290812b 0xfd409a40a991ce 0x12643078b6f02d2 0x1a8c38e8785066e))) (q (q (w 0x2d3424e80a90d7a 0xaec1848311181a 0x42f0815d029e 0x2d61f38a28815f) (w 0x25604a8869015d 0x21a057c2990d45 0xc6c66882470b5e 0x57404a88710a9a)) (q (w 0x22f462a40878002 0x194c12e8b610926 0x19e4605806f19ca 0x1340c6823708a6) (w 0x3ec15184db0326 0x153418d85770c12 0x11ec3108871108e 0x53c43484b708e2)))) (q (q (q (w 0x1842fb40958002 0x51c393877f0f16 0x53c2f082bb0622 0x2d600080b480c3) (w 0x225445e86c30115 0x23c55e86530cb6 0x53c2628c3b10a2 0x2f0c0f38c0e8117)) (q (w 0x240415f8bff1456 0x22f44d6833716a6 0x3bac36286ab0cba 0x22c393871b0e3e) (w 0x21a40a781c9012a 0x10e021882b010e 0x21e2fb8e170bf5 0x23c3a486551136))) (q (q (w 0x17842628f31157a 0x401c408b9876 0x2e62a88a88812b 0x6fc327819f1a99) (w 0xcd412c8b6f0432 0x225445e86c31682 0x2fcc5a286530cb6 0xa52069c14f08f2)) (q (w 0xfa206ac001062a 0x54402680c3005a 0xa1406a81bd001a 0x1f0c006c00102ba) (w 0x1884034800b1802 0x225c11640d78002 0x11e45f986ad168a 0x3346c98889029e))))) (q (q (q (q (w 0x842ae891d0192 0x1bc433886d034e 0x2401c814f169a 0x20b206bc0d70002) (w 0x402180d70072 0x2dfc45f8b888073 0x2d2030c47b00c2 0x2d62f082bb060a)) (q (w 0x11ec0a7815d0016 0x18627a80610002 0x1de432e88f900c9 0xe2032c5fb197e) (w 0x1ec2030c04300c2 0x15c42ed844f001a 0x12dc021815d0016 0x2d9c05540d78002))) (q (q (w 0x24412814f0be6 0x18406b88270086 0x214404740398072 0x1b0c32b88f10087) (w 0xbca030c14f0d7e 0x4153408f8002 0x3a600082fc81af 0xaa2078c00105fd)) (q (w 0x415540fb8002 0x436000831281fb 0xa0a088c0010501 0x418b41158002) (w 0x496000817e823f 0x65a096c0010325 0x418d412f8002 0x4ce000835c8263)))) (q (q (q (w 0xdd209ac0010515 0x402941378002 0x4f6000837880a7 0xe0a0a1c00105c1) (w 0x4142414d8002 0x566000843a82a3 0x11120adc0010d65 0x4237415f8002)) (q (w 0x58e00081f082c3 0x136a0b3c00109ad 0x427c416f8002 0x5d6000850282e7) (w 0x70a0bcc0010a3d 0x41e2417d8002 0x606000854682ff 0x15c20c1c0010abd))) (q (q (w 0x42bb41878002 0x63e000857e8313 0x2ea0c9c0010b15 0x414640bb8002) (w 0x9e0008026832f 0xb72060c0010181 0x4061419d8002 0x68e00085e48187)) (q (w 0x572005c0010015 0x4027415d8002 0x6160008184809f 0x62a017c001005d) (w 0x40ab418b8002 0x666000819882af 0x7ea0d4c0010491 0x412741af8002)))))) (q (q (q (q (q (w 0x6de000822e8363 0x91a03ac00100e9 0x407241c38002 0x71e00082a081cb) (w 0x214a000c0010539 0x61c01d40238046 0x10201dc61b0016 0x9ec03f4041834e)) (q (w 0x8ec6ec8d710b36 0x17840d3820b0562 0x226c3b686ab0d8a 0x17143b088bd0ec6) (w 0x262c12a83be80ff 0x1d8c44d83ad078e 0x61e2e28761117a 0x158430781311645))) (q (q (w 0x6662a6819919a6 0x72e01582370245 0x9c0cb856d0245 0xc24188814483a3) (w 0x5164cf8af7191e 0x369c0a282370389 0x323c2b085350a4e 0x13405e8f50838b)) (q (w 0x14c08a80010242 0x2c0c72a83730246 0x2f62dd802709e2 0x3c23f81cb0c9d) (w 0xf644ff821108b2 0x35c443e85430a9e 0x1b1444d88bd032e 0x1db43b187610ac2)))) (q (q (q (w 0x9c27885c7191e 0x4562dd8f330bc2 0x171c3b188e70101 0x3dd472884228103) (w 0x24441ea81218b36 0x2040d3820b0562 0x239c3b686ab109e 0x20601c85c70ec6)) (q (w 0x5741ec8f250109 0x13d403f887d0c1e 0x1d8c44d88e7109e 0x17842e38761117a) (w 0xe4214808110aa 0x166c13d82f88103 0x20412941cb8562 0xf0400740818072))) (q (q (w 0x47c2f6802b0c12 0x3ccc2dd8c6f03a2 0x188442a883d0a9a 0x45208fc4f10072) (w 0x213401c811f109e 0xe412980390102 0xe400687b68103 0x8b4199400d8016)) (q (w 0x11ac3c586c50d56 0x158c3568393078e 0x11fc23b81a70aca 0x1bc46b881ca822b) (w 0x2a208fc6bb0ee6 0x1a9c31a81e302da 0x35c415241d58d46 0x18d444d8d5b0d82))))) (q (q (q (q (w 0x1440f141d78cea 0xd6c22585ad03ae 0x31c54980410926 0xadc08f859b04f6) (w 0x158c08a81d50562 0x213c27a863b0aca 0x213400681a70852 0x25442a85e10012)) (q (w 0xe404088530b6e 0x6fc0cf80ee801b 0x57400580d5037a 0x21347578009109a) (w 0x3441e80390012 0x3601c808110a6 0xfec2b780911d15 0x3fc00783870246))) (q (q (w 0x4ec1a1854f0346 0x34340c98507146e 0x5742cf85a10b46 0x7a4385404182e6) (w 0x3c5a028c5630a26 0x183c30985910b26 0x1465c4809700a2 0x6b447385631375)) (q (w 0x2ecc17185148103 0x184c06385910bce 0x1440408c990c1e 0x1ce43b188e70072) (w 0x12ac02086ab16a6 0x22f45c4876d0f86 0x1dac36b81730ec2 0x399a028c00d0b8e)))) (q (q (q (w 0xd0c1c584211ba6 0xd6c22585ad00ea 0x26c28c8bb301fe 0xac40f580c70b32) (w 0x10402882b70ef6 0x5cc3e184ab02aa 0x1db4355850f0072 0x1b5c39c876311ce)) (q (w 0x1d8445e8b890ed6 0x8d4438800d0b8e 0x3892020c00d199e 0x31b4091854f0056) (w 0x9c79985bb032a 0x574020886709e2 0x212020c00d046a 0x226c45e8535002e))) (q (q (w 0x1d8c3b08c8f11ce 0x35c2028c0390b8e 0x98c3c280819136 0xf1c0ed833308d6) (w 0x158c34883930d16 0x1d12042c5e10aca 0x2462a480ad0cbe 0x226c18484590812)) (q (w 0x1e40928628812b 0x191c56586650696 0x2543418681187a 0x3d40d58b53055e) (w 0x21a427a819f0096 0x197444d8d7113aa 0x1e2c3c287890d56 0x11fc23b8085121e))))))) (q (q (q (q (q (q (w 0x14443485e10072 0x333c214815d0082 0x17840544079801a 0x1dcc1be89b4810b) (w 0x150c377821107f2 0x364c0e1862f106e 0xe241a1834b068a 0x144c288804b070e)) (q (w 0x21a401c819f035a 0x45c37080468097 0x2566b885f70d06 0x2543bc88f91375) (w 0xadc15880cd04f6 0x8ec48785630096 0x178401c84f510fa 0x2d4c368865510d2))) (q (q (w 0x10a402880850d46 0x574020800d199e 0x10403c80850f0a 0x5c042404b82ba) (w 0x12c35d86bd117a 0x10402888690072 0x34667842902ba 0xacc04882f0802f)) (q (w 0x12e13d830908b2 0x48c2a7802b0251 0x3ccc2dd819518da 0x57443284f1004e) (w 0x574020801700a2 0x5e0068ccf0852 0x1aac47381210561 0x24442e5876d0ec6)))) (q (q (q (w 0xe41d985350ac6 0x21c2015c1a70852 0x333c015804182e6 0x1e6061804c8057) (w 0x24658180bd06e6 0x9cc0b68a3701ad 0x67c04dc2b103ba 0x1bc0a881550122)) (q (w 0x5cc02e87c309e2 0x171c3b6867b0d56 0x2f42428f82817b 0x22f402e8f330332) (w 0xac01c85c70ec2 0x74202ecccf0392 0x21c42a686190066 0x333c015805d10ca))) (q (q (w 0x51412d805e8057 0x323c33d853500fe 0xac27a85c70eda 0x8e2019c00d002e) (w 0x157412e80cd028e 0x2ac202ec06f1556 0x9ec03281d70662 0x17e2f082b10b36)) (q (w 0x1e2c5c0809510f9 0x2254355889b0d76 0x45402e805f0d46 0x69c31d85650ac6) (w 0x1784214803909ea 0x5c015803310d2 0x51a03fc00d199e 0x1e2c3c286c50102))))) (q (q (q (q (w 0x11dc23f85e108d6 0x369c2ba8c6e8103 0x5bc212804d0686 0x67c15882730b36) (w 0x24434986ab11ce 0x5443d2878b0f0a 0x1f040a5846b0956 0x11fc23b80810292)) (q (w 0x17cc0e484290072 0xd8c2dd84f110d2 0x2f6667802b1e66 0x1343c58c951b4d) (w 0xc440978181028e 0x13c415d80b5060a 0x2a940188208816b 0x150c0268c6f032e))) (q (q (w 0xac41398a1b02de 0xc60a485bb09e2 0x17ec0b6833103b1 0x1a9c44d80850c6a) (w 0x1a4c0cf80310d46 0x5443d28091080e 0x5243e0814b0956 0xd8c03780bd016a)) (q (w 0x1fc4328f330b76 0x7242f0803310d2 0x5c01585f3199e 0x1bc04d4017801a) (w 0xc601f810e8057 0x14d40d3823b0395 0x226c6b888e70d56 0x17843b686c50ec6)))) (q (q (q (w 0x1d8445e887d07b2 0x3dd2019cc8f0b8e 0x1fe158859b1ab6 0xaa028c15d00a1) (w 0xf740a284f10342 0x19ec02881c90066 0x1c3b685350d56 0xc406d85c7191e)) (q (w 0xae00b800d0b82 0xea018c17301b5 0x12c6b4403382ba 0x1dcc35581091ae2) (w 0x1bfc4d281ab0d76 0x35640cd87dd0e0e 0x103406885e106c2 0x7a01dc777093e))) (q (q (w 0x6f4091802d036a 0x28dc2a781a306ae 0x13c40138c6d00ea 0x21a4423803b10ca) (w 0xc427a815d0066 0x7e00680170056 0x1541b1856b164d 0x1e942498407020e)) (q (w 0x2c243bb835b10ca 0xc8c0688eaf0f82 0x9e434884708a2 0x4540ea805f00b9) (w 0x210c31d85650ac6 0x69c2f0803909ea 0x11c44b6402d9d5e 0x1ddc3cf8493141e)))))) (q (q (q (q (q (w 0xb442080d11612 0x7c01380090c36 0x3400b802b0062 0x5e23b80a8801b) (w 0x7e23f8b810129 0x11fc23b843f0209 0xb603980a28057 0x22f4214882708d5)) (q (w 0x11fc2f080170ec2 0x20ac2e38763010a 0x8d4416815d199e 0x5e00680391042) (w 0xe400681731041 0xe3c23f806a8063 0x1dac36b87631136 0x61c43e404b8b8e))) (q (q (w 0x12c028c5e11ae2 0x13d411d806f003a 0x1d8c44d876d0d8a 0x20b42e38761117a) (w 0x333c41580170062 0x3441380391042 0x32c27881c4803b 0xc4416801d104a)) (q (w 0x2084667882b002e 0x21a00bc00d0072 0x763a5839308ee 0x18bc29887e31a89) (w 0x744f887be8063 0xd2c1a280310726 0x178400980cf151a 0x209c00ec06f081a)))) (q (q (q (w 0x20ac0198009104a 0x3bec40f829b105a 0x3441084f5002e 0x2b4159400d8072) (w 0x9ec18484090cc2 0x21c200bc64f0726 0x7dc42340318bb2 0x5bc060804c8067)) (q (w 0x340c581af0222 0x340d4815d00ee 0x12e0178b9a8073 0x63202ac039001a) (w 0x101424780831862 0x153409c8153038e 0x9843d2800d01c6 0x302a02fc03904b2))) (q (q (w 0x17c01c800d005e 0x15443884530f82 0x17c02a804080bf 0x84c09680b88083) (w 0x3412c82610f4a 0x2b3a02fc0550072 0x226c4788499174a 0x246435e86c311ce)) (q (w 0xc44184805f066e 0x2d3415d8493060a 0x1f042f0802f0c6e 0x2ec432804108f6) (w 0x1ae02a8853001a 0x12ac024808f00bd 0x1e94035800d0f82 0x12602a803904c2))))) (q (q (q (q (w 0xf1c08b8719008d 0xaec6b08b810bee 0x22f444d887d1e4a 0x1aec35e85650ac6) (w 0x13d402483371232 0xab42148351005e 0x2ec43280410bc2 0x15403584b7001a)) (q (w 0x4d40b381d28083 0x340ce80e3008f 0x1eec23d80aa8093 0x2ec024804f0f6e) (w 0xab42148351005e 0x333c01c800d0082 0x15442340418082 0x67402340498082))) (q (q (w 0xc144c14047801a 0x39c0978143010a 0x186c41e847b008e 0x16e40ce80690bae) (w 0x3401787b50092 0x13d400e40418082 0x2ec43286210072 0x1040038869001a)) (q (w 0x11c0b78e68803b 0x175c30d81030f6e 0x6742dc802f0222 0x36020800d003a) (w 0x1c409f810105d9 0x760a980e10112 0x7fc5e58119039d 0x1db436285e117fa)))) (q (q (q (w 0x1d8445e87631136 0xe62e3876b11e2 0x35a020c3310579 0x3641764047830a) (w 0x279c2354049813e 0x2f4202ac8e70a7e 0x1c2c389852d0d96 0x184430783d90946)) (q (w 0x222c2388097039a 0x24c176405f8692 0x20b441289cd0282 0x214401c8795048a) (w 0x1ec40a88a610ce6 0x53c01e8b591046 0x1ce43b1888b02c2 0x2e243b588f10dae))) (q (q (w 0x342e38761117a 0x23241618bb48073 0x2d4c3628337065e 0x1ae2e3876d0d56) (w 0x17c21340498092 0x273409880490046 0xd2402a885502a2 0x212c41087b708a6)) (q (w 0x1b5c3b188e70072 0x1d8445e8b890ed6 0x3872011c00d0b8e 0x18dc262871d0b26) (w 0x10440d289b68073 0x10845c081770b36 0x1e14473889b1726 0x1262f0834910fa))))))))) (q (q (q (q (q (q (q (w 0x1e9202fc349135d 0x2c402f807181da 0x21743e08151139a 0x3b742b4405f801a) (w 0x222c45e820117da 0x86432a8653021a 0xcdc19a8b45172e 0x2fcc35b87490ea2)) (q (w 0x17c24e8abd00c2 0x21a423d847910e2 0x17e006814f10ba 0x193c5a28b751709) (w 0x17841648bfd0726 0x18419a83370432 0x53c6594073829e 0x21c44e680b100e2))) (q (q (w 0x1f0424e815100e6 0x2d34434805f0072 0x21741a4882b029e 0x214c0b08853001a) (w 0x74a011c00d0046 0x544169804d01d2 0x62c2df811101c6 0x316c3dc405f81ca)) (q (w 0x58402f800d009e 0x132038c00d0046 0x1eda03ac189026e 0x2cd4001408580be) (w 0x44410a825d02e2 0x2cc00083588007 0x54c007848f0106 0x56c77e879b05b2)))) (q (q (q (w 0x44442a8131139a 0x1edc0018af7001a 0x22f433d884b1786 0x1b140178eb50ec2) (w 0x600685c70eda 0x3442584b30051 0xd4400084930f6e 0x8c0388085055a)) (q (w 0x58402f87c08003 0x34011800110a6 0xe62d80da8003 0x211c41e81610079) (w 0x15a011c00d0002 0x4dc03a81d301ce 0x584001818b0362 0x20f43da8023103e))) (q (q (w 0x340008847107e 0xe06080788003 0x8e1a98a011889 0x74026818503dd) (w 0x1ca01ec4930053 0x350202bcb4d0042 0x1c6006885f029e 0x5b45a28add1655)) (q (w 0x840698bf300eb 0x11ec03e886d09da 0x860388b4d0072 0xe626282670e39) (w 0x400580090041 0x17c3dc4021829e 0x61400840719046 0x394001813d02fe))))) (q (q (q (q (w 0xe2008c5b70016 0x2d9c4168a61029e 0x3400080110042 0x8ec2cd8c3c8043) (w 0x1aac45e8d5b16a6 0x1c6c77583930432 0x2ff419a87270e3a 0x1140458b45066e)) (q (w 0x53c03085e108f6 0x3442c885f10ae 0x13b403a80d28073 0x11e403e886d0726) (w 0x1c74021404588f6 0xd24436895d0caa 0x1e145c480728087 0xe41a4804304ce))) (q (q (w 0x127401c80450012 0x240058021092e 0xa43ca40398002 0x54413386d10762) (w 0xe44168a610f62 0x440108493029e 0x8600680010016 0x1a40a7884300ad)) (q (w 0x42e08033107e 0x74c09a4029801a 0x4cc0a1815701ce 0x64419382d08073) (w 0x16e43da803900a6 0x84014881f0222 0x152010c0010016 0x30fc00b4029917a)))) (q (q (q (w 0x226c4d6873d03fe 0x1e2c3c287870d56 0x13b423b847f08d6 0x5e2f0811d0692) (w 0x1e1419b8acb02d1 0xc444ae86bd0caa 0xd242f082bb0612 0x1e1401e887c8073)) (q (w 0xad404f815112ba 0x4441080170072 0x20f40058349109e 0x4004884d1096) (w 0x401085d9001a 0x2c2db8a0a8023 0x4600080110216 0xf6006802182c2))) (q (q (w 0x13403d8f5701d5 0x1b2021c1530006 0x3ea022c79b013e 0x110c53180e10006) (w 0xac42a180ae80af 0x3ec11382730b0e 0x33cc2c640618346 0x77c070808907da)) (q (w 0x54c0ce80610006 0x26342cd88ae80c3 0x174c03040698bc2 0x124c034830500ae) (w 0x1b4c0b6804906b6 0x1bc1a48c1d0bfa 0x158408a87b7008a 0x212c42785e10c72)))))) (q (q (q (q (q (w 0x21340ce8821034e 0x440008009007a 0x29c0014045801a 0x15e0988ce302be) (w 0x34425809f0775 0x384679811280c3 0x54c1ff808d0086 0x544079805700c2)) (q (w 0xd2460e87b702da 0x5d40ac800f00de 0x11442a81310c2a 0x21342db819d1042) (w 0xf442580010012 0x2ac2021c00d0022 0x1a44ae83310cea 0x158c08a834900ba))) (q (q (w 0x69c425884f0c72 0x4004803d109a 0xa022c00d0022 0x3f403082270226) (w 0x1edc0b680d500ae 0x3c0378349183a 0x4c430a817502b2 0x21342db804510aa)) (q (w 0xf442580010012 0x194a022c00d0022 0x213c07c86550052 0x212c008806f005e) (w 0x18541dd4057801a 0xd2402b88550262 0x114410802f00de 0x44000884b0086)))) (q (q (q (w 0x18e2000c00d007a 0x8441e4011834e 0xb3a000c00d0002 0x860c58191064e) (w 0xf60c581bb1c35 0x46be86210001 0x67c6d0887c8087 0x67408880c705aa)) (q (w 0x11645e87390b72 0x213202bc0070001 0x15c42980091296 0x4021884b01a2) (w 0x1dc0014061801a 0x6740db813d0266 0x208402b88530b72 0x1a602187b700c2))) (q (q (w 0x208427680451295 0x2134000862100c2 0x212c02b88530012 0x1a0a036c00d0086) (w 0x2eb402d88db016e 0x194c3788bfd1d6a 0x1a4248806d0d76 0x1034427802f0026)) (q (w 0x431085e11096 0x2442680611042 0x34021805710a6 0x12dc70380368003) (w 0x20fc00087b9001a 0x4e006885f001a 0x4a01bc19d1a71 0x4e006885f007e))))) (q (q (q (q (w 0x8ec1ec801f00a1 0x216425b887d0c1e 0x226c3b686c50bc2 0x171c3b088bd0ec6) (w 0x7e00680130002 0x425b823f00fd 0x1d8c473876d0d56 0x22f4307887d07b2)) (q (w 0xfe2f085c70ec2 0xfc0158b8117ed 0x35c442c801f096e 0x1db436287631136) (w 0x22f4307887d07b2 0x178400085c70ec2 0x2b8a015c00d0026 0x45402e87b90292))) (q (q (w 0x3a3c0d380110ac6 0x113442b80350016 0x2174004861b1a72 0x216400084b70056) (w 0x46006883f0026 0x340088071107d 0xac75a81448057 0x444118859005e)) (q (w 0x171c3b686c5003e 0x217200fc00d0026 0x44411801f006e 0x460068001107e) (w 0x2c2ee401f800e 0x215c42c803a8057 0x4400f885d0012 0x208a008c00d0026)))) (q (q (q (w 0x430d8011029a 0x46006801f10ba 0x3b52009c7310bed 0x1f0c098806b00ce) (w 0x74026401f8002 0x52c3d3801d805a 0x7c255806b02a2 0x400f80df0002)) (q (w 0x52c1308336803f 0x2e5404b8c16805b 0x2dc41a4811b0a5a 0x1b5c5c4802d00de) (w 0x1dac36288e7117a 0x17143b687630ec2 0x4400084b7003e 0x425b812a803f))) (q (q (w 0x14d44738af707b2 0x442e28763191e 0x346200fc01f005b 0x374769817d0372) (w 0x6c40b1804d0832 0x4442df818b01ca 0x17c3e14037801a 0x4c401b403b905a)) (q (w 0xfe06f87b0806f 0x7c000803b006e 0xee025882c806f 0xec01f80df009d) (w 0xde00f8001006e 0xd4400084b700a9 0x17143b088bd0ec6 0x7e00f80370022))))))) (q (q (q (q (q (q (w 0xb400f81270001 0x3c76187b4805b 0x12340988175128e 0x7c42480010c32) (w 0x16412c81c0806f 0x31c0178bb71196 0x62c2de81b905aa 0x14fc121403b8222)) (q (w 0x239c01d8841000a 0x2ff43b088bd1116 0x7fc017876d0d8a 0x17842e287631136) (w 0x207c0088037004a 0x1f02002c01f005a 0x425b80310132 0x425b803101be))) (q (q (w 0x42c423401f800a 0x425b8031003e 0x143e0401f800a 0x11fc11e8652805b) (w 0x12dc44480f908ee 0xd244348d8b0002 0x544255801c8063 0x1e940a58030803b)) (q (w 0x140168001003a 0x109a00ec01f0022 0x124404081470df6 0xc62f08001096e) (w 0xe1c5b883cf106d 0x222c4d680231b46 0x11ac3c2878711ce 0x425b847708fe)))) (q (q (q (w 0x192011c34900de 0x1b44020804910d6 0x8c4ae85fd0cea 0xc42f080cd0192) (w 0x35c40d940238692 0x1b14355865d1136 0x2fa018c78b0f0a 0xadc15980631b92)) (q (w 0x15435186550cea 0x425b80230062 0x7403788690bc2 0x760028011003e) (w 0x69c31d856300b9 0x12dc3de87bb0102 0x8e00080090bc2 0x3b5457280a5001d))) (q (q (w 0xac00f80230292 0x7401a844d0c36 0x55400d400f8002 0x7400784ab0037) (w 0x5ec329400f8002 0x1ec200ec6790caa 0x113430d800f031e 0x72011c001005a)) (q (w 0xa4367401d805e 0x7421f886b0da2 0x11dc1a48001096e 0xd24444805f08fe) (w 0xbc1a8805f00de 0x8c255801b1056 0x7c0028001001e 0x186c0a6400f8022))))) (q (q (q (q (w 0x101c0b5858e8037 0xe42a1814b0f32 0x210c25b80170026 0x207c00885e10c36) (w 0x4401280010036 0x144238033003e 0x1e0038005801e 0x1f7415b87e5121d)) (q (w 0x243a007c895117a 0x22f43ee82b70a26 0x76c1314013912a 0x3bbc35683330d1a) (w 0x1bc439681ff1bae 0x47400986bb0ee6 0x1784068801109da 0x1ddc24f84a1081a))) (q (q (w 0x1bc46ef4013800a 0x21a40098865001e 0x21c4008800f81a2 0x20ac00284291836) (w 0x62009c0070316 0x14003800f0852 0x614620400f8022 0xc0c180fd01e2)) (q (w 0x11c6204017807a 0x5c00180530042 0xa00bc111007a 0x5e407e8c41018a) (w 0x74c0ab808f01d2 0x3c4158111002e 0xe00380130f82 0x21c2007c0070f81)))) (q (q (q (w 0x10a40008c1b004e 0x14003882b0006 0x2eb402d80a08027 0xc2432e89a50d02) (w 0x21f446e878b0f0e 0x5e31085e109aa 0x1bac2708b9516a1 0x127c228840700de)) (q (w 0x5c3d284930942 0x17842488155165a 0x3c0178621081a 0xc00388690026) (w 0x10a40088001096e 0x79407b4003800a 0x186c0a68429013a 0x252c3dd4007801a))) (q (q (w 0x53400480111d1a 0x400280030c36 0xd8420689a8801f 0x1784002877715b6) (w 0x158467f8a228027 0x542728a0d08e2 0x440aa813b0be2 0x1420680010c36)) (q (w 0x167c0098493001a 0x186c00585d70b46 0xc00385e10be6 0x1e0078001000a) (w 0x140038f270021 0x20945308a8c8017 0xc00480050016 0x1b3a004c00d000e)))))) (q (q (w 0x13b44a58eb9008a 0x441a480050c42 0x2e545428b708017 0x2cb4250849f0cb2) (w 0x2c0b2801701f2 0xbc248806f0dd6 0x1c2e08011096e 0x431085e1081a)) (w 0x280090006 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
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
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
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
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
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
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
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
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h10 h12 h14 h15 h28 h31 h32 h33 h36 h42 h44 h52 h58 h59 h63 h64 h78 h96 h100 h106 h116 h120 h122
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2676384 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4028,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 Z1050 21),(R u120 Z2051 120),Z3204⟩,⟨(R u78 Z287 78),(R u121 Z1265 121),(R Z2353 u14 14),Z3521⟩,⟨(R u78 Z648 78),(R u85 Z1493 85),(R Z2566 u58 58),Z3719⟩,⟨Z906,(R u36 Z1831 36),(R u120 Z2900 120),Z3880⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4056,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1083 21),(R (R (R u42 Z2138 42) u44 44) u58 58),Z3318⟩,⟨Z401,Z1331,(R u63 Z2399 63),Z3572⟩,⟨(R u78 Z720 78),(R u78 Z1546 78),Z2636,Z3761⟩,⟨Z941,(R u101 Z1896 101),(R u121 Z2936 121),Z3912⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4126,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z1154 u31 31),Z2217,Z3339⟩,⟨(R u78 Z491 78),Z1373,(R (R Z2456 u44 44) u64 64),Z3617⟩,⟨Z773,(R u101 (R u65 Z1704 65) 101),(R u101 (R u85 Z2746 85) 101),Z3791⟩,⟨Z979,(R u101 Z1936 101),Z3052,(R Z3978 u15 15)⟩⟩,⟨⟨⟨(R u12 Z152 12),Z4148,(R u12 Z152 12),(R u12 Z152 12)⟩,(R u32 Z1199 32),(R u101 Z2304 101),Z3449⟩,⟨Z556,Z1435,Z2483,Z3666⟩,⟨(R u21 (R u1 Z847 1) 21),(R u36 Z1773 36),Z2806,Z3858⟩,⟨(R (R Z1015 u28 28) u52 52),(R u101 Z1995 101),(R u63 (R u57 Z3106 57) 63),Z4003⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4034,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1062 85),(R Z2059 u100 100),(R Z3209 u122 122)⟩,⟨Z331,(R u121 Z1277 121),Z2369,Z3545⟩,⟨(R Z670 u69 69),(R u32 Z1504 32),(R (R Z2591 u116 116) u122 122),Z3742⟩,⟨Z922,(R (R (R u36 Z1843 36) u44 44) u52 52),(R u120 (R Z2908 u116 116) 120),Z3885⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4060,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1106 85),Z2170,Z3323⟩,⟨Z405,(R Z1339 u122 122),Z2413,Z3578⟩,⟨Z751,(R (R Z1601 u96 96) u127 127),(R Z2643 u116 116),Z3769⟩,⟨Z946,Z1905,(R u121 Z2940 121),(R Z3961 u15 15)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4131,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1159 85),Z2221,Z3380⟩,⟨(R u12 Z515 12),Z1384,(R (R Z2460 u44 44) u64 64),Z3644⟩,⟨Z777,(R u42 (R u36 Z1726 36) 42),(R Z2776 u56 56),Z3816⟩,⟨Z983,(R u101 Z1941 101),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),Z3983⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4156,(R u12 Z158 12),(R u12 Z158 12)⟩,Z1220,(R u101 Z2316 101),Z3496⟩,⟨(R Z560 u76 76),(R (R Z1446 u76 76) u96 96),Z2487,Z3689⟩,⟨(R u85 (R u65 Z873 65) 85),Z1785,(R Z2829 u56 56),Z3862⟩,⟨Z1021,(R u101 Z2000 101),(R u63 (R u57 Z3118 57) 63),Z4008⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4042,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1073 85),(R u57 (R u42 Z2074 42) 57),(R (R u63 (R (R Z3234 u31 31) u59 59) 63) u64 64)⟩,⟨Z346,(R (R Z1310 u28 28) u58 58),(R Z2376 u106 106),Z3559⟩,⟨(R u78 Z705 78),(R u32 Z1515 32),Z2607,Z3752⟩,⟨Z926,(R u37 Z1879 37),(R u57 Z2923 57),Z3900⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4086,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1111 85),(R (R Z2193 u44 44) u59 59),Z3328⟩,⟨(R u1 Z421 1),(R (R (R Z1363 u28 28) u31 31) u59 59),Z2426,Z3593⟩,⟨Z761,(R u32 Z1620 32),Z2700,Z3778⟩,⟨Z959,(R u37 Z1909 37),(R u121 Z2944 121),(R Z3965 u15 15)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4136,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1169 85),(R (R (R Z2273 u76 76) u100 100) u106 106),Z3430⟩,⟨(R u12 Z522 12),Z1389,Z2472,Z3653⟩,⟨(R u32 Z797 32),(R u42 Z1730 42),(R u120 Z2792 120),Z3824⟩,⟨Z990,(R u37 Z1960 37),Z3088,Z3990⟩⟩,⟨⟨⟨Z173,Z4165,Z173,Z173⟩,(R Z1229 u96 96),Z2329,Z3506⟩,⟨(R u12 Z570 12),(R Z1470 u31 31),(R u121 Z2516 121),Z3707⟩,⟨Z896,Z1810,Z2851,Z3868⟩,⟨Z1036,(R u36 Z2022 36),(R Z3155 u127 127),Z4014⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4047,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1078 21),(R u121 Z2106 121),(R u120 Z3304 120)⟩,⟨Z383,Z1315,Z2387,Z3566⟩,⟨(R u78 Z716 78),(R u78 Z1536 78),(R (R Z2618 u52 52) u59 59),Z3757⟩,⟨Z930,(R u101 Z1891 101),(R u57 Z2927 57),Z3908⟩⟩,⟨⟨⟨Z88,Z4098,Z88,Z88⟩,(R u21 Z1130 21),Z2201,Z3335⟩,⟨(R u65 Z443 65),(R (R Z1367 u31 31) u59 59),Z2437,Z3613⟩,⟨Z769,(R (R u32 (R Z1632 u28 28) 32) u64 64),(R u37 (R u21 Z2720 21) 37),Z3784⟩,⟨Z969,Z1931,(R u121 Z3029 121),(R Z3973 u15 15)⟩⟩,⟨⟨⟨Z141,Z4142,Z141,Z141⟩,Z1182,(R u37 Z2284 37),Z3436⟩,⟨Z550,Z1393,Z2478,Z3660⟩,⟨(R u78 Z818 78),(R (R Z1762 u100 100) u106 106),Z2796,Z3835⟩,⟨(R Z1010 u28 28),(R u37 Z1972 37),(R Z3101 u122 122),Z3999⟩⟩,⟨⟨(R (R Z271 u5 5) u14 14),(R u57 Z1245 57),(R u42 Z2340 42),Z3512⟩,⟨(R (R (R u12 (R Z591 u10 10) 12) u28 28) u44 44),(R u85 Z1484 85),Z2551,Z3713⟩,⟨Z901,(R Z1815 u100 100),(R u120 Z2889 120),Z3876⟩,⟨(R Z1040 u116 116),(R Z2035 u56 56),(R (R Z3180 u58 58) u64 64),Z4024⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4029,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u21 Z1057 21),Z2052,(R Z3205 u122 122)⟩,⟨(R u78 Z288 78),(R u121 Z1268 121),Z2358,Z3524⟩,⟨(R u78 Z651 78),Z1496,(R (R Z2567 u52 52) u58 58),Z3721⟩,⟨Z908,(R (R (R u36 Z1839 36) u44 44) u52 52),(R u120 Z2905 120),Z3881⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4057,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1085 21),(R (R (R u42 (R Z2140 u10 10) 42) u44 44) u58 58),Z3319⟩,⟨Z402,(R Z1336 u122 122),(R Z2404 u15 15),Z3574⟩,⟨(R u78 Z721 78),(R Z1548 u96 96),Z2639,Z3762⟩,⟨Z943,(R u101 Z1898 101),(R u121 Z2937 121),Z3913⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4127,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1156 85),Z2218,Z3341⟩,⟨(R u78 Z502 78),Z1375,(R Z2457 u44 44),Z3618⟩,⟨Z774,Z1712,Z2753,Z3792⟩,⟨Z980,(R u101 Z1937 101),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),(R Z3979 u15 15)⟩⟩,⟨⟨⟨(R u12 Z155 12),Z4149,(R u12 Z155 12),(R u12 Z155 12)⟩,(R Z1205 u56 56),(R u101 Z2307 101),Z3488⟩,⟨Z557,(R (R Z1441 u76 76) u96 96),Z2484,Z3668⟩,⟨(R u21 (R u1 Z849 1) 21),(R u36 Z1774 36),(R u63 Z2823 63),Z3859⟩,⟨Z1016,(R u101 Z1996 101),(R u57 Z3111 57),Z4004⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4037,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1064 85),Z2064,(R Z3210 u122 122)⟩,⟨Z334,(R u121 Z1280 121),(R u78 Z2370 78),Z3546⟩,⟨(R u78 Z700 78),Z1507,(R Z2592 u122 122),Z3746⟩,⟨Z923,(R (R (R u36 Z1844 36) u44 44) u52 52),(R u120 Z2909 120),Z3886⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4062,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1107 85),Z2181,Z3325⟩,⟨Z406,(R Z1340 u122 122),Z2415,Z3579⟩,⟨Z754,(R (R Z1602 u96 96) u127 127),(R Z2644 u116 116),Z3774⟩,⟨Z954,(R u37 Z1906 37),(R u121 Z2941 121),(R Z3962 u15 15)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4133,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1166 85),Z2222,Z3425⟩,⟨(R u12 Z516 12),Z1385,(R (R Z2461 u44 44) u64 64),Z3645⟩,⟨(R u32 (R u12 Z794 12) 32),(R u42 (R u36 Z1727 36) 42),(R Z2777 u56 56),Z3817⟩,⟨Z985,Z1957,(R (R (R (R (R Z3077 u28 28) u44 44) u52 52) u59 59) u64 64),Z3984⟩⟩,⟨⟨⟨(R u36 (R u12 Z159 12) 36),Z4157,(R u36 (R u12 Z159 12) 36),(R u36 (R u12 Z159 12) 36)⟩,(R u120 Z1221 120),(R u101 Z2320 101),Z3500⟩,⟨(R Z561 u76 76),Z1447,Z2488,Z3690⟩,⟨(R u85 (R u65 Z875 65) 85),(R Z1791 u33 33),(R u120 Z2838 120),Z3863⟩,⟨Z1023,Z2009,(R u121 Z3137 121),Z4011⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4043,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u57 Z2076 57),(R (R u63 (R (R Z3236 u31 31) u59 59) 63) u64 64)⟩,⟨(R Z349 u69 69),(R (R (R Z1311 u10 10) u28 28) u58 58),Z2382,Z3560⟩,⟨(R u78 Z706 78),(R Z1525 u14 14),Z2613,Z3754⟩,⟨Z927,(R u37 (R (R Z1888 u5 5) u33 33) 37),(R u57 Z2924 57),Z3901⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4088,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1112 85),(R (R Z2194 u44 44) u59 59),Z3331⟩,⟨(R u65 Z434 65),(R (R (R Z1364 u28 28) u31 31) u59 59),(R Z2429 u127 127),Z3598⟩,⟨Z764,(R (R u32 (R (R Z1628 u28 28) u31 31) 32) u64 64),(R u37 (R u21 Z2710 21) 37),Z3780⟩,⟨Z962,(R u37 Z1910 37),(R (R u121 Z2945 121) u122 122),(R Z3968 u15 15)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4138,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1170 85),(R (R (R Z2275 u76 76) u100 100) u106 106),Z3432⟩,⟨Z528,Z1390,Z2474,Z3654⟩,⟨(R u78 Z805 78),(R u42 Z1732 42),(R u120 Z2793 120),Z3825⟩,⟨Z992,(R u37 Z1961 37),Z3097,Z3992⟩⟩,⟨⟨Z179,Z1235,(R u42 Z2330 42),Z3508⟩,⟨(R (R (R u12 (R Z588 u10 10) 12) u28 28) u44 44),(R u85 Z1475 85),Z2537,Z3708⟩,⟨Z897,Z1811,(R Z2858 u127 127),Z3873⟩,⟨(R Z1037 u116 116),(R u36 Z2024 36),Z3158,Z4017⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4048,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1079 21),(R u121 Z2109 121),(R u120 Z3307 120)⟩,⟨Z386,Z1316,(R u63 Z2388 63),Z3568⟩,⟨(R u78 Z717 78),(R u78 Z1543 78),(R (R Z2619 u52 52) u59 59),Z3758⟩,⟨Z931,(R u101 Z1892 101),(R u57 Z2928 57),Z3909⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4100,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1133 21),Z2205,Z3336⟩,⟨(R u65 Z447 65),Z1369,Z2439,Z3614⟩,⟨Z770,(R u101 (R u65 Z1692 65) 101),(R u101 (R u85 Z2736 85) 101),Z3786⟩,⟨Z970,(R u101 Z1932 101),(R u121 Z3039 121),(R Z3974 u15 15)⟩⟩,⟨⟨⟨(R u12 Z149 12),Z4143,(R u12 Z149 12),(R u12 Z149 12)⟩,(R u32 Z1187 32),(R u37 Z2287 37),Z3437⟩,⟨Z551,Z1422,Z2479,Z3661⟩,⟨Z830,Z1765,Z2797,Z3840⟩,⟨(R (R Z1011 u28 28) u52 52),(R u101 Z1985 101),(R (R Z3102 u116 116) u122 122),Z4000⟩⟩,⟨⟨(R u78 Z284 78),(R u57 Z1248 57),(R u42 Z2341 42),Z3515⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u85 Z1487 85),(R (R Z2562 u52 52) u58 58),Z3715⟩,⟨Z903,(R u36 Z1819 36),(R u120 Z2893 120),Z3877⟩,⟨(R Z1041 u116 116),(R u120 Z2045 120),(R (R Z3181 u58 58) u64 64),Z4025⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4031,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 (R Z1059 u5 5) 21),(R u120 Z2053 120),(R Z3206 u122 122)⟩,⟨(R u78 Z291 78),(R u121 Z1271 121),(R u78 Z2359 78),Z3525⟩,⟨Z657,Z1500,(R (R Z2588 u116 116) u122 122),Z3722⟩,⟨Z920,(R (R u36 Z1840 36) u44 44),(R u120 (R Z2906 u116 116) 120),Z3882⟩⟩,⟨⟨⟨(R Z61 u10 10),Z4058,(R Z61 u10 10),(R Z61 u10 10)⟩,(R u85 Z1103 85),(R (R (R u42 (R Z2141 u10 10) 42) u44 44) u58 58),Z3321⟩,⟨Z403,(R Z1337 u122 122),Z2409,Z3575⟩,⟨(R u78 Z722 78),Z1591,(R Z2641 u116 116),Z3763⟩,⟨Z944,(R u101 Z1901 101),(R u121 Z2938 121),Z3915⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4128,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1157 85),Z2219,Z3373⟩,⟨(R (R Z509 u76 76) u106 106),Z1377,(R (R Z2458 u44 44) u64 64),Z3619⟩,⟨Z775,(R u42 (R u36 Z1723 36) 42),Z2770,Z3810⟩,⟨Z981,(R u101 Z1938 101),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z3981⟩⟩,⟨⟨⟨(R u36 (R u12 Z156 12) 36),Z4151,(R u36 (R u12 Z156 12) 36),(R u36 (R u12 Z156 12) 36)⟩,(R u120 Z1215 120),(R u101 Z2311 101),Z3491⟩,⟨Z558,(R (R Z1443 u76 76) u96 96),Z2485,Z3670⟩,⟨(R u85 (R u65 Z862 65) 85),(R u36 Z1775 36),(R u63 Z2824 63),Z3860⟩,⟨Z1017,(R u101 Z1997 101),(R u57 Z3112 57),Z4006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4040,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1066 85),(R u57 (R u42 Z2067 42) 57),(R (R u63 (R Z3232 u59 59) 63) u64 64)⟩,⟨Z335,Z1288,(R u78 Z2371 78),Z3550⟩,⟨(R u78 Z702 78),(R u32 Z1511 32),(R (R Z2593 u116 116) u122 122),Z3747⟩,⟨Z924,(R u37 Z1873 37),(R u120 (R Z2910 u116 116) 120),(R Z3897 u15 15)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4063,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1108 85),Z2188,Z3326⟩,⟨(R u1 Z417 1),Z1341,Z2417,Z3589⟩,⟨Z755,(R (R Z1603 u96 96) u127 127),(R Z2645 u116 116),Z3775⟩,⟨Z956,(R u37 Z1907 37),(R u121 Z2942 121),(R Z3963 u15 15)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4134,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1167 85),Z2255,Z3427⟩,⟨(R u12 Z520 12),Z1387,Z2466,Z3647⟩,⟨(R u12 Z795 12),(R u36 Z1728 36),(R u120 Z2790 120),Z3820⟩,⟨Z988,Z1958,(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),Z3985⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4158,(R u36 Z160 36),(R u36 Z160 36)⟩,(R u120 Z1224 120),(R u101 Z2322 101),Z3501⟩,⟨(R Z562 u76 76),(R u21 Z1452 21),(R u57 Z2490 57),Z3694⟩,⟨Z883,Z1808,(R u120 Z2839 120),Z3864⟩,⟨Z1026,Z2011,(R u121 Z3138 121),Z4012⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4044,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1076,(R u57 Z2080 57),(R u120 Z3301 120)⟩,⟨Z353,(R (R (R Z1312 u10 10) u28 28) u58 58),Z2383,Z3563⟩,⟨(R u78 Z714 78),(R u78 Z1532 78),(R (R Z2615 u52 52) u59 59),Z3755⟩,⟨Z928,(R u101 Z1889 101),(R u57 Z2925 57),Z3902⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4090,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1128,(R (R Z2195 u44 44) u59 59),Z3333⟩,⟨(R u65 Z437 65),(R (R Z1365 u28 28) u59 59),(R Z2432 u127 127),Z3601⟩,⟨Z766,(R (R u32 (R (R Z1629 u28 28) u31 31) 32) u64 64),(R u37 (R u21 Z2716 21) 37),Z3782⟩,⟨Z967,(R u37 Z1911 37),(R u121 Z3027 121),(R Z3971 u15 15)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4139,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1171 85),Z2276,Z3433⟩,⟨Z532,Z1391,Z2475,Z3656⟩,⟨(R u78 Z807 78),Z1757,(R u120 Z2794 120),Z3830⟩,⟨Z995,(R u37 Z1969 37),(R (R Z3099 u116 116) u122 122),Z3997⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),(R u57 Z1239 57),Z2332,Z3509⟩,⟨(R (R (R u12 (R Z589 u10 10) 12) u28 28) u44 44),(R u85 Z1481 85),Z2541,Z3710⟩,⟨Z898,(R Z1813 u100 100),(R u120 Z2887 120),Z3874⟩,⟨(R Z1038 u116 116),Z2026,Z3178,Z4018⟩⟩⟩,⟨⟨⟨⟨Z35,Z4052,Z35,Z35⟩,(R u21 Z1080 21),(R Z2112 u106 106),(R (R Z3313 u96 96) u127 127)⟩,⟨Z392,Z1325,(R u63 Z2390 63),Z3569⟩,⟨(R u78 Z718 78),Z1544,Z2632,Z3759⟩,⟨Z932,(R u101 Z1894 101),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3910⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4124,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1141 21),Z2211,Z3337⟩,⟨(R u65 Z450 65),Z1370,Z2444,Z3615⟩,⟨Z771,(R u101 (R u65 Z1698 65) 101),(R u101 (R u85 Z2742 85) 101),Z3787⟩,⟨Z971,(R u101 Z1933 101),(R u121 Z3040 121),(R Z3975 u15 15)⟩⟩,⟨⟨⟨(R u36 (R u12 Z150 12) 36),Z4145,(R u36 (R u12 Z150 12) 36),(R u36 (R u12 Z150 12) 36)⟩,(R u32 Z1193 32),(R u37 Z2290 37),Z3439⟩,⟨Z554,Z1424,Z2481,Z3663⟩,⟨(R u21 (R u1 Z836 1) 21),(R u36 Z1770 36),Z2799,Z3841⟩,⟨(R (R Z1013 u28 28) u52 52),(R u101 Z1986 101),(R (R Z3104 u116 116) u122 122),Z4001⟩⟩,⟨⟨Z285,(R u57 Z1251 57),Z2343,Z3517⟩,⟨(R u78 Z645 78),(R u85 Z1488 85),(R (R Z2563 u52 52) u58 58),Z3716⟩,⟨Z904,(R u36 Z1822 36),(R u120 Z2894 120),Z3878⟩,⟨(R u21 Z1044 21),Z2046,(R Z3183 u58 58),Z4026⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z4032,(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,(R u85 Z1060 85),(R u120 Z2057 120),(R Z3207 u122 122)⟩,⟨(R u78 Z293 78),(R u121 Z1274 121),(R u78 Z2365 78),Z3540⟩,⟨Z660,(R u32 Z1501 32),(R (R Z2589 u116 116) u122 122),Z3724⟩,⟨Z921,(R (R (R u36 Z1842 36) u44 44) u52 52),(R u120 (R Z2907 u116 116) 120),Z3883⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4059,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1104 85),(R (R (R u42 (R Z2143 u10 10) 42) u44 44) u58 58),Z3322⟩,⟨Z404,(R Z1338 u122 122),Z2412,Z3577⟩,⟨(R u78 Z723 78),Z1596,(R Z2642 u116 116),Z3764⟩,⟨Z945,(R u101 (R Z1904 u69 69) 101),(R u121 Z2939 121),Z3916⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4130,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1158 85),Z2220,Z3378⟩,⟨Z512,Z1378,(R Z2459 u64 64),Z3620⟩,⟨Z776,(R u36 Z1724 36),Z2771,Z3813⟩,⟨Z982,(R u101 Z1939 101),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z3982⟩⟩,⟨⟨⟨(R u36 Z157 36),Z4152,(R u36 Z157 36),(R u36 Z157 36)⟩,(R u120 Z1218 120),(R u101 Z2313 101),Z3495⟩,⟨(R Z559 u76 76),(R (R Z1445 u76 76) u96 96),Z2486,Z3672⟩,⟨(R u85 (R u65 Z868 65) 85),Z1782,(R u63 Z2826 63),Z3861⟩,⟨Z1020,(R u101 Z1998 101),(R u63 (R u57 Z3117 57) 63),Z4007⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4041,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1068 85),(R u57 (R u42 Z2070 42) 57),(R (R u63 (R (R Z3233 u31 31) u59 59) 63) u64 64)⟩,⟨Z344,Z1293,(R u78 Z2375 78),Z3551⟩,⟨(R u78 Z704 78),(R u32 Z1513 32),Z2594,Z3749⟩,⟨Z925,(R u37 Z1875 37),(R u120 (R Z2911 u116 116) 120),Z3899⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4084,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1109 85),(R (R Z2191 u44 44) u59 59),Z3327⟩,⟨(R u1 Z420 1),Z1355,Z2421,Z3591⟩,⟨Z756,(R (R Z1604 u96 96) u127 127),Z2646,Z3776⟩,⟨Z957,(R u37 Z1908 37),(R u121 Z2943 121),(R Z3964 u15 15)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4135,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1168 85),(R (R (R Z2271 u76 76) u100 100) u106 106),Z3428⟩,⟨(R u12 Z521 12),Z1388,Z2469,Z3652⟩,⟨(R u32 (R u12 Z796 12) 32),(R u42 Z1729 42),(R u120 Z2791 120),Z3823⟩,⟨Z989,(R u37 Z1959 37),Z3085,Z3986⟩⟩,⟨⟨⟨(R u36 (R u12 Z161 12) 36),Z4159,(R u36 (R u12 Z161 12) 36),(R u36 (R u12 Z161 12) 36)⟩,(R u120 Z1227 120),Z2325,Z3505⟩,⟨(R Z563 u76 76),(R u21 Z1456 21),(R Z2511 u33 33),Z3696⟩,⟨Z894,Z1809,(R u120 Z2842 120),Z3866⟩,⟨Z1029,(R u36 Z2016 36),(R u121 Z3150 121),Z4013⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4045,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 Z1077 21),(R u121 Z2102 121),Z3302⟩,⟨Z373,(R (R (R Z1314 u10 10) u28 28) u58 58),(R u63 Z2385 63),Z3564⟩,⟨(R u78 Z715 78),Z1533,(R (R Z2616 u52 52) u59 59),Z3756⟩,⟨Z929,(R u101 Z1890 101),(R u57 Z2926 57),Z3905⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4093,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1129,Z2198,Z3334⟩,⟨(R u65 Z441 65),(R (R (R Z1366 u28 28) u31 31) u59 59),Z2435,Z3603⟩,⟨Z767,(R (R u32 (R (R Z1631 u28 28) u31 31) 32) u64 64),(R u37 (R u21 Z2719 21) 37),Z3783⟩,⟨Z968,(R u37 Z1913 37),(R u121 Z3028 121),(R Z3972 u15 15)⟩⟩,⟨⟨⟨Z139,Z4141,Z139,Z139⟩,Z1180,(R u37 Z2278 37),Z3434⟩,⟨(R Z538 u15 15),Z1392,Z2476,Z3658⟩,⟨Z812,(R (R Z1760 u100 100) u106 106),(R u120 Z2795 120),Z3833⟩,⟨Z1001,(R u37 Z1970 37),(R (R Z3100 u116 116) u122 122),Z3998⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),(R u57 Z1242 57),(R u42 Z2335 42),Z3510⟩,⟨(R (R (R u12 Z590 12) u28 28) u44 44),(R u85 Z1482 85),Z2548,Z3712⟩,⟨Z899,(R Z1814 u100 100),(R u120 Z2888 120),Z3875⟩,⟨(R Z1039 u116 116),(R u36 Z2029 36),(R (R Z3179 u58 58) u64 64),Z4021⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4055,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1081 21),(R u42 Z2122 42),Z3317⟩,⟨Z400,Z1328,(R u63 Z2394 63),Z3570⟩,⟨(R u78 Z719 78),(R u78 Z1545 78),Z2633,Z3760⟩,⟨Z936,(R u101 Z1895 101),(R u121 Z2935 121),Z3911⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4125,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1142 21),Z2214,Z3338⟩,⟨Z455,Z1372,Z2450,Z3616⟩,⟨Z772,(R u101 (R u65 Z1703 65) 101),(R u101 (R u85 Z2745 85) 101),Z3789⟩,⟨Z972,(R u101 Z1934 101),(R u121 Z3041 121),(R Z3976 u15 15)⟩⟩,⟨⟨⟨(R u36 Z151 36),Z4146,(R u36 Z151 36),(R u36 Z151 36)⟩,(R u32 Z1196 32),(R u37 Z2291 37),Z3441⟩,⟨Z555,Z1429,Z2482,Z3665⟩,⟨(R u21 (R u1 Z842 1) 21),(R u36 Z1771 36),Z2804,Z3854⟩,⟨(R (R Z1014 u28 28) u52 52),(R u101 Z1987 101),Z3105,Z4002⟩⟩,⟨⟨Z286,Z1256,(R u42 Z2346 42),Z3519⟩,⟨(R u78 Z647 78),(R u85 Z1490 85),(R (R Z2565 u52 52) u58 58),Z3718⟩,⟨Z905,(R u36 Z1825 36),(R u120 Z2899 120),Z3879⟩,⟨(R u21 Z1046 21),(R u120 Z2047 120),(R (R Z3184 u58 58) u64 64),Z4027⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
