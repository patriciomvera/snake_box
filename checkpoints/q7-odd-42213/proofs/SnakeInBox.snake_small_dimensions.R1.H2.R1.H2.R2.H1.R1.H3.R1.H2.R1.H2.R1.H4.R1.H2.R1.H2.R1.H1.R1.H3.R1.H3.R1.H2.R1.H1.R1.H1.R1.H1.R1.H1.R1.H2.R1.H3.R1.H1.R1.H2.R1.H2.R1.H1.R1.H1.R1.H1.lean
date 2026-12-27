import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s2599016 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 105565196386356) (lf 57349) (lf 57349)) (lf 57727112224777) (lf 1794243) (lf 141304157634800)) (node (node (lf 1677860873) (lf 16644751446) (lf 1677860873) (lf 1677860873)) (lf 62126769446959) (lf 981902380672499858) (lf 3326251)) (node (lf 12147957909) (lf 100617327796375) (lf 53332555735073) (lf 3408225)) (node (lf 10403111055) (lf 12819325111) (lf 13577312604388730732592) (lf 138548129792016))) (node (node (node (lf 1335443) (lf 117659958689846) (lf 1335443) (lf 1335443)) (lf 385069) (lf 15906480269) (lf 3449251)) (node (node (lf 95117487743109) (lf 1925246) (lf 95117487743109) (lf 95117487743109)) (lf 97318390276241) (lf 118211661586583) (lf 3244349)) (node (lf 100615582834835) (lf 12819325083) (lf 1622182) (lf 3162479)) (node (lf 1297071879269580816) (lf 140750441922736) (lf 2056403) (lf 16644243480))) (node (node (node (lf 13221601413) (lf 16644571200) (lf 13221601413) (lf 13221601413)) (lf 7315234853) (lf 14966972615) (lf 3326231)) (node (lf 936828446616682632) (lf 3691405331) (lf 16846151899) (lf 3342663)) (node (lf 18143619768341) (lf 106115557187765) (lf 13429734148749316948012) (lf 3539315)) (node (lf 11611218085) (lf 5839118407) (lf 16980599003) (lf 1335380))) (node (node (node (lf 10134610055) (lf 16912449603) (lf 10134610055) (lf 10134610055)) (lf 4228243495) (lf 6510223377) (lf 3309861)) (node (lf 14161240211) (lf 1387141674136010772) (lf 16980353229) (lf 3424597)) (node (lf 155035032051730) (lf 9298023808194401697964) (lf 13503521126143666798638) (lf 3473791)) (node (lf 96218610196615) (lf 1477237857751449668) (lf 1153060609606910172) (lf 1335422)))) (node (node (node (node (lf 286727) (lf 117659824472116) (lf 286727) (lf 286727)) (lf 10920940888539839889416) (lf 7315529805) (lf 3162371)) (node (node (lf 84122371432583) (lf 1925216) (lf 84122371432583) (lf 84122371432583)) (lf 35737416572945) (lf 1531270608053633044) (lf 3424565)) (node (lf 1237015) (lf 104465886920854) (lf 1585320401323032608) (lf 3514795)) (node (lf 12819030159) (lf 35738356260897) (lf 141303419347153) (lf 92369177608216))) (node (node (node (lf 1409359877) (lf 131953610063926) (lf 1409359877) (lf 1409359877)) (lf 1433773) (lf 6376005711) (lf 3383707)) (node (node (lf 13758734477) (lf 16913465468) (lf 13758734477) (lf 13758734477)) (lf 132503030833297) (lf 972895731106496662) (lf 3350935)) (node (lf 14429659287) (lf 9224227824150620029082) (lf 197919610052648) (lf 3342703)) (node (lf 319523) (lf 581699) (lf 17181909208) (lf 11275624488))) (node (node (node (lf 7231862348606289805445) (lf 1597524) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 15906250925) (lf 14966972559) (lf 3473689)) (node (lf 936845489248239752) (lf 12550856883) (lf 9224371956933029675162) (lf 3457353)) (node (lf 1261025489527685140) (lf 139100906021045) (lf 16175177901) (lf 3219847)) (node (lf 99517413499013) (lf 118211393151111) (lf 2072701) (lf 1335392))) (node (node (node (lf 13355901063) (lf 14362001492) (lf 13355901063) (lf 13355901063)) (lf 12819243183) (lf 132505178579089) (lf 3326247)) (node (lf 46730922074131) (lf 99517749035156) (lf 69825498701915) (lf 3359063)) (node (lf 1794203) (lf 35738356211759) (lf 132507191861423) (lf 9663963152)) (node (lf 11342766215) (lf 1477237857751433224) (lf 1153060608667254972) (lf 11274838056)))) (node (node (node (node (lf 9518817198302440767492) (lf 131953475846196) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 92919941079177) (lf 14027432133) (lf 3227907)) (node (node (lf 92918464454789) (lf 1032288) (lf 92918464454789) (lf 92918464454789)) (lf 91882494582086001678942224) (lf 1540282755446358086) (lf 3359031)) (node (lf 47830433718279) (lf 4094124083) (lf 1933476) (lf 3342691)) (node (lf 122058542629014) (lf 1441187619047604256) (lf 1085498367919390896) (lf 10201096216))) (node (node (node (lf 4630683653) (lf 12885450816) (lf 4630683653) (lf 4630683653)) (lf 1925295) (lf 5302181903) (lf 3457297)) (node (lf 13892722831) (lf 132504104607889) (lf 16644776150) (lf 3473729)) (node (lf 12282159251) (lf 68723570860085) (lf 1007723) (lf 3457393)) (node (lf 1368227) (lf 1630403) (lf 17181909208) (lf 12215148598))) (node (node (node (lf 4764803079) (lf 1597536) (lf 4764803079) (lf 4764803079)) (lf 12684992653) (lf 6510223439) (lf 3326235)) (node (lf 5570224147) (lf 1482805) (lf 68725718605909) (lf 3195211)) (node (lf 119307280507029) (lf 139101174472885) (lf 16980484269) (lf 3416479)) (node (lf 6641602578041397330052) (lf 5436399685) (lf 1711436586065690684) (lf 1925283))) (node (node (node (lf 22541666164743) (lf 16107044948) (lf 22541666164743) (lf 22541666164743)) (lf 16040452263) (lf 5839167571) (lf 3457321)) (node (lf 46732801155093) (lf 34638307680279) (lf 69825364451415) (lf 3490135)) (node (lf 14698111123) (lf 69823216672815) (lf 62129856946257) (lf 105562780467216)) (node (lf 12282290311) (lf 12175328519692063703106) (lf 1720444884832075870) (lf 11275075624)))) (node (node (node (node (lf 1597573) (lf 105565330604086) (lf 1597573) (lf 1597573)) (lf 792726454291169416) (lf 15906480325) (lf 3318163)) (node (node (lf 756683911430455428) (lf 2031851) (lf 756683911430455428) (lf 756683911430455428)) (lf 106114751783057) (lf 119311441748167) (lf 3506487)) (node (lf 10256632912558071889926) (lf 12819341499) (lf 16040648871) (lf 3342697)) (node (lf 35736342700049) (lf 141300197728433) (lf 1007699) (lf 10201333784))) (node (node (node (lf 11074084997) (lf 12885688384) (lf 11074084997) (lf 11074084997)) (lf 3288703013) (lf 14027448519) (lf 3293461)) (node (lf 927837190414786694) (lf 3691421747) (lf 6376104027) (lf 3162439)) (node (lf 14429642887) (lf 68723570810925) (lf 1941613) (lf 3359091)) (node (lf 29139809902597) (lf 5704818693) (lf 8389615675) (lf 1597475))) (node (node (node (lf 9597689991) (lf 16107044931) (lf 9597689991) (lf 9597689991)) (lf 1433647) (lf 6510223437) (lf 3293473)) (node (lf 10403111059) (lf 1387141674136125476) (lf 68725718556749) (lf 3342667)) (node (lf 972861642219094152) (lf 12685058221) (lf 1957999) (lf 3359103)) (node (lf 30239724199943) (lf 7047012361) (lf 141304224768189) (lf 2031779))) (node (node (node (lf 22541666164741) (lf 14362083414) (lf 22541666164741) (lf 22541666164741)) (lf 1450033) (lf 5839151123) (lf 3195179)) (node (lf 10268876947) (lf 1396146124410372118) (lf 122610177982670) (lf 3277149)) (node (lf 120958896783508) (lf 12953575611) (lf 13577312605488510992432) (lf 9664462864)) (node (lf 22542605918217) (lf 1925325) (lf 141304224751857) (lf 16644374568))))) (node (node (node (node (node (lf 155653) (lf 12080144436) (lf 155653) (lf 155653)) (lf 57727649128457) (lf 1053962173398220994) (lf 141304157634752)) (node (node (lf 2751602697) (lf 138552827412566) (lf 2751602697) (lf 2751602697)) (lf 35737416605737) (lf 51132995510293) (lf 3211569)) (node (lf 99516071190661) (lf 104465887019174) (lf 1585320401457348688) (lf 3440993)) (node (lf 12819062927) (lf 12819292335) (lf 141303419363565) (lf 9664708624))) (node (node (node (lf 1597587) (lf 12214599734) (lf 1597587) (lf 1597587)) (lf 368675) (lf 8707854109071898083468) (lf 3482023)) (node (node (lf 11611021453) (lf 16644964464) (lf 11611021453) (lf 11611021453)) (lf 132503030833321) (lf 122609976533143) (lf 3277117)) (node (lf 118207768879251) (lf 16845889723) (lf 15973531814) (lf 3211631)) (node (lf 1297089471455625232) (lf 140750441906352) (lf 2056371) (lf 138548666662936))) (node (node (node (lf 11074183301) (lf 138551351017536) (lf 11074183301) (lf 11074183301)) (lf 7315365933) (lf 16040714439) (lf 3375385)) (node (lf 7674638247921714299016) (lf 12282405043) (lf 14967070875) (lf 3375433)) (node (lf 13745439023113) (lf 12953559227) (lf 13429788191944845393964) (lf 3252619)) (node (lf 99517145063557) (lf 5839052807) (lf 16980598971) (lf 14362001443))) (node (node (node (lf 11208351879) (lf 16913031292) (lf 11208351879) (lf 11208351879)) (lf 7449468967) (lf 7583965201) (lf 3211559)) (node (lf 7748434236364146507923) (lf 103915996995749) (lf 138553297944780) (lf 3473749)) (node (lf 155037179535378) (lf 1564735) (lf 13503584176538449985582) (lf 3506559)) (node (lf 11745435815) (lf 1477224662940811272) (lf 1153060609606910140) (lf 98967321215016)))) (node (node (node (node (lf 548871) (lf 12080382004) (lf 548871) (lf 548871)) (lf 10920940892388331929608) (lf 6241755205) (lf 3187075)) (node (node (lf 92918464454791) (lf 16107044960) (lf 92918464454791) (lf 92918464454791)) (lf 62126769446953) (lf 1531274456545656852) (lf 3473717)) (node (lf 30238247673875) (lf 855784546461073558) (lf 1594332548849745954) (lf 3539297)) (node (lf 14966841487) (lf 35738356162593) (lf 141303419347121) (lf 98966247473176))) (node (node (node (lf 2483101701) (lf 16644489270) (lf 2483101701) (lf 2483101701)) (lf 1532077) (lf 7449747535) (lf 3178761)) (node (node (lf 918828891648401540) (lf 2031742) (lf 918828891648401540) (lf 918828891648401540)) (lf 106114751733905) (lf 999917878962077846) (lf 3375425)) (node (lf 100615582834823) (lf 1548349) (lf 893035) (lf 3375473)) (node (lf 417827) (lf 680003) (lf 2097401) (lf 12080021539))) (node (node (node (lf 1105927) (lf 14362001475) (lf 1105927) (lf 1105927)) (lf 12684992677) (lf 16040714383) (lf 3490073)) (node (lf 1204243) (lf 12282388627) (lf 1810525) (lf 3490121)) (node (lf 1261021641035644936) (lf 16980091067) (lf 139104396091597) (lf 3309947)) (node (lf 12148121765) (lf 13893165191) (lf 68727732019261) (lf 876579))) (node (node (node (lf 13356032135) (lf 786516) (lf 13356032135) (lf 13356032135)) (lf 16040468655) (lf 131955422773452) (lf 3375401)) (node (lf 46732801122323) (lf 846776247694688404) (lf 53332690001999) (lf 3408215)) (node (lf 12550627475) (lf 69823350956087) (lf 16040714415) (lf 92368640737296)) (node (lf 100617059360903) (lf 647245) (lf 69827243663455) (lf 13087604776)))) (node (node (node (node (lf 1106053) (lf 16644472884) (lf 1106053) (lf 1106053)) (lf 97318121808009) (lf 15906513101) (lf 3252619)) (node (node (lf 92919001325701) (lf 16107044971) (lf 92919001325701) (lf 92919001325701)) (lf 106114751783081) (lf 1540282755446358038) (lf 3408183)) (node (lf 47832447000599) (lf 8254890043) (lf 1605796) (lf 3211625)) (node (lf 122058542629006) (lf 1441187618913386528) (lf 9445818464107209818288) (lf 13087473688))) (node (node (node (lf 4630814725) (lf 13087801408) (lf 4630814725) (lf 4630814725)) (lf 1925307) (lf 7449862223) (lf 3178773)) (node (lf 11745222791) (lf 8855301943827497320616) (lf 14564376728) (lf 3506497)) (node (lf 14429642899) (lf 35738221977645) (lf 1941739) (lf 3482023)) (node (lf 1466531) (lf 1728707) (lf 2056315) (lf 12885426211))) (node (node (node (lf 2617434119) (lf 876611) (lf 2617434119) (lf 2617434119)) (lf 15906349229) (lf 7583965263) (lf 3178785)) (node (lf 10134659219) (lf 33538661834773) (lf 53332555767885) (lf 3244363)) (node (lf 119307280507017) (lf 12953559213) (lf 15906480301) (lf 3441021)) (node (lf 1368103) (lf 7047012421) (lf 1711436586065559612) (lf 16107044899))) (node (node (node (lf 1677795335) (lf 2031700) (lf 1677795335) (lf 1677795335)) (lf 12819226767) (lf 6107603027) (lf 3506473)) (node (lf 46732801122309) (lf 34638307581975) (lf 69825364418639) (lf 3539287)) (node (lf 14698373275) (lf 11732417495893935570990) (lf 62129856946225) (lf 9664225296)) (node (lf 6715398561535624495238) (lf 1695949) (lf 1720444884832075838) (lf 11275165736)))) (node (node (node (node (lf 1204359) (lf 12214362166) (lf 1204359) (lf 1204359)) (lf 92919873962120) (lf 13758931085) (lf 3326211)) (node (node (lf 756688309476966532) (lf 16912449643) (lf 756688309476966532) (lf 756688309476966532)) (lf 132504104607919) (lf 119311441748119) (lf 3522871)) (node (lf 10256777027746147745798) (lf 12685107355) (lf 1949894) (lf 3178861)) (node (lf 53328528744465) (lf 106115624304816) (lf 1007667) (lf 10201423896))) (node (node (node (lf 13221568645) (lf 12885778496) (lf 13221568645) (lf 13221568645)) (lf 4094042157) (lf 14966989007) (lf 3211543)) (node (lf 82209907429036952849055752) (lf 3959857203) (lf 6376087635) (lf 3211591)) (node (lf 14429905047) (lf 11658630518499585720364) (lf 68727060930637) (lf 3391859)) (node (lf 10773096719422698307588) (lf 13758931077) (lf 8523833435) (lf 1335363))) (node (node (node (lf 10134560903) (lf 16107724912) (lf 10134560903) (lf 10134560903)) (lf 3288719399) (lf 7583965261) (lf 3326241)) (node (lf 12013723795) (lf 1387141674136125460) (lf 12839492374438441861196) (lf 3359055)) (node (lf 118757524684948) (lf 139100905971885) (lf 69826572574799) (lf 3383707)) (node (lf 10846892702916925472774) (lf 7047094341) (lf 139105067180221) (lf 16912449571))) (node (node (node (lf 1677795333) (lf 14362173526) (lf 1677795333) (lf 1677795333)) (lf 35737416622121) (lf 14698602707) (lf 3244331)) (node (lf 99516071190675) (lf 1396149973036613654) (lf 53332690051153) (lf 3293533)) (node (lf 120958896783500) (lf 106115691372719) (lf 111225344864161882050265136) (lf 9664552976)) (node (lf 26940786663433) (lf 1695939) (lf 141304224751809) (lf 138549740404776))))) (node (node (node (node (node (lf 548869) (lf 13087703092) (lf 548869) (lf 548869)) (lf 10920688686960707141640) (lf 1679437) (lf 141304157569216)) (node (node (lf 2751668233) (lf 14362329174) (lf 2751668233) (lf 2751668233)) (lf 62125695672361) (lf 1531274456545771588) (lf 3375413)) (node (lf 12147925125) (lf 104465887019158) (lf 1585320401457348640) (lf 3473761)) (node (lf 14966546575) (lf 864796144299327662) (lf 132507192107185) (lf 10200834072))) (node (node (node (lf 873787397950718084) (lf 12214689846) (lf 873787397950718084) (lf 873787397950718084)) (lf 876591) (lf 1695823) (lf 3514795)) (node (node (lf 13758505101) (lf 138554572243056) (lf 13758505101) (lf 13758505101)) (lf 106114751766673) (lf 999917878962176198) (lf 3277119)) (node (lf 10268893319) (lf 12550824091) (lf 15973531814) (lf 3285391)) (node (lf 1335331) (lf 1597507) (lf 1728691) (lf 10201579544))) (node (node (node (lf 13221666949) (lf 12885934144) (lf 13221666949) (lf 13221666949)) (lf 11879686309) (lf 13893165199) (lf 3408153)) (node (lf 936845489248256140) (lf 12550840499) (lf 14698569883) (lf 3408201)) (node (lf 18143619768329) (lf 139101174472891) (lf 16980517101) (lf 3449251)) (node (lf 12148088997) (lf 12027664488512300269574) (lf 16846119099) (lf 14362632278))) (node (node (node (lf 13355835527) (lf 1032259) (lf 13355835527) (lf 13355835527)) (lf 7449600047) (lf 62128917192721) (lf 3227943)) (node (lf 1220629) (lf 103366241173668) (lf 1826911) (lf 3490133)) (node (lf 1269907) (lf 35738356244535) (lf 16175194319) (lf 3539327)) (node (lf 100616656707719) (lf 1477237857080344584) (lf 1153060609606779068) (lf 100066832859176)))) (node (node (node (node (lf 286739) (lf 12080472116) (lf 286739) (lf 286739)) (lf 10920940892388331913224) (lf 7315497029) (lf 3195139)) (node (node (lf 92919001325703) (lf 2031712) (lf 92919001325703) (lf 92919001325703)) (lf 62125695639569) (lf 1761367) (lf 3506485)) (node (lf 47830433718291) (lf 1531963) (lf 15906414757) (lf 3195235)) (node (lf 104463940632718) (lf 1441187619047702576) (lf 1153054011731837136) (lf 100065759117336))) (node (node (node (lf 4630585349) (lf 138550679928886) (lf 4630585349) (lf 4630585349)) (lf 1433763) (lf 6375989319) (lf 3211529)) (node (node (lf 9731956871) (lf 16912466044) (lf 9731956871) (lf 9731956871)) (lf 132504104607913) (lf 999917328870719638) (lf 3408193)) (node (lf 118207768879239) (lf 35738222026805) (lf 909419) (lf 3408241)) (node (lf 811043) (lf 811075) (lf 17181909208) (lf 12080930868))) (node (node (node (lf 1543577607) (lf 14362894422) (lf 1543577607) (lf 1543577607)) (lf 11611185293) (lf 8781650092566125265038) (lf 3522841)) (node (lf 1543675923) (lf 12550824083) (lf 53332555817045) (lf 3539273)) (node (lf 1261025489527685128) (lf 106115557138605) (lf 139104396091565) (lf 3375485)) (node (lf 11611185285) (lf 14430036103) (lf 68726792364093) (lf 1925155))) (node (node (node (lf 7305658333200028598407) (lf 876628) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 12819226791) (lf 131955422773392) (lf 3408169)) (node (lf 29138736029701) (lf 103366241058964) (lf 69825498701911) (lf 3424599)) (node (lf 14698111123) (lf 69823350956079) (lf 1080995317913600174) (lf 98965710602256)) (node (lf 12282355879) (lf 647235) (lf 69827243532351) (lf 11274977320)))) (node (node (node (node (lf 1204357) (lf 138550545711156) (lf 1204357) (lf 1204357)) (lf 792726454291169416) (lf 14027432077) (lf 3260675)) (node (node (lf 92919001391241) (lf 16108052592) (lf 92919001391241) (lf 92919001391241)) (lf 97318524493969) (lf 1540278906820018198) (lf 3424567)) (node (lf 47832446984211) (lf 4228341787) (lf 15839297700) (lf 3228009)) (node (lf 122058542596238) (lf 141300197744829) (lf 1153054011731607728) (lf 10201235480))) (node (node (node (lf 9463472261) (lf 12885590080) (lf 9463472261) (lf 9463472261)) (lf 1053944579064430754) (lf 7449731087) (lf 3227925)) (node (lf 13892706439) (lf 8855301943827497320592) (lf 16644776088) (lf 3522881)) (node (lf 118209782145171) (lf 68723839311925) (lf 1958123) (lf 3506545)) (node (lf 1351717) (lf 1613893) (lf 8523849851) (lf 12886237248))) (node (node (node (lf 4764917767) (lf 1925187) (lf 4764917767) (lf 4764917767)) (lf 15906218125) (lf 62128917192783) (lf 3211553)) (node (lf 10403094675) (lf 29140480991253) (lf 68725987057749) (lf 3260747)) (node (lf 119307280490633) (lf 139101174472877) (lf 139104127393965) (lf 3506557)) (node (lf 30239724216359) (lf 4765294601) (lf 1711436585126035516) (lf 16107462768))) (node (node (node (lf 2751537159) (lf 16912449620) (lf 2751537159) (lf 2751537159)) (lf 16040583343) (lf 5704933395) (lf 3522857)) (node (lf 10182836929063844724740) (lf 1396149973036711974) (lf 14967070935) (lf 3440987)) (node (lf 103364428988556) (lf 11732696719620923932718) (lf 62129856913457) (lf 9664364560)) (node (lf 1384489) (lf 1679555) (lf 1720444884831944766) (lf 15771959336)))) (node (node (node (node (lf 1335431) (lf 13087719478) (lf 1335431) (lf 1335431)) (lf 96768366002312) (lf 15906611405) (lf 3350935)) (node (node (lf 1155085) (lf 16913358972) (lf 1155085) (lf 1155085)) (lf 132503030849681) (lf 122610110881991) (lf 3391803)) (node (lf 10256777044238822162438) (lf 16845873339) (lf 1949862) (lf 3309933)) (node (lf 53330676293657) (lf 140750441922748) (lf 679987) (lf 15771828248))) (node (node (node (lf 10000375941) (lf 15772155968) (lf 10000375941) (lf 10000375941)) (lf 7315267629) (lf 16040730831) (lf 3227927)) (node (lf 114910844559503) (lf 3557187603) (lf 104576584825608357357961242) (lf 3227975)) (node (lf 118209782145159) (lf 11658900736126696767532) (lf 68727060930605) (lf 3424627)) (node (lf 10773132750418740527108) (lf 112163408068740) (lf 8523833403) (lf 1597603))) (node (node (node (lf 11208302727) (lf 2031683) (lf 11208302727) (lf 11208302727)) (lf 4228259887) (lf 62128917192781) (lf 3178789)) (node (lf 14161207443) (lf 1387137825643986964) (lf 12839492372788973043788) (lf 3375445)) (node (lf 118757524684936) (lf 16980091061) (lf 69826572574767) (lf 3408255)) (node (lf 10846928735012479320070) (lf 5436383241) (lf 141304224653533) (lf 16912769148))) (node (node (node (lf 2751537157) (lf 15772336214) (lf 2751537157) (lf 2751537157)) (lf 26941189333009) (lf 14430134419) (lf 3260715)) (node (lf 12147925139) (lf 11437260579116744491030) (lf 53332690051105) (lf 3318163)) (node (lf 990895282450497676) (lf 12953575607) (lf 13577312605488510795824) (lf 131951059927056)) (node (lf 57727649128487) (lf 1794255) (lf 141304224686273) (lf 11275321384))))) (node (node (node (node (node (lf 155655) (lf 12080283700) (lf 155655) (lf 155655)) (lf 10920940892388331929636) (lf 6241787981) (lf 141303889133760)) (node (node (lf 79790579942186610048679940) (lf 876640) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 62126769446957) (lf 1531274456545771540) (lf 3391797)) (node (lf 810731505810817156) (lf 100617260679318) (lf 1585320401457250336) (lf 3490145)) (node (lf 14966841499) (lf 1581121) (lf 141303419363505) (lf 10939990040))) (node (node (node (lf 1089541) (lf 15772074038) (lf 1089541) (lf 1089541)) (lf 10994736881380318609442) (lf 5436465223) (lf 3547567)) (node (node (lf 11610988677) (lf 16107159664) (lf 11610988677) (lf 11610988677)) (lf 132504104607917) (lf 999917878962176150) (lf 3309887)) (node (lf 12282175639) (lf 16845856923) (lf 7584161833) (lf 3309935)) (node (lf 303139) (lf 565315) (lf 16778936498) (lf 11274616867))) (node (node (node (lf 13221798021) (lf 688195) (lf 13221798021) (lf 13221798021)) (lf 11879686285) (lf 16040845519) (lf 3424537)) (node (lf 936845489248256136) (lf 12148170899) (lf 16846119067) (lf 3424585)) (node (lf 18143619751945) (lf 12685107381) (lf 16175177933) (lf 3187075)) (node (lf 11342749829) (lf 14430101703) (lf 1135045110511911098) (lf 786467))) (node (node (node (lf 11208417415) (lf 1597566) (lf 11208417415) (lf 11208417415)) (lf 11879702695) (lf 132505178595473) (lf 3309863)) (node (lf 29138736029715) (lf 103366241173652) (lf 53332690034775) (lf 3539285)) (node (lf 1532059) (lf 69823350956091) (lf 16175194287) (lf 83572547584016)) (node (lf 12282306727) (lf 1477237857751449608) (lf 1139548160517701820) (lf 105564391079976)))) (node (node (node (node (lf 548883) (lf 15772057652) (lf 548883) (lf 548883)) (lf 97318121824421) (lf 7315628109) (lf 3219847)) (node (node (lf 84122371432581) (lf 16912449632) (lf 84122371432581) (lf 84122371432581)) (lf 62126769446929) (lf 52232641372183) (lf 3522869)) (node (lf 30238247673863) (lf 4228358203) (lf 1933508) (lf 3228003)) (node (lf 122056126677134) (lf 1441187619047702560) (lf 1153054011731837104) (lf 105563317338136))) (node (node (node (lf 2483200005) (lf 12214845494) (lf 2483200005) (lf 2483200005)) (lf 1532079) (lf 7449731143) (lf 3440913)) (node (lf 11745239183) (lf 132503030800529) (lf 136903762043033) (lf 3440961)) (node (lf 118209782161559) (lf 68723839311931) (lf 876643) (lf 3441009)) (node (lf 1351843) (lf 1614019) (lf 2040024) (lf 12214255651))) (node (node (node (lf 2617319431) (lf 786499) (lf 2617319431) (lf 2617319431)) (lf 15906218149) (lf 1712209) (lf 3293467)) (node (lf 1812127763) (lf 6863008549520194945170) (lf 68725987057755) (lf 3162443)) (node (lf 1261025489527668744) (lf 12953559221) (lf 16980484301) (lf 3391869)) (node (lf 12148056197) (lf 963883583311200390) (lf 1711436586065690716) (lf 1335403))) (node (node (node (lf 1122313) (lf 1925204) (lf 1122313) (lf 1122313)) (lf 11745419407) (lf 1728595) (lf 3424553)) (node (lf 46730922074117) (lf 1499191) (lf 69825498701903) (lf 3473751)) (node (lf 12550627475) (lf 69823216705591) (lf 1974385) (lf 100065222246416)) (node (lf 11745419399) (lf 745551) (lf 69826438225983) (lf 117659019165736)))) (node (node (node (node (lf 1335429) (lf 12080627764) (lf 1335429) (lf 1335429)) (lf 96768366002340) (lf 14832738501) (lf 3293443)) (node (node (lf 684626317392527492) (lf 2031723) (lf 684626317392527492) (lf 684626317392527492)) (lf 132503030849705) (lf 1540282755446259734) (lf 3473719)) (node (lf 47832446984199) (lf 94905178124558541550665754) (lf 15839297700) (lf 3309929)) (node (lf 999903581216882830) (lf 141300197744817) (lf 1153054011597390000) (lf 117657945423896))) (node (node (node (lf 10000343173) (lf 117660629778496) (lf 10000343173) (lf 10000343173)) (lf 1417261) (lf 100949364644900102929432590) (lf 3277077)) (node (lf 13892968591) (lf 1466419) (lf 1794139) (lf 3547567)) (node (lf 12282159239) (lf 68723839311917) (lf 2056427) (lf 3539313)) (node (lf 29140078370853) (lf 5704884293) (lf 8389615707) (lf 548899))) (node (node (node (lf 4765048839) (lf 1597547) (lf 4765048839) (lf 4765048839)) (lf 8707709976289488437388) (lf 53331750412305) (lf 3244321)) (node (lf 14161191059) (lf 33538661720085) (lf 68725987057741) (lf 3293515)) (node (lf 84122707067016) (lf 16980123837) (lf 9298240007368015970476) (lf 3539325)) (node (lf 30239321546759) (lf 5436399625) (lf 141304224768237) (lf 2031651))) (node (node (node (lf 1140924421) (lf 1032276) (lf 1140924421) (lf 1140924421)) (lf 16040452239) (lf 6107619411) (lf 3162411)) (node (lf 10182981059645083369476) (lf 1396149973036711958) (lf 14967038159) (lf 3490139)) (node (lf 120956615032972) (lf 106115691405495) (lf 13577312605488510992464) (lf 117657408552976)) (node (lf 26940786663461) (lf 1794253) (lf 1720444884026638398) (lf 131952670539816)))) (node (node (node (node (lf 1597575) (lf 12214501430) (lf 1597575) (lf 1597575)) (lf 96768365985928) (lf 14832738445) (lf 3416479)) (node (node (lf 9731940485) (lf 1032299) (lf 9731940485) (lf 9731940485)) (lf 106114751766697) (lf 119311441649815) (lf 3178813)) (node (lf 10268893331) (lf 12819325107) (lf 15973531814) (lf 3342701)) (node (lf 53330676293649) (lf 1153027620231151792) (lf 1666398938913718322) (lf 131951596797976))) (node (node (node (lf 11074117765) (lf 131954281152576) (lf 11074117765) (lf 11074117765)) (lf 4094009381) (lf 14027448463) (lf 3277079)) (node (lf 792713258540826760) (lf 3959873587) (lf 14832853147) (lf 3293511)) (node (lf 1253401) (lf 11658900734477227950124) (lf 62129722466349) (lf 3506547)) (node (lf 99517413531813) (lf 1630279) (lf 114248139091603012690067514) (lf 688163))) (node (node (node (lf 13355786375) (lf 2031811) (lf 13355786375) (lf 13355786375)) (lf 7449485359) (lf 7584096337) (lf 3227941)) (node (lf 12013756563) (lf 11363464594523139899412) (lf 16980353243) (lf 3391829)) (node (lf 118757524668552) (lf 16980091053) (lf 69826438094895) (lf 3441023)) (node (lf 100617059377319) (lf 7046995977) (lf 141304224653501) (lf 1032227))) (node (node (node (lf 22541666230281) (lf 131955757547606) (lf 22541666230281) (lf 22541666230281)) (lf 62125695688745) (lf 14698569875) (lf 3309867)) (node (lf 10268876933) (lf 105015642841255) (lf 53332689952801) (lf 3375457)) (node (lf 120958896734348) (lf 12953575599) (lf 13577312605488242360368) (lf 16644177936)) (node (lf 57727649128485) (lf 1925327) (lf 141303956250817) (lf 100067638165556))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c0a2dfc5310b7d 0x22c632388af8e8a 0xd6417648b38a0a 0xc120e4c1050392) (w 0x70c17648b58586 0x16d42fa48b7820a 0x22ee23884929173 0x22f6125824d02e9)) (q (w 0x22fe2e785990909 0xb6a460c5990be9 0x231615c88c381e2 0x1ba2463c34f05cd) (w 0x232e36188c98eb6 0x190c466c75b0d21 0xae40a482f7119f 0x1d3a469c0f111a3))) (q (q (w 0x235e38088d58ea2 0x236e28288d98b9e 0x237620d841702f9 0x89c1b881d505e9) (w 0x184c32e867b0376 0x4430486110c16 0x238613b80b891bf 0x1782471c1130291)) (q (w 0x232432148e58a8a 0x17d42cd82f691cf 0x18943af869911d3 0x23ae37686f10c42) (w 0x121a476c59d0925 0x40c01248ef88e2 0x1d6c3ac48f181f6 0x9247ac74d11e7)))) (q (q (q (w 0x27c47bc11f024a 0x23ee46a872c91f3 0x20e247ec5770b9e 0x240644788ff8bf6) (w 0x240e1bc837f0469 0x2416374875b0db9 0x2112483c7510d59 0x1b42484c8ad0bf6)) (q (w 0x1d6c37f490b8e92 0x141c487c759121b 0x18a439c859e9223 0x244e3a286888e73) (w 0x1b7a48ac9091155 0x246638089178ea2 0x1c1a486c90d0dd1 0x2476359891b8e12))) (q (q (w 0x241c343491f8a0e 0x248e3a286e09243 0x1244492c5990be1 0x24a60e28512924f) (w 0x1aaa495c36b0be9 0x18ec08c492d8eb6 0x24c646686aa925f 0x8d2499c39105ea)) (q (w 0x2a40bd4935853e 0x24e615c82dc926f 0x17a249dc75b0e55 0x168c2f1493d8a8a) (w 0x25060e2821e927f 0xfc433f86fd0dad 0xb1c1734943844e 0x10c421a8926928b))))) (q (q (q (q (w 0x10d60df82ec8863 0x1a06113861d0d01 0xc22493c8c10921 0xd742f2494783ca) (w 0x252e2e182349293 0x18f24a6c3630721 0x404403463d8e86 0x190630e8640929f)) (q (w 0x1a1a4a8c2450469 0x217c01249538ea2 0x152c2f4485f8fb2 0x1c24346495589c2) (w 0x122416e89578dca 0x14224adc2b912b3 0xd74173495d9232 0x25860ef830892bf))) (q (q (w 0x122a496c92d0eb1 0x1c24372495d92ba 0x6bc0d8821a92c7 0x259e2dd85f492cb) (w 0x13224b4c5a5060d 0x137c201496b8b82 0x25be2ce848892db 0x1d624b8c67f044d)) (q (w 0x5b4264493b9276 0x2304249416d88fe 0x25d6149821c92e7 0x23da4bbc10102bd) (w 0x23de09487c5109a 0xb3a4afc2c312bd 0x24c41c74979845e 0x244e489875292f7)))) (q (q (q (w 0x14e4288497d8ba6 0x8bc26085c692ff 0x23343a644c18462 0x16d41b585d305ea) (w 0x1044209850e9303 0x1394495498388d6 0xbd4084859b094e 0x18a4348875905f6)) (q (w 0x26161b583910d56 0xe6a4c3c36b05e9 0x924c4c26d04ce 0xbd24c5c0ff01f2) (w 0x1d3a4bdc36b12f6 0x26361c78907920e 0x57a4c7c3351301 0x10642ab499181fe))) (q (q (w 0x130e26184f89327 0x26560ca818d0882 0xb6a4cbc5c50b4d 0x4240ca49998b3a) (w 0xfc448587229337 0x26761b6890b8ac2 0x18943af86f1124d 0xbd434a86990c42)) (q (w 0x1d9a493c36b09da 0x6d4288499f818e 0x268e3a286ec9343 0x24ac24889a58ebe) (w 0x13b4493859b0b3a 0x269e3a286c6924f 0x26ae1f389a98e06 0x1d1434a49ad8a0e)))))) (q (q (q (q (q (w 0xbd44d8c75f135f 0x20c3b349b38bea 0x26de3a18610936b 0x14e44dcc3b50a1d) (w 0x144c12785569377 0x93c10f49bd8a1e 0x169a4dfc5570492 0xd6c11a49c18b8e)) (q (w 0x27163a2866e9387 0x6d42c082070e5e 0x271e28785130a72 0xb9c4e1c3491385) (w 0x4241b189949393 0x444db86d29397 0xdb42b049b787e2 0x27362da88b90be2))) (q (q (w 0x169c18283230b8d 0xc9c2e349cf8596 0x274616385a701c6 0x65a46cc8d90a05) (w 0x235c2e949d382ca 0xb624eac50911af 0xb0c17449d78572 0x276e276849093b3)) (q (w 0x1d3424289bb0b9d 0x124437486290dba 0x1b124eec4ed0b6a 0xf844efc6df0ea2) (w 0x278e25985ae93c3 0xdac49949e5891a 0x5a426f84c89267 0x100c23d85c113cf)))) (q (q (q (w 0x1e5c1e3879d0762 0x153c28749e993ca 0x153c28849eb876a 0x27be24c85ae93db) (w 0xb344f8c5c30b4d 0x704012823513e7 0x153c28785110776 0x27de19582e693eb)) (q (w 0x27d24fcc2b905e9 0x1ac0d883b103c6 0x1bc4cf49fb8f3a 0xe441058267033e) (w 0x6c4177836b03e6 0x3024cfc78903a6 0x67c0378767014a 0x6524fec3910416))) (q (q (w 0x1e344fe83630276 0x18943578673133e 0xf8436386cb0c42 0x27ec3c485270516) (w 0xefc4f489eb13de 0x27943cb806b03a6 0x117c3d285fb0f1e 0xf1c4c185f90f3e)) (q (w 0x267e2fc89e50f2e 0x27a61a5835f0469 0x108a4b6c4e112d9 0x8d40128555008a) (w 0x5a40b380d50806 0x25b44f4817f02f6 0x942e0816c93d7 0x27ac052809f0806))))) (q (q (q (q (w 0x2e44c1816d92da 0x6c41d8899f04de 0x1e5c1e3879d00d6 0x95a4cfc5f913ca) (w 0x35411a80250086 0x179c0bf817b0b86 0x11ac2098415017a 0x9bc05c89e902da)) (q (w 0xe1205ec96d0362 0x5b60ca818f0642 0x187430d44158212 0x18761da89288c37) (w 0x264a4f7c32b05d9 0x87c28982490b16 0x1e924c9c1c50a22 0xae42ff878f131e))) (q (q (w 0xc741cd8604931f 0x126416685a70646 0x71c2d789fb804a 0x106411a8513041e) (w 0x6c41d889bf0aa6 0x27ec11a49fd80d6 0x83c0e081c70b5e 0x263c4fe851113f7)) (q (w 0x6c41d889930f16 0x13543ce806b03a6 0x27fe3c687950f46 0x1664500c97f0b9d) (w 0x187c36f874f090a 0x1bc10883e30d8a 0x1e8c26a83bf13fe 0x263c4fd49ff8f2a)))) (q (q (q (w 0xed430e878b0a26 0x74c0d883b113fe 0x1e8c26a879d00d6 0x3d24ffc78d0f2a) (w 0x18cc31d811b0002 0x1b3c368860b0c1e 0x167423a83f105fa 0x22e4242848b09d2)) (q (w 0x188434887590dc2 0x173c3a687530c52 0xdac2da861d0a72 0x1e3c3d2878b0b22) (w 0x1d9c2ff898f055e 0x114422f84610f3e 0x1e344ff844f08b2 0x14640e981e703c6))) (q (q (w 0x13543cb87910f36 0x8d217ec7950f46 0xba417383810496 0x89a30ec2c3116a) (w 0xe4c1b3836d0506 0x18743c58335071e 0x19fc4e684ff0276 0x1b5c30786190e46)) (q (w 0x11cc07283f10da2 0x1e143ce84850916 0x15bc26a87910f36 0x1ab43d285ff0f1e) (w 0x3f401246198eba 0xb0c17381050c77 0x19fe19583350f16 0x17144e6c2c90b4d))))))) (q (q (q (q (q (q (w 0x1524201823508f6 0x1e741da850f0a8e 0x116422886188b8b 0x1884370874f0c3e) (w 0x1e3c33f85d30ea6 0x13543d285b50bfe 0x1e2c09d861c8c33 0xf8c1f0820105b2)) (q (w 0x122c2ce80e50c32 0x1a2437085c5090a 0x1d4c30f86210d8a 0x7cc33f85d30e9e) (w 0x1ac0d883bf0762 0x13543cb83c70f3a 0x279417e87890f2a 0x1e942da85ff0f1e))) (q (q (w 0xbea100c99f0f46 0x17ca2e2c6931336 0x1a54310875f0ac2 0x18664d982f509de) (w 0x121424383b901e9 0x1c8c30c859d0582 0x19e4305860f0c66 0x90c19782270cee)) (q (w 0x1b7c3a785cf0ba6 0x18661b585b509aa 0xdac30c861f0b89 0x9b40f6878d131e) (w 0x1e94100825904de 0x74c2b785ff0f1e 0x1e8c26a879b0f0a 0x16ba100c99f0f2a)))) (q (q (q (w 0x9b42e2c195093e 0x27943cb861984de 0x1a560e6897e8cff 0xf841da81cd0a25) (w 0x173c3a7861f0d8a 0xb2401282350d2a 0x1e741df83b10596 0x263e1be83048d2b)) (q (w 0x16d42d7849f0d2a 0x1e8c26a87a50c0a 0x121234ac79f08be 0x1a540f949ff9372) (w 0x8043cf85270cfe 0x1e543cb806b0362 0x27944cf82fd0f12 0xbf6464874c8403))) (q (q (w 0x140c2e785710be1 0x188437f874d0ebe 0x124437486ed0c52 0x1a5638486f08cff) (w 0x280e248899f8d32 0x944a2c0fd1289 0x257a503c8b7140b 0xb2411a4a0981fa)) (q (w 0x2836082895e9417 0x14142e983891171 0x283e37f874d0ebe 0x1ba437686290c42) (w 0x13542da84710922 0x284e1b589f89423 0xf3c50ac49d0b5d 0x804220806b0762))))) (q (q (q (q (w 0x285e2e085a68403 0x170c20185550469 0x27a42f485e50b82 0xed4289455592da) (w 0x286e2da85d29433 0x16aa50ec45f0a0d 0x24741c742018402 0x1212510c505143f)) (q (w 0xec41e74a238b3a 0x18843a985ce944b 0x1dc2513c4870dc2 0x11c42484a29818e) (w 0x26364c685d29457 0xb6c516c921071d 0x28c622f8508945f 0xf3a519c48d0965))) (q (q (w 0xcd44bd4a358882 0xbe251bc2b9033a 0x59c11a499f933e 0x28ee38486ca9473) (w 0x82c1f38a3d8ce6 0x28fe145852708be 0x1932520c9a105b1 0x290e0a7864d8c4e)) (q (w 0xe8c1d083531205 0x291e2328506948b 0x122c524c9230ea5 0x144c29c83b50b9e) (w 0x16642434a4b8a22 0x18943a986e50ba6 0x1b96344868d0c42 0x184c526c6110021)))) (q (q (q (w 0x166c0da8a4a949f 0x294637282db05c2 0x295626a8a53866a 0x295e31086e1090d) (w 0x174c16d87530b3a 0x277c1f14a598dca 0x6d428b4a5b8916 0x24144ed4a5d8a72)) (q (w 0x2986238848714bf 0x1b7c16e859d090d 0x22cc0a74a638d0e 0x29960cd85089167) (w 0x642533c3b5117d 0x1fc0a64a6982ce 0x374070819694d7 0xbd2536c5c70b4e))) (q (q (w 0x188434886e11446 0x288e3a687530c52 0x164402384110779 0x11ec4cb4a6f8a22) (w 0x151c11a840314e3 0x143a539c5330a92 0xcd452c4a7594de 0x1a043944a5981e2)) (q (w 0x113c29c859094ef 0x29ee28485cf14f3 0x187c31087010ea6 0x29f626a86df0dc2) (w 0x29fe37f874d14f5 0x1d243064a8189aa 0x14b42b080110e46 0x17cc0d5810f09de)))))) (q (q (q (q (q (w 0x2a0e17a82fb1256 0x1d3c542c40d0b9d 0x1ab4369861f07e2 0x184427483910c26) (w 0x17d4112825f0abe 0x1d6454180110be6 0x2a04243862901de 0x67426a85b514fa)) (q (w 0x42c08783a70ade 0xbd42ce81ab05f6 0x184607289f6844b 0x162c0f9820f0a2d) (w 0x74c0d8822504ce 0xed42e483870c0a 0x9e41c8422585de 0x1502309c6ab1502))) (q (q (w 0xfc4367860b0e36 0x103427484ef13ef 0x173c28283370a56 0x18943a787070ba6) (w 0xe4435686b30c3e 0x2a061d384d50b6a 0x18943a7870714f5 0x135435686b30c3e)) (q (w 0x18ee021863a8e0f 0x1f8a502c1cf1409 0x79c1ed83dd0412 0x144c0da8a050ffe) (w 0x187c33687010a12 0x26e429c85cf0e9e 0x9e4383838f0656 0x18a434882251502)))) (q (q (q (w 0x6740e981b10c26 0x17241c386050ade 0x16d426a8a59076a 0x7b45058304844b) (w 0x8243f246138362 0x1ffc0e283db07ba 0x19b438085090c26 0x6d42e7874f0c3e)) (q (w 0x144c2998539093e 0x74c28785490b5e 0xd8c1b583b509aa 0x1ac1d88a59044a) (w 0x67426a85b50a32 0x8962e483870c0a 0x7b430982ff14e5 0xf6e29985490362))) (q (q (w 0x122c16280f10ffd 0x15245398a7d046a 0x1c1e41384d50b16 0x143c288820f14dd) (w 0x1c1e0d881e30e0e 0x2816137826d0329 0xec43838a6f83e6 0x16d428c806b0362)) (q (w 0x83c0f94707878e 0x14e42888a7504ce 0x1c1c1b58a230b9e 0x1ac0e981b10762) (w 0x67426a85b50a32 0x1c1e2e483870c0a 0xef41fb83f9139d 0x143c2888047004a))))) (q (q (q (q (w 0x1c1c511c3db139f 0x16bc24e849f0932 0xf1c03581b10762 0x8942e483870c0a) (w 0x1c1e16182e4844b 0x169a457c8af0cdd 0x184c1648a738646 0x29ee0f681b1046a)) (q (w 0x1a6a33ac6270ce9 0x26a41f1469b8c4e 0xb1c0124a7d8a12 0x2a1e17388b71503) (w 0x802544c1e30469 0xf92112c5ab044a 0x1f8c40880850a4e 0x292c30f80f10d8a))) (q (q (w 0x29ec2e7824f0e9e 0x273c299853907b6 0xec423785af093e 0x172403581b1077e) (w 0x2a2e0f383c70b6a 0x16bc24f8499139d 0x173c29c8a8d8762 0x121437086210ea6)) (q (w 0x172403581b11516 0x149c1f34a8b8b6a 0x2a460428a8f88be 0x93c24f849914f5) (w 0x143c28985af0a66 0x2a2e26a8a8b076a 0x8d4549c16702f5 0x167416f832b1312)))) (q (q (q (w 0x26f4243841d0842 0x20643ff85ff01e2 0x93c0da85330362 0x24e254ac50f0a26) (w 0x9bc51c493981e2 0x240c0d881950322 0x200251cc1b10c0a 0x2a5449c8a390bfe)) (q (w 0x1d4c31086890dc2 0x14e40da824f0b9e 0x172428785130a66 0xef2344c4d50b6a) (w 0x144410f84190122 0x7cc3b6829f0382 0x28e428482290336 0x204422f880f0362))) (q (q (w 0x16740a182f8901f 0x1b1c242848b07c6 0x187c31086910dbe 0x1bfc38087030c52) (w 0x17fc408845f101e 0x74c1df83b11002 0xed426a85c900d6 0x189c347480f8d12)) (q (w 0x6d437389390d1f 0x203c0788a4b0916 0x1a241da84d50b6a 0x1f9415580c8901f) (w 0x214208841b0ede 0x296c1de819b00de 0x292c22f804712ba 0x1ffc2ff80f11052)))))))) (q (q (q (q (q (q (q (w 0x1a241da880f1032 0xec42d7849d093e 0x1a2626a85b5077e 0xe6a407c45f14b5) (w 0x2a2c3444a398556 0x1a2611285ab0402 0xbb417381cf1501 0x171624e85c49503)) (q (w 0x7cc136826f0b5e 0x1c1a545c06b0362 0x29ec1ca8a958396 0x10641de4a97916a) (w 0x264c28885130076 0x2a340f94a99838a 0xfdc2d385c7045e 0x941de847d058e))) (q (q (w 0xec42878511008e 0x2a2a54dc06b0362 0x143424580e513b2 0x188437081f5076a) (w 0x135429c85cf0ea6 0x4cc0cb4a8b8b6a 0x9b426085c7098e 0x6c40f9822f04de)) (q (w 0x4d453d44c18b92 0x11f416385a70982 0x144c0e581cf004a 0x2a2c3f344c18362) (w 0x7cc11485570bfe 0x106424580e513b2 0x1b8426083b50a1a 0x2a642e787530c42)))) (q (q (q (w 0x6c41d885330a72 0x16ac26a85c900d6 0x89634482250b6a 0x7141de83f91535) (w 0x13062878511008e 0x17241d88689044a 0x13061d884c0844b 0x38a344c45f14c9)) (q (w 0x53c0a680e50212 0x2114201819d098e 0x2a3c45385ff0a8e 0x191436287fd010a) (w 0x16cc2e7874f0c3e 0x9423e82c70b4e 0x6c41df83b1039e 0x131e29c853300d6))) (q (q (w 0x2143c1846114f9 0x21143fe80c3033a 0x99c2ab85ff0b12 0x27640f9822904de) (w 0xef401d80450082 0x131c28983b50832 0xec426085331532 0x172403581b1077e)) (q (w 0x144c0da8a628983 0x203c36283b50c3e 0x21142ff88a7151e 0x205c04280f114aa) (w 0x2042263c4d50ffa 0x203e0428801147e 0x166c52ac6e505b5 0x296652c833501e2))))) (q (q (q (q (w 0xed452d806f13f9 0x27f61df85110a26 0x205c26a8a591089 0x169c191839a94c7) (w 0xcac0128235059a 0x29540e3820f0382 0xae422f849913fa 0x20bc45385af01e2)) (q (w 0x298c2ff88a1102e 0x130426381e703c6 0x6c41df83b1044a 0x17241e3820100d6) (w 0xf82107c5ab09aa 0x19ec113422588be 0x121c2cc85ce8983 0x289a263c6dd0e9a))) (q (q (w 0xfc233dc59b0b3a 0xd0411a49fd8da6 0xd641a3823494ab 0x1752532ca8714c7) (w 0x16642e94a7d920e 0x187c36f874f090a 0x1cc639987309517 0x17e44534a9b8e0a)) (q (w 0x168c1754a9d915a 0x21451f4a9f9292 0xef401d89be9543 0x2a8e28885130832) (w 0x8d4552c47d13e5 0x2a9e0e381c1004a 0x1042d3832502f9 0x100c1de847b008a)))) (q (q (q (w 0x175c2a8854f046a 0x144428985df0bba 0x2a843fe81e3154e 0xec44848a9d1142) (w 0x1ac0e981b1077e 0x1912554c8ad078e 0x16aa555c6870ea2 0x19d41044aa99552)) (q (w 0x2142938a8f0d9a 0xb72556c7e7107e 0x187c34386df12de 0x3c40a786450d0f) (w 0x1cda557c085101e 0x189e35a85810c4e 0x29ba558c04305cd 0xe404d4a6f8362))) (q (q (w 0x2fc23689ea9567 0x93412287f50762 0x29bc0f68a7b017a 0xefc5568aa10fea) (w 0x17ec0da81d30362 0x1264559849d0bf2 0xf1c2d585af093e 0x11b61d8806b0402)) (q (w 0x169a4f5c24b05cd 0x29ec2eb81f312f2 0x11c0e6850f039e 0x26e24bcc1b1002a) (w 0x6d40e88aaf049e 0x176407e82e694df 0x9453782c70b4e 0x1fdc44a819d12f2)))))) (q (q (q (q (q (w 0xefc1d8846d107e 0x80403581d30362 0x127c2d585f90bf6 0x8d2236c5af0932) (w 0x25e60df82c713e2 0xfe429983bd0a1d 0x1ac0d883b1154e 0x11b623681c703c6)) (q (w 0x16aa4f8c0f105b9 0x2a9e41f8a6f8bf2 0xe440378279043d 0x18a432186ab029e) (w 0xdac15c89870d22 0x20a2557c19d01e2 0x74c5538aaf14de 0x83c55481e708da))) (q (q (w 0x29bc4084aa78402 0x16aa553caa7155f 0xcac1724ab58bf6 0x1abc4c3838f056e) (w 0x191c31486210d22 0x2a1a55bc36b0c86 0x169a55cc0e506ba 0xa8411a85c3058a)) (q (w 0x1bc040821f0efa 0x67455b8ab9029e 0x20fc44a88290932 0x2a9c2d585f90b5e) (w 0x1ac0e981b10762 0x11b4100820f1552 0x2a9e55a81e303ce 0x2ae617285d90b4d)))) (q (q (q (w 0xd6c4bd88270469 0x209e0e981b10656 0x2aee54380450a25 0x1ac0d883b1104e) (w 0x8d41508770957b 0x87c55e883d0102 0xf8a55ec1b100de 0x188c364845f1432)) (q (w 0x2af455fc14f0c92 0xd6c55d4abd877e 0x2aee1d8883d046a 0x209c55e80e5150d) (w 0x1ac0d883b11576 0x20f40e48234904f 0xb140128827033a 0xec455c82b7058e))) (q (q (w 0x5b20e4c06b0362 0x1ccc36440bd817a 0xb3a55dc649104f 0x175c28840df81be) (w 0x2b060518256957b 0x13242d383250469 0x100c2ee85d70aa2 0xec403589f50a22)) (q (w 0x6424fac1b103c6 0x14dc1c285a701be 0x78c0e489f50466 0x53a0e4c1b103ce) (w 0x12640e442339576 0xf1c2d7849d093e 0x27b420141c9956a 0x2b0e4ef848893eb))))) (q (q (q (q (w 0x261c562c59b1255 0x18a4563c6910eb2 0x67428386ff1593 0x2a9c23681c89597) (w 0x16ac100820f1552 0xdac4cd88d28393 0x2a9e04f817e9337 0x9414781050ed6)) (q (w 0x127c2508133130a 0x266c3f1835d032a 0xefc1d8819d1542 0x41415b82ea8943) (w 0x364084802505f2 0xec41ae8193032a 0x43c1b788de81b3 0x6e40a582f50216))) (q (q (w 0x36440780f10572 0x1924339820b050a 0x18a431186250d22 0x2a3c36186c90d96) (w 0x1f9c5568527010a 0x12843d988311076 0x1f9206cc56f077e 0x362250c8191542)) (q (w 0x9b406cc3b112da 0xbbc0f9823104de 0x188e0e9806b0362 0x25b43b5c5510bcd) (w 0x29ec55e83b10fea 0x15542d7849f0932 0x7b44f483b1078e 0x74c55081b10fea)))) (q (q (q (w 0x11ec4fa4555877e 0x2b2c27280d8901f 0x7cc250826f04da 0xefc55087f50aaa) (w 0xf1c03581d30362 0x285431140d988be 0x12861df81d30942 0xec020846b0191)) (q (w 0x1dc428989ed077a 0x2afc105819b04f2 0x149c2b783b101e2 0x2a3c36586250ce6) (w 0x15561df87e7010a 0x16ac2d784991571 0x12842aa88010586 0x2aa41e381d301b2))) (q (q (w 0x7242368201041e 0x2141198a8e81b3 0x36655a80d88467 0x53c250c8b10a11) (w 0x188e2a885108aab 0x1fd628983b50911 0x17e444a862314f5 0x22544fa496d8b56)) (q (w 0x11ec24c85a90bf2 0x127c4b648958762 0x22561e388950b5e 0x3c44fc88cf029d) (w 0x3944f7897a92db 0x2adc55c814f056e 0xdac042896d1022 0x20fc41487f7033a))))))) (q (q (q (q (q (q (w 0x74c2d585fb0bf2 0x266e0dc88de930b 0x72406c88951309 0x8041078aa908da) (w 0x27be2cd85f4930b 0x3bc08784cd136d 0x53c0a6850501d2 0x2b1c31486430dfe)) (q (w 0x674565845908a2 0xbec467814c93eb 0x8c44078984919f 0x72406c889503e6) (w 0x1ac0d883b108da 0x3544e840d9878e 0x9c012847d02e2 0x9bc1368a83032e))) (q (q (w 0xb042cd81b104b2 0x74c17d8109130e 0x245c32240d586d6 0x12120e4c48902e3) (w 0x2a640f9423189a6 0x139440a80d508db 0x1a443ac8ac713f2 0x218444e81d30362)) (q (w 0x42407c82d06d6 0x1842304c60b0c12 0xae440a860b856e 0x21454c87fa8c23) (w 0xae440a8611029e 0x5a40cb4611913a 0x27d40a684e50212 0x100c042826f04da)))) (q (q (q (w 0x2a642a387fb03e6 0x226c0e981b114ea 0x67443087db113a 0x225603583b1105a) (w 0x2140da821f0ff5 0x20544b689f100de 0xdac0ce81d3112a 0xe3c13c8611105a)) (q (w 0x190c34286ab0722 0x1ac1d8880f0c52 0x67445283c70a32 0x16ac554882d06d6) (w 0x12640d88a228c23 0xec430885af093e 0x184645283c700d6 0x210c407c5ff0b55))) (q (q (w 0x18464528611112b 0x8d4481816f0321 0x2a8c0e381c1004a 0x227403581b10762) (w 0x12740f186110ade 0x7ca4b6c5af093e 0x16bc24e896d0c32 0x16aa30cc06b0362)) (q (w 0x15bc30c896d8c0a 0xdf41cd46198c22 0x29ec4e78253130b 0x9e42d7849f0932) (w 0x1b2c31286730416 0x149c0428a8f1086 0x18640f387fb1542 0x83c06c889d0c22))))) (q (q (q (q (w 0x74c0d883bf0762 0x121a06cc20100d6 0xb9a107c61f0dbe 0xb0c53187070c76) (w 0x186639986708c23 0x239c24a463b8c92 0x19c6238811311c6 0x125206cc0d913c5)) (q (w 0x274615c89cf933e 0x27c24fac4ed1421 0x173c33d87570d1e 0x18460f686108cf7) (w 0x284624381710291 0x28560d381ab13e1 0x7ca308c1b10c21 0x532511c1b114ca))) (q (q (w 0x5a42014a65821e 0x191e3a286469507 0xb241944aa98d5e 0x28245068024955b) (w 0x2ade23889da9413 0x29da55ec59b0be1 0x17d4132856106ce 0xa144cd4abf8be2)) (q (w 0x824085810f06de 0x19cc17c82f50416 0x1b2c31486250d22 0x2142938a8f0d86) (w 0x2a843f6499b8572 0xcac5034acb83ce 0x92566c6ab071e 0xadc55c89790386)))) (q (q (q (w 0x2b343148691130e 0x126455087ed03c6 0xec4493836b10d2 0x1ac0e981b1077e) (w 0x17e4438887710de 0x16ac2fd8835033a 0x25e62d7820101b2 0xec44bc8a09103d)) (q (w 0x25e606c806b0362 0x21c40e983bf1595 0x16ac2fd88350bf2 0x2f2504c20101b2) (w 0x127c14587ed03c6 0x21a449983c7093a 0x282440f89270572 0x6742d78979100e))) (q (q (w 0x21bc41a887710e2 0x1ac0e983bf0762 0x17e42fd80d90402 0x175c4e640bd8b56) (w 0x117c43f4933846a 0x78c4e18a8692f3 0xb0c4e44a098362 0x924e4c1b103e6)) (q (w 0x167417c4ab9839e 0x2b2e34886e9092a 0x2b2a566c0850299 0xdac4c64acb8226) (w 0x298c503498d8b6a 0x2a82503c1b103c6 0x13bc2b04acf877e 0x18a43ac8ac70be6)))))) (q (q (q (q (q (w 0x19e4307872314fe 0x263419b832f044e 0x21c443b85b506d6 0x1efc28c81d3159e) (w 0x2f406c887510da 0x352307c201033a 0x1a443ac8ac709ca 0x356437884703a6)) (q (w 0x5fc0bc80a51505 0x39419582890eea 0x1aac0a7838f0722 0x21406a86290c86) (w 0x249c1b58869078e 0x74c1df856f10ee 0x132c100819d017a 0x7cc12c82670c1e))) (q (q (w 0x207c50387ed0362 0xec4035886f0c22 0x2a8443840d581b2 0xec450387ed01aa) (w 0x80403581d3077e 0x2a4206ac0d910de 0x17fc43883bf0d86 0x1fb42d580d5106a)) (q (w 0x183e10080d903c6 0x9bc2d785c510d1 0x18a456580d904da 0xefc0f6881f0c1e) (w 0x171606c820103a6 0x7ca307c86f1531 0x127c24c860f152e 0x1ac0d883b110d2)))) (q (q (q (w 0x35441a85af10de 0x171406c80bd0b56 0x53a06ac5af1466 0x1140bf45c581da) (w 0xef419584cb0142 0x10642e885cf0aae 0x1dd454685130a72 0x82410581b5051a)) (q (w 0x189440f874f0ce6 0x1b2c2da899b0c3e 0x2a3c29388770d8a 0x1efc1df83b10ade) (w 0x21d4437886d108e 0xec453a40a1810a 0x53408483da8c1f 0x17443a7861f0c8a))) (q (q (w 0x20d419a80850a72 0xf6e43b85b50bfe 0x188433789a10409 0x183c13c83930d5e) (w 0xcd451b881f07b6 0x17fc41a8877033a 0xec404280a110e2 0x146403581d30362)) (q (w 0x16ac06a88070402 0x21a41e380bd10ea 0x21da050c0d913ca 0xf6e2ff8835146e) (w 0x6c41d889fb1545 0x207c1ed886f00d6 0x79c0f181d310ea 0x279443480a10fda))))) (q (q (q (q (w 0x36410088070b56 0xbe2050c0d5017a 0x25e205ec2f51396 0x243428340d5878e) (w 0x80655d814c81b3 0x276a1edc2a90189 0x8ac2e3460f921a 0x18462d0853714f6)) (q (w 0x1c2a30fc085029d 0x29423546219486 0x1422312c0bf018e 0xed44e34629923a) (w 0x1f8c145852707c2 0x1ffc3ad81e70d86 0x276c22f89270dd2 0x11c44088801102e))) (q (q (w 0x205440485f90bf6 0x12bc1df81d3100e 0x1dba337c0a10b5e 0x28fc0378083018e) (w 0x249c41487e50d97 0x20c06387828e9f 0x1ff43acca3f00de 0x1dda3a7c74f153a)) (q (w 0x28fc0378083018e 0x12bc3a787ef10fe 0x20c514474f8bf2 0x1d6c3618a8f00de) (w 0x20dc41f8ab70dd2 0x1d3c41a89090fce 0x28244e4826703da 0xefc0e985f90bf6)))) (q (q (q (w 0xf3c222843907fe 0x6c447885af095e 0x1d3e1d880a100d6 0x2a640f9834f1311) (w 0x1e024bcc1b11086 0x28fc0378083018e 0x74c0f987fb04ce 0xefc4bc8a990362)) (q (w 0x210a4bcc06b0762 0x229454e85ff124e 0xefc0e9882d12f2 0x169c090848092f3) (w 0x8d418c831d116a 0x7b44ec82e70496 0x1d3c44189790586 0x10e4222866f11e2))) (q (q (w 0x12bc1e783ff07fa 0x1ac1d881b10b5e 0x1202337c5ab0142 0x232c547474f81c2) (w 0x117c06c4979956e 0x13b440f8829156e 0xc9c27181789337 0x20fa4d0c5c3063a)) (q (w 0x24243f3883712f2 0x25e62fd85f9106a 0x2844e4c4af0b5d 0x2adc22f8a9c9397) (w 0x27ee36286eb07c2 0x28fc3a180751499 0xfc44848a9d0da6 0x134c07580f3156e))))))))) (q (q (q (q (q (q (q (q (w 0x121424486ef099a 0x1d4436486df0e66 0x1b2623889fb07c2 0x1bc072812702ad) (w 0x1b0c36e83e30912 0x2a7455b86e90eb6 0x21843ed86c90a4e 0x169a36fc4711136)) (q (w 0x5402184811342 0x152411a81d10592 0xed44de850f0a26 0xefc0d881d30dbe) (w 0x7b433782d10762 0x79c3fd88830142 0x31c04781d08dbf 0x143c289858b0a92))) (q (q (w 0x268604780c08b17 0x22942c583bd0082 0x1b7c230845f0f02 0xff41f982d10362) (w 0xf3c21284450872 0x79c4e5806b0762 0x24ca2c5c66f0142 0x5428886230902)) (q (w 0x169a36fc3bd008e 0xb2400a89338902 0x175c2a8823503a2 0x1b7e36f850f0a26) (w 0x7b416881b10b16 0xec41e783fd07e6 0x19bc0f389cb00d6 0x162c36f88748b17)))) (q (q (q (w 0x272c1e783f307fa 0xb4403583b10362 0x16ac33781e703da 0x1b7e4e483ce8b17) (w 0x1ac1d8858b07fe 0x249c3f7458b8142 0x249c41447ef8fca 0x23e406049fb90fe)) (q (w 0x1dbc47cc16d012a 0x74c493899b033e 0xe1c1d883bf0362 0x67c47c87769337) (w 0x25406348f9870e 0xe4413c828f0eee 0x1a443ad86ab11f2 0x266c410836b1426))) (q (q (w 0x111421c84410362 0x27ec03583b1079e 0x16ac2fc81d3077e 0x162c33780a103c6) (w 0x249c36546919396 0x271c02083bc8d97 0x1bc04187770186 0x1b2c06a8a3f0a4e)) (q (w 0xec41df89fb0516 0x356222843907e6 0x3542cac5f90b29 0x1a440f987ef04ce) (w 0x14641df81b103a6 0x272c1e784390b16 0x74206ac06b0762 0xed40618513007e))))) (q (q (q (q (w 0x1bc04186c90ee2 0x6c40e98979106a 0x1ecc41b81f505a2 0x149c2fd883b1062) (w 0xefc2fd883f08be 0xf3c2228439084a 0x7cc13382290762 0x16ac03581b103ea)) (q (w 0x7d40f982670b2a 0xec41e784390362 0x5ac499459580d6 0x179c2a88235064a) (w 0x1c3c285859f0b66 0x5e41f886d30e86 0x133426989e91316 0x1bfc39f85030996))) (q (q (w 0x1ba4378875b0e12 0x117c15c8471156e 0x20fc41a84ed03c6 0x1ecc418883b1032) (w 0x17e42fd88370fce 0x6c406a85950b56 0x19bc0508519077e 0x10941fe83ff0b16)) (q (w 0x1ac1d889cb079e 0x2f615c80bc81ab 0x1c2437884150929 0x20bc1df80bd0d32) (w 0x78c43b888508e2 0x2f62c5866f03a6 0x7cc3fe82670eb1 0x17ec4848a9d017a)))) (q (q (q (w 0x162c1df81b103a6 0xf3c22284390882 0x3542d5806b0762 0x94c2ab40bd9396) (w 0x11c020851102fe 0x138c4de898b077a 0x12bc1e783f307fa 0x22741d885ff0b5e)) (q (w 0x249c4e4888281ab 0x6c40e980d51086 0x356416806b077e 0x22b220ac1650319) (w 0x2f42c580a101aa 0x17fc45340bd8b56 0x28b416c40d5908a 0x59417f89328b17))) (q (q (w 0x18441d8818f132a 0xff4308c4450b2b 0xec42d784af079e 0x2f42e480a100d6) (w 0x171c3a785a68cdf 0x26540c7832101be 0xff422286918762 0x12bc43e86c9879e)) (q (w 0x172403583b10362 0x19bc365c5af05a2 0x2f405084e509da 0x272451a86ca8da7) (w 0x29da365c06b0762 0x9942cf8561035a 0x15c419882d30856 0x17c445c852b0486)))))) (q (q (q (q (q (w 0x1cfc2e785d30a06 0x1c243a686ff0ebe 0x1bb4378875b0e8a 0x11c455b8a610dd2) (w 0xf3a374c4d50b6a 0x19bc2d78441095e 0xefc36986e90d96 0x2f4050806b0762)) (q (w 0xff422086108cdf 0xec42d784af079e 0x2f42e480a100d6 0x21bc25786c88c23) (w 0x1ac1d881b10b5e 0xec436f46c985a2 0x1844364844100d6 0x19bc05e85c90142))) (q (q (w 0x19be16789c08c23 0xc9e19383250b4d 0xc9c0c9831f14e5 0x19be08f84810cde) (w 0x19ba364c4ed0dd1 0xf3c1fe8445024e 0xec40d885af095e 0x2f42e480a100d6)) (q (w 0x28d2337c61105a2 0x128e03583b10946 0x19bc1ff8129079d 0x1ac1d886110946) (w 0xce42e844a38142 0x42434846118a7a 0xefc0d881d3139e 0x11c445082d10b92)))) (q (q (q (w 0x20bc15c8877110a 0x172409385948cdf 0x1a4603781568b2b 0x110422285950cdd) (w 0x16bc25783cf07fa 0x28403583b10946 0x27c4d044a3817a 0xc6e18d83608b2b)) (q (w 0x63a1b0c26f0171 0xa241c9466f82ca 0xefc4fa88168d97 0x272c4048807017a) (w 0x13b433f46d38946 0x17fc40b88110b6a 0x135423886d31002 0x2f41df8809100e))) (q (q (w 0x7ca251c9cb0946 0x9b41be8395150e 0xe5603583b10362 0x19fe1a789891445) (w 0x18141ca8195024e 0x6c447885c90ade 0xf3c222844107fe 0x3521cac06b0762)) (q (w 0xefc238839513ba 0x23c433f40d589aa 0xe561d8806b0362 0xb9c1a6c34d14a9) (w 0x20dc1ca82c303da 0xffc0d888f101aa 0xec405084a3079e 0x35605e806b1396))))) (q (q (q (q (w 0x7ca1cac1cf05d1 0x2a1c17382c31312 0xec403581b111e2 0x128c06a8835069e) (w 0x249c43b40d58142 0x298c0e981ed103e 0xf3c1ff83bf0362 0x21a406a806b0762)) (q (w 0x2a0233fc4a31396 0x260441046d38362 0x1b842428471110a 0x144c3a983b50e8a) (w 0x18142c885390baa 0xe1c2e482b705c6 0x2ae417442e38656 0x7b41718a6d11e2))) (q (q (w 0x74c117826704da 0x19fc26a844507fa 0x110421c80d50da6 0x23c44e583cf07fe) (w 0x172425180a10362 0x2f41d8806b0a32 0x184c06e848081ab 0x8d418e83190b4e)) (q (w 0x6c416189d90496 0x1b4c06a846d0762 0x23c41e783ff07fa 0xec40d889cb0946) (w 0x2f42e480a100d6 0x24c417d40a18b56 0x106428840bd8722 0x28f41f240d58a26)))) (q (q (q (w 0xf3e050889085c7 0xffe2ea8a490909 0x174a236c1270609 0x18ec0a744a39492) (w 0x19fe04285270416 0x82a369c3c70965 0x1b8629386df810a 0x1ba61a68a950469)) (q (w 0x178c2d1824505c9 0x128c24346ed8492 0x1bc649d857e8947 0x1c1a3a7c9df07d1) (w 0x217a3acc2c31562 0x241424347ef839e 0xd4c11a486f9176 0xdec374487d8686))) (q (q (w 0xc1a374c30306ee 0x15b244ec06900d6 0x9340bf48f18886 0x241646583e491f3) (w 0x15fa493c7450e5d 0xa9c48149338e56 0x14924bcc39d0746 0x262e2ac8989877e)) (q (w 0x266e0ae803702b5 0x1b1a4d0c10105d9 0xa9448146c7924e 0x8d2493c39d0746) (w 0xe8c1bb837b054e 0xefc29049c1873a 0xc0a4e5c1d3138f 0x59c19449dd83da))))))) (q (q (q (q (q (q (w 0xdc01c82ec93f7 0x28262a285e2940f 0x14824a8c26912a1 0xb144a84a2380be) (w 0x28a61d182e705da 0x28b62e788fb0b01 0x42519c46307d1 0x16d4516461b8c36)) (q (w 0x28de1248514946b 0x1e0a51fc08307d1 0x652521c8a7051a 0x9c41814a49815e) (w 0x22d41368306949b 0x24b42fb4a558586 0x27ae4f582e894c3 0x29b614582890ef9))) (q (q (w 0x1ad2539c31d0b4d 0x99c18446b58d6e 0x29d601f817e8d6f 0x187253bc2450565) (w 0xa343cf461d94aa 0xa3445247678ece 0xa344384a7b8f02 0x240c1d04a7f8eea)) (q (w 0x2a0e03383029503 0x8d2543c3d50911 0xe82546c355068a 0x21ba35bc37b0d6e) (w 0xdf4184486f88e2 0x1dc4146883e952f 0x2a862da85f29533 0x28a42d185330bc5)))) (q (q (q (w 0x28a61a8839d05ce 0xd82470c44b11c1 0x6cc167406380c6 0xd8629b85c6859f) (w 0xef2240c3b30901 0x6c40f943bd875e 0x14de29a856c83e7 0x7422abc5330aad)) (q (w 0xc9406f41d1835e 0xc960d7895081bf 0x231a2b6c53511e1 0x14ac2a145c78202) (w 0x150629585408a87 0x76a0eec1a903b9 0xea41e241db8352 0x158e2968562878b))) (q (q (w 0x142a2b0c52d0ac1 0x69c0dd450b8a5e 0x6f60d381bc8377 0x26fa1adc35b0dd9) (w 0x13cc21846ed8a66 0x231e0d388de8863 0x4230bc6170021 0x1854008460d8c1a)) (q (w 0x185633b82268023 0x89a33bc679044d 0x1a7418b42278cfa 0x19e636783f0862f) (w 0xfc233ec6d107e1 0x1b5c1f8469d8daa 0xfc636c83f08d9f 0x12f221bc6db086d))))) (q (q (q (q (w 0x1bd425e46d18dee 0x1b56387850a897b 0x142a36bc7110a15 0x1cec2cf450b8e1a) (w 0x1b6e39e859e8db3 0x167a37ac7410b3d 0x1d2c2df459f8e7e 0x10de3ad84368b7f)) (q (w 0x1b6218bc751062d 0x1ccc31846d98ea2 0x1b6e3a286da8c63 0x1b42325c7090c95) (w 0x1d1c35c46d18e12 0x1bde3a387208d73 0x19e230ac7470c29 0x1d2430646798e8e))) (q (q (w 0x19de3a486768c1b 0x142a33ec7490cf9 0x1d0c31a450b8e92 0x197e3a1865e8c6b) (w 0x1af2332c7430cc9 0x1d0c38a46bd8e86 0x1b563a186d48e13 0x89a008c7250021)) (q (w 0x1c9434e42278e4a 0x18e637e86388d3b 0x1962327c6fd0c9d 0x1bf435f46598dfa) (w 0x1bee37e86fa8d7f 0x1b3a30bc6fd0c2d 0x1aa432846cf8dfa 0x19a635486688ca3)))) (q (q (q (w 0x9232dc6a90cb5 0xecc01243fb87f6 0xebe1d780248767 0x92354c7b90049) (w 0xe9401246fd90ae 0xec61d88024874b 0x921fac3f50049 0x1fac01244018802)) (q (w 0x1c3e42480248e1b 0x92388c8330049 0x219c012471590c6 0x1c9642d80248e43) (w 0x92399c84d0049 0x1e4c012473b903a 0x1cfe42880248e7b 0x100a012c8050049))) (q (q (w 0x1ef420140238046 0x6600c84028e83 0x1d0200fc01f0805 0x6cc06f44038fa2) (w 0x1aa60d286a881bf 0xe9237ec7cf0df9 0x6b436b43a58f76 0x142e0d6850a8daf)) (q (w 0x1c3236ac1ad0da9 0x1f04387470d8f52 0x1c463da87108e1f 0x1c8238ac7dd0e29) (w 0x1f5439247218fc2 0x1cce3e287328e4b 0x1cf239dc7b10e75 0x1f2439f473d8f0e)))))) (q (q (q (q (q (w 0x963d680248e7f 0x217a309c6130611 0x226400c801f0046 0x4ac09083ae8e83) (w 0x1d0e0f385208243 0x1d943a2c69b05ed 0x11e41e18a4e8e8f 0xba23a4c493092e)) (q (w 0x22ea3a5c2c30386 0xdec1d0475191d6 0x1d6e0ce8a308743 0x1e4e1348273017d) (w 0x26da3dcc04305c9 0xfa23dec47508e6 0x5c424547c588be 0x19d41064171829e))) (q (q (w 0x1fae27284ac8fa3 0x254c48b896f05b5 0x1794124894a900b 0xa6411a481d8bd2) (w 0x42c5274833854a 0x21361b1839a9093 0xfc2428c4e912cd 0x58a42bc45508ba)) (q (w 0x168425440cf819e 0x216e16289fa82c7 0x218e1cf88330b86 0x15e2433c28b0725) (w 0x81a46fc52b0a5a 0x279a478c1a9034e 0x252e2e084f508f6 0xb1c23e813301c5)))) (q (q (q (w 0xfc24a8c0fd02ca 0x20cc3bf4967899a 0x18fa44cc7d91132 0x150a4b7c11d0022) (w 0xfc24dbc6cf0e3a 0x243c28249bf89de 0x1334274885113cf 0x2ac616082f69547)) (q (w 0x4ec4c74ab98216 0x2b1e26684849577 0x2b2e26684e90a09 0x245c47988c1090d) (w 0x2b3e28287010dfe 0x1a8a568c26b14ed 0x18da569c33f044e 0x13d43a046378022))) (q (q (w 0x2b5e2538ad589ee 0x6400f80230e21 0x2b6e2cd82f495b3 0x228400c801f0e41) (w 0x2b7e265848695bb 0x2fa570c5390aed 0x11742844ae38146 0x2126087884895cb)) (q (w 0x1bfc34d88f311d1 0x135428448e98e16 0x14c42e8889a95cf 0x1a7c19d4ae98a56) (w 0xdd411386a48677 0x14c42e74375861e 0x16e62dc85d28d4b 0x2bae099813910bd))))) (q (q (q (q (w 0x2bb612e825f0be5 0x2bbe1d583a70909 0x2bc612e825f0bed 0x97412d8adb15d9) (w 0x2b6e16182e684bb 0x270a320c64107e1 0x14d60d8853504e2 0x1a92576c5610be5)) (q (w 0x69c10446a58a56 0x8ec2ea4af38352 0x2bde19785b895eb 0x53a31bc63701ed) (w 0x2bee03c8af981de 0x137257ec3510e0d 0x1a7452786f901d2 0x14b42f844dd93fa))) (q (q (w 0x16f42fa4aff8a62 0x141c21585f09603 0xd9c1c7442b89de 0x18de06686369607) (w 0x2992582c047075d 0x3442434a6580e2 0x15042e740d181d2 0x2bd611e8af4960f)) (q (w 0x18ee0a7863b0419 0x2c12584c3630be9 0x13942554b05835e 0x20f641e8ad89617) (w 0x42456cc3bf1615 0x2c3627785f49617 0x17ca08ec63d0239 0x119c0624b0f8b7a)))) (q (q (q (w 0xf1c2264b118162 0x13dc05884670aca 0x2c4e3948560889b 0x25c2581c32f1605) (w 0x147258ac27b0506 0x2c662b38b1783da 0x141c4d4c9a907d1 0x26ae4d585089637)) (q (w 0x8d258ec4730909 0x2aa40a74b1f8702 0x298653083909643 0x2c8e27084df0e81) (w 0xbda592c5c30bcd 0x2b1646688f3158a 0x2c9e324882707d1 0x25c2594c2b1073d))) (q (q (w 0x27c0624b2b86e2 0x2cbe2e185e2965b 0x148a4f3c9e71171 0xed41f245238ace) (w 0x2cce265817a9663 0x2cd627784e90d9d 0x2cde27784e913f9 0x2b1a59cc9170911)) (q (w 0x8c56e4ac788e6 0x10e423548a19142 0x2cee26a850495bb 0x2cf6153829b0469) (w 0xb9259fc4611635 0x141a5a0c1b3035e 0x2d160a78b439162 0x2d024d4c9a90a05)))))))) (q (q (q (q (q (q (q (w 0x29f41c94b41869e 0x5d253ec3370a7a 0xdac5624b4782d2 0x146c13881f2958b) (w 0x1aac1c84b498a42 0x121a562c36b158a 0xb9a5a5c5051232 0x23cc2f947b98f72)) (q (w 0x2d3e23e83b2969b 0x2d46282890f0be1 0x5fa5a9c5b50be1 0x2bc0624b55814a) (w 0xe0c4ee429d853a 0x2d5e05680be93bb 0x14da5acc90f1171 0x1b041e24b5b887a))) (q (q (w 0x130433281da96bb 0x2d861df84a496bf 0x2d8e1f080730789 0xfa25b2c3bf07c5) (w 0xe9c1f04b6396c6 0x77c1814b678752 0x146c1e7851c96d3 0x2db619a85d096d7)) (q (w 0x16b25b7c0dd0901 0x117c2814b71895e 0x66c230850696e7 0x63c13980b896eb) (w 0x1b643ae4b778322 0x2a3459e83a096f3 0x56a4e0c9c1068a 0x1745114b7b825e)))) (q (q (q (w 0x141448684929447 0x27062fe89c096fb 0x27f22d6c5fb0b59 0x25a42544b7f8782) (w 0x2a6c2844969825e 0x16c0af4b818afe 0x9242f34b8382b6 0x15742de89428493)) (q (w 0x12442fb85f5085e 0xe6a5c2c8c911e6 0x72c17642a5854a 0x15240e58510970f) (w 0x2e2e37f85029713 0x14725c6c5590a35 0x124a5c7c51b0142 0x23c0ab4b919192))) (q (q (w 0x26ec2ea4b9381fe 0x29325cac8d51516 0x7c42904a4d84ea 0xb0c54188b4972f) (w 0xd0c4198a449507 0x434088861a9733 0x1d264fe83f10e92 0x156c1e08431086d)) (q (w 0x249a218c8f31192 0x4141ca44379732 0x2e6e419839a9733 0x2a525cec6c307cd) (w 0x2bd41c94b9f86b2 0x12ec2434af5866e 0x6ac17a4ba18972 0x44c24a4ba38352))))) (q (q (q (q (w 0x2e9e15c82da974b 0x26425d4c9170909 0x13545774bab8126 0x2eb60ce814895df) (w 0x2ebe276836b11d5 0x17dc5d8c559171d 0x2ed634a87631767 0xbb25dbc95705b5)) (q (w 0x93c0e84bb9838a 0x1d163a286f29777 0x179a5dec68f05b5 0x8543f44bbf8a9e) (w 0xe440e981f904f2 0x1bc432836b1426 0x1ad434d864d029e 0x12244ad86e7036a))) (q (q (w 0xe9c1d5819d01e2 0x5fc01a81589783 0x1a1416d4bc381fe 0x11a42cb4bc58e72) (w 0x2f2604a8156978f 0xe425e5c5af10b9 0x16d44954bcd8512 0x2f4641383e4979f)) (q (w 0x167a5e9c2b90db1 0x16d41d683ab0572 0x2f5e34782dc97ab 0x2f662528069094d) (w 0x8961d383a90449 0x2f6e09c83c90955 0x16bc2578bc10f21 0x16ac2fd8831109e)))) (q (q (q (w 0x258c5ea88649783 0xe9c1d580f10912 0x7bc223853697ab 0x12b25eec5210a36) (w 0x29bc4304bdf8272 0x2f8e2a2851097c3 0x2f964f683bd0a25 0x2e925d9c36b1765)) (q (w 0x12225f3c3e51196 0x2fa61d383ab01e2 0xeac1d489db10c9 0x2fb62768bce97d7) (w 0xe6a1e4c3c90959 0x16842f24bef9206 0x2fce2d08bd897e3 0x2cba5fac12502ad))) (q (q (w 0x9542ab4b2f8a8a 0x2ede5db848897ef 0x1edc143828b16bd 0xbda005c00b10a6) (w 0x15fa5afc2b906d6 0x155a5fcc28f08c6 0x74c2924bfb84a6 0x1b3433a820b17fb)) (q (w 0x82c0e9852097ff 0x300e145857e9803 0x1d8c602cbb10be1 0xeac1d484910d2a) (w 0x21942da884f09da 0x301e2d585fb10c2 0x1242604c7310af9 0x13b41d583a9176a)))))) (q (q (q (q (q (w 0x206c427836b176b 0xb62603cc071062 0x301c4324c0b866a 0x1bc4c987e8980f) (w 0x209c40183e31522 0x2bbc3c886e317aa 0xea42d78847095e 0x213c40d83a710aa)) (q (w 0x1724603884b0b56 0x261a606c84f08be 0x15fc2cd82810016 0x206c1b585f3161e) (w 0x303e080815a8017 0x23cc39a8bb10015 0x1b343618a3b0d36 0x117c2fd883116ce))) (q (q (w 0x30344308865109e 0x114176400b8b56 0x14444f683bd0bbe 0x17da5b3c1c50a26) (w 0x2f0442349119222 0x149c3f48b671006 0x206c60688610016 0x2e603884b0b56)) (q (w 0x245c5e0caef17c1 0x211c43289db0dd6 0xea42d784af1096 0x2c42c884f0756) (w 0x301e05280c897c3 0x2f544234c0d88d2 0x21845f087911006 0x206c00588590bf2)))) (q (q (q (w 0x2c5431c80f697ab 0x19345818391029e 0x1442987b70d6a 0x2ec42f94005801e) (w 0x20c41b58765001f 0x17e443085b50bfe 0x216442785ab10ca 0x2bb207bc81b0016)) (q (w 0x1b7433b88f30e46 0xe44577833704f6 0x1ad40028b03071e 0x16d45ea82d101ee) (w 0x2184432836b033a 0x16ac2ff85f91062 0x216442987b707da 0x1e44042884f0016))) (q (q (w 0xe8a002c81b17c2 0x53c0ce88310bfe 0x206c46280f10656 0xabc373868f0c9a) (w 0x209c1f184610ee6 0x1e444238bc10dc6 0x213c1d483a717c2 0x143f4800b10b2)) (q (w 0x53c305873881ef 0xdac0ce85b5071e 0x17e4418886110ca 0x3dc40185ab0bfe) (w 0x1b7440d83ad0756 0x2f04373864d0d6a 0x21645f08791108e 0x250207bc84f0016))))) (q (q (q (q (w 0x2043b982af00de 0x24e40da821e87db 0x1dcc15783ed1006 0x1a3c07b806f0102) (w 0x1fa44238bc10dce 0x21645f08791000a 0x16427881b0016 0x2e2cb843d0b1d)) (q (w 0x163a07bc4e50a0d 0x1442e43ed8ad2 0x11ec27a84a6800b 0x182e23d84a68ad3) (w 0x18e62898bbb0a1d 0xc2a3b9c1e70435 0x49c002481b929a 0x184c1b18bb490a7))) (q (q (w 0x144c427884b049e 0x2f2c42a84af0a1e 0x2174432800510a6 0x21844fa883090a7) (w 0x216453785ff10ca 0x25360f383069283 0x25a602e805f12d1 0x8944308a6f10b1)) (q (w 0x2fac427422595de 0x213c112884695db 0x1bac3778917104e 0x2724425422595da) (w 0x1dcc3f44225844a 0x14442c188590a4e 0x1dce002803b008e 0xc2416482750469)))) (q (q (q (w 0x1eec0f381c1060e 0x250242ac00510aa 0x144442a87e90a4e 0x1dcc09083bd0832) (w 0x212c4278b8f0b56 0xea411285af095e 0x211c42980050f76 0x71407d82e8844b)) (q (w 0x896112885c8ee7 0xca23ddc24d03a1 0x7144ec416f82de 0x212e19a838e8fd3) (w 0x2d3a429c0f111c5 0x215625584a7079a 0x238e07c80ff0e1d 0x25ec4c084fd1365))) (q (q (w 0x14da4a0c36b0b6a 0xb14172497b84d6 0xa4c49a4aed838a 0x159c14b858e926b) (w 0x250a2c7c5e913d2 0x236a577c36f06e2 0x74246dc4d50b6a 0x143c1258b4f808e)) (q (w 0x151449e8bb58a22 0x27a45924bbb8bf2 0x3cc30d4b25846a 0x13545454bc181d6) (w 0x7c011873c9797 0x8d23cec79d0032 0x49c1844bd58632 0x2fae19c85d297c3))))))) (q (q (q (q (q (w 0x2e41e384490959 0x3046258815a8173 0x17522a9c5530a29 0x254c19c82d90482) (w 0x2ecc3d9424191aa 0x1bd42da87db0bf6 0x1a6c3b281ad0356 0x2ece3ef847109da)) (q (w 0x302e0d381ab1815 0x2e2a609c6951175 0x11c427684d50e72 0x12bc3e187bf08be) (w 0x2e2e2da81ad0356 0x11c42768c130b3d 0x812609c1ad0356 0x1da43d38619051a))) (q (q (w 0xbe404780930d2e 0x57c3d786a900de 0x6a4093811f024a 0x56c08481a70356) (w 0x1f1c3ed87d31716 0x57e2fd85ff0fbe 0x11c439c86db141d 0x1f0c3df84ed09aa)) (q (w 0x6ac2da815b095e 0x1902507c7b3035a 0x134c26681190ab6 0x1d7c281892b0be2) (w 0x1ce436d8c130dfe 0x6b400680090356 0x11c427687cb0f6e 0x1d0c57987a68233)))) (q (q (q (w 0xefc24283d507a6 0x134c33e892e8c83 0x2adc45d87af0c82 0x245c4648431130e) (w 0x1c0437f869b0cea 0x240d581a90e16 0x13b43e587b7001a 0x117c08c85bb08e2)) (q (w 0x28f41f441198f66 0x2f243d3852715e6 0x67c0ab876900de 0x46428185070906) (w 0x1f0c3df845f09da 0x1f4c3d9813f095e 0x57c50787db0bf2 0x3940ad411981ca))) (q (q (w 0x149c47841198232 0x1f1c08c87de82bf 0xbe45d987be8233 0x1f0c3e381ab0352) (w 0x42409381290f5e 0x1fa43d341198232 0xb9c06986a88c83 0x72c58f46db8eb2)) (q (w 0xe0c4e182e50ed3 0x23c616187cd034a 0x2a0c0698a0d0d51 0x1aa2507c8f1116a) (w 0x2a0c50783950262 0xe5647888b50586 0x34c09b81050d51 0x37418e89cc91e3))))) (q (q (q (w 0x73c0f686a9046a 0xe3c1b18a830606 0x2140a6864b0d66 0x6744f587cd034a) (w 0xb0c173832b0f8e 0x190408488f113b2 0xd3c3d9464191e2 0xb0c03386db0c82)) (q (w 0xb0c3e681a50dd2 0x2da2320c6410f66 0x69453146a986f6 0x1b6e3208a550f9a) (w 0xb943e681a50ed1 0x22d452a82c30db6 0xd8c23646418c82 0x1b7407288ee8db7))) (q (w 0x11c408487390c3a 0x1efc3e184d51826 0x6940d585af095e 0x19043c281ad0f9a) (w 0xe543ed87df0b6a 0xd2c7d70f8e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1491011),(5,1153054011597381808),(7,14094433938448489127998),(8,14794586003383372529668),(12,1053962173398220933),(15,1053962173398220935),(17,1053962173398220947),(18,810728206269186100),(49,113260906021007),(80,136902553690209),(92,64987511220506084351533190),(94,19647332212727234408218646),(103,155037179535383),(104,12544200348019135275027),(106,1679524),(108,1544788004810915872),(111,100067639189659),(123,1585389670891126816),(140,1157562003699818517),(142,14647102133781695447046),(144,7268841412844082880644),(175,1333127615330197539),(177,1130522268155822230),(182,8191219159922732351630),(183,9224227824150620029075),(184,27808430103891370167140360),(210,12282404899),(221,1315075283132653572),(222,1315079681447600132),(228,1265558230038773780),(232,810742502202318980),(237,1324083581899038726),(238,1324087980348203014),(249,819750800968704134),(256,1481701871268839432),(263,1878051627853299732),(274,1253443),(275,14794766160564486242338),(280,12544222866021097775172),(281,34155733387738089890455572),(288,15385147558008279416877),(292,9335178522162772713645),(302,14094708658021262041135),(334,1085481871150817420),(338,869299194305028241),(359,837769598330101906),(369,1337626268631859208),(382,3121495),(395,126035017979635242799349786),(397,9298023808193998979227),(402,1053947328648847525),(403,14094393499),(413,14314961665113761153068),(422,8633945525140149616802),(429,1153060604975915181),(432,138555311210682),(442,311992928795602618697247981602),(464,1153027619761291439),(466,80273342496835),(471,887298196832829572),(472,896305396087570564),(473,950348591616016516),(478,13691822212),(482,1468220762757849094),(484,8191322758109539254407),(487,136902553690238),(493,8892267487367984693388),(502,9445818463005751771311),(504,15053020595190753755202),(506,923326993851793540),(509,932334193106534532),(511,37782916774054983438467132),(512,986377388634980484),(513,119860593524899),(522,104463672172686),(533,115465402853049207104331808),(536,124826276857163625293021263),(538,846776247359185044),(539,1153050160420634769),(550,132505581248657),(566,104465887019161),(576,119861130453138),(592,1265564827779727392),(593,37783433282889047305846804),(606,126941712488478997090025498),(608,14610298719827390726178),(609,122609909481627),(611,15200680126069894455316),(622,1382790497486574173689316830798016512346079236),(645,26374594626),(657,132504440135846),(666,1139542110049312935),(667,131957436039342),(672,1639371844329504812),(673,1639378441399271468),(681,112713096601764),(682,29319845686869884097691656),(683,1135039063399170220),(688,1648379043718479918),(689,1648386740299874350),(692,120411020517526),(694,131957435981998),(709,19647332235247982129479712),(711,633901773564598947741340868770),(714,936832844864536709),(719,1927607717301207090),(726,139104932790465),(732,1711436584052031547),(735,14905536733288342437946),(738,10330415389651463372805),(739,106115020243097),(772,14351864145614343290884),(773,999919528296767638),(774,14499438098204019703812),(775,13023973326523772584006),(776,14020088513050473570349),(777,1053946778691666070),(778,14352044302795457003554),(779,14942159955973048942596),(780,3481897),(781,15089733908562725355524),(782,8633900484744554135700),(783,1261030437799796756),(784,1589788262325714952),(785,16979959972),(786,8855364993670578290824),(787,11843318661460032880688),(788,1445708812874547232),(792,3481873),(794,3252501),(795,207993875794582046263352541188),(796,107764220493956),(797,257506036793989633953746812936),(798,3252503),(803,3449113),(805,3514649),(806,3547417),(807,3318043),(808,3350811),(812,3318049),(813,3350817),(815,3252517),(818,3252519),(820,3350823),(823,122055858217102),(824,26297272838392927807021076),(826,3547433),(827,14499618255385133416482),(828,14352044320389790793794),(829,2535603290470436149120139872378900),(830,14499618272979467206722),(831,34153925476212827893211156),(832,15089914065743839068194),(835,15384967400829044949012),(836,12987016787981905371153),(839,3547445),(840,84122707066889),(842,3514711),(845,3547447),(846,14794766178158820032578),(850,208915598762076),(852,869295345343258793),(858,3547457),(859,1153027619761283222),(860,3187015),(862,3252551),(863,3318087),(867,3023177),(868,38388006895679902000398389),(869,11806208974137992675345),(871,14942340130748496445506),(872,129661795582611912733114394),(873,119310904778904),(874,26643030082),(875,27381227586),(876,1878068121400131634),(877,100617260572735),(879,10920940892388331929625),(880,10920981424784978264089),(882,11400650838089163833364),(886,9298240007366002417800),(888,14130714927699528908848),(890,1945622115810689074),(891,3187055),(893,3318109),(894,80273342496875),(899,103366375415972),(900,3252585),(902,756685010740740136),(903,80273342496852),(904,864771401797632064),(906,1134987379439861884),(912,80273342496894),(914,1080944183911415920),(920,3481969),(921,963850593599782998),(924,1860053722890649650),(925,819735405523927094),(926,684627416702812184),(927,80273342496864),(928,136354073264332),(929,13289054377),(930,1544768760739938326),(931,1724912745834758166),(932,465523892125557326400555437714272176775172),(933,824258248953725061),(935,1535784652907249672),(936,38386863152510234679238678),(940,103366375415941),(941,12987016787981905698841),(947,8855121781692070961176),(949,1139548159443697837),(953,815249400431583379),(969,860283745827127432),(974,981897982155882520),(988,103366241173637),(989,810740302977540228),(990,2150145892881844370974053398265860),(994,12101573076292473487368),(1000,15975348768584749056008),(1012,100617462030484),(1013,968389381894357087),(1015,1116992224464355462),(1018,1531314038964371476),(1026,15384967400829514850324),(1031,16712081601),(1037,792336940066679315466660741152),(1038,633901773306272447823716139170),(1043,3481929),(1049,8633945523490613641361),(1054,981897982156210240),(1060,119988322814686348131360772),(1061,11806479192865823432736),(1062,106115489988671),(1064,1720444883154198590),(1065,84628017489329076144701465),(1066,8191327264454925795460),(1067,123314603042287727034376258),(1069,1126004373065261237),(1071,136349240836228),(1073,5192923326923987777405149334749329),(1075,11806425149670160670752),(1079,3468402264857574031380),(1086,1053948428361777314),(1098,1135044011469275200),(1100,1116998822943662096),(1102,109413689344135),(1104,119860593524862),(1111,2892073),(1112,2892057),(1113,29319919527889374464344072),(1114,104465887043734),(1115,103366241099909),(1116,1720444885033271358),(1117,1540282755446382614),(1118,95118830026900),(1119,114860497212369227316109380),(1120,1720444882952806462),(1121,11363577188362316300313),(1122,11363577188362450542617),(1123,3456788386828252150479121184780894575161032708),(1124,3383639),(1125,2810185),(1126,3383607),(1127,18740379517029239962648584),(1128,18740379584583234373206036),(1129,25691961310803128658108438),(1130,3416445),(1131,1589839396126556220),(1132,37783433354953239219109968),(1133,38388006945224996063715360),(1134,923346238124015764),(1135,1657386792460812336),(1136,131401304367238),(1137,84122639843412),(1138,1153060609606951132),(1139,2810137),(1140,13023973324872827199510),(1141,12655038443398636167190),(1142,1540282755446104086),(1143,1531274456680013844),(1145,3383679),(1146,3137917),(1147,84122774044758),(1148,990895283725705364),(1149,3121521),(1150,309521886228302930912586989648),(1151,1157564209166024768),(1152,1157562001754161216),(1153,1053948428495978658),(1154,1544791851490902024),(1155,3121473),(1156,1157562001888608320),(1157,277332120402534598015944507438),(1158,2892119),(1159,3137889),(1160,38387453493361538668937248),(1161,3121461),(1162,141295700901952),(1163,3416405),(1164,2892117),(1165,3514721),(1166,2892097),(1167,1445708813008764960),(1168,2629941),(1169,3449173),(1170,1720444884026638419),(1171,9445786914167584997521),(1172,13154820265),(1173,14093884496543291547703),(1174,3137857),(1175,14462490561363849658374),(1176,2629943),(1177,15200626083974682902576),(1178,8633945523490613698722),(1179,990904630581239962),(1180,11363577185613537116185),(1181,3137905),(1182,1153060609002799292),(1183,1153060608666992819),(1184,314474552489310664250559447078),(1185,2150158270771006118241827568320546),(1186,12617949331),(1187,855784545856962695),(1188,1153060609606779061),(1189,16980336855),(1190,100617260703894),(1191,84122639433780),(1192,14429888659),(1193,3416373),(1194,1153060609002676412),(1195,2793781),(1196,25692699239112873404039188),(1197,25692699239113973116993556),(1198,29319845709414273399390228),(1199,139100503318676),(1200,855784546259771542),(1201,3514709),(1202,11342733448),(1203,1010191112170177323790292844610),(1204,7969961814377993674887),(1205,9335052421375286984858),(1206,138555177173184),(1207,212945636025510543657585917956),(1208,14905446625006743552034),(1209,115465033918152339079282710),(1210,869290946692694152),(1211,118759403757704),(1212,9445818461905300717730),(1213,131957436039345),(1214,1391681012522254396),(1215,1343597),(1216,314474552304843223513463930918),(1217,16107839694),(1218,106115490046128),(1219,11437553318590417354790),(1220,15973269575),(1221,11140980807),(1222,38388006873149807557795872),(1223,106115154460822),(1224,118757524570245),(1225,9482761489647815434376),(1226,963879734416162958),(1227,120410617634994),(1228,1387154318989631508),(1229,118757524684933),(1230,21103766337815877045774883699355557951),(1231,1544764912113598486),(1232,103366241058969),(1233,3449175),(1234,3137879),(1235,3449161),(1236,31435650401719606072344584),(1237,31435650392705809076453384),(1238,31435650401713008331194376),(1239,3449143),(1240,3137847),(1241,38387896201690914952200230),(1242,684626310949175305),(1243,307042076882473917298936135724),(1244,1933381),(1245,892997),(1246,1135039063197843652),(1247,1010197459362789713817104908354),(1248,9335137997463043367074),(1249,9335106447525834768546),(1250,3449129),(1251,1359943),(1252,16711868569),(1253,581671),(1254,137453047865527),(1255,26297162157928486757777430),(1256,26297162157928486959104022),(1257,999903580948422798),(1258,37783433305410893599178784),(1259,1387141674270367780),(1260,100617461989524),(1261,12618144956902162448454),(1262,12282380463),(1263,2793801),(1264,1535784652907266116),(1265,16711860376),(1266,16711352407),(1267,38388006895683750760792096),(1268,1139539361270186146),(1269,99517749108884),(1270,16980222116),(1271,1720444882952634419),(1272,11363577184513824161817),(1273,139102315307155),(1274,38388006895679902000398401),(1275,277331515939624790701357154348),(1276,1396149973036736550),(1277,1126004373065261234),(1278,14610298737421724516418),(1279,1531353621852758098),(1280,1711458026743873628),(1281,1400671166997872710),(1282,122057536102550),(1283,103366240837765),(1284,1153060609606951100),(1285,8633900483645847994530),(1286,139100503318661),(1288,27808430166941764950343700),(1289,11437553318590417379366),(1290,1387155418031349785),(1291,139102919475378),(1292,1343557),(1293,1711437685778513980),(1294,1585329197751713824),(1295,1589806406750928928),(1296,29319919527907518889558048),(1297,1122439),(1298,117661570228358),(1299,37783433354950489835978772),(1300,9445872482560035274900),(1301,1540282755446382662),(1302,309521886228293921513503588400),(1303,19647332235247982129446932),(1304,1585329197751697440),(1305,12101573076290526912520),(1306,314474553079800153584981114928),(1307,107764019208356),(1308,869299194304995473),(1309,3514697),(1310,2695465),(1311,12101532530699741241361),(1312,1387238431629156402),(1313,1080943083862237225),(1314,1153050160420749474),(1315,12987016787982039646225),(1316,999903582626168977),(1317,6051095073206538248212),(1318,131403921899695),(1319,14647012050793696116740),(1320,4612100396326377136148),(1321,4612100396326712680468),(1322,100617462079638),(1323,1896066026362781716),(1324,4612100396326712680473),(1325,27808430157955459302195208),(1326,13154230309),(1327,12581251468754743345222),(1328,38387453479834795660148768),(1329,1053946228801650850),(1330,10330424401798990340103),(1331,114860497536637747409420373),(1332,122058542899350),(1333,10330361346455935041553),(1334,1080943079768596521),(1335,16980582641),(1336,120410953179314),(1337,115461406023858),(1338,990895283188695173),(1339,8855301943827497287845),(1340,1085498363892047953),(1341,9298239956233342033961),(1342,37783101241484723135815712),(1343,1080943081043664937),(1344,9445786914166779773090),(1346,14020088513049064480837),(1347,12544168821175563223049),(1348,8633913990596103823522),(1349,15385147558010427047996),(1350,9335106449725394895010),(1351,12101573072442370629640),(1352,12101573072442370629657),(1353,120958897053836),(1354,103366375415981),(1355,106115154362518),(1356,8855301925678172479529),(1357,3023201),(1358,1157562001888608368),(1359,77380587498732848476881044),(1360,1720444885033402430),(1361,4685909893919564873760),(1362,139102650851475),(1363,990895282047819909),(1364,2629913),(1365,2531609),(1366,9224227824150620070042),(1367,1139547607002906676),(1368,1396149973036482579),(1369,756695457309204614),(1370,16980582593),(1371,12618144956902162473030),(1372,1396149973036507155),(1373,118210453495986),(1374,1720444884026638387),(1375,63473212966840620113015749998291550242),(1376,8707709976289488437393),(1377,1481731012152557588),(1378,38386863053414549262958614),(1379,1531277205727518788),(1380,15237582613718174720038),(1381,12987079838376621940768),(1382,1261030437799796758),(1383,314466089898014508338383159316),(1384,8855513621256522236069),(1385,307041168527758110209454997538),(1386,136354408882380),(1387,9150557956291044147350),(1388,972895727079120967),(1389,103366375415956),(1390,131955422757063),(1391,1531345375045763092),(1392,13577871053491706593360),(1393,792728651904958600),(1394,12987016787981905797152),(1395,12987070831176964505632),(1396,208924121587772),(1397,136353871487108),(1398,103366643851433),(1399,21103644591356310488466181658901839906),(1400,1720444882952527919),(1401,1333122667058061320),(1402,114859759342597481028755488),(1403,1711436584052072507),(1404,10330559504839539228677),(1405,10330559509787811454981),(1406,1139516820879220900),(1407,210015244607582),(1408,1720444882952634427),(1409,11806488233050628382752),(1410,108312969494662),(1411,940944446718709459338985570348),(1412,1720480069539807326),(1413,972895723387936791),(1414,14093884496543492988990),(1415,1720444884026376251),(1416,1085481321462112396),(1417,1837530228068040750),(1418,122105418783587037975224354),(1419,15973408943),(1420,16174735535),(1421,31435650401713008196976648),(1422,1531274456948449348),(1424,1445673074249859080),(1425,139104865722574),(1426,76473266007791356970631330),(1427,1265568675265019912),(1428,9445818439365111021713),(1429,1000293939048353528887267131426),(1430,936845489248256133),(1431,1153060609002537147),(1432,1477288986652753928),(1433,103364428922973),(1434,122408425186410819356295234),(1435,119688342092277903713206338),(1436,1878047779361161236),(1437,12987070831177568526368),(1438,8892384591956164354210),(1439,31435650401706408711168008),(1440,12953493667),(1441,1265564827913945120),(1442,29319919473846178935898120),(1443,120409140920460),(1444,108863866339462),(1445,29319919527918515347783700),(1446,1860056473280561214),(1447,887308094182588581),(1448,38387896273767753061204000),(1449,1720444885033402462),(1450,990904630581035153),(1451,792713258406576263),(1452,1589840495839526974),(1453,131957436063918),(1454,1837515932202229766),(1455,11437553318590417379350),(1456,999917878962176071),(1457,812187197062818173496804802585),(1458,1477290084553752584),(1459,141304224194729),(1460,855784546461147305),(1461,16712056958),(1462,14020088513050138124341),(1463,119861130453143),(1464,140754200223897),(1465,1585329197751713884),(1466,1585320401456799761),(1467,8191282194922742087814),(1468,1724945734069534770),(1469,972895729294188692),(1470,29319919527919614859411478),(1471,119687567256963715040862274),(1472,279807698175895011507852148768),(1473,118757524668551),(1474,37726427264749282296679796130851239875188439220258),(1475,103366241132692),(1476,16174719149),(1478,1622127),(1479,16712056929),(1480,1860038328989663254),(1481,84122707042437),(1482,1878069770264944700),(1483,13289054343),(1484,12148162693),(1485,70729281746455554384216209),(1486,1855540226450571272),(1487,12282405037),(1488,1531276106215890964),(1489,170428463505443),(1490,12617964804669589348377),(1491,1387141674270367764),(1492,1878051627853299780),(1493,118758598451333),(1494,10330613566177009647636),(1495,103670074941846170930438166),(1496,16711016545),(1498,129755057127592),(1499,25692699239116721896177684),(1500,103366241099924),(1501,9335174030110164943016),(1502,1950091627557437460),(1503,1139548159443837116),(1504,123615801299355078483943430),(1505,8117540273316076634245),(1506,36875853429412795251048468),(1507,9445818463005617553553),(1508,761192459732680849),(1509,15385147560759206117436),(1510,11806208975237504303121),(1511,14093884498192558989367),(1512,1914087020935282696),(1513,15385134050509878386741),(1514,8633936517940425097378),(1515,1950087779065298964),(1516,999917878962176135),(1517,999917878962151559),(1518,131956362231943),(1519,999917328870719623),(1520,104465886920857),(1521,16980517028),(1522,16979886212),(1523,257517825333517032812936634376),(1524,1531270607046877209),(1525,14020088513049064284205),(1526,115457101809195093984813111),(1527,8633945524590058242210),(1528,1153060607593439420),(1529,1130525566757953671),(1530,84122572750983),(1531,1135039063399170189),(1532,13577312605488242237457),(1533,1135039063399170237),(1534,15973531687),(1535,99442930205252239411716104),(1536,10921364261540100120584),(1537,111225344864159681416273961),(1538,14094433938448489128030),(1539,936861434247258248),(1540,15680241429891399680048),(1541,1387177409069359139),(1542,1085480221950484616),(1543,118759403757718),(1544,1117010365600940180)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2599016,get4 s2599016 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2599016 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x53a1cac9250925 0x25a40ae464180fe 0x1da60808a288dd3 0x124a3e6c1cf0779) (w 0x72c31148f1933e 0x25a62d587d6924b 0x267e1b586971745 0x1e143ad84d3136d)) (q (w 0x15dc2d784af0f7e 0x13b427787c308be 0x246c3b285f710a2 0x1cc44c386990d36) (w 0x88c0d581a9133e 0x1f1c2e487cb0f6e 0x1ecc1b585f90fa6 0x6943d789690bf6))) (q (q (w 0x1f7c3eb87c71762 0xe444988ba28447 0x283e5b38968933f 0x1f4c50785270f4d) (w 0x88c4b487d70bf2 0xdac4d885f28447 0x6ac0d485b5130e 0x88c3ed81a50f5e)) (q (w 0x2a0e22f857e941f 0x1f4a58fc4190779 0x14242e7827914f2 0x67426a899f1462) (w 0x16bc25787850f7e 0x283c2ac836b0b6a 0x1a4c46a82230fb6 0x1f7c4c386991236)))) (q (q (q (w 0x6a40d581a50f5e 0xefc3f5499f8f8e 0xbe454885030212 0x233451d891b08de) (w 0x19b433586730db2 0x6a4293808515e6 0x1fae22f81ad0356 0x2ee4507c0e51495)) (q (w 0x1fac3d381c5069e 0x13542d585ff0fa6 0x1ebc25787850f7e 0x16d44cf87b3034a) (w 0x16bc11187db0fbe 0x11c436c41a58f8e 0x1f7a0d6c1ad0356 0x6b43df47eb8b6a))) (q (q (w 0x1f6c3ae87df0b6a 0x267e0d287c30446 0x16d453cc4ed0be1 0x1f1c4cf87df15e7) (w 0x88c3ed81a50f86 0x23ba0d2c7c71762 0x6943eb422389aa 0x267e2308508834b)) (q (w 0x1bb2291c1e30a45 0x2e2e28885130832 0x28921a0c34115d9 0x2ece28e8ba38886) (w 0x304e095808d02ad 0x3056281890f1809 0x302e0d28c0b0f55 0x301260bcbb30e85))))) (q (q (q (q (w 0x71c10f4c0589da 0x306e0f48a249833 0x1f7c3ae85b51809 0x1fac0d64c058f8e) (w 0x6b63eb87bf180a 0x5623f5c1e7182d 0x134c5724c058962 0xb7408c878495cb)) (q (w 0x1eac0d381ab142a 0x18640af4119834a 0x1f4c14581190d16 0x69e1df874282bf) (w 0x23245098ab70f5e 0x6a408c8685119a 0x57c3d381a50f56 0x17e43e387b30fbe))) (q (q (w 0x1f6c3eb89690bf6 0x1b620afc7bf035a 0x16644ed41ab8b76 0x27ea0d6c42b084e) (w 0x262c1ca47a78592 0x1d5c3478c0a872b 0xcd426a85b50ba6 0x1eac2fc87db0fbe)) (q (w 0x1efc2d587c7034a 0x1ebc40787b28f5f 0x69450a87aa8f5f 0x262e26a8a5092d3) (w 0x1f7c509811d166d 0x1d6c0a4850709a6 0x1e140ce80f108be 0x6a42d784af0f8e)))) (q (q (q (w 0x1f2c3db800d0012 0x57c3e181a50f56 0x23343df87af0fa6 0x1a3448d864b0d0a) (w 0x3c44dc848a8013 0x14e42d784af0f0a 0x1f1c2da84d50b9e 0x16ac2fd87df0fb6)) (q (w 0x1eac3df815f0f86 0x1d5c3468963034a 0x2600487b30d1e 0x3600481190f7d) (w 0x2600489690f7d 0x340af8b710f85 0x1782004c0090f0a 0x11c1de400d89c2))) (q (q (w 0x144428784e10233 0xd5c4aa411d8bd2 0x6961b085a682bf 0x6a619380df02d2) (w 0x1e42004c0090fad 0xeb436a4225844a 0x1b5e1d686d68dab 0x2fda1d6c3ad0a15)) (q (w 0x2fa4112450b8842 0x57e2fe815e8f0b 0x29f23c8c52b136d 0x13cc21847ab850e) (w 0x1dce16387728863 0x218a218c4530861 0x106c0bd47af86ae 0x259c24247b3882e)))))) (q (q (q (q (q (w 0x114403a87bd1782 0x3cc1f083e508b2 0x134c1f847b78012 0x2144da47bd899a) (w 0x1f0e36a84c08f7f 0x17c41218265061e 0x1d8c35285cf1172 0x1bac34a88d50db2)) (q (w 0x11c416081151176 0xc3c26047c78012 0x22e42f8824304ca 0x23543b186a50b9e) (w 0x45c24a86eb0d2a 0x18cc31a86090786 0x18d600482ef000a 0x22e4121830f1655))) (q (q (w 0x23543b186a50b9e 0x1f2e00486eb0d2a 0x2bfc2e782430981 0x1b6439c875d0e9a) (w 0x24178830f06e2 0x1b6416980f48fa7 0x1b5c3e985f50eba 0x45c0898a4f0c36)) (q (w 0x2431a82ef000a 0x1b3c0b084bc85a7 0x185438d85410ab6 0x17c4121830f06e2) (w 0x193c35285cf1172 0x268c3e588d50ec6 0xb4c45d86eb0d2a 0x11c417780050f8e)))) (q (q (q (w 0x58600483b70772 0x186c169c6d70e71 0x22e41e1811505e2 0x232447984910926) (w 0x12f600482ef000a 0x1b742e98161090d 0x11c41dc84bd0e9a 0x90c3e1859e82c3)) (q (w 0x174c178830f06e2 0x124c45c8aff0b9e 0x258c46488f30eaa 0x11c40b084850dba) (w 0x1d3c24241618012 0x12f64ab82e085e3 0x18d62e084df1291 0xd7408ec5450239))) (q (q (w 0x17e408e464f8bf2 0x1f0e20c85e8823b 0x22ea3e3c4170231 0xbd23e5c14911ce) (w 0x52a3e9c30f0622 0x43424947d78226 0x2340f2821a8fb7 0x45416082f88fbf)) (q (w 0x1364542848490c7 0x158a473c8d5122e 0x18cc07a494984c6 0x6f207ac0090c12) (w 0x3ec0ad41bd8472 0xcd44a046338246 0x243445d49418572 0x3d2486c4d50a06))))) (q (q (q (q (w 0x25560898115022e 0x255e12d82630afd 0x15dc2bf823d0f21 0x25a619b85d292cf) (w 0x5e4139825117a9 0x9460c8818f02ee 0xbdc17a80530235 0x16c02f84aa8237)) (q (w 0x9ce37885f680b7 0x1bc62dd84f10be1 0x1412461c2bb1185 0x2afa4dac507080e) (w 0x2430449b78012 0x4600480108c13 0x186a306c0090c19 0x24527461b8012))) (q (q (w 0x185e0048616942b 0x1a024b8c00912e1 0x2426046818012 0x185600486148983) (w 0x89a33bc0090ced 0x244b742278012 0x250e004894292df 0x2b4a527c0091629)) (q (w 0x2426e4a7d8012 0x18de004863689bb 0x21221bac00906e9 0x245c248498012) (w 0x1d260048748950b 0x2f0255fc00915dd 0x132c5dd40098012 0x2bbe07c885e95a7)))) (q (q (q (w 0x2c5604681e50439 0x2cae43484af0f29 0x2e1643a85f910e1 0x2f0607c80ff10bd) (w 0x2f5630b866703b5 0x28ba5f4c61712e1 0x79c28e4bf781e2 0x305e23087809817)) (q (w 0xc1a60ec00907e1 0x179c59285a303be 0xc1c0ef8234983f 0x1982610c5a30b86) (w 0x572611c1bb0c2e 0x1e843bf8c25812a 0x30a627985f6984f 0x2b3a615c45f04e5))) (q (q (w 0x13345a54acf89da 0x13b42fb4c2d89ce 0x30c608987ca985f 0x8c00c801f0e7d) (w 0x186c1f848899112 0x11441e083e09867 0x1f0e20b87c2986b 0x30de10e8039042d)) (q (w 0x5fa61cc5a30bc1 0x2a2212ac25504a6 0x4bc1824a898362 0xbc6114c3b8b4a) (w 0x1b5a61ec2d905b6 0x24ba61fc3c30012 0xf34290492f8c1a 0x3d2621c1e91883))))))) (q (q (q (q (q (q (w 0x139c4fe40f5819a 0x97c2b04c4589d6 0xc140ef8a0a988f 0xedc6194a0b8612) (w 0x26260e989889893 0x312e15c811305ed 0x46628781190a21 0x28921fcc53307f2)) (q (w 0x1ac28d405f80be 0x1b544fe45338a3a 0x2f7e1e68bde989b 0xc1a627ca250a49) (w 0x13b40b04c51825e 0x3c40a541618b6a 0x3156326814a98a7 0xb6a62bc53d1285))) (q (q (w 0x44c24b4abd957a 0x316e02283bc98b3 0x31762888b4f0a1d 0x124a62fc0ff02ad) (w 0x1940ca4c61822a 0x2552632c06918c7 0x2b12633c4850062 0x2b16276819d0226)) (q (w 0xc22634c12902ad 0xccc3404c6b8276 0xf40bc4c6d865a 0x24841c6403d82f6) (w 0x31be26a8a589243 0xe42638c61b0d81 0x47c5e44c73833a 0x13442e74c7581f2)))) (q (q (q (w 0x2141064c778b6e 0x31ee075892e98f3 0x5fa63ec6810e51 0xb5c1c94c7f8996) (w 0x320e48b89fe9903 0x284a642caf30eba 0xdf46354c8783a6 0x3226276850298d7)) (q (w 0x4245c84c8b88be 0x23ac47687469723 0xdac0898bcf0e8f 0x31662768c5891db) (w 0xbd2646c10b0291 0xc431b4c8f857e 0x324630a871a8c6f 0xfa2649c8490291))) (q (q (w 0x75c50a4c95810a 0x16f44a14c978982 0x326e145838c9933 0x327608681110c35) (w 0x212a64fc8570a0d 0x1be426d484b833a 0x1be6205869d8d3a 0x1fa2650c4d30a11)) (q (w 0x19dc3314ca381ca 0x329e2038580994b 0x10b6214842d07c1 0x25c2652cca503b5) (w 0x239a654c36d06ce 0x541de48e788e2 0x32b60808c109957 0x32be30a869f0679))))) (q (q (q (q (w 0x250a62fc09318bd 0x32c61b4838915ca 0xe344fc81f705b1 0x7de35a869b0d1e) (w 0x4608d80110c7d 0x160231fc03b0779 0x67c5e64cb38486 0x32d60798a14979b)) (q (w 0x10a621984290afd 0x2d4a65bcca91851 0x32e62798491085e 0x77265dc0fd01c5) (w 0x32f6104820d04b6 0x82265fc07f0419 0x16cc2f84cc180ae 0x15dc4494cc38bce))) (q (q (w 0x331e1b585f2998b 0x82a2dfc5bf0e71 0x52a0dec209037a 0x632664c49507aa) (w 0x33242444ccb82ce 0x89c3514cc988e2 0x1a8e080895e844f 0x33361dc83c11865)) (q (w 0x1ef2667c3130e71 0x2c241824cd18c36 0xbc1064b098b66 0x14bc39c4cd38052) (w 0x10bc2bb4cd58a62 0xccc1704cd7884e 0x3cc63d4cd9836e 0x16ec1f84c7b844a)))) (q (q (q (w 0x17dc2fa842f19b7 0x24be112892e99bb 0x333461f85bb0e71 0x337e0758471076e) (w 0xe7207ac22501e9 0xdbc5804ce186fa 0xae40db88c69603 0x339630d86d699c7)) (q (w 0x17d2673c0ad00d9 0x3132674c5bd061e 0x1b3c2df4ceb8782 0x13022dfc3c119d6) (w 0x150a676c28504fe 0x13444fe4cef881e 0x293c1c64cf189b2 0x336066892e99e7))) (q (q (w 0x24be1db83c31999 0x822660c0511981 0x330424a8053009a 0xe3c14481a29983) (w 0x6dc16b8ca9071a 0x1036206858099eb 0x329e34e840f194d 0x329a3ddc03f0f75)) (q (w 0xfc2653c4290972 0x3302206c857081a 0x1b3c32d800919ea 0x6c41814cf587e2) (w 0x17b41694cf78366 0x1d41f242d385ee 0x45455845ed8786 0x33e62a881d09563)))))) (q (q (q (q (q (w 0x8d267dc28b0b01 0xfe4481423587f2 0x184e1fc86129207 0x291230ec3f90c39) (w 0xfe44c94a4587f2 0x27a61fc89e89327 0x26f2531c3f914c5 0xfe41a649bd87f2)) (q (w 0x21f61fc887c869b 0xc924bcc3f912f1 0xfe4493432587f2 0x2a061fc8a80924f) (w 0x270a546c3f91519 0xfe400c49c387f2 0x1ebe1fc87ae8033 0x20ca40ec3f91039))) (q (q (w 0xfe400f483387f2 0x8e1fc8022803f 0x270259ec3f91679 0xfe45cd49c187f2) (w 0x10de1fc84369737 0x163a49ac3f91269 0xfe4592458f87f2 0x9461fc8250964b)) (q (w 0x282a5f7c3f917dd 0xfe460f4a0b87f2 0x2a261fc8a88983f 0x333a1fcc3f91841) (w 0x90c2a04c21857e 0x33f608f8714999f 0x9267fc2790735 0x4dc1844d018032)))) (q (q (q (w 0x34161b489709a07 0x1cea19dc6150675 0x1c52683c0190046 0x7c6804d098046) (w 0x15242884d018046 0x4240ad4d0b8382 0x343e1208c3c9a1b 0x240c688c9350735)) (q (w 0xe741bb89349a27 0x24d41d04d158746 0xe8668a8345151a 0x39468ac35d1771) (w 0x1ffc078878c9a2f 0x12604f80489a33 0xb6268dc3350ba9 0x7c6844d1d8b36))) (q (q (w 0x8e41c64d098032 0x25c268fc2d9187a 0x202a690c32d0666 0x174a691c79901e2) (w 0x151428b4d1d9a3a 0x349e1e184949a4b 0x34a60d981af05d1 0x34ae3cf80f11021)) (q (w 0x34b601080170e75 0x59411a80a70e75 0x34b40bf817902ce 0x34be14780869a5b) (w 0x1c1a693c1171a4d 0x34ce1ae8d31838a 0x6044f48295017d 0x34d604f817702fe))))) (q (q (q (q (w 0x251a69bc0af017d 0x3fc39f49478256 0xa8c11a4d3981f2 0x15644b34d3b852e) (w 0x1ec44f48d2c9a7b 0x28c0b382349a5b 0x34fe4f4817f02f2 0x8d26a0c0090911)) (q (w 0x34426a1c3830702 0x27842444d1182ce 0x1f9435187e29a8b 0x1c1e0df87069a8f) (w 0x17a26a4c19f148d 0x5941284d4b8496 0x35360788c7a84a3 0x158c4a4836913f1))) (q (q (w 0x25265fc81a28ac7 0x308a683c01f1a0d 0x8d2019c0330666 0x9840ed437786ee) (w 0x218e4318ab11847 0x26d464e842707e1 0x50407785071596 0x210a213c3a909da)) (q (w 0x6426a7c81912be 0x344a030c19300c2 0x240c0304d1382ce 0x344c0bc40619a26) (w 0x107c15580aa9aa3 0x240c6a881750736 0x2345fa40ab9a26 0x94608f8250883f)))) (q (q (q (w 0xe741d1829f1205 0xd1449a8a8097eb 0xdda540cbf506aa 0x1dcc38a437786f6) (w 0x32b21bdc08d0126 0x98c0ed4d518212 0x31261dc8c489aa7 0x355607480ef0c35)) (q (w 0x9426abc55d0be5 0xe0c4b042518042 0x2f866a18be09ab3 0x302a0d5c6d70355) (w 0x34b26adc7430ada 0x2a5a696c1e303d2 0x29a411a4a978362 0x21f46884a699a86))) (q (q (w 0x3cc50a8cf09a23 0x3576244848501d6 0x143a6afc1b31299 0xe041924d618a8a) (w 0xe064a387df162a 0x17da4a3c23f0375 0x6aa6a9c9f91aa6 0x6ae1dc8c490c36)) (q (w 0x56a6b1c29310f9 0x27643d64d65824e 0x350c5b449d9835e 0xb0c17389eb14c6) (w 0x4dc098885e96d3 0x2ece5d985209acf 0x14726b4c137091a 0x2da44054d6b8ada)))))))) (q (q (q (q (q (q (q (w 0x35b627680e513b2 0x15fa6b7c7e9102d 0x35b46b74d719536 0x44430b4d6d81ca) (w 0x35d60d389f49ae7 0x49c3c5819d1439 0x42445d88c90dfe 0x35de40a8a6f1022)) (q (w 0x1bc0cf81a71359 0x117c5e481570eda 0x9d42b64d7981ca 0x109c2484d7b8612) (w 0x11c434a891b1176 0x35dc6bc89e4884f 0x35d440a8a6f1022 0x328c4098d6d1016))) (q (q (w 0x35b40728d6e9adb 0x35be276880a9adb 0x24c01282cb1299 0x304e609812702ae) (w 0x9946bac2430675 0x2d4c2e985cf061e 0x35de2da84d51172 0x20542d6c4b30b59)) (q (w 0x109c3aa87631aee 0x35bc609878b1016 0x204c40080e5091a 0xd3c4224c139946) (w 0x205c07282c305ce 0x1c1a609cd6d1826 0x1c1e1c18d4314c6 0x276608089d916d1)))) (q (q (q (w 0x2b3e0ce84d5159d 0x298c0ef87070605 0x2b3c39f47078586 0x33dc1b187dd003a) (w 0x3f41ae87070f0e 0x304c3f48d31020a 0x1c1c69847e993b2 0x1fa63f487e10e0f)) (q (w 0x1ed24eccc490911 0x1c1e3f487071682 0x35a23f4c297186d 0x17c10e4acf83ce) (w 0x110c11a82a31683 0x14743a182750ada 0x2da618382c90612 0x2b3c38387ad091a))) (q (q (w 0x704311470783ce 0x47c092885e959f 0x1d8c5e78d769827 0x22ec375869511aa) (w 0x10d40554ca389da 0x1472055c34f116e 0x67c4cf44358ace 0x33de155877e933f)) (q (w 0x22ea698c297043d 0x2aa6b4c4ed175e 0x2ae3ec886f01ca 0x245c32586951991) (w 0x22aa6b6c6930d32 0x32b43d04ca39946 0x223465181090226 0x328e383848d1056))))) (q (q (q (q (w 0x2e7621883c11739 0x8d24d0c35d1341 0x7144d04cad8aa2 0x35de6b488aa9adf) (w 0x2dd410a808b0efd 0x22dc11a885f03c2 0x132c37f85e70aa2 0x1e8445d80ab1192)) (q (w 0x168c1a087d9126a 0x7141a882e5058e 0x85627688aa8157 0x35bc6bb88410156) (w 0x2ae454882b111a 0x8d21a0c2690329 0x35bc3d04d778c46 0x328c45480ab0226))) (q (q (w 0x35da055c7071056 0x87c13389c315da 0x47c39d4aed8436 0x58626a81609947) (w 0x34ec10f808d0e41 0x24c04687149aef 0xed429c83fe9af3 0x208c289851109aa)) (q (w 0x11c40e28bb90656 0x264c2d543ff8202 0x1dcc20f873f0126 0x155a6bec1610202) (w 0x35fe28985110832 0x35fc6bb80931a61 0x298c1a38359058e 0x40469482ed05d2)))) (q (q (q (w 0x1c1c1ff8d7d038a 0x2c7c28843ff8156 0x40453182ec9aef 0x87c10d82671afb) (w 0x1f740e287731af2 0x285462243ff87fe 0x86c0468bb29aff 0x1ad439b4d8183c6)) (q (w 0x36162ac851c9b07 0x24646454d878be6 0x183e3078c8a9b13 0x362e17685df0a21) (w 0x2bb60e2896515d9 0x1bca1ffcd6f07fd 0x11458f4c5598aa 0x2aa58fc5130a22))) (q (q (w 0x2c3a055c3ff13ca 0xffe2de82bf16f2 0xbb416281bf0469 0x86a5bcca6305ce) (w 0x3f438a4d6f836a 0x14ec62b4d8d820a 0x202c0b0881698af 0x78c29b851a9b1f)) (q (w 0x1ffa6c8cbb3144a 0x2ac40a87071b1e 0x364e6c183909b1f 0x365621886c31869) (w 0x134c2668d3d171d 0x232439886ff1916 0x365422f88130dde 0x111c225816c9a7b)))))) (q (q (q (q (q (w 0x78c2fd85371b2b 0x4242908b8f0b56 0x15bc55b88bb077e 0x205c2768813155e) (w 0x143c2ac8ae09b2f 0x1cc41da8ae1971e 0x205c6cb86ef1a7a 0x2abc22f85c9000a)) (q (w 0x202c6c787071026 0x98c2f940ab8156 0x1c1e0b4874084c7 0xe42557c7550b9d) (w 0xf0c4824d3d8502 0xf045f349059a4e 0x11c44828d5507e2 0x2c9e593814c97cf))) (q (q (w 0x1a726c7c3bd1379 0x209c1f34d97876e 0x306e60d851c9b33 0x170c11a8a890869) (w 0x2c5461b885e9b37 0x2f844a682a30596 0x2c560f387d9024e 0x245c34a8d271ab9)) (q (w 0x1d44349869909e6 0x2f8615c836b05ee 0x14742218d3b1681 0x79c4a687430592) (w 0x2f3c4d28a2a929b 0x2f824d2c4f30782 0x1cc0a54b4188e2 0x33f60928cfc97c3)))) (q (q (q (w 0xfc25b4c1e716d1 0x35b46254d9d993a 0x313436c4d9f8226 0xedc27984f1189b) (w 0xbdc5a087510d26 0xdac2da82b908e2 0x343e4a98d0e9683 0x368635a868f1a3d)) (q (w 0x357450d84d11891 0x26946d086e70eae 0xdac5a08117022a 0x2d0615c833508e2) (w 0x30f451582870851 0x28ec34788c90e6a 0xf041f086cd0d86 0x2424183f108a6))) (q (q (w 0x10a605582b903ea 0x232432589631991 0x231461ec6850d1a 0x368e09b87ea9993) (w 0x1faa0d3c1a70929 0x49439047eb80d2 0x369e3c38b689b4b 0x33226d4cd431415)) (q (w 0x2da2664c0f10226 0x36b63ee8dab891a 0x180a651c1251945 0xbf445d4daf870e) (w 0x135417ec4ed1436 0x1d4c63d8a569b63 0x11c44fa8a1b00aa 0xcd46d884d5066a))))) (q (q (q (q (w 0xf040cf89ac94af 0x1ef460b878100de 0x3940048bc902ae 0x22ea6d9c8610156) (w 0x1ef46228c351196 0x3ac0798009142a 0x35fc6d948cb89a6 0x134c43080ab01e6)) (q (w 0x123409384b29aff 0x36d66d78db38b5e 0x36d66da87c91b55 0x123430287e11299) (w 0x24c376494d870e 0x144c28883af0832 0x25323efc7df0596 0xbbc52b8daf1b66))) (q (q (w 0x25360558db518de 0x2ac44881f51681 0x2d064a680051046 0x71c10f8587171d) (w 0x49408f87210126 0x36c46d783870c0a 0x2ac0848b41066a 0x31bc19a8db10f4a)) (q (w 0x36c608480ab1682 0x1d9252bca57105d 0x2fb40298db39b42 0xae44a08d6906d6) (w 0x135419a8a5101d6 0x1c041e18d0e9b6b 0x67c23085091356 0x2f240ab878300de)))) (q (q (q (w 0x294407280eb1b6a 0xcd40fa8a570572 0x26ae63784d5000a 0x2aa52bc1d305f1) (w 0x36d43d249ab9356 0x31bc6d889ab0f1a 0x7d44a680051682 0x49c5b4494d8156)) (q (w 0x1f745a0c48d1357 0x4dc38a4d0f929a 0x343c25941378262 0x343e6d7848d0b5e) (w 0x36c60848d691159 0x55c6bf806f1209 0x2ac07280eb0906 0xed459c4d7f88e2))) (q (q (w 0x160c2fb850f0eba 0x2a7445284ed06d6 0x2ce65c7855908e2 0xed45d4cba90eb9) (w 0x2ce428785f71afe 0x15bc2c184ed06d6 0x2e3c2ac8605115a 0x36bc6d88471070e)) (q (w 0x25344478d0f105a 0xd9426985be9673 0x35a44698a110c86 0x44c4298671185a) (w 0x2ce43d180f1033a 0x2184687882d0572 0x2ac238894d111e 0xa7c43e839a8b7f))))))) (q (q (q (q (q (q (w 0x19c61be8da912c2 0x214e09388390f92 0x18614f839900c1 0x17fc4a6c1c71715) (w 0x49408f873f0126 0x2ce62df888d1072 0x241451989df1ab9 0xfcc6c8490588e2)) (q (w 0x2e7448283b5137a 0x107c037877908c6 0x89424681571792 0x2ac448888b027e) (w 0x6340328bdc920b 0xe641cb80611a26 0x5540f4821d053e 0x17fc3e489051a72))) (q (q (w 0x223459c88231072 0x34e2030c5bf10a6 0x1840ae815b011a 0x279444640619672) (w 0x1ed46d5406180c2 0x18448088a880cb 0xcac42640618b7e 0x21362e988b90733)) (q (w 0x1bac34a88d50ec6 0x13b430088bb055a 0x22a426a88410b6a 0x69e46481a690a7) (w 0x2ce624389058dba 0x11c409387a101e2 0x2e2e08488a909aa 0x12c45d5cbab1825)))) (q (q (q (w 0xdd25eec7a1091a 0x1a6c62582f904c2 0x121c52886e70672 0x20ac15c8bdd01e2) (w 0x22a426a84711716 0x2ac030810910a6 0x1d5442648538b7e 0x121c36e896311e6)) (q (w 0x11c42468c1101ca 0x180427682ad0b6a 0x1e8445484d51156 0x16fc420806110a6) (w 0xab41cc85d2909b 0x18042da84ed1172 0x1b7447988411156 0x3c424389630eaa))) (q (q (w 0x213423888a909aa 0xe662df80ab00c2 0x994426cc910a81 0x2fac57988b90662) (w 0x239c3b185d30b9e 0x22ec375869511aa 0x214e27685b509aa 0x2062032c10900c9)) (q (w 0x2ac429806502c2 0x210c302856f108a 0x2432032c0610b7e 0x27846ae485388be) (w 0x13ac273848f1892 0x1f5433849e188e2 0x17fc3cf81270bfe 0x1e9427688528ce3))))) (q (q (q (q (w 0x1f7a5c5c109024e 0xc1414f839b0496 0x17fc1be8a971416 0x2e2c6d3839900ca) (w 0xe64032848d0ce2 0x584453467180c2 0x24c4a647df9052 0x13b4092811f0e42)) (q (w 0x25c2429c10910a6 0x119412081a10cb2 0x24341b8836f0dd6 0x13b43a888bb16fa) (w 0x214c3c687a50572 0x13542df84710212 0x1942ff86710fbe 0x196605580610732))) (q (q (w 0x24c470866f0e41 0x3940ab8bc9083e 0x1ce42e582de8cdf 0x14ec2888ceb036a) (w 0x1cc424a85770a72 0x1b74371868f1192 0x156433784870dce 0x2ac238845f171e)) (q (w 0x45c4f045cb89aa 0xae422f85cb022a 0x139427684e7105e 0x26ec2bb45cb8156) (w 0x1cc42ac84850cdf 0x1c043828b8f122e 0x11c42e5845f0a06 0x172e03084d50732)))) (q (q (q (w 0x172c3c681610f49 0x18433887df0cb2 0x8941cc80650bfe 0x35e44a687148b97) (w 0x1942ff8125023e 0x19662e587a30732 0x2bc42a185bd1921 0x2a0c2bb85f1047a)) (q (w 0x2e3c645855909a6 0x1a5439886ff0ec6 0x117c27686ef1192 0x141c03b81a08ce3) (w 0x245c41387010f8a 0x2430d84890dc6 0x13343de8ccd0cb6 0x117c112847109a6))) (q (q (w 0x6ac24240778782 0x1dc2818701122e 0x124469381150782 0x11c422f86711176) (w 0x20b415c84ed044a 0x245445286591b5a 0x1842df80ab0b96 0x1861cc80650bfe)) (q (w 0x184032c13f13c9 0x58445540618732 0x30421ccc1271056 0x12341cc8a5101ca) (w 0x13543d080ab066a 0x286c47a8bec8733 0x21041cc888c8b7f 0xe0c18543999152)))))) (q (q (q (q (q (w 0xe64637888c8b97 0xe6645480ab1082 0x2fd232cc7d91489 0x1f6432c89350686) (w 0x140a1a1c0610732 0xe3a1ccc4871232 0x1842d546599642 0x358c52240618686)) (q (w 0x196e43e83a28687 0x19c60d781b1042d 0x2cfa3efc9490721 0x574613806f033e) (w 0x13b43d08d690212 0x238656187c490a7 0x304403788f581ca 0x11c42468bab02ba))) (q (q (w 0x356c13a8308921b 0x2c5448cc1e71816 0xf924a4c7a1024e 0x1a6c41388c70056) (w 0x1b9c3718333065a 0xae44ad8489176e 0x23cc3318d52929b 0xee4342860d119a)) (q (w 0xdac15c895b05ba 0x181c1da8d609377 0x12c4446838710a6 0x123403089491056) (w 0x15441098bee90a7 0xed428785130bbe 0x1f645d5890d02ba 0xf9a109c5fd1146)))) (q (q (q (w 0x84c420404f809e 0x1e8444684b110a6 0x84e4558061091a 0x317c07c838110bd) (w 0x307a1c0c1271822 0x317c5774853959e 0xa3c1c8490d9822 0x189c1c64949833e)) (q (w 0x2422d83f08c4f 0xa042ae87de93c3 0x1d845ea86b50e62 0xdac49589b30eca) (w 0x354a3efca150cae 0x15da505c6930eba 0x1b6467784070bd6 0x1c7c1f884850666))) (q (q (w 0x244978d1f187e 0x1a543558d27092a 0x1a5c34c88cd0e62 0x17240fa847105ee) (w 0x13cc1b582b900c2 0x3ac48b895309e2 0x1b1c2bb4a978156 0x103c20385eb07c2)) (q (w 0x1b5c1f884850db2 0x45c24780091892 0x13cc15c8471152e 0x2ac075891709e2) (w 0x12246cb84868bd7 0x11c448b85eb152f 0x13c427980610b92 0xf844f0894c8bd7))))) (q (q (q (q (w 0x2ac4693848f1892 0x1a4c36286eb05ee 0x11c427984f10bd6 0x17ae1b580ab0572) (w 0x2f543b0873112ad 0x198c1b58a131aa6 0x34bc2c0494d8c1a 0x1a5c413873107d2)) (q (w 0x12142078407129a 0x245c15c81ab07e2 0x3cc304862b0012 0xf04501894c880f) (w 0x7d4238840708a6 0xdac3a88115022e 0x16ec50580ab01e6 0x3cc30687df0cc6))) (q (q (w 0x45c05582b903ea 0x101e1b58751022a 0x11c462488cb0909 0x1f7e07584e709d6) (w 0x1bbc4e78827009d 0x2fe2027cd270786 0x21c34d87310ac6 0x18ac17886e70dc6)) (q (w 0x312446587df0e52 0x11c402780090c12 0x13ac22f82b903ea 0x2ac07980eb09ce) (w 0x123c6248d448ac7 0x10a23efc117022a 0x140c1c484d3099a 0x1a6c37f82f70a0e)))) (q (q (q (w 0x22ec02786f31192 0x3ac22f82b908e2 0xe2428344298156 0x1a3c37f82f705b6) (w 0x22ec37988c90d36 0xccc0dd49e18572 0x24ba0ddc2db05ba 0x28ac2438a03899a)) (q (w 0x1a1434688c912c6 0xee4304865d0376 0x1b8c39885809417 0x1304242853f050e) (w 0x28543de885707e2 0x14fe07980eb0012 0x1a6c3808cb105ed 0x1b9c48b8333065a))) (q (q (w 0x2b0e15c8489176e 0x36844ab832d0a7d 0x1a6c42b82b905ea 0x121437187310dce) (w 0x14fa4abc0090f7a 0x14fe4ab836506d2 0x8d24abc0af0469 0x3372577c2a1052a)) (q (w 0x1d942428ab709a6 0x1a6434d89170d2a 0x22ea58ac4710d26 0x247c4a447458e8a) (w 0x327a590c465033e 0xccc1c48681185a 0x13b44464b3f88e2 0x2f762e489151717))))))))) (q (q (q (q (q (q (q (q (w 0x27c2383c7070321 0xce07882db0066 0xf9422d807b1b39 0x1224371882707c2) (w 0x307e08684711892 0x12244a983b90375 0x123c60f4c27922e 0x8544464c1f8222)) (q (w 0x156c37d8cb6987f 0x2af226dc6f909b6 0x1be426d855b0666 0x245c3b184890816) (w 0x21bc61e86eb0d2a 0x102e07884711176 0x24d468883f91559 0xdf41cd8961053e))) (q (q (w 0x3c40ce87ca87f3 0x1dfc155898489b7 0xdc411346fb8336 0x24e4674823f067a) (w 0x1bec4158cc911d6 0x1a3c37f8763143a 0x22ec37988c90d2a 0x24542fe83571146)) (q (w 0x89e2e484db1082 0x53c55b83d70a0d 0x245c32688c90e02 0x1222475c6e70dba) (w 0x151445588eb1372 0x1c0450e48eb88e2 0x215c06c4961922e 0xb41ea8c9d0922)))) (q (q (q (w 0x2324497849081b3 0x11c406c814f0c86 0x2584244810d10ba 0x67461688eb1146) (w 0x89c475c47101e2 0x21041ab83f892c3 0x424089882b12c2 0x84c61f888d044e)) (q (w 0x84e3ec80610156 0x232c1f4805107c1 0x232e00487bc87f3 0x156c61489b11299) (w 0x7d426687bd10ae 0x258630d836b0156 0x5fa4c2c3651a09 0xed40208bb70656))) (q (q (w 0x27b458f8513077a 0x7d423889bb036a 0x2ac15c806110ba 0x20ac2468380955b) (w 0x36cc49543818f42 0x239449e85b30656 0x301255ec36b0572 0x3016084848d01ca)) (q (w 0x228c590877f012a 0x35a408b8115157a 0x7d4030885d0426 0xdac055888d187e) (w 0x30fc55687a10702 0x22346b48115022e 0x34ec1f64aad8702 0x2a1f6c34b13d2))))) (q (q (q (q (w 0x15141f68b2f1a76 0x2546028d688017 0x228c590877f0f42 0x30fc3ec82130016) (w 0x138426f874106d6 0x22341c08061155a 0x140c22e8a8487db 0x23cc380833310a2)) (q (w 0x1b9c36e89171b42 0x2c45183ed090e 0x132c27084df0e82 0xdac08b8115155a) (w 0x217403081f51ad2 0xae461f82130fb2 0x11c4055888d0702 0x2a04420400b9156))) (q (q (w 0x84c3ec80610016 0xb2421a82348017 0x136a1c0cd430616 0xfb6446821511d6) (w 0x1176055800b00c2 0xe24379868f1189 0x3c461888bb0e8a 0x231226dc1130572)) (q (w 0xda44a986810666 0x284432287bd06ca 0x8fc657436591a6 0xe82508c30f11d7) (w 0x33dc1cf43a18fb2 0x30c43a2819b06c6 0xae40898357042a 0x210444683a11056)))) (q (q (q (w 0x84c00580f108ba 0x2d02005c0610156 0x241424442138f92 0x13cc42784710df2) (w 0x84c1688d2309e2 0x2ac03085c91122 0x84c6918b38842b 0x85423880ab05a2)) (q (w 0x13c4279884f183e 0x84c3cc82d11a46 0x2c2fc888b1122 0x17aa10ac0ab00c2) (w 0x22442fc888b109e 0x172448082151046 0x302a10ac00b00c2 0x1a543b186f10ab2))) (q (q (w 0xe86427840b1176 0x1e641d0810916d1 0x2404055848d0426 0x17e444587c90b92) (w 0x85400580611122 0x136c42784068427 0x6d45f243a18156 0x7d42388c5f1376)) (q (w 0x45408b8109109e 0xdac26d87990ea2 0xe8444885c91202 0x224410a82131046) (w 0x172405589011116 0x84e030800b0bf2 0x145c42984e10779 0x7042a88c5f06be)))))) (q (q (q (q (q (w 0x1e9410ac1271b52 0xe86276882f0fc2 0x11c40a481a70c85 0xe840ce80f1105e) (w 0x2c27689090156 0x307c10980610b92 0x172454e84e709d6 0xe8407884ed10ca)) (q (w 0x2ac030800b0426 0xe860da89f0834f 0x158c08b8c490a7d 0x139c27581f501d6) (w 0x24240d38865153a 0x13b423880ab0b92 0x101e00580610426 0x19944318c270d25))) (q (q (w 0x31141f8861b0cbe 0x117c1dc83b7009e 0x2a7456182b903ea 0x13ac2e4890909ce) (w 0x84c2768865034e 0x11c4055800b00c2 0x101c22f87df080e 0x219454e84e709d6)) (q (w 0x13b423885c9034e 0x13e00580610426 0x44c0ce83651759 0x21940d3804f01e2) (w 0x11c427684eb1212 0x2c03085c90156 0x26ac414404f8426 0x69e246879f0faa)))) (q (q (q (w 0x49c1b2cd5f16d1 0x102e24689e3080f 0x132c69a445d8016 0x69a26dcca31916) (w 0x69e030800b0bf2 0x1dbc04a84db1791 0x394030845d0f62 0x69c46486ff1a92)) (q (w 0x136e109804f1176 0xb4426d845d1a31 0x120c1fc445d8156 0x20fc1fcc45f1916) (w 0x232441386ff08ba 0x17e42fd88bb0dde 0x13c10980610016 0x20a222ec0ab044a))) (q (q (w 0x136e24687d516d2 0x1dba29fc48d080d 0x424072853f1792 0x124446486ff1a92) (w 0x158e2388c7b00aa 0x158c3c38b691a31 0x17e4168848d09b6 0x13c10980610016)) (q (w 0x158e22e81090156 0x17ae3da8b691031 0x123422e81090ac6 0x1176030800b0bf6) (w 0x69c2b1c45f15c1 0x1bbc39882130016 0x1bac48b8489076a 0x1174238804f1176))))) (q (q (q (q (w 0x1d0c3f58b68834f 0x1f7e24683648df3 0x32c61680551891 0x67c5ce8b1b135a) (w 0x107c3b7806f0e76 0x13c2388bc902ae 0x84c084845f18be 0x14841e5897a8197)) (q (w 0x1cec0f4821d171e 0x16bc06580f902aa 0x136c3ef878d18be 0x84c030800b0bf2) (w 0x69c084845d044a 0x12340d381090bd6 0x32e030800b0bf6 0x20ba0d3c8cb0909))) (q (q (w 0x136e3d2845d8a7e 0x8941fc40cb8196 0x17e441f86ef104e 0x2d7c10988c90dfe) (w 0x13c45d86f30d36 0x1842fd80ab0196 0x49438843f98016 0xed42b1453f823e)) (q (w 0x2d7c41f83f90912 0x1bbc34d89170e62 0x11c445d86f30dd6 0x18400585f90bf6) (w 0x2ac065804f0426 0x26b4551892e87f3 0x1bc0cf84611636 0x13c5e481570efa)))) (q (q (q (w 0x32c1b58115044a 0x17e41fc81090426 0x35ba2b1c0610016 0x2340fa89bb03d2) (w 0x158c07280f90e4a 0x1842fc847118be 0x45c0848225009e 0x2ac06583f9022a)) (q (w 0x6ac58a45638016 0x117c5ce894d0d26 0x21c00482b908e2 0x89408a86090c56) (w 0x13c59083f9022e 0x7d4065836b0426 0x158c0d5c0ab01e6 0xac34d88c68bd7))) (q (q (w 0x23843738333065a 0x26ec15c8489176e 0x4542b1862b8426 0xfe408b85eb009e) (w 0x7d405582250196 0x83c349471188e2 0x1c441dc894d12c2 0x84c0fa847108be)) (q (w 0x45408b8225009e 0x158c05580cb07f2 0x15b45c7420f8bd6 0x7a410e806d052a) (w 0x6ac3cf4563815a 0x184107800b0bf2 0x83c315879e8357 0x454030800b0bf2))))))) (q (q (q (q (q (q (w 0xfe408b81ab009e 0x7d405582250196 0x26ec0da8a1908e2 0x13c05581f508e2) (w 0xfe408a8117044a 0x86a0d5c1ab0196 0x1b9c0da869b190e 0x1bfa107c48912b6)) (q (w 0x322c30782f119be 0x55c0378b9d0f7a 0x245e4877108ca 0x894109847101ca) (w 0x45c08480ab0572 0x6ac2fc883f0f1e 0x1842fd80cb07f2 0x1dc64545eb8016))) (q (q (w 0x245c46487011456 0x1cac2bb462b8dba 0x31242ac85390862 0xed42668b8f0a1e) (w 0x117c3158489090e 0x20fc2f5822508e2 0xfe408b81150356 0x2c2fc85fb0156)) (q (w 0x32c027821300c2 0x89402784288357 0x84c2e48909153a 0x6ac00580610196) (w 0x1bc0cf8b1a87f3 0x4245e481570f06 0x1e9422f804f07f2 0x2c0d58a9d1212)))) (q (q (q (w 0x39410980610b92 0x55c1088bb287f3 0xed421481090a26 0x2a74112804f091a) (w 0x24243d280e5083e 0x6ac06582130b92 0x8461fc800b00c2 0x186c61a87bd0a05)) (q (w 0x245c01588270e02 0x12244ad88e10dc6 0x278408a811708e2 0x45c08a8a0b08be) (w 0x2a7422f821113c2 0x32c15c81ab1212 0x2ac0fa8471044a 0x84c00580610b92))) (q (q (w 0x1e144ec404f809e 0x1c0437f89170862 0x11c4616845f0a0e 0x2c032804e80c3) (w 0x2c055c5ab009f 0x6ae22d869c8197 0x1b7436183e1090a 0x2f141dc8ce48423)) (q (w 0x4440304213976e 0xfe60ce87cb021a 0x10a62bb8a9b0a0d 0xe722f5cbe30fa9) (w 0x6d43fa462b9206 0x1c460dc8ce28d3b 0x276a3b7c4830a05 0x16ec464877d925e))))) (q (q (q (q (w 0xb6c5db82130d0a 0x280c244421388e2 0x258c2ddc9db090e 0x11c4342868d1192) (w 0x1a6c61087108fbf 0x1242388c6e70dba 0x16f4497859f0d2a 0x121c244833d099a)) (q (w 0x182436b869f0e22 0xb7411f81b90c36 0x45408b82130fbe 0xcf623882b909da) (w 0x1a3c16d88eb05b9 0x22ec1b783710de6 0x13b415c833d0e8a 0x167e25985a8867b))) (q (q (w 0xb740dc8ce50e21 0xae4373868f05b6 0x1c46457820c8d3f 0x273a3a2c9030321) (w 0x36523f5c1d70786 0x265429048538ad6 0x14dc138827504ee 0x231e1da82f090c7)) (q (w 0x28fa465c0831465 0x3624243490188c2 0xd6c481490588e2 0x218a1adc39d0746) (w 0x2e8c5a4486390a6 0x12344318125129b 0x2c142874961971e 0x29a40b285510c46)))) (q (q (q (w 0x15ac2258447031e 0x9c429049bb824e 0x26ec4e7c537144a 0x7c46bd8b969377) (w 0x12344ddc1271376 0x23fc5c789610f6a 0x16ac2fc85fb0f1e 0x66c53549618156)) (q (w 0x19060cd864093b3 0x280e0cd8a471162 0x167a505c903073d 0x28ce09f859f891a) (w 0x52a523c0f11b3d 0x1bcc49c864d03f2 0xae445d8c3d11e2 0x29ae07884710226))) (q (q (w 0x190a542cc551175 0x7e4340814b05a6 0xdc417c8939036e 0x291c6b68c3d06de) (w 0x3c423881130572 0xaec67641f994d6 0x19d4347820d13e2 0x2a6e1d38c4885a7)) (q (w 0x2ab6088810d1891 0x24e40ea81b706e9 0x30f417c82f71992 0x3c408982b91ada) (w 0x258455a87e703f2 0x28cc4b041f98156 0x28ce2238b8e86eb 0x2a1255ec5a31611)))))) (q (q (q (q (q (w 0x3c42768ae1810a 0x245c4d185ba9613 0x11c455e875d0ebe 0x24122ddc4ed1062) (w 0x2af64b080f10996 0x32f206cc14501b1 0x51633a82d30cca 0x20c423886f30ef9)) (q (w 0x2e743de42d3899a 0x53c0dc8501193a 0x364169864d028a 0x3c42438489099a) (w 0x13b4584810d0222 0x241206cc83108e2 0x6e40a242d381e2 0xb4c3de8c9d00f2))) (q (q (w 0x232439889db19ae 0x36437386dd0dc6 0x20c42388b090222 0x5a451984f881b3) (w 0xe0c0578195031a 0x36429c85e713d2 0x42408685bb157a 0x20fc50187711612)) (q (w 0x123427683750bf2 0x258407887b50fce 0x2ad40fc88190156 0x16aa06ccab5108a) (w 0x36606c814591fe 0x2a520fccae10fcd 0x22d452a8d431386 0x424089881905a7)))) (q (q (q (w 0x1c422a84dc86eb 0x2df42838ae51596 0x19340778471029a 0x22ec46486ff0de6) (w 0x17744ff450189da 0x15ac41e45bb8996 0x28c0b38169046a 0x16ec0bf8179014a)) (q (w 0x11c447f87b5171e 0x22ec375891706ba 0x14040cd877109da 0x24240728d4f0226) (w 0x1f9c418864f107e 0x2ac0fc88ff0b92 0x25842e4890909da 0x36440085ab11fe))) (q (q (w 0x1ed44b08375156a 0x36655a80d91002 0x36606c8ab51075 0x1f9a0fcc56b0469) (w 0x17e441f80d90a4e 0x112c2ca82b481b3 0x273c10f8d81087a 0x54c29f8125038e)) (q (w 0x2e3c24682ef10c6 0xdd44d5881886eb 0x123406c85af159e 0x1e3c2d585f90f6a) (w 0x3660a28065156a 0x1f0a0a2c0b30469 0x11c5a783bd06aa 0xd562a2850f0a22))))) (q (q (q (q (w 0xdd608b81d711e1 0xd6e1a887d906b5 0x39437f8b9102b5 0x118c26588c68a7f) (w 0x1dfc40e85150106 0x249c1348551048a 0x1f641ce83a30c56 0x2c3fc847106ae)) (q (w 0x18ae09386b684d3 0xb441aa82691145 0x1da440942698016 0x3643ec87a104d2) (w 0x19962ae894284d3 0x11c4645853f1209 0x27745e9882a8a7f 0x2c9436a85a30b66))) (q (q (w 0x156c29c89fd0bce 0x1bbc3988a830b02 0x1b5622f87d90dd6 0x1dc30981151055) (w 0x276c24983c30212 0x132c11284710daa 0x1de06c84cd09a6 0x5fc04183b511e9)) (q (w 0x91412388990a2a 0x1dc1ab822b0aa2 0x2c3fc8279072e 0x11c429f84cb06ae) (w 0x228c446848d0962 0x172448a8bdd0bfa 0x1de06c87a104d2 0xcf43a880e51a19)))) (q (q (q (w 0xe6c1b1837d1056 0x1e84112835700ee 0x22345ee800b0ff2 0x9a425885c9122a) (w 0x1fba03bc0d9091a 0x4044d089451706 0x12c403b881306a2 0x1de06c848d0f42)) (q (w 0x91e2878cf90a25 0xd52134ca810ff1 0x36416887d91502 0x228c2938268867b) (w 0x9a606c87d9067a 0x2eac0ae808d1219 0x228c25885270ff2 0x1e8424682690bfa))) (q (q (w 0x1482134c07701b2 0x71458f406780ce 0xd563fc833d9772 0x17f41ad453f8a4e) (w 0x204c1a8853f1146 0x1de03b80d904d2 0x872134cb2f1679 0x140a1adc965126a)) (q (w 0x225c03b46d58e02 0x9ac58b407781b2 0x1da66b585208dc7 0xd8c523837d1055) (w 0x394514477d873a 0xde442d47b58fb2 0xdf46b388b48f87 0x24e44a388c48fdf)))))))) (q (q (q (q (q (q (q (w 0x1df232ec65d103b 0x36403b881306ae 0x23845ce8aac8efb 0x11c40428527150a) (w 0x20c648284cd08be 0x43441586fb00c1 0x1fe411381130222 0x223407883571062)) (q (w 0x21744098bdd1146 0x17f403b80d9112e 0x1ed454240618efa 0x1845c58113010a) (w 0xe72113c07701b2 0x1f641a881cb06ee 0x184113882b15fa 0x1841a8835501b2))) (q (q (w 0x1dbc64a422781b2 0x1bbc46488270dfe 0x21408988bb150a 0xb0c3dc87ee86ab) (w 0xd4429383551056 0x14fc005435588be 0x228c44683550ff2 0x225c11385fd17ba)) (q (w 0x1841a8807701b2 0x2c06c88aa8017 0x2282005c0d91082 0x153411a40618aca) (w 0x3663d3823480ef 0x89e62e82450a21 0x209c1c681fd0f6d 0x1bac37786b5122e)))) (q (q (q (w 0xf044c389db0de6 0xdac24187bd162a 0x35a408a82130012 0x11c427682b906ea) (w 0xd562ac8bfc8427 0x27bc2fb83bf130e 0x1a6c46488f313b6 0xdac27686e70dba)) (q (w 0x170c58c82348a7f 0x1dbe6a181948df7 0x33423bec3c10ac1 0x3cc07583c30782) (w 0x268c244848513b6 0x330c3ae875f122e 0x104427085910ab2 0xd7c1da8047077a))) (q (q (w 0x31742878511044e 0x22ac276854508e2 0x204c42e8897111a 0xd7c62e47a794de) (w 0x19d44648cc08f6b 0xdac63d47b78012 0x1fbe6a186128f73 0x18ea22bc4570a0d)) (q (w 0xe3231dc07f0332 0x170c65648318d5a 0x15446a180d8907b 0x153c00640d98bce) (w 0x216e3678ca8801b 0x11c41d48a5f0f09 0x4440388a848f0b 0x1c146778c08918f))))) (q (q (q (q (w 0x30b45a5871b10ae 0xe2430a8681167e 0x13b42e4847106da 0x2c19683330f0a) (w 0x1c6e4318b8e8c2b 0x1ef45a548579946 0x18541c486810ab6 0x1e1427684710666)) (q (w 0x1856005836d06ce 0x32a411f81dd0409 0xe4c30b836d0cce 0x19cc08881430722) (w 0x3a407785010d66 0x17240ce8427158a 0x8fe276800b0516 0x14060ce80851689))) (q (q (w 0x8ca333c0131299 0xef431c48e1833a 0x179441e85e891eb 0x117c280483d93d2) (w 0x242629c8cfa91ff 0x1a3c2188cd91285 0x1cdc3958367121b 0x14e41958cfb0c4e)) (q (w 0xa2c29385e10bca 0x172e0f685ca8bc3 0x4c313c3bd048d 0x15446a58622926b) (w 0x337c15c8c7a92c3 0x245c46484851176 0x183c38086ff0786 0x3c411284711916)))) (q (q (q (w 0x272c33f460f89da 0x19fe145819d11c2 0x144c2ef80ff14e9 0x16ec1da850f048e) (w 0x300c39689170912 0x2c2388b8f0ab2 0x1e9444885c9153a 0x2a7422f85270cfe)) (q (w 0x2386448800b0b92 0x13342f68c351839 0x2a3a2f6c48309a6 0x139c624892f00ea) (w 0x17b4242850309d6 0x1cd448b89a71236 0x149c238872d0e5e 0x2a0a4b2c0eb08be))) (q (q (w 0xa2c47089651762 0x2244432889f0a4e 0x219600585c9153a 0x11440868c490391) (w 0x2c244638c2d029e 0x13b4042819d0a02 0x4246b441c988e2 0x26ec38d8829118f)) (q (w 0x1f540058387091a 0x1e7c470c88b171e 0x224c42c888b0392 0x238469549ab8016) (w 0x26ae2d588651356 0x1cac1b3836d1219 0x149c54182730e6e 0x243622f84ed0516)))))) (q (q (q (q (q (w 0x243439588f315fd 0x13b414585271506 0x241426984cd1762 0x2a5a3c2c00b0f0a) (w 0x245c47984310de2 0x2436238872d0e56 0x122403787d10dcd 0x28c1da81b50192)) (q (w 0x143c2888c5d044e 0x2fe422785390ef2 0x11c44868c030af2 0x2c14585270b92) (w 0x250a3e8c887109e 0x10c466c83b70de2 0xdb4347880511e6 0x1cdc396872b06ce))) (q (q (w 0xa2c293857f04e6 0x1f463c287d0921b 0x19d448b869d040d 0x188a34ec6f30dd6) (w 0x5b453489cb839a 0x26540b2826d07f6 0x110403587c9031e 0x12540848441888a)) (q (w 0x1ac51281d30d3a 0x156428d851d077e 0x149c1c3848d0fa2 0x2c43287850516) (w 0xb24236444588e2 0x1eda236cd43046a 0xfc436686c3036e 0x13342f6855b0f22)))) (q (q (q (w 0x183c601858109a6 0x149c2e4847112ca 0x117c07882250516 0x24ec46f44958016) (w 0x149c276849515fe 0x24ca24ac00b0516 0x17b622984310ab6 0x14e43c8823718b9)) (q (w 0x149c601857908b6 0xf0c3dc460f8516 0x23cc24888bb0bee 0x11c4307872b1192) (w 0x17b407882250b92 0x1a76293800b0516 0x84410580751891 0x124437988c90cea))) (q (q (w 0x146c28e83bf03a6 0x1724238869d0ab2 0x1254078822501d6 0x149c005828b0bda) (w 0xefc1eb8c008423 0x268c39884911806 0x1d943af87610cea 0xf5e14585270de2)) (q (w 0x284c41181270881 0x124451286f30d36 0x14741df806b03a6 0x8441eb85590a36) (w 0x221c1c38471091a 0x84600584951a46 0x3c4112847119e9 0x232439b86750d6a))))) (q (q (q (q (w 0x26ec41143d78e56 0xefc247851b16be 0xf82247c7c9091a 0xf5c1db848f08b6) (w 0x1cdc397869b134e 0x3c411285c90c1e 0x149c14585ed110e 0x1254691821109e2)) (q (w 0x21944d584450016 0x274441142118b56 0x28942208109024e 0x14741df806b03a6) (w 0x348c10885590a36 0x21944d58445092a 0x2c1c38471091a 0x13b41fc42118b56))) (q (q (w 0x1f94463871a87af 0x2c1c3848d1376 0x1fc45c787fd0f52 0x11061408d2087f3) (w 0xf5c1fcc3f90f11 0x1fcc3fb87fd0fe2 0xfe21ebc2110016 0x84610883d701e2)) (q (w 0x1ffa1ebc7a7102e 0x1564615836b1376 0x1234280878b171e 0x13b4005828b0f5a) (w 0xfe6408852708be 0x332222ca3d0f89 0x334c4ed88bb0786 0x1cac1b586751192)))) (q (q (q (w 0x15645418c2b0e6e 0x20341fc823f171e 0x13b4005828b1006 0x202c23888110a4e) (w 0x1e9c1eb82110fc6 0x8462ef87b4819b 0xb621ebc91f0725 0x3fc55343f9836e)) (q (w 0x124606688aa891f 0x134c26686651855 0x17b427689050c2a 0x2234005832d0666) (w 0x228c14585270922 0x1fe444b885d0f4e 0x17b6066800b1026 0x38607084c50901))) (q (q (w 0x178409385a30b95 0x1e84415883d0aba 0x243426584d3099a 0x24140e482130c0e) (w 0x225c1c384ed08be 0x2c45187d910ba 0x254c4f782da8393 0xe3435586ad11e6)) (q (w 0x17b40e4888c8427 0x1e9c40987f90922 0x38419441c9819a 0xb6a194c2c9139a) (w 0x124615c836b1242 0x1faa262c08910bd 0x9dc62745e1822e 0x2de205bc0b70166))))))) (q (q (q (w 0x149c46545ed9a52 0x1856694861c8c1f 0x315a34ec3a9125d 0x9bc05b46c38a56) (w 0x9be2298b9c816f 0x34b21ffc36f07fd 0x2bfc4db478583ce 0x10361d3840c8f53)) (q (w 0x34d23dac8df194d 0xd744a24017802e 0x94607c82508f6f 0x103206cc9e901b1) (w 0x22745cb440d91be 0x28343db87210f73 0x1f5a3e8c0cd0586 0xa2c37047d7810a))) (w 0x74c29a811d114e 0x2e941df85210a36 0x190c32488c90c32 0x5358fae)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1491011),(4,15089819494550180372486),(5,139094060081216),(6,140754468946125),(7,14094433938448489127998),(8,51509329287318229683920247373133037572),(11,626464157034160845534719443077),(12,119860593524869),(15,119860593524871),(17,119860593524883),(18,810728206269186100),(25,419242000493701092102178197566111518703622),(30,120958896783493),(36,7231862348606625349765),(39,9482387620504831451221),(45,999917878961578119),(47,117661570228361),(48,1085498916467212414),(49,113260906021007),(50,16710819865),(51,13288792199),(59,9335137999111840972962),(80,136902553690209),(85,9187239715325478625365),(91,14362730639),(92,64987511220506084351533190),(94,19647332212727234408218646),(101,761166618121920597),(102,9335173996571569872981),(103,155037179535383),(104,12544200348019135275027),(106,1679524),(108,9335178522162437144738),(111,100067639189659),(112,14363025563),(122,1918569482702643314692),(123,1585389670891126816),(140,1933516),(141,767606847874518221259964350482),(142,139104932995260),(144,7268841412844082880644),(155,1135007721545826428),(162,837764099563708551),(175,139104395829441),(176,4686035998007800537143),(177,1130522268155822230),(182,8191219159922732351630),(183,9224227824150620029075),(184,27808430103891370167140360),(210,1135026966959177906),(211,462801633251024666592253287776828581388294),(212,1135022567033569435),(213,2515298597341762042045660530327618),(214,7748752081750438496603893685411872),(221,762659318182941565120581632004),(222,732948758678933967724783665156),(228,9334863241594775707668),(232,810742502202318980),(237,1324083581899038726),(238,1324087980348203014),(249,819750800968704134),(251,1072075721353374567144484126761),(252,1076474122878681250),(256,1481701871268839432),(263,28082700133124907119996290269784219668),(264,1157564205140181160),(265,314465182133603519358027825172),(266,1139511322381402265),(273,12544348973408069525524),(274,548888),(275,129754453123240),(280,12544222866021097775172),(281,34155733387738089890455572),(282,102266259734690),(287,344386859110597568385045951148187300601877),(288,15385147558008279416877),(291,1139518469945229444),(292,9335178522162772713645),(296,122060555886739),(298,130306893258900),(302,14094708658021262041135),(305,14093884496541143916583),(308,77380587593311189900599458),(311,4685981958660562739208),(313,314470926191642825358326612016),(334,1085481871150817420),(338,869299194305028241),(359,837769598330101906),(361,1139511323186708630),(369,1337626268631859208),(376,31435465893740974772355080),(382,314474552489432276285918773270),(395,126035017979635242799349786),(397,9298023808193998979227),(402,105015844151461),(403,14094393499),(404,9224335911641255731383),(413,32038895677780574549164076),(414,12617949353),(416,999896435800588430),(417,1153027620163887266),(422,869298644079460514),(426,13288464423),(429,869296994006646920),(432,138555311210682),(434,117660026478742),(442,28412966863738020437499911),(443,869299743725289634),(445,9297974257601169399932),(448,8892154896828954067094),(458,945889559296498622124501032982),(460,29319919527918515348176916),(464,11363937490076401287193),(466,80273342496835),(470,3219555),(471,887298196832829572),(472,896305396087570564),(473,950348591616016516),(478,13691822212),(482,1468220762757849094),(484,8191322758109539254407),(487,136902553690238),(491,29319919473864323226796064),(493,8892267487367984693388),(502,626472617190320129635401506841),(504,15053020595190753755202),(506,923326993851793540),(508,11363464594523139973161),(509,932334193106534532),(511,4685968444562810036279),(512,986377388634980484),(513,119860593524899),(515,117660026478745),(517,136901479964759),(518,8276134276314787336632057165553712),(522,104463672172686),(527,92919001415815),(531,8701468188776658409987367395074069),(532,279807698323500492044639010848),(533,115465402853049207104331808),(534,1477237858758156356),(536,1860056472676393039),(538,16174669990),(539,140750441693329),(544,122105677222655503727239217),(546,10957874943722481287176),(550,132505581248657),(555,12986944728737727643665),(558,761192458121568310),(566,824254400864469145),(576,119861130453138),(583,990895282383364229),(584,38385793119740276307787796),(586,5131764100649584568171953173897237),(592,1265564827779727392),(593,37783433282889047305846804),(606,1535760461839237140),(608,1783483730447679532),(609,122609909481627),(610,9150274191577006022788),(611,15200680126069894455316),(621,761177612097077272),(622,168797668150216573936684183442075429158916),(640,29319919473864321951539220),(645,138554573168781),(657,132504440135849),(665,1949831),(666,344407131216786655979493631689915734630420),(667,131957436039342),(671,103065612032038857484017719),(672,1639371844329504812),(673,1639378441399271468),(681,112713096601764),(682,29319845686869884097691656),(683,1135039063399170220),(688,1648379043718479918),(689,616566681348971371231901180001),(692,120411020517526),(694,131957435981998),(709,19647332235247982129479712),(711,77380587593334831548014754),(714,936832844864536709),(719,140754199707735),(726,1139547609285271704),(732,1711436584052031547),(733,12544943534329781985362),(735,314474552489432276284576596023),(738,10330415389651463372805),(739,106115020243097),(741,100617260753046),(752,3210102794234831904775),(757,139099228102768),(758,99517480640660),(772,1751936540138848260),(773,999919528296767638),(774,1769950938648330244),(775,1477242804748230673),(776,14020088513050473570349),(777,104465886970006),(778,100617461874836),(779,1823994134176776196),(780,3481897),(781,1842008532686258180),(782,824258248483979412),(783,1261030437799796756),(784,1589788262325714952),(785,16979959972),(786,8855364993670578290824),(787,1139522867991740548),(788,1445708812874547232),(789,1153027619761283225),(792,3481873),(793,972895729159970963),(794,140754468692149),(795,25389988159855548839403526),(796,107764220493956),(797,257511174986999933356833144849),(798,3252503),(799,13691822217),(800,10330613552982870097937),(803,3449113),(805,3514649),(806,3547417),(807,139104932995253),(808,3350811),(812,19647332235236435579535368),(813,1153027619291512994),(814,960734560909759639418044620804),(815,3252517),(818,21103786620225480697445307646606786604),(819,1076477970900910213),(820,3350823),(823,13577312605488242360389),(824,11812544675),(826,3547433),(827,1769972931565568044),(828,14352044320389790793794),(829,2535603290470436149120139872378900),(830,14499618272979467206722),(831,4169401045559093174292),(832,1842030525603495980),(835,15384967400829044949012),(836,12987016787981905371153),(839,3547445),(840,84122707066889),(842,3514711),(845,3547447),(846,32039855025580842439712786),(847,464166252124731609806350583980316898246662),(849,139100503318681),(850,208915598762076),(852,869295345343258793),(858,3547457),(859,1153027619761283222),(860,3187015),(862,3252551),(863,3318087),(865,309519165997544756919495245870),(867,3023177),(868,38388006895679902000398389),(869,11806208974137992675345),(871,14942340130748496445506),(872,129661795582611912733114394),(873,119310904778904),(874,1873550777609060432),(875,3342435),(876,1878068121400131634),(877,100617260572735),(879,10920940892388331929625),(880,10920981424784978264089),(881,12282372271),(882,11400650838089163833364),(884,7969961814377993781383),(886,9298240007366002417800),(888,1720444884026613847),(890,1945622115810689074),(891,3187055),(892,117660026478754),(893,9335183037306936590498),(894,80273342496875),(899,9150584972940603277462),(900,3252585),(902,756685010740740136),(903,80273342496852),(904,13023869716791220797448),(906,1134987379439861884),(909,75264487672041932298829921),(912,80273342496894),(914,1080944183911415920),(920,3481969),(921,963850593599782998),(924,1860053722890649650),(925,819735405523927094),(926,684627416702812184),(927,80273342496864),(928,136354073264332),(929,13289054377),(930,8191223658023996309654),(931,115759333124481663594061846),(932,56826646987983072070380302455355416580),(933,824258248953725061),(935,1535784652907249672),(936,38386863152510234679238678),(940,103366375415941),(941,12987016787981905698841),(947,8855121781692070961176),(948,16107552934),(949,1139548159443697837),(951,8191178622027722571918),(953,99517144965267),(958,13503521126142391672878),(962,9335043386134995566646),(968,37480722203628425615786028),(969,860283745827127432),(974,981897982155882520),(979,9335137967774550909013),(980,945824577910313303324905447468),(981,4612194975767178092576),(983,77380587377136758049489041),(985,112713163833498),(986,7464233777429549249599166499799088),(987,16980025491),(988,12282380423),(989,98967322140813),(990,123314344747336099095494722),(991,83572547723273),(993,1126006022332702901),(994,12101573076292473487368),(995,14832672933),(997,28412966877236173258014740),(998,112163407962277),(1000,76473745393425101898834005),(1001,1396149423549374502),(1005,12617996332616565071891),(1007,6267579036338457927587399062421522),(1012,1085463728806477957),(1015,100616857993366),(1018,1531314038964371476),(1026,15384967400829514850324),(1031,16712081601),(1037,792336940066679315466660741152),(1038,762659318920820336917485920260),(1043,3481929),(1048,1873533183275270192),(1049,869296994543485073),(1054,1153060607593136290),(1060,14647012062339038109700),(1061,96718677692073663508422681),(1062,33853944816841031409844268),(1064,1720444883154198590),(1065,1076474123281416342),(1066,8191327264454925795460),(1067,5050914267212738636941036144566326),(1069,2576128490155799620174094575067180),(1071,136349240836228),(1073,8855513633352156889238),(1075,11806425149670160670752),(1079,3468402264857574031380),(1086,106115557081250),(1092,119860593524832),(1098,1135044011469275200),(1100,1116998822943662096),(1102,109413689344135),(1104,119860593524862),(1111,2892073),(1112,2892057),(1113,29319919527889374464344072),(1114,104465887043734),(1115,103366241099909),(1116,1720444885033271358),(1117,1540282755446382614),(1118,95118830026900),(1119,114860497212369227316109380),(1120,1720444882952806462),(1121,11363577188362718978073),(1122,11363577188362450542617),(1124,3383639),(1126,3383607),(1127,18740379517029239962648584),(1128,18740379584583234373206036),(1129,25691961310803128658108438),(1130,3416445),(1131,1589839396126556220),(1132,37783433354953239219109968),(1133,38388006945224996063715360),(1134,923346238124015764),(1136,626472924365799705715160047701),(1137,84122639843412),(1138,1153060609606951132),(1139,15385147574503235821645),(1140,13023973324872827199510),(1141,37480611406061045989883941),(1142,38388006882169101775986713),(1143,1531274456680013844),(1144,28412966863738020437475350),(1145,3383679),(1146,112162267005060),(1147,84122774044758),(1148,990895283725705364),(1149,3121521),(1150,309521886228302930912586989648),(1151,34155733495837675690860564),(1152,12101532540045590077457),(1153,106115691282594),(1155,3121473),(1156,111229919670200760267186217),(1157,277332120402534598015944507438),(1159,3137889),(1160,38387453493361538668937248),(1161,3121461),(1162,141295700901952),(1163,3416405),(1164,131953677639830),(1165,3514721),(1166,2892097),(1169,3449173),(1170,16980025517),(1171,1153027620096721041),(1172,13154820265),(1173,14093884496543291547703),(1174,3137857),(1176,2629943),(1178,1139522867991740551),(1179,990904630581239962),(1180,11363577185613537116185),(1181,3137905),(1182,1153060609002799292),(1183,1153060608666992819),(1184,38388006895667805359087654),(1185,262470492037476332793191841836),(1186,12617949331),(1187,1315084628981489668),(1188,11806425167262682431505),(1189,16980336855),(1190,1076477970900910214),(1191,84122639433780),(1192,14429888659),(1193,3416373),(1194,26296571794562482562048004),(1195,837764099563724943),(1196,25692699239112873404039188),(1197,25692699239113973116993556),(1198,29319845709414273399390228),(1199,139100503318676),(1200,140754468700333),(1201,3514709),(1203,61147003104704681136571173945312116802),(1204,14020088513049064382509),(1205,9335052421375286984858),(1206,138555177173184),(1207,25994340335139282386731012),(1208,1819512527466643500),(1209,115465033918152339079282710),(1210,869290946692694152),(1211,118759403757704),(1212,1153054008711544994),(1213,131957436039345),(1214,1391681012522254396),(1215,1343597),(1216,314474552304843223513463930918),(1217,16107839694),(1218,14905446628856175190060),(1219,11437553318590417354790),(1220,15972491303),(1221,4612122914324513988628),(1222,38388006873149807557795872),(1223,106115154460822),(1224,118757524570245),(1225,1157563654847406216),(1226,963879734416162958),(1227,120410617634994),(1228,1387154318989631508),(1229,118757524684933),(1230,21103766337815877045774883699355557951),(1231,1585320401322909713),(1232,139100368961689),(1233,3449175),(1234,38388006850642805812371511),(1235,3449161),(1236,31435650401719606072344584),(1238,31435650401713008331194376),(1239,3449143),(1240,3137847),(1241,38387896201690914952200230),(1242,1585320401457225760),(1244,1933381),(1246,138554572898500),(1247,1010197459362789713817104908354),(1248,1139543209829392546),(1249,1139514621721690274),(1250,3449129),(1251,1359943),(1252,16711868569),(1253,16979959941),(1254,137453047865527),(1257,999903580948422798),(1258,37783433305410893599178784),(1259,1387141674270367780),(1260,10330613552982870114321),(1261,12618144956902162448454),(1263,2793801),(1264,16118796210822107677073306359364239380),(1265,16711860376),(1266,16711352407),(1267,38388006895683750760792096),(1268,139100905914530),(1269,99517749108884),(1270,16980222116),(1271,1720444882952634419),(1272,11363577184513824161817),(1273,139102315307155),(1274,38388006895679902000398401),(1275,277331515939624790701357154348),(1276,1396149973036736550),(1277,1126004373065261234),(1278,14610298737421724516418),(1280,1711458026743873628),(1281,34155733495824480477544465),(1282,122057536102550),(1283,103366240837765),(1284,1153060609606951100),(1285,9445602263833278513314),(1287,6051203161248875905109),(1288,37480611406062145702838309),(1289,11437553318590417379366),(1290,1787965337157812228),(1291,139102919475378),(1292,1343557),(1293,1711437685778513980),(1294,1585329197751713824),(1295,1589806406750928928),(1296,29319919527907518889558048),(1297,1122439),(1298,117661570228358),(1299,37783433354950489835978772),(1300,9445872482560035274900),(1301,1540282755446382662),(1302,309521886228293921513503588400),(1303,19647332235247982129446932),(1304,1585329197751697440),(1306,314474553079800153584981114928),(1307,107764019208356),(1308,869299194304995473),(1309,3514697),(1310,2695465),(1311,12101532530699741241361),(1312,1387238431629156402),(1313,1080943083862237225),(1314,140750441808034),(1316,999903582626168977),(1317,6051095073206538248212),(1318,131403921899695),(1319,14905446628855839596585),(1320,4612100396326377136148),(1321,4612100396326712680468),(1323,1396207697397170198),(1324,4612100396326712680473),(1325,27808430157955459302195208),(1326,13154230309),(1328,38387453479834795660148768),(1329,103915996954786),(1330,10330424401798990340103),(1331,114860497536637747409420373),(1332,8191178623127905386646),(1333,28412966877248819520938009),(1334,1080943079768596521),(1335,16980582641),(1336,120410953179314),(1337,115461406023858),(1338,990895283188695173),(1339,8855301943827497287845),(1340,14093884496544365551703),(1341,9298239956233342033961),(1342,37480611392548597437677612),(1343,1080943081043664937),(1345,13577312605488242499632),(1347,12544168821175563223049),(1348,102266125492391),(1349,15385147558010427047996),(1350,1139516821281816738),(1351,12101573072442370629640),(1352,12101573072442370629657),(1353,120958897053836),(1356,8855301925678172479529),(1357,32039855016569794759639046),(1358,1157562001888608368),(1359,77380587498732848476881044),(1360,1720444885033402430),(1361,4685909893919564873760),(1362,139102650851475),(1364,2629913),(1365,2531609),(1367,1927609368179474524),(1368,1396163717401862163),(1369,756695457309204614),(1370,16980582593),(1371,12618144956902162473030),(1372,1396149973036507155),(1373,118210453495986),(1375,2576128490155799620174094440783916),(1376,8707709976289488437393),(1377,84566322259472694372963055246410056135807039239798804),(1379,1531277205727518788),(1380,15237582613718174720038),(1381,12987079838376621940768),(1382,1261030437799796758),(1383,16979959977),(1384,8855513621256522236069),(1385,9335174030107480490077),(1386,136354408882380),(1387,9150557956291044147350),(1388,972895727079120967),(1389,103366375415956),(1390,131955422757063),(1391,1531345375045763092),(1393,792728651904958600),(1394,12987016787981436035104),(1395,12987070831176964505632),(1396,208924121587772),(1397,136353871487108),(1398,139100369002632),(1399,837766848812695697),(1400,1720444882952527919),(1401,14093884498193632993367),(1402,114859759342597481028755488),(1403,1711436584052072507),(1404,10330559504839539228677),(1405,10330559509787811454981),(1407,210015244607582),(1408,1720444882952609847),(1409,11806488233050628382752),(1410,108312969494662),(1411,940944446718709459338985570348),(1412,314466089639728548515462455318),(1413,972895723387936791),(1414,14093884496543492988990),(1415,1720444884026376251),(1416,1085481321462112396),(1417,1837530228068040750),(1419,15973408943),(1420,16174735535),(1421,31435650401713008196976648),(1422,1531274456948449348),(1423,1343637),(1424,4169401061503622692881),(1425,139104865722574),(1426,9335115471767049961634),(1427,31435023095294520595759112),(1428,9445818439365111021713),(1429,1121515609998917656),(1430,936845489248256133),(1432,1477288986652753928),(1433,103364428922973),(1434,122408425186410819356295234),(1435,119688342092277903713206338),(1437,12987070831177568526368),(1438,1085473625552068770),(1441,1265564827913945120),(1442,29319919473846178935898120),(1443,120409140920460),(1444,108863866339462),(1445,29319919527918515347783700),(1446,1860056473280561214),(1447,887308094182588581),(1448,38387896273767753061204000),(1449,1720444885033402462),(1450,990904630581035153),(1451,792713258406576263),(1452,1589840495839526974),(1453,131957436063918),(1454,1837515932202229766),(1455,11437553318590417379350),(1456,999917878962176071),(1457,812187197062818173496804802585),(1458,1477290084553752584),(1459,141304224194729),(1460,963870936913952918),(1461,16712056958),(1462,14020088513050138124341),(1463,119861130453143),(1464,140754200223897),(1465,1585329197751713884),(1466,1585320401456799761),(1467,8191282194922742087814),(1469,972895729294188692),(1470,29319919527919614859411478),(1471,119687567256963715040862274),(1472,279807698175895011507852148768),(1473,118757524668551),(1474,1157562001754292308),(1475,103366241132692),(1476,16174719149),(1478,1622127),(1479,16712056929),(1481,84122707042437),(1482,1878069770264944700),(1483,13289054343),(1484,12148162693),(1485,7121298999747663904913),(1487,12282405037),(1488,1531276106215890964),(1491,1387141674270367764),(1492,1724929240522702916),(1493,1117011466186334359),(1494,10330613566177009647636),(1495,103670074941846170930438166),(1496,16711016545),(1497,14362656902),(1498,129755057127592),(1500,103366241099924),(1501,9335174030110164943016),(1502,1950091627557437460),(1503,1139548159443837116),(1504,136349710721158),(1505,8117540273316076634245),(1507,9445818463005617553553),(1508,761192459732680849),(1509,15385147560759206117436),(1510,11806353092076256960529),(1511,14093884498192558989367),(1512,1914087020935282696),(1513,15385134050509878386741),(1514,19948973304261589440970756),(1515,1950087779065298964),(1516,999917878962176135),(1517,999917878962151559),(1519,122060220809351),(1520,1261021641035644935),(1521,16980517028),(1523,1182081067942341869590793875923554139732353032),(1524,262463237744553761983627837444),(1525,14020088513049064284205),(1526,115457101809195093984813111),(1527,869298093988085922),(1528,1153060607593439420),(1529,1130525566757953671),(1530,1153027620096778402),(1531,210469454010749894714980565017),(1533,1135039063399170237),(1535,99442930205252239411716104),(1537,111225344864159681416273961),(1539,936861434247258248),(1541,15973408937),(1542,1085480221950484616),(1543,118759403757718),(1544,1117010365600940180),(1545,136349710737540),(1546,75260318293497875513704528),(1547,1134986279256858705),(1548,96768365756549),(1549,1071974372884406441),(1553,1324092927747874822),(1554,972870438513459345),(1557,314470926191642827008533577776),(1559,14093884489946423287870),(1561,262470492037476332790507159556),(1563,96768366002309),(1564,1153060608667254963),(1565,968389931113570457),(1568,14429765767),(1569,14429790343),(1570,119687567288493311217205314),(1571,1648379043718479921),(1574,8458066894132187202632075520262194),(1576,968374537145335961),(1577,10330559516384411435016),(1580,103367843486942513972305945),(1581,13691822229),(1582,129754453082280),(1583,92919001432197),(1584,12617996332616565317651),(1585,999908531435126919),(1586,122059146903687),(1587,56494056017969720086977077815275610133),(1588,118207768854664),(1589,118210453495974),(1590,15089914069593136472110),(1591,4612122914324849532953),(1592,1472713363241877508),(1593,11806353092076257017881),(1594,92919001407633),(1595,1711436585126027349),(1596,10920940892388331913241),(1598,1652879341253935148),(1599,103364026269789),(1600,96716463884617087231197205),(1601,1878130793160286290),(1602,4786963141014763290194500720959570),(1604,12987079838376689066064),(1605,12987079847173117673559),(1606,10330424396850718212115),(1607,1396149973305188390),(1609,983009018435182895615164186628),(1610,12101532530699741241369),(1611,17613609726801645310645872814238875652),(1612,2576170584953281332432423753203756),(1613,11806425149670295044137),(1614,15089828501747556081668),(1616,12986944723789992796192),(1618,32038674249289998237229062),(1620,14905541226988472623148),(1621,13691822227),(1625,111225344837124888237309997),(1626,119989023840511190087385094),(1628,115465033918169381509677135),(1629,7748447760357436604563),(1631,89464347790445215033270289),(1632,846840451219166216171825692679),(1634,111230030337156604477898832),(1635,14093884496544365289527),(1637,104466155225230),(1639,1639371844329504829),(1641,10920940892388331790341),(1642,227056332455986),(1644,11363487112520941248532),(1645,123315119627687931564097602),(1648,140750441906359),(1650,445892648201404420),(1651,7305658333200229924999),(1652,1720444882952626235),(1656,119688268305299409180672066),(1657,1000352269719158944143560359977),(1661,111225344855152482161532969),(1662,1134991228871409788),(1663,106115624304689),(1664,981897982156111924),(1665,104465886920839),(1667,981897982156128310),(1668,1135026966690889852),(1669,16174653609),(1674,139100369002644),(1675,139100369002517),(1676,6715425574331791884309),(1677,14020088505352482988085),(1678,114859316620739711664037924),(1680,14905446628856040955950),(1681,810731502253547541),(1682,139104395755684),(1683,1540278906819895303),(1688,1085463728806461576),(1689,139100503318697),(1691,792729751416569992),(1692,84122639843424),(1694,11806425149670294937632),(1695,9335043388883439091857),(1696,1012737713966424133435226759174),(1697,105015642783906),(1699,9334809190150695190568),(1700,12987016787982039916561),(1702,3136189716049103593478),(1704,1117010367480012823),(1706,15089819494548301324294),(1707,14093884496544566591535),(1708,100617059377302),(1709,131953677680809),(1714,118759537975444),(1716,38386973832974677137874966),(1717,131954751422630),(1720,13023910283276955811888),(1721,122406949266701350246432772),(1722,32947139582506186584784942),(1723,13221789828),(1726,815247201072857241),(1729,3023169),(1730,1359983),(1731,1720466325644460094),(1733,1157564204603179156),(1734,1135006621899997308),(1735,138554572898436),(1736,1080981572138901638),(1737,1661864000788758560),(1740,1914087021606387720),(1741,9335183037306198368418),(1745,117660026478743),(1746,689133765914558590),(1748,824253301151514774),(1750,9297983264800222707799)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2599016 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26840e78da510c5 0x22445c78a6f0f6e 0x20bc29a87a50faf 0x2c1c38471091a) (w 0x14d606687d10ffa 0x12ca3e8c36318e5 0x1fae24685af0d46 0x12344d081cf10ad)) (q (w 0x215e0058823070e 0x19453787eb0f1a 0xa2c5d882728fd7 0x1e7c276845f0a4e) (w 0x231e1b5879910cb 0x232e2768bb11855 0x1cfc0928a2302ad 0x2384293828b1196))) (q (q (w 0x4044d087b7039e 0x330454d48df8016 0x1a6c33a88c91562 0x241623887370e56) (w 0x23245588d271535 0xf74106866b119a 0x14e40da890519f6 0x11c41da850f0a26)) (q (w 0x237a1eec28b0a4e 0x29bc46388df86d6 0x1fae00580650fd6 0x1fac1688d4713c9) (w 0x424537871a918f 0xe1c24687f11ad2 0x2c46382ef0fd6 0x1da29ac0cd0a6a)))) (q (q (q (w 0x27a42f285e90b86 0x170c567823480ef 0x286456140d981b2 0x1c8427584e7038e) (w 0x424092811f13c2 0x229c448845f0e36 0x123440b87a514de 0x894005838708e2)) (q (w 0x14d403284db05de 0x2040a744db913e 0x42438d47eb8332 0x2324482c8bb118f) (w 0x13b41c3848d0dba 0xe2c2fb490d9046 0x1bfc3b1857d0a0e 0x1bbc46486950e62))) (q (q (w 0xf4c2878ab70a72 0x117c4868489076a 0x20a44118bb109da 0x2c2388a6f0816) (w 0x1e6c20388248717 0x194246838b0196 0x278c53788e080cb 0x14fc3fa438b891a)) (q (w 0x2412205c1b508e2 0x15642fb875f1346 0x1234276853f971e 0x1bbe1b582ef070e) (w 0xec10747f58ade 0x144c4f683b5077a 0x28ac2788a9a841f 0x23242188ab11a4e))))) (q (q (q (q (w 0xb741e98685119a 0xae410781b512b6 0xe2c3fa88871016 0x2c032836b08e2) (w 0x2bfa107c53509b6 0x221c5e984ed0eba 0x32c298852f101a 0x136c0328471041e)) (q (w 0x55425940658a6a 0x7142d58d8b0b5e 0x123429a806515da 0x74c431851c80cb) (w 0xe1c5af8a130212 0xc2e2d1830a841f 0x1e8400583ed1025 0x8521c5c065112e))) (q (q (w 0x1940e4838b0fb2 0x1f7c20582dc8393 0x225c42e8d69022a 0x22ac032800b0572) (w 0x7244158813111a 0xca411a41c980ca 0x24944e186fb1a86 0x123410ac2c30b96)) (q (w 0x19441581c90fb2 0xca447f88a28653 0x1e840ce87cb0212 0x194455888d09da) (w 0x1a8c0e443298016 0x1fe469981c88717 0x194415838b0652 0x124c08482148653)))) (q (q (q (w 0x8563ec8471091a 0xe2e6a18a4914d1 0x1d421f6c1d31035 0x1e84455811306d6) (w 0x102e03283290016 0x12344468d511ad1 0x22ac276840b0392 0xca4032888d0016)) (q (w 0x2bb44f6863e80cb 0xb720e4c1c51252 0x3944af43298372 0x136e0898d688817) (w 0x20943f2823f1051 0x1d6a297c005105e 0x2c9c32684830e16 0x149c042845f029a))) (q (q (w 0x44c6b487fd114e 0x2c0ce864f0a5e 0x21942fc859e8a5f 0x1e243d2878d06d6) (w 0x14be205800b0a5e 0x245c39a87b50909 0x116c64a86c51476 0x9bc27883dd17ce)) (q (w 0x222c3a8828b0a4e 0xd741b58113023a 0x1fc44488823010a 0x142978799110e) (w 0x172400580cd0816 0x18521eec06508e2 0x334072840b824e 0x1f5a22dc3dd00ca)))))) (q (q (q (q (q (w 0x14be0058387091a 0x215c1b588c70ea1 0x2c2768387091a 0x2a297c52f14de) (w 0x22444118a6f11be 0x33422d852f0fe2 0x33a453e40cd87ba 0xe3c13d828307bb)) (q (w 0x81222dc19d18e6 0x11443de452f949e 0x5342838505193a 0x1bcc464864d0dfe) (w 0xdac4158085042a 0x1acc3b188a308b6 0x6742138813047e 0x17243d080ef01e2))) (q (q (w 0x1fe442e889700ca 0x228a10ac00b09da 0x19440987a7092a 0x106c0bf423f8ff2) (w 0x151428783bd09c2 0x3d4013835d01ca 0x19408b82d1027e 0x13b4415836b0ea2)) (q (w 0x334a22dc00b0d46 0x117c29383e9147a 0xa422d88a30516 0x1d4408b80f50062) (w 0xb44351882b06d6 0x2c10a813f047e 0x1fe444688ab09da 0x832066c065019a)))) (q (q (q (w 0x18a44a44215888a 0x56211fc19f08ca 0xd040b64445811e 0x116e39886968683) (w 0x16c224ac16502e9 0xb2457745358bf2 0x87a181c303043a 0x10f40e38595056a)) (q (w 0x2b3c22587210ad6 0x16bc0a9811f1b22 0x224438d841f171e 0x117417785ab0bf2) (w 0x279403280e5091a 0xad60058387019a 0x16ec3c2841f1765 0x11c42468407121a))) (q (q (w 0x2c06689e501ca 0x16ac2fc82b500ca 0x59c2dd817888bb 0x78c544891713d2) (w 0x107c5678bb30d26 0x123437787c9041e 0x2c2fc82ef08e2 0x117403280e5019a)) (q (w 0x83e4f282b50b56 0x1ffc1b58a6f0a7d 0x202c40b84ed080e 0x3344f2848d041e) (w 0x192005c00b070e 0x2e066800b1a2e 0x83e14382810d01 0x12c40728bab1821))))) (q (q (q (q (w 0x204c07887a1091a 0x72400580cd00ca 0x10441de400b819a 0x23244e389da80cb) (w 0x17c4215899c819b 0x1d944da8aff1182 0x7261d585990e16 0x216a15ac4b30a69)) (q (w 0x14042fb89b508a2 0x190c47984ed0de2 0x2140a7864d0e16 0x254c66c88a7033a) (w 0x224c042814f0c8a 0x2e3c2ac819d10b2 0xad624682b50cfe 0x148428983bf1661))) (q (q (w 0x2c15a886a8757 0x101e0058872856b 0x201c00587ed056a 0xad600587950016) (w 0x141a22ecab51069 0x22c40a444b19ae2 0xad4005845c8a6b 0x14fe55a878e856b)) (q (w 0x1656042845f1689 0x297215ac2b5080d 0x21431045b1876a 0x18861968a4e8b77) (w 0x6ce0d981b1060d 0x141a31fc24b0a21 0x27c39041ad835a 0xe3c22083908c9f)))) (q (q (q (w 0x6cc3f744419952 0x19fe05881948367 0x2c40ca843b018d 0x1bbe6d183648d47) (w 0x207a15ac2b5091a 0xad615a86fb8016 0x118c38dcd990c91 0x21ca3a8c7eb0102)) (q (w 0x32a23c2c00b156a 0x24400b47a7850e 0x16646c285f0802f 0x33647984ed019a) (w 0xe4a3dac3b10e85 0x34823d3c38f0f4e 0x110622087a70442 0x67441a47a78c2e))) (q (q (w 0x44c005814910d6 0x13b41ca8c588faf 0xbe45af81d31072 0x190c46688c911e6) (w 0xad415c81130fae 0xe560058876856b 0xccc17082390725 0x1e1415a83948473)) (q (w 0x201a15ac00b100e 0xa1c24847858016 0x2c3ca47d78666 0x317215ac2b50fbf) (w 0x16cc6c347ef92c2 0x51c03887a68feb 0x532038c0e701da 0x190c03884411ae6))))))) (q (q (q (q (q (q (w 0x51e07380ed0d56 0x3b408881410f4d 0xb5c1c647a781ce 0xc0c13c87d09037) (w 0x35240378775043a 0x1aac32186ff029a 0x33408484ed033a 0x79c1b28b8510d6)) (q (w 0x207c41a87c10b56 0x2ad400585c9091a 0x32041064303880e 0x192c30c86b306cb) (w 0x1c4145814d0c92 0x192c32686b30392 0x23cc57f819d159a 0x124c23b84970752))) (q (q (w 0x1e9a038c8c909da 0x141c1d3870b0d6a 0x50c276845f1636 0x6ca0a1c5270282) (w 0x2c43541c98452 0x50c29380708753 0x211c1d4819d028e 0x2c43887ed10da)) (q (w 0x50e2d6883480e3 0x50c0388a6f080d 0xad4203800b091a 0x26c44b940718606) (w 0x13b41b58b5f175e 0x20d42fd859e8287 0x44c20383a90286 0x3252038c00b00e2)))) (q (q (q (w 0x1c440341478a4e 0x1cc5ea40718016 0x1ad433a8364856b 0xd965a1814c8607) (w 0x3182038c0710729 0x1c43ef439588f2 0xdc40ea89f880e3 0x117c14583d6880f)) (q (w 0x30605680c087af 0x184a24bc6811625 0x10ec2c9437786ee 0x63426181948877) (w 0x1dfa261c0af0d46 0x1c6c0a7459f8102 0x80610083e68b5b 0x2fa2351ca570a41))) (q (q (w 0x100c1d9471b857e 0x1e9e072814a8807 0xef23e8c2af0439 0xe42123c24707e6) (w 0x26123efc36d04f6 0x211e1c9838f050e 0x327242bc08902ad 0x23240d6407980f2)) (q (w 0x9942b041ad91e6 0x16c410648598be2 0xa340418a3f0b02 0x14ac2968cc48b63) (w 0x1b3c690884690b7 0x11e623c87da90c7 0x8623edc28d197d 0x17f4420421984d6))))) (q (q (q (q (w 0x1c4428348658bf2 0x67c14484610106 0x1acc1f686e08e23 0xa2c324864b0c32) (w 0x12fe25f84e287db 0x216e449845f10b5 0x146a463c9c9112d 0x4ec18248df8aca)) (q (w 0x14b429885f306c6 0x4ec3e782d291c3 0x135426342d390f6 0x238443680e511e6) (w 0xb0c3e7852b0c3a 0x221c169889b0276 0x132c24542d390f6 0x224c1e889171776))) (q (q (w 0x16545a2889b0c8a 0x21429588db029e 0xf4640687f301e2 0x2e6c44d832b1315) (w 0xc1421b82c90bf6 0x6743bd883b06fa 0x1f3c09d83d10336 0xf4640680f1112e)) (q (w 0x224c48b8adf1775 0x53c1f6889b0c8a 0x263c41d819d18de 0x4ec25685a508de) (w 0x21b407883d109ca 0x225c40687f3010a 0x117c46c43d18e86 0x226c44984e509aa)))) (q (q (q (w 0x16942fd85ff095a 0x20ec09d898f086e 0x14ac0cd819d0ef6 0x226a1f6c5310f9e) (w 0x14ac46d850515a6 0x13545dd889a8c3b 0x12b423784870996 0x224c30e84e50276)) (q (w 0x245c413870b1522 0x53c32286490c9a 0x21443680f107da 0x20341e887430fe6) (w 0x28418443d1912e 0x31bc41d83ed86fa 0x1dee4cc84868c3b 0x269c54889190fe5))) (q (q (w 0x236e4498a310e06 0x1fca06ccd5901b1 0x236c26580d90466 0x187444d8a6f1126) (w 0x1f3c09d886d01e2 0xfb206cc3bf101a 0x3640ce883b0276 0x52206cc89707a2)) (q (w 0xb4c06c423381e2 0x227c463879b110e 0x325a06cc82510f6 0x149c54142d383aa) (w 0xfb60cf850687a3 0x21dc41a85b516d9 0x2274512461d8bfe 0x14841838565093e)))))) (q (q (q (q (q (w 0x1ac0f947cf8a3a 0x2562035c51d0a36 0x15f20dcc1b90772 0x9d41c241f39b06) (w 0x30dc04b821c904b 0x164e2218592812f 0x936288824d18b9 0x21b6277855b0bed)) (q (w 0x3bc0a7802d0915 0x1c0448b870b0c9a 0x5340148148913b 0x2bd457b84c0918f) (w 0x238630385e891b7 0x5be2e1834502dd 0x12921a2c33907f1 0xecc25243f98b4a))) (q (q (w 0x1bec41048ff8762 0x16c623185b08df7 0x150e340871f0a85 0xb44093894f0c29) (w 0xc1c0f888e2920b 0x33434282dc921b 0x2c7c59581b510d6 0x4fc47181f10b5e)) (q (w 0xadc0728905100e 0x16ba066c877121a 0x5fa066c0cd02a2 0x125438748e390fa) (w 0x28c5118098921b 0x21f40ab817f014e 0x3342d5860506ee 0x49c2468b690ade)))) (q (q (q (w 0x2d4a053c5c90f82 0x246637f88f31762 0x72405384cb1916 0x29e43b84ed024e) (w 0x28c044808f1219 0x67c0ab87750366 0x24345d884b0921b 0xa2c22f852713d2)) (q (w 0x1fb4053887508ba 0x1f0424684ed16d2 0x49c0e48877019a 0x29c4e48868814f) (w 0x3346b240a790d6 0x243429c863e88bb 0x1ad446a838f0c3a 0xd8c45c87650eba))) (q (q (w 0x2cac27680cd060a 0xcd40d9845d027e 0x21c44358a6f10ea 0x21dc4828807014e) (w 0x1a3c52040cd8b56 0x15642c18af30eca 0x16ac06682b7171e 0x29bc43a8877066a)) (q (w 0x2cac4358905100e 0x11740538871027e 0xddc153865a819b 0x72406688350bfe) (w 0x49c05388710f82 0x33643e839c814f 0x1bb20ccc1990d95 0x6c4290445d8076))))) (q (q (q (q (w 0x187615686708963 0x148428e85651449 0x1f644e481b1003a 0x1e1c11681b10ed2) (w 0x18fe0d78510803b 0xae407580f30021 0x196e0758cb48023 0x2d82376c4af10bd)) (q (w 0x15c4b7478789ca 0x3de48d80f690d3 0x2c3a482cd931505 0x14ec45f490d86de) (w 0x24c463948bf876e 0x15bc3b4491f85ee 0x322116c22d0362 0x24861de841b0822))) (q (q (w 0x12a2492c13b0715 0x8b41d983b10dda 0x22240ce879d11ee 0x8b41fa83fb0802) (w 0x172c4f4492f891a 0x1e72499cc390bd2 0xcdc4c246ed8dda 0xfd44de494f908e)) (q (w 0x256e11683af0ade 0x21a23dac22d0f69 0x2a4436f814d01d2 0x2bec04285950a4e) (w 0x269c3da870d0516 0x1c2c381864d0cea 0x2224387845f0a0e 0xbbc09d84ad09ca)))) (q (q (q (w 0xfec1d88401074a 0x123411683b307ea 0xd545644595925e 0x1aac11683b114c2) (w 0x2b321aac36b0722 0xd5427284ad0212 0xa2c1c886af0c8e 0x24bc11683b30762)) (q (w 0x165439d872106d6 0x53446382b486ab 0x23cc3238d5705f6 0x1abc2cd82c1119a) (w 0xdac1c8891f0d56 0xbdc039871a856b 0x26bc0a688c71572 0x192c5d6471b8c8e))) (q (q (w 0x345417b80e50d32 0x1abc1c78a7d057e 0xad414382810e36 0x234c012895b0b92) (w 0x12b444481090e1e 0x10041d286fd09ca 0xecc1fa83fb0762 0x1c841b5892f045a)) (q (w 0xd5438685950e76 0xec45c685f6856b 0x28744444355845a 0xad41aa87631236) (w 0x10042ca873b06d6 0x24bc11683f507f6 0x136445f42b58e42 0xfd415a86ec86ab)))))))) (q (q (q (q (q (q (q (w 0xe96116840107f6 0xecc1d881290951 0xfec1fa82b50f3a 0xad61d2822d0802) (w 0xe9607480ef0c2d 0x14da0dec1d70379 0x1006290851b04e2 0x8b41fd83b10ade)) (q (w 0x1bb60428c528b2b 0x1bf61ce83250745 0x23e2386c4d50a05 0x1c6e12a85150496) (w 0x53a3dac245146d 0xe4231bc14d0c6e 0x1cca434ca4f130a 0x128a45fc08d0126))) (q (q (w 0x1b9416f859b0b3a 0x128e0cf86ca85bf 0x1b2e4a988d51a39 0x1b9600584d51159) (w 0x17662d185d905cd 0x1422463c5830a1d 0xd9247cc45909ae 0xf1c46f4365810a)) (q (w 0x32421f80be923f 0x24be2a3850e887f 0x128a4adc3350b15 0x140a251c4610c52) (w 0x532314c3e115b2 0x2d224afc07300a6 0xcc4169406780ce 0x5dc18d817e92c3)))) (q (q (q (w 0x6ae22981aa8637 0x25c2229c35117f5 0x25d24b2c7df166a 0x181429b80a100be) (w 0x34024b7c4470802 0xa0453e497389be 0x1e1440a4975850e 0x12bc0948c248f0b)) (q (w 0x6740cf878b0eda 0x118425087ea9333 0x127c0e48d6a8943 0x26ae0f38743133b) (w 0x1424572886d09b9 0x192c48d8765175a 0x1a6434d807300f6 0x2a8c22f82fb119e))) (q (q (w 0x2b9459b48cf86d6 0x1f4c4ba49af8a0e 0x1ad434d8c73071e 0xf1403d83e292eb) (w 0x21b435e88491536 0x1b343858765135e 0x233c087810b12ea 0x2a8c22f880d1006)) (q (w 0x37c0cb46bd86d6 0x15b42d3827504ee 0xdac3b28b8f0fea 0x205455a88010ffe) (w 0x1ec57c48cf902e 0x2ae44af828117aa 0x1ad434d864d18e6 0x127424f8499119e))))) (q (q (q (q (w 0xdac35e81d30a42 0x200c40389ab0ffe 0x20044cc881703ea 0x27243c58815156a) (w 0x16bc40887851012 0x4e409988fe8d7b 0x29bc35e48cf90aa 0x2ec45c046bd902a)) (q (w 0x117c35e87e30a4e 0x17745e148ff9022 0x16a428788cf0422 0x18a428183b509ca) (w 0x1cbc39a89a71236 0x12bc0948bb11806 0x1eb447f819d0f16 0x149c3c28809102a))) (q (q (w 0x1f8c408828b08be 0x257c31b42118d7a 0x32540a786df0906 0x200c3c58085033a) (w 0x1f8c145845f0a4e 0x269c39b86750c9a 0x202460189c90e5e 0x1f8c22f85270f0a)) (q (w 0x20441088bb10d7a 0x1dc27089728423 0x2e3c3d685650ace 0x84640a82110bf2) (w 0x20541088ab51001 0x106422e42119016 0x11760e385110a26 0x1eb423e8c430765)))) (q (q (q (w 0x18de09981908c53 0x8442da84d51829 0x246410846bd88be 0x1cd6276886e8dbf) (w 0x13543c2c8d70a05 0x235e070832690df 0x28c247fc2bf05a5 0xdc419d45bb8b76)) (q (w 0x1b7c5b9433b86de 0x8a429c8c5c8dbf 0x117c2bb495f91fa 0x25d62d7881292e7) (w 0x204a4ccc6bd100d 0x1d1c45c49ab901e 0x26be0b481928e8f 0x3e10885b5001d))) (q (q (w 0x32541dc81bd1535 0x1a6c33a89a71572 0x197c00787650ebe 0x14ec29e8b37157e) (w 0x16d440688030b9e 0x1354042852708be 0x1af427784e90422 0x17bc36188fc837b)) (q (w 0x23cc007836f06e2 0x13a427781bd0e9a 0x16d440184d50d7a 0x1f8c293845f0422) (w 0x149c1428580837b 0x16540d486368d7b 0x1f8c22e8c430c52 0x17bc40488fd0a4e)))))) (q (q (q (q (q (w 0x266426a816109ca 0x16d42e4845f100e 0x200c361836305de 0x8441b889ab1022) (w 0x18a640b836f1026 0x84426784e90dbd 0x135440346379026 0x1d8c48d85030dbf)) (q (w 0x156c22a84ef16a6 0x18a222ac8130422 0x26ac40884550c6e 0x44c3a34455902e) (w 0x70412b462989da 0x28e415589030146 0x1a2429c832b0eda 0x235448d85cf0ba6))) (q (q (w 0x6f4007875d0ec6 0x58440484af0f16 0x201c26a85b50f5a 0x204422a821112ea) (w 0x3e40988171356 0x169418480a10959 0x139455d837d0276 0x26ac40888171332)) (q (w 0x3e409800f0ffe 0x3c40484ed1331 0x26ac40888171026 0xb241a98b9a801f) (w 0x3c40540a186ee 0x38607081a8801f 0x6f614d8a8d04d1 0x1422071c2cd01c5)))) (q (q (q (w 0x4ec25642698a6a 0x1ec0398a148537 0xcee1b5833a88ab 0x331a29ac56f0c09) (w 0x17f40de46378b32 0x169418084ac837b 0xa9615286128e8f 0x17d2118c3b70461)) (q (w 0x224060461390b2 0xfa402883c48183 0x1144281481187c2 0xf34254485989de) (w 0xb2c09a830692eb 0xefc27289ac9357 0xdca253c4a9094e 0x9946748943066e))) (q (q (w 0x1a9c2da85f516a6 0x1e4c1c243738d9e 0x63c0ca81671206 0x12a605680c4870b) (w 0xa64419887d1525 0xf2609c83c88533 0x14da353c36b1799 0xdac1c849b184ea)) (q (w 0x10420d83bc936b 0x6b627681ac8083 0x26de41983791995 0x6324ddc1d31b09) (w 0x99463e406380c6 0x1bc445c861319d2 0x1f42378c5b509e2 0x11fc4cb47d1812a))))) (q (q (q (q (w 0xb0c18c82e688ff 0x265c06e88b4932f 0x34c45a40d781ae 0x169c18e832315b6) (w 0xbaa06bc2c301ae 0x72c288825301fa 0x8416181ed046a 0x34c18340dd81ae)) (q (w 0x172a069c0dd0586 0x34c4f582350262 0x86161802101ae 0xbac11a848114e5) (w 0x289458f854907fa 0x34e00981cf0a22 0x35e0d7822d0bd5 0xd2411a40dd8fba))) (q (q (w 0xeec4f582eb0aae 0x34c2898511163e 0x6c40f883b1039e 0xb0c28e851b162e) (w 0xb0c3dc40d38042 0x160c2d5885e84a7 0xebc200850f063b 0x8412983b107f6)) (q (w 0x94e1618b9901a6 0x172e2c185ab0fb1 0x6bc11687d50a22 0x1c92069c0d304a6) (w 0x172c28e42538b2a 0x6c411687d50c7e 0x172e1e68b968363 0x641a485650aad)))) (q (q (q (w 0x2c141dd82eb0a22 0x1c92022c3af008a 0x143c0e78595063a 0x8d453880450a26) (w 0x146c25881ed173e 0x172c01082c30a42 0x176c2ab404581a6 0x8d42d381ed086a)) (q (w 0xbac00c8a7108f6 0x144c2888b1f0776 0xb0c5cf83b1039e 0x1141e385cb0042) (w 0x1f52010c1b101a6 0x11ec50b4045845a 0xd841fe853681a7 0xc760e58552845b))) (q (q (w 0xd2607e810504a5 0x1e5a258c0410a29 0x2a622a9c7950016 0x176e3df820b14da) (w 0x17ae3f88c031115 0x18fe439800b1101 0x106e210841b0a1d 0x1d9c54786c707a1)) (q (w 0x30a210c79f0f7e 0x15643c4842115a2 0x15b411783608843 0x1d9e1878d748e4b) (w 0x1efe1f983f709f1 0x151428787c717c5 0x14740f18a628f8f 0x1f560e28b1f1772))))))) (q (q (q (q (q (q (w 0x22dc20f89450e1d 0x49442b441f8202 0xb9c163859490af 0xbe22cac2ed039e) (w 0x174245ac2f71846 0x8f619b838d047a 0x99645c826516a5 0x286a25ec4bd0911)) (q (w 0x17ec5b84907920e 0x187630e8044932f 0x150a0b7c37902dd 0x4ac37443798a56) (w 0x150e29587668257 0x18ea24bc52d092d 0x66c250463b8512 0x6e607981b88943))) (q (q (w 0xca251c19f0945 0x1a9446d4033874e 0x461128010874f 0x2052112caff06e5) (w 0x1b2a1b9c7a301e2 0xed42418d1b14ba 0x5fa352c33511aa 0x92e3dd831b0496)) (q (w 0x95628582550635 0x164428e826700d5 0x164600c825284cf 0x3132365c16902ca) (w 0x7146bb46e999aa 0x13c430947679252 0x87a278c72907e2 0x1f54288803b0b0a)))) (q (q (q (w 0x1f5649481c50ece 0x2c1a278ccdb09e1 0x1ad426a85b5047a 0x236e3ae88d50eca) (w 0x53c0a6810f1aa9 0x2cdc1f884551387 0x116465049c789de 0x212426e8bac939f)) (q (w 0xfc44e1807b00e6 0x133426a819d13fa 0x355464649d189a6 0x270c03d80730c36) (w 0x9044c28a209387 0x255430b83350572 0x45448b84850062 0x2d2c5be8701022e))) (q (q (w 0x90626a84711676 0xc3e188830f05ed 0x24bc00f83cb11bd 0x71403282668623) (w 0x1962878511039e 0x1302133c3790aed 0x342c11a437988aa 0x6d449c43cb8592)) (q (w 0x14742ac8cc691bf 0x276e033885292ab 0x263a4eeca250801 0x79c3e749e18212) (w 0x110c4ce805e8f9f 0x14742d7874306b6 0x356a4f5c1e70592 0x203c354c9eb0d52))))) (q (q (q (q (w 0x193438581ac93d7 0x114428341ad8c86 0x2a1c55b49ff89da 0x1c0437f89171192) (w 0x17d24ffc47113fe 0xadc2cd88f30db6 0x1b6e24489590dba 0x1b6c506c0e50495)) (q (w 0x11c25983bd082e 0x143c28883b5036a 0x16bc2d586050b06 0xe1c2768471091a) (w 0x223c4548b8f115a 0x1b6e4168021102a 0x223c0d689ff029d 0x27fe40788a4835b))) (q (q (w 0x4dc4c74a178a4e 0x1b6c50b8842943b 0x30ba36dc8a90ff6 0x23cc2038ab70efa) (w 0xdac39488cd1192 0xf6434a8ab68e53 0xb4c20382050d32 0xcb41998d21149e)) (q (w 0x3ac079861705b2 0x2439486850cd6 0x13b423882b906ea 0xb4c0ff881a85a7) (w 0x241b587290d56 0x13b423882b906ea 0x223c430889b112a 0x7fe40a88a9114a)))) (q (q (q (w 0x92a169c80f1151 0xed431c851301fe 0x1a7c24384890996 0x136c0a187a3022a) (w 0xdd40ff82d31086 0x218444d88150572 0x22b427687fb08e2 0x7fe45286db111e)) (q (w 0xef453181670f65 0x8d42878511008e 0x16ac2b38b890b06 0x22a444787dd171e) (w 0x149c45281ff0497 0x1a44ca41ff8ff6 0x110c05b8275144a 0x4c6c740698ada))) (q (q (w 0x2de2008b4907e6 0x12345c783d980d2 0x15bc44788a905de 0x1a565128b488cd7) (w 0x1a7e20c83bd0026 0x25e2310c6211085 0xccc4c246db8bfe 0x226c19586db1086)) (q (w 0x1a4410447298fba 0x1ca44eb868b0c32 0x218407280f30c2e 0x1ca627688ac8d23) (w 0xb7434288c9072a 0xe5615c888f01d6 0x28aa394c729111d 0x258c24384cd0d3a)))))) (q (q (q (q (q (w 0xb74342868d1192 0x223c238889b12b2 0x1a761ca87290572 0x147c4568559185d) (w 0x23244798a2b077e 0x210a3bec729111e 0xb641958d210db6 0x226c179877d0d0a)) (q (w 0x74c15c88a90fba 0x210c2ff839c85e7 0xb641b1832b1a42 0x1bcc34d868f05ee) (w 0x3cc30b82f31176 0x226c0eb81d50d3a 0x1ca415c88a910c2 0x1882179c815072a))) (q (q (w 0xb64103832b0db6 0x1a4c34b89530c32 0x3cc348861705ea 0xae43ee88611136) (w 0xbcc47881090d3a 0xdd445481ff072a 0x29ac3d182b908e2 0x205433588a50e52)) (q (w 0x159434f42d98ff6 0x6d45c785110a26 0x123433588a505b2 0x92c17788a9111e) (w 0xbbc24683d88497 0x223c4548b8f0496 0xd3c3ac8a1c8497 0xb6645482110586)))) (q (q (q (w 0x20b444787fb1612 0x2844f042f38496 0x1f741be82f30212 0x13b40788a030f02) (w 0x92c41682d9111e 0x22b442187fb114a 0x130c04787148143 0xc245cd887d03d6)) (q (w 0x20cc165848d06fa 0x1f74125882d0592 0x7ae125882d131e 0x5407c809902ad) (w 0xec01c85128133 0x1c5216cc0ff02ae 0xd8c46540998132 0x22a40ff81f10612))) (q (q (w 0xbce447824b105a 0x29ec17982d90131 0x229445687fb03d6 0x1e8c125882d024e) (w 0x22a440788430142 0x40420540999086 0x84424685af0966 0x286454824b105a)) (q (w 0xdcc0ce87290f95 0x284168888f0f46 0x42409381eb8132 0x2c12125c24b105a) (w 0x144412880c91446 0x105c3df8411044e 0x18e402083bd0832 0x67c3c082d99726))))) (q (q (q (q (w 0x284168888f091a 0x2862179c24b0132 0x20c3888b1b036a 0x7fc4478781182e) (w 0xb620ffc7fb0132 0x92c0ff82d1091a 0x223c27682f30142 0x133454d41ff915a)) (q (w 0x122447788ad035a 0x4340888645122e 0x7ac0ce8085029e 0x226c0ff87a306e6) (w 0x284168888f08e2 0x2aa050c7fb0132 0x2ae45480a11136 0x10c41e981a70911))) (q (q (w 0x232451588bb022e 0x141c38086ff122e 0x27ac416891509da 0x11c4430889b070e) (w 0x43605088a9111e 0x144402081c10635 0x14d2088c2550a1e 0x2ac45485ab021a)) (q (w 0x55a055c88f08be 0x4363d180f9023e 0x1e8c04a82af1831 0x1c5208fc0a1114a) (w 0x1f44086811f03d2 0x22943d180a1012a 0x3504278410d8156 0x8c455b83c107a6)))) (q (q (q (w 0x1bfc48b88c911e6 0x11c423085070e02 0x226c0a1811709da 0x28208fc88f10c2) (w 0x47c41681271b5a 0x13c421810d0f02 0x1e8c44d85ff153a 0x2ac45288a90142)) (q (w 0x2fd2027c8a90b56 0x112c0c740ab8686 0x1a420080e119fa 0x27ac5c7845d12de) (w 0x223c24687dd0156 0x1e8c4b680a11152 0x4240a140e19152 0x79c38a882d18be))) (q (q (w 0x1e8c0508c7503d2 0x13c447819f0f02 0x67c3c087d1115a 0x38444780a10f46) (w 0x2aa027c2d1009e 0x38402788430bfe 0x22a405082d10fba 0x4fc4f288a8809f)) (q (w 0x4fc259404f809e 0x43622e876681c3 0x13c454821105a6 0x434108411f8142) (w 0x69e45480a1009e 0x210c26d837b0f45 0x28410888ad023e 0x6b644788a9009e))))))))) (q (q (q (q (q (q (q (q (w 0x12cc0a981550c29 0x12340d6882d0b5e 0x54e454804f0422 0x28418381e51b19) (w 0x22a402782110586 0x6b40828136835b 0x6b6454804f0422 0x6b430a874b026d)) (q (w 0x284454804f0422 0x136c08087a2826f 0x8444568137105a 0x210c44788a9009e) (w 0x714698411f823e 0x69c0a9811f0bda 0x22a4050804f0422 0x2863df8194809f))) (q (q (w 0x13d4256829b00cd 0x11d454d411f88f6 0x4de245848708e6 0x220c45484af181d) (w 0x220c0948875009e 0x6aa0a9c875009e 0x21445941a788e6 0x52403c814e835b)) (q (w 0x7ae276826480f3 0xeaa0ffc4ed11d9 0x82c63c81d3036a 0x92e04289a7138a) (w 0x34f212ac3bf0801 0x115430b83a7129e 0x2eb40a680e900e6 0x1c0435a864d11aa)))) (q (q (q (w 0x842039ca310e16 0x16a2074c80b0dbe 0x22bc3ed42c38c0a 0xfcc1fe84e285a7) (w 0x1f7c49681ea85b3 0x124c01880f483d7 0x245c4d188ef090a 0x8dc3d4875d0ebe)) (q (w 0xf0c1e081270366 0x5844fa89990ffe 0x3c40085b509da 0x202c10884d5027e) (w 0x12bc404880708e2 0x1cba018c8170b5e 0x156460180f58496 0x149c145845f171e))) (q (q (w 0xbc0ee852e85e7 0x67403c81eb1606 0x6000866903fe 0x115400086f90fc5) (w 0xfc436789fd0e92 0x246c23c850708a2 0x1ad432686751346 0x1d7c3b184cf09ae)) (q (w 0x15645798b510eca 0x7fc27687ff171e 0x1eb440488170b6a 0x6741088803101a) (w 0x3c400880b0f16 0x67448c8b3a8003 0x201c00788011016 0x30dc012402f8422))))) (q (q (q (q (w 0x79c6d489ab0546 0x32a2012c7ad0276 0x1d7446d88d512d2 0x1db203cc71d0b6a) (w 0x8dc19b89250946 0x2cd403c85f31952 0x3a4401880d0f5a 0x139410885b5100e)) (q (w 0x3c40087e31016 0x47c4d38b6483bb 0xedc4e78d010e06 0x201c405840508b2) (w 0x1e466387fe823f 0x21408f8b3503ba 0x674401880d0fc6 0x16d4403800f1002))) (q (q (w 0x1e2c074802f0422 0x15bc4058b8f0ab2 0x273c4e340e9923e 0x1a6c326891b1572) (w 0xdac66387650ec6 0x674401880d0ffe 0x8442da800f1002 0x3a208fc80b09d2)) (q (w 0x156408f85cb004a 0x201c017880b171e 0x172440b896d0f16 0x6000800f0422) (w 0x1304140836918e5 0x1eac44e80731092 0x235457b870b0d6a 0x3e0ce8a310e02)))) (q (q (q (w 0x31da000c0310001 0x9638f83f10a82 0x1112017c0a307b5 0xedc64a403181fe) (w 0x3a61ab897880e7 0x1af2039c45900e5 0x964035411f8a7a 0x1ec1f441dd892e)) (q (w 0x7ae0878be080f7 0xd44000c0011025 0x84626b8a3483ff 0xdfc481834d170d) (w 0xafc1b78316860f 0x67c1c742bf8b7a 0x250c6ab89f6862f 0xd0e45c85f30866))) (q (q (w 0x2db4219857313ed 0x1d5c45c85f3071a 0x254c34788f30d5a 0x287c3ad434d8d0a) (w 0xdfc43e4351833a 0x245c2b886d486e7 0xdd626a8487144e 0xdee234854b0845)) (q (w 0x23fa1cac0210001 0x13c43a42c18582 0x135424343a79106 0xf4e078898a8757) (w 0xd161a2891317d5 0xbdc187826111d5 0x2e0c12943db85f2 0x33635b80cc8817)))))) (q (q (q (q (q (w 0x108e0c884490319 0x49c0d982a70735 0x54c3d1443186fa 0x11162e3800082a7) (w 0x1d7448b8223103d 0x20bc2da8bb114f2 0x3942fd882d1046 0x207a224c5ab1042)) (q (w 0x143c3ae83b51796 0x2e3c2ac858314f2 0x16ac41788230b6a 0xb7c26a882288f3) (w 0xcd400080e5103e 0x6d42248819105a 0x1bec58f81c50002 0x11262ff853685bf))) (q (q (w 0xb744b580f70d19 0x341c2d382b701be 0x42a785d70bba 0x130e579882081ef) (w 0x13c62c18b8f1045 0x1f92297c0f51505 0xb3c069453585e6 0x15b4683822f0a83)) (q (w 0x540098b490da6 0x31722b8c6fb0c4e 0xfcc2a785370452 0x1f1c47245718ae2) (w 0x25722b9cacf1b36 0x16f626585dd1372 0x169c07b82cd03f1 0x6d40e3873b08fa)))) (q (q (q (w 0x1ec428785130bae 0x2ad440c8d19033a 0x20a422f881f0f1a 0x17e42b88c43159e) (w 0x16bc5c784af0b56 0x59c54440f78df6 0x316c0be803b0436 0x153c2ef850d077a)) (q (w 0x3120fcc041159e 0x9ac13b80971306 0x7e459281e30ad6 0x310c2de80f70082) (w 0x20a42b8845f159e 0x1ec468c85ab0bf2 0x20640ce881f171e 0x1bec257878d156a))) (q (q (w 0x14d441440978b5e 0x12bc3c685f916ce 0x2ad440c85af0df6 0xbcc4144097812e) (w 0x25c2d540f79032 0x73c62e40979046 0x26f42ab83bd0a22 0x8a40f78a2507e6)) (q (w 0x7e6035851d0a36 0x2f2c4e4875d0985 0x463783350f1a 0x143c28883b5038a) (w 0x20bc2ff85831032 0x2e3c2ac8097105a 0x442261c5ab1046 0x14363b383bd082e))))) (q (q (q (q (w 0x143c4de841d0221 0xb7c3b381118a1a 0x130c04b845d1392 0x12bc68c42df903e) (w 0xd6c037805f14b6 0x100411781e3077e 0x20a422f84d50892 0x1d9c1de83f3076a)) (q (w 0x11744168823171e 0x207c26185af0b56 0x31bc3c6435b812e 0x208c416881905be) (w 0x130c22e87670002 0x65216fc097103e 0x13b413b8821093e 0x112420089b109ca))) (q (q (w 0x16d429c83f311b2 0xd6c417850f137a 0x130c414845f05be 0x16bc40f84d50b56) (w 0x208c5c78097105a 0x7ce0f9839285bf 0x1e321adc9df0915 0x208c2d784af01ee)) (q (w 0x11e207bc2df0fca 0x440c8605066a 0x207a23cc097105a 0x14362e984c389aa) (w 0x322c2e6852712e5 0x11e42ff88290a1a 0x1cc42da82df0fca 0x23543b1891b0ec2)))) (q (q (q (w 0x2e3c2ac8af30eba 0x208c04b882d105e 0x165c29b44798b56 0xef41f984110892) (w 0x89c62e80470452 0x14e433d42278a1e 0x292c40c81b5044e 0x207c26a8d1918de)) (q (w 0x11e441084af0f1a 0x16bc000882f0b6a 0x208c5c78097105a 0x9dc0ca447985be) (w 0x127c2b689b10a1b 0x17fc05b86d3093a 0x208c5c780970b56 0x14d616f85af095e))) (q (q (w 0xd1c2b8c16711b9 0x24bc1da817101ca 0x8d41628a711a0e 0x3dc2b285671712) (w 0x21429a8819033a 0x1ec4257878d103e 0x1f944118b8f0b5e 0x321207bc47905be)) (q (w 0x2e3c2ac882f09e2 0x11c404b882d1046 0x320c39644798b56 0x149c51683d10a72) (w 0x11e4414828b08be 0x1f944118b8f0ab2 0x11c404b882d05be 0x206407b8821103e))))))) (q (q (q (q (q (q (w 0x1d8c48d8c8a85bf 0x17fc417882915e6 0x16d441744798b56 0x3dc410847905be) (w 0x2e3c2ac8097105a 0x19bc3e240f79046 0x2e3c2ac845f0a4e 0x20b426180f685bf)) (q (w 0x140204bc823012e 0x1f7c4b2894308a2 0xcb446140f7833a 0x33644e78acb01ee) (w 0x19344a986b30e16 0x3c40a786450c96 0x21d407bc085033a 0x4456889b10c2))) (q (q (w 0xe9a23cc7fb0042 0x1f3a261c5af095e 0x11e42d783cb8796 0x2c6406e84c30f46) (w 0x161c33883ca81bb 0x340a1e5cb190b56 0x2c141b1847983e2 0x415b82cb12b6)) (q (w 0x1aaa261c1b50042 0xc141b1884b169a 0x130c3dc83af0262 0x144402388770b6a) (w 0x2e3c2ac85830a1e 0x84000819d18de 0x11fe23f80228263 0x31bc3e081310b55)))) (q (q (q (w 0x1e52098c0210002 0x105c0bf44c3814e 0x2ed41268047077a 0x16ac2c1850f0a22) (w 0x135452880e5171e 0x130c0108001066a 0x3745c783cb0262 0x1a9454540dd8b5e)) (q (w 0xf44528872d0263 0x1e5426a828b066a 0x3741c3896c849b 0x130e2ab8c5c81bb) (w 0x11aa278c3f30a6d 0x2674377443d887a 0x14060f385af0e86 0x6ca29ac5191339))) (q (q (w 0x126e2eb85a70936 0x16ac58285110c46 0x542d784b30b96 0x37428080210c4e) (w 0x143c2a8849a8aaf 0xfcc22387470aae 0x12cc29a85210802 0x3745c785af0b56)) (q (w 0x734123449b812e 0x6cc0e486230a6e 0x8424d8501024e 0x29bc04b80dd171e) (w 0x169a06ec09701ba 0x172c58282cb08fa 0x11c45d48af2824f 0xfdc1b08127106e))))) (q (q (q (q (w 0xed402383bd0456 0x160c287851118ba 0x21145c785590b56 0x29bc42184d50042) (w 0x16ba093c80f106a 0x2e3c09382478796 0x88a093c09701ba 0x1cc416f43cb81e2)) (q (w 0xb7e3af8761134e 0x21416f8af31089 0x2e3c2ac85010fce 0x4fc0388843107e) (w 0x2c302449b8042 0x126c3c780a70b56 0x13c62788b8e8937 0x73417885991495))) (q (q (w 0x26f46c784d5076a 0x20fc22f88351086 0x7344e58626839b 0x73641f87e70a4e) (w 0x74c33a8b2d0bb5 0x15dc290844b0e6e 0x14e4313856d0a6e 0x73462e84c30566)) (q (w 0x2e3c2ac84f1087a 0x422f883501e2 0x21441f85270042 0x27243c785010fce) (w 0x2a420e6c49b106e 0x14e41df85770d8e 0x8a42b58c5d0802 0x117c3f38527039a)))) (q (q (q (w 0x2e3c2ac80210a02 0x20dc4e4878f107e 0x37404b81270936 0x73623c8a2481bb) (w 0x263a159c8f315e5 0x8b42d38abb16de 0xfcc1fe84c30456 0x1aa40108a4d0892)) (q (w 0x8b62d585fb171e 0x7441f9801313b9 0x143c28989bd049e 0xc0417f819485e3) (w 0x15b4223844b0a42 0xeec26182290892 0x16ac2fd8b8f0042 0x72429b42ff8d52))) (q (q (w 0xbfc6c7812107e6 0x11401084b305e2 0x17ec5c786a90b5e 0x1d1a090c22d0b56) (w 0x14d42908401088e 0x3742d7822d0242 0x37604b8b8f024e 0x15ac62d84e311c5)) (q (w 0x48602083f307fa 0x4844d881cd0801 0x16ac2fd880f008a 0x289416c817e824f) (w 0x146c43e81f11a72 0x1040938b170a3a 0x843cc84af05e2 0x17ec2d7880f008a)))))) (q (q (q (q (q (w 0x4fc4f141278b56 0x5fa0e6c1270393 0x122c0da84cb163e 0x21f433a89170412) (w 0x74c0f686cd0d8a 0x1141df899d07ca 0x21ac407888b0a4e 0x7c602083b50b5e)) (q (w 0x7c428d81210801 0x2142fd880f008a 0x73443580f10fe2 0x16ac0108001024e) (w 0xddc24f84008243 0x144c4de824f07e6 0x17ec0e681210a1e 0x203c02285af0b56))) (q (q (w 0x10c3dd831a8243 0x93c0e889bd083a 0x484010850f0a26 0x30c3a88778824f) (w 0x21ac4c180f10a4e 0x1fc444588390f32 0x8d43718b1704ee 0x642e0847b139a)) (q (w 0x4844e480450a9e 0x74401c87bb0002 0x144c010850f049e 0x11609383c7077e) (w 0x1de407885270c75 0x222c41c879910d6 0x2d6c22580c30fe2 0x146c0f68a770802)))) (q (q (q (w 0x74401c80450a42 0x144c0da87bb049e 0x48401080010a1e 0xeec00c40459392) (w 0x149c17186e0824f 0x20e43cc828b010a 0x74c1df87f11116 0x4844e4851d0a36)) (q (w 0x17aa0e6c045076a 0x122c19a84730356 0x1b1448b88050912 0x1fc429380f1109e) (w 0xcd40d341ab9116 0x245c40284890916 0x14840e986e10cda 0x6ac0a383e5077e))) (q (q (w 0x214293824b0e5e 0x1e64435828b01e2 0x213c3f8888b1072 0x1141da81cd0ab2) (w 0x424689c901b2 0x25c06e81210042 0x14e42cd8b6c808b 0x1a3c3aa851105b6)) (q (w 0x12f43738963036a 0xcd407884710912 0x1c60388878828f 0x25c06e812112d9) (w 0x6ae0058878834f 0x1140d38071014e 0x11604b80dd0042 0x1a3c170846d1a45))))) (q (q (q (q (w 0xcd42da8b6d0eae 0x441c889110d6 0x14e42a481af036a 0x484010850f0a26) (w 0x1c6537888f1632 0x12bc242847110f1 0x29643a987991246 0x2ed2053c3351436)) (q (w 0x394236817f0a92 0x2c643a989230912 0x11c405384cb0f92 0x22440a380410f32) (w 0x223c41c83b510d6 0x84000812114de 0x283425e414780e2 0x2db429c8511036a))) (q (q (w 0xcd443c8471028e 0x21ac05384cb0b6a 0xed409088391122 0x4537888f00e2) (w 0x152418d41478042 0x24820d3c511163e 0x2d3c02382451566 0x1ab40cc8779034e)) (q (w 0x1e646918041100a 0x132c0a389c90b96 0x22444358335014e 0x1c41da87f11072) (w 0x223c09080210002 0x25c02285af14de 0x91c280402181ba 0x8604b80211816)))) (q (q (q (w 0x1edc1ae88b70569 0x1c659a8440808b 0x67c48083030d99 0x4e44ba40978106) (w 0x37619b8680814f 0x4241b287870401 0xaca090c085094e 0xf2c07886dd06ea)) (q (w 0x51e2da84ed08e2 0x6662b283c70a3d 0x1f843ea800b0219 0x1a945e541a7910a) (w 0x42445a41cd866a 0x18343c186631792 0x1bac3808d27133e 0x3ac07981cd0d26))) (q (q (w 0x1419a8a5101ca 0x11c4005804f05de 0x73637282b903ea 0xfcc0f6c0690801) (w 0x2dac0f8c45d1b1e 0x16ac0e688450bfe 0x69c00088910966 0x16bc442800b0042)) (q (w 0x235c46e87cc834f 0x8d4531850f0a22 0x7365c485670b06 0xed4497806116d5) (w 0x11c4242896d0403 0x8b644886e50016 0xcac5c989450e41 0x1d5424985d30212)))))))) (q (q (q (q (q (q (w 0x8b436e89631192 0x67c080878310ae 0x12dc2db84e70482 0xe1c44f82ef000a) (w 0x224423880210dca 0x2d22120c00b009e 0x28ac1df810110ae 0x1b7446481a705de)) (q (w 0x245c380899f0f06 0x221444880210dca 0x2daa122c1c90f4a 0x16ac3f08101039a) (w 0x2bd43678868839b 0x2bdc1778005139e 0x1c841958944848f 0x28545278027071a))) (q (q (w 0x13ac44f8c450d9e 0x185c1958cf2849f 0x9443908027091e 0x2ac4127840509c6) (w 0x224444f82ef000a 0x93e080885709ca 0x1b0c0e6c1cd114d 0x141b483890baa)) (q (w 0x94657b802105de 0x7363fe8c9b0399 0xcac4a2864f02e9 0x9441278169039a) (w 0x13ac0808857048e 0x267c57b8783048a 0x232438087551a4e 0x245c4b186b50d36)))) (q (q (q (w 0x1ff444f86e70dba 0x11c401086e5034e 0x904005804f1122 0x72644281c90f4a) (w 0x16ac28785831379 0x8b41da83f716d6 0x224437281c9090a 0x22140058471070e)) (q (w 0xbbc1ec8b6a8393 0x22140d3800b0042 0x7260e48845101e 0x5fc0e6c4bf02e9) (w 0x144458f80410832 0xb6c0da832b0a26 0xeac373868f05ba 0x2c02784711122))) (q (q (w 0x72400082b9110a 0x16dc5bf422d8042 0x1446487391456 0x2c027847105de) (w 0xed410082f08483 0x311412086dd090a 0x2436b840507ee 0x8b415c85e10cb6)) (q (w 0x417786e5000a 0x11c40d387fd0392 0x8444f88850016 0x253400988f4845b) (w 0xbbc0d38b6b045a 0x69e44880210392 0x1b1448b8c7f0915 0x4c5a483bf07ca))))) (q (q (q (q (w 0xed4020841911ea 0x6d42898511163e 0x21446289390656 0x7d416882ef01e2) (w 0x27243d241c98042 0x5d2120c1a7045b 0x152423d8235064e 0x10420c856700c2)) (q (w 0x144c2888b1f114e 0x72419581b50a4e 0x1f8412088c51272 0x1865b58021034e) (w 0x2dac28885830b55 0x21f402181748393 0xed4100863902d2 0x3c4637848b108a))) (q (q (w 0x13540e487bb0482 0xb443f085671122 0x1a344b18b6b03ea 0x118c2bd41c980c2) (w 0xe40618a430f06 0x1064209851303a2 0x130c62e841b0a72 0x149c114826b04ee)) (q (w 0x72445380b70ada 0x1564030868b0e62 0x8417785c916d6 0x1502030c1f505a2) (w 0x189c4508015802a 0x8bc2b58c5d0a9e 0xfcc49a40c38452 0x7262b685371692)))) (q (q (q (w 0xbbc5b580c314de 0x18445681a70042 0xe6a030c2d103ea 0x363c1f989b112f6) (w 0xcac5b5845d0187 0x31bc1e988450483 0x22b42d784af0f4a 0x15bc03087fd034e)) (q (w 0xe143c142459122 0x192c1f187eb00de 0xefc24f849d104e 0x24e4290868b0d1a) (w 0x1040da81e304ee 0x143c2888b25076a 0xbbc55a88450fc2 0x27243d280f10042))) (q (q (w 0x1ff45678b6b034e 0x42c1bc424780c2 0xe445d6814f06d2 0xcb419986b50c9a) (w 0x142be81f30e6e 0x7ce0ce845f05de 0xed44ae84cb048d 0x15640f985390a1e)) (q (w 0x8422f889f16d6 0x27243d2819d01e2 0x2ad44228891034e 0x14da0f9c5af048a) (w 0x109427289b11492 0x2eb44e885070212 0xbbc002864b1236 0xef2122c19d113e)))))) (q (q (w 0x144c4f683cf186e 0x24e421281b50802 0x914359868d10c6 0xbbc00284d3099a) (w 0x9e42b780610ffa 0x7cc14787830502 0x31bc456819d08be 0x8444f80f1171e)) (q (w 0x1a3c46f851283e7 0x1d6c4ae870b076a 0x3c422f802103e6 0x22440d3822d033a) (w 0x3e7 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1474612),(2,1491011),(4,15089819494550180372486),(5,16979255381),(6,140754468946125),(7,20771479608897131327089916211506896921),(8,6287759928510736227634058669236230),(10,76472638732905766765101189),(11,76472675419209087589687429),(12,119860593524869),(14,1335320),(15,119860593524871),(16,2039862),(17,119860593524883),(18,67798335410198960808242130852264820780),(23,1085481871016599694),(24,972861642219069573),(25,51177002013390943920313896783812116486),(30,120958896783493),(32,1613965),(34,76472491005821440687480897),(36,7231862348606625349765),(39,138546787311701),(45,999917878961578119),(47,117661570228361),(48,1121465582152491049),(49,7600914334117092573328),(50,1085498367919177909),(51,108863866339479),(52,131957436104903),(53,130854098944168),(56,435582533445409076593525453312685498605600),(57,99135754568062822179479577),(59,9445872508950931685538),(60,549959944310710298331646220135764456996929),(61,12101532530699741110277),(75,2109610779701532336759294056898577),(76,9297915686062572347456),(80,963883032951046286),(83,118761685926023),(85,140750441750690),(91,1135039060781744296),(92,64987511220506084351533190),(94,19647332212727234408218646),(96,936832844864520327),(97,9298240008464776003716),(101,761166618121920597),(102,9445602264933259821206),(103,155037179535383),(104,12544200348019135275027),(105,139102919516338),(106,1679524),(107,2072739),(108,7181353014),(110,123617277219031559224901678),(111,100067639189659),(112,14564376601),(113,7748474768760792842387),(116,1153060609002578082),(122,1661885440325918745),(123,2576128492271678013880180729520153),(134,138554572710057),(136,76171181937667114435510404),(140,1933516),(141,767606847874518221259964350482),(142,139104932995260),(143,13577366650331427348521),(144,4381532852078096414519323231780889),(147,119860593467525),(149,972895729294188679),(152,1032479775090453857696618029077),(155,102762605791365006471888902),(161,38386973832963681350492182),(162,837764099563708551),(163,314474553079750604642761220121),(169,138550612819992),(175,139104395829441),(176,4686035998007800537143),(177,1130522268155822230),(182,8191219159922732351630),(183,1139516821147631763),(184,27808430103891370167140360),(204,132505581248678),(210,1135026966959177906),(211,136903559987285),(212,1135022567033569435),(213,139102582997077),(214,29319919527894322736472084),(216,163),(217,12282331286),(220,3136315816840482070533),(221,762659318182941565120581632004),(222,1139543209829343394),(228,76473413604241054465638568),(230,9298154420830066606220),(232,810742502202318980),(237,1324083581899038726),(238,589314471023243949432237408300),(245,1261038133911388167),(246,131957436104910),(248,1135039063533469865),(249,9187046064388517142581),(251,1072075721353374567144484126761),(252,9298240007916429426856),(255,139101174472756),(256,1121528812997165125),(263,15089945617330784911409),(264,2576175538829722858170914072797232),(265,314465182133603519358027825172),(266,279805884528780543951089467400),(268,8818331890087829471368),(273,12544348973408069525524),(274,63473212974262819592171896764212158518),(275,75264450877633526303621285),(278,136903627096088),(280,1531277205324841037),(281,10330559516384881221654),(282,102266259734690),(284,96725429056282854917668884),(286,114859759342613973703311405),(287,4169401060404111065105),(288,76171514195240370146623549),(292,9335178522162772713645),(293,1896072620949184537),(294,3083235778921088374203098803281944),(297,131951194325124),(298,16107814983),(302,14094708658021262041135),(305,14093884496541143916583),(306,1720444885033271343),(307,61147003104704681136526135748672733228),(308,29319845686869884097708052),(311,4685981958660562739208),(313,314470926191642825358326612016),(332,8117436684477937098892),(333,999917328870719671),(334,1085481871150817420),(338,7121298999747462480017),(346,7932757550916841644097),(351,15385156547615750807578),(352,262463237633895815541051154436),(353,1135044011402920128),(359,837769598330101906),(361,106691873013548586677510161),(367,14131327418897648656392),(377,9186987508795925930009),(382,314474552489432276285918773270),(385,8782540869556344792471200375939080),(387,869299743590989972),(389,1130507972356915350),(391,1396149423549374486),(392,132505782485127),(395,11806353092076257116177),(398,112713096667309),(402,105015844151461),(403,14094393499),(404,11363433067675876753413),(413,38387305766268418042265644),(414,12617949353),(416,8191219159922933678222),(417,4259615217133407014786686021479049996014141484),(418,37783433282871452972195881),(420,131953543258246),(422,28226666638434625639941372714866884813253333393452),(424,34155733486830477845692441),(426,14021056788619625930829),(429,1481734860644581396),(432,138555311210682),(441,106115691421858),(443,869295344940499094),(445,76473450412173454421926028),(448,8892154896828954067094),(453,8191178622027722571921),(458,1499188),(460,29319919527918515348176916),(464,11363937490076401287193),(466,14942245541958624911366),(467,16913186940),(468,16979329111),(469,12544348973407935283220),(470,3219555),(471,887298196832829572),(472,896305396087570564),(473,950348591616016516),(478,13691822212),(482,1468220762757849094),(484,999917328870793351),(485,102763306790158905553362969),(488,13577312605487772336169),(489,4612122914324513988633),(491,34155733495837676966060064),(492,9298240008466185240744),(493,6287854018300656283510748028903446),(494,7748194942845528129706708777156652),(502,12986944728737795022865),(504,15053020595190753755202),(506,923326993851793540),(508,999917878962077875),(509,932334193106534532),(511,4685968444562810036279),(512,16107815110),(513,65894242622850078675615876),(515,11437553313092724973609),(517,8855410017022669635716),(518,8276134276314787336632057165553712),(522,104463672172686),(525,1679501),(527,846776247090618452),(528,21925189782161602340493705162420649492135044235288),(529,113812205420694),(531,8701468188776658409987367395074069),(532,279807698323500492044639010848),(533,115465402853049207104331808),(534,1477237858758156356),(536,1085473625686335641),(538,16174669990),(539,140750441693329),(541,77380144857966263838302384),(543,932341889620869256),(544,1000352270494138392211066626080),(546,106114818711604),(548,9482747981599390310574),(550,132505581248657),(553,8855504620655411175605),(554,1787965337627672585),(555,12986944728737727643665),(557,3023159),(558,138554572611717),(575,927853685975171219),(576,119861130453138),(584,38385793119740276307787796),(586,103364026327180),(587,4132570614954423861292),(592,3579082717201176887313),(593,3579082717203525869585),(596,936845489248239751),(600,15839035533),(608,1783483730447679532),(610,9150274191577006022788),(611,15200680126069894455316),(621,38386973832974677137874969),(622,168797668150216573936684183442075429158916),(645,138554573168781),(646,1076482369484349590),(657,132504440135849),(663,34156213156237181068845081),(665,1949831),(667,131957436039342),(671,1139547605123465240),(673,4021678473083544305710),(681,139102583455768),(682,29319845686869884097691656),(688,1648379043718479918),(689,616566681348971371231901180001),(692,120411020517526),(694,131957435981998),(696,923346238124286100),(697,1153060609002381474),(709,19647332235247982129479712),(711,77380587593334831548014754),(712,8855419053362740609158),(713,77380144848943670346965168),(714,846776245681176689),(719,136349105725449),(726,31435023104301719850483720),(728,111233277801785856627122193),(732,1711436584052031547),(733,34155733486817281692606484),(735,314474552489432276284576596023),(738,10330415389651463372805),(741,14429905031),(748,1157564209300938900),(752,3210102794234831904775),(758,99517480640660),(772,1751936540138848260),(773,999919528296767638),(774,1769950938648330244),(775,1477242804748230673),(776,14020088513050473570349),(777,115465919361883271978532942),(779,1823994134176776196),(780,3481897),(781,1842008532686258180),(782,12953395363),(783,1261030437799796756),(786,8855364993670578290824),(787,1139522867991740548),(788,38388006895679900456771609),(789,1153027619761283225),(792,3481873),(793,972895729159970963),(794,140754468692149),(795,14093884489945483583543),(798,3252503),(799,16980574422),(800,10330613552982870097937),(803,3449113),(805,3514649),(806,3547417),(808,3350811),(812,19647332235236435579535368),(813,14647097636781151133702),(814,960734560909759639418044620804),(815,3252517),(818,21103786620225480697445307646606786604),(819,1076477970900910213),(820,3350823),(826,3547433),(827,1769972931565568044),(828,14352044320389790793794),(830,14499618272979467206722),(831,999912929481638033),(832,1842030525603495980),(835,15384967400829044949012),(836,12987016787981905371153),(839,3547445),(842,963883582170136710),(845,3547447),(849,1396224739827400726),(851,96718751479049957876768785),(858,3547457),(860,3187015),(863,3318087),(868,38388006895679902000398389),(869,1080977173958058118),(871,14942340130748496445506),(872,129661795582611912733114394),(873,119310904778904),(875,3342435),(876,1878068121400131634),(877,1121528811319951522),(884,8458787380070754572410583509385266),(886,10330559516385485201430),(888,63473212974268260348714525797479063596),(890,1945622115810689074),(891,3187055),(894,1153027620096917669),(899,9150584972940603277462),(900,3252585),(902,12987070831177568526416),(903,80273342496852),(906,1134987379439861884),(909,120959433810068),(912,80273342496894),(914,9298289548613520146631),(920,3481969),(921,963850593599782998),(922,38386973855493776128262164),(926,684627416702812184),(927,80273342496864),(928,136354073264332),(930,8191223658023996309654),(935,1535784652907249672),(941,12987016787981905698841),(947,12148088964),(948,16107552934),(949,1139548159443697837),(951,8191178622027722571918),(953,99517144965267),(957,102770058275970783923052564),(962,37783433305411993916276796),(968,37480722203628425615786028),(969,860283745827127432),(974,981897982155882520),(979,1261089810957910024),(983,77380587377136758049489041),(985,112713163833498),(986,13154787501),(987,16980025491),(989,98967322140813),(990,123314344747336099095494722),(991,14967029965),(993,1126006022332702901),(994,12101573076292473487368),(995,16980517085),(1000,1085460430070161553),(1001,1396149423549374502),(1002,132503299236002),(1003,38387564029689350561570836),(1005,89464680084040120937947153),(1007,11806488200064071442464),(1012,1085463728806477957),(1013,1261043631469527057),(1015,9445872506202152665256),(1018,1720513057505927230),(1026,15384967400829514850324),(1031,16712081601),(1032,99143944953957296569434180),(1038,762659318920820336917485920260),(1042,1076465876877131958),(1043,3481929),(1048,1873533183275270192),(1054,1153060607593136290),(1059,1000352269977598010409483690016),(1060,14647012062339038109700),(1062,33853944816841031409844268),(1064,1720444883154198590),(1065,1076474123281416342),(1066,8191327264454925795460),(1067,84122572824711),(1068,1585336894333091919),(1069,1657456611449176161),(1071,136349240836228),(1074,141304224686144),(1075,11806425149670160670752),(1078,14093884491595690663998),(1079,37783433305411993446514748),(1086,106115557081250),(1092,119860593524832),(1100,1116998822943662096),(1102,13023815693936053395461),(1104,119860593524862),(1112,2892057),(1115,103366241099909),(1116,1720444885033271358),(1118,95118830026900),(1119,7895967656007152246870),(1120,1720444882952806462),(1122,11363577188362450542617),(1123,141303419363524),(1124,3383639),(1126,3383607),(1127,999917878961782916),(1128,18740379584583234373206036),(1129,25691961310803128658108438),(1130,3416445),(1131,14362828955),(1132,37783433354953239219109968),(1136,76473708756679522944286908),(1139,15385147574503235821645),(1140,13023973324872827199510),(1145,3383679),(1146,112162267005060),(1147,84122774044758),(1148,1585335794821341216),(1149,3121521),(1150,309521886228302930912586989648),(1153,106115691282594),(1154,279807698175894996663237214240),(1155,1445725307763654716),(1156,111229919670200760267186217),(1157,277332120402534598015944507438),(1158,1720444884026351671),(1159,3137889),(1160,38387453493361538668937248),(1163,3416405),(1165,3514721),(1166,2892097),(1167,16174997711),(1169,3449173),(1170,8191322743263783567505),(1171,1153027620096721041),(1172,13154820265),(1173,14093884496543291547703),(1175,16174915780),(1176,2629943),(1177,77380587570808034835054742),(1179,990904630581239962),(1180,11363577185613537116185),(1181,3137905),(1182,1153060609002799292),(1183,1153060608666992819),(1184,38388006895667805359087654),(1185,262470492037476332793191841836),(1186,12617949331),(1187,1315084628981489668),(1188,11806425167262682431505),(1189,16980336855),(1190,1076477970900910214),(1192,14429888659),(1193,3416373),(1194,14094060139679417114679),(1195,837764099563724943),(1198,29319845709414273399390228),(1199,29911179742826882815925100376241176656),(1200,170158797070203461017491916287379673071620),(1201,3514709),(1202,3568292112821534112498423335988793390680842272),(1203,61147003104704681136571173945312116802),(1206,138555177173184),(1208,1819512527466643500),(1211,118759403757704),(1212,1153054008711544994),(1213,131957436039345),(1214,1391681012522254396),(1215,1343597),(1216,314474552304843223513463930918),(1217,16107839694),(1218,14905446628856175190060),(1219,11437553318590417354790),(1220,15972491303),(1222,38388006873149807557795872),(1224,118757524570245),(1225,1157563654847406216),(1227,1139547609352380569),(1229,118757524684933),(1231,1585320401322909713),(1232,139100368961689),(1234,38388006850642805812371511),(1235,3449161),(1236,31435650401719606072344584),(1237,118209782268051),(1238,31435650401713008331194376),(1239,122060489080974),(1240,131957436039359),(1241,38387896201690914952200230),(1242,11806488200064608370720),(1243,7121240438656440869006),(1245,909351),(1247,1010197459362789713817104908354),(1248,1139543209829392546),(1249,123622995615119366364069913),(1251,25577694894906750154112539950532986128968722882578),(1252,16711868569),(1255,1585320400853245984),(1256,46525130028078520911665808566995312665),(1257,999903580948422798),(1258,37783433305410893599178784),(1260,10330613552982870114321),(1261,8818476021220568907944),(1267,38388006895683750760792096),(1268,139100905914530),(1270,16980222116),(1271,1720444882952634419),(1272,11363577184513824161817),(1273,139102315307155),(1274,38388006895679902000398401),(1275,277331515939624790701357154348),(1276,1396149973036736550),(1277,1126004373065261234),(1278,14610298737421724516418),(1279,1135044008248049776),(1280,1711458026743873628),(1281,34155733495824480477544465),(1282,122057536102550),(1283,103366240837765),(1284,1153060609606951100),(1285,9445602263833278513314),(1287,6051203161248875905109),(1288,37480611406062145702838309),(1289,11437553318590417379366),(1290,1787965337157812228),(1293,1711437685778513980),(1300,9445872482560035274900),(1303,19647332235247982129446932),(1304,1585329197751697440),(1306,314474553079800153584981114928),(1309,3514697),(1314,140750441808034),(1317,6051095073206538248212),(1319,14905446628855839596585),(1320,4612100396326377136148),(1321,4612100396326712680468),(1328,38387453479834795660148768),(1329,103915996954786),(1330,10330424401798990340103),(1331,114860497536637747409420373),(1335,16980582641),(1336,120410953179314),(1338,990895283188695173),(1342,37480611392548597437677612),(1343,1080943081043664937),(1348,102266125492391),(1350,1139516821281816738),(1352,12101573072442370629657),(1353,120958897053836),(1357,32039855016569794759639046),(1358,1157562001888608368),(1359,77380587498732848476881044),(1360,1720444885033402430),(1361,4685909893919564873760),(1362,139102650851475),(1364,2629913),(1365,2531609),(1367,1927609368179474524),(1369,756695457309204614),(1370,16980582593),(1372,1396149973036507155),(1373,118210453495986),(1375,2576128490155799620174094440783916),(1376,8707709976289488437393),(1379,1531277205727518788),(1381,12987079838376621940768),(1382,1261030437799796758),(1383,16979959977),(1386,136354408882380),(1387,9150557956291044147350),(1390,131955422757063),(1393,792728651904958600),(1394,12987016787981436035104),(1395,12987070831176964505632),(1396,208924121587772),(1397,136353871487108),(1398,139100369002632),(1399,837766848812695697),(1400,1720444882952527919),(1405,10330559509787811454981),(1407,210015244607582),(1408,1720444882952609847),(1409,11806488233050628382752),(1410,108312969494662),(1413,972895723387936791),(1414,14093884496543492988990),(1416,1085481321462112396),(1420,16174735535),(1422,1531274456948449348),(1423,1343637),(1424,4169401061503622692881),(1425,139104865722574),(1426,9335115471767049961634),(1428,9445818439365111021713),(1429,1121515609998917656),(1433,103364428922973),(1434,122408425186410819356295234),(1435,119688342092277903713206338),(1438,1085473625552068770),(1442,29319919473846178935898120),(1443,120409140920460),(1444,108863866339462),(1449,1720444885033402462),(1450,990904630581035153),(1451,792713258406576263),(1452,1589840495839526974),(1454,1837515932202229766),(1455,11437553318590417379350),(1457,812187197062818173496804802585),(1459,141304224194729),(1461,16712056958),(1462,14020088513050138124341),(1464,140754200223897),(1466,1585320401456799761),(1467,8191282194922742087814),(1469,972895729294188692),(1472,279807698175895011507852148768),(1476,16174719149),(1479,16712056929),(1481,84122707042437),(1482,1878069770264944700),(1484,12148162693),(1485,7121298999747663904913),(1488,1531276106215890964),(1491,1387141674270367764),(1494,10330613566177009647636),(1496,16711016545),(1502,1950091627557437460),(1503,1139548159443837116),(1504,136349710721158),(1507,9445818463005617553553),(1509,15385147560759206117436),(1511,14093884498192558989367),(1512,1914087020935282696),(1513,15385134050509878386741),(1515,1950087779065298964),(1516,999917878962176135),(1517,999917878962151559),(1519,122060220809351),(1521,16980517028),(1524,262463237744553761983627837444),(1526,115457101809195093984813111),(1527,869298093988085922),(1528,1153060607593439420),(1529,1130525566757953671),(1531,210469454010749894714980565017),(1533,1135039063399170237),(1535,99442930205252239411716104),(1539,936861434247258248),(1542,1085480221950484616),(1544,1117010365600940180),(1545,136349710737540),(1549,1071974372884406441),(1557,314470926191642827008533577776),(1561,262470492037476332790507159556),(1563,96768366002309),(1565,968389931113570457),(1568,14429765767),(1569,14429790343),(1571,1648379043718479921),(1576,968374537145335961),(1581,13691822229),(1582,129754453082280),(1583,92919001432197),(1585,999908531435126919),(1586,122059146903687),(1587,56494056017969720086977077815275610133),(1588,118207768854664),(1589,118210453495974),(1590,15089914069593136472110),(1591,4612122914324849532953),(1592,1472713363241877508),(1593,11806353092076257017881),(1594,92919001407633),(1596,10920940892388331913241),(1604,12987079838376689066064),(1607,1396149973305188390),(1609,983009018435182895615164186628),(1612,2576170584953281332432423753203756),(1613,11806425149670295044137),(1618,32038674249289998237229062),(1620,14905541226988472623148),(1621,13691822227),(1625,111225344837124888237309997),(1628,115465033918169381509677135),(1629,7748447760357436604563),(1635,14093884496544365289527),(1639,1639371844329504829),(1644,11363487112520941248532),(1648,140750441906359),(1650,445892648201404420),(1651,7305658333200229924999),(1656,119688268305299409180672066),(1661,111225344855152482161532969),(1663,106115624304689),(1668,1135026966690889852),(1680,14905446628856040955950),(1682,139104395755684),(1691,792729751416569992),(1695,9335043388883439091857),(1697,105015642783906),(1702,3136189716049103593478),(1706,15089819494548301324294),(1716,38386973832974677137874966),(1726,815247201072857241),(1735,138554572898436)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2599016 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12bc3d2824107a5 0x2ad445688910b5e 0x69c2b781f3108a 0x15ca0f9c0610ffa) (w 0x1f8463788ad153a 0x7cc453880f108a 0x69c11680610ffa 0x27240d340619122)) (q (w 0x224417988a683e7 0x5c40728570845b 0x228410084d5125e 0x4741628a71115a) (w 0x247c2b38a63046a 0x1f840ce822d1712 0x7cc3d28b6b010a 0x22440308001034e))) (q (q (w 0x7ce1a48594823b 0x229c2fd80b7079a 0x211440785ab069e 0x8417781f5023a) (w 0x4760308001034e 0x2114100c34f0679 0x4743fe80610002 0x18146218044845b)) (q (w 0x42d581a7114e 0xe1c08e87fd00c2 0x310c3904045845a 0x1c82116c8b7128a) (w 0x148c3f483cd12a2 0xd6453183471512 0x1140d387e1045a 0x4743fe80610002)))) (q (q (q (w 0x2d9c01d8992808b 0x1862d587671252 0x1442022c04510ed 0x16dc3c2411d8b06) (w 0x23cc4aa41a7899e 0x286c4c0874d03a6 0x2cac2d7422d8b6a 0x1ad418b87748483)) (q (w 0x2fb40e987650fa2 0xdac19a886b1282 0xe1c01082410c0a 0x2502120c7950b92) (w 0x9042d5424583a6 0x1f540864241808a 0x90400085c9003a 0x117c5d889108483))) (q (q (w 0x91e276802106d6 0x1c3a127c35d083d 0x50c0848c5f0ac6 0x93c04a8c750002) (w 0x2cac123819f0eea 0x16bc438804510d6 0x9043ca887514de 0x7c45c741438042)) (q (w 0x1f0405585ff03e3 0x50c41a8ab510d6 0x112055c7951392 0x2ad40f8414382c2) (w 0x203c43f41f18ade 0x840f8804502c2 0x7c60558ab5074e 0x306a120c80f1115))))) (q (q (q (q (w 0x363c1f9840100d2 0x2ad4120856f08ba 0x1d745e7406983e2 0xeb46788bd309e6) (w 0x14a43898709045a 0x1415c83350196 0x8444381f505de 0x32e02285b508e2)) (q (w 0x20e406587d50001 0x74055888b10f2 0x17244b640cb80d2 0x32e065856f00d2) (w 0x2ac06581ab111d 0xcd40988a508197 0x50c010413189aa 0x1120f8c0cb0156))) (q (q (w 0xcd4010819f131a 0x17242b7845c8483 0x1f441228044848f 0x91c08842458042) (w 0xcd452880e50b92 0x21fc26a88370002 0x41208777048a 0x432088c83709aa)) (q (w 0x7c408887d50b92 0x32c034801d0156 0x2bb43b988be821b 0x14c00841118016) (w 0x2d7c50982dd0023 0xae41b5869b0d1e 0x5d404f88f683e3 0x12c399424182ae)))) (q (q (q (w 0x90407280ff026e 0x7c4373870b10b2 0x6d4577834b02ce 0x25443d821b043a) (w 0x2bbc05f421b8016 0x317c12081670302 0x27a439980ff013e 0x31d410d81e303d2)) (q (w 0x21fc11f8777012a 0xdac00e81110002 0x20dc5378021008a 0xe9c065800b00d2) (w 0x23da0c0c0ab021a 0x5e04a8157002e 0x3fc0a885630e65 0x29bc63a8095002e))) (q (q (w 0xc07581ba802f 0x254c330863d0236 0x1ab459a8b37119a 0x1ddc4a48b210d56) (w 0x21fc43d81f5002e 0x16bc08880010572 0x1141b582ef000a 0x1a441b8a6f0042)) (q (w 0x132c08683a70016 0x32c055818109a6 0x35a463382228007 0x16fc3ae8335122e) (w 0x11c4177800517da 0x1e3c022801789aa 0x154c3d1802100d2 0xc3cb80cb0156)))))) (q (q (q (q (q (w 0x1a627e85f68007 0x1e72065c1f10ec9 0x78c0cc810d9296 0x17e42c780770a96) (w 0x105203bc003003a 0x9dc61b873d0266 0x27a40f1826b04ea 0x1fd2088cc43003a)) (q (w 0x27b42f381b50196 0x78c086836b0a9e 0x32e088848d0a6e 0x1aac3b280690881) (w 0x74c50988cd0d36 0x10941e386cf0a42 0x1e7c5c785590196 0x1e8c022836b00ee))) (q (q (w 0x1426a84d3099a 0x400180ab05de 0x132c3cd802100c2 0x8b402240698f32) (w 0x18400083350572 0x2d7a03bc0690042 0x286c3ab869b0022 0x32e19a836b1282)) (q (w 0xae417b801105e9 0x1d9431b84848023 0x15640f886e7021b 0x11f44f98a890a3a) (w 0x143c0da83b5160a 0x1234010854f13da 0x1a405580610002 0x11456780031886)))) (q (q (q (w 0x65a088c0770f46 0x17dc06f80db09ca 0x7c43ce876501a6 0x9d413b856b0ab2) (w 0x27cc54482350a3a 0x6d40e3873d08fa 0x424680ab05de 0xdac56780031886)) (q (w 0x34e010801d008a 0x2a2411a82190a39 0x15645c7879881b7 0x1d942428599198e) (w 0x284c349869b122e 0x36c117876903a6 0xed4655873d0076 0x11408880d30a26))) (q (q (w 0x740018c43159e 0x8403080010156 0xee03b87a300d2 0x1a4c34d89170219) (w 0x15bc01d40699426 0xec537879e8077 0xc4e480770f46 0x127c24e850c8077)) (q (w 0xfcc20084491362 0x16ac5c7845d1b1e 0xec3c78ab50f32 0x1e3c40780030b5e) (w 0xe00189c90076 0xee2d784af0f31 0xbbc40783d903f1 0xec2e480030042))))) (q (q (q (q (w 0x265c0d5886a8077 0xee01d888f0f32 0x1de485822113ed 0x32e466385d109a2) (w 0x23cc46a8b9511ce 0x1435586ad1192 0x16d4238802105de 0xbdc16082fa8157)) (q (w 0x1aa069c2ef000a 0xdac41c40db8a6e 0x37e01d8021008a 0x172401d856f12d9) (w 0xd3432d82da821b 0x68c26c84d10cae 0x1415c85e1045a 0x44623885b505de))) (q (q (w 0x1a541ff8425188d 0x215c1d686770dee 0x68c08086550ca6 0x43bc888705de) (w 0xa24141827b0222 0x37c055838d071e 0x43400187f1110e 0x84022803b1072)) (q (w 0x21ac257887908e2 0xae40fb40ab8f32 0x103c219807681bf 0x1de5e785f30972) (w 0x772055c0ab0b5d 0x75434041118ab2 0x23544738025130e 0x331c3b2875d0d36)))) (q (q (q (w 0x21ac4d282b70222 0x2724080887905ce 0xcd419b832f0002 0x16d408680ab0656) (w 0x221c3cc82ef000a 0xc3f8803b1072 0x21e2012c0450042 0x9444783a91392)) (q (w 0x1dc5b640258f32 0x1d5c3b28a1b15d2 0xbbc00285b501be 0xce44b0403b866a) (w 0x26203bc2ef000a 0x20dc41a800b0286 0xc01085af095e 0x281c2054099804a))) (q (q (w 0x25dc080834f0c66 0x272455a83a68157 0x203c1ec40df8132 0x27242e482ef171e) (w 0x2640108003004a 0x37e3ca809981be 0x37c00581430f45 0x37e04c80250042)) (q (w 0x84177856b0391 0x44604c853e821b 0x23f429c822712fd 0x117c3c780450b6a) (w 0x156400187890a4e 0x943cf84cb171e 0x46e04c81110f46 0x2dc1e6834f03e5))))))) (q (q (q (q (q (q (w 0xbbc088811b0287 0x1e5c3c780030042 0x44604c879f01be 0x841778ab50285) (w 0x13544af856c8237 0x15643d180b70b6a 0x189a0a1c7950f3e 0x17942a785c10032)) (q (w 0x17ec1ab87ef021a 0xc01082ef0286 0x945c780990f1e 0x1e5c3c7811b008a) (w 0x1e7c293845f01be 0x9404c80030f12 0x203c3c740df8222 0x1da04cc09901be))) (q (q (w 0x4da03bc0eb01e6 0x5c3ca40df83ae 0x11404c8021004a 0xdac01d41118f2e) (w 0xef44638d8e8237 0x945c785c90b56 0x169c19181908287 0x159c11a82c511ae)) (q (w 0x16ac24086050f7e 0xe1c00e800303a2 0xfdc0128b8f0132 0xb3c24081a482a3) (w 0xbbc0a8822b0396 0xfdc092801b0042 0xbbc4a6814301aa 0x4442e480030042)))) (q (q (q (w 0x2e3c3338025171e 0x94001802105de 0x44617380008037 0x840a1c36b0089) (w 0xe1c16141518132 0x6c25780990b92 0x2e3c2ac824c8303 0xc00081810f12)) (q (w 0x144a0c0c099004a 0x235448b897f14ce 0x2e3c2ac83d10e5a 0xc3c480990516) (w 0x65e012879509aa 0x81c15a81d31881 0x149c0cb81b5039e 0x15641e887370cea))) (q (q (w 0x264012828b171e 0x254400187890036 0x2dc20c0c1810036 0xe1c0c081978c0a) (w 0x60600d85c90132 0xe1c0c081970f3d 0x60600d85c90132 0x6a08dc5c90235)) (q (w 0x13543ca41979392 0x216458e86ce8347 0x24bc1da879500f2 0x1e7448b891b080a) (w 0xb14538875d0ec6 0x159c0d182350be6 0x247c0008b890ab2 0x1e6c3c4803b171e))))) (q (q (q (q (w 0xbbc00285b5032e 0x17240108003003a 0x15bc00d8099004a 0x6e022818102a2) (w 0x149c10a806f0841 0x6d413b83bf076a 0x14dc200850f1306 0xfcc2a789ed0836)) (q (w 0xa2c0128b8f070e 0x1e8c2d585f90f3e 0xc3c480990036 0xee22189da803b) (w 0x149c13984e5135d 0x26c413b828b08be 0x1e7c1b583fd0a6e 0x26402287890bf2))) (q (q (w 0x2e3c2ac80210006 0x6c3d185ab004a 0x1e401d879c80f3 0x941778b8f003a) (w 0x2640108003070e 0x2641c38852803b 0x110c01082ef00ce 0xee0128b8f0006)) (q (w 0x100203cc9c90039 0xe9c53789b118ca 0xc17784f90d2a 0x2e3c01d80210036) (w 0x7b201dc079004a 0xe9c1de850f0a8a 0xc17786950026 0xfdc1fe80210036)))) (q (q (q (w 0x27240128b8f0076 0x9dc0624003803a 0x100a00dc97b0a6e 0x7c2c840198032) (w 0x9642480d2803b 0x3a011c0230039 0x49c289400f89aa 0x8bc035403b839e)) (q (w 0xfdc2d3872506c2 0x2dc1298d8f058e 0x244203cc02105de 0x2b9461940998ab6) (w 0xfc4228891081a7 0xbbc00289c3138e 0xa0c4b241279546 0x1acc48685f718e6))) (q (q (w 0x14321864b11e6 0x5460ce836b05de 0x544566810b024d 0x6a093c19d06d6) (w 0x764c1801d0836 0x16bc070c0e10005 0x127c24e8a0482a3 0x60628d851d00d6)) (q (w 0x4030802105de 0xefc05b41978b5e 0x31e43398a3b07ca 0x143c28883b5036a) (w 0x92c39785790a72 0xbbc44585270516 0xc3f880850042 0x298c54941a38ab2)))))) (q (q (q (q (q (w 0x222420d892f082e 0x159c11a82c514e2 0x65c0d18b89123e 0x65e00080610f92) (w 0xfcc51d825507c9 0x73c10683bd0ce6 0x143c28883b5036a 0x68e00180850002)) (q (w 0x14e42bc85590301 0xa2c125872f0346 0x65c537888b0a4e 0x54403088390fe2) (w 0x4001802105de 0x2bec5f441818b5e 0x2c0c3ef8ab914ca 0x1435a869b0c9a))) (q (q (w 0x5420cbc36b05de 0x2fec17641a3891a 0x73c58f80d50a22 0x2dc24c83cd00f2) (w 0x16ac03085fb00f3 0x8417781a310f2 0x40c0880f0b5e 0xbbc03c84b280c3)) (q (w 0x16bc001813f0042 0x42d585fb101e 0x16d419d85f480f3 0x13bc27483f08303) (w 0xd542e7853d0302 0x245c46a88f31386 0x1c2c38086ff0c9a 0xbbc0028ae713aa)))) (q (q (q (w 0x60626a85b508be 0x1e603c82010001 0xc4453183270f65 0xb14538891f003e) (w 0x159c0008b89046a 0xc09f84b3171e 0x27ea0d2c0610b5e 0xb1453181a50b42)) (q (w 0x159c0008b89046a 0x32ea0d2c061171e 0x126424f83b1064e 0x29c401d81a51692) (w 0x841778235058a 0x12cc48f80011712 0x159c2d78003027e 0xee0d88061171e))) (q (q (w 0xa1c2ba890d14f9 0x269c4da8b630502 0x1c2c38183b70d6a 0x28c41a886c107e2) (w 0xbbc00289d11386 0x21b422f819d1546 0x43c0ed41a586d6 0x250c334830f0fa6)) (q (w 0x273c140828707e2 0x1acc38589b5071e 0x21b40d2864b0c9a 0xbbc00288cd11e6) (w 0x6960ce836b1546 0x270c4e789bf0a0d 0x117c0d286430dfe 0x1fcc3f687f71546))))) (q (q (q (q (w 0xdac0ce82ef000a 0x29945ae83e2834b 0x1c0c32689a71386 0x273c22c83b70e16) (w 0x224c438812707d6 0x2145c782f30ab2 0xc002819d034a 0x696030802105de)) (q (w 0x1564293852f0005 0x276a0d5c061171e 0xa343b8801d0da6 0x2e3c4a8894b0356) (w 0x12cc0d287e7107e 0x16bc000813f0b92 0x1e401082ef0006 0x14ec59a401d80c2))) (q (q (w 0x243426a88fd12e2 0x156413f828516a6 0x2e3c0d582df106a 0x2142da845f0a4e) (w 0x20ec3f38843107e 0x841778003000a 0x331a0d2c06100f2 0x49c2da89cf121e)) (q (w 0x156444988a510e2 0x6740108b8f05e6 0x49e0018061034a 0x1fec3fb81810fd9) (w 0x6940ce81270fe6 0x68c030803b003a 0x3a00ec0210006 0xa007c2ef000a)))) (q (q (q (w 0x74022403b85e6 0x71408e8b8e803b 0x47600085ab00c2 0x310c2594127803a) (w 0x1edc12941818692 0x87402f8605079a 0x9ac2b58c370a42 0x2e3c0c085ed03c6)) (q (w 0x16bc001813f00bf 0x42d5807900c2 0x17a00ec127003a 0xc09f85ab023a) (w 0x1e403085af0002 0x4765c7806080bf 0x112c2238067031d 0x20944d8856d0642))) (q (q (w 0x17c00e811d04ea 0x17e01082ef00f2 0x12ca033c7b3125d 0x7c00c411d88f6) (w 0x169c08e806708fe 0x17c00185af027e 0xc8c18c8001058a 0x1594412801d0642)) (q (w 0x7402f802105de 0x660308b8f00f2 0x324a00ec6b518e5 0x145328afb1aaa) (w 0x54313401f85de 0x9740fd8ca4802b 0xcb44da814f0666 0x6741b58987071e)))))))) (q (q (q (q (q (q (q (w 0x17742d5405f8572 0x12744e9825280c3 0x13840114067893e 0x30dc033407989be) (w 0x25ec4d8840104ee 0x310c54482350a3a 0x38453780d7159e 0x5600a802280cf)) (q (w 0x153c62e822901b5 0x841778067002a 0x29bc070801905a2 0x8417780da802b) (w 0x1e42644067845e 0x11ec1938401093a 0x38453780150b86 0x71c55283ae81b7))) (q (q (w 0x8c2a780d50a1e 0x540338c4301b6 0x5653780d701c2 0x8d44f4816702f9) (w 0x4642a880d704e2 0x144c0208b1f07e6 0x310c23e8253038e 0x1b4c28d810d0a42)) (q (w 0xb440708003027e 0x18453780150032 0x18600a83f30232 0xc9c2d3831f0325) (w 0x112c11a85c300c2 0x146c2a88271088e 0xfcc36981190a42 0xc09f80d7002a)))) (q (q (q (w 0x11442af8910802b 0x2cdc4fe84c100c3 0x192c359807080cf 0x212422a85c5168a) (w 0x674177800500ce 0x19e22f810b06d6 0x284a038c32d145d 0x9643b440d7994a)) (q (w 0x17a06dc1d3194a 0x17e479864b0d5a 0x63200ac0150b5d 0x156c55f40e184ee) (w 0x11244d880e0821b 0x363c0b2813307e6 0x16ac621845d0e2a 0x6a40c840e1802a))) (q (q (w 0x126424f849d1362 0x38408cc0b70da6 0xc09f802105de 0x15bc00a801905a2) (w 0x1442070cb8f0b5e 0x3844ff4127844e 0x233402f40e1802a 0x17e342868d12a6)) (q (w 0x13d461b85190959 0xef46848585023a 0x6d428980d50a22 0x43c3fd805f1272) (w 0xdac46980f70212 0xbbc0028565008a 0x3c444d8021027e 0x16bc00c801510ea))))) (q (q (q (q (w 0x17e001819d171e 0x19c54d84d300d1 0x43c19684ef01b6 0x2a8c5fb89110216) (w 0x1141b587d711a6 0x6407880210572 0xec22f8003033a 0x384421805f114a)) (q (w 0x226c43a8b8f0ab2 0x260c00d403b802a 0x12ec1db8abe80bf 0x17cc1d5848b10b2) (w 0x23cc4b1891b16a6 0x6d416e86850d1a 0xce402285b51496 0x145c7855907a6))) (q (q (w 0x3c401082b905de 0xc637883b09aa 0x19e41a803b0032 0x162a034c5830c09) (w 0x1a428881b50286 0x5401080190572 0xcd4001819d0b56 0x2e3c01d801900ce)) (q (w 0x1904458868880cf 0x64168812680d3 0x21f44818b2881b7 0x3862ff85670a92) (w 0x2dc28583c700bd 0x5401082ef01c2 0x3d42bb405f81b6 0xc4388a7f0a4e)))) (q (q (q (w 0x152443e8a0a81c3 0x203c07040f58ace 0x14e402f877508c2 0x7d45c7855901b6) (w 0x2f5c3ab40e18f82 0x14e452585cf036a 0xae402280db0b6a 0xc0788b8f0042)) (q (w 0x38407bc4d50032 0x30a070c03b03ea 0x3dc1e9845d0656 0xc00c803b002a) (w 0x12745bb403b971e 0x5944c184010036 0x363c1f9841b0266 0x310c2d7845d04a6))) (q (q (w 0x2e3c00a803b0fda 0x6e033880f01c2 0x127c24e81650e89 0xfcc06a84010382) (w 0x17fc22e873f1b1e 0x16ac621861d0b5e 0x2fec599403b802a 0x144452580410d96)) (q (w 0x3c400a851301aa 0x322033c0190006 0x1f6c63c877904f2 0x2acc16e868b0c32) (w 0x260c03381b50f76 0x16d41e683c70a4e 0x17fc02280b71116 0xae4168813f05de)))))) (q (q (q (q (q (w 0x3c400a888f0042 0x19e3f880030032 0x2ddc1bf805f00d5 0x17e01082ef0322) (w 0x1ae0dc8ce50de9 0x36c08c858501e9 0xc09f802105de 0x16a400a801905a2)) (q (w 0xf1c24e805e816f 0x6a405b851b0a66 0x1142da806b08de 0x1bb4084810b021e) (w 0x14346868f0c96 0x8415c82d105de 0x1fc43e48015111e 0xc01d80670b52))) (q (q (w 0x2d1c444405f8032 0x23d40098b49078e 0x2c7c28980d50082 0x24e446281b50656) (w 0xb4401082ef00be 0x21ac01d80190006 0x1ab43ab823c8027 0x13444a9868f069a)) (q (w 0xbbc00288c509b2 0x21ac1b585b5066a 0x20e419a8045045a 0xc01082b9110e) (w 0x4c00c8015111e 0x3292001c1510036 0x190c46682f904c2 0x1c07388d10292)))) (q (q (q (w 0xdac51740078572 0xd3c00040138572 0x661a787c2802b 0x301a00dc69b13f1) (w 0xc3fc40218562 0x22e455f82248077 0x17e0808000808b 0x2033c2c70001)) (q (w 0xb94000406b837e 0x30e1748000816f 0x206ac2eb0001 0xb4408340db85da) (w 0x3d6082800081c3 0x207bc0fd0001 0x40c00040fb81f6 0x4060e1800081fb))) (q (q (w 0x2081c2c50001 0x7140004105868e 0x4660e58000820f 0x74208ec1cf0001) (w 0xd74000412785a2 0x50e4a880008267 0x20a8ca290001 0x2a7c000417d8f5e)) (q (w 0x6365cc80008303 0x20c9c6350001 0x268400041a39afa 0x6a63db8000834b) (w 0x20d5c4530001 0xc7400041b98bb2 0x6fe1a480008377 0x20e1c5950001))))) (q (q (q (q (w 0x54c000406580ca 0x716183800082a7 0x2055c0ab0001 0x16744f840018032) (w 0xb401580198912 0xb600188728057 0x71e105898907cd 0xca2024c0ff0091)) (q (w 0x41406a40ed81da 0xcbc06e41058206 0x2e005804e81bb 0x8ac3bf889915c5) (w 0x254c48b877a809f 0x3fc07c83f48393 0x73e00188808397 0x294a074c5fd01d1))) (q (q (w 0x442065c4d50196 0x16020e8c13300be 0x113c13441d58f22 0x776028861a83b7) (w 0x24420f6c46107d9 0x5fa0f9c19d08be 0x1c320fbc09f01ea 0x6d400c41f988be)) (q (w 0x3c42878511076a 0x7ee13685248033 0xf82008c0f10021 0x352100c3b708b2) (w 0x12c09b420d856e 0x11f409a84ac842b 0xdc40ec89f8826b 0x10420b81cc8433)))) (q (q (q (w 0x1440798c70839b 0x122c3e2881108ea 0x117c1db82310402 0x86e32d81368403) (w 0x200bc0170015 0x7b404340018b86 0x18344fe862d085a 0xf8402880eb0cb6)) (q (w 0x117c56387c509a6 0x7b60018740810f 0x2334479826313f1 0x584005422186e2) (w 0xf8401481dc82c3 0x43c304402987d2 0x135401641dd8216 0xc111c8a9005b))) (q (q (w 0x774347865c844b 0x89e0e6817e83bb 0xea031c42300c5 0x7fc0884107820e) (w 0x87e10f803a8457 0x3f607e811d01b5 0x2232116c01501b5 0x17c116423d8006)) (q (w 0x3ec03380c2845b 0x3ec033822a8187 0x8ae258825681f7 0x13dc56a8b23177d) (w 0x5440dc8059032a 0x4b402f81c518d2 0x3f43ec80fb10be 0x40c19240fb839e))))))) (q (q (q (q (q (q (w 0x8b422283a3073a 0x1f644bc41518c02 0x4642a4822a845b 0x1f6411683971206) (w 0x40c59e839a8457 0x544115805f0222 0x3ee00a87d901f6 0x4b6091812d10bd)) (q (w 0x2dc42ff84af0155 0x3042055c1cf01f6 0x3f4055848d1826 0x7140508d8e81f7) (w 0x94c092815700b2 0x1bf407d85fb01fa 0x1234088810300ce 0x16606d81af0156))) (q (q (w 0x36c0d786db01f5 0xea02cc01500b2 0x17c02c4067811a 0xd9c141868080b3) (w 0x1f7c636838f0726 0x2861538256811b 0x2ae0b280f702f1 0x217a07bc28104cd)) (q (w 0xb340b740fb8006 0x40e27b8bda81fb 0x2a088c9f50015 0x11a401041258796) (w 0x12604780488043 0x2a0a8c6c90015 0x14ac4264147828e 0x6be296890a82df)))) (q (q (q (w 0x109a0e2c52b13ed 0x3bc01541cf89da 0x3be1f786f08057 0xea04bc289012d) (w 0xa8401d422b853e 0x906151803a845b 0xea035c06b0075 0xaac01d42458526)) (q (w 0x92e156803a848f 0xea126c2af0075 0xa5401d424f852e 0x25604a803a84a3) (w 0xea049c0930075 0x22c01d40918122 0x406080803a8117 0xea0efc1df0075))) (q (q (w 0x78c01d41e183c2 0x7a60f4803a83c7 0xea0f3c1e70075 0x79401d41c18382) (w 0x85e10b803a83cb 0x49a01dc21d0075 0x7d404d412783ea 0x1e08580068137)) (q (w 0xd0a022caff0089 0x26ac07d41f58a56 0x13bc3de421d8126 0x8d212ac5090a0e) (w 0x2422130c241049e 0x223445188e108be 0x219449e4263870e 0xfe01f812684cf))))) (q (q (q (q (w 0x3ea138c0370135 0x2dec4cd812b01f2 0x4f4184412b825e 0xaf416e413d83ca) (w 0x1540a540e781ce 0x5ac071405180a2 0x52e27b867e81c7 0x9820b5c4470875)) (q (w 0x986628803b0592 0x3ea10ec1e70439 0x6540b28167028a 0x2540ab41458322) (w 0x293c4c28c8e84e7 0x22c5ab42758506 0xa0621c859284f7 0x17411a806b043d))) (q (q (w 0x78c21a405d83c2 0x17602e821680d7 0x704051822d04ad 0x15440e0851083c3) (w 0x24e04980fa8383 0x394139421780ce 0x83e10783f084e7 0x21a144cc6d07e1)) (q (w 0x120c01440878906 0x8ec659402981d6 0xadc08080d48477 0x4e417b81bf01f6) (w 0x89a080c1430212 0x2f2c245832b01ca 0x135448b83b50082 0x174049821e844f)))) (q (q (q (w 0x17c0d18105049e 0x7b202ec1070186 0x15440f040938162 0x95c209846a8187) (w 0x68e05180c9087e 0x2c7c20c8bfb01b5 0x78608385110a26 0x2c7c20c81ab01b5)) (q (w 0x6ae08385110a26 0x7a4045813919cd 0x6d4082421f879a 0x74c1368235040e) (w 0x3d453a80d483a7 0x94c25a8bd8840f 0x6fe0df81c2849f 0x4cc08c85511581))) (q (q (w 0x9b603a8a9a8387 0xa3e09883351061 0x173a149c3310b71 0x42c5d6429582de) (w 0xbbc0028617074a 0x6160c28174852f 0x22e045809104a5 0x197c22a894701cd)) (q (w 0x85a015c02b166e 0x39e0f382611356 0x31a129c12f02ad 0x934049cc0d0126) (w 0x119c0f64261812a 0x9361268c0d0126 0x85c07d80ff04a5 0x4f609e83050596)))))) (q (q (q (q (q (w 0x14c42968cc701b1 0x5e40b28216853f 0x17bc67f857e82f3 0x6c407442a186c6) (w 0xa8e0e08b2481d3 0x18a153c1e718d5 0x9143b4823502ce 0x7045f78903048e)) (q (w 0x2492031c1b106ae 0x15444a5802309ee 0x71a0e0c1b10a9e 0x194c03a81a10516) (w 0x259c33c821b0ab2 0x140c10084e9166e 0x1d622f88590a12 0x8061be83570549))) (q (q (w 0x86e2d0835f0bc5 0x922152c1b11265 0xddc55d839b0b46 0x1dba124c1b106fa) (w 0x119c058802f09ee 0x1ef2017c1b10276 0xaae27784fd011a 0x116427f808d07e1)) (q (w 0xfc28a408d89d2 0xfe0bf80410e36 0x9b61f0826d07cd 0x1044f481cb02fd) (w 0x152c2878b190b96 0x1f1c48f81ed0362 0x6d402441cb9296 0x12c02b83b30412)))) (q (q (q (w 0x12141da8a9b07aa 0xefc256813508de 0x1394274808d04da 0x1ba2024c1b1025e) (w 0x6dc16a827d1932 0x15c0d082090416 0x19e454d83d50ca6 0x11bc1188485090e)) (q (w 0x142413683bf095a 0x13a42728859122e 0x13dc0ca405788c2 0x2bc0948b550046) (w 0x8e0d8894b1a7e 0x4a4011814b00f1 0x157413f83d08047 0xb6c50882dc826b))) (q (q (w 0x1c615d80708413 0x7ca105c0031155 0x10a20f9c4ef0ab6 0x32a44a18b350ab6) (w 0x8d42f382370a72 0x168c16481df13d2 0xd9c1b183050612 0x1992118c1b106da)) (q (w 0x83c0d98905046e 0x8c40ce807103e6 0x674001885d0276 0x123417780d901e2) (w 0x13bc04c40d988be 0x1cc414380f68133 0x21b42ad87611856 0x157463640f788be))))) (q (q (q (q (w 0x1ef41078c2b0426 0x13f426984cd01ee 0x4f41c1883c8427 0x4ec00187a10c0e) (w 0x13341c384cb01b2 0x3660d8820b09a6 0x364118c0031145 0x21e48d808681b3)) (q (w 0x1abc3598917134e 0x241213ec0f30d5a 0x83e10789430aba 0x9fe42d893b053d) (w 0x1f5c143c0031055 0x140f98071041e 0xdac14341f3833a 0x7ce07881f3055b))) (q (q (w 0x9f403887d7041d 0x133404c86cf0882 0x1d92107c45f09a6 0x84c580832d177a) (w 0x21a109c4fd0572 0x1a5c34c8917104e 0x84c00880f30d26 0x7cc0028287041e)) (q (w 0xab424684cd09a6 0x1724246820b04fe 0x932043c23101b2 0x24c400840d980de) (w 0x2d12079c36b071e 0x130459a845108aa 0xccc0ce8d211286 0x19241e28bd083e7)))) (q (q (q (w 0x2a6c4e186bb08aa 0x13343de867d13fa 0x13bc030420b89a6 0x134c26681f30416) (w 0x3c403882b917ee 0xdac469810f0216 0x96c00d4061833a 0x157c2fb8a610eca)) (q (w 0x18200dc36b09de 0x29bc42e8897091a 0x13406b4061810e 0x1c2c47489ad0d36) (w 0x11444888255085e 0x31b46908943166a 0x4c199836b00e2 0x6c42a282a281af))) (q (q (w 0x1545e8869683e7 0x7ca02ac219009a 0x225c06b81f384b2 0x134c0438a6f10ba) (w 0x95206bc4cb099a 0x250c0f884510e16 0x82e196833318da 0x1d9401484fb15e1)) (q (w 0x1a5c34d80bd104e 0x2410c81d900aa 0xb5c105801b0f7a 0x123406b848301e6) (w 0x21c537885d112e 0x1841b584cd09a6 0x2544a5824c8013 0x24014c19f0efe))))))))) (q (q (q (q (q (q (q (q (w 0x21c53780610f42 0x21c537882b1156 0x53c06c877e8013 0x6d469240558fd6) (w 0x3c440282e1076a 0x114412a406192a6 0x1c2c11c89430d02 0x192c32689530d66)) (q (w 0xd9c4a580550c8a 0x2f6078885d112e 0x1861c780610d59 0x20438582910039) (w 0x11443418b450a0e 0x34844a18677166a 0x2f403880610666 0x3c442e88970ade))) (q (q (w 0x209c01583e6803b 0x19241df8953122e 0x4ec02a84ab0c8a 0x225c26984e509f6) (w 0xe82015c0f110ba 0x254c479825713de 0x191432182410152 0x3c409d80550702)) (q (w 0x6c40f381990e82 0x79c0cc87410a96 0x18412c89e90056 0x24455801d06da) (w 0x1334269808714de 0x4fc25a894b0362 0x39a015c08714de 0x168c2f340618362)))) (q (q (q (w 0x2f040bc825280e3 0x15340388c5103ca 0x4f41c18d4313d2 0x2063d081b1025e) (w 0x21c53780090056 0xa43d040098996 0x29bc0048029833a 0x1c642944009810e)) (q (w 0xae44b801318da 0xac07982d70415 0x1dfa015c85d112e 0x21e227846104c2) (w 0x6c36787170a51 0x1334246802b0037 0x15bc42e889709a6 0x20ac00488ab0052))) (q (q (w 0xac00d801c8057 0x134c266882b1156 0xa42b7885d112e 0x7404040098012) (w 0x132c01484d3099a 0x132c0f980091156 0x4e07980128013 0x1d0409d830b0019)) (q (w 0x4c00dc94b1056 0x123404c87bd18da 0x228c22f885d112e 0x6a00ec3870c0e) (w 0xf1c4d8801d06d6 0x20f40f185210a3a 0xe1c26588ab0c0e 0x20f200dc1b10012))))) (q (q (q (q (w 0xae0d8801d8c0e 0x1dfc3d080950c49 0x6741e3826b04ee 0x6c290851d033e) (w 0x132c015825903c6 0x260018009070e 0x21ca00dc25f092d 0x21ca004c0030012)) (q (w 0x24111402b89aa 0xc0c38540098006 0x662a280188103 0x149c433832b04c5) (w 0x1cc435980191146 0x19243258953122e 0x3c40ce861f0c8a 0x2401688a910e6))) (q (q (w 0x2e4c07d40198996 0x2940bb816510ae 0x15ac0fd40bd8252 0x2b543a08195078e) (w 0x4a469f80af017a 0x1dfc05ec1b11296 0x132c0728483012e 0x643d0802d1152)) (q (w 0x228c004852710e6 0x1c143988262812f 0x149c1eb85070656 0x75206bc8a308be) (w 0x1ac44a9873119b2 0xaac277828b0d5a 0x133442e88971156 0x7206cc8a309a6)))) (q (q (q (w 0xf340448ce703de 0x67c3bf80bd1782 0x25c09480d901ae 0xe1c265852708be) (w 0x1e8401688a90012 0x6c445188730032 0x11c1af8126803b 0x2f8c2a2850f007e)) (q (w 0x132c04bc0e51152 0x20aa06bc02d0012 0xaac2d9892b0396 0x1ab43ae835f0ed6) (w 0xed40238687024e 0x151428781b51156 0x225c00484cb17c6 0x1e8401688a910ba))) (q (q (w 0x7406b88730032 0xd7c06140098006 0x3ec02181a28033 0x5ec13d81650116) (w 0x8b41af82291a7e 0x7b200ec1b10146 0x2aa430f402d8a9e 0x2411e408b8722)) (q (w 0x30e1288d368013 0x6c41be813b0199 0xdc43478208819b 0xae428389110e16) (w 0x36614084ac81af 0x512073c3c901f5 0x1daa079c90315aa 0xb240ef8235151a)))))) (q (q (q (q (q (w 0x4ec55d83090b46 0x2072097c1b106fa 0x198401389c31556 0x13bc59a88cf0f7a) (w 0x9e0d884d309ca 0x1c2c3de864d1385 0x9c06b85070ab6 0x172442e88970012)) (q (w 0x9e451845f01e2 0x1dfc00c824717dd 0xd5c25a80270336 0x21cc3d080091082) (w 0x9e0d88003111a 0x132c013812f1055 0x9e00180091082 0x24e4076884907b5))) (q (q (w 0x190c4a988cd118a 0x2cdc3de801f0c8a 0xae426984fd09de 0x34fc04f80e0803f) (w 0xe6c11780fd0532 0x35e0d883571736 0x60c0708037009d 0x34fc051817b02ca)) (q (w 0x1dfc06b837f1206 0x225c265801f1406 0x1e8407885c910ba 0x6c4420887306ae) (w 0xefc4138a90803f 0x12d430f84ab0c92 0x13f409d87a1111a 0x21cc3d080f109ca)))) (q (q (q (w 0x228c013801f1056 0xde0018009111a 0x280c3bf813b0401 0x1e84451887301e2) (w 0x7c4158037111a 0x2442088a3004e 0x132c1338003111a 0x24001884106ae)) (q (w 0x22e200fc0031156 0x23cc3088b53021a 0x16d438086ff11aa 0xde21b877e804f) (w 0xa6a027c8490299 0x7c11140d798c6 0x167a00fc003111a 0x1ea070c06f0042))) (q (q (w 0x209c0e3407b8772 0x4a403140ed8c32 0x24420801f00c7 0x4362a78ad481fb) (w 0x145207ec0fd1151 0x49c0a2810d821a 0x183a093c1b10f6a 0x1dfc4bd808317fe)) (q (w 0xef420880c107e6 0x9e409383b50082 0x2442083570736 0x3fc45185270252) (w 0x30600f8bc1079a 0x2f7c56a8187126d 0x304481876b0b42 0x21041ab84cb1782))))) (q (q (q (q (w 0x3060d8801f0012 0xd42a7855101e5 0x132c634817f007e 0x4a4004884106ae) (w 0x7e06081b1003e 0x3f201ac5a1014d 0x99a00fc8a9003e 0x7c42084cb06ae)) (q (w 0x223401580091152 0x24421f40098006 0x654575801f813e 0x77201fc2470162) (w 0x1424134870b113a 0x59c4ab40c181e2 0xfc01e80910c4a 0x6c44818247119e))) (q (q (w 0x23cc10488c0807b 0x1c2c37f82210d1e 0xae41cc85030b32 0x1dfc00e803c807f) (w 0x217425a80c10336 0x117c01f84e506ae 0x1e8443980f11146 0x225c44683870b92)) (q (w 0x91c00f401d8012 0x233c591819b0efe 0x139425a801d0182 0x225c004845f007e) (w 0x1724451838710ba 0x1e8443980f1111a 0x20aa00ec8ab0362 0x7600e801f854e)))) (q (q (q (w 0x130422a85c5009d 0xce43268221000e 0x275438586ff0662 0x225c2da845f1462) (w 0x66c01b400790ba 0x22a40048601000e 0x1e8444688a3003a 0x1e00f88ab0362)) (q (w 0x25f45d3401d81d2 0x167c2308554807b 0x76c064404f8efe 0x182c04f80910212) (w 0x6c456a81ed119e 0x235411082948183 0x3840a786450c86 0x15bc25a80c1080a))) (q (q (w 0xf419c83310496 0x22ac027844d0b6a 0x1e84446801d1152 0x145a060c0070012) (w 0x10c0c4839f0b12 0x5d405f80c918b6 0x5a4305809f0122 0x92c56a81ed119e)) (q (w 0xe6a021c1b1089a 0x31404888cf0316 0x10c2348021014a 0x3040cd877f096a) (w 0x16d401e832b0496 0x74454888d1156 0x6c400380090f42 0x1c0788872800f))))))) (q (q (q (q (q (q (w 0xca003c01f0f42 0x53c02680d10b3a 0x3c44ae8233090e 0x1934347891710e6) (w 0x117c3ad870b0e02 0x2104451819d0012 0x763d08007111a 0x216412d84590511)) (q (w 0x21441c789b50a12 0x23cc359870b1426 0x190c325864d119a 0x15200fc36b033a) (w 0x225c004801f1296 0x22a4078819d10ba 0x210443988ab18de 0xed41bd401f911a))) (q (q (w 0x1d0403780a502e2 0x15a4017824d1646 0x31bc02788a90276 0x2443984b501e2) (w 0x20ac4468841033a 0x1e84003801d003e 0x2a445858502800f 0x191436287010dda)) (q (w 0xf1c016401d88be 0x140c27284a50a2a 0x4da00fc45f0012 0x4d40288209161a) (w 0x23cc4d387311522 0x1bfc38187050c9a 0x27c40da801f0e16 0x16742cc846f076a)))) (q (q (q (w 0x254c48b84870916 0x17244a584b5003a 0x2443980f1112e 0x1e84003888d1146) (w 0x3c40348036803b 0x1e8443980070012 0x7430081b1111a 0x7642088a31156)) (q (w 0x2143ad85270101 0x74145819d0b76 0x1e8444680071146 0x6c4493401d8012) (w 0x114404688aa803f 0x1934359870b0a12 0x2140d6814f0c96 0x7142e788a8805b))) (q (q (w 0x27c40da81b71a4a 0x14242ce859908a2 0x235438584871742 0xed41db8953122e) (w 0x6b40b886450c9a 0x3c42b7885d0c3e 0xd5c00f402f810a 0x71200fc84110ca)) (q (w 0x173c42c8473076e 0x235438584870916 0x16d4322864d122e 0x59c05082348067) (w 0x9c404d81750072 0x2942a384a9053a 0x6c4158802108d2 0x2c442b481ec8043))))) (q (q (q (q (w 0x841cd89030146 0xcac01986ed0212 0x7c45483d30672 0x66c3bf82b11156) (w 0x217400484b5005e 0x223400e856f000e 0x21043d0887301e2 0x225c016401d8362)) (q (w 0x240ce80f110ba 0x22343d08873003a 0x5ac2524007800e 0x282459185a10502) (w 0xd5c2a281bd127a 0xd6c03d401d8362 0x35c05c401f8772 0x6c411a402d832a))) (q (q (w 0xce0d88902805f 0x21f201bc1b11489 0x6c40be40398362 0x10e0d883fa807b) (w 0x2152026c1b11735 0x6c4592404f8362 0x1560d88bee80a3 0x270203dc1b10715)) (q (w 0x6c41bb40818362 0x2460d88924811b 0x26da050c1b1119d 0x6c40de40bf8362) (w 0x3260d883728183 0x74a02ec1b100b9 0x116c09a40d18362 0x4c43940d7880e)))) (q (q (q (w 0xe72009c48d1156 0x8ac01c80e18066 0x3a63008037048a 0x217a026c3570099) (w 0x31c04f843919ce 0x5b41a081650f26 0x13dc058867f031e 0x8545e040b18252)) (q (w 0x85a063c89701ca 0x3ce0ae815b01f2 0x48c09682171321 0x362079c00701e6) (w 0x282456a87410b42 0x57c4a580c10a8a 0x1c1a060c5fd06ae 0x2e4c42f40d995aa))) (q (q (w 0x18c42040f990ae 0x18e42080e9000e 0x2d405985370a49 0x2f041e681e900da) (w 0xdac11f406d82aa 0x25410e877f1056 0x2ce003800900ce 0x2cc003806d02ad)) (q (w 0x223445180631156 0x8fc10f877e80db 0x5644158bc106d6 0x22ac03680b30256) (w 0x18c45180070012 0x18e0038129111a 0x5545e081e90075 0x63c0548ad48077)))))) (q (q (q (q (q (w 0xe401780b902ea 0x11f4071816500d6 0x55c10b8067012a 0x3cc420824b0076) (w 0xee0038129000e 0x261c12e80531949 0x1a6c479839116be 0x142438586ff0d6a)) (q (w 0x252c199832d010e 0x32c45480290026 0x2424688ab06d6 0xec15c813f112e) (w 0x1c43980611056 0x27e2009c063111a 0x1a6c48b801101be 0x264284870b0e02))) (q (q (w 0x13bc01f402988be 0xee44b80e5018e 0x19f435c83b71021 0x21440d086550ca6) (w 0x1cb43ae85b110b2 0x117c33686c50e02 0xf1c3a040538a4e 0x11bc28a84ad0a9e)) (q (w 0x121c27281b5076a 0x2401f82dd0916 0x172415c8873112e 0x246c2d88074807f) (w 0x1a6430c88270e62 0x245c01f80110d2e 0x4fc42e805312a6 0xa42e4852708be)))) (q (q (q (w 0x2444b800710e6 0x269c02b403f891a 0x1cdc395872f0cea 0x117c28185ef07a2) (w 0x16c202bc28d0a4e 0x1c1433a89a70e62 0x1dfc02b870b0e06 0x82401d80eb0046)) (q (w 0x21740048953122e 0x149c22f813f112e 0x35c15c800710e6 0xd8c42083570b92) (w 0x228c455894b007e 0x1cb415085028047 0x117c00480230e02 0xfc42083570a4e))) (q (q (w 0x8e45188ab1296 0x250a01dcb5903f1 0x245c46a829306aa 0xec27784e900a6) (w 0xd1406b848d0052 0x7e2014c2b90b6a 0xd542398b35004e 0xae448b88d50db2)) (q (w 0xedc59a403f8b6a 0x1c0442c81f91022 0x1aec36b803f0d8a 0xdbc33b89710d02) (w 0x22a42da83450052 0x123415c80d70046 0x4fc44b885d0012 0x21cc451852708be))))) (q (q (q (q (w 0x2b52011c8ab000e 0x924026802d09c2 0x1804164822906a6 0xdf455d81b31876) (w 0x2234011882b019a 0x1c09480071082 0x2cd407b40238026 0x348423983b71286)) (q (w 0x724243848b065a 0x245c4a9852719b2 0x1bc42980ec8053 0x2f40ab869700f2) (w 0x117c24680e50022 0x4a44518527111a 0x2042016c2ef000e 0x1afc42c8851081a))) (q (q (w 0x1b14380872d0eba 0x12440148d2118da 0x35c11f877f005a 0x225c42e800906d6) (w 0x22341c3852708be 0x172443988a30516 0x1ea014c8ab091a 0xf1c27b84ad0436)) (q (w 0xb60e082a500f2 0x2e04382855901d9 0x117c041819f133e 0xb201fc28b0a4e) (w 0xe1c014882b0c0e 0x2234451803f0efe 0xa600381290012 0x4fc24680cb1155)))) (q (q (q (w 0x269c024402d800e 0x13bc35a86751246 0x286c43787570ea6 0xb441588ab0b6a) (w 0x22a419a8a5301d6 0x117c44b885d0052 0xfc3bf88730a4e 0x2444688a3000e)) (q (w 0x302011c0130046 0x2a82014c0070252 0x18643b282050036 0x26cc34b869b09de) (w 0x6d416e80770022 0xa4c2e785390a2e 0x254c46a82270ba6 0x462da82b9068a))) (q (q (w 0x1d744fc89bb1541 0x462b780110d26 0x236200dc12901b1 0x6c202816f166a) (w 0xd8c1b8836f12e2 0x20c230891f0022 0x223444b885d091a 0x21cc00380230ade)) (q (w 0x16d400982b9068a 0x2d1a008c0091152 0xcc5ef80a31782 0x1d0400d847b0192) (w 0xe424a402d95aa 0x2940aa829d01f2 0xac40168c0d08d2 0xe201fc129089a)))))))) (q (q (q (q (q (w 0x20aa024c4311632 0xfc3bf80490022 0x8c45580070052 0x2f0401c8184807f) (w 0x294044829d018a 0xb40278c0d08d2 0x4a422682b10062 0xb4008877e805b)) (q (w 0xfc095882b0052 0x4600380231156 0xed437380970915 0x6d4455850f03e2) (w 0x72c5f185451056 0x4fc004848d0f8e 0x4442080230026 0xa600388730b92))) (q (q (w 0x21042b7811b1155 0x9b410183e2805b 0x165c1df83b5089e 0x152445e84ad0a2e) (w 0x1ec25b847b02d2 0x9e444b8ad50e82 0xc42a38bc68063 0x13942f8403184f2)) (q (w 0x163415485590122 0x6c2a384690b2e 0x180c018828f06c6 0x3ac09485b510b2) (w 0x1d7438086c5123e 0x1dfc016882b0262 0x294c07283350946 0x21cc004888d1082)))) (q (q (q (w 0xa445588a9000e 0x1e01180130022 0x2601b822b01c1 0x10a008c74f0915) (w 0xc00340138206 0x22040a38872800f 0x1e8445588a3000e 0xe41cd401b911a)) (q (w 0x3bc22c80448047 0xf4c1cc88f30672 0x54427686dd0782 0x11c407884d5024a) (w 0x21cc455888d0016 0x1c440889710ba 0x6e00d856f0f42 0x1c014c63f1151))) (q (q (w 0xc62e480e8805b 0xde30888fb023d 0xe6670862b0071 0xfe26a82fd1155) (w 0xb4003888110e6 0xb6c139877e8087 0x1a3c48d850308c2 0x16d42e987570eaa)) (q (w 0x220415c88ab09da 0x6c016802b000e 0x8a022c0430212 0xc240ef80310496) (w 0x2104022882b06fa 0x8e01680430212 0x22e406782bf0eb9 0xfc455f89430ca2))))) (q (q (q (q (w 0xc429d82108063 0x149c041828d04de 0x11622f84ed034e 0xc4306807d04dd) (w 0x32240d084d70caa 0x117c08b81150a0e 0x174a018c4ed0a4e 0x1c0401388d509ae)) (q (w 0x69c01b80450062 0x117c27685b501ae 0x4fc44b885d1156 0x228c01180430036) (w 0x8e01680071102 0x172400d86010071 0x210401680231056 0x22ac0b088728047))) (q (q (w 0x22a2013c0071102 0xac018c8410102 0xae01180271056 0x1c8c11b83150ced) (w 0x158404684770da2 0x322442c8459035e 0x246c45c8b5304ca 0x174c3a6875511e6)) (q (w 0x13b401885b50056 0x42444b885d1156 0x20ac2b780071102 0x21040218023004e) (w 0x17243008ce08047 0x8c1958841005a 0x20ac21880271056 0xcac420801b004e)))) (q (q (q (w 0x23c262401b8046 0xf0c6a68a528047 0x2c01f8111044a 0x220401388730c7e) (w 0x9e00d88ab000e 0x6c01383350051 0x5cc0174007800e 0x6540c88741015e)) (q (w 0x2b405f401b8cfe 0xc003888c804f 0xa648e899e800f 0x66c14684650175) (w 0x1c02e402b80fe 0xc620481c4805b 0x54a016c02d0f41 0xde0038107034a))) (q (w 0xb401b85c903c1 0x1a9a016c7a1000e 0x4a407c877f0052 0x22ac003805f0286) (w 0x21cc415815309aa 0x14c007005a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,139101174456372),(1,249),(2,1491011),(3,53),(4,140750441906216),(5,8322211925),(6,140754468946125),(7,309519165886895821522853093401),(8,31435465893739874455027720),(9,972895730904744068),(10,12953559092),(11,4685909891720541642807),(12,139099831935016),(13,74961592089314525004873873),(14,77380587624862777450619073),(15,31435465893739871569346565),(16,72845344666149721069461545),(17,1116976830026489993),(18,65969227100266820102851095985805008900),(19,869292044929081479),(20,623996741133567456504428634136),(21,82211125134827147759853580),(22,16643325976),(23,12483674284),(24,33853944744786187493326892),(25,12953575596),(26,138003206561927),(29,38388006967742994200567870),(30,9445872482560639115316),(31,74958012939022434535178262),(32,1613965),(40,1139540462862188716),(42,106115489988780),(44,12953264180),(45,999917878961578119),(47,10268876852),(50,1085498367919177780),(52,34155733486817281222803473),(56,1139540462862303411),(57,99135754568062822179479577),(60,139104328851662),(69,19647332181198188323217428),(73,8892312542607792283784),(77,684622468900487209),(80,122060287959172),(83,118761685926023),(85,120958896726068),(88,5030569958491502513184891116593288),(91,103366039732276),(95,869292044929081486),(97,788209658779205672),(104,6004066187765873583292994294251561),(105,3925084980185476497832361012339828235668865028),(106,846774597487591476),(109,103365100077108),(110,15089999660526313381934),(115,8191322758109539221636),(122,10000310324),(125,9798992004),(128,6288141253337574274091264694976552),(129,118761685901447),(130,102815344263220),(131,11073388584),(134,9335169516614597509284),(140,11611185204),(142,11074052148),(144,4381532852078096414519323231780889),(153,16980090932),(154,13577375657531822956585),(155,102762605791365006471888902),(161,14429610036),(165,968387732090044561),(169,138546787024920),(176,572010484829167671),(177,1130522268155822230),(192,77380587498732847335899188),(198,11946467380),(201,140754468692020),(203,589390163537062173694906462883213234929689),(212,16979746868),(213,131954347769896),(220,1157564209300668468),(221,112713096601652),(223,1080967273655443508),(225,1139507474359001140),(230,1135028615354220692),(231,1062190941012775680964485652501),(232,139100167544884),(245,1261038133911388167),(246,14631420108),(250,519972560685230348484112524615078029770796),(251,990895281846394932),(255,139101174472756),(259,990895284060987444),(262,846766899831668787),(285,13577312602188096708653),(286,96),(295,614090803226048252206296219780),(302,14094708658021262041135),(307,1139543211641372736),(314,1000349247404609903721594560550),(331,8215069165220513699564082417418244),(335,1720444883825246273),(361,106691873013548586677510161),(413,38387305766268418042265644),(458,1499188),(494,7748194942845528129706708777156652),(504,15053020595190753755202),(508,999917878962077875),(533,115465402853049207104331808),(555,12986944728737727643665),(587,4132570614954423861292),(592,3579082717201176887313),(611,15200680126069894455316),(621,38386973832974677137874969),(622,168797668150216573936684183442075429158916),(673,4021678473083544305710),(682,29319845686869884097691656),(726,31435023104301719850483720),(777,115465919361883271978532942),(779,1823994134176776196),(783,1261030437799796756),(786,8855364993670578290824),(788,38388006895679900456771609),(792,3481873),(799,16980574422),(800,10330613552982870097937),(803,3449113),(805,3514649),(806,3547417),(812,19647332235236435579535368),(826,3547433),(845,3547447),(849,1396224739827400726),(851,96718751479049957876768785),(858,3547457),(871,14942340130748496445506),(920,3481969),(922,38386973855493776128262164),(941,12987016787981905698841),(979,1261089810957910024),(995,16980517085),(1059,1000352269977598010409483690016),(1060,14647012062339038109700),(1068,1585336894333091919),(1078,14093884491595690663998),(1100,1116998822943662096),(1102,13023815693936053395461),(1126,3383607),(1130,3416445),(1132,37783433354953239219109968),(1136,76473708756679522944286908),(1145,3383679),(1148,1585335794821341216),(1150,309521886228302930912586989648),(1155,1445725307763654716),(1158,1720444884026351671),(1163,3416405),(1165,3514721),(1169,3449173),(1181,3137905),(1183,1153060608666992819),(1189,16980336855),(1218,14905446628856175190060),(1222,38388006873149807557795872),(1235,3449161),(1236,31435650401719606072344584),(1242,11806488200064608370720),(1249,123622995615119366364069913),(1255,1585320400853245984),(1260,10330613552982870114321),(1267,38388006895683750760792096),(1280,1711458026743873628),(1287,6051203161248875905109),(1290,1787965337157812228),(1306,314474553079800153584981114928),(1319,14905446628855839596585),(1330,10330424401798990340103),(1360,1720444885033402430),(1361,4685909893919564873760),(1367,1927609368179474524),(1372,1396149973036507155),(1381,12987079838376621940768),(1386,136354408882380),(1387,9150557956291044147350),(1390,131955422757063),(1397,136353871487108),(1405,10330559509787811454981),(1408,1720444882952609847),(1425,139104865722574),(1434,122408425186410819356295234),(1435,119688342092277903713206338),(1442,29319919473846178935898120),(1443,120409140920460),(1466,1585320401456799761),(1503,1139548159443837116),(1521,16980517028),(1528,1153060607593439420),(1529,1130525566757953671),(1571,1648379043718479921),(1613,11806425149670295044137),(1635,14093884496544365289527),(1639,1639371844329504829),(1661,111225344855152482161532969),(1706,15089819494548301324294)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2599016 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0x4cc0e887c700e1 0x220401480070a8a 0x47407340298f42 0x1e406a85a109ee) (w 0x50c470893f0bc6 0xde003805f0266 0x4d201cccfb0a72 0xcbc06e81f51276)) (q (w 0x10e29d853d0b6a 0xfc402189071935 0x28d427784e90a76 0x149c14584d50076) (w 0x19d4068403b88be 0x7b439b801b0162 0x15442a78cfb15aa 0xdc0c980230a72))) (q (q (w 0x1a9c3bf805f0286 0x181c41588a30516 0x6e0038129070e 0x6c35887310071) (w 0xdac303803b02a6 0x20ac44b8387000a 0x117c43985270f42 0x220445580071146)) (q (w 0x210200dc02d0052 0x6c011c7a100b2 0x5c455401b800e 0x8c00d88731056) (w 0x10ac6234017800e 0xe3c5278313121a 0x6741b5829f136a 0x13dc127401b8e4e)))) (q (q (q (w 0x6042a780f503da 0x252c09988e117e2 0x6a011c0070286 0x6e0ce89b50516) (w 0x141428484e90061 0x2cdc22b40298856 0x2764320884909ba 0x2efc0f6402d94ca)) (q (w 0xcc25a814b02c6 0x4e41e680bf0386 0x7dc07d80ad1296 0xc600381ff0156) (w 0xb2000c0070001 0x134c266819b15f6 0x2b2c4e183f0805b 0xe65f188a8806f))) (q (q (w 0x1c083887309aa 0x10e46a8a008077 0x26d4663825d092d 0x10c35686930eba) (w 0xcbc19b89e709de 0x41c0ce898d06d6 0x36a021c0070b6a 0x10c4208015141e)) (q (w 0xec08388730b6a 0xe445580071146 0xe600388a3020e 0x196427288f307b9) (w 0x2145f986430506 0x96425a861f0116 0x39408c80fb00a2 0xdac0dc80b7031a))))) (q (q (q (q (w 0x22ac2f485e700e2 0x22042a281330352 0x132c26a800b1152 0x67444b8873027e) (w 0xa42e7403b800e 0x65c38587570eca 0x6742da898d066e 0xec44b88731156)) (q (w 0x20ac45180050072 0x1acc00d4029802e 0x2cd4321864b11e6 0x141442c89cf006e) (w 0x1cc59b401b833a 0x293c50a81fd1602 0x2ae4532829704ea 0x193447989a7136a))) (q (q (w 0x1c0c44e86b50d36 0xdac00d870b0dfe 0xec014800b1156 0x228c44b8873033a) (w 0x5c002882b0072 0x135413388a88037 0x174a014c8730996 0x235401dc5cf199e)) (q (w 0x73c55740438c8a 0xfc39a83710a86 0x16d444b81130c52 0x1c74021403f800e) (w 0x141447c8b35006e 0x184a01bc8590b6a 0x1c9c01d874d11e6 0x10e2da86cf0e3a)))) (q (q (q (w 0x138c02d81f70135 0x116402184b70126 0x216409f8503089e 0x11c0504043800e) (w 0x173c29c850f0a22 0xefc35140458b6a 0x122c1f1859d0282 0x1a6c49189a7090a)) (q (w 0xedc02287570ea6 0x4da022c08510e6 0x47410640479aaa 0x75c07d87a705f2) (w 0x248c023804b021e 0x1d5c3a9869b0c9a 0x2cd41f8871d0076 0x10c27484ff008a))) (q (q (w 0x1dfc158802115aa 0x21442c80370336 0xfc4408143096a 0xe444b813f0b6a) (w 0x228c42080150052 0x22ac00388731152 0x2a842ac80648043 0x174c29c82430676)) (q (w 0xa444b85b50b9e 0x22a44518841002a 0x1bfc479870111aa 0x5c415801b0042) (w 0x864558007000a 0x18fc2fe84b50039 0x4fc00d88410042 0x22a200dc8a3002e)))))) (q (q (q (q (q (w 0x4fc26584d50046 0x210426d88810c0e 0x2bec069401d90e6 0x191c48d8ab910da) (w 0x1acc02588cd11e6 0x2a8c0df86ab0d5e 0x674145836b136a 0x15bc44b8873000a)) (q (w 0x1c41580170036 0x191c382802c8043 0x274015862f0c62 0xe7a011c4cb02fe) (w 0xcc07d8aeb004e 0x50c00a8119023a 0x744554027800e 0x189404f8012803b))) (q (q (w 0x9e401780af0186 0x261419f8391061a 0x6435088470476 0xf7c08588490c2e) (w 0x7ac245877f00de 0x225c25085550292 0x117c09f84b50ade 0x2c44081431152)) (q (w 0x1ad40ce8873113a 0x1c0448b870b0c9a 0x1c3ad87050e62 0x340808ad68027) (w 0x2204455860706d6 0x4cc42088730016 0x168c2d280071152 0x1a6c00980e501aa)))) (q (q (q (w 0x4cc00e875b0e16 0x12d42b7882b000a 0x22a400b813f0036 0x360038841020e) (w 0x34003856f0355 0x84455400d8036 0x210400688a90266 0x81c5754013800e)) (q (w 0x13941df83f90956 0x660038b450b5a 0x66c00ec0310efd 0x21409f84cb0032) (w 0x1c22f81ff0a4e 0x14542ee81f68033 0x434003819515d6 0x22640e180548043))) (q (q (w 0x400c80690efe 0x7200cc00703fe 0x22ac44b84cb0046 0x220400c80e503fe) (w 0x12d445488730016 0xfe200ec007027e 0x31427284e115ba 0xed402089a902fe)) (q (w 0xbc01e80af0042 0x1dfc44c81c30066 0x3542d281210336 0x7fc042813f096a) (w 0x179a000c0070002 0x2c8c0f6854f006a 0x408e80fb0206 0x252c00c80e5003a))))) (q (q (q (q (w 0x149c09f84b50286 0x2c44088a903fe 0x1c22f856f10e6 0x5c002800d0026) (w 0x22000c01b1056 0x17242b780150c02 0x225c0078841000e 0x9459b400990e6)) (q (w 0x236446682850bde 0x14e42638a3511fa 0x16d430080270a2a 0x3c42085c90ade) (w 0x1a43bf801f112e 0x135400883b7076a 0x21cc22f80850a4e 0xca005c0091156))) (q (q (w 0x2d1c27181cd0376 0x226404f81f7073e 0x29c0cd80fb0efe 0x41406a85a50242) (w 0x50c00a813f096a 0xb4c5ba400d800e 0x9c050877f09ca 0x180400681b5023a)) (q (w 0x117c09f84b50ade 0x225c00788410b92 0x39400388730a4e 0x22aa004c0090016) (w 0x21cc004888102c2 0x5c415801b0002 0xe52000c003000a 0x411e4003800e)))) (w 0x6 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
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
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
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
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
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
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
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
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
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
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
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
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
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
  intro h15 h28 h36 h44 h58 h59 h64 h78 h79 h80 h92 h100 h106 h112 h114 h115 h116 h122 h123 h127 h188
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u51 := (R u115 Z2594 115)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have u113 := (R u121 (R u115 (R u114 Z2516 114) 115) 121)
  have good : Claims4 f s2599016 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4035,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1005,(R u101 Z1898 101),(R (R Z3311 u112 112) u127 127)⟩,⟨⟨(R u36 Z159 36),(R Z4130 u60 60),(R u36 Z159 36),(R u36 Z159 36)⟩,Z1191,(R Z2112 u106 106),Z3525⟩,⟨(R u78 Z497 78),Z1381,Z2450,Z3759⟩,⟨(R u79 Z761 79),(R u79 Z1591 79),(R Z2885 u64 64),Z3916⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4055,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 Z1044 21),(R u101 Z1941 101),Z3333⟩,⟨⟨Z285,(R Z4161 u127 127),Z285,Z285⟩,Z1220,Z2211,Z3601⟩,⟨Z541,(R u85 Z1487 85),(R (R (R u115 (R Z2644 u113 113) 115) u116 116) u123 123),Z3818⟩,⟨(R (R Z798 u14 14) u15 15),(R (R Z1657 u80 80) u92 92),(R u121 Z2940 121),(R Z3937 u60 60)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4076 u60 60),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1083 21),(R u101 Z1995 101),Z3430⟩,⟨(R Z401 u80 80),(R u57 Z1251 57),(R u101 Z2316 101),Z3651⟩,⟨Z566,Z1527,(R Z2776 u50 50),Z3841⟩,⟨(R u114 Z922 114),(R u36 Z1770 36),(R u121 Z3137 121),(R Z3996 u106 106)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4099,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u21 Z1140 21),(R u36 Z2029 36),Z3495⟩,⟨(R u65 Z450 65),(R (R Z1314 u28 28) u58 58),(R u78 Z2375 78),Z3710⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),Z1548,(R Z2829 u51 51),Z3884⟩,⟨Z968,(R (R u36 Z1839 36) u44 44),(R Z3205 u122 122),(R Z4016 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4040,(R u1 Z10 1),(R u1 Z10 1)⟩,(R Z1013 u28 28),(R u37 Z1908 37),Z3317⟩,⟨⟨Z172,(R Z4136 u112 112),Z172,Z172⟩,Z1199,(R (R Z2141 u44 44) u58 58),Z3566⟩,⟨Z512,(R (R Z1392 u92 92) u123 123),(R (R Z2461 u44 44) u64 64),Z3763⟩,⟨(R u79 Z767 79),Z1609,Z2899,Z3922⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4061,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1060 85),(R u37 Z1960 37),Z3341⟩,⟨⟨(R u78 Z293 78),(R Z4165 u60 60),(R u78 Z293 78),(R u78 Z293 78)⟩,Z1224,(R Z2220 u123 123),Z3613⟩,⟨(R u79 Z545 79),Z1496,(R (R (R Z2669 u50 50) u51 51) u60 60),Z3825⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 (R u1 Z1672 1) 37),(R (R (R Z3099 u116 116) u122 122) u123 123),Z3982⟩⟩,⟨⟨⟨Z87,(R Z4082 u106 106),Z87,Z87⟩,(R u85 Z1106 85),(R u101 Z1999 101),Z3436⟩,⟨(R Z405 u80 80),(R u121 Z1274 121),Z2325,Z3656⟩,⟨(R (R Z588 u28 28) u44 44),Z1533,(R u114 Z2792 114),Z3868⟩,⟨Z926,Z1809,Z3158,(R Z4000 u112 112)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4114 u106 106),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1157 85),Z2053,Z3506⟩,⟨Z463,(R (R Z1338 u92 92) u122 122),Z2385,Z3716⟩,⟨(R u79 (R u78 Z648 78) 79),Z1558,Z2842,Z3898⟩,⟨(R u115 Z972 115),(R (R u36 Z1844 36) u44 44),(R Z3210 u122 122),Z4020⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4046,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1018,(R u101 Z1932 101),Z3321⟩,⟨⟨Z179,(R (R Z4140 u112 112) u127 127),Z179,Z179⟩,Z1205,(R (R Z2191 u44 44) u59 59),Z3572⟩,⟨Z521,(R u21 Z1452 21),(R (R (R u114 (R Z2589 u113 113) 114) u116 116) u122 122),Z3774⟩,⟨(R (R u79 Z773 79) u80 80),(R (R Z1631 u28 28) u64 64),(R Z2908 u116 116),Z3926⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4065,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1068 85),(R u37 Z1971 37),Z3395⟩,⟨(R u79 Z335 79),Z1228,(R (R (R Z2270 u100 100) u106 106) u112 112),Z3617⟩,⟨(R u79 Z550 79),Z1507,(R u37 (R u21 Z2720 21) 37),Z3829⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 (R u65 Z1698 65) 101),(R (R (R Z3104 u92 92) u116 116) u122 122),Z3986⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4086 u112 112),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1110 85),(R u36 Z2016 36),Z3449⟩,⟨(R u1 Z421 1),Z1288,Z2335,Z3663⟩,⟨Z595,Z1539,(R u114 Z2797 114),Z3875⟩,⟨Z930,(R u36 Z1819 36),(R (R Z3180 u58 58) u64 64),Z4008⟩⟩,⟨⟨⟨Z149,(R Z4120 u106 106),Z149,Z149⟩,(R u85 Z1168 85),(R u57 Z2067 57),Z3512⟩,⟨Z475,Z1353,Z2394,Z3722⟩,⟨(R u79 Z657 79),Z1571,Z2862,Z3903⟩,⟨(R u115 Z982 115),(R u37 (R Z1888 u5 5) 37),(R (R Z3232 u59 59) u64 64),(R Z4025 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4050,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1038 u116 116),(R u101 Z1937 101),Z3326⟩,⟨⟨(R Z190 u100 100),(R Z4157 u60 60),(R Z190 u100 100),(R Z190 u100 100)⟩,Z1216,Z2198,Z3578⟩,⟨(R Z533 u15 15),(R u85 Z1475 85),(R u115 Z2639 115),Z3800⟩,⟨Z794,Z1647,(R u57 Z2924 57),(R Z3931 u112 112)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4070 u112 112),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1077 21),(R u101 Z1985 101),Z3418⟩,⟨(R Z349 u69 69),(R u57 Z1239 57),(R u37 Z2278 37),Z3642⟩,⟨(R u79 Z556 79),Z1518,Z2753,Z3833⟩,⟨Z897,(R u36 Z1727 36),(R u57 Z3112 57),Z3990⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4095,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1129,(R u36 Z2022 36),Z3473⟩,⟨(R u65 Z443 65),(R (R Z1310 u28 28) u58 58),Z2346,Z3670⟩,⟨(R Z613 u80 80),(R u78 Z1543 78),Z2806,Z3880⟩,⟨Z953,(R u36 Z1828 36),Z3188,(R Z4012 u60 60)⟩⟩,⟨⟨⟨Z155,(R Z4124 u112 112),Z155,Z155⟩,Z1182,(R u57 Z2080 57),Z3519⟩,⟨(R u78 Z486 78),(R (R Z1365 u28 28) u59 59),(R (R Z2429 u112 112) u127 127),Z3746⟩,⟨(R (R u78 Z720 78) u80 80),(R u79 Z1582 79),(R Z2881 u64 64),(R Z3909 u112 112)⟩,⟨Z992,(R u101 Z1892 101),Z3301,(R Z4031 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4036,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1008,(R u101 (R Z1904 u69 69) 101),(R (R Z3313 u112 112) u127 127)⟩,⟨⟨(R u36 Z160 36),Z4131,(R u36 Z160 36),(R u36 Z160 36)⟩,Z1193,Z2135,Z3546⟩,⟨Z499,(R (R Z1389 u92 92) u123 123),(R (R Z2456 u44 44) u64 64),Z3760⟩,⟨(R u79 Z764 79),(R u79 Z1596 79),Z2887,(R Z3917 u127 127)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4056 u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1045 21),Z1957,Z3335⟩,⟨⟨(R u78 Z287 78),(R Z4162 u60 60),(R u78 Z287 78),(R u78 Z287 78)⟩,Z1221,Z2214,Z3602⟩,⟨Z542,(R u85 Z1488 85),(R (R (R u115 Z2645 115) u116 116) u123 123),Z3820⟩,⟨(R (R Z799 u14 14) u15 15),(R (R Z1658 u80 80) u92 92),(R u121 Z2941 121),Z3938⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4077,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1085 21),(R u101 Z1996 101),Z3432⟩,⟨Z402,(R u121 Z1265 121),(R u101 Z2317 101),Z3652⟩,⟨Z567,(R u78 Z1529 78),(R Z2778 u50 50),Z3854⟩,⟨Z923,(R u36 Z1774 36),(R u121 Z3138 121),Z3997⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4100,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1142 21),(R u36 Z2030 36),Z3500⟩,⟨Z455,Z1319,(R (R Z2376 u106 106) u112 112),Z3712⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),Z1553,(R Z2832 u51 51),Z3885⟩,⟨(R u115 Z969 115),(R (R u36 Z1840 36) u44 44),(R Z3206 u122 122),Z4017⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4041 u112 112),(R u1 Z11 1),(R u1 Z11 1)⟩,(R Z1014 u28 28),(R u37 Z1910 37),Z3318⟩,⟨⟨Z173,(R Z4137 u112 112),Z173,Z173⟩,Z1200,(R (R Z2143 u44 44) u58 58),Z3568⟩,⟨Z515,(R Z1393 u123 123),(R (R Z2511 u50 50) u51 51),Z3764⟩,⟨(R u79 Z770 79),Z1614,Z2900,Z3923⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4062 u60 60),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1062 85),(R u37 Z1961 37),Z3351⟩,⟨⟨(R Z296 u69 69),(R (R Z4166 u60 60) u127 127),(R Z296 u69 69),(R Z296 u69 69)⟩,Z1225,(R Z2221 u123 123),Z3614⟩,⟨Z546,Z1500,(R u37 (R u21 Z2710 21) 37),Z3826⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 (R u1 Z1677 1) 37),(R (R (R (R Z3100 u92 92) u116 116) u122 122) u123 123),Z3983⟩⟩,⟨⟨⟨Z88,Z4083,Z88,Z88⟩,(R u85 Z1107 85),(R u101 Z2000 101),Z3437⟩,⟨Z406,(R u121 Z1277 121),Z2329,Z3658⟩,⟨(R (R Z589 u28 28) u44 44),(R u78 Z1536 78),Z2793,Z3871⟩,⟨(R u114 Z927 114),(R u115 Z1810 115),Z3167,Z4005⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4115 u106 106) u112 112),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1159 85),(R (R Z2058 u100 100) u112 112),Z3508⟩,⟨Z469,(R Z1339 u122 122),Z2387,Z3718⟩,⟨(R u78 Z650 78),Z1560,(R u115 Z2851 115),Z3900⟩,⟨Z979,(R u37 Z1873 37),Z3225,Z4021⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4047 u60 60),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1027,(R u101 Z1934 101),Z3322⟩,⟨⟨Z181,Z4154,Z181,Z181⟩,Z1213,(R (R Z2193 u44 44) u59 59),Z3574⟩,⟨Z522,(R u21 Z1456 21),(R (R (R u114 (R Z2591 u113 113) 114) u116 116) u122 122),Z3794⟩,⟨(R (R u79 Z774 79) u80 80),(R (R Z1632 u28 28) u64 64),Z2909,Z3927⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4066,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1073 85),(R u37 Z1972 37),Z3412⟩,⟨(R u79 Z343 79),Z1230,(R (R (R Z2271 u100 100) u106 106) u112 112),Z3618⟩,⟨(R u79 Z551 79),Z1511,(R u101 (R u85 Z2736 85) 101),Z3830⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 (R u65 Z1703 65) 101),Z3105,Z3987⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4091,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1111 85),(R u36 Z2017 36),Z3469⟩,⟨(R u65 Z434 65),Z1294,Z2340,Z3665⟩,⟨Z600,(R u78 Z1540 78),(R u114 Z2798 114),Z3876⟩,⟨Z936,(R u36 Z1821 36),(R (R Z3181 u58 58) u64 64),Z4009⟩⟩,⟨⟨⟨(R u36 Z150 36),(R (R Z4121 u60 60) u106 106),(R u36 Z150 36),(R u36 Z150 36)⟩,(R u85 Z1169 85),(R u57 Z2070 57),Z3514⟩,⟨Z479,Z1358,Z2399,Z3724⟩,⟨(R u79 Z660 79),(R Z1574 u15 15),Z2863,Z3904⟩,⟨Z983,(R u101 Z1889 101),(R (R Z3233 u59 59) u64 64),Z4028⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4051,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z1039 u92 92) u116 116),(R u101 Z1938 101),Z3327⟩,⟨⟨(R Z191 u100 100),Z4158,(R Z191 u100 100),(R Z191 u100 100)⟩,Z1217,Z2200,Z3579⟩,⟨(R Z534 u15 15),(R u85 Z1481 85),(R (R (R u115 (R Z2641 u113 113) 115) u116 116) u123 123),Z3810⟩,⟨Z795,(R (R Z1653 u80 80) u92 92),(R u57 Z2925 57),Z3934⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4073,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1078 21),(R u101 Z1986 101),Z3424⟩,⟨Z379,(R u57 Z1242 57),(R u37 Z2287 37),Z3644⟩,⟨(R u79 Z557 79),(R Z1521 u14 14),Z2767,Z3835⟩,⟨(R Z906 u50 50),(R u114 Z1757 114),(R u57 Z3117 57),Z3991⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4096,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1130 21),(R u36 Z2023 36),Z3475⟩,⟨(R u65 Z446 65),(R (R Z1311 u28 28) u58 58),(R Z2353 u14 14),Z3680⟩,⟨(R (R Z614 u80 80) u92 92),Z1544,Z2814,Z3881⟩,⟨(R Z959 u51 51),(R u36 Z1830 36),Z3193,Z4013⟩⟩,⟨⟨⟨(R u36 Z156 36),Z4127,(R u36 Z156 36),(R u36 Z156 36)⟩,Z1187,(R u121 Z2102 121),Z3521⟩,⟨Z488,(R (R Z1366 u28 28) u59 59),Z2437,Z3747⟩,⟨(R (R u78 Z721 78) u80 80),Z1584,Z2882,Z3912⟩,⟨Z995,(R u101 Z1894 101),Z3303,Z4032⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4037,(R u1 Z7 1),(R u1 Z7 1)⟩,(R Z1010 u28 28),Z1905,(R (R Z3314 u112 112) u127 127)⟩,⟨⟨(R u36 Z161 36),(R Z4132 u127 127),(R u36 Z161 36),(R u36 Z161 36)⟩,Z1195,(R (R Z2138 u44 44) u58 58),Z3563⟩,⟨(R u78 Z502 78),(R (R Z1390 u92 92) u123 123),(R (R Z2458 u44 44) u64 64),Z3761⟩,⟨(R u79 Z765 79),(R Z1601 u127 127),Z2889,Z3920⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4059,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1052 21),Z1958,Z3337⟩,⟨⟨(R u78 Z288 78),Z4163,(R u78 Z288 78),(R u78 Z288 78)⟩,Z1222,(R Z2217 u123 123),Z3610⟩,⟨(R u79 Z543 79),(R u85 Z1490 85),(R (R u115 (R Z2646 u113 113) 115) u123 123),Z3823⟩,⟨Z830,Z1659,(R u121 Z2944 121),(R Z3939 u127 127)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4078 u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1103 85),(R u101 Z1997 101),Z3433⟩,⟨(R Z403 u80 80),(R u121 Z1268 121),(R u101 Z2320 101),Z3653⟩,⟨Z570,Z1530,(R u114 Z2790 114),Z3861⟩,⟨(R u114 Z924 114),(R Z1791 u51 51),(R u121 Z3150 121),Z3998⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4101 u127 127),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1144 21),Z2031,Z3501⟩,⟨Z459,(R (R Z1336 u92 92) u122 122),Z2382,Z3713⟩,⟨(R u79 (R u78 Z645 78) 79),Z1554,(R u115 Z2838 115),Z3886⟩,⟨Z970,(R (R u36 Z1842 36) u44 44),(R Z3207 u122 122),Z4018⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4044,(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z1015 u28 28),(R u37 Z1911 37),Z3319⟩,⟨⟨Z175,(R (R Z4138 u60 60) u112 112),Z175,Z175⟩,Z1201,Z2170,Z3569⟩,⟨Z516,Z1447,(R u114 Z2586 114),Z3767⟩,⟨(R (R u79 Z771 79) u80 80),(R (R Z1628 u28 28) u64 64),(R Z2906 u116 116),Z3924⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4063,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1065 85),(R u37 Z1969 37),Z3352⟩,⟨⟨(R u79 Z331 79),(R Z4167 u127 127),(R u79 Z331 79),(R u79 Z331 79)⟩,Z1226,(R Z2222 u123 123),Z3615⟩,⟨Z547,Z1501,(R u37 (R u21 Z2716 21) 37),Z3827⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 (R u1 Z1678 1) 37),(R (R (R Z3101 u92 92) u122 122) u123 123),Z3984⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4084,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1108 85),Z2009,Z3439⟩,⟨(R u1 Z408 1),(R u121 Z1280 121),Z2330,Z3660⟩,⟨(R (R Z590 u28 28) u44 44),Z1537,Z2794,Z3873⟩,⟨(R u114 Z928 114),(R u115 Z1811 115),Z3178,Z4006⟩⟩,⟨⟨⟨Z139,(R Z4118 u106 106),Z139,Z139⟩,(R u85 Z1166 85),(R (R Z2062 u100 100) u112 112),Z3509⟩,⟨Z473,(R (R Z1340 u92 92) u122 122),Z2388,Z3719⟩,⟨(R u78 Z651 78),Z1562,(R Z2856 u127 127),Z3901⟩,⟨(R u115 Z980 115),(R u37 Z1878 37),Z3227,(R Z4023 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4048,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1036 u92 92),(R u101 Z1935 101),Z3323⟩,⟨⟨Z184,Z4155,Z184,Z184⟩,Z1214,(R (R Z2194 u44 44) u59 59),Z3575⟩,⟨Z528,(R u21 Z1461 21),(R (R u114 (R Z2592 u113 113) 114) u122 122),Z3795⟩,⟨(R (R u79 Z775 79) u80 80),Z1636,(R Z2910 u116 116),(R Z3929 u106 106)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4068 u106 106),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u37 Z1974 37),Z3415⟩,⟨(R u79 Z344 79),Z1232,(R (R (R Z2275 u100 100) u106 106) u112 112),Z3619⟩,⟨Z554,Z1513,(R u101 (R u85 Z2742 85) 101),Z3831⟩,⟨Z883,Z1712,(R u57 Z3106 57),Z3988⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4092,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1112 85),Z2019,Z3470⟩,⟨(R u65 Z437 65),Z1296,Z2341,Z3666⟩,⟨Z606,Z1541,Z2799,Z3878⟩,⟨Z941,(R u36 Z1822 36),(R (R Z3184 u58 58) u64 64),Z4010⟩⟩,⟨⟨⟨(R u36 Z151 36),(R Z4122 u106 106),(R u36 Z151 36),(R u36 Z151 36)⟩,(R u85 Z1170 85),(R u57 Z2074 57),Z3515⟩,⟨(R Z480 u14 14),(R (R Z1363 u28 28) u59 59),(R u79 Z2421 79),Z3737⟩,⟨(R (R u78 Z718 78) u80 80),(R Z1577 u15 15),Z2866,(R Z3907 u106 106)⟩,⟨Z989,(R u101 Z1890 101),(R (R Z3234 u59 59) u64 64),Z4029⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4052,(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R Z1040 u92 92) u116 116),(R u101 Z1939 101),Z3328⟩,⟨⟨Z247,Z4159,Z247,Z247⟩,Z1218,Z2201,Z3591⟩,⟨(R Z538 u15 15),(R u85 Z1482 85),(R (R (R u115 (R Z2642 u113 113) 115) u116 116) u123 123),Z3816⟩,⟨Z796,(R (R Z1655 u80 80) u92 92),(R u57 Z2928 57),Z3935⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4074,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u21 Z1080 21),(R u101 Z1987 101),Z3425⟩,⟨Z389,(R u57 Z1245 57),Z2299,Z3645⟩,⟨Z558,(R Z1524 u14 14),Z2768,Z3837⟩,⟨(R Z908 u50 50),(R (R Z1760 u100 100) u106 106),(R u57 Z3118 57),Z3992⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4097 u60 60),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1131 21),Z2025,Z3488⟩,⟨(R u65 Z447 65),(R (R Z1312 u28 28) u58 58),(R Z2354 u14 14),Z3707⟩,⟨(R (R Z616 u80 80) u92 92),(R u78 Z1545 78),Z2815,Z3882⟩,⟨(R Z962 u51 51),(R u36 Z1831 36),Z3198,Z4014⟩⟩,⟨⟨⟨(R u36 Z157 36),Z4128,(R u36 Z157 36),(R u36 Z157 36)⟩,Z1188,(R u121 Z2106 121),Z3522⟩,⟨(R u78 Z491 78),(R Z1367 u59 59),Z2439,Z3756⟩,⟨(R u78 Z722 78),(R u79 Z1585 79),(R Z2883 u64 64),Z3914⟩,⟨Z996,(R u101 Z1895 101),Z3305,(R Z4033 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4039 u106 106),(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z1011 u28 28),(R u37 Z1907 37),(R (R Z3315 u112 112) u127 127)⟩,⟨⟨Z162,(R Z4135 u112 112),Z162,Z162⟩,Z1197,(R (R Z2140 u44 44) u58 58),Z3564⟩,⟨(R Z509 u106 106),(R (R Z1391 u92 92) u123 123),(R (R Z2460 u44 44) u64 64),Z3762⟩,⟨(R u79 Z766 79),Z1606,Z2894,Z3921⟩⟩,⟨⟨⟨Z35,Z4060,Z35,Z35⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1959 37),Z3339⟩,⟨⟨(R u78 Z290 78),(R Z4164 u127 127),(R u78 Z290 78),(R u78 Z290 78)⟩,Z1223,(R Z2219 u123 123),Z3611⟩,⟨(R u79 Z544 79),(R u85 Z1493 85),(R u36 Z2666 36),Z3824⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 (R u1 Z1666 1) 37),(R (R (R u121 (R Z2945 u113 113) 121) u122 122) u123 123),Z3981⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4081 u106 106),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1105 85),(R u101 Z1998 101),Z3434⟩,⟨(R Z404 u80 80),(R u121 Z1271 121),(R u101 Z2322 101),Z3654⟩,⟨Z576,(R u78 Z1532 78),(R u114 Z2791 114),Z3866⟩,⟨(R u114 Z925 114),(R u115 Z1808 115),(R Z3155 u127 127),(R Z3999 u112 112)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4102 u127 127),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1156 85),Z2047,Z3505⟩,⟨Z462,(R (R Z1337 u92 92) u122 122),Z2383,Z3715⟩,⟨(R u79 (R u78 Z647 78) 79),Z1557,(R u115 Z2839 115),Z3895⟩,⟨(R u115 Z971 115),(R (R u36 Z1843 36) u44 44),(R Z3209 u122 122),Z4019⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4045,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1016,(R u37 Z1913 37),Z3320⟩,⟨⟨Z178,(R Z4139 u112 112),Z178,Z178⟩,Z1202,Z2188,Z3570⟩,⟨Z520,(R u21 Z1449 21),(R (R (R u114 (R Z2588 u113 113) 114) u116 116) u122 122),Z3769⟩,⟨(R (R u79 Z772 79) u80 80),(R (R Z1629 u28 28) u64 64),(R Z2907 u116 116),Z3925⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4064 u127 127),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1066 85),(R u37 Z1970 37),Z3394⟩,⟨(R u79 Z334 79),Z1227,Z2259,Z3616⟩,⟨Z548,Z1504,(R u37 (R u21 Z2719 21) 37),Z3828⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 (R u65 Z1692 65) 101),(R (R (R (R Z3102 u92 92) u116 116) u122 122) u123 123),Z3985⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4085 u112 112),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1109 85),Z2011,Z3447⟩,⟨(R u1 Z417 1),Z1282,Z2332,Z3661⟩,⟨(R (R Z591 u28 28) u44 44),(R u78 Z1538 78),(R u114 Z2796 114),Z3874⟩,⟨(R u114 Z929 114),(R Z1813 u100 100),(R (R Z3179 u58 58) u64 64),Z4007⟩⟩,⟨⟨⟨Z141,(R Z4119 u106 106),Z141,Z141⟩,(R u85 Z1167 85),Z2064,Z3510⟩,⟨Z474,Z1341,Z2390,Z3721⟩,⟨(R u79 Z656 79),Z1566,Z2859,Z3902⟩,⟨(R u115 Z981 115),(R u37 Z1879 37),Z3231,Z4024⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4049 u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,(R (R Z1037 u92 92) u116 116),(R u101 Z1936 101),Z3325⟩,⟨⟨(R Z189 u100 100),(R Z4156 u60 60),(R Z189 u100 100),(R Z189 u100 100)⟩,Z1215,(R (R Z2195 u44 44) u59 59),Z3577⟩,⟨Z532,Z1470,(R (R (R u114 Z2593 114) u116 116) u122 122),Z3799⟩,⟨(R u79 Z776 79),Z1641,(R Z2911 u116 116),Z3930⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4069,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1076,Z1983,Z3417⟩,⟨(R u79 Z346 79),Z1235,Z2276,Z3620⟩,⟨(R u79 Z555 79),Z1515,(R u101 (R u85 Z2746 85) 101),Z3832⟩,⟨Z894,(R u36 Z1723 36),(R u57 Z3111 57),Z3989⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4093,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1128,Z2020,Z3471⟩,⟨(R u65 Z441 65),Z1305,Z2343,Z3668⟩,⟨(R (R Z612 u80 80) u92 92),(R u78 Z1542 78),Z2803,Z3879⟩,⟨Z944,(R u36 Z1825 36),Z3186,(R Z4011 u60 60)⟩⟩,⟨⟨⟨(R u36 Z154 36),(R (R Z4123 u106 106) u127 127),(R u36 Z154 36),(R u36 Z154 36)⟩,(R u85 Z1171 85),(R u57 Z2076 57),Z3517⟩,⟨(R Z484 u14 14),(R (R Z1364 u28 28) u59 59),(R u79 Z2426 79),Z3739⟩,⟨(R (R u78 Z719 78) u80 80),Z1580,(R Z2880 u64 64),Z3908⟩,⟨Z990,(R u101 Z1891 101),(R (R Z3236 u59 59) u64 64),Z4030⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4054 u106 106),(R u65 Z27 65),(R u65 Z27 65)⟩,(R (R Z1041 u92 92) u116 116),(R u101 Z1940 101),Z3331⟩,⟨⟨(R u78 Z284 78),(R Z4160 u127 127),(R u78 Z284 78),(R u78 Z284 78)⟩,Z1219,Z2205,Z3598⟩,⟨(R u79 Z539 79),(R u85 Z1484 85),(R (R u115 (R Z2643 u113 113) 115) u116 116),Z3817⟩,⟨Z797,(R Z1656 u80 80),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3936⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4075,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1081 21),(R u101 Z1988 101),Z3427⟩,⟨(R Z400 u80 80),(R u57 Z1248 57),(R u101 Z2311 101),Z3649⟩,⟨Z565,(R Z1525 u14 14),Z2769,Z3840⟩,⟨Z920,Z1765,Z3129,(R Z3995 u106 106)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4098 u60 60),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1133 21),(R u36 Z2028 36),Z3491⟩,⟨(R u65 Z449 65),(R Z1313 u58 58),(R u78 Z2365 78),Z3708⟩,⟨(R (R Z617 u80 80) u92 92),(R u78 Z1546 78),Z2826,Z3883⟩,⟨Z967,(R u36 Z1834 36),Z3199,(R Z4015 u127 127)⟩⟩,⟨⟨⟨Z158,Z4129,Z158,Z158⟩,Z1189,(R u121 Z2109 121),Z3524⟩,⟨(R u78 Z496 78),Z1378,Z2444,Z3758⟩,⟨(R (R u78 Z723 78) u80 80),(R u79 Z1587 79),(R Z2884 u64 64),(R Z3915 u60 60)⟩,⟨Z1002,(R u101 Z1896 101),Z3308,Z4034⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
