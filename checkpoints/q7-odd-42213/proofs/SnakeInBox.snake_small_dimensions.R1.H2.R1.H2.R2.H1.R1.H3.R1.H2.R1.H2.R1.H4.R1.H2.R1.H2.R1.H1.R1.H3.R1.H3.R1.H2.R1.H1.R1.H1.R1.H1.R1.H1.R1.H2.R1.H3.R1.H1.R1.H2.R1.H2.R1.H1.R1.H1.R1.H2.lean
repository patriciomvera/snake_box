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
private def s2599016 : Store4 := (node (node (node (node (node (lf 57349) (lf 12684992653) (lf 5839151123) (lf 3375425)) (node (lf 9731940485) (lf 1482805) (lf 122060556402896) (lf 3506545)) (node (lf 100615582834835) (lf 12685058221) (lf 1085498367919390896) (lf 11274977320)) (node (lf 1368227) (lf 1477237857080344584) (lf 3416479) (lf 16913465468))) (node (node (lf 4630683653) (lf 12819226791) (lf 1540282755446259734) (lf 3539273)) (node (lf 927837190414786694) (lf 30239992635415) (lf 893035) (lf 3506557)) (node (lf 18143619751945) (lf 12953575607) (lf 2056315) (lf 105565330604086)) (node (lf 1368103) (lf 7315497029) (lf 3473689) (lf 1368103))) (node (node (lf 4764917767) (lf 62125695639569) (lf 14698569883) (lf 3408215)) (node (lf 14161207443) (lf 4228341787) (lf 16175177901) (lf 105563317338136)) (node (lf 1269907) (lf 140750441922748) (lf 141304224768237) (lf 138551351017536)) (node (lf 26940786663461) (lf 5302181903) (lf 3309863) (lf 26940786663461))) (node (node (lf 2751537159) (lf 132504104607913) (lf 69825364418639) (lf 3195235)) (node (lf 12147925139) (lf 68723839311917) (lf 1974385) (lf 1335363)) (node (lf 14966546575) (lf 11953868503918561476612) (lf 17249050865) (lf 2031700)) (node (lf 1433763) (lf 5436448785) (lf 3375413) (lf 1433763)))) (node (node (node (lf 1204357) (lf 1433647) (lf 51132995624981) (lf 3506497)) (node (lf 11610988677) (lf 1387141674136125476) (lf 140752254075088) (lf 3424627)) (node (lf 100615582834823) (lf 9298023808194401697964) (lf 1007667) (lf 138549740404776)) (node (lf 29139809902597) (lf 12175328519692063703106) (lf 3383707) (lf 29139809902597))) (node (node (lf 11074084997) (lf 16040583343) (lf 999917878962077846) (lf 3260747)) (node (lf 82209907429036952849072136) (lf 1396146124410372118) (lf 1941739) (lf 3408255)) (node (lf 1261025489527668744) (lf 864796144299327662) (lf 8523833435) (lf 117659958689846)) (node (lf 10846892702916925472774) (lf 14027432077) (lf 3293467) (lf 10846892702916925472774))) (node (node (lf 11208302727) (lf 97318524493969) (lf 68725718556749) (lf 3539287)) (node (lf 1220629) (lf 16845873339) (lf 16980484269) (lf 131951596797976)) (node (lf 12684845205) (lf 1597507) (lf 1153060609606779068) (lf 1925187)) (node (lf 10920940892388331913224) (lf 14027448519) (lf 3457321) (lf 10920940892388331913224))) (node (node (lf 22541666230281) (lf 1466419) (lf 1827035) (lf 3178861)) (node (lf 12147925125) (lf 106115557187765) (lf 62129856716849) (lf 1925155)) (node (lf 122058542629014) (lf 5839118407) (lf 17249018049) (lf 131955757547606)) (node (lf 4094042157) (lf 14027448465) (lf 3506485) (lf 4094042157)))) (node (node (node (lf 1597575) (lf 4228243495) (lf 1531274456545771540) (lf 3227973)) (node (lf 1171471) (lf 103366241173668) (lf 1605796) (lf 3449251)) (node (lf 118209782145171) (lf 69823350956087) (lf 2056371) (lf 12080144436)) (node (lf 11611218085) (lf 1695939) (lf 3358995) (lf 11611218085))) (node (node (lf 13221601413) (lf 62125695688745) (lf 16711884953) (lf 3178833)) (node (lf 936845489248256140) (lf 100617327796375) (lf 68727060930637) (lf 3539327)) (node (lf 84122707067016) (lf 35738221944865) (lf 16846119099) (lf 12214845494)) (node (lf 100616656707719) (lf 14832738445) (lf 3277089) (lf 100616656707719))) (node (node (lf 13355835527) (lf 132503030849681) (lf 1810651) (lf 3244381)) (node (lf 29138736029701) (lf 16845856923) (lf 69826572574799) (lf 11274616867)) (node (lf 120958896783508) (lf 811075) (lf 69826438225983) (lf 2031811)) (node (lf 92919873962120) (lf 13893165199) (lf 3195179) (lf 92919873962120))) (node (node (lf 79790579942186610048679940) (lf 3959873587) (lf 14967070935) (lf 3211631)) (node (lf 47830433718291) (lf 139100906021045) (lf 13577312605488510992432) (lf 2031651)) (node (lf 158331889188880) (lf 13893165191) (lf 3187075) (lf 2031723)) (node (lf 7315365933) (lf 132505178579089) (lf 3424567) (lf 7315365933)))) (node (node (node (lf 1089541) (lf 11879702695) (lf 52232641372183) (lf 3408201)) (node (lf 13892722831) (lf 103366241058964) (lf 1949862) (lf 3391869)) (node (lf 118209782145159) (lf 11732417495893935570990) (lf 2097401) (lf 131953475846196)) (node (lf 12148121765) (lf 5436448837) (lf 3211543) (lf 12148121765))) (node (node (lf 1105927) (lf 62125695672361) (lf 6376087635) (lf 3473749)) (node (lf 1812127763) (lf 104465886920854) (lf 13429734148749316948012) (lf 9664708624)) (node (lf 118757524668552) (lf 1441187618913386528) (lf 1711436586065690716) (lf 117660629778496)) (node (lf 11745419399) (lf 5436465223) (lf 3227941) (lf 11745419399))) (node (node (lf 7305658333200028598407) (lf 106114751766673) (lf 2072797) (lf 3211615)) (node (lf 10182836929063844724740) (lf 68723839311931) (lf 16175194287) (lf 12215148598)) (node (lf 10403111055) (lf 1613893) (lf 1720444884026638398) (lf 1597566)) (node (lf 876591) (lf 8781650092566125265038) (lf 3326251) (lf 876591))) (node (node (lf 84122371432581) (lf 12148170899) (lf 17248805081) (lf 3408241)) (node (lf 47832446984211) (lf 139101174472885) (lf 132507192107185) (lf 1032227)) (node (lf 319523) (lf 4765294601) (lf 3260675) (lf 1925246)) (node (lf 15906250925) (lf 5839167571) (lf 3391803) (lf 15906250925))))) (node (node (node (node (lf 155655) (lf 15906349229) (lf 14698602707) (lf 3408193)) (node (lf 95117487743109) (lf 33538661834789) (lf 140752388325592) (lf 3539313)) (node (lf 10268893319) (lf 139100905971885) (lf 9445818464107209818288) (lf 117659019165736)) (node (lf 1466531) (lf 1477237857751449608) (lf 3449251) (lf 2031742))) (node (node (lf 4630814725) (lf 11745419407) (lf 119311441649815) (lf 3162443)) (node (lf 1187857) (lf 34638307581975) (lf 909419) (lf 3539325)) (node (lf 1261025489527685140) (lf 12953575599) (lf 8523849851) (lf 12214362166)) (node (lf 30239724216359) (lf 7315628109) (lf 3490073) (lf 30239724216359))) (node (node (lf 4765048839) (lf 62126769446929) (lf 9224371956933029675162) (lf 3424599)) (node (lf 12013756563) (lf 94905178124558541550665754) (lf 139104396091597) (lf 10201096216)) (node (lf 1532059) (lf 1153027620231151792) (lf 139105067180221) (lf 12885934144)) (node (lf 10920688686960707141640) (lf 7449862223) (lf 3375401) (lf 10920688686960707141640))) (node (node (lf 22541666164741) (lf 132503030800529) (lf 1576312102422495310) (lf 3228003)) (node (lf 10268876933) (lf 68723570810925) (lf 62129856946257) (lf 1597603)) (node (lf 14966841499) (lf 13758931077) (lf 141304224686273) (lf 16912449620)) (node (lf 1053944579064430754) (lf 7583965201) (lf 3391797) (lf 1053944579064430754)))) (node (node (node (lf 1597573) (lf 3288719399) (lf 46734814781461) (lf 3522881)) (node (lf 13758472325) (lf 1387141674136125460) (lf 1594332548849745954) (lf 3506547)) (node (lf 118207768879239) (lf 1564735) (lf 679987) (lf 11275321384)) (node (lf 10773096719422698307588) (lf 1695949) (lf 3178761) (lf 10773096719422698307588))) (node (node (lf 13221568645) (lf 16040452239) (lf 999917328870719638) (lf 3293515)) (node (lf 114908697043081) (lf 1396149973036613654) (lf 1958123) (lf 3441023)) (node (lf 119307280507029) (lf 1581121) (lf 8523833403) (lf 131953610063926)) (node (lf 100617059377319) (lf 14832738501) (lf 3326235) (lf 100617059377319))) (node (node (lf 13355786375) (lf 132503030849705) (lf 1567303803656110156) (lf 3359067)) (node (lf 29138736029715) (lf 12819325083) (lf 15906480301) (lf 16644243480)) (node (lf 14832607381) (lf 565315) (lf 1139548160517701820) (lf 16107044931)) (node (lf 97318121824393) (lf 14966989007) (lf 3506473) (lf 97318121824393))) (node (node (lf 1677860873) (lf 3691421747) (lf 14967038159) (lf 3244397)) (node (lf 810731505810817156) (lf 12953559227) (lf 62129722695729) (lf 1925283)) (node (lf 122058542629006) (lf 5839052807) (lf 17248952513) (lf 16644751446)) (node (lf 7315267629) (lf 132505178595473) (lf 3522869) (lf 7315267629)))) (node (node (node (lf 1335443) (lf 7449468967) (lf 1531270608053633044) (lf 3211591)) (node (lf 1216014781417381894) (lf 103366241173652) (lf 15839297700) (lf 3187075)) (node (lf 12282159239) (lf 69823350956079) (lf 1728691) (lf 12080283700)) (node (lf 99517145063557) (lf 1794255) (lf 3178773) (lf 99517145063557))) (node (node (lf 11074183301) (lf 62126769446959) (lf 136354006220952) (lf 3375445)) (node (lf 936845489248256136) (lf 104465887019174) (lf 68727060930605) (lf 98965710602256)) (node (lf 972861642219094152) (lf 1441187619047702576) (lf 1135045110511911098) (lf 12885450816)) (node (lf 12282306727) (lf 15906480269) (lf 3293473) (lf 12282306727))) (node (node (lf 11208417415) (lf 106114751766697) (lf 16980353243) (lf 3277149)) (node (lf 46730922074117) (lf 9224227824150620029082) (lf 69826572574767) (lf 12080021539)) (node (lf 120958896783500) (lf 1614019) (lf 1720444884832075870) (lf 16912449603)) (node (lf 96768366002312) (lf 16040845519) (lf 3244331) (lf 96768366002312))) (node (node (lf 84122371432583) (lf 3691405331) (lf 14967038159) (lf 3285391)) (node (lf 30238247673863) (lf 16980091067) (lf 13577312605488242360368) (lf 2031779)) (node (lf 158333969637392) (lf 14430036103) (lf 3195139) (lf 2031851)) (node (lf 11879686309) (lf 16174948497) (lf 3473719) (lf 11879686309)))) (node (node (node (lf 1409359877) (lf 12819243183) (lf 1540282755446358086) (lf 3424585)) (node (lf 11745222791) (lf 1499191) (lf 1622182) (lf 3416479)) (node (lf 7896026202252887867526) (lf 106115691405495) (lf 17181909208) (lf 16644472884)) (node (lf 11611185285) (lf 6241787981) (lf 3375385) (lf 11611185285))) (node (node (lf 2617319431) (lf 62126769446957) (lf 6376087579) (lf 3490133)) (node (lf 82814444134824463330082835) (lf 855784546461073558) (lf 13429788191944845393964) (lf 10200834072)) (node (lf 155035032051730) (lf 141300197744817) (lf 1711436586065690684) (lf 12885778496)) (node (lf 12282290311) (lf 6376005711) (lf 3309861) (lf 12282290311))) (node (node (lf 1122313) (lf 132504104607917) (lf 16980353229) (lf 3318163)) (node (lf 10182981059645083369476) (lf 68723570860085) (lf 132507191861423) (lf 12885426211)) (node (lf 12819062935) (lf 5704884293) (lf 141304224751857) (lf 14362001492)) (node (lf 10994736881380318609442) (lf 1712209) (lf 3457327) (lf 10994736881380318609442))) (node (node (lf 92918464454789) (lf 12550856883) (lf 17248805073) (lf 3441009)) (node (lf 47832446984199) (lf 12953559213) (lf 141303419363505) (lf 1335422)) (node (lf 417827) (lf 7047012361) (lf 3293443) (lf 16644964464)) (node (lf 12684992677) (lf 6107603027) (lf 3178813) (lf 12684992677))))) (node (node (node (node (lf 9518817198302440767492) (lf 15906218125) (lf 14430134419) (lf 3440961)) (node (lf 11611021453) (lf 33538661834773) (lf 140752388325584) (lf 3359091)) (node (lf 12282175639) (lf 16980091061) (lf 1153054011597390000) (lf 11275165736)) (node (lf 1351717) (lf 1477237857751433224) (lf 3514795) (lf 16912466044))) (node (node (lf 9463472261) (lf 16040452263) (lf 999917878962176198) (lf 3195211)) (node (lf 18143082831881) (lf 1396149973036711974) (lf 876643) (lf 3359103)) (node (lf 1261021641035644936) (lf 12819325111) (lf 8389615707) (lf 13087719478)) (node (lf 25841275035655) (lf 14027432133) (lf 3522841) (lf 25841275035655))) (node (node (lf 9597689991) (lf 91882494582086001678942224) (lf 1810525) (lf 3473751)) (node (lf 14161240211) (lf 12819341499) (lf 139104396091565) (lf 10201235480)) (node (lf 1794203) (lf 140750441922736) (lf 1153060609606910172) (lf 688195)) (node (lf 10920940888539839889416) (lf 7449731087) (lf 3408169) (lf 10920940888539839889416))) (node (node (lf 1677795333) (lf 132504104607889) (lf 1576329145188302926) (lf 3309923)) (node (lf 12147957909) (lf 11658630518499585720364) (lf 62129856946225) (lf 688163)) (node (lf 104463940632718) (lf 112163408068740) (lf 17249050817) (lf 1032276)) (node (lf 1417261) (lf 12396716465226540220432) (lf 3424565) (lf 1417261)))) (node (node (node (lf 1204359) (lf 4228259887) (lf 51132995510293) (lf 3547567)) (node (lf 13758734477) (lf 1387137825643986964) (lf 1933508) (lf 3539315)) (node (lf 12282159251) (lf 35738356244535) (lf 1666398938913718322) (lf 100067638165556)) (node (lf 10773132750418740527108) (lf 1794253) (lf 3244303) (lf 10773132750418740527108))) (node (node (lf 10000375941) (lf 1450033) (lf 16711885015) (lf 3342667)) (node (lf 792713258540826760) (lf 11437260579116744491030) (lf 2056427) (lf 3473791)) (node (lf 119307280507017) (lf 35738356260897) (lf 16980599003) (lf 16644489270)) (node (lf 96218610196615) (lf 15906480325) (lf 3211553) (lf 96218610196615))) (node (node (lf 10134610055) (lf 106114751783057) (lf 1567320846287716428) (lf 3440987)) (node (lf 46730922074131) (lf 16845889723) (lf 9298240007368015970476) (lf 138548666662936)) (node (lf 103364428988556) (lf 581699) (lf 1153060608667254972) (lf 16107724912)) (node (lf 792726454291169416) (lf 14966972615) (lf 3522857) (lf 792726454291169416))) (node (node (lf 2751602697) (lf 3959857203) (lf 1827031) (lf 3309933)) (node (lf 1237015) (lf 139101174472891) (lf 62129722499121) (lf 16107044899)) (node (lf 122058542596238) (lf 12027664488512300269574) (lf 1157563659344281792) (lf 138552827412566)) (node (lf 4094009381) (lf 16174948557) (lf 3359031) (lf 4094009381)))) (node (node (node (lf 1597587) (lf 7449600047) (lf 1531274456545656852) (lf 3342663)) (node (lf 9731956871) (lf 99517749035156) (lf 15839297700) (lf 3219847)) (node (lf 14429642887) (lf 69823216705591) (lf 16778936498) (lf 117659824472116)) (node (lf 12148088997) (lf 1053962173398220994) (lf 3227925) (lf 12148088997))) (node (node (lf 13221666949) (lf 62125695688721) (lf 1794139) (lf 3391829)) (node (lf 936845489248239752) (lf 104465887019158) (lf 62129722466349) (lf 16644177936)) (node (lf 118757524684948) (lf 1441187619047702560) (lf 2072701) (lf 13087801408)) (node (lf 11342766215) (lf 8707854109071898083468) (lf 3326241) (lf 11342766215))) (node (node (lf 13355901063) (lf 97318390276241) (lf 16980353229) (lf 3293533)) (node (lf 46732801155093) (lf 1548349) (lf 13503521126143666798638) (lf 12080930868)) (node (lf 990895282450497676) (lf 1630403) (lf 1720444884832075838) (lf 16913031292)) (node (lf 96768365985928) (lf 14966972559) (lf 3260715) (lf 96768365985928))) (node (node (lf 92918464454791) (lf 12282405043) (lf 14967087321) (lf 3342703)) (node (lf 47830433718279) (lf 106115557138605) (lf 13577312604388730732592) (lf 16912449571)) (node (lf 1335331) (lf 963883583311200390) (lf 3227907) (lf 16912449643)) (node (lf 12685025453) (lf 1080978823360118928) (lf 3506487) (lf 12685025453)))) (node (node (node (lf 2483101701) (lf 11879702671) (lf 1540282755446358038) (lf 3457353)) (node (lf 13892706439) (lf 34638307680295) (lf 15973531814) (lf 3441021)) (node (lf 1253401) (lf 12953575611) (lf 2040024) (lf 138550545711156)) (node (lf 12148056197) (lf 7315529805) (lf 3408153) (lf 12148056197))) (node (node (lf 4764803079) (lf 35737416572945) (lf 104576584825608357357961242) (lf 3539285)) (node (lf 10134659219) (lf 4228358203) (lf 16980517101) (lf 98966247473176)) (node (lf 155037179535378) (lf 141300197728433) (lf 1711436586065559612) (lf 131954281152576)) (node (lf 6715398561535624495238) (lf 6375989319) (lf 3211559) (lf 6715398561535624495238))) (node (node (lf 22541666164743) (lf 132503030833297) (lf 1826911) (lf 3342687)) (node (lf 10268876947) (lf 35738221977645) (lf 16040714415) (lf 12886237248)) (node (lf 14966546583) (lf 5167947781) (lf 17249050873) (lf 876628)) (node (lf 1433773) (lf 7583965263) (lf 3211569) (lf 1433773))) (node (node (lf 92919001325701) (lf 12282388627) (lf 17248788697) (lf 3457393)) (node (lf 10256632912558071889926) (lf 139101174472877) (lf 141303419347121) (lf 98967321215016)) (node (lf 811043) (lf 1477237857751449668) (lf 3326211) (lf 138554572243056)) (node (lf 11611185293) (lf 5704933395) (lf 3211583) (lf 11611185293))))) (node (node (node (node (lf 1106053) (lf 8707709976289488437388) (lf 981902380672499858) (lf 3473729)) (node (lf 13758505101) (lf 33538661720085) (lf 140752388292816) (lf 3391859)) (node (lf 14429659287) (lf 16980091053) (lf 1007699) (lf 16644374568)) (node (lf 29140078370853) (lf 745551) (lf 3547567) (lf 29140078370853))) (node (node (lf 10000343173) (lf 12819226767) (lf 999917878962176150) (lf 3244363)) (node (lf 26940249612297) (lf 1396149973036711958) (lf 1007723) (lf 3383707)) (node (lf 1261025489527685128) (lf 12819292335) (lf 8389615675) (lf 12214501430)) (node (lf 30239321546759) (lf 15906513101) (lf 3195163) (lf 30239321546759))) (node (node (lf 10134560903) (lf 106114751783081) (lf 68725718605909) (lf 3490135)) (node (lf 7748434236364146507923) (lf 12685107355) (lf 16980484301) (lf 117657945423896)) (node (lf 10403094669) (lf 140750441906352) (lf 1153060609606910140) (lf 14362001475)) (node (lf 10920940892388331929608) (lf 100949364644900102929432590) (lf 3424553) (lf 10920940892388331929608))) (node (node (lf 2751537157) (lf 8855301943827497320592) (lf 14967070935) (lf 3342691)) (node (lf 99516071190661) (lf 11658900736126696767532) (lf 62129856913489) (lf 14362001443)) (node (lf 122056126677134) (lf 1630279) (lf 17249018097) (lf 14362173526)) (node (lf 3288703013) (lf 16174948559) (lf 3473717) (lf 3288703013)))) (node (node (node (lf 1335431) (lf 7449485359) (lf 1531274456545771588) (lf 3178821)) (node (lf 918828891648401540) (lf 1387141674136010772) (lf 1933476) (lf 3252619)) (node (lf 14429642899) (lf 69823350956091) (lf 2056403) (lf 105565196386356)) (node (lf 99517413531813) (lf 1925325) (lf 3457297) (lf 99517413531813))) (node (node (lf 11074117765) (lf 35737416622121) (lf 14564384921) (lf 3359055)) (node (lf 936828446616682632) (lf 105015642841255) (lf 1941613) (lf 3506559)) (node (lf 119307280490633) (lf 35738356162593) (lf 16980598971) (lf 138550679928886)) (node (lf 11745435815) (lf 13758931085) (lf 3244321) (lf 11745435815))) (node (node (lf 11208351879) (lf 132504104607919) (lf 16980353243) (lf 3178845)) (node (lf 46732801122323) (lf 12550824091) (lf 1957999) (lf 10201579544)) (node (lf 120956615032972) (lf 680003) (lf 69827243663455) (lf 2031683)) (node (lf 96768366002340) (lf 16040714439) (lf 3162411) (lf 96768366002340))) (node (node (lf 2751668233) (lf 3557187603) (lf 1827023) (lf 3342701)) (node (lf 30238247673875) (lf 12685107381) (lf 13577312605488510992464) (lf 16107462768)) (node (lf 35736342700049) (lf 14430101703) (lf 3162371) (lf 14362329174)) (node (lf 7315234853) (lf 14027432081) (lf 3408183) (lf 7315234853)))) (node (node (node (lf 873787397950718084) (lf 91277957943850287122137102) (lf 1761367) (lf 3375433)) (node (lf 11745239183) (lf 846776247694688404) (lf 1949894) (lf 3375485)) (node (lf 14429905047) (lf 69823216672815) (lf 17181909208) (lf 12080472116)) (node (lf 11342749829) (lf 1679437) (lf 3277077) (lf 11342749829))) (node (node (lf 13221798021) (lf 35737416605737) (lf 6376104027) (lf 3424597)) (node (lf 1543675923) (lf 100617260679318) (lf 68726792233005) (lf 138548129792016)) (node (lf 118757524684936) (lf 1441187619047604256) (lf 68726792364093) (lf 12885590080)) (node (lf 12282355879) (lf 1695823) (lf 3178789) (lf 12282355879))) (node (node (lf 13356032135) (lf 132503030833321) (lf 1810637) (lf 3342685)) (node (lf 46732801122309) (lf 35738222026805) (lf 16175194319) (lf 12214255651)) (node (lf 120958896734348) (lf 1728707) (lf 1720444884831944766) (lf 1032259)) (node (lf 385069) (lf 16040714383) (lf 3309867) (lf 385069))) (node (node (lf 92919001325703) (lf 12550840499) (lf 14967054545) (lf 3375473)) (node (lf 47832447000599) (lf 12953559221) (lf 141303419363565) (lf 16912769148)) (node (lf 303139) (lf 7047012421) (lf 3252619) (lf 1032299)) (node (lf 11879686285) (lf 1728595) (lf 3522871) (lf 11879686285)))) (node (node (node (lf 2483200005) (lf 16040468655) (lf 1540278906820018198) (lf 3490121)) (node (lf 13892968591) (lf 34638307680279) (lf 7584161833) (lf 3473789)) (node (lf 18143619768341) (lf 106115691372719) (lf 17181909208) (lf 12080627764)) (node (lf 6641602578041397330052) (lf 6241755205) (lf 3424537) (lf 6641602578041397330052))) (node (node (lf 2617434119) (lf 62126769446953) (lf 14832853203) (lf 3359063)) (node (lf 14161191059) (lf 8254890043) (lf 16175177933) (lf 100065759117336)) (node (lf 155037179789339) (lf 106115624304816) (lf 1711436585126035516) (lf 16644571200)) (node (lf 1384489) (lf 7449731143) (lf 3227943) (lf 1384489))) (node (node (lf 1677795335) (lf 106114751733905) (lf 69825364451415) (lf 3514795)) (node (lf 99516071190675) (lf 68723839311925) (lf 1080995317913600174) (lf 1597475)) (node (lf 12819062927) (lf 5704818693) (lf 141304224751809) (lf 16107044948)) (node (lf 1532077) (lf 7583965261) (lf 3326257) (lf 1532077))) (node (node (lf 756688309476966532) (lf 6863008549520194945170) (lf 17248755921) (lf 3482023)) (node (lf 10268893331) (lf 16980123837) (lf 1153054011731837136) (lf 11274838056)) (node (lf 1351843) (lf 1477224662940811272) (lf 3350935) (lf 16107159664)) (node (lf 15906218149) (lf 6107619411) (lf 3350935) (lf 15906218149))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xa623c3c2750569 0x155a0c9c0e90326 0xfe420e47898a46 0x14e4283840e8f17) (w 0x1e3e28385568f1b 0x166c2c4863f0841 0x3541454791824e 0x18fa3cac26b0f27)) (q (w 0x1e6630b87978d4e 0x166c3cdc6a70bd9 0x9ac09182a70f3b 0x1e8634d86988f3f) (w 0x5561d783ab02a9 0x76c18b81a30549 0x15dc2db85d30316 0x142b785750ae2))) (q (q (w 0x1e9611580a08f47 0x15123d3c0f70245 0x1e5c2cd47a9897a 0x155c28482a68f57) (w 0x160c2c286ab0bea 0xe523d6c6430c8e 0x10723d7c46f08d2 0x9ac15347b18a16)) (q (w 0x1ed61fc84108f67 0x5323dbc6a70d49 0x19e23dcc14101c2 0x15a43a047bb8f42) (w 0xc8c0f147418aba 0x6540e8431d863a 0x18fc35386328f7b 0x1f0634d86028f7f)))) (q (q (q (w 0x104a3e1c6950c49 0x1a1428647c58f7e 0x1a442f245898b12 0x1f1e3cd85e08d0b) (w 0x178a3e4c69b0c69 0x1a4431b47cb8f82 0x106c28385528f9b 0x1f460ca84908f9f)) (q (w 0x18023e9c3110aad 0x1a542d347d58d4e 0x3f62cc80fc8b4f 0x78a2ccc79b0c01) (w 0x9841a347d784a6 0x1f6e135828c8fb3 0x15323eec6a70ced 0x196c31547df897a))) (q (q (w 0x1f860ed83890bae 0x1f3a3f1c2790525 0xa621e0c3c1078a 0xbe42a443c5831e) (w 0x76c2bf85d88f9f 0x1f960d882b88bb3 0x78a3f3c3050a91 0xc2c19b47e98a5e)) (q (w 0x1fb60f981e28fd7 0x5a3f7c69b0bc5 0x15323a8c6f30ea2 0x17a23f8c45b0986) (w 0xa343f9c63b0cbe 0x9ac3fbc4130feb 0x1fee18282928ff3 0x1a923fec1ab0571))))) (q (q (q (q (w 0x197c31d47d58faa 0x20063f984128fff 0x200e0bf818103a1 0xada402c46d0851) (w 0x142c20948078a26 0x175e2eb81da9013 0x1554352c7dd0d49 0x202e22c87e68fbb)) (q (w 0x131626282570a09 0x1fea3c7c78f0839 0x1a1434e47fb84ea 0x123a406c53d0d0b) (w 0x1e6c34b480f895e 0x148c188853d054a 0x204e1d3848c9023 0x1a6240ac3110549))) (q (q (w 0x205e19a87c18f82 0x20662f1869b0b89 0x181240dc0e30271 0x133240ec5c70d22) (w 0x14c428a481f875a 0x208e2c386a29043 0x13541c487c30ce1 0x209e0c2848e904b)) (q (w 0x1aac321c6910c85 0x20ae348861a9053 0x208e2fb88230a75 0x17c635586910be1) (w 0x20be2ab882d854a 0x1332418c68f0ae9 0x20ce246849103fe 0x13340fc81ff03a9)))) (q (q (q (w 0x20de18181e2906b 0x19ec2e3c6910b8d 0x20de17888369073 0xe2400288310c4d) (w 0x20ee34b853a9063 0xa5241ec26b0511 0x1a6c30c483f84ea 0x114c22146358c6a)) (q (w 0x131c2474443828a 0x210e13582a49083 0xbce179830703c5 0x5b40b382cb0651) (w 0x15f62bf857c8597 0x12440fc84fd103d 0x13f60ca848f03aa 0x78a2bfc80f0a71))) (q (q (w 0xa54149832503f6 0x145240fc2750f0e 0x197c323484584f6 0x106c423c5f50c8f) (w 0x1f8e07087e29093 0x78a425c193002e 0x3a43fd484d84f6 0x21461888842909f)) (q (w 0x14f2429c3590921 0xc6c1a048558a46 0x21661aa837490af 0x18dc2c1869d0a71) (w 0xb541a1485b8822 0x217e1fc841a90bb 0x1ed240bc8170a79 0x1f0429d486181aa)))))) (q (q (q (q (q (w 0x218e16f83390f83 0x1882432c8470551 0x12cc29d48678b0e 0x21ae32f861e90d3) (w 0x161c2d2486d8b96 0xd1417d831c8b4b 0x1f3434e486f868e 0xd6429c841510e3)) (q (w 0x21ce2478491095e 0x18ec29e85070821 0x17a42c185850d3a 0x15d400245078bca) (w 0x61443945758aee 0xa2c14785090aef 0x179616f85858a0e 0x142c2c186370821))) (q (q (w 0x141c29e828b0d3a 0x18de0c284948b07 0xd643c6463b895e 0x21de0a1816890eb) (w 0x160a410c4031041 0x19d22c1c0d505be 0xe8429c48798bb2 0x15c433484b890f7)) (q (w 0xad243ec3890c46 0x21fe0c081b7109a 0x1732440c2750521 0x22160e388838b0e) (w 0x78a2fbc5870bed 0x50c0a94887835e 0x1f6e06a87da9113 0x22022c3c5870bd5)))) (q (q (q (w 0x141c14545eb8332 0x160c16f80d50a12 0x160e2e981da8a0f 0x174e284850b10b5) (w 0x78a313c6270711 0xbbc0f1488b85d2 0x19fc33e488d8602 0x1f9c28882968cfb)) (q (w 0x178c34d859c911f 0x224e01982929123 0xa4a44ac02900fd 0x354146489783f6) (w 0x156e2ad85189133 0x18722afc55f0a31 0x30c13f461d8cfe 0x9fe31a84128187))) (q (q (w 0xcda44dc4c90a95 0x1324247489d8c0a 0x22862848556913f 0x12451c7c90b39) (w 0x17822b7c5710ade 0x19fc2e445718f2e 0x107a452c5a10b93 0xfe407b87a70f56)) (q (w 0x229e432841e8f4f 0x48a454c0f704d6 0x2262455c4111146 0x49a456c17702f6) (w 0x17f418c48af81e6 0x22ce0a283949163 0x18142cfc6910b3d 0x22de2848552916b))))) (q (q (q (q (w 0x85426a830f10f1 0xa3243cc5530aae 0x142c20f48b99122 0x148c18888169177) (w 0x6bc446884a902f 0x15c42c484b8302 0x22fe04280b0917b 0x1a6414585090a79)) (q (w 0x2c22c0c5810bc6 0x1bc09445e384ba 0x23060a080c68d33 0x17b4461c6a70b85) (w 0xb4416785148bdb 0x12cc171853a85a3 0xe243e18658918b 0xb1e16383088f87))) (q (q (w 0x59a184c2230141 0x8f419c48c78282 0x211e423841e9193 0xa5217ac2f51115) (w 0xfe4454488b833a 0x232e3e3828a9153 0x166619b85990555 0x10b43b788a90ec9)) (q (w 0xd641c588329153 0xd9c216838106ea 0xf44459437586aa 0xd543d7816d02d2) (w 0x187c1ba851c8f5f 0x127c0e385cb0cbe 0x8fc3bc805700de 0x6843bf87430e16)))) (q (q (q (w 0x14642ae85690ace 0x1cc4454851c8c3f 0xd9c0d0861f0366 0x12441d6848e8c3f) (w 0x22ce218851c9153 0xe0230fc61f0d9e 0x219c1ba486d90da 0x1bc24f81c70b9a)) (q (w 0xdd63bf8779047e 0x14741ba884b0e15 0x187c38f88b30d9e 0x1de402b83550342) (w 0x15a43a185670aba 0x229409443758a32 0x1736037849f038e 0x187e24f806f038d))) (q (q (w 0x212e17a85eb03c5 0xa42433c42d0a35 0x7e42a3851103e6 0x233e1f18382919b) (w 0x13ca468c0970165 0x234e2a986a58d4a 0xe1246ac5670a31 0x15a443346358c6a)) (q (w 0x9d4449888090cf 0x100c23384249127 0x18fe461863e88cf 0x1efe3c587bf0821) (w 0x230e17582fb03c5 0xacc18d831f1095 0x15402b82b69097 0x23661e784de91af))))))) (q (q (q (q (q (q (w 0x19ea46dc1fd02ad 0x1f7427948dd8d22 0x237e33b84f28fbb 0xd141a3831f1185) (w 0x78c461885691c3 0x215e470825b049e 0xc72469c52311a5 0x23861a0834704b6)) (q (w 0x133c471c3670939 0x4dc013813491cb 0x147e2b3851e91cf 0x186a474c0e50531) (w 0xe1427a861b91ba 0xc7246ec06d07c6 0x23ae1a0834704b2 0x126a476c5690a31))) (q (q (w 0xaca477c1a106ce 0x50c16948f1836e 0x23ce0a1815085a7 0x1fb247ac4bd0a8d) (w 0x12c24d47ed8436 0xa6413b87ec91ef 0x13d247cc3470526 0xe1247dc5390f76)) (q (w 0x15f400248fd87c6 0x23ee29188fa8afb 0xe1247fc1f90925 0xc2c1a0490180da) (w 0x6ec15b490385aa 0x241e04b816c920b 0x9d43c38221056d 0x242e29781e31213)))) (q (q (q (w 0xa52486c61b0705 0x9fc1c04897912e 0x243e164851484ff 0x5b2305c60d0c15) (w 0x88e19382b90446 0x2d2306c2190571 0xbc0ab491187e6 0x207e484881e9227)) (q (w 0xd1248ac09907b1 0x14c1594917863a 0xbf417681e29233 0xc7c30683449237) (w 0x1efe1fc87be923b 0x233a48fc4cf0939 0xc8415c492180da 0x249629185549247))) (q (q (w 0x23e428884a90a8d 0x23e617c83410526 0xc223d2c3d70f49 0x12b42994309809e) (w 0x101e1ab8406895b 0x6f21b2c35306c9 0x12ac26f41bd8302 0x133625484cc89bf)) (q (w 0x30a0cfc17f033d 0x5fc3f640c3859e 0x14ce25588d8859f 0x12e225dc4a10975) (w 0x5e40d444b98942 0xd861a583608353 0x13521b6c34d06d9 0x129424544d58946))))) (q (q (q (q (w 0x62e0bb818a8917 0x23320c6c1770319 0x12a441a47ed8606 0xf0623083c0906b) (w 0x1e8a466c24111b9 0x15ec002417782ee 0x15ce2b980048af7 0x2ea002c5790009)) (q (w 0x173c0ed40bb8b22 0x16462e881da8af3 0x85a0edc5d503b5 0x17e416142178bb6) (w 0x173e31183888587 0xe222e8c6250711 0x18ac1c445d58c52 0xe2631683888bb7))) (q (q (w 0x10f21e3c62f078d 0x193421e45f98c96 0x188e331848a887b 0x122a312c6670915) (w 0x199424546298cc2 0x18ae343850c8917 0x1432316c6890a19 0x1a2c286462f8d1a)) (q (w 0x2ee35380ba8a1b 0x17e21e3c6a7078d 0x1a6c16145f98d4e 0x18ae34d862a8587) (w 0x85a2c7c67f0b1d 0x1a4431642178cfe 0x168e32f85a28c5b 0x173a2bcc6930af1)))) (q (q (q (w 0x1a542b945cf8d26 0x164634a85908ae7 0x18a22e8c6950ba1 0x1a3c2ca46298d2a) (w 0x16e634785b88b2b 0x18422dfc68f0b7d 0x1a3c31146118d1e 0x1633980048c47)) (q (w 0x17520edc67303b5 0x196c2d445d58ce6 0x16ce32d85b28b53 0x15ea325c65b0ca9) (w 0x196c2ed457b8cb6 0x16ae2ff85aa8bb7 0x177a2dac5ff0b69 0xe4400b45df8bfe))) (q (q (w 0xd5e1ab80168723 0x5a1a9c353002d 0xd2400b45ff8dbe 0xd561aa80168693) (w 0x5a326c735002d 0x1d6400b46558eaa 0x197e3a680168cb7 0xe5200bc725002d)) (q (w 0x1b8c1ca4015802a 0x2e00583948cc3 0x1982008c0110729 0x60c06143958dd6) (w 0x17fe0ba85fe8187 0x18921a4c6e10691 0x5f4245462582fa 0x18a60be86288917)))))) (q (q (q (q (q (w 0x1932311c17d0c45 0x1bdc32a464d8dba 0x196e37d865a8cab 0x5a32fc6ef0cbd) (w 0x21fc15c40178db2 0x198e24f88cc8cc3 0x2c00880150ea1 0x4043a846658ee6)) (q (w 0x6cc24d41018212 0x19ce2fb82a68ccf 0xdac2ba467f8d62 0x108620e84210802) (w 0x13d2343c7ad0f15 0xc7c1a246899072 0x1a3613482a68d17 0x20c2347c0330521))) (q (q (w 0xa2a348c3fd07f6 0x1a4e3f787c91012 0x15342a481f90fd1 0x96412681e28d2b) (w 0x1a9e07785748d37 0x110a05cc0b90279 0x110e29684710806 0x9e4202810f018d)) (q (w 0x1ad236cc0e10282 0x1b7e37987730d36 0x19b62ed866d0975 0x3bc370c273054d) (w 0x1bae26784f28dc7 0xaa2002c0050b2d 0x4432d4725834e 0x2b239ac7790016)))) (q (q (q (w 0x1d5604a874d810a 0x1dd2353c0f30d4d 0x1d6625084a70a76 0x14e2172c5fb05c9) (w 0x11cc2144773894e 0x1dd6293853c88e7 0x1e8e08781150ea1 0x1fa6106820f0aa9)) (q (w 0x20261a7834b081d 0xa4a318c5cf0c61 0x89441b483184ea 0x1dca255c1810956) (w 0xb643ba47738942 0x1600280da9073 0x21fe03180d30251 0x154a466c2f91101))) (q (q (w 0xe0a46cc4a70946 0xc3c19a48dd80de 0x24a601b8352924f 0x72202ec05d115d) (w 0x22be09488a5914a 0x24a2495c30b0aad 0x14ac2aa492982fe 0xa9c1348292925b)) (q (w 0x249e16c8926925f 0x8de11782370bad 0x1364498c1b70931 0x24d61fd840e9267) (w 0x4a249bc32503c5 0x14bc2a54939916a 0x24f63db85569277 0x175a49fc52d0cc9))))) (q (q (q (q (w 0x1fc43324941862e 0x250e49c83368fe3 0xcd24a2c3590701 0x5439a47c18f82) (w 0x93c0f147358ef2 0x5fc148425b84b6 0x1e6c15347798306 0x8940de49478c02)) (q (w 0x22724a4c49b092e 0x1a3c149489d8b3e 0x101620283568d1f 0x154a346c5f70d19) (w 0x21c0ab494b8a46 0x23c619388f0929b 0x1262404c8090e89 0x14ea1bac49706ea))) (q (q (w 0xc4419a494f85be 0x59c11380a092a3 0x157428d495382d2 0x255625784948a37) (w 0x125247bc04911ed 0x11c09c4957897e 0x66414c4139826a 0x13040cc848e92b3)) (q (w 0x25760dd849a92b7 0x246613a89190f0d 0x257e175869b10dd 0xf1a4b0c0d50821) (w 0x1e5c26883690782 0x257c47543c18f6e 0x257e074888a878f 0x5b24b1c6170705)))) (q (q (q (w 0x17aa4b2c2b9009e 0x10e420845eb8602 0x3dc20f4439886e 0x25a6135828a92cf) (w 0x15524b5c07d1035 0x1d4c291831109ce 0x157439987570e96 0xf6c24285690ace)) (q (w 0xd2c1a6837f0702 0x139c090841289cf 0x187432087c90696 0x259c32386af0c8a) (w 0x259a090c34d069e 0x120a273c34f069a 0xa2a4b6c55d0862 0x6741a4496f8fe6))) (q (q (w 0x25c6149829904f2 0xa624b9c09f02d9 0xf6c2404975832a 0x25e60ff819e92ef) (w 0x25ca4bdc2ff0a99 0x19cc324497d88de 0x55c01281328ce7 0xe9c005402581c6)) (q (w 0x25b44bfc48908de 0x1e524c0c55d0862 0xd2c1a780d51002 0xe9401484929003) (w 0x11bc0ae800b0266 0x10c44b689810912 0x52438888010d86 0x1d2416a8459060a)))))))) (q (q (q (q (q (q (q (w 0x25fc24141498aba 0x324489829682bb 0xa9c13584130e22 0x192432085f70f92) (w 0x10b43a380f709ce 0xc444c086c302ba 0x1d2422c854d0eae 0x5242ae834b069e)) (q (w 0x1d3c0a287230e8a 0x25c20a4c7330692 0x52406180e9060a 0x5263a7855f0692) (w 0x5762c485e10515 0x1d3a0a4c1410291 0x251c19a455f8a3a 0x1f4a400c2df0e93))) (q (q (w 0x22cc3a7496d8a46 0x25fe135862a92e3 0xd224c0c6470a19 0x32438881411116) (w 0x18ac209826904d6 0x1d144b386410f92 0xd3c1a6842d0e8e 0x1d4c29183510696)) (q (w 0x5244b886c30a3a 0x1f120a4c7230e9e 0x1d1c3a284e701aa 0xd261a5834f085a) (w 0x137a0a4c1490ead 0x126c24b81b907a6 0x260e0da849a8f8b 0x147a4c2c1150855)))) (q (q (q (w 0x10a43e28987885a 0xdcc24d8053085a 0x262625e848e8f8b 0x259a3e2c7c50291) (w 0x1b0a3ccc3810f32 0x104a1a4c4310692 0x262e1a5834f01aa 0x16c37f81b50f79)) (q (w 0xd341be837f093e 0x13a419b46ff8696 0x1abc09086ff0aaa 0x191c388860b0c3a) (w 0xd2418886490c8a 0x1d2c39984e70a46 0x1d1436187570ea6 0x15742b3856908fa))) (q (q (w 0x147428c843108f2 0x1c8c3e287470292 0xd26081816c8293 0x74a273c06b024d) (w 0x2440b646ff80ee 0x40c09840918616 0x1d4e22288088e97 0x5420a4c1490e9d)) (q (w 0x1114064871105ee 0xd3c40484131316 0x13323dec7450696 0x15943e747c5840a) (w 0x20264b784128f9f 0x1202434c2e110d1 0xc44153496f88ae 0x3dc4c6c26b1317))))) (q (q (q (q (w 0x90c1f184f2931f 0x264e10184cc9323 0x25424cac1a10939 0x182c23c87570242) (w 0xd341a789670c92 0x1b0c3a2842d0e8e 0x1f243a985190862 0xd341a789670c82)) (q (w 0x10c4361842d0e8e 0x1ccc064815105aa 0xd2c3de84130ea6 0x259c32087c90292) (w 0x10b43a3834d069e 0x1d1421886c30e46 0x13ca090c74f0abe 0x21c05a4149847e))) (q (q (w 0x228c09243f187e2 0x1c8e18287de8abf 0x1cce41b889b03c5 0x11c62018471084d) (w 0x1d1624889790919 0xaea3a3c1b303a1 0x6cc15b47538fd6 0x8b611683328f7b)) (q (w 0x1fae0ca80df0529 0x20fa44dc1fd033d 0xdcc202483f832a 0x53a202c429084e) (w 0x137a213c457010e 0x9dc1484951843e 0x91c3eb4979832a 0xe8c21b83888faf)))) (q (q (q (w 0xc5418b87e0932f 0x266e01b819e9333 0x24ee0f182f31275 0x267606780d70af9) (w 0x1cce19383250e65 0x1e6c07b87b1054d 0xb140f1499f8f2e 0x268e08282b89343)) (q (w 0x10aa4d2c2e30a79 0x286050836f07aa 0x16e407d87250315 0x269e2eb85830af6) (w 0x1bd437c85230c5d 0x3dc154855d0bee 0xfe40be817b02f2 0x26ae21881349353))) (q (q (w 0x224c14980bd0bfd 0x24de0cc89369127 0x5d419388370522 0x17fa4d6c2750dd2) (w 0x1e1c48c80bd109e 0x4342ff484f935a 0x9d448c884f1116 0x17fa427c9ad0f0e)) (q (w 0x17fe05e811301d2 0x187c1fc862b0b89 0x10b411f86e50dce 0x5e441f851d0da2) (w 0x159c376817d02f6 0x213c37a86f90a46 0x1b6a0bcc5ff0a32 0x14c449817905ee)))))) (q (q (q (q (q (w 0x1ba40ba884b04ea 0x5e60bc86db04ea 0x22322ffc3590929 0x5e448486e902ea) (w 0x1a411e89428da3 0x1ba40ba89368db7 0x242413a86d10522 0x1aea0bac1790f0e)) (q (w 0x5d637881751166 0x10720bcc0e511f1 0x146437846d190ca 0xc442f885548dd3) (w 0x1bb61d683648be3 0x10b428e484b8056 0x21960648872909f 0x22cc35d89a90dc9))) (q (q (w 0x1b9c0ba86d70a32 0x148c37c4175909e 0x1aa43e946d78b12 0x5d60ba86f08df3) (w 0x25d2174c2e912f1 0xf3c42c489381ca 0x4c249bc4991233 0x199a4a1c10900ee)) (q (w 0x10c437849a9926e 0x22b24d6c6f10a3a 0x1b5c0ba86d30bc2 0x1aec1fc817d02f6) (w 0x1ea20bac6e5135a 0x6cc4d4417b8ac2 0x1aee1b3866682fb 0x1bd4378855d0dd1)))) (q (q (q (w 0xf2c244417582ea 0x1b4e294862a8797 0x1b9a169c27b05a5 0x15120bac175109e) (w 0xdc1b2454588b6 0x123c246845b0daf 0xfb428246e58a9a 0x12b428a44c38986)) (q (w 0xb4406186e7828a 0x5d60ba86f08187 0x122a361c9710d85 0xd44311448b86a2) (w 0x18961a886248c47 0x1f121a8c3510c51 0x12844cb43b38766 0x19b6250866c8c53))) (q (q (w 0xf0236dc16f0db5 0x9e43f543c188c2 0xf061ee83c08dd3 0x160a378c4590e45) (w 0x85415e86f58c46 0x14e43c4855303e2 0x1e8431586af0ee6 0x3e43c586410c8e)) (q (w 0x1c8e0ba83f904e6 0x7c410a82bd0b05 0x1dcc29c87890aa6 0x190432387a10d5e) (w 0x15bc1b580fb083e 0xa6c09085930b2a 0xaf44a0459582ea 0x1dcc29c878903e2))))) (q (q (q (q (w 0x190432387a10d5e 0x7c42c147c582ea 0x1aa434b88d90a72 0xaf418b862b0b12) (w 0x3623f5c175053e 0x155c354862b050a 0x15d42be86250fd6 0xa6c09080fb01ee)) (q (w 0x10f22cac1750b2a 0x12e426885db0276 0xaf418b85790cd2 0x14e43c4855303e2) (w 0x1e8435785a90ee6 0x190432386430f8a 0x48439185950f16 0xd6c1af83f90536))) (q (q (w 0x18942c4443d82ea 0xdac07c829f0afa 0x1edc20d841d0f12 0x5d414d81210f2e) (w 0x14f421e84108b2b 0xd7c2ca86970c66 0x1bd4286443d87f2 0xa7c15e831703e2)) (q (w 0x1e2446c85390a7a 0x1e5c3db86a1083a 0x10f420786330ffe 0x103a21ec17507f2) (w 0x1fcc14745958c6a 0x14b422987e68c6b 0x1b9625e86e488a7 0x120a37ac3ad0a99)))) (q (q (q (w 0x1eac3c547238866 0x3dc09247738246 0x1f16078841c8f57 0x1f9e03b81b103a1) (w 0x17462e8865908c9 0xaa232cc7570eee 0x103a3f5c0f904e6 0x1e843e4844910f6)) (q (w 0x15bc2c980d88fe7 0x79c0c640d982ea 0xf2e1e584828b27 0x3dc07c80fb01b1) (w 0x22b622c854a81b3 0x25061f684570909 0x82e105821309e5 0xcca4b8c2e10a79))) (q (q (w 0x251e188826b128e 0x54411382011341 0x8060b48167029e 0x89e023804b0851) (w 0x154a214c6a50ab1 0x1f82352c52908be 0x265e0ba845f08c2 0x1a8c4d0c60b0665)) (q (w 0x1e4e13687929353 0x26b61f783e90015 0x15ba43cc17510f1 0x5d42b9456f82ea) (w 0x1a460ba86908ae7 0x15d22bec1750af9 0x5d42bd457582ea 0x175e0ba85d68af7))))))) (q (q (q (q (q (q (w 0x160a2ecc1750bb1 0x5d42bc458382ea 0x16460ba85908af3 0x10820edc17503b5) (w 0x5d43f0442182ea 0x8de0ba82368fc3 0x1a9a002c1750009 0x5d44cc46a782ea)) (q (w 0x26760ba899c9333 0x74a0bac175134d 0x1d424d3c0770362 0x6a24d7c0dd01c6) (w 0x175a2e0c57b0b82 0x6cc24c49b18af6 0x14440d582b69367 0x16ea49dc54b1276))) (q (q (w 0x15624dac18b0af6 0x10b428d49b788c2 0x26e603b81368a37 0x26ee4b581010ea2) (w 0xe224dec0f70ee5 0xeac37a49bf8afa 0x74c01481ce8757 0x81410181568deb)) (q (w 0x221e0c08886840b 0x42e08582270265 0x89e2e7864f0895 0xa24145801f1369) (w 0x270e0cd84949383 0x27161b5899d0c49 0x135207ec57301f9 0x6ac42649c7841e)))) (q (q (q (w 0x222a426c2b9056a 0xd6c4df488b81ce 0x272e1b284929393 0xa9a471c1a111c5) (w 0x123a4e6c26b01ee 0x12a41c7848d0dae 0x12a60258858871f 0x273e24c8057092d)) (q (w 0x26124e8c6230c4d 0x216424e498586e6 0x275606a812493a7 0x1f824ebc5a50249) (w 0x22dc14549d98966 0x276e01a8364916f 0x2776154850b12cd 0x277e247899b0919))) (q (q (w 0x4c24f0c6230c55 0x3e420e49e381c6 0x279e028816c93cb 0xae24f4c42d10b1) (w 0xb40a849eb822e 0x1f2c19949ed82a6 0x27be2dc85828f97 0x27c629284470a71)) (q (w 0x2ba4f9c06f0391 0xc844f549f58102 0x27de06a869293d7 0xce24fcc2690549) (w 0x1ec433f49399272 0x3dc4b6867f8f5a 0x239c20247ad8622 0x9b414447b1820e))))) (q (q (q (q (w 0x27f61b388dc93f7 0x19a249ac4471269 0x18c41f249ff8af2 0x18c6066812487cb) (w 0x28061c485b502e5 0xe12501c4d109e5 0x69c2ba4a0580de 0x8fc1994a078b06)) (q (w 0x149421b85389413 0x3c407a857c9417 0x149c16d853a941b 0x28462698582941f) (w 0x8ee170823b0665 0x194e2ea86530899 0x194a509c46108be 0xec4ee4a15873e))) (q (q (w 0x1c8a4eec0f7007a 0x16442de4a17888a 0x286e1cd84f49433 0x28761dd83bd06f9) (w 0x175a50cca190351 0x1fca50fc313061e 0x16f40d44a2187f2 0x159422c897a9447)) (q (w 0x15e42fd82e692f7 0x17ee03e89e285cf 0xa224f1c0fb0ae9 0x161c19988430382) (w 0xd920e0c60b0bee 0x9f44604a258056 0x289e1af84149183 0x28a61e183bb09e5)))) (q (q (q (w 0x202a4dbca1f136d 0xefc4a5480b8ac2 0x912515c4610836 0x1a40e445df8bbe) (w 0x1bc62b086f0945b 0x71a517c5270a75 0xc442aa4a31847e 0x7142c981c69467)) (q (w 0x107c1bc81248b27 0x28de1fc8a358826 0x11842918a210711 0x11643914a3988be) (w 0x175a51ec5651477 0x3943fd4a3f84e2 0xd7c1b489be8ff7 0xafe15f85889483))) (q (q (w 0xad2485c38f1215 0x722290c5211256 0x162200fc01b003e 0x13ba495c4a7094a) (w 0xa3a1dcc3b9077e 0xe22521c18705ba 0x15642ab83bf0a52 0x29161908340877f)) (q (w 0x3f602080d701f9 0x291e135818702ed 0x162524c57d0c49 0xda42e74059812a) (w 0x292e1cf844d0c9e 0x160a526c36913a1 0x12ea527c2390462 0x111c31344bb8746)))))) (q (q (q (q (q (w 0xb6c4fd4a518892 0x1b0c05b80fc93f7 0x142429c40fd8836 0xd6c1b58a408d87) (w 0x194c1d18a1a9483 0x226e017889a9437 0x286e51484371435 0x67a370c0f90dc1)) (q (w 0x8fc27a4a538992 0x78e1c781e294ab 0x198218ec38f0639 0xe3c40f4661871e) (w 0x21be1c7886e903f 0xbca27ec38f09f9 0xe3c44642f3871e 0x20ce1c78832911b))) (q (q (w 0x230a17ac38f05e9 0xe3c3d748c3871e 0x23861c788e08f5f 0x23aa167c38f059d) (w 0xe3c48b48eb871e 0x246e1c7891a922f 0x2a41bc38f106d 0xe3c34a400b871e)) (q (w 0x1a6e1c7869a8d2b 0x52008c38f0021 0xe3c12d4015871e 0x215e1c7885684b7) (w 0x1cca1e3c38f078d 0xe3c3eb4733871e 0x26b61c789ac8faf 0x2132100c38f0401)))) (q (q (q (w 0xe3c49d484d871e 0xe3e1c788869277 0x1622443c5b9149d 0x9c415f4a5784e2) (w 0x6360f7818c857f 0xb9252bc52714ad 0x26642e842e58af2 0x296e00a865494b3)) (q (w 0x123a3ecc2f70fb1 0x125252ec1910982 0xcfa52fc1910982 0x298e18e8a618fae) (w 0xd1c1a0831b0fad 0x246c3eb868a94cb 0x25d2345ca6505da 0x1afa532c0c9060a))) (q (q (w 0x107a533c70d01aa 0x14241444a69807a 0x29b62ec862494d7 0x296e005801114b5) (w 0xa244e081e70665 0xb5c16e85d694df 0x29ae535853c94e3 0xa52539c36b083d)) (q (w 0x1c253ac18302fe 0x3ec53940718486 0x29de0ca888094e7 0x29e621b84490ba1) (w 0x56417982490159 0x926040814f02ae 0x1f92056c0970159 0x95c0f141098212))))) (q (q (q (q (w 0x50c0f147e58496 0x55c0a8808514f7 0xc940f14a7d85e6 0x50c5304a7f864e) (w 0x22060c7888094c3 0x2642540c1410401 0x26440b84a83899e 0x8c16e89b4950b)) (q (w 0xc6e18d81e2936b 0x23ce17988f303c5 0x1b84543c2110351 0x1340b447eb8fd6) (w 0x50c531404d82d6 0x298c18e804c94c7 0x2a265318150809b 0x23a545c33f04a6))) (q (q (w 0x53419f83b104be 0xec6531831d1512 0x1f62345c5650d15 0x1dc3a547d98ad6) (w 0x298e07f8a808e97 0xd041a382530639 0xbb43eb89169503 0x1594176ca8105fa)) (q (w 0xc6e18f831a922f 0x272218fc2130351 0x34c2be49c986be 0x8a40b64a89819a) (w 0x2a3e2698554951b 0x268a548c01314c5 0x189436949a394fe 0x199c29989b28da7)))) (q (q (q (w 0x2a560f782889527 0x287c2aa84e50665 0x148c16f853b118a 0x15841f38484952f) (w 0x215e2b588569533 0x21de53f887703c5 0xcca530c8c314c1 0x15d452847e98fd2)) (q (w 0x104c20780cf01ae 0x2a76312862a9537 0x123254fc1830f79 0x16444584aa1897a) (w 0x26e64dc80169163 0x1562551c1ed0315 0x1b4a18fc843063e 0x1b4e1af89c90afa))) (q (q (w 0x1d42552c1050269 0x126a553c113021a 0x44c20b8937926e 0x2aae29984989553) (w 0x1462556c49b11aa 0x2ac638e8aaf8aba 0x1ef2559c6bb0835 0x22344404ab584fa)) (q (w 0xae4440c32714fe 0x1d440d886f3154e 0x20fe41f80e101d2 0x22340d588810565) (w 0x60455642b384ea 0x20fc53b82b303c2 0x20fe4e484128567 0x74a440c1b31551))))))))) (q (q (q (q (q (q (q (q (w 0x78c12b8aa98952 0x199c1148533079e 0xadc13d82b90932 0xacc36a8417156f) (w 0x227a55cc1b31102 0x29cc5444abb8322 0x1f2451c86470826 0x28e61fc85ef0bea)) (q (w 0x2af607f81030ea1 0xbdc0c983c50761 0xf1626c84988763 0x199255fc4510cc9) (w 0x1fc2560c3e907de 0x19923f8c52d08de 0x1fc43914ac388de 0x1e04182880b0ac2))) (q (q (w 0x202e2378a988fe3 0x73a562c3110f05 0xbbc180824b071e 0x1d42180c6f3111a) (w 0x3840ea81cf0092 0x25e414c81930fca 0xc060ca86f30602 0x6a431585ef0559)) (q (w 0x6a6539841f149a 0x16fc0d489e10c81 0x20a44b641a98a46 0x6a452884610f16) (w 0x111c22483f90622 0x223413482090f06 0x6fc0728299052a 0x1c8a1c7c1950de6)))) (q (q (q (w 0x1e0c2b687ad08ba 0x1b2c1958535082e 0x28da563c72d149b 0x1f242d18ac98c8e) (w 0x2b1a565c5ef0bea 0x4842228301071e 0xd44511438f8e5a 0x1e5c2c482ad14e6)) (q (w 0x215435186970bee 0x9a43c185230622 0x39444682950412 0x65437981bf07f2) (w 0xab6449872d05aa 0x52c351868d0529 0x1e0c526831110aa 0x52e396819505aa))) (q (q (w 0x28a429284b10ba1 0xcbc196853d0a7e 0xa9c33e86a10622 0x22ac56586390ffe) (w 0x32413487bf0822 0x1dec0a582990522 0xe3c15686cb0602 0x654396812107f2)) (q (w 0x4c403e87508297 0x1ba407282ad8e96 0xc0607680f70d96 0x52e55c872d0296) (w 0xcbe37980e50761 0xf8c26982350fb9 0x1d520d4c5230352 0xda44b1423580ea))))) (q (q (q (q (w 0x6a452843518782 0x21cc1fc8449088e 0x1ad41f1806b06a2 0x1d44185831d046a) (w 0x148c06480e104d2 0xa641488193067e 0x1f6417b877b0f06 0xba43eb8195037e)) (q (w 0x48419786cb0de6 0x52c39f8ab90e5a 0x52e55c872d0602 0x1cfc1888acb054d) (w 0x14443c186cb0f9e 0xa4406480e504d2 0x1cb422c83050532 0x23a20c9c781032a))) (q (q (w 0x13240f141a9860a 0x6a60ca81a8846b 0x78a174c21b02d9 0x6a43654301913e) (w 0x52c3c0819301ee 0xc020a5cab90e5a 0x75410c883712f2 0x1dc32d419383a2)) (q (w 0x1f403b86548353 0x123c1d684cc8603 0x1bb4247432f8922 0x3944468298871f) (w 0x65440181928763 0x14fe0d081d08327 0x192232dca890711 0x212c247468d93ae)))) (q (q (q (w 0x6543e8851909fa 0x123c01a86ec89fb 0x157427e46e98922 0x49a0a5c14b0a32) (w 0x12c44ec44fd93ba 0x1eb451c82aa8ddb 0x14fa3a5c0f70622 0x115c00a453f830a)) (q (w 0x22cc35e475588a2 0x2a323e7c14b0e36 0x24dc24c805500a2 0x1d2c0d0849b155a) (w 0x1eb422e8121082e 0x1c6c38f8ab90e1a 0x137c24b474b8296 0x1f6649b8859035e))) (q (q (w 0x27245448acb0fd5 0x20cc1c587d90072 0x189c1c485bf11aa 0x117c3a5835906b6) (w 0x6fc20b87ad08c2 0x1f3c07b871d0242 0x1c6c38f8ab90e1a 0x23b438745bf8296)) (q (w 0x2abc0a5871b0b7e 0xb2a0a5c14b0e36 0x157a2dfc3d307ae 0x15522afc413003a) (w 0x11643f842138426 0x1f3e0a286648e97 0x90c3ecc89d024d 0xd9441947dd80d6)))))) (q (q (q (q (q (w 0x1fc61ad86528fd7 0x2afa3eec16f0fb9 0x132418e480388ae 0x1d422a3c5470682) (w 0x95c13e89a70dea 0x1bcc08289a30f7a 0x29cc54d46f58366 0x17d423087c90c8e)) (q (w 0xc4415386870bde 0x1f94554484b84d6 0x199c13d8499079e 0x217a3dec1b30f7a) (w 0x11841b4896d1052 0x212e1fc884a9053 0x29e23f4c3130fd1 0x19f420f878b0772))) (q (q (w 0xa2c2f085e70f2e 0x1e2c1dc85d090e7 0x1a7c3cb867d083e 0x21ca1dcc3f90d2e) (w 0xfe41dc894f0a12 0x111c22480d505be 0x4921dcc14b0a0e 0x1f1c4e645d180be)) (q (w 0x1b2439583110f2a 0x374180472b8efe 0xc0621881371356 0x27323e3c1b3156d) (w 0xc44439c0f71596 0x1bcc53182ac9127 0x1f9c0c88a7e913b 0x37407187510212)))) (q (q (q (w 0x11e43798105113a 0x37455247e788fa 0x25523f3c7e71376 0x1e844fb894f06b2) (w 0x16c3a348ab85be 0x65c455859d024a 0x1ef406a80ed154e 0x52c29186f3082e)) (q (w 0xcac2b687e70d96 0x18aa3a3c7830f02 0xd6c230845f13a2 0xa9c42586870bde) (w 0xc44291826b07f2 0x11f423c8a628f7b 0x1f9e3798135055a 0x104c425c4611391))) (q (q (w 0x17a43db87ff12da 0x161414584470bc2 0x3e436587e70192 0x1ef407680f701f6) (w 0x9ac16f874f07f2 0x3543f386ca9157 0x22ac3c148e98192 0x161c53748ab8296)) (q (w 0x111c4e449558c16 0x18f43518a9b10aa 0x3ec07c882912aa 0xb7c1fc83110f7a) (w 0x22ac396495584d6 0x168c3ff8a369157 0x258e2f085e90f2e 0x268e06a89798f2a))))) (q (q (q (q (w 0x1d1e3c087471155 0x107a455c11302f9 0x25ac00b46bb8d76 0x5e218810301fe) (w 0x123c1d682050999 0xa3c0c286e90922 0x299c2838963088a 0xb7c14080170d7e)) (q (w 0x220409087bd01da 0xa3a00bc0ed0296 0xee44b184af104e 0xee60a580d505be) (w 0x1b3a0bec05502f9 0x3b428e84310772 0x5e00b877f0eae 0x12bc2098871129d))) (q (q (w 0xee6248848f06b2 0x2a4a3abca7f1099 0x159c28e84790446 0x37407189b88f7b) (w 0x4840df89551356 0xee2413c14b0862 0xfe44b1828f030a 0x20fa426c52305be)) (q (w 0x17842f483c10ffe 0x3d41dc8185051e 0x141c223884d01e2 0xfe44aa86bf14ce) (w 0x52c16f8281037e 0x209c39585230242 0x4da1dcc14b05be 0x26ac07180dd0352)))) (q (q (q (w 0x3dc4bc41a98862 0x6a436786bf81aa 0x5c3de83b90e62 0x1d1c2b3814b05be) (w 0x3fc4b58654802f 0x2b2a0d4c4310206 0xa9c0d486cd01aa 0x2204397826b0622)) (q (w 0x6a63c2814b01da 0x1bdc1dcc4170f8d 0x224c39746558352 0xc0436680d50caa) (w 0x1d1c00b87850352 0x258c14540178296 0xc060d082a88353 0x54232ac0dd0c99))) (q (q (w 0x7320adca8b02b6 0xcf446181af032e 0x38c4b5847d02b6 0x56e55e807d0de6) (w 0x1bfc129833d0099 0x1dc09b8479036a 0x17ec3f380dd0ea2 0x136379873f02b6)) (q (w 0x40c07f896b0c99 0x5c02685690862 0x1dc32a813481ff 0x15a4218813700fa) (w 0x13600b804d01fe 0x258c154853f0fb5 0x3fe13580d51596 0x2f408d800701d5))))))) (q (q (q (q (q (q (w 0x176454e859c8237 0xc5418b82e3024a 0x3fc4e6879500b6 0x1cb41358acb12c6) (w 0x35407683f91102 0x52c3c185230d96 0xecc0ab40ff809a 0x11f416a8185091e)) (q (w 0x258c28e87950fb6 0x105c440811b0e42 0x1b042b380d50502 0x15a400b814b01da) (w 0x112422387e08237 0x13408d80fe82b7 0x97c237830881ff 0x298419f816902ca))) (q (q (w 0xc8449187fd1186 0x62c011855e8237 0x1f6c18b85790b6e 0xb8c5658963139a) (w 0x14fe07b89a305b6 0x3543c1811b0e5a 0xfe4379873f0d96 0xee208dc14b037e)) (q (w 0x1c821dcc5690dba 0x1d0c06a83b90a7e 0xfe408d85690d82 0x3fc00b814b037e) (w 0x1d043c0404d809a 0x12e200bc017009a 0x1f940e9404d93fe 0x1d4408481b1064a)))) (q (q (q (w 0x17ec379813101ba 0x25041b28a5e81ff 0x11dc10285048237 0x72c53f811b08ea) (w 0x4d40638807056a 0x1d4413e80dd0282 0x17ec37980ff00ee 0x4241938a92818f)) (q (w 0x17ec09880dd0ea2 0x42655a875081ff 0x17ec06380ff00ee 0x1cb2063c017020a) (w 0x1d3c0df80c712aa 0xd92063c14b0f02 0x31c3c140ff87da 0x1992063c73f0d96))) (q (q (w 0x804242814507ce 0x24e208dc9410de6 0x72e0b7806b0486 0xfb41f7877b0d6a) (w 0x120c1e584690cca 0xee608e84330912 0x2a4c1e5c3270575 0x11141dc453f8366)) (q (w 0x35416f84170a0e 0x31c3c080170296 0x1bcc43740c78e7e 0x1f5c1758a808abf) (w 0x5c06386f30abe 0xbae082872c818f 0x5e06380170a31 0x31e0bf8181039d))))) (q (q (q (q (w 0xcda084c5fb0211 0x8a415c455f950a 0x15e60d989b31526 0x1b2c08285b78dea) (w 0x227c0d782668c9b 0x65c12481d103aa 0x1bcc55e812b025a 0x5dc00e8380825b)) (q (w 0xb7416b85f70c3a 0x104c404863d0c72 0x1b8200ec26b0ff2 0xe44e485e10f36) (w 0x6143a887f9051a 0x1f9c2fd86e901ba 0x23a4135874f07f2 0x5de188846108be))) (q (q (w 0x1e6c3db85bd063d 0xa341af85e10ae6 0x926188826b0ff2 0x1ba41b280090559) (w 0x9240c284911082 0x5dc34380fb01f2 0x1d3c0df83f911d2 0x5c2b2873f0622)) (q (w 0x4b44b541778296 0x15840bb8abd08b2 0xe0a0bbc0170aca 0x5dc36542678076) (w 0x5de3c1864d0e5a 0xe22156cabb1275 0x157a326c99d07be 0x182c33e823309a6)))) (q (q (q (w 0x20bc35886ad0b82 0x15d42d783110fa6 0x17bc354831e8abf 0xe6c2a784ee8cab) (w 0x103c16e862b0976 0x29bc4e2866f0712 0x29cc20f899d1482 0x1e6c33e86470c02)) (q (w 0xfe415385f30bea 0x9ac00b8535037e 0x1fbc22f84610622 0x12ee0a580cf0f92) (w 0x153c1be861b09dd 0x103c31583a30736 0x26744e486250712 0xfe425d80fb0832))) (q (q (w 0x1f2422f846104d6 0x104225dc14b019e 0x12ec2a7c4130fe2 0x5c29a83f90f92) (w 0x7230dc45f08c2 0x10644e4837d0c9a 0x190415386e114e6 0x117c30d85ef0c32)) (q (w 0x52c13583f908c2 0x19f4105401d8622 0x214418f85c10d5a 0x82e2b985bd0622) (w 0x19f41c2807109e9 0xe6c10585f30c3a 0x1b4c1c4840f0746 0x162c4ce87c904d6)))))) (q (q (q (q (q (w 0x82a038c0d70ade 0x1c41ee83691092 0x3e407d81bf07f2 0x52c06b83110d0e) (w 0x157c2de85290caa 0x9ac0df80d70ae6 0x1a1c07c80fb0296 0x187413340718622)) (q (w 0x29cc1b58645114e 0xa3416e818a8417 0x292c20f42678516 0x1f2432384130822) (w 0xfe415385ef0bea 0x19cc3c5431f84d6 0x157e2b2873e8737 0x16743208a690249))) (q (q (w 0x1f242a7458b81ea 0x1cb435d86410c37 0x1d3c29a83f9003a 0x52c0bb855f01aa) (w 0x117c23085610ef6 0x25da2afc0170f06 0x18e430e837d08b2 0x105c4e484330826)) (q (w 0x4743a7801707f2 0x2262326c14b01aa 0x195606a828b136a 0x117c230845d0c99) (w 0x157c20c80f10f06 0x186c2c5455f82ee 0x1e0c230845f0abe 0x3543a7853507f2)))) (q (q (q (w 0x157e0a58177002e 0x1134268864b136d 0x1aa42ab444d942a 0x134416e88b68b17) (w 0x104c1cf8a15089a 0x190432387c90d5e 0xfe43c587bf12c6 0x1e5c559444d81aa)) (q (w 0x195420986330c97 0x52c06a81bf07f2 0x157c00b85650e7e 0x1cb407a80f10e9e) (w 0x1782326c17701ee 0x14fa325c3f90c96 0x1cb4325864d04d2 0x14d422680ed01ee))) (q (q (w 0x1cfc2b0877b0296 0x157c00b87830aca 0x1cb2226c74f02ee 0x1a943e984cf1366) (w 0x199c396453f8a52 0x28dc20d80f706ce 0x1aac2d287c90c86 0x113429f86b10d52)) (q (w 0xfe42b287830e7e 0x52c0bb80d5002e 0x41444e41778abe 0x1cfa226c45908ba) (w 0xf6c1be453f922e 0x18e430e8459090a 0x414084455f8826 0x5ea084c0c91286))))) (q (q (q (q (w 0x4b41cb880b127e 0x1d3c230845f0712 0x116424187830656 0x12ec3bd412d88ba) (w 0x4b44c685ef0236 0x12141ed820b133a 0x1cb4135845d08b2 0x3243a783f9089a)) (q (w 0x52c00b81770d96 0xc4418f412d8f06 0xc7e3c1820b88be 0x11363a7853505d6) (w 0x104c1ac8aa11525 0x1aec32087c90446 0x5c396845d07f2 0x52c096844d063e))) (q (q (w 0x5c365874f0a6a 0x5ec1f6893e825b 0x1214549831f9016 0x29fc1eb816c87db) (w 0x12f41f384c509fe 0x113c22a86651526 0x1174379822307da 0x1dea1f6c0ed0e5a)) (q (w 0x116408d8783003a 0x3b422e874f0192 0x4b400b817707da 0x27242308782803b) (w 0x99c2f487ff0872 0x157c1af857b0b76 0x9ac07d80f9003a 0x1174096841907da)))) (q (q (q (w 0x1d3c0a581bf07f2 0x1b2a00ec01702ee 0x424396411b85d6 0xd6455085788213) (w 0x19043e481090826 0x46c39683f90f16 0x3b42db41098d96 0x426365872d0212)) (q (w 0x46e1358ac50735 0x5ec282852f0fc9 0x4b637984bd063e 0x74084874f00e1) (w 0xb540ab4071802e 0xd64018880902f7 0x2104374849106ca 0xfe4124818504cf))) (q (q (w 0x9ac00b874f037e 0x4b43bd80710296 0x42408d80f901f6 0x5c0bb814b003a) (w 0x14fc00b84590f06 0x28ea00ec6f3002e 0xb541dc4071823a 0x11a433284c70a9a)) (q (w 0x5dc20b807108de 0x11640a5801d01aa 0x161c3ca4071802e 0x1e2c1cd832d0c92) (w 0x3dc13580d5137a 0x1cfc379868a8213 0x1c8a08dc01700e2 0xbae22e811d082e)))))))) (q (q (q (q (q (q (q (w 0xbaa18fc30b10b9 0x7b417342eb88b2 0x1e543ed8211057a 0x19242fb85870552) (w 0x3dc175878b0736 0x14d408d872d04d6 0x52c00e8177002e 0x116c1b2401780e2)) (q (w 0x17ec1838495055a 0x4143ab81910992 0x1c654f87c6803b 0x46e333817d0f8d) (w 0x3ec32485f71319 0xf7c329417794e6 0xd7c524417d881e 0xd02156c80902ba))) (q (q (w 0x62452342bd863a 0xd0410d869485cf 0xafc17342eb90de 0xafe31e86330bee) (w 0xafa1cdc7f50821 0xa2c14681891492 0xafe135863d0b0e 0x229a1dcc31d02d1)) (q (w 0x12121f6c1a706d6 0x21621e4c3cd0792 0x13742df444d80a2 0x12ee1ac859488b7) (w 0xc72262c06d11f9 0x13fe1a083470fda 0x21ca29fc9191291 0x1a343c5455f81aa)))) (q (q (q (w 0x16de45281248af3 0x14822dfc34b1391 0x14b42a445fb8a22 0x193644881248c97) (w 0xeaa329c09b03c5 0xdc4cd836505fa 0x195625e848d091e 0x19be07d81a70da1)) (q (w 0x13fa339c1bb0ea1 0x12ea345c2f90de6 0x124c03683e3088a 0x13240f986b50d2a) (w 0xd1c15e88eb0436 0xfe417f86f30682 0x247215ec0170e0e 0xaf43bd468d820a))) (q (q (w 0x5e00b82810caa 0x1b2c00b81790e35 0x5e2b28aaf0de6 0x5e62468a530921) (w 0x195215ec2ed0e0d 0x2abc14086f305da 0x1dec24f82bc85db 0x159455786f305da)) (q (w 0x14c24d42bd802e 0x25d40ca86e880a7 0x195624f82ed8e0e 0x19543bd85630d15) (w 0x2abc15e871b05f2 0x5e5578771002e 0x1cb215ecaab0935 0xd04185855f0642))))) (q (q (q (q (w 0x195622e8a168ac7 0x1a2e37980c911f1 0x1a563ed8aa30f29 0x158a35dc891051d) (w 0x2abc00b871b05fe 0x1a2c2bc45638aca 0x28f2345c0f700de 0x47420b868b08ba)) (q (w 0x5e00b8aaf0ac6 0xbe40cc831b0681 0x5c39688cd0de6 0xbe41768aaf0ac6) (w 0x5e2b28aaf0ac6 0x1cfa176caaf0f05 0x1cd200bcaaf002e 0x944468456389ae))) (q (q (w 0x514046866484a3 0x78a345c15102ae 0x7cc28242d385a6 0x123a282c9df091e) (w 0x2652368c9df03e6 0x3d442546dd899e 0x29041fc841f0836 0x1b962b086e48deb)) (q (w 0x1b9425e830713bd 0x1bfe53f86608dcb 0x10a2395c105026d 0x14bc11a4731943e) (w 0x132453f82d2846b 0x131c2a242d38a96 0x9bc07881a88a8b 0x13c41ce866c8353)))) (q (q (q (w 0x29419b439d8292 0x85c30081c30126 0x21442f9879b0b92 0x29c42c684d30346) (w 0xc4411f857b0aea 0x296003853e8127 0xbcc2a482350a99 0x19f4521839c842f)) (q (w 0x8fc31e86390b0e 0x118422f854f046b 0xf2e0db83ca873b 0x8d430585510665) (w 0x4fa11ac23f0c7a 0x1a942a7413f8876 0x19dc3e487b70782 0x237a21dc3f90cf2))) (q (q (w 0x14fe1ee83c109a2 0x85a2c6c3df06f9 0x61c144421788b2 0x14d41fc839c8513) (w 0x3f43c5439d802e 0x16c0e485c30f2e 0x3241fc81050266 0x354365829b01aa)) (q (w 0x684441861e81fb 0x144429082b70d62 0x3b437f81dd05a6 0x1bcc365806f0af2) (w 0x8fc176845905aa 0x5c372877b0e0e 0x10ec278466d955e 0x6dc3d7849d099e)))))) (q (q (q (q (q (w 0xb4c25784c7064e 0x10ee22c8535115a 0x272a39ac905135d 0x22604681fd0112) (w 0x1504044873502ad 0x14bc1e5821703c6 0x19b4082843b0a22 0xbb422c82d50de6)) (q (w 0x1b943bd823f093e 0x5c38387710e9e 0x1104203408d955e 0x28140b84441818a) (w 0xd6c1ef83371202 0x265c305861d0b66 0x154431e863914e2 0x117c1ce854f09a6))) (q (q (w 0xb5c16e853f0a6a 0x5c11f849f07f2 0x1b4c29486f885af 0x3e415f84130a9e) (w 0x9ac188866f0d0e 0x14fc29a808d0e5a 0xb5c11f849f07f2 0x1b943bd801705da)) (q (w 0x1dc43a7871b0e0e 0xc2c4d0408d955e 0x144429082b50d62 0x1bfc0ee830705a6) (w 0x1b2c037857901da 0x11643bd823f0de6 0x1c1c00b82ed011a 0x1a9215fcaaf0dca)))) (q (q (q (w 0x106c2a78367123e 0x17a43cb87b70ffe 0xf2c134828b0bc2 0x41421d82f3036e) (w 0xb5e29f853507f2 0x1edc3f788a10515 0xe7619986010c06 0x22421dc9af02ad)) (q (w 0xbcc0f181bb0a82 0x14bc1e582bb042e 0xc2c08282d70a22 0x1d3c3b882bf073a) (w 0x1dec24f823f0de6 0x5c176808d08b2 0x2abc372871b0e0e 0x117c11a854e857f))) (q (q (w 0x1d3c3b88535057e 0x8fc24f853f07f2 0x5c176808d0ef6 0x1b94557871b0e0e) (w 0x18603081c6846b 0x9ac18887cb0515 0xafc11a872c857f 0x8fc38d82ed011a)) (q (w 0x2abc3bd8707002e 0x25cc332408d8dca 0xb4c2638479064e 0x1164379854b0a92) (w 0x78c2a08088846b 0xb5e28883cb042e 0x23c1cec0730ea1 0x132426380250266))))) (q (q (q (q (w 0x51416b854b046a 0x55c37981050282 0xb44012c45902a2 0x35436581510882) (w 0x105c064845905aa 0xfb607d83ec846b 0x127c29f83f90126 0x8d43964093847e)) (q (w 0xa1414382ed0126 0x1c1c00b874f0ee2 0x33c06b86e50ef6 0x24e557871b011a) (w 0x11640a881430049 0x15ec1f18730804b 0xd4c05880390d6a 0x8ac10f83af06c6))) (q (q (w 0x61c24e8493099e 0x4cc07e84a9030a 0x131c2a2847b08f2 0x105c234846f0cca) (w 0x1bcc0db849f047e 0xf2c13e85110192 0x33c06a86cb020a 0x5c3b8874f01ae)) (q (w 0x26c11589d281fb 0x117407e4235813e 0x29fc0db823502da 0x414012830705e6) (w 0x1b2c06486f3082e 0x96383877b01aa 0xe1450d83df077d 0x19f402d840f0702)))) (q (q (q (w 0x1b4c3db87c91056 0x18143038131133a 0x3b407d86010c06 0x9ac18889470666) (w 0x14d41fc80250e5a 0x33c064874f0ee2 0x8fc24f853f0126 0xbb438386e50ef6)) (q (w 0x23406a86cb002e 0x222a012caaf0e36 0x1584261409384ea 0x8d61a7869081fb) (w 0x207a142c49f0989 0x11b43d8428794ea 0xefe1a68a4085db 0x10f223dc4a10dd9))) (q (q (w 0xf741a8443d8a46 0x130e46c887886a3 0xbb21a5c34b0da5 0x37454842ed885e) (w 0xb4e17982d2898b 0x1eaa290c8d712b9 0x19c4df454580de 0x2aec0f1454987be)) (q (w 0x18ba2a7c2d30a5e 0x82c2fb84a7094a 0xfe41358109139a 0x3dc14d81210622) (w 0x5bc03581288213 0x19b628882ba8b67 0x1f3a337c4691585 0x19bc0b68169013e))))))) (q (q (q (q (q (q (w 0xc9c33688ad098e 0xb5422c854f0356 0x15c437a409f8de6 0xab4404828b0a52) (w 0x27c15d81a904d2 0x216453f80390226 0x199c4d983cf1576 0x1d3c1fc84170366)) (q (w 0x2abc3c187710de6 0x2abc365808d0e36 0x14d40848782813f 0x1cb2084c017155e) (w 0x1c6c3658109013e 0x1bcc00e409f955e 0x76557808d013e 0x1a1a04fc5610259))) (q (q (w 0x284a084c3110416 0x1fe41cd824906b6 0x6fc1fc8267030a 0x42407d80f904d6) (w 0x1d3c3c18535002e 0x7439684590ee2 0x76557808d0e36 0x1c1a046c5350e95)) (q (w 0x37c33941098d32 0x20dc14382b70d1e 0x1bcc20e80ed1212 0x105c046411384ea) (w 0x242a046caaf003a 0x9d447a82910332 0x140c167860c825b 0x199424983e709b6)))) (q (q (q (w 0x1ea422a844f06ca 0x20dc17883031216 0x2340498101025a 0x743798561097a) (w 0x13c2046caaf0e5a 0x241c43b412d83e2 0x6843a941a994fe 0x168c2e680ed0c12)) (q (w 0x1c1c084823f0ee6 0x265a0d5c2750566 0x15440f6814907be 0xcdc19c830f0626) (w 0x168c457867d0c12 0x8fc037849f0b42 0x1d3c3b887070212 0x29dc47888368213))) (q (q (w 0x5c37981ab0212 0x7439682750f06 0x2abc365808d0ef6 0xaec0b18480811b) (w 0x1d441b281bb074a 0x54c0cc80e90926 0xb5c0f187b902ae 0xb4c10b852f0a82)) (q (w 0x1bcc2bc80ed0796 0x116420b843304ea 0xc1453b870700de 0x2abc365801d0e5a) (w 0x58e04b816a8213 0x14b40a2873305a6 0x12041f483ef0cca 0x1ad422c810908ba))))) (q (q (q (q (w 0x1b2c219808d02de 0x7400b86f3082e 0xd5a046caaf0e5a 0xadc28a80df0376) (w 0x24c08085fb050e 0xfe408986470d5e 0x2343c182750de6 0x24e557801d0e5a)) (q (w 0x1d440cc8a7f12c9 0xa44149868f01be 0x11740828223106e 0x1cb413a808d0126) (w 0x236557801d0de6 0x1f440c988411449 0x1dec378801c8127 0xde40e34101955e))) (q (q (w 0xd2c32182a110be 0x1ac435486ab1106 0xfe42df85290fa6 0xc4434380fb01f2) (w 0x44e03385948213 0x15641b386dd0549 0x1e5c3db885f1142 0x104c31e86330bee)) (q (w 0xc443b883f90212 0x40424f823f0a7e 0x2abc00b8783011a 0x18742c683888213) (w 0x104c03386390afa 0x3ec20c85bf04fe 0x64e24f83f901f2 0x44a0d5c61b0bdd)))) (q (q (q (w 0x23942aa411387be 0x18cc3cb87b7083e 0x6840d385bf0826 0x1b8415382ab0a12) (w 0x42422f81930356 0x1d3c3b883f90a6a 0x8fc29f808d0622 0x1e0c080849f002e)) (q (w 0x15241c0408d955e 0x24a080c49f06fa 0x740468707032a 0x624146401d955e) (w 0x1a40b787d8811b 0x24e1f4848480d3 0x1212084c2e90595 0xfa433241938cde))) (q (q (w 0x674263808f0326 0x774447854d02ae 0x116410b830508a6 0x7406480250de6) (w 0x2a9c1e54193955e 0x3dc49741ab84ea 0x1e6c0d5872d0622 0x127c0f181c90b86)) (q (w 0x6740a8814300de 0xc1414c81850332 0x7406486cb08b2 0x1cfc11f87830de6) (w 0x15843bd87070aca 0x6ae0128aaf0326 0x155c1c2852902f9 0x172c3e487b710d6)))))) (q (q (q (q (q (w 0x6c00f85c50b86 0xfe434380d90042 0x222010c49f0a7e 0x19f42f940898992) (w 0xf8c25782a714aa 0xa5c35a849304d2 0x674040803101b2 0xa043a780c90032)) (q (w 0x21b400f417d893e 0x36420c85bf0036 0x187449040b7816e 0x107c05986450d6a) (w 0x11fc24e83670096 0x12e2b0877b093e 0x120405583a9011d 0x86c05b804b0266))) (q (q (w 0x26c0dc83490452 0x5f455e87510072 0x1bcc1fc808903c6 0x5440a1814102ae) (w 0x14fc22c80c9060a 0x8422f845d093e 0x6ac3fd872d0622 0x1cfc11f80250502)) (q (w 0x1c1c2b0877b0aca 0x14d400e87710e9e 0x8655781930f06 0x1e6c3cb859f09f9) (w 0x72012c6010c0a 0x116404f404b94ca 0x1fbc3008a6e8113 0x29c442885ef0f36)))) (q (q (q (w 0x15ec188826b0b82 0x27e479820902ee 0x22655780890041 0x26cc54984dd10b1) (w 0x2ae39689430cce 0x1d3c0df83f9013d 0x116406b80cf0de6 0x1b2c04480ab1576)) (q (w 0x324010877101aa 0x1c6c00b8417003a 0x5e5578783155e 0x5e00b804b0041) (w 0x251200ec3a506c9 0x8624d849106ce 0x1462025c0170ec1 0xd6431d40898e82))) (q (q (w 0x60c0c082b6813f 0x26b405740ab8dfe 0x5b205bc14502b2 0x1c206cc46f0132) (w 0x86c0f141339156 0x5de00b872682b3 0xa2a05bc081016d 0x9b4145417d84de)) (q (w 0xa3c0f383388307 0x1ac42ab419385ba 0xbfc17541ab8bee 0xd3c20d41e78aca) (w 0xdac3c841f1869a 0x5d2104c0f500be 0x2abc0254175830e 0x82e0ee80aa8097))))) (q (q (q (q (w 0x139a0f3c45903cd 0xc3c11b421782de 0x5d210dc339066a 0x5d614d812104d6) (w 0x926018802b015d 0x99e22f83ff0839 0x13d427984b51421 0x9b63138a4f07be)) (q (w 0x2ba137c40113c9 0x1544137427f812a 0xa1e07d872484df 0xa3a146c31b0cc1) (w 0x5b2150c1c91032 0x16d40b842ad88f2 0x48c44889688567 0xb5e03586b485a7))) (q (q (w 0x126a16ec6bb0251 0x232c4e642e98602 0xc0645c854485d7 0x8be189822f066d) (w 0x722181c7790da9 0x1b448084f5013e 0x3e44f1409f8482 0xd9c20c82e88693)) (q (w 0x344065857c85d3 0xd3620087c48697 0x12621a7c2411459 0x22521bcc497117a) (w 0x11605a80b1008a 0x125a1bec4bd12f5 0xfdc215439b89ae 0x114e0d18a068753)))) (q (q (q (w 0x1a8c2aa84e5129d 0xafc2f085870f6e 0x1156291826b0516 0x216225ac3a10971) (w 0xadc26b842311ae 0xaa226dc4990936 0x32c06884530d4e 0x15c0de44e784d6)) (q (w 0x2b2227ec499092e 0x1fda281c5a30ffe 0xca2294c18906be 0x131c4bd43298452) (w 0x123c0fe89de8a5f 0x544016808e8a83 0x11b4241402d82a6 0x23e2b2842f08b2))) (q (q (w 0x6e093801b0245 0x152617082d9132d 0x167c371801b0af9 0x153630086050f36) (w 0x1092144c2e30511 0x1ca21abc35506ae 0xf8c04f417782ee 0x109649e8600813f)) (q (w 0x23222a7c4310a3d 0xac41a455782de 0xbae13582ea8ae3 0xe522bcc1810935) (w 0xfbc4b7439588a2 0xe5622b83948b1b 0x3e0c0800f126d 0x123a231c7c308c5)))))))))) (q (w 0x131c249459f82fe 0x17361fe84108b97 0xc0e36a82f90605 0x24b22fdc1170575) (w 0xc5c23d460d862a 0xd6c258878c8c37 0x60427082bc8c77 0x1e183c2)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,25389877416323669033009156),(5,119860593524869),(7,1753251),(8,119860593524871),(10,119860593524883),(11,16979255381),(13,1261025489527685125),(14,14027366532),(15,10920940892388331790341),(16,1477271948249333768),(18,97019507005258390101475335),(22,8117486230121823289488),(34,62870636630570120156160140),(37,2072663),(38,33853944816841031409844268),(41,13288792199),(44,7305658333200229924999),(46,10330424401798990340103),(48,10920940892388331929607),(52,19647332181198187853430801),(56,117660026478742),(68,16711123008),(70,11363433067675876753413),(71,139102650900633),(72,122055857528847),(73,1153043565163176081),(79,111233277801785856627122193),(80,64987511220506084351533190),(82,1076477970900910213),(85,12282331286),(86,792729751416569992),(91,698140965102223493),(92,155037179535383),(93,124824616366432827151122451),(97,1135022567033569435),(99,11812544675),(108,113812205387921),(126,139104395829424),(127,132505178513540),(128,446469242895869996771437017549746372493318),(132,8191219159922933678222),(133,8191327264454321799303),(137,2292169804549240283969725260963845),(141,117660026478754),(144,1491011),(150,111225344864159680141066285),(153,14362796201),(156,118757524668551),(159,155037515333659),(164,111225344864159681416273961),(165,6235476935654773530676),(170,923346238124015764),(172,860289795288826018),(173,2535563671855448907461402672087084),(174,36875853429412795251048468),(177,999903582626201745),(186,421967749017621098016838501415330152333316),(187,139102583701558),(188,1139518469945229444),(189,120956212314173),(190,1387141674135879699),(193,1387141674538803220),(197,1315075283132653572),(198,1315111018065862660),(201,96725429056282854917668884),(207,810742502202318980),(212,8191178622027722571921),(213,1400689311288639550),(222,819750800968704134),(224,1072075721353374567144484126761),(229,4169256927621164466193),(237,1806001728584532012),(240,1335409),(241,102266259734690),(243,16980123810),(248,188022797295683),(256,8191345249715840270484),(258,130306893258900),(260,423386195876323335),(261,12282355862),(265,14093884496541143916583),(267,1261043631469543441),(269,1000352270494106844473351020576),(273,122058073038998),(275,32039965719555534293139522),(278,1441249191900201020),(279,11806488200064071442464),(282,32039670540121858879045636),(283,14905446628855839596585),(285,11806479219254303899693),(292,936857034120347781),(296,1085481871150817416),(301,1085473625552068770),(307,1540300897656692758),(310,539068416266718458409151141001978421133353),(311,103367843549992908285730835),(319,936828446482432135),(322,1477242804748230673),(323,11437373169107428777991),(324,11363757328498919055401),(326,869295344940499094),(336,257509664014224383754369138696),(342,1157544413997744270),(345,224852342669328),(350,16107552934),(351,38385793119740276307787796),(353,126035017979635242799349786),(355,9298023808193998979227),(357,8191219159922732351630),(359,105015844151461),(360,14094393499),(361,18135916674775919785852948),(363,136349105725449),(366,18135842811238431282331656),(370,32038895677780574549164076),(371,421971238626495623837783361260723659489286),(372,11437409215498043187250),(373,26296424243129542303227924),(374,14429733017),(377,139100905914530),(378,869298644079460514),(384,215418191521255943320585314324),(385,139101174259764),(388,113260906021007),(397,869299743725289634),(398,106115691282594),(399,1153027619290603581),(404,1076465876877131958),(407,138554572636324),(420,14647106643980540108804),(421,15089733919008555704326),(422,1540282755445891091),(423,89464680084040120937947153),(424,4685981958660562739208),(425,887298196832829572),(426,896305396087570564),(427,67103352950414751847989380),(432,1459212463857246212),(434,13691822212),(438,1468220762757849094),(442,16712056958),(444,15973662926),(446,16980517057),(452,15053020595190753755202),(455,13221789828),(456,932334193106534532),(458,14832746659),(461,16174932166),(462,9150274191577006022788),(468,999917328065019987),(469,1153060606586691772),(472,815247201072857241),(473,138554573168781),(476,8191223658023996309654),(479,32039855025580842439712786),(480,1860056472676393039),(482,16174669990),(483,140750441693329),(484,140752254001351),(485,100617260753046),(498,277330608654923736974124138512),(502,3210102794234831904775),(504,1085480221950484616),(514,8191327264454925795460),(515,119861130453138),(528,119998505593084561080893444),(530,1445725307562344510),(531,112710277824657),(532,314470926191642825358326612016),(540,1531276106215890964),(541,9150575955842320924806),(542,38388006882171852031696951),(544,14363025563),(545,16980336855),(550,117661570228367),(553,2150098843603716459575852614696964),(554,2576175538828136249009048058765332),(557,1076474123281416342),(561,32040039506532928642973762),(563,120411020517574),(568,120411020517526),(569,972895730905170070),(573,309519165997544756919495245870),(581,3309667),(596,117661570228361),(597,1139542110049312935),(598,138555311210682),(602,1639371844329447468),(604,1639371844329504812),(605,59543433953165718906863624),(609,945824577910313303324905447468),(610,122060555886739),(614,1135039063399170220),(618,1648379043718479918),(621,1085486819490283686),(623,131957436039342),(627,540419908405385789073630399235132445892629),(638,130854098944168),(639,9445872482560505192610),(641,15827698275141298602004),(642,9445818463005818912936),(643,4612100396326712680473),(646,1927607717301207090),(653,16980582615),(655,16712081624),(656,12282380423),(660,25692699171557229121929221),(663,16980222145),(665,131957435981998),(671,4685981958660562739248),(672,129754453049485),(674,10330568524684251570196),(675,9445872513896922185890),(676,21104029996757999467943174895263260718),(678,8296300305348318085153005750108166),(679,16712081561),(683,11806208974137992618001),(685,16980582641),(687,3210116308882340356121),(689,1085498916467212414),(695,1751936540138848260),(696,76171182140342293685936261),(697,1769950938648330244),(698,1787965337157812228),(699,4612235508165166538772),(700,1622179),(701,1823994134176776196),(702,1842008532686258180),(703,1711458026743873628),(704,15385147558008749203476),(705,1783483730447679532),(706,4612100396326377136148),(707,3547445),(708,1860053722890649650),(709,1873567272162541630),(710,122060287877265),(711,3481873),(712,1769972931565568044),(713,732948758678933967724783665156),(714,31435465893740974772355080),(716,19647332212727234408218646),(719,1933475),(721,3514649),(722,3547417),(723,3219739),(724,3318043),(725,3350811),(729,1261043631469527057),(730,3350817),(731,257506036793989630105254789128),(732,3252517),(735,32039855016569794759639046),(736,19948973304261589440970756),(739,3449129),(740,3481897),(741,139101979836580),(742,1531274456545263635),(743,14352044320389790793794),(744,1261021641035644935),(745,4612172457770383466516),(746,14794766178158820032578),(747,1819512527466643500),(748,1842030525603495980),(749,14942340130748496445506),(751,123616797346970017514979344),(753,8892267487367984693388),(754,4612100396326712680468),(757,12282405037),(758,2548009),(760,11474446838077608960055),(763,3547447),(764,124826092304153396034289690),(765,968378385771675814),(767,15839035461),(773,3547457),(774,1720444884026351671),(776,3252549),(781,21104030014093391368996621587340279863),(782,3481929),(783,10920981424784978264089),(785,3252323),(786,3342435),(787,14610298737421724516418),(788,15053034108739421585474),(789,1878068121400131634),(790,1896082519909613618),(791,1945622115810689074),(792,10330559500991047294984),(794,1535760461839237140),(795,15839297573),(797,114860497212371976095178829),(799,2810153),(801,3449175),(803,3514711),(805,1153060607593504956),(806,1391626030229389320),(809,837764099563708551),(810,9445849976104823808093),(812,567505785891438668),(813,2150158272886700134584116373004294),(815,1080944183911415920),(816,104465886970006),(817,508966136084504593),(818,136354073264332),(819,13289054377),(823,16644825292),(830,3481969),(831,115759333124481663594061846),(834,3121461),(836,10957874945921974403120),(837,9150575965740274655380),(838,1153027619761283225),(841,15384967400829514850324),(842,762659318920820336917485920260),(844,1261030437799796756),(845,869296994543485073),(851,14647012062339038109700),(863,3210116307782828728345),(865,1711436585126035507),(872,129754453123240),(875,13691822245),(876,14429888659),(877,2398355975300804935697),(878,13288464423),(879,1116998822943662096),(880,1396163717401862163),(881,1396149973036507155),(883,1135022567301988507),(884,1343637),(885,13577880060690558484528),(888,16980517045),(913,9445849980507434696856),(917,118759537975432),(928,141303955292224),(930,107764220493956),(932,19647332235249081641074710),(934,792728651904958600),(936,136349240836228),(938,14832746643),(940,208924121587772),(954,1711436584052031547),(963,104465887043734),(964,1720444885033271358),(965,1540282755446382614),(967,115465033918152339079282710),(969,11363577188362718978073),(970,11363577188362450542617),(971,3383639),(972,257517825333517032812936634376),(973,3383607),(974,2547993),(975,18740379584583234373206036),(976,3416445),(977,136353871487108),(978,131401304367238),(979,26297272838392927807021076),(980,1153060609606951132),(982,38388006882169101775986713),(983,112163542253718),(985,1396149973036736534),(986,1531274456680013844),(987,3383679),(989,3121521),(992,37783433354935644885319712),(995,963870936913952918),(996,3416405),(998,3449173),(1000,13154820265),(1001,14093884496543291547703),(1002,3137857),(1005,11363577185613537116185),(1006,4169256928720676110353),(1007,1153060609002799292),(1008,262470492037476332793191841836),(1009,12617949331),(1012,115464222261428487545389103),(1013,138554572898436),(1015,3416373),(1017,15385147574503101579341),(1023,3514709),(1024,309504657153557798708773650454),(1025,16644808910),(1026,118761685827734),(1027,116010759012502),(1030,1391681012522254396),(1031,1343597),(1032,314474552304843223513463930918),(1033,14027432132),(1034,11437553318590417354790),(1035,38388006873149807557795872),(1036,2531625),(1037,118757524570245),(1038,2629929),(1040,120410953179314),(1041,1400688211777126460),(1042,277332120402534598015944507438),(1044,38388006850642805812371511),(1045,3449161),(1046,1724912745834758182),(1048,103366375415956),(1049,138554572898500),(1052,1711436584052072507),(1053,1855551774141546556),(1054,1387141674270367780),(1057,1396149973036736550),(1058,137453047865527),(1059,1400667318371532822),(1063,2040023),(1065,1343557),(1066,1711437685778513980),(1067,132504104657058),(1068,117661570228358),(1069,37783433354950489835978772),(1072,12544200349122673680409),(1073,37783433354935644281241632),(1074,6051203161248875905109),(1075,16711868609),(1076,14020088513050473668653),(1077,3514697),(1079,140750441808034),(1081,26297272802364132197343252),(1082,114860497536637747409420373),(1083,8191178623127905386646),(1085,14020088513049064480837),(1086,277331515939624790701357154348),(1087,10330559509787811454981),(1089,3547433),(1090,15975348768584749072392),(1091,10810300992229699100713),(1092,120958897053836),(1094,103915996954786),(1099,99517749108884),(1100,11363577184513824161817),(1101,98967322140813),(1103,16979959972),(1105,2793753),(1108,1679524),(1109,117660026478743),(1112,32038895686787773938122796),(1113,2039961),(1114,2629913),(1117,1540278906014556182),(1119,936845491127328910),(1120,945856537129287827),(1121,106115557081250),(1122,14020088513050473570349),(1123,122055858217102),(1127,12101573076290661130248),(1129,314474553079809160784370073648),(1130,2040049),(1133,990895283725705364),(1134,12101532530699875459097),(1136,1153054008711544994),(1137,15972491303),(1139,118757524684933),(1142,2040001),(1143,581671),(1147,1122439),(1149,314474553079800153584981114928),(1151,107764019208356),(1153,140750440882237),(1154,100617260548231),(1158,1661885442473639944),(1159,115461406023858),(1160,1085464276951466120),(1161,990895283188695173),(1162,8781650092566125265041),(1163,139101174309026),(1165,1139516821281816738),(1170,1720444885033402430),(1171,11806488233050628382752),(1172,108312969494662),(1173,227056332455986),(1176,15973408943),(1177,16174735535),(1178,1531292598890307652),(1179,14362656902),(1184,140753663410381),(1187,38385793119740276307787798),(1188,108863866339462),(1189,1720444885033402462),(1190,990904630581035153),(1191,14020088513050138124341),(1192,131957436039345),(1193,8191282194922742087814),(1195,132504910069924),(1196,103366241132692),(1197,16174719149),(1198,13289054343),(1199,12148162693),(1200,12544200348022960726041),(1203,12617964804669589348377),(1204,1387141674270367764),(1206,14093884498192558989367),(1208,14020088513049064382509),(1210,103366241099924),(1214,113812205592726),(1215,15385134050509878386741),(1216,1544801748974714930),(1217,13288939655),(1218,122060220809351),(1219,16712081623),(1220,16980517028),(1221,11437553318590417354774),(1222,11437553318590417379350),(1223,93696436884977388666396697),(1224,13577312605488242237457),(1225,1135039063399170237),(1227,2576128491667288936085707345477676),(1228,2576128490155799620174094440783916),(1230,15089819494550180372486),(1231,15237433991081979469849),(1234,14020088513049064284205),(1236,1715907196317302832),(1239,136349710721158),(1240,262463237744553761983627837444),(1241,15973408937),(1246,28412966877248818111520788),(1248,6247145584145743035067464222392326),(1249,129755526832261),(1251,1648379043718479921),(1254,11437373172956055117849),(1255,1949831),(1256,3911155649472792985666),(1258,10330559516384411435016),(1261,13691822229),(1263,129754453082280),(1264,1878219305859563570),(1267,999908531435126919),(1268,1121515618052923526),(1269,118210453495974),(1270,120958896783493),(1271,1319612968828518444),(1272,1711436585126027349),(1273,10920940892388331913241),(1274,936828446616649861),(1275,15384967400829514850329),(1276,1396214294936739878),(1277,1387177408666705956),(1278,12101960385859286278169),(1280,262470492037476332793594388496),(1281,111225861386504544165945392),(1282,12101532530699741241369),(1284,11806425149670295044137),(1285,1711436585126060123),(1286,15089828501747556081668),(1287,1711436585125765173),(1292,32038674249289998237229062),(1294,1477237858758156356),(1295,14905541226988472623148),(1296,15385147574503235821645),(1299,1531274456545263621),(1300,13577312602189103489072),(1301,115465033918169381509677135),(1303,1711436585125773371),(1304,89464680084053315413131272),(1305,14093884496544365289527),(1306,6937425968303602832920809016836116),(1311,14905446623357811671084),(1314,140750441906359),(1319,14610330271413866733609),(1320,119688268305299409180672066),(1323,15237573608719084118071),(1324,2150170653798250262905154383044652),(1325,1135026966690889852),(1326,16174653609),(1333,114859316620739711664037924),(1334,477435990219538476),(1336,14905446628856040955950),(1337,1540278906819895303),(1341,95669055668379),(1342,9335043388883439091857),(1343,105015642783906),(1344,1153027620096778402),(1345,13577880060690558361617),(1347,1324092927747874822),(1348,15089819494548301324294),(1351,14093884496544566591535),(1354,11363685274753373192237),(1355,67133762608537995128238390456628027445),(1356,1139543211775852751),(1363,136351724003460),(1365,131954751422630),(1367,2072825),(1368,136901278269492),(1374,136349710737540),(1376,136354073288849),(1381,11474266673745844420628)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2599016,get4 s2599016 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2599016 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd941d783a50169 0xf261e48858874b 0x12bc1d9817b0a75 0x19b608b81a88c8b) (w 0x19ce21781071009 0x2002343c4470a79 0x112431d468f84d6 0x334069857a8c77)) (q (w 0x125c11284de8d23 0xd5427082258936 0x2752352c1e10722 0x25c46146bb80de) (w 0xd0416783468da7 0x124c0fd88da868f 0x7cc47f46e5840a 0x1bd640988328ddb))) (q (q (w 0x15ca37cc3ff14ad 0x273400246ff8196 0x1614d81210dc2 0x1b863f787a114d5) (w 0xe6a392c4f70919 0x9ac180473186de 0x1cce25f848c8603 0xfe02f803f024d)) (q (w 0x114a029c0531291 0xb1c0ab473585b6 0xe641b042c7829e 0x1d1e17c89928733) (w 0x1d2e2c885ad02e1 0x2aaa3a9c4d102b5 0xd5a105c4230416 0x43e2028115021e)))) (q (q (q (w 0x15c21abc3110e19 0x65c2478491075a 0xd0e4618342880b 0x114a2b8c44105a1) (w 0xc5c172475784e2 0x19fc3c442e5862a 0x238412788c28cff 0x8e427a424f90de)) (q (w 0x23b438d4773893e 0x126402b83c88ef3 0x11040614057892e 0xb4616886e68187) (w 0x1ed21e4c36b1511 0x10aa220c5451146 0x45c0b446e7822e 0xb9618882e48f1b))) (q (q (w 0xe023c8c08b0769 0x1cc13f47ab86da 0x9f408882b68f63 0xe0c1cc83808223) (w 0x1a6c46188888733 0x8a426f424d849a 0x1ef618883368f73 0xc601883af06c9)) (q (w 0x5621d7c0d10dfd 0x71a0acc2c503ea 0x52611f81490dba 0x50c15d830902c9) (w 0xb1414942bb84f6 0x3043c342c584ea 0x1e1a05fc0bf058a 0xb241668831017a))))) (q (q (q (q (w 0x2fe13a80bf0a2a 0x123c10180e1052d 0x9d40db81e30332 0xada060c0bf0026) (w 0x2f60608275017a 0x225c0f1810d0795 0x9d400980bf017a 0x78c203890e8027)) (q (w 0x1ba42608393052e 0x1c0ce848f10b2 0x133417881e2817b 0x1ba41b18897052e) (w 0x67405e8491091e 0x24c40c081bb06aa 0x4c13a8499092e 0x2fe13a8520817b))) (q (q (w 0x30627b85190ea1 0xe441a98225091a 0x2f400980bf06aa 0x1bca05fc27512be) (w 0x123c162c4f70a32 0x2fc0bf81e10dde 0x1a9432f40bd817a 0x167c1628498817f)) (q (w 0x6060c081e10dde 0x1332162c37312b9 0x123c00582f109ae 0xd44948363052e) (w 0x30432f42cd86a6 0x1244246819d0d4a 0x17ac0f18821059a 0x126c24b8579036e)))) (q (q (q (w 0x2f4162801304ea 0xf142a184cc8183 0x100c0f18515036e 0xd8c14b800b1042) (w 0x674248848f0dd2 0x4c13a85eb06aa 0x2f4060836f058a 0x78437740138302)) (q (w 0x2c1b185ca817b 0xfbc05940c1833a 0x6741b1849283c3 0xb1644189f284eb) (w 0xb360a2846902cd 0xbc6256839309bd 0xd4e3818a310ed1 0x24121c8c0e9017d))) (q (q (w 0x3841c841198232 0x1b1400b86c681c3 0x1d8400b876a8723 0xccc54785488797) (w 0x191c3058a210d5e 0x100e29186490c82 0x13fa167c27b059d 0x223217cc2f90aca)) (q (w 0x1ba44ba8499035e 0x9e435244df832a 0x13de14c819d0526 0x121227fc50b14e5) (w 0x2a1c154452187e6 0xd9c0a44543854e 0x14ea0a4c06f0706 0x15e6170833303d6)))))) (q (q (q (q (q (w 0x8563c482151295 0xaaa2cfc6350825 0xfe407b85cb908e 0x18d60a1816a8bd7) (w 0x1e3232fc24d0169 0x7c421046a58642 0x1a611e806883e3 0x9b2210c0d70a51)) (q (w 0x35438e426d893e 0x7ec0ab45298d9a 0xb1a0fdc89b058e 0x12121d9c3b3040a) (w 0x13f236ec45108d2 0x86628084990432 0x2fa377c3e707b1 0x5140a086ff8016))) (q (q (w 0x1f440ca838e8f0f 0x111c22f843c871f 0xac27c81d48f1b 0x6541c784df091e) (w 0x10dc29e44df8fa2 0x2140a944f98a4a 0xc8c18e88c30f7f 0x1f1622884828f87)) (q (w 0x6740ca801d0431 0x296200ec48d091e 0x259c4e6841d077a 0x86607b879b0f2e) (w 0x1f2e03180d30249 0x142414e857908a5 0x118a3e7c27304e2 0x1f3c15544398872)))) (q (q (q (w 0xa6c0908311054e 0x9ec52e81e28f9f 0xa9c481828a8fa3 0x1f1c39747d784d6) (w 0x1bdc45986cd01ee 0x263237bc76d0e12 0x14a638e85291596 0x1d043c28405071e)) (q (w 0x138403885190e5e 0x1d8c45986cd0e12 0x1df2038c76d0dee 0x1cba038c07111aa) (w 0x1014455838f0a52 0x3b4384811d0ec6 0x1e142b3874100e2 0x1b32038c76d0a32))) (q (q (w 0x1c642780711166 0x14a60b782430f79 0x2c237bc8ef0835 0x55c0b082d5045a) (w 0xfbc043842708ae 0x3240b78a5b0d6e 0x1514093846908de 0x1bc4cf86010b36)) (q (w 0xc4445986cd01ee 0x8b6038845d0f0a 0x126c04a81b90595 0xd9c35b894900a6) (w 0x191c093896702de 0x3dc195829b0b46 0x12642678a3280a7 0xaac28481a10c8f))))) (q (q (q (q (w 0x14c2fa86af054e 0x1bc1fc80f70622 0x147421886cd0ec6 0x1e141168071037e) (w 0x8b631f81c680a7 0x14e029884f0ed9 0x18fe30f85ed0555 0x2ac2029c0530111)) (q (w 0x1c26029872f0026 0x1c7622f84610b7d 0xb344a881e114b5 0x6ec02880550932) (w 0x1cbc11289e90952 0x1412028c42d00a6 0xfcc36e8a5b097e 0x1c40df80510ace))) (q (q (w 0xd92028c7090502 0x26446a88330492 0x1adc028838b07d2 0x14645986cd02de) (w 0x7fc0cf803303f5 0xd642228491091a 0x16743e484130f6a 0x22419580510252)) (q (w 0xfe4038806f037e 0x354140842d0eda 0x1d8c38488b30d9a 0x216411240518a3a) (w 0x1c60d984da80a7 0x1faa044c0510f01 0x8944a4838b000e 0x7ee0c2885283c3)))) (q (q (q (w 0x123c0188191058d 0x26f2124c3b3091a 0xb3656587a705d2 0x16fa174c405071d) (w 0x105420883fb07fa 0x111c22483e48767 0x12a64cb894a87cb 0xb6418789a9145d)) (q (w 0x8ac114816a89b7 0x126c24c80c30a66 0x1c6411f863f0342 0xc4407b8535082e) (w 0x2ac438f87ad08ba 0x235438687790e1e 0xb6413887488187 0x9607b802482d7))) (q (q (w 0xec01e85eb01b5 0xc07b81270246 0x10c45d40018002 0x1e6c3cb82ab054e) (w 0x76c2cb80010b36 0x9411d83370466 0x2862000c0f702d6 0x9619b80038466)) (q (w 0x1e6c30482ab0476 0x5ac38b859b0b46 0xee55887790e1e 0x1e6c002837b0295) (w 0x1bf400183370c02 0x6c091812702d6 0x30c38b80010076 0x1c3c170870d01ee))))))) (q (q (q (q (q (q (w 0xa9a001cab10ef2 0x163cd87971176 0xc00286010049 0x30c38b800102d6) (w 0x1c3c170870d01ee 0x1c4a001cab10ef2 0x166411985d70d22 0x5ac38882e10006)) (q (w 0x1c5c000803b0246 0x1c3407b8ab10186 0xe22001c7790e1e 0x1e8425883bd09f2) (w 0x15343e0899f000a 0xcd428486010c06 0x1c5c00080030e92 0x1de43878ab10e22))) (q (q (w 0x2862000c70d01ee 0x1e6c3db82ab151e 0xd9c4c140038a46 0xfe4201841f0037) (w 0x1c4438b87ad0e26 0x30c37e870d01ee 0x963bc870f1562 0xfe43d68403083d)) (q (w 0xf24092403b81ee 0xec31d837b0712 0x118422f87130296 0x3dc38887170f5a) (w 0x2ac406186fd0e1a 0x43bc870f0662 0x6319859b0d2e 0xc38983f914e5)))) (q (q (q (w 0xb8438f80010f2e 0x1c3407b871705b2 0x1de43878ab10186 0xdac510865a8003) (w 0xaac2f585ef1596 0x105c38889370342 0x118438b80f70a46 0x1c3c55887ad08be)) (q (w 0x20ea001c70d0ef2 0x9400d84eb000a 0x1c3407b85230006 0x30c37e814b0002) (w 0x1c4c38f8ab10e2e 0x190c37b81c68003 0x1e2435886ab1106 0x14ec27181488007))) (q (q (w 0x20ac2e3867d0aaa 0x181430387b70f42 0x8fc19986010c06 0x148c24f87790e1e) (w 0x614010401b9562 0x171c0e389f30342 0x1652010c06f1056 0x15240ad83df06b6)) (q (w 0xb8401086ab151e 0x14fc001801b05b2 0x2ac438887170a46 0x1c3c11f871307f2) (w 0x1c7c037849f0ef2 0x46a001c8b30d7a 0xc37e801b8daa 0x105c45986bd0002))))) (q (q (q (q (w 0x6c1ab871e8003 0x420b87790e1e 0x1b442a080448007 0x12bc35983db091e) (w 0x8fc278899109e6 0x106a00dc6fd093e 0x15441b381a1045a 0x133c1ba84970932)) (q (w 0x4010867b0036 0x127c3bc870f047e 0x1bf445986bd00de 0x638983f90006) (w 0x600088d50e31 0x6000884f0e29 0x178a001c3a70929 0xac4e1401b810a))) (q (q (w 0x9625987728043 0xe1201dc3670751 0x3cc2e8404380ca 0x14ec0f484f0808b) (w 0x6000871a80cb 0x2562061c39f10f5 0x36e191831d05ea 0xb0a08dc57504d9)) (q (w 0x5262958271062a 0x2b20a5c4ff050d 0x21f2056c8c3049a 0xccc4a783c309ca) (w 0x180c35187890aaa 0x17843f785870f6e 0x76e19188c282d7 0x1d5a114c0130001)))) (q (q (q (w 0x3dc3eb422d84e6 0x5a41ea81648467 0x12402382b882cb 0x1c9c1fc859e808f) (w 0x9b616f80c906b2 0x894075800d13d1 0x20cc1c5851d0862 0x1ca439788d504da)) (q (w 0xcc0c288ed0e42 0x5dc37481950002 0x13f429981e0801b 0x5da136c5170ace) (w 0x3fa0bbc51d085a 0x6744ef4037806e 0x20cc2668365091e 0x7740dc88590716))) (q (q (w 0x3fe27e8499092e 0x27a4115805502d9 0x6e61e785330f72 0x3fc28c847903c2) (w 0x10b40bb88d50457 0xe3c12442f58a3a 0x15a423e8405001a 0xbd428e842d02ee)) (q (w 0x86a006c8d50a32 0x1c20bbc22f14e2 0x146427d80c70fa2 0x13344ef40719266) (w 0x199c1058132818f 0x1472099c1b30a3a 0x1c029407180e2 0x20cc0ff819f0716)))))) (q (q (q (q (q (w 0x5b2029c48d0922 0x2a105c2b1055e 0x14244a7421b86c6 0x82e1058514855f) (w 0x240ef8407095a 0xf441e68365018e 0x27a4029838b0726 0x12640dd84970026)) (q (w 0x101c10541bb8a3a 0x1fac0ef800905e2 0xe4c1e983d7018e 0x126c11281b70716) (w 0xeb406341b78026 0x6dc29981dd13be 0x14a0dbc01300a6 0x7744ef80c7075a))) (q (q (w 0x213c0db81ba80a7 0x23bc1c040c7801a 0x27dc2e2861906a6 0x1da4381849f00de) (w 0x276c22c8156836f 0xc40db82d50756 0xa3a0dbc75b06b2 0x17143f7845902f6)) (q (w 0x61444d80330392 0x127c0db849102f2 0x8fc3ad80d500de 0x1ce43b487030d8e) (w 0x31c218804b0aba 0x4c000884f0a3a 0xe6a063c00d11da 0x114431a800b07a2)))) (q (q (q (w 0x78c53f82c708ea 0x13040bf889b0066 0x123424887450e66 0x156c49988ed0026) (w 0x123c01b85048067 0x156c00982c6806f 0x130425f89db0062 0x5e60098567006e)) (q (w 0x5ee298843f0a29 0x101c42282c90299 0x242b8817902f6 0x78c4ed836504f6) (w 0x3c01b84c1097e 0x4c21685670062 0x147447680331266 0x4ca004c00d018e))) (q (q (w 0x3400489b300e2 0x904344834e8013 0x3e1f78488801b 0xa2a009c2e10bb1) (w 0x11440054033855e 0x5c174403788ae 0x1c63b786fb09be 0xb7c3a185690465)) (q (w 0x140c2fa85e90f2a 0x10c436780f701aa 0x1c400080170112 0x1c628e876f0012) (w 0x127c0e481fb0f31 0x1c2c3bf823f00de 0x107c324888300e2 0x1dbc00480f707f2))))) (q (q (q (q (w 0x1ccc2b18374818f 0x15c40aa413386b2 0x158c0f1888d0e66 0x111402b895b09b2) (w 0xfcc36e8133081e 0x85c2b380c90d72 0x19043e486fb0a8a 0xfe420f86490b4a)) (q (w 0x1c4385876f01ee 0x196202bc0c70012 0x282a063c449088e 0xefc2dd89f3031a) (w 0x3343488377046e 0x1104207883901a6 0x1f243d085c9018e 0xa6c090859d0b42))) (q (q (w 0x5c04483f90eee 0x7820aac36b06d2 0x2414d840f0266 0x1c43b7801707f2) (w 0xcb422982aa8267 0x1a8441c84f912e2 0x4cc31e87ff0bee 0x197423284350a4a)) (q (w 0x15140668a89018e 0x4840aa87cb024e 0x5c04487770536 0xd9c00480f70502) (w 0xda4038870b00de 0x31e02b876f06d6 0x103c0998435077d 0x1514066857514a2)))) (q (q (q (w 0x19042d287c90f96 0xdac063878b0c92 0x3dc02b836706d2 0xfe43bb829b0242) (w 0x1c2c3b780170112 0x1b3a02bc00900e2 0x15e28e80570862 0x15e02b88ed0e85)) (q (w 0x61c22484470431 0x1aec18084410b36 0x2241fc829b0242 0x31e06a80f7002e) (w 0x43b787770d9e 0x24038870b00ae 0x9b428f80528267 0x4cc004829b0862))) (q (q (w 0x1dbc00b807100ae 0x191a029c765109e 0x204434b81a10f6e 0x1b2202bc52310aa) (w 0x4ce459807191aa 0x23b402b84450491 0xb7c004826b0a6a 0x15e00080c900a6)) (q (w 0x14c02b831108a9 0x416f800909c2 0x138429a82e90266 0x22cc36040578266) (w 0xe4202bc8ed00ae 0x213c02b80511166 0x267452883b280af 0x1f244bf86250c46)))))))) (q (q (q (q (q (q (q (w 0x8aa099c29b0242 0x2414d851d085a 0x21f202bc4e100ae 0x1c20aac82503ae) (w 0x8b4155405780ae 0x1c614d8121054e 0x15e02b851b0721 0x7020bcc5370cc5)) (q (w 0xf0c0aa417b84d6 0x25b42aa84370746 0x1ac442a8759129e 0x484291817b0d46) (w 0x15a0aac2df0536 0xb8c39a40579166 0x11ca0bdc29b0242 0x13ec05a41b7820e))) (q (q (w 0x55618881548377 0x12420e0c2930001 0x1e843e4880f10ea 0x55629a815483af) (w 0xde01b875506a9 0x166c2fb87cb0f9d 0x1432486010d2e 0xfe418880f712ce)) (q (w 0x4600886fe83f7 0x82e22b875508a2 0x1faa008c0150021 0x265a00ac0ff014a) (w 0x6e407f40a586b6 0x157423c82e903c2 0x2414d88d50a32 0x1474216851d0002)))) (q (q (q (w 0x17443f89b081ff 0x1694493822f0dc6 0xa6c090860b0bee 0x12cc361405d8622) (w 0x11ea0dcc2a700e2 0x186c2aa41e189a2 0x48435086af0a72 0x1ffc30685230536)) (q (w 0x14a10bc6330f6e 0x86626780090c1a 0x8ae2fa85a30249 0x1a9c154879d0d75) (w 0xa6c090858308a6 0x17c44c6422d84d6 0x1a8c2bc422f8a46 0x1fbc2c3816b0c06))) (q (q (w 0x4843ca8449088e 0xc4429182df0536 0x1d9c283805302d7 0x3fc0048aaf0eda) (w 0x23b439c875b00ae 0x1a144b44233909e 0x15a454042498a76 0x3fc16a82df0e76)) (q (w 0xaa401f85c084db 0x1a8c06585f70b4a 0x1c1413687590492 0xa6c09084a703b2) (w 0x2407b8aaf04d6 0xfe02b823301fe 0x1c040ecc0d50599 0x8cc07b80ff04d6))))) (q (q (q (q (w 0x762145c00900ae 0x16420ecc0f704d6 0x1edc4b4821905c6 0x48c2ce859b0fde) (w 0xe42a185bd075e 0x68410889370932 0xa6c09089cd0552 0x3dc20b80ff04d6)) (q (w 0x86600480570466 0x3fc16f88ed0e6d 0x7940c2832e8527 0x32c14989c1107a) (w 0x168c093812300be 0x8642f785f50fde 0x9ac14d812103b2 0x138400480f7155e))) (q (q (w 0x17e07f80570466 0xfc13680d10491 0x3fc00484a1094e 0x2f4145805f00ae) (w 0x4fc05d403f89c2 0x6240ba81f10802 0x175c27385a90602 0x1e5c14d81210b06)) (q (w 0x3dc3cd82a90346 0xfe43ae405f84d6 0x8cc07f826b1256 0x1be422540bb8012) (w 0x15d42bd86510916 0x62429e84b10196 0x149c3c98a0f05a6 0x2ec02f82db13f6)))) (q (q (q (w 0x1e843cd8289050e 0x49c2ce859b0fde 0xa6c090803f00de 0x15c11980f704d6) (w 0x89a01fc0ff0012 0x295c1cc83ff06d2 0x15ec2b7848b0c1e 0x62429e84b10196)) (q (w 0x149c3c98a0f12d2 0xa1c02f82db13f6 0x1e843cd861d0512 0x16742cd85a10fde) (w 0x1bc135829b0242 0xe841b040bb893e 0x187433e828509ea 0x48e12083e3093e))) (q (q (w 0x283c29e84b10895 0xb6c0b981230d3e 0x183c52b83ff0a4e 0x15bc2d686510916) (w 0xc341d785750af6 0x4843cd89cd050e 0x3dc35d826b0536 0x2ec2a280d10196)) (q (w 0x107424589808247 0xdac1ff84f90af6 0x183c32783990896 0x13b40e3413f8a7a) (w 0x15bc1b581a711ba 0x185c50784b1027e 0x149c09186970b86 0x9ac14d812105b6)))))) (q (q (q (q (q (w 0x3dc35d849f00de 0x2ec2a280d10196 0x15d41b583988247 0x185c0e38a4f0c22) (w 0x48402f84530b86 0x17e24f806f0536 0x61c144881913e5 0x17a09fc49f0472)) (q (w 0x151406886bb0196 0x3dc09f80bb0246 0x614180405f84d6 0x543ae88a901aa) (w 0x2414d81bf00be 0x8cc20b8aaf00ae 0x5601f80ff09c2 0x15c13686bf0eb9))) (q (q (w 0x1c1407f80090466 0x1394411403f817a 0xb7c4a3898f045e 0x29b202fc52301ee) (w 0x143417182db062e 0xfe428186bf10e6 0x148c07b826b01aa 0x3fc00480530e6e)) (q (w 0x14a05dc0570466 0xfc47680bb00be 0x138407f8009002a 0x2abc04480570466) (w 0xfe5578050802b 0x1461718a950a75 0x169432087ff1469 0xfe4317862b0a1a)))) (q (q (q (w 0x9ac252875d01aa 0x8cc07f800901ee 0x31c3af405f80ae 0x8cc02b800901fe) (w 0x5401f852300be 0x19d402885de80bf 0x271c0b787ef0f42 0x1a3c2f78461041e)) (q (w 0xc444c787ad045e 0x23b439e82df128e 0x3fc13588d500be 0x148c00a800901ee) (w 0x15c1198053007e 0x5629188628013 0x3a01fc3110d1d 0xbdc000400f88ae))) (q (q (w 0x15e004870680a7 0x202fc0e50001 0xacc1c440bb84f2 0x22fc0af87c2817b) (w 0xe12072c31d04b2 0x2061c0c307be 0xa4400040ff831e 0x4fe14a80008247)) (q (w 0x20afc2970001 0xa04075418f8532 0x3a6074800081d7 0x206fc0df0001) (w 0x9dc00040e781ce 0x7c6177800083b3 0x20cac1950001 0x67400041998332))))) (q (q (q (q (w 0x67e140819e833b 0x210cc3050001 0x225c0004227911a 0x96636c80008467) (w 0x2136c4ab0001 0x1bc4000427792be 0xa163f1800084f3 0xb1a143c3b10001)) (q (w 0x1d1c00042818502 0xa2e17c80008513 0x213ac2750001 0x38400040c18182) (w 0xa4627b800081c3 0x200ec01d0001 0x256c00040db81b6 0xa4e00487608003))) (q (q (w 0x15543c483c308c5 0x1bb419f42958a46 0xe0a146c28d05f6 0xa3a14bc1c711c6) (w 0x8ac1544299830e 0x236068808c8457 0x7c60ec81f102bd 0xcda009c2d90025)) (q (w 0x15ea048c0a90122 0x632030c45300c2 0xca054c4b313de 0x1d82019c7ef0f42) (w 0x5c044418d8a9e 0xac6004873e855f 0xace2ba85af02e5 0x1d32163c9af0261)))) (q (q (q (w 0x77e0ef86b50dbe 0x14f44a783a30971 0x243b542cd85be 0xbbe08b872c85d3) (w 0xba2178c0d50b65 0x11bc04942f5802e 0xe4428d86ca8127 0x23c17a829285ef)) (q (w 0x1bcc0f3408f85ee 0x246c18e897c83cf 0x10ac287854705fa 0x1f5a17ac46b0aca) (w 0x16742cd87ef0f36 0x15c17a80ed0d76 0x245c04780d50aca 0x241e586f306de))) (q (q (w 0x24332408f8526 0x44227864a85eb 0x23c2b282ff0a5e 0xc0c145401186fa) (w 0x219c3b040118022 0x48403085d6811f 0x84c42140618536 0x84e18b879b0f6e)) (q (w 0x15c03d80750ea1 0xe4c1c683f48517 0xbe6292868685ef 0x2e005821b12ad) (w 0x28844bf82f913a1 0xfe416f85230f42 0xf84053837e85fb 0x16bc31385bf02e2))))))) (q (q (q (q (q (q (w 0x1f4c1a4845f0832 0xcd4199898d14e6 0x17bc30c86410d52 0x35c06782fd0c06) (w 0x20a429183f905be 0x253c2bc84b4814f 0x180c35186690826 0x1fbc2c385cf0ffe)) (q (w 0x115422384490bd2 0x20a405385e512d2 0x29e1fc82df0a46 0x15a067c19500ad) (w 0x6740c740d783aa 0x2ec09f40e781ce 0xab409c40df81be 0x2fc0f181030136))) (q (q (w 0x5fc073819901b6 0x7040ec83470176 0x7640e040db831e 0x63c06d856b068e) (w 0x1dc02b40db80a6 0x36e02f80da80ef 0x1eca073c1d100ad 0x21c13f41038356)) (q (w 0x29fc0d480470cde 0xfcc37980950036 0x4fe00487508273 0xda0bfc10d1181) (w 0x12840264037872a 0x65621e82ae809b 0xaba0ccc4a31049 0x134c0f041ab9052)))) (q (q (q (w 0xce16f803283a3 0xaea054c4a10151 0x148c3f441d5864a 0x5d60c4817483c3) (w 0x15a13fc5350c89 0x95402b425384a6 0x95e12b805684ab 0x15a07fc0ff00ad)) (q (w 0x97c02b4247848e 0x986130805684bf 0x15a131c26300ad 0x1f402b424b8496) (w 0x1ee03d805680fb 0x15a03ac07500ad 0x6bc02b41ad835a 0x6d60da8056835f))) (q (q (w 0x15a0d9c1b300ad 0x65c02b41918322 0x6c60d88056832f 0x15a0e7c1cf00ad) (w 0x74c02b41cd839a 0x6f60df81bc80af 0x1fa0cfc1bf033d 0x33c248407f837e)) (q (w 0x74e0d9849a837f 0x2442156c2610689 0x4fa15dc08104c6 0x732014c0290222) (w 0x1ec05a41118322 0x15ea041c08304aa 0x1dc217ec6910b9a 0x92c0f142ff8012))))) (q (q (q (q (w 0x154330425784ae 0x1560e9831b10b2 0x74e35a82d7119d 0x7f4017c02f033d) (w 0x1fa0cfc493076a 0x11b41dc41fd804e 0x1cac023813e8603 0x19e03381c6808f)) (q (w 0xf601e80410249 0x15a020c1970399 0x15e15c82b7059e 0x29e18880a7055d) (w 0x5040a18653027d 0x60a15bc16902da 0xe8c026418385b6 0xc0e16c874a859f))) (q (q (w 0xa3a02bc05701cd 0x62415040e78c9a 0x3fc06b406380c6 0x1260d6804903c6) (w 0x1b5a07fc1af0789 0x95c246898901fa 0x6043ef87a90592 0x1240e740fd897a)) (q (w 0x13240c8848e8093 0x73e03e813e835b 0x7fc06b407780ee 0x1ec05741f983f2) (w 0x16e433540af8102 0x73c06b418b8316 0xa1c0f8824b0092 0x12606780df00be)))) (q (q (q (w 0xbd206fc18b0599 0x9c4161418b8132 0x169c2c8813d0a4e 0xca09ec2450bba) (w 0x63a0e7c183009a 0x124437483ad1326 0x2d20ffc0cf091e 0x63a122c08504aa)) (q (w 0x124437483ad0512 0x162125c0cf091e 0xdcc0da8075022a 0x187c077817a80b3) (w 0x1a9c527417b8d76 0xa6c09086bb02f6 0x3a4489815e82f7 0x9560708290836b))) (q (q (w 0x289a143c1d91041 0xf74012401f803e 0x11e47380468513 0x132148c0990415) (w 0x13629e853b0892 0x2fa150c2db0ee9 0x206a03ac07500f6 0x644103407d80fa)) (q (w 0xfc40c580b2817f 0x2cc1f582f48167 0x27aa059c26307e2 0xbc249418b8366) (w 0xbe0ab80310dca 0x1dea103c0090f05 0x2439642c38012 0xb36288854a8593)))))) (q (q (q (q (q (w 0x29fc0f1827b0569 0x22d42ab427b8302 0xd7c06f430585e2 0x1a4c304819301bf) (w 0x16742d187ef0f42 0xcd216ec2f105ba 0xfbc17a430d884a 0x604176431b87d2)) (q (w 0x250454c82f485db 0x1ea4296856108da 0x7cc1d243238ac2 0x227c24686b50336) (w 0xad40fe830b0db6 0x1324166802f0232 0x1b2c08b80ab060e 0x884194849c8233))) (q (q (w 0x59c0b682cb0286 0x11b408a809506e6 0xd40a080ea8337 0x21c0cf802f02a6) (w 0x7f44fa402f898e 0x137422d8a7d0f46 0xbd41b7809907b2 0x1ad4560819b005e)) (q (w 0xc4415f86db05aa 0x11b422181190e5a 0x1dec11f832b01aa 0xbe0c086cb0646) (w 0xd600484450526 0x182429482ef0121 0x2462d085a30b1e 0x2bc3d188c7027d)))) (q (q (q (w 0x9140f140af88da 0x54c0a0814300ea 0x26417982f5010e 0x16456080af012e) (w 0x24203ac1810886 0x5bc12182f107c6 0x11b403a86b505ae 0xc8c01a80758ef6)) (q (w 0x243658293088a 0x2444010807e806b 0x97404284c1012a 0x1cb41f9866d0036) (w 0x11b4182816b0d6a 0xb7c14986cb0ee2 0x60400480350f02 0x53c4ed86f48043))) (q (q (w 0x2b0404283ef028a 0x88c13d83050d6a 0xb7c2368117090a 0x8fc15f872d0f02) (w 0x1114010877b0ada 0x1b2c14980d50656 0x2401a878105be 0xb5c0b782dc8043)) (q (w 0x24616f80d50d6a 0xf9204bc16b0e59 0x1aa41bf85590776 0x17fc16f89f70c32) (w 0xc2c1018501099e 0x9f40a085fb02a6 0xa402d813f06ce 0x91404180850936))))) (q (q (q (q (w 0x1d3c3b8866d0366 0x98c1f980a308da 0x1384222809100b2 0xa4c01a87810a46) (w 0x60401080090d96 0xa4c3658771012e 0xa600480350f02 0x2140c886e9029d)) (q (w 0x1cb4560866d028a 0x12140e5816b0d6a 0x3543b8844508da 0x1e0416f86cb0526) (w 0xa42b6877b0042 0x6041958009006a 0x8617680090f06 0x1f82014c56101f9))) (q (q (w 0xd64b4818305c6 0x266202cc2e30531 0x20e169879f05c6 0x1efa048c181049d) (w 0x279c373409785f6 0x179c30e81d28147 0x230c0ed879502c6 0x2be0c089ed05aa)) (q (w 0x8aa07ec5b90d29 0x684041817300d6 0xe2424d86a70b6a 0x3541db836f14a2) (w 0x1ae1358449088e 0x254a041c38b0fd5 0x50404bc301012e 0x20c1128373027e)))) (q (q (q (w 0xfd410d80028107 0x2b40a9400385ee 0x2b04040807b028a 0xe0c081970006) (w 0x78c16a8247067d 0x12bc2658249063a 0x5143c3821b0f22 0x25c0c080070286)) (q (w 0x89400184810846 0x148c3a7877100d6 0x1e0c3b080d50f02 0x1114010873f03ce) (w 0xe0c08019000e 0x1cb400187a30105 0x1cfc0f384450316 0x11b40c086cb0042))) (q (q (w 0x10e1af80428007 0xbec04e80eb0d15 0xef44868a2880d7 0x168c35d407b88c6) (w 0x294401a86a70bd2 0x111c06a84d309a2 0x1ec46940358892 0x20e24f824107c6)) (q (w 0x39419f86d30161 0x2ba04bc181049a 0x11fc233814506ce 0x20404b83c71582) (w 0x6401a80830d6a 0x1d3c3b88445082e 0x79c3c08449088e 0x127c03780210e7e))))))))) (q (q (q (q (q (q (q (q (w 0x14dc00640ad8302 0x20c01a818900c6 0x111c06a824107c6 0x3624f806f0892) (w 0x25c0728085056d 0x3435a83c708fe 0x105c05687a3021e 0x1b2c3a78771088a)) (q (w 0xc3bd81e70f02 0x360c080210e7e 0x61c3f781830fc1 0x35435d85b70b3a) (w 0x187414b403580de 0x134c3a940978b92 0x220c108861e815b 0x13cc21486831162))) (q (q (w 0x179c4628183015a 0xf8c03d80970d3e 0x1dc435a87a50482 0x111c06a85230e9e) (w 0x1ee24f806f0892 0xbec34580270cbd 0x19b404080d91582 0x111420b800700f6)) (q (w 0xc840b681e70f02 0x1cfc3528145022e 0x1e0c0872d0042 0x1c15b806b027d) (w 0x45c352816d0282 0xc3bd84450642 0x3439680210e7e 0xe0c087610d96)))) (q (q (q (w 0x1e0c0802b0519 0x62429b817d0af9 0x724278815b034a 0x19f402c81830c3e) (w 0x16742d087ef0b92 0xe2424f806f01aa 0x1e0a006c449088e 0x215a001c46d0006)) (q (w 0x15ac04840278302 0x8439f800300d7 0x1cb2001c2ed0012 0x20344b440218316) (w 0x60453d802c80f7 0xb6c1718582805b 0x2be06a87608123 0x1054048835f01f9))) (q (q (w 0x166c3f787c90426 0x148c06a807b0b3a 0x10541af82fc81cb 0x17a410987ff0bae) (w 0x1f6a075c0d50bc2 0x39402280eb0aee 0x35403d82db05c6 0x1cfc0f387810a46)) (q (w 0x1b2c00187710e9e 0x1cfc3c180210ec2 0x10441fe822c8043 0x1fbc3e48213011a) (w 0x9ac06a859d0b36 0xb9c2f6817a80f7 0x3bc07587db011a 0x9ac03d86bb008a))))) (q (q (q (q (w 0x3542c282e305b6 0x18dc44c40458a46 0x14e42858359095e 0x1f243d08411082a) (w 0x148c06a859d0fde 0x28c050407b8006 0x12ec376408d82da 0x21dc1f1808d07ee)) (q (w 0x5b434d821d0dbe 0x60435281430642 0xfec0e88082811b 0x1bac04b40838962) (w 0x20c20886390cfa 0x127c12083e311f6 0x4fc00380b48107 0x19b404280951582))) (q (q (w 0x51404680830d6a 0xc84352816d0282 0x1d3c3b8841708da 0x60424f81e70f02) (w 0x1cb403d86bb01da 0x1bc3a78771008a 0x3542c282db0ef6 0x1e043b080030d96)) (q (w 0x1cfc010878303ce 0x860c081e2800f 0x21ba022c1810639 0x604113407b8302) (w 0x2360c088c28107 0x802050c18104b5 0x60443b40a38302 0x3960c081a8816b)))) (q (q (q (w 0x197a075c181021d 0x6040ac40fd8302 0x45e0c081da821f 0x12208cc181056d) (w 0x60402a40498302 0x54e0c0834280ab 0x1a0acc18104ad 0x1b2a003c73f00d6)) (q (w 0x1d84003845900ea 0x141c3b040758f06 0x1d40bdc78102d7 0x1d636580070006) (w 0xc0bd84590051 0xa603a86cb000e 0x11643b0802f0f05 0x5aa014c029000e))) (q (q (w 0x1e0400386cb0006 0x1141a040038052 0x1ec1238253011a 0x4d406e8076800f) (w 0x21c07e4029826e 0x464129833e805f 0x1ee267809680eb 0xe00482ed0005)) (q (w 0x17a402880ad0951 0xc5428186a10d5e 0x157c06a8449062e 0x1dec3b8874f0ec2) (w 0x1e0c0f387810a46 0xc3b580f704d6 0x15207ec73f0d96 0xaf424c81dd09ba)))))) (q (q (q (q (q (w 0x1cb400180558366 0xf2a07ec73f01fa 0x134c006417b8006 0x112424f86bb006a) (w 0x5e40314035888e 0x3d40788a0d0b7e 0xe2406a8241006a 0x1bc24f8351088e)) (q (w 0x8c400640358892 0x60c02c80ad02b6 0x3606a859d0fde 0xd400681730d31) (w 0x112422385d50b62 0x1dc43a7876101aa 0x1e0c0bd878106a2 0xc3bd849f0ed6))) (q (q (w 0x3636580fd00de 0xc3b5804b0f01 0x1c8c007866e806b 0x35421981cb0d6a) (w 0x14d42b684450ec2 0x1b2c00182df0656 0x363bd800d006a 0x1d82025c66f0901)) (q (w 0x14f434e87cd10c2 0x3436580030ed6 0x18e3c180350a46 0x3dc18b81a30c7d) (w 0x127c0e440ad8462 0x162402a828300de 0x85c10686230e5a 0xf0449287e10c4e)))) (q (q (q (w 0x12c40e888830f6e 0x1ed442d863d0c66 0xb8c3b080d507f2 0x1dc43a7806305b6) (w 0x34001876b0d96 0x1e0c01a85230ef6 0x169c09d40558e7e 0xb0407b83190bfa)) (q (w 0x99c1a68789042a 0x1a5c3cb87b70bf2 0x1dac1ff845f0a46 0x278404840638006) (w 0x40c13383170c82 0x117c291826b01ee 0x854458409187fe 0x3c622f87b70f12))) (q (q (w 0x3c431989610ec1 0xa8429e89a50122 0x34365877100c6 0xffc3c180350a46) (w 0x156001876b00aa 0x1b2c01a800d02d5 0x7d445f400d80aa 0x15ac130831e80ab)) (q (w 0x17a406389cd0f2a 0x1dc439685030bea 0x1b2c06a873f001a 0x1e2a031c0030ed6) (w 0x1f243cb84110caa 0xab435d859d0b36 0xfe403183210ad6 0x343b5876101aa))))) (q (q (q (q (w 0x18e36580030e7e 0x752048c08d067d 0x994050814302ca 0x24cc2b581530642) (w 0x3b407b872d0642 0x1b2c001876b00c6 0x1e0a031c73f001a 0x1dac39680f7007e)) (q (w 0x18c01a86cb0006 0x18a40f585d8807f 0xc9c4be40a18672 0x1b2c0578128818f) (w 0x249c0f080a081e3 0x1edc30488550a76 0x16742cd85a30f42 0x1d3c291846101e2))) (q (q (w 0xb7c001876b0ee2 0x2d2050c063006a 0x3c61228251154e 0x16c16b82bb07e6) (w 0x1b2c01f87830142 0x4f201fc45d001a 0x1fbc3d080cb00a2 0x8bc2f782eb041e)) (q (w 0x3dc4c78311128e 0x14629182df04d6 0x176207ac0af0d95 0x60c31481ef03c2) (w 0x160401987b70c12 0x16742cd85a30fde 0x39e16f812501ce 0x2643aa84330901)))) (q (q (q (w 0x39412288bf0516 0x3d407380ed01fb 0x117c23080510e5a 0x13843b587710e9e) (w 0xfcc22e80350006 0xfc0b786b504c6 0x40e00680630d96 0x16c39682bb01e1)) (q (w 0x1e0c22f810300a2 0xfc0b786b507e6 0x1b2c001876b0ee2 0xd4031800d09c2) (w 0x1e44332403f88ba 0x8140a7802b028a 0x244440181fd00fe 0x97445f80850132))) (q (q (w 0x3b4072813900a3 0x55439680f501ce 0x2840b786b507e6 0x1dac3b8874f08c2) (w 0xd4001800d09c2 0xfc365806f08ba 0xb3a01fc78300c6 0x160401986090326)) (q (w 0x4a42ce85a30fde 0xc3c057807f85be 0x34270830d0626 0xd401f852305be) (w 0xaea050c0630d96 0x39e0868aa70516 0x1a4c14781ef01bd 0xb7c3f787a10066))))))) (q (q (q (q (q (q (w 0x28ac0cc894a81bf 0x180c32086a903c2 0x3c406480de81e3 0x1d840b583f9088e) (w 0x21c0588161029e 0x11bc3378803072e 0xfcc13180e701fa 0x1cb4050816f0d6a)) (q (w 0x1dac3a785230f5a 0x1b2c001800d09c2 0xfc031803505be 0xe1c26a40a18f06) (w 0x1edc370844b1296 0x18043018187096e 0x8dc0bb8a1f002a 0xd2c2bd86710cae))) (q (q (w 0x35406880cb075e 0xc34189830f00fe 0x5629182df0412 0x1641d18215039d) (w 0x1fbc2c080330f6e 0xce16f859d0b36 0x4e405583f300a1 0x2bc019812480a3)) (q (w 0x5bc35a805101da 0x1d3c3d6872d002a 0x34270876b0ee2 0xfc01a86cb0006) (w 0x563c180630142 0x914073846901c9 0x1dac3d6872d0166 0xfc03180350006)))) (q (q (q (w 0xb5c1f9806f00b6 0x1e0c00686cb002a 0x23143dd8024801b 0x2914346808c802b) (w 0xce0228118804b 0x7240e381a302e9 0xd624f806d0482 0x2fa01fc0790739)) (q (w 0x45c022833b028e 0x442028c16d02ce 0x23403a80450676 0x11202cc04f0136) (w 0x1640b6805103f2 0x11607189af0256 0x55c04582530059 0x35c12f8247067a))) (q (q (w 0x1140988abd032e 0x11e423e84c500ee 0x1e39f800d000e 0x34014807d1579) (w 0x29c3c14007800e 0x514051402d8ec2 0x1dc43a7802c808b 0xb6006811d0ed6)) (q (w 0x1e39680070006 0x4c44d781b100ad 0x146003800d020a 0x4bc0bf81b3100d) (w 0x414014805100ee 0x162a003c00d000e 0xd4400a89990266 0x148c24f806d07c6))))) (q (q (q (q (w 0xa60ca844707f2 0xe5c014802f0d69 0x1174337847708ea 0x79c3c087710e9e) (w 0x1cb413583f907da 0xa600380030ed6 0x1c41c184190f11 0x4cc2f786190d52)) (q (w 0x127c03683e306a2 0xfe421083ed0a46 0x9bc01a402f84d6 0x190433c831509e6) (w 0x4cc01785ef0b8a 0x148c12083e3002a 0xd4413583f907da 0xa442624015893e))) (q (q (w 0x504213866f02ce 0x16c00a86b5007e 0x1dec003800d0ee2 0xbe001876b0e5a) (w 0x77a00ac06d0029 0xa40718033012a 0x3409b8131058e 0x1e043b080150d6a)) (q (w 0x1dac003872d03ce 0xba014c7710006 0x1ad40148073135e 0x79c3c08761002a) (w 0x1c006876b0ee2 0xa63bd872d0006 0xa439f80a70ec1 0x1dac3b8874f0f06)))) (q (q (q (w 0xc396800d023a 0x45c0b1808c8053 0x2dc213814d0cde 0x1ad407180790102) (w 0x1dc455e8761002a 0x1cb400180070ed6 0x1e0c0f38781001a 0x1cb200ac0290ef6)) (q (w 0x5439f8003005a 0x19bc0228664802b 0x29c035873e8053 0x4743b8874f0f06) (w 0x1d843968015001a 0x10ea00ac0030ed6 0x2d4048804f03ee 0x11e4111816d011a))) (q (q (w 0x41419080250572 0x9a4311815c805b 0x26bc2f2890514a2 0x343b8874f0192) (w 0x1dac15782df07f2 0xbe42ed402f8006 0x18e43568a970c76 0xce16f86070d3e)) (q (w 0x1b41f18a83012d 0xd633e823f093e 0x12140b080550501 0xfbc2138087129a) (w 0x1ad4049802f0052 0x8fc29f8033006a 0x414016873f0ada 0x127c00a87710e9e)))))) (q (q (q (q (q (w 0xabc3c18523002e 0x1dac3b080070ef6 0x362014c00d0006 0x182c35a8a090616) (w 0x215401986a3006a 0xedc012873f05be 0xa4222820b08fa 0xabc3c187710e9e)) (q (w 0xc3b580070ef6 0x540068761020a 0xc8406e8046804b 0x121a014c105026a) (w 0x3c33787c51582 0x14fc01980350d6a 0xa439f856d047e 0x1dc43a78783004a))) (q (q (w 0x1dec24f8015001a 0x1d841578017000e 0x2492007c0030ed6 0x9744884017899e) (w 0x1314072803f010a 0x6c0724025820a 0x200c082866f0132 0x43c0ab402988ae)) (q (w 0xbc28087af03ee 0x1e04291839b0982 0x9c39f87830796 0xc00a800d020a) (w 0x135c1f383b70716 0x24cc05a8761001e 0x540068105001e 0xccc3ea8924805b)))) (q (q (q (w 0x1134184849a805f 0x133c017830b02da 0x8f416f802d06f2 0xf2c3c086b5020a) (w 0x3c013873f0006 0x540068783000e 0x1aa43d0804c805b 0xbc4a58313061e)) (q (w 0xde401084cf03ca 0x11bc0ea87611266 0x148c16f84e108ba 0x1e0435a8105047a) (w 0x9c39f80030796 0x343c18007001e 0xc3c0524033802a 0x78419984c3081e))) (q (q (w 0x182c3db87cd03ca 0x1a5c34e83f9016a 0x1d841db80c70d46 0xb4222880310aa) (w 0x1ad411e81050066 0x138400387710e9e 0x1e04291876b05be 0x1cfc3c180030796)) (q (w 0x3400a800f004e 0xa040b0801a800f 0x21c3d889af084e 0x5401380250cde) (w 0xfcc001800d0796 0xfcc014800f000e 0x3400a800f000e 0x63436240038012))))) (q (q (q (q (w 0x360f4812c800f 0x1ac422484470529 0x561b781b6801f 0x8400dc003050d) (w 0x9e03d8606804b 0xaaa014c0030091 0x28fa002c00511c6 0x296415582a70346)) (q (w 0xd7414d81210bb6 0xb6133878f00e2 0x63a019c7a10afd 0x27e201ac00310ca) (w 0xc0eb815f0bde 0xb5401a403f8dd2 0x96201ac523102e 0x1c3af40458006))) (q (q (w 0x11e0018122800f 0x57a024c0030381 0xc0c7404d8006 0x14600180ba809f) (w 0x67202ac00303b1 0xc10c40578006 0x16e001808280b3 0x9b2029c00300a5)) (q (w 0xc13b40638006 0x1ce001827880db 0xa1203ac0030b25 0xc17240778006) (w 0x1ee001827480f3 0x8ca03ec0030181 0xc114407f8006 0x76001801c8103)))) (q (q (q (w 0x17a000c0030001 0xc070405f8006 0x21600180e88107 0x2a2043c00303e1) (w 0xc0df408b8006 0x24600180ce811b 0x7fa049c00301b5 0xc12540978006)) (q (w 0x26e00182548133 0x2a001c0030369 0x11b423880eb00ae 0x2e398842f020e) (w 0x54409f80c505a1 0x8402d80550006 0x424d83c506e6 0x2741b886ee8007))) (q (q (w 0x54204ec46f09ae 0x1364010805b0ae2 0x16e000880306f2 0x8840b680ed0b95) (w 0xd9c1e881a1037a 0x11bc1cd809d0932 0xfe402f805b09ae 0x153c01487830622)) (q (w 0x1c00582e90016 0x1e049854f0e7e 0xb0c00380090d95 0x2e3d08578800f) (w 0xbd2014c5230065 0x123c01084bf0036 0x244000873101fe 0x261c03987808037)))))))) (q (q (q (q (q (q (w 0xdcc042813e8067 0x172001c49b0006 0x1ac4354860b0016 0x11242918311052a) (w 0x1c944e7400b888e 0x1b4209813f06b2 0x205408f82690a16 0x17dc3e481a10556)) (q (w 0x1ac435480030a42 0xa5423680450d6a 0x1124223800b02de 0xc4429a84170242) (w 0x1d8439888030ee2 0x273a005c9870066 0x17409f86b1002e 0xb54170805700ee))) (q (q (w 0x5e1888817006a 0x7447b80310375 0x1b4257813f091a 0x205408f82690ba6) (w 0x70a00ec3110556 0x172429e81850662 0x17bc2f987a10052 0xfcc29081a1003a)) (q (w 0x11b402286b50006 0x1bc005801702de 0x1d843b887311006 0xcc29a89870a46) (w 0x261c3c180070036 0x2e03980888007 0x8401581af0081 0x12fc043836502b2)))) (q (q (q (w 0x4247808d0dd2 0x135c48a40018122 0xfcc2c6804b1006 0x1eb41b386b508ba) (w 0x10cc0fd80f700d2 0x4743b087710ed6 0x2c00080090622 0x610380070006)) (q (w 0x6000806b0561 0x11c04185131309 0x41614003809e 0x9a402640018592) (w 0x16ac05c898a800f 0xe2413882d90292 0x11ec032400b8fc2 0x154026401782b6))) (q (q (w 0x9417a401b8042 0x125c24c836f035e 0x18c0d7801a803b 0xaf410f81cc8037) (w 0x1e040d6801d0036 0xd9401586e9109e 0x1384048848f075a 0x3a00dc08d0002)) (q (w 0xc4440a803f0bee 0x6843b087710e7e 0x77403f82bd04d2 0x6c29a84cd1326) (w 0x264247808d075a 0x484048884f0dd2 0x3e20b800109c2 0x54075847100f9))))) (q (q (q (q (w 0x6e217810708da 0x42405881470091 0x25408a851302ce 0x110c04d831b130a) (w 0x76236800109c2 0x68c54785091029 0x863db879b0622 0x24044801b0d95)) (q (w 0x27cc40e85288037 0xc00e81850d6a 0x11b424f832b00b2 0x3c000823f09c2) (w 0xe00d80890012 0x18c200dc3dd1405 0x4439f401d81de 0xe00480030112))) (q (q (w 0x10e406986a70371 0x21a431d815b0b06 0x1eaa008c7c90f42 0x4c01181a70c2a) (w 0x8ec0e4861f00c2 0x180c2e286191412 0x24944b684d10022 0x1e6c3db80210dc6)) (q (w 0x127c291823f0622 0x56c00f401180de 0x187c00d81a308a6 0x18cc33b823b003a) (w 0x44300859b0b86 0x1bc24f823f0622 0x120c08580368023 0x10bc02f8673002a)))) (q (q (q (w 0x138c013401388da 0xb6426d8a09005e 0x4c365806f0022 0xa4c24f80090ada) (w 0xcac188823f05fe 0x3c20b84e10242 0x4600080030a6a 0x27b413f807b0f0d)) (q (w 0xdbc01b8083027e 0x4e029804506e6 0x4a00ac08f0e6d 0x1274000801b89c2) (w 0x1a00fc1a1099e 0x324316818500a6 0x10e411a89f30916 0xd7c1ad84e90af6))) (q (q (w 0x1f3441583810706 0x484351869d1106 0x1bc3b88001093e 0x4c003c0930d96) (w 0x133c268849d06ce 0x138437189250f12 0x540008523082e 0x1cfc04986cb0006)) (q (w 0x1edc3cd80090022 0x4e00781a70342 0xc00085230035 0x127400480110e7e) (w 0x18b200dc1a1099e 0xe04348840b0916 0x1a742d2882b024a 0x12741b3801b0d46)))))) (q (q (q (q (w 0xc2918121099e 0x1bc00a8001093e 0x4439f80930d96 0x3c0d381a10012) (w 0x6e009829d0546 0x10e41ee83bd11b9 0x16843e4861d0c76 0x1bc24f81250b3a)) (q (w 0x162420485388047 0x1a44229848b0966 0x69c01180d3019a 0x49c04f82b2804b) (w 0x20ac33e801d0f96 0x1a7434f85a51106 0x6c2a980250d46 0x4c18a82a3053a))) (q (q (w 0x148c20b8121034e 0x1dc4000849f0006 0x24c365806f002a 0x3c00480110e7e) (w 0x13a402140138f6e 0x18e4441861d0c3e 0x127c1af84130c7a 0x294425985388037)) (q (w 0x962bd85750bae 0x1a00dc0d30035 0x15cc012861306da 0x3cc28582710036) (w 0x2a3c15582a509a2 0x48437189250f12 0x4291800f082e 0x24c36587710006)))) (q (q (w 0x4400a80090e7e 0x1e00987b70f36 0x26141688051027d 0x1e8c1fb8169004f) (w 0x6e00480190036 0xa607780f30049 0x104430f823902b5 0x16742d087c90b92)) (q (w 0x4fa015c06f024a 0x14c022804d00ae 0x9401c802b0192 0xaa4134850b04e6) (w 0x1dc400081210052 0x14c0930d96 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1491056),(1,968373983966625847),(2,124833028928440706441601046),(3,15237978978868055752759),(4,249),(5,38093843211326643285699623509914927502147763683372),(6,13577312605488242204717),(7,968373983966060584),(8,968373983966142519),(9,15237978978868055695399),(10,14429093952),(11,2329668603827992445039622046626998169484784363094411788334),(13,343041516294377518742842234716414401519621),(14,10330559517483923038216),(15,940899416740956231553208148007),(16,124826276857147680226664489),(17,4237311747681774477238044446525837111124475924),(18,34712057849260425024288184236479630463060286685188),(19,9298158930478484381828),(20,19084289755641456206495185139645094566198265550242406969163780),(22,34897165440675494535217801353504874643675773476886),(23,38388006954214600984723504),(29,999917324843245639),(30,1261046930004410375),(33,12101532533449325486085),(51,10920940892388331929605),(56,767554863178799545422083964932),(58,89471284018418509091504132),(60,4685950410921437749292),(64,183),(68,2064508),(69,37783101318042068376133636),(73,1581209),(75,16913399848),(79,111233277801785856627122193),(86,38387564128768541961035801),(94,262470492037476332791513939984),(97,940933566386332928226974343176),(128,446469242895869996771437017549746372493318),(137,2292169804549240283969725260963845),(141,4103509998749526093514718898381470790441811972),(144,1491011),(165,12618969110134265290759),(173,2535563671855448907461402672087084),(213,4685864854624353656887),(261,16107937998),(282,32039670540121858879045636),(307,1540300897656692758),(324,13577366650331360239657),(354,15975348768584749056025),(356,1490998),(380,1711436583985127484),(385,2535563663392082582316176009003024),(424,4685981958660562739208),(485,16980574422),(540,6896281737245057883437319374520340),(553,2150098843603716459575852614696964),(573,309519165997544756919495245870),(581,3309667),(676,21104029996757999467943174895263260718),(697,1769950938648330244),(701,1823994134176776196),(708,1860053722890649650),(722,3547417),(732,3252517),(735,32039855016569794759639046),(763,3547447),(774,1720444884026351671),(782,3481929),(783,10920981424784978264089),(785,3252323),(789,1878068121400131634),(797,14021056788619625930829),(830,3481969),(831,38388006882169101574660118),(910,314468810017979611403778146310),(966,4686035994709265653815),(971,3383639),(973,3383607),(976,3416445),(977,136353871487108),(982,38388006882169101775986713),(987,3383679),(997,10330559509787341668357),(998,3449173),(1001,14093884496543291547703),(1006,4169256928720676110353),(1017,15385147574503101579341),(1045,3449161),(1046,1724912745834758182),(1076,14020088513050473668653),(1077,3514697),(1089,3547433),(1090,15975348768584749072392),(1091,10810300992229699100713),(1134,12101532530699875459097),(1170,1720444885033402430),(1178,1531292598890307652),(1272,1711436585126027349),(1278,12101960385859286278169),(1280,262470492037476332793594388496),(1282,12101532530699741241369),(1284,11806425149670295044137),(1294,1477237858758156356),(1319,14610330271413866733609)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2599016 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (w 0x187c015c88700e9 0x6c01486a31106 0xc291853509a2 0x543b88001093e) (w 0x1cfc04986cb00de 0x242368011001e 0xc5418580130f36 0x221200dc007062e)) (q (w 0x104c311863d149e 0xfdc01340318b12 0x8c0b4829f0062 0x641af80d30f46) (w 0x127c29a84170242 0x1b2c03780150ee2 0x44007873f0126 0xc2c009800908da))) (q (q (w 0x6c2a98007062a 0x400185230f6e 0x71404584ee8033 0x188443588830d02) (w 0xa41ee83bd0706 0x1bc00a849f0032 0x4439f80930d96 0x4c3cd8009001e)) (q (w 0x154c0038317062a 0xc29187b70036 0xf7c21c40198002 0xd7c0698043143a) (w 0x187c52785b900ea 0x1a7444187cd1056 0x6c2a980190d46 0x1edc0098007062a)))) (q (q (q (w 0xc29184170242 0x543b88001093e 0x1cfc04986cb00de 0x1e00780090022) (w 0x105449a83dd002d 0x4e1af80d30086 0x4c22982890049 0x5e0d181a7093e)) (q (w 0x34c1c0803b0825 0xf744fe401986be 0x18ac1fb82350856 0x3b400c857b0916) (w 0x1ac435485f7054e 0x1bc24f8523124a 0x7c00b8271062a 0x11b43b88121034e))) (q (q (w 0x166c00e86770c66 0x1c34b86170186 0x1bc00180150a46 0x4439f80930d96) (w 0x3c000849f0012 0x16fc206803c802f 0x27c429c8a0511ba 0x148c26884e509d2)) (q (w 0x4c0154019893e 0x187c118806f093e 0xc54416860c8027 0x187c00c801304e2) (w 0x18cc33b801d002e 0x1a5c2cd85c30c2e 0x24c365806f000e 0x5400487710e7e))))) (q (q (q (q (w 0x3c00185230022 0x25a001c0010242 0xc00084e10796 0x1ad41f4820a800f) (w 0x1f7422e84870906 0xcac18887ad0ada 0x3dc08e843309c2 0x3e3b583cb0112)) (q (w 0x1daa003c009000d 0x1c7420740118006 0x1edc01087d302b6 0x3ec0d5852307f2) (w 0x4e17082d901f2 0x16b40d180670ae5 0xcdc04f81710606 0x18042e186170cee))) (q (q (w 0x411f849f0242 0x1874080401585c2 0x18e422f84190e3a 0x543db80130fa6) (w 0xc4429187710242 0x22400380010356 0x24c39f80030796 0x3e407d87610d96)) (q (w 0xbe400540138022 0x1e6c3d087f310d2 0xbc300860309a6 0x8fc18885231412) (w 0x18ec04f80bc8017 0x185c3198677066e 0x48430086970b86 0x56000823f093e)))) (q (q (q (w 0xb40ad81130a91 0x1e5c3db802100e2 0x19fc22f80150f36 0x2c16c82e10026) (w 0x24c39f83110356 0x1dc4365808907f2 0x48400883cb0ec2 0x4003849f0006)) (q (w 0x49c04f8a008017 0x185c31986770c76 0x48434b859b0b86 0x4e0378001093e) (w 0x1edc49284cf0009 0x19fc22f80130f36 0x1dc4037835101ee 0xf2c3b08089001e))) (q (q (w 0x1c24f800b0022 0x1a0a002c0030002 0x8e400681ed058a 0x46a006c49f00f2) (w 0x169433e801d0f96 0x3429d86a30d3e 0x1074133855108f6 0x2b43cd87970296)) (q (w 0x1bc1a8852301ee 0x3618a83f9093e 0x14006878d0025 0xd443b08771001e) (w 0x4407b83cb0112 0xc090800b00de 0x240008007093e 0x20416480090f06)))))) (w 0x0 0x0 0x0 0x0))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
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
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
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
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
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
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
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
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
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
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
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
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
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
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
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
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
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
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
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
  have u48 := (R u112 Z2435 112)
  have u50 := (R u114 Z2541 114)
  have u51 := (R u115 Z2594 115)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have u113 := (R u121 (R u115 (R u114 Z2516 114) 115) 121)
  have good : Claims4 f s2599016 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u85 Z1110 85),(R u57 Z2080 57),Z3614⟩,⟨(R u78 Z284 78),Z1288,(R u112 (R Z2483 u80 80) 112),Z3831⟩,⟨Z541,(R u78 Z1543 78),(R Z2908 u116 116),(R Z4023 u106 106)⟩,⟨(R u85 (R u65 Z868 65) 85),(R (R u36 Z1842 36) u44 44),Z3331,(R Z4165 u60 60)⟩⟩,⟨⟨(R u1 Z44 1),(R u85 Z1166 85),(R (R Z2195 u44 44) u59 59),Z3660⟩,⟨(R Z349 u69 69),Z1355,(R u37 (R u21 Z2710 21) 37),Z3878⟩,⟨Z576,(R u79 Z1585 79),Z3105,Z4050⟩,⟨Z936,(R u37 Z1911 37),Z3436,Z936⟩⟩,⟨⟨(R u1 Z103 1),Z1201,(R u101 Z2320 101),Z3718⟩,⟨(R u65 Z447 65),(R u21 Z1461 21),(R u114 Z2792 114),Z3925⟩,⟨(R u79 (R u78 Z645 78) 79),(R (R Z1655 u80 80) u92 92),Z3186,Z4077⟩,⟨Z990,(R u37 Z1971 37),Z3505,Z990⟩⟩,⟨⟨(R u36 Z151 36),Z1226,Z2399,Z3767⟩,⟨(R u78 Z491 78),Z1515,Z2859,Z3991⟩,⟨(R u79 Z765 79),(R Z1737 u50 50),(R u112 Z3304 112),(R (R Z4121 u60 60) u106 106)⟩,⟨(R u85 Z1065 85),(R u36 Z2024 36),Z3563,(R u85 Z1065 85)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1129,Z2124,Z3618⟩,⟨(R u78 Z290 78),(R (R Z1310 u28 28) u58 58),(R u112 (R Z2487 u80 80) 112),Z3837⟩,⟨Z546,Z1548,(R u57 Z2925 57),Z4032⟩,⟨Z897,(R u37 (R Z1888 u5 5) 37),Z3341,Z897⟩⟩,⟨⟨(R u65 Z64 65),(R u85 Z1170 85),(R Z2221 u123 123),Z3666⟩,⟨Z378,(R (R Z1365 u28 28) u59 59),(R u101 (R u85 Z2736 85) 101),Z3882⟩,⟨(R (R Z591 u28 28) u44 44),(R Z1601 u127 127),(R u57 Z3117 57),Z4055⟩,⟨(R Z959 u51 51),(R u101 Z1935 101),Z3447,(R Z959 u51 51)⟩⟩,⟨⟨(R u65 Z117 65),Z1214,Z2346,Z3724⟩,⟨Z459,(R u85 Z1482 85),(R u114 Z2797 114),Z3936⟩,⟨(R u78 Z703 78),Z1659,(R Z3207 u122 122),Z4092⟩,⟨(R Z1015 u28 28),(R u101 Z1985 101),Z3512,(R Z1015 u28 28)⟩⟩,⟨⟨Z158,Z1235,(R u112 (R u79 Z2412 79) 112),Z3810⟩,⟨(R u78 Z502 78),Z1527,Z2869,Z4006⟩,⟨(R (R u79 Z773 79) u80 80),(R u36 Z1770 36),(R u112 Z3309 112),Z4129⟩,⟨(R u21 Z1078 21),(R u112 Z2046 112),Z3569,(R u21 Z1078 21)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u21 Z1140 21),(R (R Z2140 u44 44) u58 58),Z3635⟩,⟨Z300,(R (R Z1336 u92 92) u122 122),(R (R (R u114 (R Z2591 u113 113) 114) u116 116) u122 122),Z3861⟩,⟨Z554,Z1560,(R u121 Z2941 121),Z4036⟩,⟨(R u114 Z922 114),(R u101 Z1894 101),Z3401,(R u114 Z922 114)⟩⟩,⟨⟨(R u65 Z68 65),Z1189,(R u112 Z2268 112),Z3689⟩,⟨(R Z403 u80 80),Z1381,Z2767,Z3886⟩,⟨(R (R Z612 u80 80) u92 92),Z1620,(R u121 Z3150 121),(R Z4064 u127 127)⟩,⟨Z970,(R u101 Z1940 101),Z3472,Z970⟩⟩,⟨⟨(R u65 Z127 65),Z1218,(R u112 (R u78 Z2359 78) 112),Z3745⟩,⟨Z473,(R u85 Z1493 85),Z2814,Z3981⟩,⟨(R (R u78 Z720 78) u80 80),(R u37 (R u1 Z1678 1) 37),Z3231,(R Z4098 u60 60)⟩,⟨(R (R Z1039 u92 92) u116 116),(R u101 Z1997 101),Z3519,(R (R Z1039 u92 92) u116 116)⟩⟩,⟨⟨Z162,(R u57 Z1248 57),(R u79 Z2421 79),Z3820⟩,⟨Z516,Z1533,(R Z2881 u64 64),(R Z4011 u60 60)⟩,⟨(R (R (R Z799 u14 14) u15 15) u48 48),(R u115 Z1810 115),Z3318,(R Z4156 u60 60)⟩,⟨(R u21 Z1085 21),Z2053,Z3575,(R u21 Z1085 21)⟩⟩⟩,⟨⟨⟨Z35,(R u85 Z1156 85),Z2188,Z3653⟩,⟨(R u79 Z335 79),(R (R Z1340 u92 92) u122 122),(R (R (R u115 (R Z2642 u113 113) 115) u116 116) u123 123),Z3874⟩,⟨Z558,(R Z1574 u15 15),(R (R (R (R Z3100 u92 92) u116 116) u122 122) u123 123),Z4046⟩,⟨(R u114 Z927 114),(R u37 Z1906 37),Z3424,(R u114 Z927 114)⟩⟩,⟨⟨Z88,Z1195,(R u37 Z2287 37),Z3712⟩,⟨(R u1 Z417 1),(R (R Z1392 u92 92) u123 123),(R Z2776 u50 50),(R Z3917 u127 127)⟩,⟨(R (R Z617 u80 80) u92 92),(R (R Z1632 u28 28) u64 64),(R (R Z3179 u58 58) u64 64),Z4069⟩,⟨(R u115 Z981 115),(R u37 Z1959 37),Z3491,(R u115 Z981 115)⟩⟩,⟨⟨Z139,Z1222,(R u112 (R u78 Z2371 78) 112),Z3752⟩,⟨(R Z480 u14 14),Z1504,(R u115 Z2839 115),Z3986⟩,⟨(R u79 Z761 79),Z1712,(R (R Z3236 u59 59) u64 64),(R Z4102 u127 127)⟩,⟨(R u21 Z1052 21),Z2009,Z3525,(R u21 Z1052 21)⟩⟩,⟨⟨Z178,(R u121 Z1271 121),(R u112 Z2467 112),Z3827⟩,⟨Z528,Z1539,Z2889,(R Z4015 u127 127)⟩,⟨(R u21 (R u1 Z842 1) 21),(R u36 Z1822 36),Z3323,(R Z4161 u127 127)⟩,⟨(R u85 Z1106 85),(R u57 Z2067 57),Z3591,(R u85 Z1106 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u85 Z1111 85),(R u121 Z2102 121),Z3615⟩,⟨Z285,Z1293,(R u112 (R Z2484 u80 80) 112),Z3832⟩,⟨(R u79 Z543 79),Z1544,Z2909,Z4024⟩,⟨(R u85 (R u65 Z873 65) 85),(R (R u36 Z1843 36) u44 44),Z3333,(R (R Z4166 u60 60) u127 127)⟩⟩,⟨⟨(R u1 Z45 1),(R u85 Z1167 85),Z2205,Z3661⟩,⟨Z353,Z1358,(R u37 (R u21 Z2716 21) 37),Z3879⟩,⟨(R (R Z588 u28 28) u44 44),(R u79 Z1587 79),(R u57 Z3106 57),Z4051⟩,⟨Z941,(R u37 Z1913 37),Z3437,Z941⟩⟩,⟨⟨(R u1 Z104 1),Z1202,Z2325,Z3719⟩,⟨(R u65 Z449 65),Z1470,Z2793,Z3926⟩,⟨(R u79 (R u78 Z647 78) 79),(R Z1656 u80 80),Z3193,(R Z4078 u127 127)⟩,⟨(R Z1010 u28 28),(R u37 Z1972 37),Z3508,(R Z1010 u28 28)⟩⟩,⟨⟨Z155,Z1227,(R (R Z2404 u15 15) u48 48),Z3769⟩,⟨(R u78 Z496 78),Z1518,Z2862,Z3992⟩,⟨(R u79 Z766 79),(R u114 Z1757 114),Z3305,(R Z4122 u106 106)⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u36 Z2030 36),Z3564,(R u85 (R Z1075 u69 69) 85)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u21 Z1130 21),Z2126,Z3619⟩,⟨(R u78 Z291 78),(R (R Z1311 u28 28) u58 58),(R (R Z2511 u50 50) u51 51),Z3840⟩,⟨Z547,Z1553,(R u57 Z2928 57),(R Z4033 u127 127)⟩,⟨(R Z906 u50 50),(R u101 Z1889 101),Z3351,(R Z906 u50 50)⟩⟩,⟨⟨(R u65 Z65 65),(R u85 Z1171 85),(R Z2222 u123 123),Z3668⟩,⟨Z392,(R (R Z1366 u28 28) u59 59),(R u101 (R u85 Z2742 85) 101),Z3883⟩,⟨Z595,Z1606,(R u57 Z3118 57),Z4061⟩,⟨Z967,(R u101 Z1936 101),Z3449,Z967⟩⟩,⟨⟨(R u65 Z118 65),Z1215,(R (R Z2351 u14 14) u48 48),Z3733⟩,⟨Z462,(R u85 Z1487 85),(R u114 Z2798 114),(R Z3937 u60 60)⟩,⟨(R u78 Z716 78),(R u37 (R u1 Z1666 1) 37),(R Z3209 u122 122),Z4095⟩,⟨Z1021,(R u101 Z1986 101),Z3514,Z1021⟩⟩,⟨⟨(R u36 Z159 36),(R u57 Z1239 57),(R u112 Z2413 112),Z3813⟩,⟨(R Z509 u106 106),(R u78 Z1529 78),Z2872,Z4008⟩,⟨(R (R u79 Z774 79) u80 80),(R u36 Z1774 36),(R u112 Z3310 112),(R Z4130 u60 60)⟩,⟨(R u21 Z1080 21),Z2047,Z3570,(R u21 Z1080 21)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u21 Z1142 21),(R (R Z2141 u44 44) u58 58),Z3644⟩,⟨(R (R Z322 u5 5) u15 15),(R (R Z1337 u92 92) u122 122),(R (R u114 (R Z2592 u113 113) 114) u122 122),Z3866⟩,⟨(R u79 Z555 79),Z1562,(R u121 Z2944 121),(R Z4039 u106 106)⟩,⟨Z923,(R u101 Z1895 101),Z3412,Z923⟩⟩,⟨⟨(R u65 Z69 65),Z1191,(R (R Z2273 u100 100) u106 106),Z3707⟩,⟨(R Z404 u80 80),(R (R Z1389 u92 92) u123 123),Z2768,Z3901⟩,⟨(R Z613 u80 80),(R (R Z1628 u28 28) u64 64),(R Z3155 u127 127),Z4065⟩,⟨(R u115 Z971 115),(R u101 Z1941 101),Z3473,(R u115 Z971 115)⟩⟩,⟨⟨(R u65 Z128 65),Z1219,(R u78 Z2365 78),Z3746⟩,⟨Z474,Z1496,Z2815,Z3983⟩,⟨(R (R u78 Z721 78) u80 80),(R u101 (R u65 Z1692 65) 101),(R (R Z3232 u59 59) u64 64),Z4099⟩,⟨(R (R Z1040 u92 92) u116 116),(R u101 Z1998 101),Z3521,(R (R Z1040 u92 92) u116 116)⟩⟩,⟨⟨Z172,(R u57 Z1251 57),(R u79 Z2426 79),Z3823⟩,⟨Z520,(R u78 Z1536 78),(R Z2884 u64 64),(R Z4012 u60 60)⟩,⟨(R (R (R Z801 u14 14) u15 15) u48 48),(R u115 Z1811 115),Z3319,(R Z4157 u60 60)⟩,⟨(R u85 Z1103 85),(R u112 Z2057 112),Z3577,(R u85 Z1103 85)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u85 Z1157 85),(R (R Z2191 u44 44) u59 59),Z3654⟩,⟨(R u79 Z343 79),Z1341,(R (R (R u115 (R Z2644 u113 113) 115) u116 116) u123 123),Z3875⟩,⟨Z562,Z1580,(R (R (R Z3101 u92 92) u122 122) u123 123),(R Z4047 u60 60)⟩,⟨(R u114 Z928 114),(R u37 Z1907 37),Z3432,(R u114 Z928 114)⟩⟩,⟨⟨(R u1 Z91 1),Z1197,(R u37 Z2291 37),Z3713⟩,⟨Z429,(R Z1393 u123 123),(R Z2778 u50 50),Z3920⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),Z1641,(R (R Z3180 u58 58) u64 64),Z4073⟩,⟨(R u115 Z982 115),(R u37 Z1960 37),Z3495,(R u115 Z982 115)⟩⟩,⟨⟨Z141,Z1223,(R u78 Z2375 78),Z3756⟩,⟨(R Z484 u14 14),Z1507,Z2842,Z3987⟩,⟨(R u79 Z762 79),(R u36 Z1723 36),Z3301,(R Z4114 u106 106)⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2011,Z3540,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨Z179,(R u121 Z1274 121),(R u112 Z2469 112),Z3828⟩,⟨Z532,(R u78 Z1540 78),Z2894,(R Z4016 u127 127)⟩,⟨(R u21 (R u1 Z847 1) 21),(R u36 Z1828 36),Z3325,(R Z4162 u60 60)⟩,⟨(R u85 Z1107 85),(R u57 Z2070 57),Z3598,(R u85 Z1107 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u85 Z1112 85),(R u121 Z2106 121),Z3616⟩,⟨(R u78 Z287 78),Z1294,(R u112 (R Z2485 u80 80) 112),Z3833⟩,⟨(R u79 Z544 79),(R u78 Z1545 78),(R Z2911 u116 116),Z4028⟩,⟨Z883,(R (R u36 Z1844 36) u44 44),Z3337,(R Z4167 u127 127)⟩⟩,⟨⟨(R u65 Z62 65),(R u85 Z1168 85),(R Z2217 u123 123),Z3663⟩,⟨Z358,(R (R Z1363 u28 28) u59 59),(R u37 (R u21 Z2719 21) 37),Z3880⟩,⟨(R (R Z589 u28 28) u44 44),(R u79 Z1591 79),(R u57 Z3111 57),Z4052⟩,⟨Z942,(R u101 Z1932 101),Z3439,Z942⟩⟩,⟨⟨(R u65 Z115 65),Z1205,Z2329,Z3721⟩,⟨(R u65 Z450 65),(R u85 Z1475 85),Z2794,(R Z3929 u106 106)⟩,⟨(R u79 (R u78 Z648 78) 79),(R (R Z1657 u80 80) u92 92),(R Z3205 u122 122),(R Z4081 u106 106)⟩,⟨(R Z1013 u28 28),(R u37 Z1974 37),Z3509,(R Z1013 u28 28)⟩⟩,⟨⟨(R u36 Z156 36),Z1228,(R (R Z2406 u15 15) u48 48),Z3773⟩,⟨(R u78 Z497 78),(R Z1521 u14 14),Z2863,(R Z3995 u106 106)⟩,⟨(R (R u79 Z771 79) u80 80),(R (R Z1760 u100 100) u106 106),(R u112 Z3306 112),(R (R Z4123 u106 106) u127 127)⟩,⟨Z1076,(R Z2035 u48 48),Z3566,Z1076⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u21 Z1131 21),Z2135,Z3620⟩,⟨(R u78 Z293 78),(R (R Z1312 u28 28) u58 58),(R (R (R u114 (R Z2588 u113 113) 114) u116 116) u122 122),Z3841⟩,⟨(R u79 Z550 79),Z1554,(R (R (R u57 Z2929 57) u58 58) u59 59),Z4034⟩,⟨(R Z908 u50 50),(R u101 Z1891 101),Z3385,(R Z908 u50 50)⟩⟩,⟨⟨(R u65 Z66 65),Z1182,(R u112 Z2255 112),Z3670⟩,⟨(R Z400 u80 80),(R Z1367 u59 59),(R u101 (R u85 Z2746 85) 101),Z3884⟩,⟨Z600,Z1609,(R u121 Z3137 121),(R Z4062 u60 60)⟩,⟨Z968,(R u101 Z1937 101),Z3470,Z968⟩⟩,⟨⟨(R u65 Z125 65),Z1216,(R (R Z2353 u14 14) u48 48),Z3737⟩,⟨Z463,(R u85 Z1488 85),Z2803,Z3938⟩,⟨(R (R u78 Z718 78) u80 80),(R u37 (R u1 Z1672 1) 37),(R Z3210 u122 122),Z4096⟩,⟨(R Z1036 u92 92),(R u101 Z1995 101),Z3515,(R Z1036 u92 92)⟩⟩,⟨⟨(R u36 Z160 36),(R u57 Z1242 57),(R u112 (R u79 Z2415 79) 112),Z3816⟩,⟨Z512,Z1530,Z2875,Z4009⟩,⟨(R (R u79 Z775 79) u80 80),(R Z1791 u51 51),(R Z3312 u127 127),Z4131⟩,⟨(R u21 Z1081 21),(R u112 Z2051 112),Z3572,(R u21 Z1081 21)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u21 Z1144 21),(R (R Z2143 u44 44) u58 58),Z3651⟩,⟨(R u79 Z331 79),(R (R Z1338 u92 92) u122 122),(R (R (R u114 Z2593 114) u116 116) u122 122),Z3868⟩,⟨(R u79 Z556 79),Z1566,(R (R (R u121 (R Z2945 u113 113) 121) u122 122) u123 123),Z4040⟩,⟨(R u114 Z924 114),(R u101 (R Z1904 u69 69) 101),Z3415,(R u114 Z924 114)⟩⟩,⟨⟨(R u65 Z70 65),Z1192,Z2276,Z3708⟩,⟨(R Z405 u80 80),(R (R Z1390 u92 92) u123 123),Z2769,(R Z3915 u60 60)⟩,⟨(R (R Z614 u80 80) u92 92),(R (R Z1629 u28 28) u64 64),Z3158,Z4066⟩,⟨(R u115 Z972 115),Z1957,Z3475,(R u115 Z972 115)⟩⟩,⟨⟨(R u65 Z129 65),Z1220,(R u112 Z2369 112),Z3747⟩,⟨Z475,Z1500,(R Z2829 u51 51),Z3984⟩,⟨(R u78 Z722 78),(R u101 (R u65 Z1698 65) 101),(R (R Z3233 u59 59) u64 64),Z4100⟩,⟨(R (R Z1041 u92 92) u116 116),(R u101 Z1999 101),Z3522,(R (R Z1041 u92 92) u116 116)⟩⟩,⟨⟨Z173,(R u121 Z1265 121),(R u112 Z2462 112),Z3825⟩,⟨Z521,Z1537,(R Z2885 u64 64),Z4013⟩,⟨Z830,(R Z1813 u100 100),Z3321,Z4158⟩,⟨(R u85 Z1104 85),(R Z2060 u100 100),Z3578,(R u85 Z1104 85)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u85 Z1158 85),(R (R Z2193 u44 44) u59 59),Z3656⟩,⟨(R u79 Z344 79),Z1352,(R (R u115 (R Z2646 u113 113) 115) u123 123),Z3876⟩,⟨Z565,(R u79 Z1582 79),(R (R (R (R Z3102 u92 92) u116 116) u122 122) u123 123),Z4048⟩,⟨(R u114 Z929 114),(R u37 Z1908 37),Z3433,(R u114 Z929 114)⟩⟩,⟨⟨(R u1 Z92 1),Z1199,Z2299,Z3715⟩,⟨(R u65 Z434 65),(R u21 Z1449 21),(R u114 Z2790 114),Z3923⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),Z1647,(R (R Z3181 u58 58) u64 64),Z4075⟩,⟨Z983,(R u37 Z1969 37),Z3500,Z983⟩⟩,⟨⟨Z149,Z1224,Z2382,Z3757⟩,⟨(R u78 Z486 78),Z1511,(R u115 Z2851 115),Z3988⟩,⟨(R u79 Z763 79),(R u36 Z1725 36),(R u112 Z3302 112),(R Z4118 u106 106)⟩,⟨(R u85 Z1060 85),(R u36 Z2017 36),Z3546,(R u85 Z1060 85)⟩⟩,⟨⟨Z181,(R u121 Z1277 121),(R u112 Z2473 112),Z3829⟩,⟨(R Z533 u15 15),Z1541,Z2900,Z4017⟩,⟨(R u21 (R u1 Z849 1) 21),(R (R u36 Z1839 36) u44 44),Z3327,Z4163⟩,⟨(R u85 Z1108 85),(R u57 Z2074 57),Z3608,(R u85 Z1108 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1128,(R Z2112 u106 106),Z3617⟩,⟨(R u78 Z288 78),Z1305,(R u112 (R Z2486 u80 80) 112),Z3835⟩,⟨(R u79 Z545 79),(R u78 Z1546 78),(R u57 Z2924 57),(R Z4031 u60 60)⟩,⟨Z894,(R u37 Z1879 37),Z3339,Z894⟩⟩,⟨⟨(R u65 Z63 65),(R u85 Z1169 85),(R Z2219 u123 123),Z3665⟩,⟨Z370,(R (R Z1364 u28 28) u59 59),(R u37 (R u21 Z2720 21) 37),Z3881⟩,⟨(R (R Z590 u28 28) u44 44),(R u79 Z1596 79),(R u57 Z3112 57),(R Z4054 u106 106)⟩,⟨Z944,(R u101 Z1934 101),Z3443,Z944⟩⟩,⟨⟨(R u65 Z116 65),Z1213,Z2335,Z3722⟩,⟨Z455,(R u85 Z1481 85),(R u114 Z2796 114),Z3930⟩,⟨(R u78 Z702 78),(R (R Z1658 u80 80) u92 92),(R Z3206 u122 122),Z4083⟩,⟨(R Z1014 u28 28),Z1983,Z3510,(R Z1014 u28 28)⟩⟩,⟨⟨(R u36 Z157 36),Z1232,(R u112 Z2409 112),Z3774⟩,⟨Z499,(R Z1524 u14 14),Z2865,Z3997⟩,⟨(R (R u79 Z772 79) u80 80),Z1765,(R u112 Z3307 112),Z4127⟩,⟨(R u21 Z1077 21),(R u112 Z2045 112),Z3568,(R u21 Z1077 21)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u21 Z1133 21),(R (R Z2138 u44 44) u58 58),Z3632⟩,⟨(R Z296 u69 69),(R (R Z1314 u28 28) u58 58),(R (R (R u114 (R Z2589 u113 113) 114) u116 116) u122 122),Z3854⟩,⟨(R u79 Z551 79),Z1557,(R u121 Z2940 121),Z4035⟩,⟨Z920,(R u101 Z1892 101),Z3395,Z920⟩⟩,⟨⟨(R u65 Z67 65),Z1187,(R u112 Z2256 112),Z3680⟩,⟨(R Z401 u80 80),Z1378,Z2753,Z3885⟩,⟨Z606,Z1614,(R u121 Z3138 121),Z4063⟩,⟨(R u115 Z969 115),(R u101 Z1938 101),Z3471,(R u115 Z969 115)⟩⟩,⟨⟨(R u65 Z126 65),Z1217,(R u112 Z2358 112),Z3742⟩,⟨Z469,(R u85 Z1490 85),Z2806,(R Z3939 u127 127)⟩,⟨(R (R u78 Z719 78) u80 80),(R u37 (R u1 Z1677 1) 37),Z3225,(R Z4097 u60 60)⟩,⟨(R (R Z1037 u92 92) u116 116),(R u101 Z1996 101),Z3517,(R (R Z1037 u92 92) u116 116)⟩⟩,⟨⟨(R u36 Z161 36),(R u57 Z1245 57),(R u112 (R u79 Z2417 79) 112),Z3817⟩,⟨Z515,(R u78 Z1532 78),(R Z2880 u64 64),Z4010⟩,⟨Z794,(R u115 Z1808 115),Z3317,(R Z4132 u127 127)⟩,⟨(R u21 Z1083 21),(R u112 Z2052 112),Z3574,(R u21 Z1083 21)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1154,Z2170,Z3652⟩,⟨(R u79 Z334 79),(R Z1339 u122 122),(R (R (R u115 (R Z2641 u113 113) 115) u116 116) u123 123),Z3873⟩,⟨(R u79 Z557 79),Z1571,(R (R (R Z3099 u116 116) u122 122) u123 123),Z4044⟩,⟨(R u114 Z925 114),Z1905,Z3417,(R u114 Z925 114)⟩⟩,⟨⟨(R u65 Z71 65),Z1193,(R u37 Z2278 37),Z3710⟩,⟨(R u1 Z408 1),(R (R Z1391 u92 92) u123 123),Z2773,Z3916⟩,⟨(R (R Z616 u80 80) u92 92),(R (R Z1631 u28 28) u64 64),Z3178,(R Z4068 u106 106)⟩,⟨(R u115 Z980 115),Z1958,Z3488,(R u115 Z980 115)⟩⟩,⟨⟨(R u65 Z130 65),Z1221,(R u112 (R u78 Z2370 78) 112),Z3749⟩,⟨Z479,Z1501,(R u115 Z2838 115),Z3985⟩,⟨(R (R u78 Z723 78) u80 80),(R u101 (R u65 Z1703 65) 101),(R (R Z3234 u59 59) u64 64),(R Z4101 u127 127)⟩,⟨(R u21 Z1044 21),(R u101 Z2000 101),Z3524,(R u21 Z1044 21)⟩⟩,⟨⟨Z175,(R u121 Z1268 121),(R u112 Z2466 112),Z3826⟩,⟨Z522,(R u78 Z1538 78),Z2887,Z4014⟩,⟨(R u21 (R u1 Z836 1) 21),(R u36 Z1821 36),Z3322,(R Z4160 u127 127)⟩,⟨(R u85 Z1105 85),Z2064,Z3579,(R u85 Z1105 85)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u85 Z1159 85),(R (R Z2194 u44 44) u59 59),Z3658⟩,⟨(R u79 Z346 79),Z1353,(R u36 Z2666 36),Z3877⟩,⟨Z566,Z1584,(R (R (R Z3104 u92 92) u116 116) u122 122),(R Z4049 u127 127)⟩,⟨Z930,(R u37 Z1910 37),Z3434,Z930⟩⟩,⟨⟨(R u1 Z102 1),Z1200,(R u101 Z2307 101),Z3716⟩,⟨(R u65 Z441 65),(R u21 Z1456 21),(R u114 Z2791 114),Z3924⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R (R Z1653 u80 80) u92 92),(R (R Z3184 u58 58) u64 64),(R Z4076 u60 60)⟩,⟨Z989,(R u37 Z1970 37),Z3501,Z989⟩⟩,⟨⟨(R u36 Z150 36),Z1225,Z2394,Z3763⟩,⟨Z488,Z1513,(R Z2856 u127 127),Z3990⟩,⟨(R u79 Z764 79),(R u36 Z1727 36),Z3303,(R Z4120 u106 106)⟩,⟨(R u85 Z1062 85),(R u36 Z2023 36),Z3551,(R u85 Z1062 85)⟩⟩,⟨⟨(R Z191 u100 100),Z1282,(R u112 Z2478 112),Z3830⟩,⟨(R u79 Z539 79),(R u78 Z1542 78),(R Z2906 u116 116),Z4020⟩,⟨(R u85 (R u65 Z862 65) 85),(R (R u36 Z1840 36) u44 44),Z3328,(R Z4164 u127 127)⟩,⟨(R u85 Z1109 85),(R u57 Z2076 57),Z3613,(R u85 Z1109 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
