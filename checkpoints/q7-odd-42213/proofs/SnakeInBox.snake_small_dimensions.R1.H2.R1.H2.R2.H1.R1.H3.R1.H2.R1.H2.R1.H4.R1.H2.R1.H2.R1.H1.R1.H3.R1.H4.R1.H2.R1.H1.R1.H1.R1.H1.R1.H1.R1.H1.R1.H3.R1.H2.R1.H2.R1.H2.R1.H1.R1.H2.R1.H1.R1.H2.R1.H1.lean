import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2696031 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 136351656640566) (lf 57349) (lf 57349)) (lf 101716168335497) (lf 1712209) (lf 141304224751841)) (node (lf 1155085) (lf 401425) (lf 9224371956933029675162) (lf 3424567)) (node (lf 963857191810515078) (lf 11585104750433446281242) (lf 1603336999258325028) (lf 3424613)) (node (lf 417827) (lf 118211393151111) (lf 1007715) (lf 11275583528))) (node (node (node (lf 2483101701) (lf 138552827412566) (lf 2483101701) (lf 2483101701)) (lf 1925293) (lf 123159329751184) (lf 3449251)) (node (lf 927837190414786694) (lf 12550824083) (lf 1135030266232520908) (lf 3227975)) (node (lf 10805797013) (lf 8389107757) (lf 128108608413863) (lf 3441009)) (node (lf 88255274378863047984037892) (lf 876623) (lf 3080313) (lf 12214255651))) (node (node (node (lf 2617319431) (lf 16643981419) (lf 2617319431) (lf 2617319431)) (lf 15906250925) (lf 52232641372183) (lf 3522841)) (node (lf 1812127763) (lf 846776247694688404) (lf 1008928926708973774) (lf 3375445)) (node (lf 990895282450497676) (lf 21475328032) (lf 1925227) (lf 3187075)) (node (lf 1368103) (lf 7315529805) (lf 8389615675) (lf 16643981347))) (node (node (lf 1122313) (lf 11745419407) (lf 16644776150) (lf 3522857)) (node (lf 3691175955) (lf 105015642742935) (lf 141302345441441) (lf 3211615)) (node (lf 8191075032088930599054) (lf 5167947781) (lf 110016824868412175078228012) (lf 9663963152)) (node (lf 127004935774343) (lf 5436465223) (lf 141304224768221) (lf 13087703092)))) (node (node (node (node (lf 1161947396767268868) (lf 15302418532) (lf 1161947396767268868) (lf 1161947396767268868)) (lf 6789194545579406164104) (lf 6510223437) (lf 17249009888)) (node (lf 11611021453) (lf 97318457409680) (lf 6510321741) (lf 3391803)) (node (lf 18790662152) (lf 16845873339) (lf 1062977070778040516) (lf 3359079)) (node (lf 1466531) (lf 1035941177349128326) (lf 811059) (lf 14362591318))) (node (node (node (lf 9463472261) (lf 15772418144) (lf 9463472261) (lf 9463472261)) (lf 1532067) (lf 679955) (lf 3547567)) (node (lf 114908697059465) (lf 1387141674136125476) (lf 6510338135) (lf 3408201)) (node (lf 14832328845) (lf 16980091067) (lf 131407143297191) (lf 3539313)) (node (lf 125905692598437) (lf 1679555) (lf 3080313) (lf 14362001443))) (node (node (node (lf 4765048839) (lf 138555109113976) (lf 4765048839) (lf 4765048839)) (lf 15906349229) (lf 119311441748167) (lf 3227941)) (node (lf 10403094675) (lf 170427993702422) (lf 1585320401457348688) (lf 3490133)) (node (lf 122606352326807) (lf 1614019) (lf 1941739) (lf 3416479)) (node (lf 56628540153895) (lf 14027432133) (lf 16980598971) (lf 98967321215016))) (node (node (lf 2751537157) (lf 16040452239) (lf 6241869907) (lf 3260715)) (node (lf 5838921751) (lf 855785096552431766) (lf 9445746397716005126304) (lf 3375457)) (node (lf 8191210140077751713934) (lf 112163408068740) (lf 139104127393965) (lf 100065222246416)) (node (lf 127005875298439) (lf 12322848423588720590862) (lf 141304224653533) (lf 126455917625396)))) (node (node (node (node (lf 1597573) (lf 16644595832) (lf 1597573) (lf 1597573)) (lf 8560118009301034123400) (lf 794705) (lf 3227907)) (node (lf 13758734477) (lf 3557187603) (lf 12839492374438441861196) (lf 3375425)) (node (lf 155037179789339) (lf 12550824091) (lf 1062977070777794724) (lf 3506535)) (node (lf 55528357437477) (lf 5436383241) (lf 2056403) (lf 1294443))) (node (node (node (lf 11074117765) (lf 15301697636) (lf 11074117765) (lf 11074117765)) (lf 3288703013) (lf 14698569875) (lf 3227927)) (node (lf 97317584773257) (lf 101716973740197) (lf 12913153249393756520526) (lf 3539273)) (node (lf 12684796045) (lf 16980091053) (lf 1071984270166769830) (lf 3252619)) (node (lf 99517413499013) (lf 1794255) (lf 136904835801273) (lf 15301640227))) (node (node (lf 13355786375) (lf 3288719399) (lf 118211661586583) (lf 3227943)) (node (lf 14161207443) (lf 101717107957927) (lf 141302345490649) (lf 3424599)) (node (lf 122606218076311) (lf 1613893) (lf 1941613) (lf 3359103)) (node (lf 88858040197222780681601030) (lf 14832738501) (lf 68726792364093) (lf 123156577386536))) (node (node (lf 2751602697) (lf 3288719401) (lf 6376087579) (lf 3375413)) (node (lf 100615985488019) (lf 136901614297257) (lf 6913040483) (lf 3490145)) (node (lf 6509830161) (lf 6912860231) (lf 131407344877742) (lf 125353990062096)) (node (lf 26940786663461) (lf 14027448463) (lf 1153060609606779068) (lf 138550545711156)))) (node (node (node (node (lf 1335443) (lf 126458199326806) (lf 1335443) (lf 1335443)) (lf 10994736881380318609442) (lf 123709085573265) (lf 3326211)) (node (lf 113810124972175) (lf 12550840499) (lf 139103322218701) (lf 3506497)) (node (lf 12550627475) (lf 4094124085) (lf 196819494387750) (lf 3342701)) (node (lf 55528894341157) (lf 180325276237832) (lf 1728691) (lf 11274616867))) (node (node (node (lf 13221798021) (lf 15435915366) (lf 13221798021) (lf 13221798021)) (lf 7315234853) (lf 22817685572) (lf 3408153)) (node (lf 7674638256168252850316) (lf 103915996881045) (lf 123710025162911) (lf 3260747)) (node (lf 846764701211852940) (lf 105015844192430) (lf 136904835915945) (lf 3449251)) (node (lf 6641602578041397330052) (lf 1053962173398220994) (lf 136904768684216) (lf 876579))) (node (node (lf 11208417415) (lf 12819243183) (lf 999917878962077846) (lf 3408169)) (node (lf 12147925139) (lf 101717107859607) (lf 141302345474265) (lf 3178845)) (node (lf 105014031999119) (lf 827461) (lf 8389501005) (lf 3473791)) (node (lf 96218610196615) (lf 14832738445) (lf 14020088513050138345532) (lf 15771959336))) (node (node (lf 79174032212100) (lf 401453) (lf 16846151899) (lf 3506485)) (node (lf 118208171532423) (lf 136351858458792) (lf 1876069) (lf 3228003)) (node (lf 15100813457) (lf 56630687948871) (lf 24696946736) (lf 136349106503696)) (node (lf 1333091880732491784) (lf 16040845519) (lf 3129466) (lf 125356540198966))))) (node (node (node (node (node (lf 155653) (lf 138550679928886) (lf 155653) (lf 155653)) (lf 101716705222821) (lf 6510223439) (lf 17249042680)) (node (lf 1207006484530069517) (lf 97318524493969) (lf 1810525) (lf 3473719)) (node (lf 963870385950048390) (lf 12819341499) (lf 1603340847750348836) (lf 3457381)) (node (lf 811043) (lf 127007486173319) (lf 1007699) (lf 12080889908))) (node (node (node (lf 4630585349) (lf 125359358771296) (lf 4630585349) (lf 4630585349)) (lf 1433763) (lf 1728595) (lf 3482023)) (node (lf 927837191354310790) (lf 6863008549520194945170) (lf 1826911) (lf 3293511)) (node (lf 10403094669) (lf 11658900734477227950124) (lf 131407143526599) (lf 3457393)) (node (lf 88255274414894044026257412) (lf 876635) (lf 3080313) (lf 12215148598))) (node (node (node (lf 4764803079) (lf 16644923512) (lf 4764803079) (lf 4764803079)) (lf 12684992677) (lf 1540282755446358086) (lf 3293467)) (node (lf 5570224147) (lf 846777897163456660) (lf 1008928926708908190) (lf 3391829)) (node (lf 990895282853150860) (lf 175925887369248) (lf 893035) (lf 3219847)) (node (lf 30239724216359) (lf 6241755205) (lf 1007707) (lf 16644333688))) (node (node (lf 2751537159) (lf 16040452263) (lf 16644833497) (lf 3162411)) (node (lf 5838659603) (lf 855785096552530086) (lf 9445746397716005191888) (lf 3277151)) (node (lf 8191210140627843104918) (lf 6778560517) (lf 139104127590605) (lf 10939924496)) (node (lf 100617059360903) (lf 6376005711) (lf 141304224768189) (lf 117659824472116)))) (node (node (node (node (lf 1106053) (lf 15436636262) (lf 1106053) (lf 1106053)) (lf 8560118009301034123428) (lf 663629) (lf 3162371)) (node (lf 13758505101) (lf 1466419) (lf 8389402717) (lf 3178813)) (node (lf 153933775552520) (lf 12819325107) (lf 1062977070778040484) (lf 3408231)) (node (lf 1859747) (lf 5436399685) (lf 679987) (lf 15033679968))) (node (node (node (lf 10000343173) (lf 136354475212896) (lf 10000343173) (lf 10000343173)) (lf 1925307) (lf 5839151123) (lf 3383707)) (node (lf 114910844559503) (lf 169328817643570) (lf 6510338127) (lf 3424585)) (node (lf 14832607387) (lf 12685058221) (lf 1071984270166999238) (lf 3359091)) (node (lf 99517145063557) (lf 1794253) (lf 141303956185305) (lf 14362632278))) (node (node (lf 9597689991) (lf 15906218125) (lf 122610110881991) (lf 3309861)) (node (lf 12013707411) (lf 1396146124410372118) (lf 1585320401457348640) (lf 3539285)) (node (lf 122606352326799) (lf 1630403) (lf 1958123) (lf 3441021)) (node (lf 56627600613383) (lf 14832771277) (lf 16846119099) (lf 100066832859176))) (node (node (lf 73733) (lf 8781505959783715618958) (lf 8255152219) (lf 3309867)) (node (lf 47832446984211) (lf 855784546461073558) (lf 9445746397715736690848) (lf 3408225)) (node (lf 1318945) (lf 125357547602052) (lf 1067481769849749676) (lf 13087408144)) (node (lf 6715398561535624495238) (lf 14027448519) (lf 141304224653501) (lf 12080472116)))) (node (node (node (node (lf 1204359) (lf 16913031292) (lf 1204359) (lf 1204359)) (lf 8560118009301034107016) (lf 6510223377) (lf 3252619)) (node (lf 87420906365063) (lf 3959873587) (lf 139103322218715) (lf 3408193)) (node (lf 10671579283) (lf 16845856923) (lf 1892455) (lf 3539303)) (node (lf 29139809902597) (lf 180325276237892) (lf 2056371) (lf 1925278))) (node (node (node (lf 13221601413) (lf 15772450916) (lf 13221601413) (lf 13221601413)) (lf 4094042157) (lf 981902380672499858) (lf 3277079)) (node (lf 6493974569610265067656) (lf 99517816152213) (lf 123710025195735) (lf 3162443)) (node (lf 14832279693) (lf 1135011022429913260) (lf 1071983720075411622) (lf 3375481)) (node (lf 125906229502117) (lf 1925327) (lf 140754200363224) (lf 15302156388))) (node (node (lf 10134610055) (lf 3154436111) (lf 999917878962176198) (lf 3309863)) (node (lf 12013756563) (lf 101717107957911) (lf 123710025179297) (lf 3473751)) (node (lf 105014032031887) (lf 630853) (lf 8389501029) (lf 3383707)) (node (lf 88859811084653856798556166) (lf 15906480325) (lf 1711436586065690716) (lf 125355600674856))) (node (node (lf 335881) (lf 401455) (lf 14967087323) (lf 3391797)) (node (lf 118208171532435) (lf 136901614280873) (lf 13060772241828668530722) (lf 3514795)) (node (lf 10805829777) (lf 6912925767) (lf 131407344681134) (lf 126453501706256)) (node (lf 1333091880732508196) (lf 14966972615) (lf 1139548160517701820) (lf 13087719478)))) (node (node (node (node (lf 1597587) (lf 14362173526) (lf 1597587) (lf 1597587)) (lf 1433773) (lf 123709085556881) (lf 3350935)) (node (lf 96217938911367) (lf 12148170899) (lf 15101305037) (lf 3522881)) (node (lf 14698111123) (lf 8389107771) (lf 1612345298024710182) (lf 3285391)) (node (lf 55528894275589) (lf 180325276221448) (lf 137454121795762) (lf 11275624488))) (node (node (node (lf 7231862348606289805445) (lf 15772467302) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 7315365933) (lf 22817767492) (lf 3424537)) (node (lf 7674638256168252850312) (lf 846777897163571364) (lf 123710025097375) (lf 3293515)) (node (lf 990879889287708812) (lf 105015844126878) (lf 136904835899561) (lf 3473785)) (node (lf 8412526040113757855906) (lf 1679437) (lf 2056315) (lf 1925155))) (node (node (lf 13355901063) (lf 11879702671) (lf 999917328870719638) (lf 3424553)) (node (lf 12147925125) (lf 105015642841255) (lf 123709890961569) (lf 3277149)) (node (lf 122608365592727) (lf 565253) (lf 8389500973) (lf 3506559)) (node (lf 127005338443943) (lf 15906480269) (lf 14020088513050138345532) (lf 136350717116456))) (node (node (lf 92368171745412) (lf 3288670225) (lf 14967070875) (lf 3522869)) (node (lf 118209782210711) (lf 1531963) (lf 55531981545509) (lf 3342691)) (node (lf 1335331) (lf 56630687883271) (lf 202317387923504) (lf 138548129792016)) (node (lf 101716168335525) (lf 14966972559) (lf 25636585566) (lf 126456051843126))))) (node (node (node (node (node (lf 286727) (lf 14362894422) (lf 286727) (lf 286727)) (lf 97318121808009) (lf 663631) (lf 141304157634784)) (node (lf 9731940485) (lf 97318390276241) (lf 6510321755) (lf 3506487)) (node (lf 2214780937) (lf 12685107379) (lf 130307766132901) (lf 3506533)) (node (lf 1351843) (lf 127008023044231) (lf 1007667) (lf 12215107638))) (node (node (node (lf 4630814725) (lf 126458870415456) (lf 4630814725) (lf 4630814725)) (lf 1532079) (lf 712787) (lf 3514795)) (node (lf 114908697059469) (lf 1482805) (lf 53332690034775) (lf 3342663)) (node (lf 12684845205) (lf 12685107381) (lf 131407143526567) (lf 3482023)) (node (lf 99517413531813) (lf 1486246157188972620) (lf 3080313) (lf 1597475))) (node (node (node (lf 2617434119) (lf 16912449643) (lf 2617434119) (lf 2617434119)) (lf 11611185293) (lf 1540282755446358038) (lf 3326235)) (node (lf 10109185075051814371347) (lf 1499191) (lf 1843297) (lf 3424597)) (node (lf 88521357615255) (lf 21475229728) (lf 876643) (lf 3375485)) (node (lf 56628003282983) (lf 7315497029) (lf 1007675) (lf 16912449571))) (node (node (lf 73735) (lf 12819226767) (lf 1794139) (lf 3195179)) (node (lf 3691175943) (lf 855785096552530070) (lf 8302034753247350751392) (lf 3293535)) (node (lf 8191210140627843104910) (lf 125907840311429) (lf 139104127590573) (lf 92368640737296)) (node (lf 127005875364007) (lf 6375989319) (lf 139105067180253) (lf 123157382692916)))) (node (node (node (node (lf 1204357) (lf 1597547) (lf 1204357) (lf 1204357)) (lf 8560081976655523119240) (lf 5436448785) (lf 3187075)) (node (lf 112711552868493) (lf 3691421747) (lf 68725987057741) (lf 3244349)) (node (lf 18790744072) (lf 12819325083) (lf 1044961022799544484) (lf 3424615)) (node (lf 1351717) (lf 4765294601) (lf 1666398938913718322) (lf 15302115428))) (node (node (node (lf 11074084997) (lf 138553498501216) (lf 11074084997) (lf 11074084997)) (lf 1053944579064430754) (lf 14698602707) (lf 3293453)) (node (lf 97316510998665) (lf 169328347856932) (lf 6376087639) (lf 3457353)) (node (lf 10805747853) (lf 139100905971885) (lf 1071984270166999206) (lf 3391859)) (node (lf 125906229469349) (lf 1925325) (lf 141303956185273) (lf 15033172003))) (node (node (lf 10134560903) (lf 8707709976289488437388) (lf 122610110881943) (lf 3326245)) (node (lf 14161191059) (lf 170427993604118) (lf 1585320401457250336) (lf 3359063)) (node (lf 87421577519247) (lf 1728707) (lf 1925347) (lf 3506557)) (node (lf 56628540203047) (lf 15906513101) (lf 1135045110511911098) (lf 13087604776))) (node (node (lf 2751602697) (lf 1450033) (lf 6376087635) (lf 3326251)) (node (lf 47832446984199) (lf 101717107974313) (lf 9445746396616225063072) (lf 3440993)) (node (lf 270353) (lf 1630279) (lf 1135037413930401964) (lf 117657408552976)) (node (lf 8486285992611741450374) (lf 14966989007) (lf 1153060609606910172) (lf 15772057652)))) (node (node (node (node (lf 1335431) (lf 123159664394326) (lf 1335431) (lf 1335431)) (lf 385069) (lf 663569) (lf 3260675)) (node (lf 113809185431687) (lf 3691405331) (lf 15101305051) (lf 3440961)) (node (lf 12550660251) (lf 9224227824150620029082) (lf 56631493189671) (lf 3178861)) (node (lf 55528894308389) (lf 1477224662940811272) (lf 1859795) (lf 16644292728))) (node (node (node (lf 11074183301) (lf 136354743648356) (lf 11074183301) (lf 11074183301)) (lf 7315267629) (lf 186923151409220) (lf 3326231)) (node (lf 7674566190327676371080) (lf 103916265447589) (lf 123710025195679) (lf 3195211)) (node (lf 14832607381) (lf 105015911309471) (lf 136904835916005) (lf 3408249)) (node (lf 125905692565637) (lf 1794243) (lf 140754200363192) (lf 15435874339))) (node (node (lf 11208351879) (lf 1360113478899384334) (lf 999917878962176150) (lf 3326247)) (node (lf 14161240211) (lf 105015777091751) (lf 141302345490641) (lf 3490135)) (node (lf 122606218076303) (lf 6778626117) (lf 7315693645) (lf 3408255)) (node (lf 88859811120685952352403462) (lf 13758931085) (lf 1711436586065690684) (lf 126455112319016))) (node (node (lf 92918464454791) (lf 3288703017) (lf 16846135515) (lf 3424565)) (node (lf 118209782145171) (lf 101717040857256) (lf 15504023779) (lf 3539297)) (node (lf 15100813471) (lf 5839052807) (lf 7315529777) (lf 9664552976)) (node (lf 1333088032240467976) (lf 16040714439) (lf 1153060608667254972) (lf 117659958689846)))) (node (node (node (node (lf 873787397950718084) (lf 15772336214) (lf 873787397950718084) (lf 873787397950718084)) (lf 1417379) (lf 123159329751244) (lf 3375365)) (node (lf 113810124955783) (lf 12550856883) (lf 16980386013) (lf 3547567)) (node (lf 120407194820755) (lf 4094074925) (lf 196819494158374) (lf 3375473)) (node (lf 88253503491431971867082756) (lf 647245) (lf 2039929) (lf 12080021539))) (node (node (node (lf 1105927) (lf 136354877866086) (lf 1105927) (lf 1105927)) (lf 11879686309) (lf 1761367) (lf 3473689)) (node (lf 7674638256168252833928) (lf 846777897163571348) (lf 122610245099679) (lf 3342667)) (node (lf 990895282853200020) (lf 4094042145) (lf 128108541542568) (lf 3506553)) (node (lf 8412490009117514285188) (lf 5436448837) (lf 1024123) (lf 1335403))) (node (node (lf 13356032135) (lf 16040468655) (lf 136904298930391) (lf 3457321)) (node (lf 98966046916740) (lf 105015642841239) (lf 141302345474257) (lf 3293533)) (node (lf 122608365592719) (lf 6778560517) (lf 68726792429645) (lf 3539327)) (node (lf 100616656707719) (lf 8707854109071898083468) (lf 1711436585126035516) (lf 138549740404776))) (node (node (lf 92368641532038) (lf 401449) (lf 14698569883) (lf 3359031)) (node (lf 118209782145159) (lf 4094124083) (lf 1603340847750594628) (lf 3375461)) (node (lf 303139) (lf 12027736550504854511622) (lf 24696717360) (lf 1294371)) (node (lf 101716705222823) (lf 16040714383) (lf 3129438) (lf 12214689846))))) (node (node (node (node (node (lf 286739) (lf 15033983072) (lf 286739) (lf 286739)) (lf 101716168319113) (lf 6510223439) (lf 17249042656)) (node (lf 95117487743109) (lf 97318457409704) (lf 8389369947) (lf 3522871)) (node (lf 18790744086) (lf 12685107355) (lf 130307497435301) (lf 3539301)) (node (lf 1368227) (lf 963883583311200390) (lf 811091) (lf 1597598))) (node (node (node (lf 9592613182895642705925) (lf 15033262176) (lf 9592613182895642705925) (lf 9592613182895642705925)) (lf 1925295) (lf 745555) (lf 3522821)) (node (lf 88520417992841) (lf 33538661834789) (lf 6510338139) (lf 3375433)) (node (lf 14832328853) (lf 139100906021045) (lf 127008828350631) (lf 3506545)) (node (lf 95119098552453) (lf 1695949) (lf 3080313) (lf 1597603))) (node (node (node (lf 4764917767) (lf 16913358972) (lf 4764917767) (lf 4764917767)) (lf 15906218149) (lf 1540278906820018198) (lf 3178789)) (node (lf 10134659219) (lf 170427993702438) (lf 53332689952801) (lf 3473749)) (node (lf 105014166282391) (lf 175925887369248) (lf 1007723) (lf 3391869)) (node (lf 30239321546759) (lf 7315628109) (lf 16980599003) (lf 16912769148))) (node (node (lf 2751537159) (lf 16040583343) (lf 6376104027) (lf 3244331)) (node (lf 5838659591) (lf 828762948696850582) (lf 9445746397716005191840) (lf 3318163)) (node (lf 8191210140627843072142) (lf 125358017388738) (lf 130307497500845) (lf 98965710602256)) (node (lf 127005338427527) (lf 5302181903) (lf 139105067180221) (lf 125356405981236)))) (node (node (node (node (lf 1335429) (lf 1925315) (lf 1335429) (lf 1335429)) (lf 8560118005452542083208) (lf 6510223437) (lf 3195139)) (node (lf 11610988677) (lf 3959857203) (lf 8389369933) (lf 3350935)) (node (lf 155037179535378) (lf 16845889723) (lf 1062975421309026468) (lf 3457383)) (node (lf 29140078370853) (lf 5436399625) (lf 2056419) (lf 15436333158))) (node (node (node (lf 13221568645) (lf 126459138850916) (lf 13221568645) (lf 13221568645)) (lf 1417261) (lf 14430134419) (lf 3522835)) (node (lf 114908697043081) (lf 169328817643556) (lf 6376054863) (lf 3490121)) (node (lf 12684894357) (lf 16980091061) (lf 1044962122311188646) (lf 3539315)) (node (lf 125905424130181) (lf 1695939) (lf 141303956054201) (lf 15033720928))) (node (node (lf 11208302727) (lf 1433647) (lf 119311441649815) (lf 3211559)) (node (lf 10403111059) (lf 105015777091763) (lf 1585320401323032608) (lf 3408215)) (node (lf 105014032031895) (lf 1859779) (lf 2056427) (lf 3539325)) (node (lf 56628540137479) (lf 14027432077) (lf 2072701) (lf 117659019165736))) (node (node (lf 139273) (lf 3288719401) (lf 8255168603) (lf 3457327)) (node (lf 10256777044238822162438) (lf 136901614297269) (lf 1859683) (lf 3473761)) (node (lf 794657) (lf 5839118407) (lf 131407143362735) (lf 123154966773776)) (node (lf 1384489) (lf 16040730831) (lf 1153060609606910140) (lf 136351522422836)))) (node (node (node (node (lf 1597575) (lf 125358687682646) (lf 1597575) (lf 1597575)) (lf 368675) (lf 6510223377) (lf 3293443)) (node (lf 96217938927759) (lf 12282405043) (lf 16980353243) (lf 3473729)) (node (lf 14698143899) (lf 1548349) (lf 196819494387782) (lf 3309933)) (node (lf 55528088969221) (lf 180324605132808) (lf 1859763) (lf 16912728188))) (node (node (node (lf 13221666949) (lf 138553766936676) (lf 13221666949) (lf 13221666949)) (lf 4094009381) (lf 22817767506) (lf 3375385)) (node (lf 7674638247921714299016) (lf 101716973625493) (lf 123710025162959) (lf 3244363)) (node (lf 14832607373) (lf 105015642808479) (lf 128108608659625) (lf 3424633)) (node (lf 125906229436549) (lf 1925339) (lf 140754200232120) (lf 15436374118))) (node (node (lf 13355835527) (lf 11879702695) (lf 972895731106496662) (lf 3375401)) (node (lf 7748434236364146507923) (lf 105015777091735) (lf 123709890961617) (lf 3539287)) (node (lf 122608365592731) (lf 5167947781) (lf 7315693613) (lf 3441023)) (node (lf 100617059377319) (lf 15906611405) (lf 1711436586065559612) (lf 11275165736))) (node (node (lf 92918464454789) (lf 3288703017) (lf 14967070931) (lf 3473717)) (node (lf 100615985488007) (lf 136351858475176) (lf 8634112179769926238370) (lf 3162467)) (node (lf 123705863954577) (lf 6912794631) (lf 24696946768) (lf 15771762704)) (node (lf 1333091880732508168) (lf 13893165199) (lf 25636585566) (lf 123157516910646)))) (node (node (node (node (lf 1089541) (lf 136353804124246) (lf 1089541) (lf 1089541)) (lf 1532077) (lf 114912791199888) (lf 3416479)) (node (lf 113811198828687) (lf 12282388627) (lf 16980353229) (lf 3211591)) (node (lf 981886983952621714) (lf 8389107765) (lf 131407277777095) (lf 3408241)) (node (lf 88255274414894044227608610) (lf 876621) (lf 3080313) (lf 12080930868))) (node (node (node (lf 1543577607) (lf 138553901154406) (lf 1543577607) (lf 1543577607)) (lf 12685025453) (lf 52232641470535) (lf 3490073)) (node (lf 1204243) (lf 828761849185206420) (lf 122609976598687) (lf 3359055)) (node (lf 990895282853200012) (lf 21475328048) (lf 136355080093864) (lf 3539321)) (node (lf 8412526040113556504708) (lf 6241787981) (lf 8389615707) (lf 1925283))) (node (node (lf 7305658333200028598407) (lf 12819226791) (lf 15034163414) (lf 3506473)) (node (lf 1237015) (lf 100617327796375) (lf 141302345441489) (lf 3342685)) (node (lf 7010483411371519295630) (lf 6778626117) (lf 68726792429613) (lf 10604380176)) (node (lf 127005875314855) (lf 1695823) (lf 141304224768237) (lf 100067638165556))) (node (node (lf 92368641532036) (lf 3288670225) (lf 16846119067) (lf 3408183)) (node (lf 819742003734659206) (lf 8254890043) (lf 1603340847750594596) (lf 3391845)) (node (lf 319523) (lf 127008023109831) (lf 202317387923504) (lf 1335454)) (node (lf 97318121824393) (lf 8781650092566125265038) (lf 25636585566) (lf 15772074038))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1bb2425c3730885 0x132c426c63b0e72 0x6c419582c2909f 0xa5c172485181b6) (w 0x36c0d582c290a7 0x215e2de85fa90ab 0x4e242cc4250889 0x10d242dc243048a)) (q (w 0x217e2e9885d8b06 0x1884311874b0d8e 0xd6428187010e06 0x160c2fd48618aa6) (w 0x59c02d83fe90c7 0x96412e811f0976 0x1d2437f4865844a 0x140c434c71f10cf))) (q (q (w 0xa34155486b8afe 0x21be3a986cc90db 0x1d4c33e48718d4e 0xb2443ac63710e7) (w 0x1d1a43bc28d020e 0x174c37588798e92 0x70c163487b8996 0x191c33381a10432)) (q (w 0x182c308860d0c26 0x165c296487d8012 0x2206074810690ff 0x4ec0a18307023d) (w 0x221643786369107 0x17ec443c5850591 0x188431287570d0a 0xee2444c6d10daa)))) (q (q (q (w 0x1112445c4bb096a 0xa34164488d8b16 0xa8414f8338911f 0x224e21284369123) (w 0x1d1444ac7530ea1 0x44c06c8138912f 0x174c43c871e9133 0x16042ff489b8aee)) (q (w 0x18ac3a885fc8bff 0x227e2788516913b 0x168c3a887530e65 0x188439b85a49143) (w 0x1b02452c6ed1147 0x145a453c6cd0ea6 0x1d2434945ff8bfe 0x22ae3a186b49153))) (q (q (w 0x1d44456c7530dd1 0x10e2458c4cd115f 0x1cac2c648b3914e 0x1d442fd472b8c56) (w 0x1ce433a48b58c56 0x1c3c39286d2916f 0x22ee43986709173 0x1b0a45ec5870a01)) (q (w 0x230637588bf8e92 0x1bc2456c8ad0d99 0x230e34c86f18de6 0x22a433948c5899a) (w 0x232639c86c4918f 0x1b2431286790559 0x233625c84549197 0x133a467c8630885))))) (q (q (q (q (w 0x2346361861f0dd6 0x187c469c7350b49 0x235e2de85f891ab 0x1a4246cc1e100bd) (w 0x228c34a48db8ea6 0xd1246ec3451147 0x237e3a8862b0d22 0x1a42470c7530e89)) (q (w 0xd1416388e390e6 0x235646a867291cb 0x84473c28d055a 0x94e12982c691d3) (w 0xab2475c67d058d 0x1d4c38e48ed851a 0x1332478c70911df 0x1b9c35d48f3914a))) (q (q (w 0x23d610c83a50cd6 0xaf247bc1dd05cd 0xf9c46748f98536 0x86430d866c87cf) (w 0x19cc3a487348cdb 0x23f619785f091f7 0x18c2462c8c50689 0x1a541a246318e62)) (q (w 0x18d2480c62111ff 0x8f411646358c36 0x24163a486729207 0x20463e188110039) (w 0x241e36486f30cf1 0xa34465c8cb0871 0x1c0c39286c69213 0x1404486c4391217)))) (q (q (q (w 0x2446089801c921f 0xaf2489c1df0a61 0x75c1744915865e 0x245614b8914922f) (w 0x17f246dc8db0ea1 0x234421d491991be 0x246e37986c891a3 0x83a48ec2f30b69)) (q (w 0x17d248fc185030e 0x1ce439b49218aa2 0x1c22492c6951247 0x24a637e89278ea6) (w 0xb9a495c5c30bf5 0x16142fd492d8b32 0x24c62e38480925f 0x10e2499c4970771))) (q (q (w 0x19ac10c49358b16 0x23be47787508cd7 0x24e62fe89378afa 0x1cea49dc8ef0bf1) (w 0x188e39185a10c46 0x120249ec49d11f9 0x17e249fc4310236 0x218c22248df91be)) (q (w 0x250e30f867e9283 0x1e1e3bf87870039 0x61c0c482e70f45 0x251e4718340928b) (w 0x1d2a45bc8b70e95 0x1a4c1a049498e72 0xaac339861f1297 0x253e04280b2929b)))))) (q (q (q (q (q (w 0x17324a8c5bd0bad 0x254e113822508f2 0x11544aac4a30bf5 0xb3416380df0b0a) (w 0x1a44315867d0ea2 0x18ac4754957868a 0xb1a4acc67111d7 0x22a43a34947928e)) (q (w 0x25761e9856c92b7 0x57c1f9847b0981 0x172c2cd44c182ce 0x2586254844292bf) (w 0x18943ab86d5119d 0xb1c34086850c42 0x1ce436848cf8952 0x110c4b2c75712c7))) (q (q (w 0x16142c589678bf6 0x59a467c4a9119e 0x1ce4355496982e6 0xe644b6c6ed12d7) (w 0x1d5c39c868092df 0x25c62fd82c70d03 0x199c4b9c7310c21 0x91c2b649758012)) (q (w 0x84a4bbc5090a1a 0x25e62b68241048e 0x196a4bdc32d0459 0xc9c4bd465b8e72) (w 0x244b986b692f7 0xa5c15f4973874a 0x1b0c3a486a892fb 0x260624b848092ff)))) (q (q (q (w 0x26024c1c8eb0d4d 0x158c2854981822e 0x261e2e4859a930b 0x7411689898542) (w 0x142428583650352 0x1624163498b8ac6 0x263e14682c6931b 0xca619483310459)) (q (w 0xf72499c49f1265 0x8b400e8569006e 0x45c08a80c90772 0x24cc1948143027e) (w 0x742e3893e9323 0x264404580850772 0xd412649939266 0x1724064822d003a))) (q (q (w 0x2ac2f98143027e 0x264c20e83cd079e 0x98405080a30652 0x1402055c933030e) (w 0xc3419c4993832a 0x18624cac16702c2 0xa6c06b46198c36 0x1434120895c8c37)) (q (w 0xbcc0d6850b0426 0x265e262860692bb 0x10d44ccc58709f9 0x266e30f86c30dfe) (w 0xaf419a82430459 0x267614b8853057e 0x166a4cfc0d90039 0x10b42e589a1853a))))) (q (q (q (q (w 0x269637986d49347 0xb4417a49a78d0a 0x36447c49a98562 0x26ae42a801d11f3) (w 0x7ca4d6c0d91229 0xa7411649af832a 0x26ce06d89149363 0x1b44310875710ad)) (q (w 0x174a368c4250886 0x161c21c49b58b7a 0x26e62e3859a936f 0x17241dc85690459) (w 0xca42fa85f10b8e 0x104426649bb9266 0x26fe4618340937b 0x110a4e0c5530ff1))) (q (q (w 0xc7c4a649c3884a 0x27163f3828d02de 0x5bc4e3c411099d 0x1d1c30f86eb1393) (w 0x154c28589c48e8f 0x122c3a385d30aa2 0x95c0fe81ea8e8f 0x272e4ad85d4938b)) (q (w 0x251a4e6c31f068e 0x273e146816f063e 0x197c4e8c27d03ed 0x10441cc86af0c4a) (w 0x269c16549d380e6 0x275631486b0934f 0xc7c4ebc55b0ba9 0x18ac3a8885693b3)))) (q (q (q (w 0x277637986ae93b7 0x5cc0b149df8cbe 0x1906314864093c3 0x278e13e85531399) (w 0x42a4f2c0730731 0x10442bf49e781be 0x27ae1ac843a93d3 0x1d1a4f6c3590869)) (q (w 0x1f7c2de85b503f6 0x1d1e0ef85270a42 0x10ec4f7c8c90e95 0x14342a883510ba6) (w 0x1b144f549f18a16 0x273a4f9c74b0c42 0x160c21b49cf8382 0x18943a586c90bae))) (q (q (w 0x19d633a86790c42 0x148448e89cf0e8d 0x175c4f987f88d93 0x1b242de831f13e2) (w 0x122c29385b503f6 0x148448e874703be 0x184c30880088d93 0x188436284368c23)) (q (w 0x175c155874b0b16 0x162c21b46138cea 0x213c0864675855a 0x184e18f86128e8f) (w 0x174a427c5bd0916 0x18843a589cf8aa6 0x1b161ac843b0d8a 0x27ce0c689f10fa6))))))) (q (q (q (q (q (q (w 0x35a309c5bd0c25 0x7411285cd08fe 0xadc0db81eb0b36 0x1f643e482ef0562) (w 0x112422789d3030e 0x27c42d985b508be 0x704262836d0696 0x173c293852100ba)) (q (w 0x16f442786c90916 0x27de4e987d293eb 0x7041b689f510c2 0x27c24fac6c90916) (w 0xe5a4fcc48b0b7a 0x5bc08649fb86b2 0x27da4fec0730c72 0x16f44f949ff8382))) (q (q (w 0x10ec361861f13fa 0x6344fc89ff06b2 0x149c290836d13ea 0x58a364c6c90916) (w 0x131422f49f3822a 0x257e216895e93eb 0x1f9a4fcc073072d 0xd643fc49fd86b2)) (q (w 0x28061e285d293ff 0x280e30f86c3086d 0xb924cfc035133d 0x28160c381e51362) (w 0x27fc0ef83590fa5 0x282601c836a940f 0x1bb431086ab0725 0xa5c15d4a0b899e)))) (q (q (q (w 0x283e187859a941b 0x61c1168a05053a 0x18a43304a1183ca 0x284e31486868cc3) (w 0x76c1164a15858e 0x1b242e78996942f 0x286e20883989433 0x862314c6290cf5)) (q (w 0x15442e9467b92ea 0x28760d98a0c92eb 0x133a50fc2ef12f9 0x184c3e44a2192da) (w 0x199e33382189447 0x1d1421b85830ba5 0x160427e4a258d82 0x1ade35b83a4944f))) (q (q (w 0x28a619583250459 0x1c8a4adc95b0bb9 0x28ae37787238e4a 0x282e20883591415) (w 0xd641c94a2d8fa6 0x28c62c982c0945f 0x10445174a3391fa 0x8b42178988946b)) (q (w 0x26260d781a9003a 0x28de33987490c71 0x17d415a82430371 0x142401c836907a2) (w 0x26a60fd89a89473 0x140c51dc8670d51 0x28e62b18a38947b 0x1d94140841710d5))))) (q (q (q (q (w 0xb41ac80b713a6 0x6f44fb826104ae 0x15a41ed83cd045a 0x6340e081870aa2) (w 0x24ca435c5c90a9e 0x90c0dd4a3f8696 0x28fc2fa8a41856a 0x153c1dc8a3910d6)) (q (w 0xd2c4d4859b0b8e 0x16d40fd818706da 0x149c29085b30892 0x28bc4fb486b86fe) (w 0x133437686210d56 0xf742008a3982de 0x28261b6834b1412 0x1b0c51fc9350559))) (q (q (w 0x290e30f86738ce6 0x1f2420884cd0dd6 0x2824284835113a6 0x8b422a82450946) (w 0x61c0f282ef05b2 0x7ec0b785270a42 0xee41b681c1031a 0x2da504c34b06fe)) (q (w 0xe41e483d500f6 0x291e4ee8392948b 0x2ca524c36d13a5 0x6f4016803102e6) (w 0x1e043b28a450a12 0x29243e589570502 0x7ac10d826104ae 0x171c2e483b91412)))) (q (q (q (w 0xd2c2cd854f0bc2 0x149c290805d030e 0x5bc4d485af06fe 0x28260e0886b03f6) (w 0x5bc1b689d31459 0x142452085f30906 0x1644217801d0072 0x1740c3834b1412)) (q (w 0x7040fd85270a42 0xd6451e8a2e9413 0xee42b189f70822 0x15442ef859b085a) (w 0x7ec4d48a090a92 0x149c0e0836d0696 0x26a6435818d06fe 0x2442504c3510a11))) (q (q (w 0xd415e49118072 0x14240de81bb147b 0x178c3c081691222 0x1e020ddc59b0bbe) (w 0xd14140876512d2 0xb1c33e862b0d22 0x98412f81bb0516 0x61c0f587cb0436)) (q (w 0xb403d41bb8382 0x28b424181429223 0x9141218035036a 0xb944c8833a92d3) (w 0x10844b4801d053e 0x13141b6834b0166 0x91411e821f0fb2 0xd14454867292d3)))))) (q (q (q (q (q (w 0x1f241ee828106a2 0x5cc4d684210eca 0x17842e3833b0772 0x7414f859b05ca) (w 0x1f640c684c50696 0x10861238245043e 0x1f245178a430d51 0x6d40d889f7140e)) (q (w 0x7040c689d30822 0x108405589688363 0xb140f28a110362 0x5bc4e987d90376) (w 0x7040c384c506da 0x113c22489110896 0xdfc43589a90b72 0xd2c02e85210a4e))) (q (q (w 0x6ee12182bc8363 0x69414d89870459 0x263c4a186728843 0x19ce4db85008bc3) (w 0x1aa430f86c30dfe 0x17843f346ff945e 0x23b22f0c6ff0ff2 0x27f4503828d12b2)) (q (w 0x178620881c10bc2 0xeb42a483690a11 0x153c2cd46ff9312 0x1bfc2f0829b0842) (w 0x61c1b6834b003a 0x634293852100ba 0x10860ed81df03de 0x10840d581af0bc1)))) (q (q (q (w 0x11240d881ef03be 0xdb40c689a90b72 0x160c2fc41b18a42 0x166a2f0c4390843) (w 0x8b237fc2bb0bc6 0xc5c19689470ffe 0x5bc42a81c1030e 0xa2c14d8299003a)) (q (w 0x1740c3834b0dfe 0x2ae05589948dff 0x18f4356c7250d59 0x2ae0b980aa90d7) (w 0xd2c02e84c50142 0xc4418581689153 0xa8a4a1c5c90b36 0xa344c140d381a6))) (q (q (w 0x1d9c3b48411145e 0x23412649598ee2 0x142c1dc8959050a 0x166c2ef85e30b8e) (w 0xce4116816901a6 0xd2c0e088a91286 0x2361b681870dfe 0xa1419480890499)) (q (w 0xc1449985f29153 0x22a411685c90b36 0x23943c248a98696 0xf3403b80b704da) (w 0xa842b5801d07b6 0x77c0e08187043e 0x12041dc49438516 0x250c11680d30ad2))))) (q (q (q (q (w 0x22a42f485df0b36 0x77c29381870696 0x28e02e81db0146 0x12042cd83110459) (w 0xee42f485df0aca 0x2562454c98b0a16 0x70404688a90146 0x1bfc1a5805d02de)) (q (w 0x148429381df03b6 0x1e4a046c36d030e 0xce42cd80d313c2 0x234115854f0eee) (w 0x149c0ef81db0dfe 0xa34472408d830e 0x28ba051c7ff0fda 0x1a543f386210d56))) (q (q (w 0x8ae4728345051a 0x28bc310c86b0219 0x22a411587f900de 0x23414084170146) (w 0x113c22486ff02de 0xdb41a585b90896 0x149c02e81c1030e 0x14840ed81df06fe)) (q (w 0x28bc4358106811b 0x28ba051c7f90822 0x1f9c343841113aa 0x5bc0518877059a) (w 0x142c2a488a88147 0xd2c22a80df0146 0x28d40d040a386da 0x24305860d0c8e)))) (q (q (q (w 0x19c435382ad02fa 0x39433e82790c56 0x21dc4c788e501c2 0x2ac3c14687851a) (w 0x1fb41a5805d098a 0xa044c2822a8157 0xee420880ab0ece 0x7041b686870fda)) (q (w 0x61c00e801f02de 0x10e2055c34b00ba 0x281c517822b92fe 0x10441dc89850ff2) (w 0x10b422880ab0ffe 0xd2c0518423085e 0x1740e0818706da 0x7bc1bf85270a42))) (q (q (w 0x1332051c1db03be 0x10440b78a2f12da 0x24bc16340ab8ff2 0x1ba4315867d0ea2) (w 0x1044343c16f099a 0x128c0e0836d0156 0xdc23d81408157 0x17a41b480330772)) (q (w 0x14344c285490bd6 0x16bc05180ab0a16 0x149c1a5808d05e6 0x14840ef81b106fe) (w 0xa3418b8946811b 0x153c3ff87ed0bde 0x24740b789bb0a92 0xd2c0ef81db011a)))))))) (q (q (q (q (q (q (q (w 0xdfc29081c1030e 0x59c0b98764811b 0x21dc47280df0502 0xa2c47240a3851a) (w 0x4843b282c10502 0x2ae0b3816902e6 0x1d940b980850285 0x255c00e828101b6)) (q (w 0x2ac227845101e6 0x1e0405187c9065e 0xdb41a5816f13a6 0x2ae4e987ca8147) (w 0x28e1a589330145 0x1e0223dc2ef1419 0x15a41dc8481022e 0xd2c3ec89330be6))) (q (q (w 0x1aac13689008dff 0x27dc0488a2f049a 0x177c2e3850b0772 0x113c2248a110dfe) (w 0x5bc20885b90896 0xca41a5837f1376 0x1f64290852703ca 0xdb40e089d3030e)) (q (w 0xc5408a87808dff 0x17cc1dc8569045a 0xd2c4998591085a 0x28e23bbc7d90652) (w 0x166c25185df0a16 0xb442d7877708aa 0x1bfc4dd82d505b2 0xdfc0c3834b03ca)))) (q (q (q (w 0x1f6429085270822 0x1bfe1b681c113a6 0x97c34384a30145 0x1bfc0f580ab04c2) (w 0x61c1b689d30fb2 0x10441bf805d0382 0x1d92046c08d0362 0x286a051c07300de)) (q (w 0x133a055c0730c42 0x214a0d8c10d109a 0x1594285468785de 0x14341a884388dff) (w 0x263c43a810c8eef 0x22a645f863890eb 0x122421a49018872 0x183430580089267))) (q (q (w 0x183603981f48c17 0x19ea4a1c2f31355 0x38418e831904e6 0x251c472806500d6) (w 0x21d6146887510ee 0x16d43ee82f30fe2 0xdb4303816f13a6 0x211429081c1098a)) (q (w 0x1f724a3c8030f8a 0x2344a381df13a6 0x2360e0836d1432 0x1b5431286850599) (w 0xdb440180e9088e 0xaf2312c4250382 0xbbc514847b133e 0x17442381e5052e))))) (q (q (q (q (w 0x2084312834b030e 0x21bc3384625811a 0x3a44768447128f 0x1c9432e4957884a) (w 0x25824acc63d0cbb 0x1cc086496986da 0x1b3431586371307 0x77c3ee816f12d2)) (q (w 0x10941b689571006 0x2204442844692af 0x260a4b4c42501d2 0x10e4361861f0c72) (w 0x65441b850d06a2 0x25a440181df0fba 0x149c290836d02de 0x1fc44ab818d084a))) (q (q (w 0x149e04688210c4a 0x111a30fc42512c1 0x18a41564625934e 0x10dc454810692af) (w 0x5f40c082ac92d3 0x262613e8344930f 0x149e29389970d91 0x1f3a364c0e50215)) (q (w 0xdb40ef898b93a6 0x10e41c884cc9323 0x18dc36086e9021a 0x12a44b086cd0c56) (w 0x267e0b7836d084a 0x18ea4d4c1170771 0x26ae34a863b8e72 0x1fd24ddc345020e)))) (q (q (q (w 0x1ea440d88751322 0x21d60b781c1133e 0x1f7c0ef89d30f91 0x7041b687e3119e) (w 0x26b44d9801c9323 0x1740c3834b05de 0x130403089e6933f 0x105c3b481730176)) (q (w 0x18dc37484cd0802 0x25843c286cd0c56 0x13141b684a9119e 0x98412f825702de) (w 0x267c197894303d6 0x1740e081870696 0x23429388751322 0x250c4c5462b884a))) (q (q (w 0x21d44c8862b065e 0x7040c3836d0696 0x236046852700ba 0xe1a293c1871389) (w 0x1ac08643878696 0x21d614682ca8c57 0x42a467c9ab0215 0x22405c494380e6)) (q (w 0x22b645684cc9317 0x1f3a4c8c86b0215 0x16f42ec499f8952 0x2ec045841c8bb3) (w 0x230c26749ab8166 0x26b63a986569187 0x3240b0467d8cfa 0x274e24185d2938b)))))) (q (q (q (q (q (w 0xc4e18983110b35 0x22ae1d288ab0dc1 0x273a183c3070665 0x34421949d58e9a) (w 0x17dc477857893c3 0x281e254885693ef 0x238e1a288e30599 0x26a2508c2ef0b69)) (q (w 0x222c0b3816307ee 0xf4c285488b8696 0xe5a50cc50d1353 0x13924efc1f713be) (w 0x27bc21a4a1b87d6 0x1bf22eec3590bba 0x5ac1a04a2d8ea6 0x28e62c484fe946b))) (q (q (w 0x25640864a41855a 0x29160398a4383ee 0x7da524c37f08bd 0x24ec2bc4a4b80e6) (w 0x203c4f0859a949b 0x203e2a783b70a9a 0x111c4f0c5870a2d 0x294622e85b6949f)) (q (w 0x1d42529c0970175 0x24dc2fb4751945a 0x295639c8756926f 0x96419d821f050d) (w 0x86c10f833a94af 0x296e27a852e94b3 0x2c0804a5d8a6a 0x25fc1cd4a5f801a)))) (q (q (q (w 0x298e4a4870094c3 0x114a532c5030baa 0x28f423d4a67896e 0x12cc2294a3d852e) (w 0x10bc22b4a69885a 0xd643394a6b81ea 0x29b607a88108ce7 0x29be42c88a7086d)) (q (w 0x143a538c6f30e21 0x23843844a7386a2 0x13c42a985190baa 0x147445c844691c3) (w 0x29c653886ae94eb 0x87c14c81bd0575 0x26464c8839894ef 0xb9a53cc7490e15))) (q (q (w 0x15ca53dc05b00ba 0x28ec1cb4a7d87ea 0x2a06122814294ff 0x14b2541c871072d) (w 0x1ce43904a8589ea 0x2a263868579150f 0x24b4172825f03d9 0x1d5c2fc4a8b8b32)) (q (w 0x2a3e3868739151b 0x1462548c71d0af9 0x2382544c5531512 0x229c22348e18b7a) (w 0x2a4e21283731126 0x15e2544c4f11511 0x1c4428d4a9590d2 0x1b5636a85890de6))))) (q (q (q (q (w 0x189254bc5810a2d 0x1c02312c4470daa 0xe3c2be46d58e72 0x242e48584fc8e03) (w 0x24da52aca550e19 0x1c9438749378b7a 0x1b0e53c86c28e1f 0x29e621289fd0871)) (q (w 0x13b254cc4b909d5 0x12542734a9b8936 0x26b43844a9d8966 0x26b62a985d48e13) (w 0x299254fc36d0a65 0x140a532c3590aa6 0x298c2ed4aa18722 0x1c9438145db8a06))) (q (q (w 0x2a8e29a85b88e07 0x15fc355ca870d55 0x2a1e03884150736 0x1cda552c1e505c5) (w 0x16f42cf85d71292 0x15441a883dc8e6f 0x2a9e24e85f09293 0x2162554c1150629)) (q (w 0x228442b496592ca 0xac01682c29557 0x2abe08a813c955b 0x1b32558c4251031) (w 0xd642238501145a 0x240a366c4f106e6 0x144297490384b2 0x1bcc39e859e945b)))) (q (q (q (w 0x174a357c3990d5e 0xaea559c43513de 0x10541cd4ab58b2e 0x2ae62cb82be956f) (w 0x2255dc3cd09d9 0x90428746198c32 0x2afe038839a957b 0x59a560c1e905cd)) (q (w 0xc0c19d4ac3812e 0x2b1e0db82be958b 0xa5c429825f05cd 0x1724565c22d1593) (w 0x15f43558398959b 0x13c428c4acf882a 0x214c5648ac495a3 0x6ee0dd82be958b))) (q (q (w 0x272a569c22b072d 0x1a7434d4ad58aa6 0xba413081668d37 0x10542bf4ad7866e) (w 0xdcc278851a95b3 0x2b7611e828695b7 0xaf4564899d1589 0xdcc53a499d852e)) (q (w 0x13c02a80b295bf 0x2b8e066859a95c3 0x2b961b984250c49 0x17f2573c05905c5) (w 0xe3421c4ae994aa 0x1c3639c870c95d7 0x299239cc42514dd 0xdb422b4a658b7a))))))) (q (q (q (q (q (q (w 0x2bb62c7850e94df 0x6f2577c359106d 0x2bc60c28031048a 0x1732151c1890545) (w 0x152c2b845cd8a9e 0xe261a583888ae3 0xd9a27bc34f09ed 0xd3421943678692)) (q (w 0xda61a483688867 0x7aa1b5c34906d5 0x61c0f641eb830e 0x15ce2a5857283db) (w 0x15b22b5c5490ad5 0x6140de456d8a92 0x6e60c281b8837b 0x34a0dfc185037d))) (q (q (w 0x61448140d38622 0x240e2a58a7c8623 0x7422b0c5430ac1 0x5fc0ea41d182fe) (w 0x74e0bf81d283ab 0x13ca0cec17d0339 0x5f40d044f38a8a 0x68e0be81a28343)) (q (w 0x28f20cfc17d033d 0x15244bc4a3d85de 0x222e0ba888a92f3 0xf9a53bc22914ed) (w 0x9fc54343e7895e 0x219612d886494fb 0x2243ec17d10f9 0x183c00446178c2e)))) (q (q (q (w 0x2630a80088c1f 0x9a30ac61d004d 0x18bc06240278c4e 0x18763318218818b) (w 0x862313c6650431 0x19bc12a42198cd2 0xc06344830084ab 0xe92317c6b30749)) (q (w 0x1ae41d246638d6a 0x19a635d83a48ccb 0xfa21d2c6bd0749 0x1be427943e98d7e) (w 0x1a2637d84f28cdf 0x1632279c6f709e5 0x1cbc2c646b38e5a 0xfa63a983e88b1b))) (q (q (w 0x1aca180c7490601 0x1c9412a46b38e92 0x18fe379863e84ab 0x312013c69d004d) (w 0x1d0430e40c58d3a 0x18be3a0862e8c3b 0x183a279c74109e5 0x1d0c313460f8e86)) (q (w 0x198e3a186628c4f 0x1942324c7310c91 0x1cc435046518e62 0x19be398866e8d3b) (w 0x862004c71b0011 0x1c6c33242198e36 0x18b6373862c8ccb 0x1a8a321c6e70c85))))) (q (q (q (q (w 0x1b9c36e46a18dce 0x1ad637386e48d47 0x19a230bc6e70c2d 0x1a3c32646698dce) (w 0x191634786448c9b 0x7232ac68f0ca9 0xd3400e43af875e 0xd261a4801c869b)) (q (w 0x72347c7a50039 0xd2c00e46b9901a 0xd3e1a7801c8697 0x721d4c3a90039) (w 0x1f3400e43b5876a 0x1af6404801c8d77 0x7235fc8130039 0x1fcc00e46dd900a))) (q (q (w 0x1b9e405801c8dcb 0x72379c8070039 0x1dac00e46f78fc2 0x6e00d83b8803b) (w 0xee237cc7a70771 0x5c1dc40118022 0xee63df86f8802f 0x34a27bc18b09ed)) (q (w 0x5ec34740d38312 0x1ae63de86b88d1f 0x1a221a7c18b069d 0x60c27946898306) (w 0x19be0c1866e89e7 0x1af235dc79b0d75 0x1f1c35f46bd8f66 0x1b763d586dc8d7f)))) (q (q (q (w 0x1b9a372c7a30dc9 0x1ebc37946e78f6e 0x1bde3cf86f68de7 0xba200ec7630039) (w 0x4c43246f9940a 0x1c6e29d895c8df7 0x143a392c1951481 0x228c1a3472d8aa2)) (q (w 0xa44147867a8e5f 0xabc15581930e63 0x5c00d88108e83 0x13fa3a1c8430022) (w 0xd1c2c0869310ce 0x1d260ca855313c6 0x18a436a8a390551 0x154c2ea874f0e96))) (q (q (w 0x77c2974753832a 0x1dae50982c88ec7 0x9242f847a58eba 0x96414447a78ad6) (w 0x168447d82aa8513 0x168c49283408f7f 0xa042a98ad88f9b 0x1fce1b987e88fc3)) (q (w 0xd32402c28111b9 0x17b2403c92d03ba 0x222442c47a78f4e 0x19dc38184fe9013) (w 0x6543a982a90b02 0xc7c3a4480b8aa6 0x1614405474984fa 0xa2c16447538ea6)))))) (q (q (q (q (q (w 0x203620080bc9017 0x204e12c82650165 0xa64432c0350575 0x1c8c4f448fb94ee) (w 0x154c1a389258d2e 0x109c4b9495d84fa 0x10441cd49738852 0x27a6454843a93c7)) (q (w 0x28841cd4a05821a 0x28e60c685009443 0xaaa520c8bf0875 0x24d648288bf126a) (w 0x19ee0e281cb0cf5 0x1cfc34d816f1311 0x91c0de4a778b52 0x164c15d82bd006a))) (q (q (w 0x7ca543c5f50be2 0x23ec15e4ad98382 0x38430848fb8532 0x2bd624f813e95e7) (w 0xe9257bc4a71255 0x43a203c407081e 0x164c2f940c18182 0x2be62aa8576821f)) (q (w 0x2b4257dc59108ad 0x1a2c1914afd8392 0x5bc1a2468b8c3a 0x2c0613e834695ff) (w 0x7ca581c5430af1 0x2602582c17f02fa 0x26062e384bd085a 0x2c1e21780f301ad)))) (q (q (q (w 0x2c2606c81130536 0x2607780090c65 0x18ce33487170ac1 0xe9238bc0e1020d) (w 0x133c26684890956 0x2c3645784ca9617 0x2c3e24284a715ee 0x384588c2950591)) (q (w 0x2c5632e873a9627 0x22fc21c45a98b52 0x121425384ca962f 0x225443184369633) (w 0x132c37586e9117e 0x2c762e485f09637 0x6f258fc63b0219 0x1cc0fc4b21847a))) (q (q (w 0xe6a592c18d1647 0x21405e4b278d56 0x2cae2c282c69653 0x2cb603983590735) (w 0x2ca597c483086d 0x133a598c0930112 0x13fc3d84b33881e 0x2bca59ac17d0306)) (q (w 0x225431b4af381ca 0x2ce62a984fc966f 0x211259dc48b099d 0x2cf62a185470baa) (w 0x2bfa59fc5bd1359 0x169c39f8b418d36 0x17062e085d69687 0x20424dac5531369))))) (q (q (q (q (w 0x29b25a2c0f301f2 0x151c2fc4a6d81fa 0xb0414b82f6968f 0x17e25a5c2c31693) (w 0xd025a6c2511656 0x19044c14b4f862e 0x2d4e2d3873f16a3 0x25ea5aac54509fd)) (q (w 0x2d5e0c3854b04c6 0x7d25acc2510599 0x17025adc17f02fa 0x5bc26545c18636) (w 0x2d7e023851a96bb 0x4325b0c25115a1 0xf9428b4b6380d2 0x2d7e0228b5e96cb))) (q (q (w 0x13f25b3c6410e7d 0x1cc5ad4b6989e2 0x2dae2e285fa96b7 0x13f25b6c58909f9) (w 0x2d9c2d34b6f878e 0x2dce25585f696e3 0x17525aac54316a9 0xe41a44b75944e)) (q (w 0x1b2603186c896ef 0x1af25bcc0c3086d 0x2dee008801b002e 0x2df60cb806903f1) (w 0x41a5bfc63f020d 0x16a40fb4b7196e2 0x169c58a81f89703 0x4344ac81f8962b)))) (q (q (q (w 0x2e0e4ee873c92b3 0x2dda5c2c4030999 0x3ec1754b77830a 0x2e262518458970f) (w 0x2e225c5c3170e6d 0x18c40774b8986da 0x150c2a284fc8c63 0x2e3e2e285f8971b)) (q (w 0x2e461be869d0d6d 0x1b725c9c31b0681 0x207400d8011002e 0x13344b6839a972b) (w 0x2c7e58f869492db 0x2e660398b97868a 0x17ea521c1c31485 0x284c1664b0d961a))) (q (q (w 0x25be4b784ce9737 0x1d1a5cec0fb0f29 0x109c21a474780e6 0x18ec34a8340973f) (w 0x127c24b87429743 0x2e962e485f29747 0x2e9e31e86ad0735 0x13f21aec35d072d)) (q (w 0x29043754ba994c6 0x2eb61b684589757 0x23ea5d7c0850171 0x28f40de48fb8612) (w 0xe5a5d8c2ef141a 0x157c2ed4bb386a2 0x10d22afc1910642 0x29645d845db917a))))))))) (q (q (q (q (q (q (q (q (w 0x2b163438ac5117b 0xd025daca130e25 0x129c33449cb9396 0x9bc5214bb78956) (w 0x12ac25386b69487 0x23ae47586569773 0x2eee36386ad13f1 0x7d25dec8950bf1)) (q (w 0x1d742fe48eb91d6 0x1cc13e8b96977f 0x2f0e1f5841c9783 0xaea5e2c48b0995) (w 0xdf25e3c189030a 0xdb422d4bc98d3e 0x43442684cc9797 0x116c2ca852e979b))) (q (q (w 0x2f462458802979f 0x266e24585531335 0xb225e9c16f1781 0xd1a5eac69110e6) (w 0x256e190855b12b6 0xd2c0c489b90771 0x98c0f54bd7869e 0x23fa5ecc52f0a56)) (q (w 0xcbc16048ff8c76 0x13de2a684f697b7 0xb1422889451515 0x132c460843697bb) (w 0x219643282bc9183 0x237a5efc1c91511 0x10bc1a648df8b7a 0x202e509880a97c3)))) (q (q (q (w 0x2a925f1c0970171 0x19044f34be5866e 0x2f9e04980b293cf 0x2f7a5f4c5990581) (w 0x1bc44e34bdf84fa 0x2fb61f7857297d7 0x2f404980850dcd 0x2fbe0b98b090176)) (q (w 0xdf25b0cb610689 0x2fc61cd839300ca 0xb2a5f9c1cd058d 0x185c5798bf5839e) (w 0x145a5fbc66b0cce 0x75c1714bf987c2 0x2ff611c819c97f7 0x1752452c8a50995))) (q (q (w 0xfd41c44bff863e 0xc3c2e64c018a3e 0x301606884329807 0x226a603c6f10e79) (w 0x994050489b8b7a 0xec425a816302c2 0x302635987548143 0x16da605c5bd13ed)) (q (w 0x16f45264c0d8c02 0x1d6c2fe4a4d8aa6 0xd6452088d2981f 0x105459387e091a7) (w 0x2b3e1b98ace8fc3 0x14424e9c9d309c9 0x13c5164b278aa2 0x1ba44378444945b))))) (q (q (q (q (w 0x154427e4c118996 0x98c29481ec9827 0x1044479452980ba 0x30561b8851691e7) (w 0x28ae2be8a2b099d 0x17ca60bc04d0d75 0x2342964c198aca 0x26946074c1b8a56)) (q (w 0x13d42844c0f9096 0x95c0594c1d8a6a 0x3dc35d4c1f812e 0x36435d4c2181e2) (w 0xa5c57386869847 0x309602c81ec95cf 0x306a613c26d0af1 0x16d2614c53509ea))) (q (q (w 0xf9c1f44c2b8a6a 0xf9e44a886f06de 0x15da1f4c4f11671 0xd644874b3991de) (w 0x1bc5674c2d89e2 0x30be0378ab6959f 0x293e4378927149d 0x17d42e482471595)) (q (w 0x7b2565ca0d0be2 0x1a9c1cc4c3184ae 0x30d648584389867 0x2b7a50ec32b1439) (w 0x36c5634adf884a 0x116425c8ac4986f 0xa5c53d845d01fa 0x30e64cc8438958b)))) (q (q (q (w 0x308a61dc4f109fd 0x54409d4c2381b6 0x22842fc41498292 0x10da61ec5bd02a3) (w 0xb1a236c46708da 0x31060bf8c3f8302 0x1cca621c0e9088d 0xb24622c5a310e6)) (q (w 0x166a624c28d188f 0x2dfc33c4c4b89ea 0xc7c3a94c4d8556 0x27a64f48106989f) (w 0x41a0a2c14501fd 0x12a44444c5182de 0x3156464843498a7 0x139262bc9070555))) (q (q (w 0x10042724c5982f2 0x286e25b8a1a98b7 0x2e0e2d18b83072d 0x6e262ec5bd0e55) (w 0x1dac36b4c5f848e 0x24f6300893c98c3 0x13aa631c6c10871 0x18a43834c658832)) (q (w 0x31a60b5814298cf 0x31ae39586710555 0x2332636c75109f9 0x1d3c4a848cd88ba) (w 0x2f565ea834098df 0x31c62fb8a550a2d 0x16ca639c69b0e0d 0x120c2724c758a6a)))))) (q (q (q (q (q (w 0x114c02d845498ef 0x3e41c0845898f3 0x31f618f886c98f7 0x14ac0f383f90ae5) (w 0x3e422d4c7f8a5e 0x117463f84589903 0x31fe1c2852f00b2 0x15da641c3690a19)) (q (w 0x310a642c4fd10d2 0x5d4273487190e2 0x322607482ca990f 0x311a645ca150e25) (w 0x16442f84c478b0a 0x323e2c88c78991b 0x15b255dcabb0be9 0x13d42864c918496))) (q (q (w 0x325625d84e49927 0x10e264bc4b31261 0xc844eb4c5798ae 0x126c0ba84e493af) (w 0x326e074888e9933 0xa0464ec4150af9 0x3286124856c993f 0x16e2651c4950901)) (q (w 0x9f42be4ca58a72 0x2efe5098bbe994f 0xda42f580370585 0x6b4286850b130a) (w 0x22c42fe4ca985e6 0x32b645481089957 0x114a657c4a30999 0x7841074cb18712)))) (q (q (q (w 0x32d621684549967 0x16542868c5f0a11 0x32de0ef820e98bf 0x32e62f985510afd) (w 0xe2265dc40109d1 0x77c1734cbd80ba 0x330612281b8997f 0x25f2661c2ed0579)) (q (w 0x2f82662c2ed035a 0x2f8622c8455070a 0x23661c2809311b1 0x331e24d808b0275) (w 0xaea664c25d0ae5 0xe92665c1ad0532 0x21ea666c3c708ce 0x6e243dc48b0b7a))) (q (q (w 0x14241218ccf8072 0x13d43b14cd18a16 0x8b41948ba499a7 0x271606389c4974b) (w 0x325e249842d192d 0xcd44bd8c190459 0x22341644cd5866e 0x335e437887301d2)) (q (w 0x17b412483030459 0xac1044cd98be2 0x1cc41554cdb806a 0x159e2b3850e8e63) (w 0x2502669c53719a5 0x109462149418952 0x23843e24cdd934a 0x2f4c3d6845d181a))))) (q (q (q (q (w 0x2b1c0d587b10f32 0x1ea407e80f50d1e 0xaf418b8a1f02fe 0x1b3266fc2ef052e) (w 0xcdc3be46cd884a 0x1a3c07b877c99c3 0xa5c15e80c719c7 0x33844bd8a3d05de)) (q (w 0x2b8a672c17b0f76 0x8b434784f7061e 0x5ec0d281dd03be 0x2b2a571c2970f76) (w 0x2f4c3d68601093a 0x33941738ae30f32 0x25ec15d82bd147a 0xa5c0bd87bb19c2))) (q (q (w 0xcd43be4acb85de 0xaec0d98ce5845a 0x5ec3dd8ce112f6 0x25ee1778acb052e) (w 0x2b9c06389b30d1d 0x2454177897b0d0e 0x36c347497b85de 0x31c3be80f71597)) (q (w 0x2e865d0810699c3 0x2382673c23f19b5 0x1c2428c4ce982fe 0x33143cc827d1496) (w 0x60c0bf8ce90f62 0xaf418b897b0f8a 0x1962674c2ef052e 0x1ea452584250d66)))) (q (q (q (w 0x2a8c3cc845d04fa 0x60c0c0817f198a 0x1ed44bd87c50b7a 0x2cd2674c2ef19d2) (w 0x1ec42a989ad14c6 0x25ec3e285bd19d2 0xbbc14b82bd062e 0x117c21e8cde99d3)) (q (w 0xbbc2db8ce119d2 0x1e644ae87b099bf 0x337c3da85390a6a 0x33a43d6816f1422) (w 0x1f1414b82bd062e 0x181c67082ef12f6 0x25764bd8ce119d2 0x337e3dd817b1451))) (q (q (w 0x33864ae82ef1592 0xc44347824515c1 0x1d8419a80d9045a 0x5ec0b5816d0efa) (w 0x6b457147618f76 0x1b413d8b9695c7 0x2ec09680b699d3 0x2b240bd8ce4825b)) (q (w 0x257434387bb05de 0xa5c67082bb0366 0x31cc59a417b85de 0x1ec413e8553068a) (w 0x25ec3e2876102f6 0xaec1738ae30f32 0xa5c67082bd147a 0x257434382ef1592))))))) (q (q (q (q (q (q (w 0x5fc1b9851a82f7 0x14643da47618306 0x5fc5ad87990a6e 0x249c39f86610306) (w 0xd6428047bb8e66 0x219c3dd87b112bb 0x60c0be859f0e6a 0x3f447b47bb8f82)) (q (w 0x1eee0bd87ba91ef 0x25722d4c5a916b5 0x1ec44bdc18302fa 0x168c5b3810c95c7) (w 0x77406c8aca966b 0x2d9e176829705ce 0x338c0d5802b041d 0x31c17687bb05c2))) (q (q (w 0xb8c02c8aca8f77 0xa5c5b380c70f76 0x3dc34747bb85da 0x75c19b82e901e2) (w 0xaf415f81ab19be 0x1df43dd82ed052e 0x1df60f28a848d1f 0x1e640bd85a90f81)) (q (w 0x1b4086417b8d1e 0x1a3e62282c68b53 0x5ec3d0818102fe 0x180434787c08f77) (w 0x5ec3d0818102fe 0x2b2e0db8368950b 0x5f40c0817f11d5 0x2a142da82f30f32)))) (q (q (q (w 0x1eec3e0817b0f42 0x16d4179879900e6 0x23ae3dd87c1150a 0x7d432b8873187d) (w 0x1e840be817f00e6 0x33743884b6782f6 0x1ed43d48adb06e6 0x14ec29c8a510f62)) (q (w 0x23ac5b3879905e6 0x5fc54287bb0f82 0x11123ddc17b0f42 0x6cc37f4445934e) (w 0x154418b85f291d7 0x133c2bf872f0906 0x269e140841702e2 0x116a46cc07511b1))) (q (q (w 0x2612542c59b0a46 0xff42b94b67836e 0x31063418c40987f 0x25ec4e484890c65) (w 0x2bdc25584110aee 0x284c378875d0bfa 0x1c0c39182c70d0a 0x85c0c0817f1882)) (q (w 0x1eec3d685cf0f72 0x146210bc17b0f42 0x1a042fc47bb95d2 0x31062de82c715d3) (w 0x5ec3d0818102fe 0xda20bdc2170f8a 0x31ce017821787a6 0x32225adc65d16b5))))) (q (q (q (q (w 0x17ea644c18102fe 0xfd41c34cdd8eaa 0x1422670c52d19bf 0x263c3d04ce3879a) (w 0x25ee494897a99cb 0x3222675c2f10b71 0x1e740be88ed1176 0x19c44c3417d82f6)) (q (w 0x60462e817b0f3a 0x261a0c0c4250306 0x60e0bd879d11aa 0x15aa46ac3171241) (w 0x2cca62ec3db0496 0x60c3e04b338912 0x1ec44bd87608307 0x1d8629c853b0f6a))) (q (q (w 0x19da3d8c2f10b6a 0x1e644c387b596b6 0x60c0be87a10f62 0x1e723d8c17b0f3a) (w 0x2c123e0c17b130e 0x9f43e086770cba 0x1e8422f8cea92f7 0x1e643b0843d02fa)) (q (w 0x6043e2860112f6 0x294a0bec1830f62 0xfb427641818506 0x1e862e186b28ec3) (w 0x2dcc1f0858312c1 0xf1c1df857e8f63 0x258614e8aa88f8b 0x33924bdc16f1305)))) (q (q (q (w 0x5ec3ce817f19d6 0x1ed43cc867110e6 0x294e29d8ae2930f 0x12244c786311771) (w 0x10444e48107099a 0x261c22e87ad02de 0x1ee4003800502fe 0x5f43d4817b0f3a)) (q (w 0x1bc431f867110e6 0x1ed43cc8a530cf2 0x60c3e086770e06 0x1e622898e800b) (w 0x2aea0bdc03906d1 0x2eb428d417d8932 0x45c2e6859a82ff 0x17da0c1c31301a6))) (q (q (w 0xf6c648463194aa 0x1e761778ae68f33 0x331a3d4c0f911b1 0x150c66647ad82f2) (w 0x1bee1d886fa8f6b 0x33a2319c5430c65 0x9e44ad47b982da 0xf9e25783e68f83)) (q (w 0x1fa46cc53b1951 0x303a03ec07d0016 0x10141f3407f8952 0x256e1778ac487cf) (w 0x261e24284890749 0x50a4c9c4f11325 0x24d439a4a5398ba 0x284c4c74abb8b4a)))))) (q (q (q (q (q (w 0x66c1564ac58392 0x161c27d8ab295c7 0xbc42da4ab38b02 0x241e48382ae95cf) (w 0x23f2582c175023d 0x166a5adc5c7092e 0x1b0c56d44f789ee 0x32261e985f4988b)) (q (w 0x310a648c2ef0b6d 0x1cc1b98109110a 0x38c2234ca981d2 0x331e1b9842b8856) (w 0x319e1568c670a01 0x2162666c46109cd 0x82a442c107110a 0x3a45494ce58a76))) (q (q (w 0x33b617e82c699d3 0x145a4c6c98d0a31 0x33c62788cef86e6 0x2dea679c0e90211) (w 0x1040e84b7b9066 0x167c60384ce8083 0x33de1b9844699eb 0x33e61aa855509f9)) (q (w 0x2b541a34cfb8b0e 0x123c500843495ab 0x139a500c879117e 0xd6c4b947618ec2) (w 0x17442ac84370876 0x12742f94cfd800a 0x3406128857c99ff 0x15dc2be82350c65)))) (q (q (q (w 0x22c645885f69a07 0x1162661c2971985 0x1162682c05900ba 0x2f82683c04d00a2) (w 0x6400684b901e6 0xf142ab88f49a13 0xf16002850109fe 0x342e2e184ad0bed)) (q (w 0x17e2686c17702c1 0xd8421c4c47988e 0x12b425788f486c3 0x291c39e4d0f800a) (w 0x1a6c19f4a478b46 0xaaa689c74f1a23 0x10640084d15851e 0x15942f64d178836))) (q (q (w 0x143a04d198f4e 0x19ee002867a8e83 0x183a305c0050c15 0x144b9460f800a) (w 0x1866002861892e7 0x185a308c0050c21 0x143354617800a 0x19b6002866c8cd7)) (q (w 0x1872333c0050ccd 0x14313461d800a 0x86600282188c4f 0x23d2004c0050011) (w 0x1434548f5800a 0x2bce0028af28d17 0x1cc25fbc00517ed 0x14ec6754005800a))))) (q (q (q (q (w 0x14e429d882e8e63 0x185c32981d29a37 0x347e30b866a9a3b 0xb9a690c3770a35) (w 0x14dc2964d2390fe 0x1f3a692c4f503be 0x502693c817032a 0x3401a8031023e)) (q (w 0x68430b864a9a53 0x199c32881d09a57 0x34b625785fc83a3 0x24e2697c45d1819) (w 0x10442be4d318822 0x2c6e2548b1a9a67 0x129625284851181 0x6c00880170de5))) (q (q (w 0x18641d248c19052 0x100c1b783929a6b 0x10bc07a84549a6f 0xf461e88c889a73) (w 0x82a644c1950559 0x17b269dc211005a 0x9240a14d3d8b26 0x61c50b4d3f8496)) (q (w 0x29fe53f84fc942f 0x35065f0838908b1 0x15da6a1c1b50a21 0x1ccc44a85f707c6) (w 0x28326a2c73b0e46 0xe142974d4785da 0x75c4d84d4983c2 0x26c617882e905ca)))) (q (q (q (w 0x1d5a6a5c3531a69 0x17e40f98d4d8cb6 0x143a0f9c5bd0392 0x25cc21c4d4f86d2) (w 0x2a7e0e08a9e9aa3 0x19d26a9c49d0be9 0x1cfc39a8629117e 0x15242a785ee8ceb)) (q (w 0x5ee0bd850a9aab 0x15342a483ad0a12 0x279454f8a4a875b 0x14b254fc54d0a96) (w 0x1441c34d578382 0x356e0ca81f89ab3 0x3576296805d0a55 0x32026afc54d0a96))) (q (q (w 0xe1c2994c81870a 0x358e6aa88469ac3 0x235a6b2c42500fd 0x19040844d67912a) (w 0x2eb65d6851c9ad3 0x292a6b5c55b11e9 0x33ba6b6c51d0e12 0x7240fb4d6f8b12)) (q (w 0xb8c61282e49ae3 0x19844b58a9e984b 0x2a7e2bf87290e42 0x292a6b9c1c11495) (w 0xdc1b44d758cc2 0x35e62a985789aef 0x333e2858ccf0a11 0x35ee2a685490442)))))))) (q (q (q (q (q (q (q (w 0x7aa6bec0df0ed5 0x35ec4194d7f80b2 0x360e1ac89f89b03 0xdb42d3873d13ba) (w 0xc5c18f8d629b0b 0x361e1b68a2e9ac7 0xe1a6c4c0db0695 0x24b422a4d8b88ba)) (q (w 0x17e42c08cee9b1b 0xa5c40782e69b1f 0x1a5c3918d32901f 0xeb44194d91868a) (w 0xc6418e866c9b27 0x231e463833e9b2b 0x365e14782910cf5 0x366624586130fd9))) (q (q (w 0x23126cdc43d08bd 0x192433348c582de 0x34cc5a087289b3b 0x367e21289ec9683) (w 0x368607d892d08b5 0x7b26d1c0850169 0x2b920ffc04f03fe 0x15242854ae581d2)) (q (w 0x1c245684da58a9a 0x36944198709935e 0x20ec0f6800b0372 0x1f643f682270442) (w 0x362c2d949af8382 0x306c0f4852b1052 0x28442a683b3135e 0x152c17887d904fa)))) (q (q (q (w 0x227c1c5857c935f 0x219c49387291326 0x9f432c86570cc2 0x1fb40ca827d1646) (w 0x20ec17887d91422 0x152c2a689af0a5a 0x264e50882f11b02 0x26be2968d5f03d5)) (q (w 0x360640e845d0b65 0x271c6d3c49d1051 0xc5c1a086990de2 0x15242f684831aaa) (w 0x369a6d4c8470a9e 0x211c2f68da902de 0x26ba6d3c5490a9e 0x26be2a682270a96))) (q (q (w 0x36666d382f31b31 0x1fb418f886d0ffd 0x36a64c98da705e6 0x19c44398c9b1b01) (w 0x1fb46cc88291b52 0x36064c987ff05e6 0x7cc419818d1b49 0x9f441d81c91512)) (q (w 0x369c6c087d9135e 0x264e2da89930ffe 0x15242a7849d0bd9 0x271a6c0c8291513) (w 0xcbc2f984831756 0x36661ac85490a9e 0x252a6d3c27911e9 0x120c2f98317126a))))) (q (q (q (q (w 0x252e6cc87ed11a2 0xeb4208883306b2 0x20a40b785490a9e 0x31f21d6c9930c02) (w 0x31f646b875d0c52 0x264a6ccc1c1131d 0x14aa4c9c3ad132e 0xecc2a58d5f1b16)) (q (w 0x24a427e43b38a9a 0xecc41d84f119e2 0x117440e855306b2 0xeb442389931052) (w 0x29321d9cd930b72 0xbcc3ec854b84fa 0x24a61d983ad108e 0x264e1788c7d0ffd))) (q (q (w 0x1fb418f87530fb2 0xeb442383b31252 0x20ec13e81f28ea7 0xbcc3ff89af0fb2) (w 0xecc1d6884705de 0x1d4c4198da5031a 0x1fb44c98d7a83e7 0xecc3a9883303e6)) (q (w 0x226a0f9c3ad108e 0x14621d6c5530822 0x219c3868c3b03e2 0x1d4e18b8a648767) (w 0x10ca44dc1c915c9 0x203c2cd81ed0026 0xedc113854f052e 0x7cc29a853b0a9a)))) (q (q (q (w 0x1c2c45f8d9e844f 0x23421dbc48319e2 0x20a41ac841102de 0x120c1db881d14a2) (w 0x20ec2a4854f0bda 0x7cc29d88330a72 0x203e2de8a8e876f 0x154c46b835918d9)) (q (w 0x13c41db8929908e 0x14e441d853b1066 0x23c467743b783e6 0x13f451d839291e3) (w 0x15242a7894a9327 0x14ec41983590822 0xedc300882902de 0x13c449481f30fb2))) (q (q (w 0x14e429d883b1066 0x1fb21dbc1f30fb2 0x88418b831f1762 0x2a7a494c3b703de) (w 0x7bc27c853d0aa6 0x9f425488c49297 0x2f4c1db48c58822 0x155c2aa88f4935f)) (q (w 0x16ac4d78d809477 0x9f448c4a9f83e6 0x290c3ff4ae5876e 0xc6c1908bb11a1e) (w 0x1fb42058ad5062e 0x1d263a4894b0b7a 0x884606884700e6 0x20a413e81f30a82)))))) (q (q (q (q (q (w 0x2b941db81ef135e 0x29344234a439066 0x9f4521881d1a5e 0x20cc1db89af1052) (w 0x2a7c3a488469487 0x290c22e881d00e6 0x9f40f985410442 0xedc0f789af1052)) (q (w 0x211a110c83315ca 0x20a413e8c0d11be 0xd1a3a4c3b7135e 0x1fb46b18a43963e) (w 0x207444d87ff044e 0x1cc3a485ab08ba 0x7cc11085351076 0xedc4d7882904fa))) (q (q (w 0x222444687a48443 0x26b23a4c0e910ae 0x9f449487a59a26 0x274a444c833076e) (w 0x1d5440e88790972 0x22243ff88570e92 0x9f40f9894b0802 0x20cc2a9816b076e)) (q (w 0x1e4c60688470b7a 0x24a64d788290442 0x218436a8ab309f9 0x120c2e9874b06b2) (w 0x154c4a5840109ca 0x211c2de89290946 0xedc13e81f3181a 0x26bc414822102d6)))) (q (q (q (w 0x27bc4f648619066 0x13a424189298ba6 0x1ffc20087490946 0x154c2de894b1112) (w 0x20742128a89108e 0x20cc43085ab08ba 0x5ac1db827d03e6 0x21864d788290442)) (q (w 0x207425c80fb1b19 0x143c1a8839706e6 0x7040e4818d0ffe 0x19844b58a4b03f2) (w 0x15342a4875d0eae 0x211c2de85f900e6 0x1e4c1db827d181a 0x14d441d89af1052))) (q (q (w 0x27922a6c1f310c2 0x10042be87938d56 0x120c4b384a309d2 0x1ffc11387ed0c26) (w 0x226c21283730b7a 0x1174544881d108e 0x14d441d854d0b56 0xedc13e81f310c2)) (q (w 0x26bc414822102d6 0x89e407889e8443 0x1d5c2c3870d19dd 0xede1b985f712ce) (w 0x25322a6c1950551 0xa34544882902de 0xbc417987ff0fda 0x8842d68d55062e))))) (q (q (q (q (w 0x2fac34c481d83e6 0x355418b816f068e 0x153c2a485ed0906 0x9f40f982210b5a) (w 0x16b46c0881d0fb2 0x1fb240ec1f30442 0xbc417987ff18fa 0x218640e88470442)) (q (w 0x7cc29a8a4d1065 0x1f6413e881d108e 0x3534525483390c2 0x222613e81c911ae) (w 0x235c4a5c8db067d 0x274e02b8388935f 0xbbc3f68d63135d 0x20cc41d88890ffe))) (q (q (w 0x211c43087d904fa 0x7cc11085ad103a 0x8861ac843883e7 0x199a3ecc06b15e5) (w 0x122c46947ff95e6 0x14045fe84fc903b 0x20ee1ac89349067 0x21860c8827503f1)) (q (w 0x234e0cb83630a01 0x33fa544c9730441 0x2a7e2a4854f065e 0x15f2559c46d11e9) (w 0x1cc1cd4ad587c6 0x199c0e3861095cb 0x2ec613e857e963f 0x18625f5c27d067d)))) (q (q (q (w 0x33fa5fec0e301ce 0x22743994c6d862e 0x210c6a6c5a31a27 0x16c1c34d5583e6) (w 0x358e13c833e9abf 0x1b6c2484d7b8642 0x1b6e1e186658cca 0xf0c2bf833d1575)) (q (w 0x1cec39183bf078e 0x9cc3354d818b3e 0x18bc56a8b8f04f2 0x360424886d90d46) (w 0x1c8c39988950a82 0x1cd445f846d0e76 0x7cc4218d550b3e 0x20a44238a9f0fda))) (q (q (w 0x1fb621084368a83 0x22fc39988950a82 0x7cc421859f0e6a 0x153c63683408a83) (w 0x167c39f869b0a92 0x15040f98843108e 0x18242f745419052 0xc5c26285490a9e)) (q (w 0x169c39f869b0682 0x211c0b781f31086 0x189c32745418a82 0xf8c1f283928a93) (w 0x15262a481d28a9f 0x1502414cd670e65 0x7ce0f98843187a 0x28022a0ca970bf1))))))) (q (q (q (q (q (q (w 0x341b44843884a 0xabc0c78740908f 0x280624185ec8e83 0x17dc54bc5810a31) (w 0x31b60768610953f 0xcfc4c781f10551 0x7c634d8a130c52 0x15fa6aac35b0875)) (q (w 0x122c39b4d818476 0x367e24184ce9b27 0x369606d80d90d79 0x111a402c16d1009) (w 0x36a65fe861906f6 0x1caa6d5c467173d 0x1b7c2484dad88d6 0x36be21282208dbf))) (q (q (w 0x5d43c04db1917e 0x36d645f82209b67 0x7d40fc825103a9 0x36de031810883ab) (w 0x18c223804903e9 0x16ec2fb4db981ce 0x199a6dec5f31b77 0x7e4128865104ea)) (q (w 0x4220eac1f503aa 0xe3408441f580e6 0x10946dfc439088e 0x370e27c8a789b83) (w 0x12bc2de88430749 0xdbc1d24dc5895a 0x6641574dc797fa 0xdbc69a4dc9863a)))) (q (q (q (w 0x71447a4dcb86b6 0x373e17f872a9b9b 0x14ba566c1f31599 0xf842bb4dd183d2) (w 0x63c18e82ae9ba7 0xa340c7887c9bab 0x24c02f4dd7832a 0x1b641b7862e9bb3)) (q (w 0x199a6edc3c30922 0x158213bc27704e2 0x121c35b4ddd878e 0x12744114ddf891e) (w 0x378e24e87969bc3 0x372e1a983751b95 0x19926f2c1751999 0xc466047c58f8a))) (q (q (w 0x2b5423387c49983 0xa9e153872a8f8b 0x379e0c4818705c5 0x6e2588c0eb1621) (w 0x7cc1164de98aca 0x1be60f986f8845b 0xca238dc1f30e35 0x7cc514432983e6)) (q (w 0x25de0f989769453 0xc42445c1f31115 0x7cc4ce431183e6 0x460f98010933b) (w 0x6a00bc1f3002d 0x7cc66a401b83e6 0x33660f98cd899ab 0x345a5d2c1f31749))))) (q (q (q (q (w 0x7cc4d84d1783e6 0x7ce0f98a169363 0x373a50bc3bf0725 0x8e40d14dcf8526) (w 0x3b41ba84469bd7 0x37b630c8dc486eb 0xba26f7c0110ded 0xd645c64df181ee)) (q (w 0x4400d86e49be7 0x37de00d86be9beb 0x1b9a10cc2190dc5 0x1b8e008801b002e) (w 0x37ba6fcc8a719ed 0xafa6f7c01b002e 0x15e26fdc189030a 0x6c35d4dfd8e46))) (q (q (w 0xf342f64dff8022 0x380e042803a9c03 0x324a702c043088d 0x5c6fb4e078a6e) (w 0xc743354df78022 0x13c42804e098632 0x383667b882e9c17 0x381a707c5530a05)) (q (w 0x25c0594e11835a 0xdb466987f29c27 0x22408a822c9c2b 0x385e1948143027a) (w 0x351a70cc6470341 0xcd41164e1b835a 0x6946a34e1d866e 0x388612185f49c3f)))) (q (q (q (w 0x388e18e81990551 0x37da104c04d0411 0x5c6ff4e258836 0x37d600b8df49bff) (w 0x34ae012831d1a55 0x8b2713c3631a69 0x37c2557c329155e 0xd6c6a54df183ba)) (q (w 0xd861b0860e9a97 0x38a607880f70de5 0x22fc39f86411b7d 0x1cd4212873310de) (w 0x99c0b34dbf8b3e 0x38b648a87969c57 0x1094717cd4b0871 0x12b42cf8735117e))) (q (q (w 0x36fc07380e3095e 0x1ccc44a8c469b7f 0x38ce0748e318b3e 0x1e8248bc337122d) (w 0x6b464947a18d12 0x334c4818d249927 0xaa611c82a89c6b 0x27ce70e89f30459)) (q (w 0x353271bc6111bbd 0x371c2214dbf9b7e 0x38e611b81a09b8f 0xd646a586190f41) (w 0x12bc6a547a186b6 0x77c28c88389c77 0x54271ec5450382 0x36fe6df8e3f8a8e)))))) (q (q (q (q (q (w 0x6143cf8a1f0f85 0x28a470e8bfa9c83 0x2fee14b82bd0376 0x390e07b80f11021) (w 0x1d2c3f388c913d9 0xc5c11f895119ca 0x23c09d81390906 0xb8c70e814f10b6)) (q (w 0x216e07b80f10dee 0x2b6e67b88b915b5 0x29d63f48e1514e9 0x29d456dcadb0fcd) (w 0x7040ef8a758fd2 0x109406f885b1c2b 0x36fc3f781751c82 0x3386670852e9c8b))) (q (q (w 0x240c2964e478a72 0x14e4725c52f1c93 0x26943ad85f89c9b 0x39463f48e4f99ee) (w 0x1e32729c6a9072d 0x331415e818d0ea6 0x1e543c18a1f052e 0x38b67168782998b)) (q (w 0x1fcc44f88b919ed 0x2fec66248b98fd2 0x395648a88491c82 0x5bc58dc48b1635) (w 0x39566df8e549caf 0x387a72cce430f29 0x387e19b8e1d1452 0x77472c82e90f2a)))) (q (q (q (w 0x395406c80db1022 0x1f8272acdbf0f86 0x38b23f0c35900de 0x36fc7208bfb198a) (w 0x964104810097f7 0x28a40eb82e31c3e 0x143c35e4209852e 0x17541a883590aa2)) (q (w 0x1b3c45f88790872 0x39343db842519ee 0x62c0c380150b7a 0xae410487c70446) (w 0x37c21e8317065e 0x1b9a104c0db01b2 0x1af417181df185a 0x63421280f71c3a))) (q (q (w 0x14e4277852e8573 0x30b41ac878f121e 0x4043c681dd14f6 0xa5c212843d0572) (w 0x117a15cc1a5031a 0x2f1c15c4cc58c02 0x36c104847b1c36 0x82672a8bfb01b2)) (q (w 0xcec403834f141d 0x267470f80d901b6 0x2b24173818703ba 0x395414b82090d0e) (w 0xb846738e1c8413 0x235c52a851c8573 0x22fc0718e2e941f 0x12b4257851d0e16))))) (q (q (q (q (w 0x122c39c4bfb81ce 0x387e3f28ce78952 0x1e7c716ce1d0f05 0x1fc40a3885a9c83) (w 0xb843cf833114b2 0x1e7c2128e2d05ba 0xb761048dbf0fde 0x1b0429d81af0eed)) (q (w 0x1fcc45c8a4f0fce 0x1fa46df87ef084a 0x1dde07b878285c3 0x14e443f825d1a75) (w 0x8b43bb86f705c2 0x36fc10487ef0f3e 0xa7414f859701be 0x216e45c87e68eef))) (q (q (w 0x8fc1058ce50a72 0x109417187770486 0x82406f8dbf0fde 0x391470f42dd85ba) (w 0xca43f888b98f06 0x1e7c16e81d705be 0x37216ec0df0412 0x390215cc0c70572)) (q (w 0xae63cf82b914b2 0x1ddc11f8cdb01b9 0xb7406382b905c6 0x181c57342b98412) (w 0x109470a82b885bb 0x2b6a15cc20901be 0x23c09c47778a76 0x38740a781470dee)))) (q (q (q (w 0x1e7c3c180f701e2 0xb8256dc2b90412 0x1e0c07b86f71c8e 0x36fc3f7843d05c3) (w 0x336e14f859701be 0xb8c2cb829f05c1 0x8243f7843d15b6 0x22e2170c0df1b7e)) (q (w 0x1d6c54f48b981be 0x216436989a50e1e 0x2b9c30087e50952 0x37c3bb88b90fe2) (w 0x1fa42128dbf0fde 0xb840e081df05be 0x2a4c3f442e18412 0x4fc10784830a72))) (q (q (w 0x37404781a70056 0xb8c70e814f028e 0x37c3cf8cdb0f06 0x8246df87ef018e) (w 0x29d215cc2e10572 0xb860e081df084a 0xae610480df0572 0x1dde21285bd1ca1)) (q (w 0x17f245cc601154d 0x29d6254896592ca 0xcdc19488b90fca 0x1e7c3bb87f10f06) (w 0x8243f782e70b26 0x1dde15c82e91b7e 0x21fc3b182671205 0xb9c2cb82e90a72)))))))))) (q (q (q (q (q (w 0x12bc45f8e2e954f 0x235c1db8755095a 0x1fa4212803d01c6 0x1fbc15c8aa70eee) (w 0x2b6e2de8dbf0412 0x235c1db8dc50ea9 0x2b6c37b801f17fa 0x1ddc3f482e7053e)) (q (w 0x8243f782b9154e 0x1e0a3bbc5bd1b7e 0x180424e8cd9066e 0x2b6e3cf8d650fca) (w 0x1fa456d87770fe1 0x1fbc1738593154e 0xae41748dbf0412 0x1f9c6228a788573))) (q (q (w 0x1fcc5fd83b68eef 0x77c3f481c1084a 0xb8610482e10b7a 0x2694300861f0fc9) (w 0x147429d871115ce 0x1fa40e087f30eee 0x1fc40ef8dbf0fde 0x82610482b905c2)) (q (w 0x16d215cc6c3113d 0x6a437f42e18a72 0xbc417687ee8a3b 0x1de2104cdbf0412) (w 0x2c5c33f46c380de 0x243a56dc4250eef 0x1d0a5fdc2bb031a 0x120c2ee4c45892a)))) (q (q (q (w 0xc5c301855309ce 0x10e22eec5cf084a 0x17745fd4cd9995a 0x2b6c164828b0b12) (w 0x118407487490946 0x5d4212843d06b2 0x36fc4008dbf0f2a 0x336e0748ce68bbb)) (q (w 0x82440085dd1056 0x106c3a145dd9b7e 0x16245fd4ce78832 0x1b2c50982c90516) (w 0xcbc21283590872 0x1d0a5fdcdbf1092 0xd7c3324dc58976 0x20040748bfa9c2b))) (q (q (w 0x314c42c4bfb9b7e 0x38b60748e1f8952 0x37e62128df913d9 0x177610485dd17f5) (w 0x1d243ca84a31bc9 0x2fee2e7843d0c06 0x37026f2c8011056 0x22fc31f8e41934a)) (q (w 0xb24722c67f0d0a 0x395615d8e518516 0x37966df84831bc9 0x4d43a7880b057d) (w 0x6b418b8bfb12a2 0x20046f28e551002 0x36fc4158835035a 0x336c6df880101d2))))) (q (q (q (q (w 0x36fc2ee82091002 0x2cc603a8b309017 0x2fee1f3836f1865 0x20d40d6832f1ca9) (w 0x20046df88491b7e 0x15941164de59b7e 0x396e12c81669cab 0x379272ec6ff0459)) (q (w 0x20042ee880b01d2 0x39722eec2091b7e 0x95c1978ccb156a 0x142a109c20f0426) (w 0x332e286880b842e 0xae61b982b90871 0x379621287fb13fe 0x20ba72ec69b0e51))) (q (q (w 0x84a659cd1b1966 0xda2109c1ad123e 0x1dac3a7491f930a 0x1c0c5b682c89cbf) (w 0x3a421c86c715b6 0x20fc1ac8b6d8aa6 0x21bc6214e61884a 0xd641b984390d82)) (q (w 0x8246f28e61084a 0x26943ad88d69cc3 0x20bc1b98c431cc7 0x109473087f9106e) (w 0xa0c1054e618412 0x7843724e6583b6 0x2ad442a80d91c9a 0x1da47328a290586)))) (q (q (w 0x14e43d188030fc2 0x3a456d82c89ccb 0x39a63bb82c89ccf 0xb3403081c1041d) (w 0x190450980e90212 0x10941ac84390d96 0x82473285dd0a72 0xafa732c5dd1cc2)) (q (w 0x14c2728c0e91ca2 0x82c0288a2904ba 0xa2c0e08cb30576 0x391416482cd1b4a) (w 0x1fe43d980e91ca2 0x398428985391cca 0x659c5dd0412 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,762603102947862041928107343876),(3,66524144902182),(4,3173083187703512612868),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,657604719426961424),(19,15975186632399147565061),(32,10846928735012546469897),(62,11275468937),(63,56631359103058),(70,1121523314164293729),(80,557139212270719285252192338054),(81,11275468809),(85,53331011903520),(96,155037179535383),(98,15975249690491451785235),(105,100067639189659),(135,1139540462862303411),(150,7674638250120938897544),(162,6715340007592569225350),(164,8228238736213790589068),(168,999545),(189,8707908163813707972805),(190,77380587521266241387331744),(191,886432171481282684979665190950),(192,62870599741582824055120008),(193,76170665509898944110649499),(206,10773132750418941878276),(207,10773348927599370633253),(208,10773348923201055662084),(209,10773348927599370608644),(216,436899746758787080),(220,810742502202318980),(221,828761849185280148),(222,1026915284316102788),(223,1026919682631049348),(232,262460819745340580137078677510),(233,10847144907794660253702),(234,6003855716798971411809181540352006),(245,819750800968704134),(246,1035923583082487942),(248,15975150614050240872489),(249,1040433780048076967),(250,18790817814),(255,1035925232752582793),(260,824251647655600180),(265,76473118411300978417803400),(267,15906414724),(268,1580821747216007212),(272,22817841234),(275,68726389776454),(277,22079488068),(278,102266259734690),(297,1396146124410445839),(298,1914056233065955342),(315,1783483730447704105),(324,105015240130704),(337,837769598330101906),(339,124826092322162294972129317),(340,11363685274753373192237),(348,463926292795506756),(366,9298280537015211974825),(368,1153058409308160169),(384,15385134029617613914138),(387,1135011022027194523),(392,105015844151461),(393,124258908332187),(404,139100905914530),(420,887298196832829572),(421,896305396087570564),(422,950348591616016516),(423,124804368744580),(430,1477236207812411397),(432,14500672110894157807622),(435,15302492357),(436,13691822212),(437,15302434948),(442,1540278906819895303),(451,117661570228358),(452,126457663250566),(466,1837526928123871308),(468,923326993851793540),(470,68726255525980),(471,932334193106534532),(473,1042471547579945662771322298409),(474,986377388634980484),(475,67077122277463),(476,119860593524899),(482,7220800292717316084018185115123748),(488,1153060606586691772),(499,27716673615),(500,1603350193733673028),(515,1837526928593731665),(528,3129427),(533,188022327394323),(537,119861130453138),(546,28412966863738020437475350),(566,22817792091),(573,1121499673590669476),(594,436899197473144864),(608,554661822473859659052858130574),(633,213861857525859),(635,1126026365982359730),(654,9335097462319832473769),(659,833265998501306502),(660,131404995559591),(672,210030746722374),(676,262474118076930293647676858374),(677,8389435433),(678,11363649245956354228265),(679,180326282944580),(687,37783433323425291303231529),(688,13429788191944442740780),(691,8449626711987856973988),(693,130307430383788),(694,138554371571884),(696,16040902830),(697,16040706222),(710,1945622115810689074),(724,153934379614225),(736,208915598639163),(742,138555311210682),(748,1711436585126035516),(749,13135613059886018494500),(750,74960190033170582347636788),(752,25638371396),(767,1720571877149884486),(773,213856219611140),(774,162730472685604),(775,216055242866692),(776,218254266122244),(777,8389361717),(778,15200423381303346397189),(779,222652312633348),(780,224851335888900),(781,7748447747163028619411),(782,1751958533056086060),(783,188022998622278),(784,22079078408),(785,3022969),(786,31133049957879182753316886),(787,1769972931565568044),(788,3547445),(789,18790744069),(790,3318029),(791,1751958535203831884),(792,24093081694),(793,37480722248671019093557292),(794,3350807),(797,3449113),(799,3514649),(800,3547417),(801,3318043),(802,3350811),(804,3252517),(806,3350821),(808,3252519),(810,3350823),(813,3449129),(814,3481897),(816,3547433),(817,1769972933713313868),(818,37480611550193828399530060),(819,1783483730447679532),(820,1824016129241759820),(821,1819512527466643500),(822,1842030525603495980),(823,218259904036963),(825,195735887585316),(826,207264116285476),(829,262474420308376188456381071364),(830,2548009),(832,3137847),(835,1121500773102297238),(836,224307217989731),(837,37480611392548597437677612),(839,66524144877606),(845,3547457),(846,3252551),(848,3318087),(849,3318109),(853,3023177),(854,3481929),(855,66525822763016),(857,1878068121400131634),(858,3318111),(859,1783483732595425356),(860,80273342496875),(861,756685010740740136),(862,1026900988382969956),(863,1134987379439861884),(865,136349106503689),(866,68727664844892),(868,1261038134985228295),(870,463926292795129878),(872,68725785681990),(874,3449189),(877,37480611550193828399530053),(878,963850593599782998),(879,15053101663283588055116),(881,1035947774888738918),(882,819735405523927094),(883,1035908187637710950),(888,3514721),(889,1008886589873487968),(891,810728206269186100),(892,8523251547150365327510),(893,557135889458790364289495687303),(895,9335097462319832473764),(896,202314904633353),(897,3481957),(900,3800484171886811750438),(902,3449191),(903,3481959),(907,153935319138323),(909,76171514145718916993065096),(913,3481969),(914,13135468948546837192745),(917,1860053722890649650),(918,1031448572636463213),(919,66524480405536),(920,1121522215793647785),(923,68727597662268),(924,51683221233686),(928,93091199090315190665027590),(929,1117012568181407864),(931,436900847075794976),(932,68725785681975),(936,3137893),(937,103912238260260),(944,9445746396616225054880),(945,8560329705973257527465),(949,238047958810646),(955,20871528516),(958,8781695141208258961583),(963,86871217586308),(969,202865264607273),(972,16913375373),(974,1121500773102297223),(976,8458027278841709084924122163724294),(978,563017030409093168),(979,9445872513899271258316),(980,8523364128893101547655),(982,1013422626436186257),(984,14094852756718811226191),(986,1837528577726980174),(988,335889),(989,56631426269222),(991,66524480446514),(992,68725651120160),(994,111225750674510507477278768),(998,8120664096),(1004,218256749289481),(1008,8389435409),(1014,25638371420),(1017,1035926876180766772),(1023,32038674289823494663495684),(1026,991249),(1027,522466313918402277334697787524),(1028,51682885427222),(1029,8560320698773935521924),(1030,6493974569610130817105),(1031,2941053),(1032,1116972980930379896),(1033,7047444454062500708488),(1038,68727597736033),(1044,3088509),(1049,881501563282706316697627066372),(1053,229254952878133),(1057,1878069772278227021),(1059,13691822227),(1061,1540287703718486098),(1062,2892057),(1063,8389402677),(1064,101167217877125),(1065,855785096552554646),(1066,846777897163497605),(1067,25636610142),(1068,188022797295638),(1069,69521647153834556286992406),(1070,186925231865924),(1071,14021056788619290443844),(1072,1333121018059104264),(1073,25636356179),(1074,846777897163571333),(1075,3416421),(1076,3023205),(1077,2695449),(1078,169328817659957),(1079,3383639),(1080,1481732111664201783),(1081,3383607),(1082,1396146124611698710),(1083,30240126795798),(1084,3416445),(1085,563009333559541792),(1086,421967749281292422864199527452802608578564),(1087,1071984270166614182),(1088,153937466810400),(1089,66498963579883553704525964),(1090,51682885238806),(1091,170432557146134),(1092,68726389399593),(1093,8301953676907440758934),(1094,1540282755446104086),(1095,170427993726998),(1096,105015374364819),(1097,22817767511),(1098,3383679),(1099,3137917),(1100,6936791011218947203212),(1101,56630687752233),(1102,3383390),(1103,196819494412358),(1104,3137657),(1105,2629753),(1106,544988887534764064),(1107,2810197),(1108,2793753),(1109,1580821749363753036),(1110,1544788004810915872),(1111,3137889),(1112,549492487162036256),(1113,23019012164),(1114,27716960350),(1115,3121461),(1116,1139548161390158012),(1117,2548021),(1118,616563055383340424267178508446),(1119,3416405),(1120,1008926177124515936),(1121,1445708812874547232),(1122,6510272553),(1123,20737130544),(1124,3449173),(1125,369332556396904484),(1126,9187491976835109216406),(1127,176473763921928),(1128,436899746759082016),(1129,1603336999258103813),(1130,1153060607592603709),(1131,3129469),(1132,77682819084263437972709545),(1133,3137857),(1134,8120565792),(1135,8389001248),(1136,563006585048629286),(1137,247724370334842902),(1138,247725470517608480),(1139,66524144902180),(1140,544965795038437381),(1141,9335097462319832539309),(1142,169328482099236),(1143,3137905),(1144,202866808340567),(1145,66526963810336),(1146,32039854985043497118449708),(1147,7932928714643804070023),(1148,103366442524819),(1149,9261292448533922095272),(1150,1153060609606779061),(1151,18857984032),(1152,18858262596),(1153,16040648878),(1154,3416373),(1155,187470759501860),(1156,369332556531146788),(1157,1535786853340037188),(1158,23958536260),(1159,454917443937665060),(1160,92370050818182),(1161,8781695141206178586793),(1162,1139511873076895892),(1163,6789226074075533926550),(1164,6308626464),(1165,3514709),(1166,1153058409375244457),(1167,76473118411324069235687556),(1168,1153060607593250925),(1169,3449209),(1170,176478864810032),(1171,3383655),(1172,4612235516962333753426),(1173,25636356187),(1174,950360688727212182),(1175,25636356147),(1176,9335052421375286984858),(1177,1531277205123473476),(1178,229252738285621),(1179,68725785624624),(1180,6308888624),(1181,3022970),(1182,1139548161390158005),(1183,1126021967399051411),(1184,1720563080654151702),(1185,153934379614230),(1186,101166009729078),(1187,2810165),(1188,8117504253864033755205),(1189,25703186480),(1190,32988906012704),(1191,6493974569610265034885),(1192,208915598639164),(1193,138555311251631),(1194,25637412986),(1195,238047824592932),(1196,216195324518334472),(1197,616563056637840618469367021703),(1198,195719848542244),(1199,1017933926738911410),(1200,9224227824150620070047),(1201,3449175),(1202,6308945942),(1203,549490837424848966),(1204,50583038066710),(1205,3449161),(1206,3579091732649654616072),(1207,3579082725450534092808),(1208,549490835277103142),(1209,3911083585281550499844),(1210,1711498158918287452),(1211,9298203974172413624516),(1212,76171071437359852419358856),(1213,18791276585),(1214,828762948898160788),(1215,2793801),(1216,139102919516319),(1217,18790817824),(1218,9335097462319832735908),(1219,1837526928593756238),(1220,21475172384),(1221,7674638263316085088398),(1222,1612459097813606438),(1223,170427993727014),(1224,360326455244275720),(1225,3984951637365066612804),(1226,67102098387169056237207694),(1227,17249042529),(1228,1603340847750471748),(1229,1878069770869022788),(1230,6789226077373598974100),(1231,963862685744357416),(1232,1126024165750956215),(1233,1017933926738911415),(1234,3514711),(1235,111234163051921928396480529),(1236,8560320698774472663204),(1237,67707446749699107198189704),(1238,1711436586065633340),(1239,8389099568),(1240,75262642858011976906588310),(1241,1139511873076895877),(1242,208915598712924),(1243,22817824836),(1244,1139534965237235890),(1245,3221487638),(1246,193520556818464),(1247,23689920544),(1248,1026920778988101686),(1249,188022797295686),(1250,8191075032088595030158),(1251,193520556802080),(1252,23623114844),(1253,563017030878855200),(1254,4612235516959112167456),(1255,1711436586065633372),(1256,162730472685576),(1257,126457663250575),(1258,1927609368179417180),(1259,208915598884909),(1260,1711436586065240109),(1261,27716984926),(1262,3514697),(1263,2582850441485029261320),(1264,196819494264902),(1265,180326417072136),(1266,180325276237865),(1267,238054401114120),(1268,50582098542614),(1269,22817841244),(1270,186923755470930),(1271,3121493),(1272,70126147164337935236415580),(1273,549700692219197857197966221462),(1274,14564376673),(1275,67077457821744),(1276,180324605132841),(1277,180326685523976),(1278,125356405727284),(1279,125356539945014),(1280,1153060609606910045),(1281,27985150034),(1282,50582098542600),(1283,210015110307927),(1284,1062977070778040389),(1285,454916894852956192),(1286,846777897297813668),(1287,68726389522470),(1288,1153058409375260853),(1289,3547447),(1290,238047958810662),(1291,1477231810236170308),(1292,1044961022799618212),(1293,68010194893611054185111712),(1294,1031425482020004013),(1295,1121496924677243028),(1296,3579082725450399875080),(1297,810740300292784168),(1298,226507784814684),(1299,1603349094557589572),(1300,103915996954786),(1301,436899746758918176),(1302,1044962122310688903),(1303,180326685605958),(1304,1130506872711053460),(1305,77380587498732848476881044),(1306,21476155452),(1307,2531609),(1308,1603372183831986244),(1309,32947139749155317058322478),(1310,1121499673590669445),(1311,1531393202660483108),(1312,27985150020),(1313,32988570320904),(1314,26391030841376),(1315,66525822763076),(1316,1040454673789214919),(1317,162730942472230),(1318,8389435440),(1319,1860043276791889942),(1320,1153058408905760952),(1321,8744783632612264771732),(1322,3137895),(1323,105015240097950),(1324,12819210398),(1325,1044962122512515238),(1326,1121523316177813670),(1327,117658348609669),(1328,187472101801992),(1329,3121509),(1330,68726255222820),(1331,8302007728900404797638),(1332,1013430327178879174),(1333,972895730301067411),(1334,9150553435095270719608),(1335,972895731106103367),(1336,2941257),(1337,1062975421308764229),(1338,6510272534),(1339,8120967209),(1340,1531349229711843380),(1341,896317493198864519),(1342,59378191638545),(1343,3984951637364395507720),(1344,8117414164280978440340),(1345,188570942341128),(1346,619042261483807790925434208406),(1347,633901773084911518939671339176),(1348,102762605831893554693193732),(1349,569516195697485668369336287366),(1350,3440762),(1351,2941050),(1352,27649507376),(1353,56631023558678),(1354,23958749232),(1355,196820836605990),(1356,77379554463065167451390111),(1357,9445746394416664912032),(1358,9445746396066469306528),(1359,1720571877149884454),(1360,13134568224771730079753),(1361,1121523316177961144),(1362,8523251547150365376687),(1363,75264155495535668031176854),(1364,9224227824150620029087),(1365,8389599326),(1366,846777897163235461),(1367,626464157218722869561577955476),(1368,126458199326803),(1369,841831266753511071165618438188),(1370,1022420481855627428),(1371,180324470497288),(1372,1022418282630906004),(1373,66525017374773),(1374,8449626707038779580580),(1375,1477224662806372369),(1376,8523224525002509566087),(1377,67102393539577835217404049),(1378,1950115267191676969),(1379,8449437547608159715461),(1380,828762948898250902),(1381,1031436478075805861),(1382,626473526762809314453939830934),(1383,56630687694865),(1384,196819494412326),(1385,45084674916360),(1386,202316515500080),(1387,67102172214685994126139542),(1388,1333157302144147492),(1389,20871569476),(1390,97318457376933),(1391,56630687612950),(1392,6494006103054195196039),(1393,1387164214124494853),(1394,180325276221481),(1395,1153058409375260841),(1396,2547834),(1397,186922480230409),(1398,1130533264211607716),(1399,138553766936645),(1400,125355601207437),(1401,218256749289476),(1402,9334975842585475760268),(1403,25636380763),(1404,202316918161485),(1405,1130522268155822230),(1406,1612345298225913897),(1407,21475631152),(1408,175925887311904),(1409,24696938544),(1410,8302016720153452175506),(1411,7932901679850289528979),(1412,118209647992979),(1413,123323420585954960200040480),(1414,549492487162134560),(1415,6510305312),(1416,170430141227027),(1417,20804198419),(1418,544961945942654984),(1419,27985068100),(1420,193520556793888),(1421,68725987008544),(1422,1153060607593251003),(1423,2150079035656061487387155575750660),(1424,1026918033095172228),(1425,162730942472228),(1426,162738794266665),(1427,1044961020786016365),(1428,7674638256168252801157),(1429,170432557146150),(1430,180326685605929),(1431,22818824274),(1432,53199119397689495819264135),(1433,193520556679200),(1434,8120434696),(1435,3137817),(1436,25703579728),(1437,1585335794821365792),(1438,208924121587772),(1439,208915598712892),(1440,794672),(1441,8120967216),(1442,9150553421901131186296),(1443,3129451),(1444,74960337625144171764678804),(1445,9150431836806961201300),(1446,1720545485649223727),(1447,21476384800),(1448,29058474016),(1449,8120508448),(1450,195720251220004),(1451,1139542110049312935),(1452,1396146124343336982),(1453,140754468692149),(1454,193520556818524),(1455,1612345298024325127),(1456,13209309965288424726560),(1457,153934379614213),(1458,1612345298024915023),(1459,76473118411324069772697733),(1460,1603340847884836932),(1461,25636356155),(1462,4612140929824011616311),(1463,13134536697925876686916),(1464,8120434710),(1465,210014908981327),(1466,114861087508179586625601596),(1467,108312969494662),(1468,186923150925843),(1469,1026940575633997924),(1470,1333121018260430853),(1471,28789964822),(1472,544961945942671368),(1473,66525151657992),(1474,1585320401457242144),(1475,7932955736241568268447),(1476,972895727079120967),(1477,103912238424156),(1478,195720251220036),(1479,3129403),(1480,262474119257702077044296835078),(1481,175930249535520),(1482,981902380337037398),(1483,3221487624),(1484,3221561376),(1485,238047958712342),(1486,1117010917370028152),(1487,186923151482948),(1488,4026794006),(1489,1139547059999326328),(1490,9335115471767049961634),(1491,154486752968712),(1492,1715930838434857028),(1493,23690182724),(1494,108207052182773765256306726),(1495,7674638256168252850309),(1496,202317387923497),(1497,180333127974920),(1498,2941239),(1499,1824016129711661132),(1500,1783483733065326668),(1501,187471430713385),(1502,3383418),(1503,2547806),(1504,335904),(1505,123159329734855),(1506,1585335794821480480),(1507,103366442524835),(1508,14462706768234515324934),(1509,999917328870326343),(1510,436900846270414856),(1511,70126220933327874010955926),(1512,1135007168165814326),(1513,794665),(1514,270246217567698966),(1515,626461136084909589234153734276),(1516,70126220951332925597876358),(1517,1139510223473770644),(1518,569517405619501529370367164550),(1519,563006585048588329),(1520,69823657410009289765077124),(1521,62870636662092569238446220),(1522,8523224525002509770911),(1523,53198639737299335484866695),(1524,950362887616233620),(1525,21475328041),(1526,16040730798),(1527,4665486585927598045062429685121126),(1528,99143944944950097314693188),(1529,1396172513025081391),(1530,11437445226701466550279),(1531,51509735027116656698627264127892078596),(1532,1612345298024800335),(1533,47834125164552),(1534,224855966539780),(1535,1711436586065690677),(1536,131407277514886),(1537,138555311210687),(1538,119861130453143),(1539,3088737),(1540,1724945734069534770),(1541,68726725263408),(1542,1139547610023657656),(1543,56631157776466),(1544,29319919527919614859411478),(1545,1603411766250586180),(1546,196819494387791),(1547,6198786132583686111272),(1548,9335178527112722612397),(1549,9187550532977523703905),(1550,1121526065091354820),(1551,52896666541324006669254792),(1552,6752265023136403062824),(1553,815243901531111464),(1554,69520245219352135872135336),(1555,24697512044),(1556,1121527164602982497),(1557,1153058409308528824),(1558,56631627497508),(1559,22012264465),(1560,1035925232349929606),(1561,226504764604424),(1562,486444291670556740),(1563,1031425481885761669),(1564,1603468391569203268),(1565,1603340847884836900),(1566,1024121),(1567,16040444047),(1568,68723168133158),(1569,1540278906820018231),(1570,9150598491985956929656),(1571,210014841528342),(1572,66524144902166),(1573,1126026915805282482),(1574,270245118056071190),(1575,68726255165481),(1576,18791276566),(1577,1544788004340949014),(1578,231453372334148),(1579,369332556866691122),(1580,8302034753247350751377),(1581,8302034753247350358097),(1582,15906668685),(1583,70126147096801536703266948),(1584,188569935560726),(1585,27649523780),(1586,77379554490087314904318097),(1587,3726683693039764258852),(1588,990895282047778849),(1589,4501446951832616607794),(1590,14647106637931078631428),(1591,237502900961340),(1592,549495785965469766),(1593,15906414729),(1594,1153058409308528856),(1595,8302034751047790231645),(1596,999917878962176135),(1597,8191327264457945768071),(1598,8389058613),(1599,75264192600716641195188359),(1600,8523395679382683246727),(1601,8560320698774405283972),(1602,486444291670540356),(1603,9445746397716005191839),(1604,1387164214124494889),(1605,197366028582950),(1606,1153060607593439420),(1607,1130525566757953671),(1608,1153058408301519029),(1609,8560329707622390735017),(1610,68010194893607205894095007),(1611,1139534415481462938),(1612,8302034751047790600351),(1613,170430141227061),(1614,24696455185),(1615,3014673),(1616,138554371571901),(1617,9224385468831423414426),(1618,1121523315305283753),(1619,24696717353),(1620,463918595878346793),(1621,53332622835744),(1622,22884302856),(1623,1585389670891126816),(1624,69521425955105635693084806),(1625,5111731776395401265066190312235060),(1626,999919528296767638),(1627,70126220762173494038659208),(1628,111230510583068046844887088),(1629,9445746397716004733009),(1630,126457663250599),(1631,8523224525002509721750),(1632,98967322140813),(1633,846777347407683732),(1634,1157564209167016150),(1635,188023401275411),(1636,16040706225),(1637,1044961022799282308),(1638,77380403053828803833544864),(1639,71335183677961894102401192),(1640,71335183677961894706446504),(1641,1040457421293019305),(1642,5132068668962635908014202881851551),(1643,227055460081719),(1644,45084540321800),(1645,68725987008567),(1646,27918286942),(1647,131406002446470),(1648,8560329705974331129990),(1649,8560320698774741164228),(1650,75264081708555524902273188),(1651,9150598490336890331256),(1652,56631023558711),(1653,1121523865061089449),(1654,1396149423549374502),(1655,196819494387799),(1656,196819494412375),(1657,153937466810376),(1658,544988887400448032),(1659,1540287703248683030),(1660,195719848542285),(1661,195719848419405),(1662,102763306844212545972576262),(1663,1139548160517742780),(1664,202315508604967),(1665,111225750647485610171416652),(1666,999917878961823879),(1667,999917878961578119),(1668,8523409190731656716435),(1669,25636331607),(1670,68010268423848631332905102),(1671,32040039493016630860300332),(1672,29058629680),(1673,3088478),(1674,169328817692725),(1675,1013429776952729733),(1676,9445872513898734256301),(1677,1121524411662123108),(1678,30829305680793252013326340),(1679,32038674249289996760563716),(1680,1612345298024448007),(1681,71939646596753318401589398),(1682,1071983720276615337),(1683,8412679160296561352741),(1684,66498963705999737574637701),(1685,247608864078205897098620190726),(1686,25636298831),(1687,1139547610023649464),(1688,6510329904),(1689,24696856624),(1690,32039854985043494433767428),(1691,1477234009930588228),(1692,999917878961954963),(1693,8560118009301034123397),(1694,1153060608667254963),(1695,1067474069577007252),(1696,549710667369995814319500083332),(1697,8707908163811694452869),(1698,207266130001999),(1699,846777347407683748),(1700,8560329705974398263431),(1701,3911115110478472429574),(1702,991326),(1703,8707894651364081696900),(1704,102762605728309663215173636),(1705,1153060608667295932),(1706,22817767429),(1707,1071984270166999079),(1708,117661570228361),(1709,10920927384338698674184),(1710,1071984270166999175),(1711,117661570228375),(1712,71939609680763667063554182),(1713,21475328045),(1714,6913007703),(1715,3383421),(1716,29058318344),(1717,309517956961044677848734318638),(1718,463909247747694630),(1719,196819494297651),(1720,10920936392637465042952),(1721,162738928484393),(1722,238047488974886),(1723,13691822229),(1724,202318528946224),(1725,21475860525),(1726,238054401302578),(1727,819750800968704151),(1728,1657368647431487533),(1729,180326685524009),(1730,109409527963689),(1731,180333262446672),(1732,7342619381939397869702),(1733,9187491977934352736390),(1734,67103352950426848959185046),(1735,210030746722391),(1736,6509953056),(1737,68727597703228),(1738,1842030525804879918),(1739,262474420123940274566078980100),(1740,170435509936181),(1741,15034163287),(1742,1319612968828518444),(1743,1585388571379499040),(1744,67103315980377507874783391),(1745,7674566190327676338309),(1747,32039854985043497118474286),(1748,123625283092460846325055492),(1749,186923352809540),(1750,15237452008780970213426),(1751,22817841239),(1752,27985223767),(1753,123706333732904),(1754,27985223762),(1755,153934379532295),(1756,103374078441400680801665031),(1757,25637642334),(1758,14094452012776959737950),(1759,991319),(1760,1540418008328626198),(1761,1531322836131176500),(1762,74961702855362755492569208),(1763,6936846556150277352343544537473028),(1764,169331569106989),(1765,3911115115426409390098),(1766,2150190460838878828985153447338023),(1767,15237452002731642806327),(1768,8560329705973257527431),(1769,202317387915335),(1770,169328347815977),(1771,51509734915701146394750814774058074116),(1772,59847953106111429574983815),(1773,307041169819187842249554190405),(1774,13429788191944442880044),(1775,1783494179029753934),(1776,1139536064882180192),(1777,123709890478204),(1778,8486529194683771052086),(1779,104465954168995),(1780,76473302878739515617616004),(1781,10773389486384832880644),(1782,1032479775607007739848568127492),(1783,981897982156111924),(1784,7010591510957722427527),(1785,23891632229),(1786,981897982156128310),(1787,1135026966690889852),(1788,463926293131091990),(1789,101167217795220),(1790,28522151984),(1791,981897982156013608),(1792,9445872513898734297293),(1793,7231862348606625349765),(1794,12617964804666367746055),(1795,1040457421158686884),(1796,1819512527668027438),(1797,1603338098971279396),(1798,103371644106200397292126230),(1799,1603350193599184932),(1800,1040457421158785193),(1801,53199193144132843315757192),(1802,307041170003668795435000643653),(1803,626464157218677832465725423761),(1804,14315123785353289572356),(1805,1031427681043259561),(1806,860288145685758111),(1807,53332152868886),(1808,9445872506202152607909),(1809,1387164214124494893),(1810,76170628652454438862200956),(1811,262473817026211143490002370566),(1812,8264965591174996852832),(1813,72241508864560726621208718),(1814,6510272567),(1815,102762605782356157949689862),(1816,8120623126),(1817,8120885303),(1818,1040457420286312617),(1819,37782842991578435641458692),(1820,10773348932546904498180),(1821,32040039506533477794332678),(1822,1612389283255345259),(1823,991339),(1824,1932231175909859350),(1825,9150409306713055330424),(1826,20871569430),(1827,75264155684703894810968198),(1828,8560329705973324562598),(1829,1044962122310992038),(1830,9187519004477771554982),(1831,549495785227173910),(1833,228703116754952),(1834,9335119980315284979874),(1835,8389402711),(1836,1116993323036344440),(1837,67101913924231918769062030),(1838,3023169),(1839,209460656488470),(1841,2809981),(1843,47833319661618),(1844,369332556531122198)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2696031,get4 s2696031 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2696031 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b1c381855316e9 0xd6421c891b0e9a 0x140a6d2c42516eb 0x109440189c1121a) (w 0x1624733490d86b2 0x16243b549c1921e 0x2704486476b8d96 0x634104842506b2)) (q (w 0x2ef4360490d9966 0x32ce6b486d69383 0x372c6a58c4300ca 0x12b458989c10872) (w 0x10943a48e45095e 0x33da6b4c5bd01d2 0x35a441b4e519cc6 0x2436104890d0ff2))) (q (q (w 0x180417082b90ff5 0x1fea15cc359084a 0x144c6f24d69994a 0x10f415c845f1ad2) (w 0xb242c289c08573 0x35a63658a1301d2 0xd646f2c4250872 0x177410482b91cc3)) (q (w 0x8c42bc42b9921a 0x340c1c881089ccb 0x16ec1db8d0b095e 0x1b5c32085cf127a) (w 0x26943ad86d30e46 0x1804170882f19ee 0x33a421c83c301d2 0x20bc67b86cf117e)))) (q (q (q (w 0x1094074860105c2 0x24f453a8822927b 0x243415c87f901d2 0x142a15cc5dd0412) (w 0x13d4649871b18e6 0x15b2486c1ad0a76 0x1434285824907a6 0x6b429d8ab90586)) (q (w 0x142c01b8216927b 0xf437342178a1a 0x36425784ad1a96 0x39145898439186e) (w 0x20fc0748d690e92 0x352a53ac4250ff6 0x269401e8439198e 0x1c2c38886e5117e))) (q (q (w 0x12bc2568c3701b2 0x200c2de83b719de 0x1840844c73884a 0x146c0e08c93841e) (w 0x1b5c36986410e1e 0xdcc63980e91886 0x13bc0d6842514ea 0x14ec49e82170b2e)) (q (w 0x117c300890d035a 0xae429d85b9123a 0xae62ee8209087a 0xdee1bd81cf0c49) (w 0x17141498c09171d 0x17765da8ad08a37 0xb0c14c81a50459 0x24365148625857a))))) (q (q (q (q (w 0x25a249ec2851661 0xdb46214a758916 0xd7c1e38c349663 0x31ce0e685189813) (w 0x1b92663c5591ad5 0x2b6c1664d6b81b2 0x2a0c67b4e6781d2 0x6a541c7e90fe6)) (q (w 0x1f7a735c4950936 0x1f9c4fe820916da 0x2db621282b90fe2 0x1b3a66dccdb0fc9) (w 0x33dc1bd806b1bda 0x3a421287e91506 0x2a0e3a48adb1622 0x14b402d80571c55))) (q (q (w 0x13d452e8e4d1c8e 0x399c0e081751506 0x128c3c1853b087a 0x1fbc10487df0e92) (w 0x2c4a56dc2b91b7e 0xdec36b8d4b1426 0xdee074842519ee 0xe1c0ed85730a55)) (q (w 0x39145884ded9c8e 0x37b401e8d4b1c57 0x1fa427a8977074e 0x12b456d835106f6) (w 0x1fc421e8749095e 0x8243ef80e90a76 0xae45b68dbf0fde 0x1fc410487df19b6)))) (q (q (q (w 0x242c21a437b8572 0x246c2c089d49217 0x242e2a984351216 0x216a4eace5d0689) (w 0x14ec2da485b884a 0xb84074885b15b7 0xdec10487df0c02 0xdee6df82b90fde)) (q (w 0xdec3f28e2d0fbd 0x20d215cc2090572 0xbcc10488011cc2 0xdd21bdcdbf0572) (w 0x216e21289ed114e 0x140621a876b0a01 0x173c3018c870f29 0xdbc438854e8ed7))) (q (q (w 0x10f4230876a90e3 0x128c2418dbf1056 0xbcc400874905e6 0x23fc085476b9b7e) (w 0x27c2453c06f0502 0x20f42c2853709ea 0x3a47228a930592 0x20041798dbf035a)) (q (w 0x1dae3b58dbf05e6 0x10943b5816f14e9 0x36fc179880101d2 0x19941e18de48ed7) (w 0x202423389f1895e 0x85c1604a7581d2 0x20f4145853709ea 0x391454982c9065e)))))) (q (q (q (q (q (w 0x212453a81ad01d2 0xdec3b58e1f1b7e 0x824179880101d2 0x38da15ccdbf0572) (w 0x4241ba887100d6 0x19044378cd71626 0x29e436586c11426 0x1f9c074842506b2)) (q (w 0xdee15c82090fbe 0x14040e982150339 0x1c0c3258653059a 0x1b2c36386171426) (w 0xd646fc89ed10b6 0x2c4c084806b084a 0x10dc3658a130c82 0x7bc074842506f6))) (q (q (w 0xae43f382090fbe 0xdee5d3810a842b 0x3022280c0e91011 0x284c33282c90b12) (w 0x1404365846710e2 0x3a4212835914f2 0x85410487df0fce 0x35a421b42158572)) (q (w 0x1f7c21282150ed7 0x2cc210ac2b90412 0x2a0c3608a5d10de 0x36fc3f784250872) (w 0x4240328e3a90b7 0x372c62186d70c82 0x704074842510b6 0x391458982cd0e92)))) (q (q (q (w 0x25da42dc48701d2 0x216c4f8487186d2 0x854074880908ce 0x85615c82090fbe) (w 0x1daa42dc6ad0731 0x8243ef8215084a 0x5b445342158572 0x229e24e8c868ed7)) (q (w 0x387c10a49f18c02 0x82415c87df01d2 0x1c3c3ad85fe8413 0x12bc22186d3134a) (w 0x14ec48e421586f2 0x17fe24d8c448573 0x284c3878d6f0591 0x1b5e67b86d70da6))) (q (q (w 0x1b4253ac28d1cd1 0x29d2368c4af06de 0x1d542fc4a75884a 0x15e2541c83b14f3) (w 0x1940844b3184e6 0xc7c2de8a8296db 0x326a604c209174f 0x82245dc86d1176)) (q (w 0x2bbc21c4c459506 0x161415586791236 0x30241048425188a 0x321e0ef8aa6988b) (w 0x2bbc4e0c9c10871 0xa9c3604cdb884a 0x336a153c439121e 0x9cc3804cdb9812))))) (q (q (q (q (w 0x1c8c47a8109088e 0x1554320886f07ce 0x30d436586c10d8e 0x16042128aef0872) (w 0x2ff41d247018b86 0x66c2aa83e71adf 0x10e46338c350d82 0x170c380842515de)) (q (w 0xc6466d85850b02 0x8246048c45063a 0x23c11f813e8e03 0x165c1718e1d029e) (w 0x3dc35e8e471a76 0x1ecc0ef8c8701e2 0x10f4728882f1a36 0x23d43148d14988b))) (q (q (w 0x85411782730eba 0x109470e89af11ae 0x184c243848f063e 0x184c2418c44842b) (w 0x1094104878d02ea 0x184400f86bc99b7 0xb946f88ddf053e 0x1ecc1db8215095e)) (q (w 0x1e3410486130b7a 0x38c0738c87105e 0x19c210accdb01be 0xa341558cdb977a) (w 0x82418f82150ff2 0x391464d42158b7a 0x1fe46f2c0e91a37 0x1c0441b821505e2)))) (q (q (q (w 0x2c9a10ac6030412 0x21e449a8bff06a2 0x33dc3374701863e 0x12b435989a50d6e) (w 0x19fc3428353095e 0x10941648a751012 0xaaa359c5bd051a 0x121c6a54a758c52)) (q (w 0x1b2c3a7843912a2 0x3b407586d114ea 0xa3418f84250d66 0x3702368c4f90d67) (w 0x19e4437863f1236 0x77c7234b278ce2 0x15b26f8c4f51bdb 0x143428583d31a7e))) (q (q (w 0x27bc5ff4df9842e 0x142c1a885510872 0x1c0453c4e378a1a 0x38744d847018b7a) (w 0x63466d82ae9363 0x82418f853b0e02 0x13d471b47018b7a 0x394415787fb031a)) (q (w 0x16f418f8425164e 0x24d40358e5294f3 0x12bc6ef8d4b0c22 0x16f418f8373076e) (w 0x38ba593c613090e 0x19c433c83e71236 0x13d471b818d055e 0x38c0738b270ff6))))))) (q (q (q (q (q (q (w 0x1acc309848714f2 0x82418f84f9084a 0x852359c53b0b7a 0x324a380c6030e02) (w 0x2b7c52781c10c6e 0x37c40d7883f06e6 0x1e5c07880f70d7e 0x37c29d843d05e2)) (q (w 0x29e468d880294f3 0x393a53cc20901be 0x1b4c3878cef0b02 0x2702369c42519ee) (w 0xedc25784ad1a96 0x38ec22149c1884a 0x1c4445f89a50872 0x16042e18cef0e16))) (q (q (w 0x1b4c07180e71382 0xbc4643883f06e6 0x200a369ca79084a 0x1c0436989c19bca) (w 0x85610a82090c06 0x1aa451746058c0a 0x1c0660488228da7 0x29e6104884f042a)) (q (w 0x221256fca7b0695 0x20b40b780df0952 0x212a649c21514f2 0x20fc21283591166) (w 0x20dc643884b8952 0xbc410a8a79105a 0x21da459cc930c0a 0x22cc649c80301d2)))) (q (q (q (w 0x29e4416816f0412 0x366c67548b3842a 0x85430288b30a76 0x1fdc36882088c0b) (w 0x1b4630288b3042a 0x822459c4331895 0x200a368c6d1109e 0x1b4441686051c5a)) (q (w 0x9b42be4215842a 0x293c61946058802 0x284c64d46d186e6 0x123c24388f4949f) (w 0x30ce29d85b894f3 0x242a27dc4fb0871 0xa04521490b86b2 0x346e0b6806f1487))) (q (q (w 0x12d43a1841b0ef2 0x118427684e70ec2 0x38be19b82ea9be3 0x37c271bc1df1c6a) (w 0x184c3ca848302ea 0x82418f8dbf087a 0x36fc42482151056 0x36fc4248209109e)) (q (w 0xc7c541878c9be3 0x14ec5734e4d8b7a 0x39462c08c349c9f 0x39c6438b27105d) (w 0x5d462280df01c6 0x184c2418c091c9a 0x393c10482f1084a 0x1fe2593c2151be2))))) (q (q (q (q (w 0x37c460488bb0d66 0x2c9c359c209063e 0x315c2c28a829177 0xbc41704b27884a) (w 0x3024678883e9813 0x2bbc21c86c1124e 0x31162128e4f106e 0xd6421c8a4f0d95)) (q (w 0x31144e04a4f884a 0x37c410a82091176 0x27064078cf09177 0x393c104884f0e01) (w 0x1acc45d82151be2 0x200c604884a8d67 0x20b46f88215149e 0x1c0610486b31176))) (q (q (w 0x1c0441b8e4f1925 0x22ec359882d02de 0x8566f882150412 0xe5a359c22b13c5) (w 0x284c356887d0042 0x1b2c363831d0632 0xa34484843918ae 0x212e14083448e03)) (q (w 0x1b6c21b487d82e2 0x293e45f88bb8872 0x12bc10a85cf084a 0x352c3804c45895a) (w 0xb2458883750882 0x12b4622867f0d9e 0x8241468425095e 0x1d643918d0086eb)))) (q (q (q (w 0x1c064c785fd1a3a 0x31161468c6110b1 0xaac156831d0341 0x10e470a843698c3) (w 0xd7c7134c93917e 0x10dc6ed844686bf 0x1a1445f89a50872 0xa3421282c90cfe)) (q (w 0xa14141822c9bb7 0x41c19e857c9be3 0x13942008a2f0882 0x1ab4391849d02ea) (w 0x10e436586c70c82 0x10f42308359164e 0x1e5410484a3084a 0x2a0a70acdbf042a))) (q (q (w 0xa9e2c48585054e 0x2cc2541c29106be 0x18441d286670aaa 0xc643148ae30c32) (w 0x10e462b86cb063a 0x3814084435f86be 0x315e07386390d9e 0x38166df8e151055)) (q (w 0x33dc1b68cd31079 0x293c3674e15888e 0x10941ba88011c2a 0x85425684af0b9e) (w 0xdd66df8e05106a 0xe4c24e817518b5 0x118421c86c70d5a 0x854212843d1a96)))))) (q (q (q (q (q (w 0xaac69582ac98b7 0x12bc2518c5a9a57 0x38c4158795095a 0xdd66df83750882) (w 0xe5c205806b1add 0x10e436386ad0726 0x316e07184251a96 0x12b41ba8a4f18ad)) (q (w 0x8542e78425095e 0x34b436d43758952 0x21646da86ce9adf 0x1c7c1af4e05884a) (w 0x1b7a1afca831926 0x10e421b836317fa 0xf9c36046df884a 0x39c1af839d0dbe))) (q (q (w 0x8542e78e0501c6 0x1b021cec4250412 0xe742e18daf116a 0x1d6c6b78438873b) (w 0x1ce436789a5117e 0x1b0236fc42510b2 0x34ac21c8739913a 0xe7410481ef084a)) (q (w 0x22d607380e306ea 0x334c36d83791079 0x110c21c843706da 0x19c433c886f1236) (w 0x1d52541c835084a 0x259c2fb8379149e 0xa2c2c28e37107a 0x3a44008a83116a)))) (q (q (q (w 0x173c21286df01be 0x8541ce88350f2a 0x20f22fbcdbf06ea 0xdb44008cd3076e) (w 0x258c6e0844301d2 0x1d543ab8641117e 0x17dc2e1892b0eba 0x36fc212839d106a)) (q (w 0x5bc442437586ea 0x22fc37589bc8bef 0x110c20388ac916b 0xe36011838d17fa) (w 0x18dc4378dcb0885 0x38c212838d021a 0x34b43408700871b 0x7bc2428987080e))) (q (q (w 0x376a340c6190412 0xc5c0a148ad895a 0x22d41c684389257 0x17dc0b78425094a) (w 0xdd42fbc4a9071b 0x22d60748c4486eb 0xf1c36387230aed 0x1b6c3328439077e)) (q (w 0x173c25684af084a 0x32944124a83842a 0x111c21e837308be 0x2a0c21b86c110de) (w 0x85430082f1084a 0x110462d4a8386ea 0x12bc54180e717fb 0x1b6c58b4a83895a))))) (q (q (q (q (w 0x34b607488ac9927 0x173c1048a830fee 0x2a0e1ba82150c02 0x21644d2875b1a15) (w 0x7043dd46df8dbe 0x1bfc2cb84ef05ce 0x321c4d888250352 0x1e2c29d86df01be)) (q (w 0x173c178839d1046 0xdd410a86010f5e 0x22d43fb46df9506 0x18041048a830dbe) (w 0xab236fc21506ea 0x12a436f4a83831a 0x1a04501867e990f 0x1322340c35b0e02))) (q (q (w 0x1bac30c8d37130e 0x1b1c45f80210d5a 0x109421c89090d66 0x104462280eb01da) (w 0x1b7c643838c8d67 0x1b7e2058664871b 0x33dc5498c930d9d 0x13c46304701884a)) (q (w 0x185c32585170b12 0x249c356839700d6 0x1b2c36086c70c52 0x38c0738d4b0872) (w 0x1a22484c3730e02 0x34b445a46898c32 0x2a4e19e857e9407 0x38c2a88401020e)))) (q (q (q (w 0x5d41af85f509d2 0x19043918c57093a 0xc5c36586c7117e 0xd7e1ac8b270872) (w 0x302441788250f1e 0x8542e784251c9e 0x3116104838d06ea 0x128c2e7842506bd)) (q (w 0x8541c684ad095e 0xd7e3c287f70412 0x5ac5f680bb0ed1 0x76c2b983fd00de) (w 0x424083820103fa 0xdb42208a5d0a56 0x111a643c4f50a72 0x21bc62b8c8718b6))) (q (q (w 0x1b2c36088bf0c82 0xdd41c682e1084a 0x1fec1af87f91176 0x128c2e78425188a) (w 0x242410a84ad095e 0x7bc21284af095a 0xd7e10a85cf0412 0x393c604839d105d)) (q (w 0x222a484c38d06ea 0x240c1338c4580b6 0x7ec52e852d1c8e 0xd4460e850d0ac6) (w 0x14e4212843d0872 0x1fe439c84f505c2 0x1fdc3c287fb073a 0x10941af8c0f1212)))))))) (q (q (q (q (q (q (q (w 0x17dc1c68375042a 0xd7e17885b685c3 0x8542e78a030411 0x3ac340421585c2) (w 0x1fc70f86b301da 0x109410a84a90822 0x856170820903de 0x232a170c1931bad)) (q (w 0xb821c6c19506b2 0x1b2c3608a131b9e 0xaac15681930d12 0xb8614686cb0c52) (w 0xe761f983eb09d1 0x15bc1fc83fd1329 0x1a2666f8bd88d03 0x15cc1c3826314b9))) (q (q (w 0x24262c4890e8d67 0x280e0ca838d871a 0x2972643ccb310b1 0xe32649c36d0382) (w 0x33da1c6c19506b2 0x33de0398cb39966 0x321a685c16b09d5 0x1c92696c4a900e6)) (q (w 0x1832392c2af11aa 0x2bc4518460d8cc2 0x20c41ac8c3491ab 0x2bc62b7822c9463) (w 0x6e261acaa90459 0x71c2224d378486 0x37a428640ed81da 0x16429744458a12)))) (q (q (q (w 0x370637584c89adf 0x2a7e4938895153d 0x2d26e7c25d0ef9 0x79461a4dd78132) (w 0x38e44364c3585d6 0x28dc1574ddb91da 0x30d670e8c349bd3 0x20924b0c9610459)) (q (w 0x2c0dc4e059172 0x333c11e850a9c2b 0x15442dd89f69c4f 0x30ea4fbc5f50be2) (w 0x96c1434a95952a 0x375a12dc0bd016a 0x2fb411685730112 0x387437c4dd782e6))) (q (q (w 0x1b40b689589c73 0x398630b8e089ca7 0x36e632c86cf1b71 0x258272ac5c91ca9) (w 0x25862f985651c3a 0x399e2b1849f0bd9 0x39a62f6858f199d 0x18e0738063190d)) (q (w 0x15e41e0c3c10c65 0x1cc5e64e6d994e 0x2c3444e6f82de 0x39ce0b780aa9ce3) (w 0x1e9a73acdb10dd5 0x5e405d4e77879a 0x312c1b48c5e9cf3 0x317e29a8189001e))))) (q (q (q (q (w 0xca42f88e550be9 0x39de73b85ec9cab 0x31d273dcc0f105d 0x39f6411843d08be) (w 0x18a43918dd51cd9 0x22ec13e86cb0d8e 0x303c736c4af095a 0x209c73e8e7f904a)) (q (w 0x10941c685cf118a 0x297462286b29cfb 0x35642974c458ade 0x16c404b80b50b2e) (w 0x794276877105d6 0xf3471c8e1d1a36 0xc5c19483a707b6 0x17b42f887a70492))) (q (q (w 0x3a060ba87b3093a 0x13a420c87b90ee1 0x15a42fa4e838976 0x38ba742c329045a) (w 0x2dec7428e8783ca 0x164c2e385c91d06 0x5d43d9849d1d02 0x12bc2568a4e9d03)) (q (w 0x37c0848c870c72 0x37943c687f91d02 0x173c21e883100e6 0x293e2628425071a) (w 0x38740f28c450ef9 0x17c462f8d190652 0x311629a849d1cce 0xbac2b780f70d65)))) (q (q (q (w 0x14d40f283370efa 0x61448f84448d67 0xda4222491f801e 0xe1c68cc00b18bf) (w 0x39a452e856f0ac6 0x395410d81e50efa 0x13d42da82f5123e 0x127421e8a4f0a6a)) (q (w 0x35cc52e491f9cfa 0x2b4c365836d0cc2 0x1bfa527c0730872 0x39ea569c5651c42) (w 0xe342e788311cda 0x39c62d4d73884a 0x12bc6f2c4ad18b7 0x1edc1b98c0f1966))) (q (q (w 0x10e2710c4250f7a 0x246c2218bb10716 0x19dc33c886f0e46 0xc5c2a887410ce2) (w 0x20e42128e050bda 0x1b9c68b8bae8cef 0x57c0b681130ee6 0x98412b81e3148a)) (q (w 0x164c2e382eb0382 0x37c0ba8e1d0cee 0x303c0318c870f1e 0x9f424e84c5084a) (w 0x93c10d80731c42 0x9f468886ca8cef 0x2c0c47888388e83 0x19dc3fd48f18a8a)))))) (q (q (q (q (q (w 0x19de2128c0f116a 0x190462b8bfd0211 0x109445d86cb117e 0x19dc2578bfd895a) (w 0x173c0398e211caa 0x9f4478849d098a 0x39f448f84c51ae6 0x133473a87d28cef)) (q (w 0x12a4208816f18ea 0x23c621e87d108be 0x31442c84710221 0x3824321861701c6) (w 0xa9c2a88ae31662 0x21bc3918c570bea 0x22fc18b83190c52 0x2c9c36586c10d8e))) (q (q (w 0x31621283590872 0xbd435985931889 0x1f4c29a8e550b6a 0x1f5c21e849d018a) (w 0x19dc47887810f36 0x12b462d8700818b 0xdcc03f8c0f095e 0x173c21280c50faa)) (q (w 0x240203fc6770fae 0x43420180e31a96 0x39bc6968063094a 0x1094254807302de) (w 0x3161ad861480c7 0xc401a8c6912b1 0x11142f585e9031a 0x293c1a88c1d0a1a)))) (q (q (q (w 0x13d429a827d00e6 0x23141c686011046 0x397419f4111884a 0x209c0888e7e854f) (w 0x173c212838d118a 0xf9c54841118c02 0x44403f43e7880a 0x11c61398e088223)) (q (w 0x18043e887d70bed 0x17f203fc11100fe 0x1cc66c89f90882 0x22543568359084a) (w 0x370c088c6c10d8e 0x129624e8e548883 0x311425285930d65 0x14d42da82f50f06))) (q (q (w 0x1e7c21e84410fce 0x1f2446287e50c02 0x1e4c653444180fe 0x5dc24e84e90802) (w 0x128c3c18acf0ece 0x11043f487f3181e 0x9f446287e50c02 0x1fe212807f0f92)) (q (w 0x15ca220c8c7055d 0x109473645f7992a 0x12a469846158b9e 0x1d740e08d748c87) (w 0x25842c98dbb05ce 0x321c06f8e390436 0x20d43e182f900e6 0x190c415849d062e))))) (q (q (q (q (w 0x1f6c13e8425071a 0x353a33bc07f0fde 0x23e0488245011e 0x24606a847d0865) (w 0x35603f86770f29 0x10941c686430c29 0x170c66e447d84fa 0xb8421c88bb0f42)) (q (w 0xa34076880901d6 0x173c28980d51002 0x10941c6864307ce 0x1fbc3ed847d04fa) (w 0x20f206ac07f1082 0x109423e80d5181e 0x1fc3ed87ef1082 0x18e420806281ab))) (q (q (w 0xcc44b0894b1b75 0x1e5406f8e390436 0x1f0c17c8073190e 0x10941c6883504fa) (w 0x354031882b093a 0x3b603f87ef0fb6 0x2254482892f0555 0xb8619f86910d26)) (q (w 0x3b425687411175 0xf9c21288410b9e 0x1f6c06a806304fa 0x24418a40ed80fe) (w 0x24d218ac29d1342 0x231c155447d86a2 0x18cc6fe4615851a 0x110419f818f0d2e)))) (q (q (q (w 0x1d0421c835304fa 0x3b441e8c0f095a 0xf9c06a86151002 0x1fbc2e78425071a) (w 0x35603f87db04fa 0x129411685df011d 0x23e27a85931d0e 0x27c04d82691ac1)) (q (w 0x27e12b81fe8137 0x1892076cdfb1219 0x150c66341ff978e 0x11062a18a3a871b) (w 0x267204dc2610135 0x7344c646259bf6 0x19de2028bfa8c87 0xf12359cb030f89))) (q (q (w 0xcbc47c43c596aa 0x1d060b9893c8e03 0x33f23c9c32912c1 0x1cc67947a18a86) (w 0xcbc24e8a868f8b 0x1a1a486c60111e3 0x26cc50e8e291c3a 0x247e3c587af05de)) (q (w 0x127450685050be9 0x162450a493d865e 0x1eee2fe87bb0eba 0x8824a5c8c50fed) (w 0x231441181118222 0x231448f4961884a 0x442462c94b12c2 0x14d44784111884a))))))) (q (q (q (q (q (q (w 0x180450882ef123f 0x24f429e494b918a 0x18041778a111296 0xfac295494b918a) (w 0x37d425d856f09d2 0x12940ba85f50ac6 0x1e8c1978b5b093a 0x2586300853509ea)) (q (w 0xdcc6078de51965 0x4443fc89610ff6 0x252c3fe87850cee 0x19de0398425118a) (w 0x372c4188a5d1071 0x310c0e0843906da 0x21bc11082cd1622 0x18dc25688bf10e6))) (q (q (w 0x1f146548c870c72 0x1094039867701d2 0x2316359843a8cef 0x13343e98db50dd5) (w 0x10f422f816f1546 0x12a420887d1084a 0x247c2da494b8fa2 0x1f2c177894b0c02)) (q (w 0xbbc478491f8cee 0x16d449e860111e3 0x1f546b287d10c02 0x19dc3e582ef123e) (w 0x19dc71687d0923f 0x10646ff493d923e 0x2d6c2fa84e90ac6 0x1d940bb832f093a)))) (q (q (q (w 0x20243b587d30946 0x10946b480e90442 0x247c3c0893d0c02 0x1e4a03fc07f0cee) (w 0x147411646778436 0x20263c9858f0b92 0x163248fc7eb0411 0x22b450985470a8a)) (q (w 0x109414688b51936 0x163648f80e91c3e 0x8542a185451461 0x1c0c5c68214915b) (w 0x10941ac82210d8e 0x5b4037810c916b 0x2b9c6628cea923f 0x24f621e82150ffa))) (q (q (w 0x22b6212853b1159 0x22b42e7858d1279 0x33142dc458d80fe 0x85215cc2f30572) (w 0x10f415c88b51062 0x1fe03f858d115a 0x371215cc59305d5 0xdd406a458d896a)) (q (w 0x17ca06ac07f1082 0x18c41548ad8b1e 0xdd43ed406380fe 0x1fc4208063116b) (w 0x24f64c187da80c7 0x210410481110fb5 0x252e03f80d5054a 0x27ca4b0c23b0af1))))) (q (q (q (q (w 0x23fa4cece1d1586 0xdd43ed893d04fa 0x13921bac07f1082 0x7a41e482eb02ae) (w 0x36c287881106d2 0x22640a1813f0366 0x17242ef808f045a 0x13d47438793094a)) (q (w 0x303c643883d01be 0x118414b87c3084a 0x12743ca816b087a 0x386c3ed807300c6) (w 0x20d44008375065e 0x23e03f80d51296 0x33543c9809702c9 0x106c3a185c7022e))) (q (q (w 0x23c25184e50832 0x5b43ca8779093a 0x20d4230837502d6 0x3543e1843d1296) (w 0x1404031807f1002 0x23c0398bfc811f 0x18c26288410b9e 0x22d403f827d07ce)) (q (w 0x23d2031c07f1082 0x7243dd407f8b86 0x105c461887c811f 0x106427440d582e2) (w 0x50c46a8cfe86eb 0x105e197849d14a6 0x17e2280ce5b1329 0x2efc5f948b5952e)))) (q (q (q (w 0x23561ac89929187 0x23fe13c82730cd9 0xda249ec32f03fd 0x36fc031494b8792) (w 0x264e2cb82e480c7 0x28561978b1d0459 0x17c2518c01b0f0d 0x99c71a4a3b8b1e)) (q (w 0x294e18c82aa949f 0x1c92543c0df111d 0x1c960ca890510ce 0x3724157819b0009) (w 0x2b0e23889189523 0x2eca581c5c70f4d 0x10642724b1186da 0x2c9e06f81f4963b))) (q (q (w 0x2d560c4818705cd 0xab23d8c7b10999 0x8b20eac1d5051e 0x11c41a24bb383ca) (w 0x19840ea44718682 0x2d5471c41d58c52 0x53468b80b4977f 0x2640b3414d822e)) (q (w 0xfb405d4bfb8976 0x15fa5fec09902ce 0x2a9a622c2390462 0x1d8a553c1df05e2) (w 0x315e29c8ded00b6 0x41c31f869915fd 0x31a612c822c98b7 0xca4045828317c5)))))) (q (q (q (q (q (w 0x325646d85f8990f 0x18f2654ce870651 0x247c037841510b6 0xd3c1a5876290b7) (w 0x38740d38cb6998b 0x3dc0788cc505ae 0x293e5278d24998f 0x53604281750299)) (q (w 0x11c2548ce091521 0x1d46ec4cd58c2e 0xc5c19e8cb899b3 0x31260748c489973) (w 0xd1a66ece4914b9 0x33ce18e82af0462 0x33f618e82790c29 0x17e2688c53905e9))) (q (q (w 0xa043974d2d8b76 0x353e0b787cc9a63 0x6a4a0c0e91281 0x3a43c24d61927e) (w 0x167c60389c89ad3 0xcc01780b4980f 0x35d60b98e169ae7 0x1d926ddc1c3131d)) (q (w 0xa226e1c27d0502 0xdb466c428994b2 0x372604980b49b8b 0x1532539c55114e5) (w 0x37a4086454d918e 0x372e13e8b22918f 0x27e2137c26f0689 0x8fc1434de586e6)))) (q (q (q (w 0xedc2c18c0e9bd3 0x2f1e5e3879e876f 0x1ec2607c27d0e5d 0x14fa3d8c89510de) (w 0x634287851109ea 0x15fc0fc83510aa2 0x1c613f8071157e 0x15da075c0eb18d9)) (q (w 0x38241a04abf8a86 0x10fc28b4c6d8cd2 0xf24284443f8b0e 0x1e026f6c41d079a) (w 0x15442bc4dfb9c3a 0xd76035835c9bfb 0x363e49388951b1d 0x15e2529c28f14a5))) (q (q (w 0xaa613c831d0552 0x2f405c804b1221 0x33462f58cd09c0b 0x162c21f8bb50591) (w 0xd561aa88f4887f 0x2afa4cdc3591335 0x162c4874abf8822 0x2ed60ca835918ce)) (q (w 0x5c008801b0d71 0x38865ff87ea9c2f 0x363471cc4a30bf9 0x210431185769c93) (w 0x139c274845d0802 0x210272dc543093a 0x151c72d860102a2 0x396e07d879082a3))))) (q (q (q (q (w 0x15e422c89e70e51 0x138c039827d07d6 0x18041af849d0fae 0x5440b5854308ba) (w 0x1dd40bb879086bf 0x167c39d8723193e 0x206c0a8835f1082 0x11ec3f541518ffa)) (q (w 0x17545ff818d062e 0x1c7c330887903f2 0x1cc13e85790e52 0xd7e2a385430fae) (w 0x1dd66f98a631679 0x14ec4328831062e 0xa5c47b8ceb0d72 0xdb46d049e785e2))) (q (q (w 0x249c28b8e3d0f22 0x279c3f58bff0e8a 0x151c2a1835f05e2 0x117469c88450a8a) (w 0xdfc72d845886bf 0x210422e835f1072 0x1ff440d81511c7e 0x1d2c36a8df282a3)) (q (w 0x28f418f87ea86bf 0x1dd64228775062e 0x3634177835f1c41 0x1dd435c80fd1a0a) (w 0x117469c85470a86 0x225c5ff435f908a 0xbbc3f587758bf2 0x1ae407e8d051b1a)))) (q (q (q (w 0x279e69c85470a86 0xf5c1e685ad09c5 0xabc0c6850f0a1a 0x32f259ec2ef0fd6) (w 0x117422c8d8d1546 0x1d3c3148b3c9a0b 0xbbc3f58bff063e 0x165470b83651a0a)) (q (w 0x1e4407d88cd196a 0x11741af883113ce 0xd7e42285470a86 0xd7c4f3ce3f1081) (w 0xd7e0a887fd1036 0x2cf624984991c2d 0x1644682ce011c2d 0x3412700c455196a))) (q (q (w 0x2642682c591085a 0x3414229836d00e6 0x10040b58e0101be 0xbc427184e70fae) (w 0x2104697845d0c02 0x5441af8b3d1c7e 0x1e420a8c81b0ffa 0x54640d81510972)) (q (w 0xd7e07a80fd0d71 0x11ec0d98e1d0f21 0x1ef44f38687065e 0x26cc1af49e79cb6) (w 0x29545a3435f85da 0xb9c41c81c115a2 0x1f5c176835f197e 0xa5c4f3883117a6))))))))) (q (q (q (q (q (q (q (q (w 0x28921afc81b104e 0x150c5a388950916 0xd7e413835f108a 0x1f5a4f3c46308b1) (w 0x1c3471e4a2597a6 0x151c17385f90eae 0x10444584b3d85e2 0x2cf42cc845b0946)) (q (w 0x1e4407d854702de 0x340a512c841144a 0x271c50586ef0e46 0x10441d1839f0742) (w 0xe8629d8808873f 0xe8e2a2854311a9 0xe8617889170741 0x20c41d080ab0fad))) (q (q (w 0x10441cf84830746 0x1e4407d884f108a 0x5bc1b687eb0f7a 0xd7c71f8841144a) (w 0x1ff440d8151104e 0x5462a9887a8157 0x2ffa1afc1c3163d 0x12ec58e439f8aa2)) (q (w 0x115c25f83888747 0x1740f5454588aa 0x3902404c52d0a56 0x15ea43dc63f1236) (w 0xb6429648d59cba 0xec40bc841e9417 0x124c27384e30756 0x27f461c87e6944b)))) (q (q (q (w 0xb940eb82f8963b 0x333258fc33705d6 0x99c19c4b3d82ee 0x6240c5859a9a0b) (w 0x385e0b6875e9c03 0x1f8a710c05d05d5 0x219c5b44e3d80c6 0x34ec03c82109c7f)) (q (w 0x39061ac8b6880f3 0x396e2858245199d 0x13a272ec4b90f29 0x15444cc4e678972) (w 0x22fc43385f50872 0x14cc0c38bb29cd3 0x18c5ca4bb389ea 0xfac00b83889cdb))) (q (q (w 0x319625b8c649cdf 0x229a512c4b31449 0x12ac2fe4e758972 0x434011843a9cf7) (w 0x1bac45f86f50c82 0xa5c72182ea9cfb 0xc8418d8d0e9cff 0x3a0e30485f49d03)) (q (w 0x6bc286802f0419 0x13d429a852a9d13 0x1d541d987569d17 0x154c27888571816) (w 0xfc01189728767 0x41c086843b086e 0xa7c07a80d68047 0x22845a64e8d885e))))) (q (q (q (q (w 0xd2c1a684529d1f 0x1e962de87a49d23 0x1c2749c0630fe9 0x1c642b04071882a) (w 0x103c57c45618cda 0x2be629a850c881f 0x348a74ac035042d 0x86c0f286f904ce)) (q (w 0x3a5e18f833e8df3 0x40274cc27d135d 0x14e46754e9b818e 0xbc429c8cb69d3b) (w 0x1c444ee835c996f 0xbc4bc4e9f8a2e 0x16141cf851092f3 0xc7c15782ab031a))) (q (q (w 0x3a865e987ce873f 0x3a8e5da85870441 0x3a960c3818b0a5d 0x3372753c27d0d75) (w 0x106c64c4cdd8a6a 0x61c00a8ce09d53 0xf0c50b4ce18316 0x22ae45584b0942f)) (q (w 0xe4a755c41b09c9 0x143a5fccbf906e2 0x10b41dc4ead8ac6 0x3ac618f8d929d5f) (w 0xe22759c429086d 0xc7c5e34eb587d6 0x61450c4eb7862e 0x27546534a198316)))) (q (q (q (w 0x1bc465749d584fa 0x305452a8e7a995f 0x16143158bf694ab 0x2c4c2fc8b8f04f2) (w 0x1a0c31e875915fe 0x3ae60b787bd0d2e 0x33d4285853b0f85 0x19b422087b50f66)) (q (w 0x6142fe8af7171e 0x15440b787bd0316 0x1e7c1798bc69d77 0x1f0c1e3846718da) (w 0x167c4e384cd062e 0x1a6c49186f10682 0x3aec3ae87570eb6 0x1c8c699857704f2))) (q (q (w 0x27543cd87bd1d72 0x22c24eac16f0822 0x12ac458ca550b02 0x5bc6c8827313aa) (w 0x28642b649d58822 0x1f640864a558a16 0x351c6b581070fb3 0x1adc704879f0582)) (q (w 0x5400781890cd2 0x122418b87bd030a 0x9f4139879b0956 0x119c34d864115fe) (w 0x169c4798c070e7e 0x2f5a5e3c16f0f9a 0x64299837f1d5e 0x62c0c38015001e)))))) (q (q (q (q (q (w 0x351e7538d9098db 0x1b9407d8b5505e2 0x54007801913aa 0x1b74373877f02de) (w 0x3c5e387c30952 0x1aea4eac0150032 0x14cc29c836d1ce6 0x5400780190a5a)) (q (w 0x351a6b5c18b030e 0x5400780190a72 0x240c7524d4782de 0x88c4ea8d6b1a8e) (w 0x27b24eacbc70f86 0x27546554bc78906 0x20424eac16f0822 0x87452a4d478b3e))) (q (q (w 0x370252ac18b030a 0x35ae208848b1336 0x217a5d5cbab0991 0x1e7a42fc3530ab2) (w 0x61418b831f08f6 0x3a9e30385b29b83 0x392a4a3c9471885 0x3abe111818b030e)) (q (w 0x29fc35485871b69 0x154c039835913f2 0xd140b584ec94ff 0x1ac400e869b0836) (w 0x9f41ac89f910b6 0x126400a800f0032 0x180463689d50f5e 0xdb46008a7f0f8e)))) (q (q (q (w 0x1af475785390d76 0x27543d7845d19ba 0x640c3818b0446 0x25a253fc015001e) (w 0x37c211848302d6 0x116422984e309d6 0x88c2b98bed096e 0x62c299845d0c02)) (q (w 0x2fb42764969830e 0x31b60ba877e9803 0x17043338af30211 0x70c6368c010906) (w 0x1ef41118c910dca 0x1e7c4ea87af08ba 0x1c7c43c8641189e 0x19844308b7d1496))) (q (q (w 0x6413e8d790e52 0x30060398015001e 0x30042d68eb7067d 0x1f1c6bc87290d36) (w 0x9f453f853312d2 0x1af475785390d76 0x88c0c5818719ba 0x3c00c89d50f5e)) (q (w 0x2c5c38f4969802a 0x1f1c1ac85530af2 0x18c212827d0d7a 0x391c67086bb0a6a) (w 0x3c00c818b030e 0x25a64b487ab002a 0xbbc35d8bdf0dc9 0x644b486e705e6))))) (q (q (q (q (w 0x390253fc015001e 0x16f44d6874b0daa 0x25a43738a7f1d6e 0x154c00a800f0032) (w 0x22545c74a7f8f8e 0x1243a281d1162f 0x227c4d6825104f2 0x16f463e88e10f4a)) (q (w 0x25a437387bd101e 0x3c00c8c4f063e 0x1f1c53f86f7002a 0x238600a800f0032) (w 0xda41ea83c90179 0x1e641e680bc94ff 0x5e453f850f0ada 0x2f7c68d801c97bf))) (q (q (w 0x295429d828700f6 0x1ebc47087b30446 0x8740c2818b13aa 0x300600a800f0032) (w 0x370437281c91489 0x2f7c00e816d1802 0x25a4373818b030a 0xa1c4ea87af0f8e)) (q (w 0x9f403d821d0446 0x1ecc52a853b0d76 0x54007801911c2 0x117473a877e843b) (w 0x1ebc30080630dba 0x3c00a821d13aa 0x12e40bf421d8032 0x15ca0bfc0df0b12)))) (q (q (q (w 0x5b41a348e1874e 0x5b42d449698502 0x87461e88108b53 0x295600a8019001e) (w 0x2f7e21685c71c01 0xf7c2fc846b0db5 0x8843d985630772 0x38042118439086e)) (q (w 0x1f1c4ea87bd0be6 0x1f1c24e8bdf1a5a 0x1cd445f89d50f5e 0x20442d18733112a) (w 0x540078019043a 0x11ae52a87c7065e 0x20442358dbf0f55 0x5400c800f043a))) (q (q (w 0x18c61e87c688d7 0x64007821d1022 0xe741c346db802a 0x248649084fc873b) (w 0x2aea5efc5870906 0xd441b483d51256 0x31b65b288ba9803 0x17f42c0858308de)) (q (w 0xbe452786e70bf2 0xb1407d894505d6 0x22fc3de81870312 0x1ccc44a89270e6a) (w 0x204452a846b0b42 0x1b6c36e89d5043a 0x62600a8019001e 0x2fec6008ead0771))))))) (q (q (q (q (q (q (w 0x12744c0817501ba 0x223c40280df003a 0x6140c486e50672 0x1ebc11482230316) (w 0x168439f8a1313aa 0x11ac37b86db0dba 0x8744088a550f8e 0x62600a8019001e)) (q (w 0x33ec431854f0cc9 0xd64110843b084e 0x27543de81890d7a 0x225439a8867117e) (w 0x168439e89dd0e66 0x3c10e881114aa 0x3c3c380150032 0x267200ac0150032))) (q (q (w 0x1174229418981f6 0x3ec62386e48317 0xd341a5845b01be 0x168c3998895002a) (w 0x1e1c25c818b1022 0x87600a834d0696 0xed410e816f1181 0x87600a83a9075e)) (q (w 0x88e69e8ca90be9 0x1aea114c4870bad 0x2dec13e89770a76 0x1bac34d899b068a) (w 0x8741a789c70dea 0x122c1da83a9075e 0xee635f80150692 0x2304235c4111955)))) (q (q (q (w 0x3ec22d88cd0946 0xebc1a583b50f0e 0x87400a834d0752 0x1ef631d81068db7) (w 0x2516342863f18a1 0xd0434582930592 0x9e413987bd0d2a 0x21dc1dc85cf1376)) (q (w 0x62c22d88c101be 0xd2c1da86b90946 0x541a683a9075e 0xee636d86e5043a) (w 0x230236dc0df0f79 0x1b6c22b845d137a 0x17f43ab875b0de2 0xebc1a583b50772))) (q (q (w 0x87400a834d0752 0x116a36dcd470773 0x22545b880df1c72 0xd341a586db0e66) (w 0xee4408821d002a 0xee6247885e843b 0x15ca36dc38d0ba5 0x217e297852b04c6)) (q (w 0x8224dec48b0759 0xebc10e8b950d72 0x275600a83b50752 0x8946124a4f854a) (w 0x39b45278c030b9a 0xebc1d483b5043a 0xd3414b859b05de 0x2dea52ac34f002a))))) (q (q (q (q (w 0x30062a88553183a 0x217c2e6853511f5 0xbbc14b859b14aa 0x293c1a6834b069e) (w 0xea41da821d1cda 0x8821a6c015075e 0x22a621287c51152 0x3ae6ef80eb0591)) (q (w 0x3ac1b7854f1385 0x383c27e81970b12 0x284c43786ad0e06 0xd6436586c10d8e) (w 0x109435c89290872 0x14d435e83590dca 0xd341a5834f17b2 0x1afc6008a4f0d76))) (q (q (w 0x8745ca83491cda 0x541da83a9075e 0x14d435e83591ca2 0xd241a78c0117b2) (w 0x2e542128a4f0696 0xed410e8e6d0d7e 0xd3400a83af0752 0xd3444d86e481d7)) (q (w 0x3ac3738a4f0d76 0xebc1d4821d172a 0x852075c015076a 0xebc10e8b950d72) (w 0xd3600a83b50752 0xdbe0dc856d0a1d 0x34fc28782431501 0x120c00e817911f7)))) (q (q (q (w 0xd3c06e861310b6 0x1afc37b83730692 0xea410e8b9500c6 0xdbc00a83af076a) (w 0xd3435d8c4f16f6 0x1bdc1a4834f1182 0x2e5403186bf01d6 0xed41d483af043a)) (q (w 0x35945ca434d802a 0xed41d483af043a 0x1b4a1a6c34d002a 0x1aea1b7c4111336) (w 0x1afc35c8c4f042a 0xebc10e8b9500c6 0x1bdc00a83b50752 0x14d44bb40eb81d6))) (q (q (w 0xd3437380eb16f6 0x2e540318349069e 0xed41d483af043a 0x8f455e40eb802a) (w 0x8746df8b94869b 0x541da83a9075e 0x31e2075c0eb1022 0x11fc00d43a98966)) (q (w 0x1ae627a837f0b36 0x1b4e3e18e1d1cfd 0x2e424cdcce312ed 0x28bc4f18dd30086) (w 0xd6424484850822 0x10944a3886c9387 0x164c2f182bc928f 0x22fc43385da8bc7)))))) (q (q (q (q (q (w 0x2f41f880b28bb7 0x293e25e8cb487e3 0x114a52ac27d1b21 0x1162540c52b07f2) (w 0x42a55ec3f507f2 0x2f62600c065008a 0xdfc5334c039ade 0x2dc0a580bc94cf)) (q (w 0x30962788c668297 0x33e06380cf0271 0xc1e09d83070285 0x2482612c1951849) (w 0x24d421c83170b0e 0x50a490c8bf10ce 0x143c1b48033006e 0x1b7a648c5f30b1e))) (q (q (w 0x12cc65a46df880a 0x2be627a8af89953 0x338e1198231055d 0x250a6a3c4b91a81) (w 0x10646f7484d909a 0x7244c649438836 0x2a3e5478afc9adf 0x1b5427e85871251)) (q (w 0x37062de89cf0e96 0x16d2700c4b90f05 0x9cc3454e0f85ea 0x2cac5474e3984f2) (w 0x2bf43898a130392 0x2bf603187f0951f 0x2b441cd8d010081 0x219c49389dd0e3e)))) (q (q (q (w 0x2642595c6fd0e0a 0x17cc07785911796 0x1544001800100d6 0x2cac4ae8b69033a) (w 0x27f4117833109e2 0xb141d089b10fce 0x7bc3f187f10f3e 0x1f643de40018f06)) (q (w 0x2e3c3ae87570c82 0x364413c82730cd6 0x12245db8bb90fbe 0xe3f584111956) (w 0x1f8c00180fb0001 0x120c3c184a315fa 0x261c31a86550c9a 0x104465584ab0fd6))) (q (q (w 0x23d41a984348003 0x22542fc8b8f0b06 0x9cc37586e9117e 0x2c3c51584cf04f2) (w 0xe2088cab0956 0x247a000c7eb0002 0xe6c077c6b10c82 0xe863b3841300de)) (q (w 0x1ba2000c16f0001 0x120c2dd89c7177a 0x133a209c5f50bde 0x22543788d2d1402) (w 0xc5c1a086910d32 0x1f9a209c4110826 0x104461485311b0e 0x2e3c6d3857a8c6b))))) (q (q (q (q (w 0x1c8c3788e7b1666 0x1a4434b8699112a 0xc5c1948341049e 0x2c3c20887eb0f3e) (w 0x1fc40b784130aa2 0x17c459c8d2c8c9b 0x15442b78def093e 0x15ac24f8a3a8f7b)) (q (w 0x15aa3eccc291836 0x240c2b98a5d074e 0x1d9a3dec7f10f7a 0x3541b48033016e) (w 0x17c42b584831c0e 0x2fb42e483a707fa 0x7f40fd81f310be 0x149404681db0402))) (q (q (w 0x260420887d90f7a 0x14e420985b50f06 0x1fa457e87e302de 0x7f632687f10002) (w 0x86c3cf8dd70741 0x2e6c38343a1843e 0x13bc22d84fd01be 0x8041d08c1b0b2a)) (q (w 0x1f9c4fe85510382 0x37bc1bf84bf0aca 0x260420981fd0ad2 0x1f7c0b785b50f06) (w 0x1fa43f885391812 0xe8657e87e30002 0x2f3c03080df06f5 0xdfc1d0820d0c9b)))) (q (q (q (w 0x9044fe8def097e 0x7f412385650ad2 0x1e0c20889810826 0x1fa429c87f102de) (w 0x7f657e87e30002 0x113c37c89031a45 0x32fc07d87828743 0x77c1d087630b2e)) (q (w 0x128c32682108827 0x27f46c88cab04da 0x1fa40b7853914ba 0x104457e87e30002) (w 0x19364a282cc8ad3 0x1be62668b331771 0x2bfc1a08ced1c71 0xe52383c69b1426))) (q (q (w 0x2bcc6a5837d00d6 0x1d7437c8e7b0d3a 0x38438386b10dea 0x10443f5864d01ca) (w 0x34c0b4464d961e 0x240c542826704d2 0x1ac43ae86351a5a 0x1fa429c8afd0fc6)) (q (w 0x18ac68e46358002 0x2bfc5898c0104e6 0x1a6c50986410c57 0x112c22784490c6a) (w 0x1e0c32681c10ad2 0x7bc2d784130fbe 0x43f4816f0a72 0x7f60fe8afd0fc6)))))))) (q (q (q (q (q (q (w 0x284c320862b0e0d 0x5bc0f787eb0d36 0x1fa40fe8e9d0fbe 0x3cc74844138002) (w 0x2f522b4cbe101f2 0x2e3c2fc85850d16 0x2bcc4dd827904e6 0x1e0c37c8569003e)) (q (w 0x1bd43ae84cd0946 0x7f474e87df0826 0x1fa40b787eb0f3e 0x104457e87e30002) (w 0x19044bd87c88003 0x1f242088ca70e52 0x1c344c640018002 0x180473a41fd9426))) (q (q (w 0x1f943f8878308ba 0x63f88e3d0002 0x13b2209c281159d 0x1aac5d8462b82f2) (w 0x6d42d6850a8c6b 0xe0470e8e911516 0x11644458def0b2a 0x13ac654864d88aa)) (q (w 0x1e0c0ba80fb1932 0x1f9c2a884011a72 0xecc60589370fbe 0x1174000879f011e) (w 0xece3e4827d0fd2 0x326427584650c99 0x1f9c4558d3901f6 0x1f7c2a885590802)))) (q (q (q (w 0x15e42be8d7915aa 0x1d6438687231ade 0x13143f5879f0eae 0x1fa422e843d0002) (w 0x5d41d987c904fa 0x235c3ae8a130f06 0x120c65d43b38002 0x1a761fb89d28c9b)) (q (w 0x155c2bc82311875 0x14341e989788463 0xe6a355c1af0a16 0xf2427446f980d6) (w 0xa4c1af47078936 0x1d740fe87568f7b 0x10442bb41fd8bf2 0x24de08b81648fb3))) (q (q (w 0x27b44e785871751 0x25e63f389fd0aa6 0x3a2c296805d0739 0x149a1cec53509ea) (w 0x149e295852d00ba 0x4e2104c2090f91 0xa8406b497b822a 0x1ccc44a8a06931b)) (q (w 0x3ec22d49918b4e 0x1ac03286109363 0x274e6df87e2939f 0x28061bb83711a95) (w 0x28ae49388950a81 0x145a542cb5f17e9 0x108c2c3845306da 0x221e44385f895fb))))) (q (q (q (q (w 0x68e0d1835b0871 0x622499c3531265 0x100c264418982e6 0x1dc59444c98956) (w 0x13d429b8d489653 0x2da65b989729657 0x31cc2078b8f11e9 0x115a5cdc4f10462)) (q (w 0x3d41734ba9870a 0x38fc38f4bb1853e 0x2fd643383e89797 0x34125aec6f116b9) (w 0x5840b383ff022a 0x30260b78b709803 0x235c73d8b9b1a05 0x2bdc3f487eb0822))) (q (q (w 0x302e13385729737 0x14725e5cbcb0af1 0xda261dc4f50a6e 0x2c7265dc03307aa) (w 0x219c45f87e70aa6 0xd642a98c38963b 0x336a6b7c867117e 0x12a43d84d798b7a)) (q (w 0xc0c11f8c688f63 0x23a6474810c98d3 0x319a6c3c0a30211 0xb6430d4da78b0e) (w 0xbaa6ebc297057a 0x7943be8e3984ce 0x13d466f852e9c7f 0xaf266fc42f0026)))) (q (q (q (w 0x394614b830305aa 0xc5442982b51995 0x10bc2c8800d09ea 0x337c29640d181a2) (w 0x13d406680d11ca2 0xc5607a838681a3 0x14bc29682eb07ea 0x3442cd830f0026)) (q (w 0x85a665c4f5052e 0x31c4298cdf856e 0xc241878ccb1bae 0x13d4068859b0626) (w 0x36416040d1852e 0x8b40d9850b0492 0x6414b84f503ca 0x302c1754ccb81a2))) (q (q (w 0xfd414b80c71baf 0x13d4665852d0a5e 0x142c12482c09ca3 0xc5471f4e7f8366) (w 0xfd47288e7f045a 0x344665852f0a5a 0xa5c27a80130032 0xe0c71f85728033)) (q (w 0x7a4297852d00b6 0x1b72068c4f5052e 0x34600c80d100c6 0x3440db821717b5) (w 0x8b2068c29709ea 0x39fc160856d064e 0x1434285821706ca 0x61c0f4834b036e)))))) (q (q (q (q (q (w 0x13d4296852b0efa 0x39fa0c3c019052e 0xa5c27a81b3042e 0x7a4481852e862b) (w 0x217a1c1c18709ea 0x13d41c1834b075e 0xd942b643838032 0xe0c0db850d0a16)) (q (w 0x34618a80d109ea 0x15bc71f8d5f0a5d 0xa5c27a80d103ca 0x1cfa068c015030e) (w 0x2e0a0c3c5a10c1a 0xe146e8438380e6 0x142c193856c8c1b 0xdc5bb83650582))) (q (q (w 0x8725c1c4f50692 0x8b45c1850d036e 0x14bc75281e5062a 0x3443068019052e) (w 0x179c2b64b8389ea 0xb04008842d0b36 0x1434285821706ca 0xa5c18a834b036e)) (q (w 0xdfc27a860d0032 0x320a00cc0d11706 0x6400781851432 0x158c2e6400f89ea) (w 0x3a3200cc3ab061e 0x10b44dc40d1856e 0x441b28eac830b 0x36ac35b4315836e)))) (q (q (q (w 0xe4c20289cf0bf6 0x225439a88bf072e 0x169c39e89dd0e66 0x1e5418b88988bcf) (w 0x1a6c1a2833f02d6 0x9f403983970d62 0xd4465d85e70fb6 0x106c73c45e7817e)) (q (w 0x10546e587649373 0x27744dc80a30732 0x169c39f873d0cc2 0x99424f8e830f2a) (w 0xad41888e1d045a 0x179c287818d0366 0x158c03d85bb061e 0x6c175859b0776))) (q (q (w 0x8745d880f5085e 0xa5c27a8185062a 0xdb400a85370a6a 0xdfc1c2800f0a42) (w 0x996162843d0156 0x179e20a80a30d5d 0xe6435886410b51 0x179c3ed86c3082a)) (q (w 0xee06d803a882b 0x10bc17580190b35 0x1e6401d821d01ea 0x19840fc818d0a1e) (w 0x169c1c1873f06a2 0x1de43b2807304fa 0xa5c27a807d082a 0xe141b685370a6a))))) (q (q (w 0x173200cc00f0a42 0x36430d859b0232 0xa5c27a80f5085e 0x1f6c739882a8bcf) (w 0x220c3d6816b0f9a 0x22c1d58e1d023e 0x29c058826a8c37 0xf5c30d8b871106)) (q (w 0xc5c1958a29064a 0x36c01d82c10a1e 0x179c1a581b706ca 0xa5c27a80190116) (w 0xdb400a85370a6a 0xe1400785210a3e 0xcc2650756 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,136901278269492),(1,58280626585632),(2,762603102947862041928107343876),(3,66524144902182),(4,3173083187703512612868),(7,1044962122512392373),(8,119860593524869),(10,163),(11,119860593524871),(12,69823915659917226996588725),(13,119860593524883),(14,657604719426961424),(17,102769025321356900470194208),(19,15975186632399147565061),(29,7231938918596048126085),(32,10846928735012546469897),(49,2072663),(56,911223011752837792167079780369),(60,70124486732194071538958470),(62,11275468937),(63,37178380014216029816602668),(70,1121523314164293729),(71,56631157514281),(72,14363025563),(77,8523413693229088104591),(79,126455716831369),(80,557139212270719285252192338054),(81,11275468809),(85,7181353014),(96,155037179535383),(98,1855502838491316229),(103,846764701010518156),(104,64986588923851839359893651),(105,100067639189659),(106,6510313489),(117,9798992004),(118,828761848916811924),(119,2695185),(135,1139540462862303411),(136,6778708009),(150,7674638250120938897544),(162,6715340007592569225350),(164,8228238736213790589068),(165,67405289081771194986889352),(166,68007944116079295816859781),(168,563005485268844576),(189,8707908163813707972805),(190,77380587521266241387331744),(191,7261659776414903508167460131225623),(192,62870599741582824055120008),(193,76170665509898944110649499),(194,1139534965237276850),(195,66523205255204),(196,67103315912816914985115793),(197,9187491980683735875782),(206,10773132750418941878276),(207,10773348927599370633253),(208,10773348923201055662084),(209,102769468016187572431978533),(216,436899746758787080),(220,810742502202318980),(221,828761849185280148),(222,1026915284316102788),(223,1026919682631049348),(232,262460819745340580137078677510),(233,10847144907794660253702),(234,8782545832499102681433765662752774),(245,819750800968704134),(246,1035923583082487942),(248,15975150614050240872489),(249,1040433780048076967),(250,18790817814),(254,67077121957926),(255,6936804533563708219540),(260,810706212881858600),(265,76473118411300978417803400),(266,11342266455),(267,1044961022799282325),(268,1580821747216007212),(270,118207298977924),(272,22817841234),(273,5192923327529852774867304614977686),(275,68726389776454),(276,1711436586065551420),(277,22079488068),(278,102266259734690),(280,1657520382855127085),(297,1396146124410445839),(298,1914056233065955342),(301,62870489056614781230874760),(306,76473081517829874637004981),(311,175925014896672),(315,1783483730447704105),(324,105015240016016),(337,837769598330101906),(339,24763662384),(340,1657493991220199469),(348,1130507972356915350),(366,9298280537015211974825),(368,51681073471536),(384,15385134029617613914138),(387,76170444013856571874508940),(392,105015844151461),(393,124258908332187),(394,76473007717344430653874309),(404,139100905914530),(420,887298196832829572),(421,896305396087570564),(422,1031448572636569773),(423,124804368744580),(426,262473817026211139640973705260),(430,180326685523973),(431,262460819782225059435908317188),(432,14500672110894157807622),(435,15302492357),(436,13691822212),(437,15302434948),(439,68726255525958),(442,77379554490089513927573649),(445,360325355732647944),(449,66525151658025),(451,117661570228358),(452,126457663250566),(454,4612176960270029504558),(462,5192913424614001442187910292619424),(463,114859317102700197466578997),(464,574474001701354503711619473574),(465,68010194893606652984156305),(466,1837526928123871308),(468,8302021240249378291847),(470,68726255525980),(471,932334193106534532),(473,616563661100781968573464903732),(474,986377388634980484),(475,6912983127),(476,208930027315277),(480,37480722248671019294900268),(482,881443836964103230413219414052),(488,1153060606586691772),(499,5839118384),(500,1603350193733673028),(504,7637744768020833730696),(515,1837526928593731665),(519,202316918300749),(521,6912925713),(522,1116985076228866065),(523,76472970819332340091977876),(528,3129427),(533,188022327394323),(537,119861130453138),(543,3800457168983094124566),(544,4021845121114304888878),(546,626467786025566774630070681732),(565,6510329888),(566,22817792091),(568,1819630178432098336),(573,1121499673590669476),(574,229261395329077),(594,9445872502354197463202),(608,554661822473859659052858130574),(612,193520556802127),(633,213861857525859),(635,1126026365982359730),(637,1531279405287620645),(640,67102098400679855119319182),(653,53881573171255),(654,9335097462319832473769),(659,71939646596776408280121521),(660,131404995559591),(672,210030746722374),(674,69521204589670399349014662),(676,262474118076930293647676858374),(677,8389435433),(678,3726512548007385628713),(679,180326282944580),(687,37783433323425291303231529),(688,307042076882518952194490089516),(691,8449626711987856973988),(692,69823657410009289765150852),(693,130307430383788),(694,138554371571884),(696,16040902830),(697,16040706222),(710,9150598493085333971064),(724,18790817809),(736,208915598639163),(742,138555311210682),(748,1711436585126035516),(749,1878056576125272100),(750,170980971159590),(752,25638371396),(753,9482766002593493065876),(763,591803348973305378605460881567),(767,1117016417478754424),(770,24697774257),(773,213856219611140),(774,8560329705974398378119),(775,216055242866692),(776,218254266122244),(777,8389361717),(778,32989040255024),(779,222652312633348),(780,224851335888900),(782,1751958533056086060),(783,188022998622278),(784,22079078408),(785,3022969),(786,828762948898046100),(787,1769972931565568044),(788,3547445),(789,9445746396616225063057),(790,3318029),(791,1751958535203831884),(792,24093081694),(793,37480722248671019093557292),(794,180876911181865),(797,3449113),(799,3514649),(800,3547417),(801,1612459097813606447),(802,3350811),(804,3252517),(806,9445746397711977652305),(808,3252519),(810,3350823),(813,3449129),(814,3481897),(816,3547433),(817,1769972933713313868),(818,37480611550193828399530060),(819,1783483730447679532),(820,1824016129241759820),(821,1819512527466643500),(822,1842030525603495980),(823,218259904036963),(825,195735887585316),(826,207264116285476),(827,626473226191728011716297244831),(829,262474420308376188456381071364),(830,2548009),(832,72241841050081336164081814),(835,1121500773102297238),(836,591805464999363113123472277638),(837,37480611392548597437677612),(839,66524144877606),(845,3547457),(846,15436669071),(848,3318087),(849,3318109),(853,76170886956420411069636741),(854,3481929),(857,13577362137386958168112),(858,3318111),(859,1783483732595425356),(860,4685803659969039927738732335292563),(861,756685010740740136),(862,1026900988382969956),(863,1134987379439861884),(866,68727664844892),(868,1261038134985228295),(870,463926292795129878),(872,463918595743858696),(873,614073574520292050723610329208),(874,3449189),(875,463918595878346774),(877,940872213290171900719150874670),(878,963850593599782998),(879,4575269964623270068305),(881,1035947774888738918),(882,819735405523927094),(883,1035908187637710950),(888,3514721),(889,1008886589873487968),(891,810728206269186100),(892,180325276221445),(893,557135889458790364289495687303),(895,9335097462319832473764),(896,139100570427539),(897,3481957),(899,9445746397714998403232),(900,3800484171886811750438),(902,3449191),(903,3481959),(907,153935319138323),(909,76171514145718916993065096),(913,3481969),(914,126039962567322489535766569),(917,1860053722890649650),(918,1031448572636463213),(919,66524480405536),(920,1121522215793647785),(923,68727597662268),(924,2793566),(928,779215654939140231),(929,1117012568181407864),(931,436900847075794976),(932,68725785681975),(936,3137893),(937,103912238260260),(944,9445746396616225054880),(945,8560329705973257527465),(949,180241),(954,68727664902197),(955,20871528516),(958,8781695141208258961583),(963,86871217586308),(969,626473226191728011716364353695),(972,16913375373),(974,1121500773102297223),(976,12544348980004535115782),(978,68726255222832),(979,9445872513899271258316),(980,8523364128893101547655),(984,15238595925285077114912),(986,1837528577726980174),(988,335889),(989,56631157514278),(990,262459912940286395874350874628),(991,66524480446514),(992,68725651120160),(994,153937466810409),(998,8120664096),(1004,24696946785),(1008,8389435409),(1014,25638371420),(1017,1035926876180766772),(1023,32038674289823494663495684),(1026,991249),(1027,522466313918402277334697787524),(1028,71939646596776408078729384),(1029,8560320698773935521924),(1030,6493974569610130817105),(1031,2941053),(1032,1116972980930379896),(1033,7047444454062500708488),(1038,68727597736033),(1044,3088509),(1049,881501563282706316697627066372),(1053,229254952878133),(1057,1878069772278227021),(1059,13691822227),(1061,21475098641),(1062,194066554028054),(1063,8389402677),(1064,101167217877125),(1065,855785096552554646),(1066,846777897163497605),(1067,25636610142),(1068,188022797295638),(1069,573457),(1070,186925231865924),(1071,1044962122311254214),(1072,1333121018059104264),(1073,25636356179),(1074,846777897163571333),(1075,3416421),(1076,3023205),(1077,2695449),(1078,169328817659957),(1079,3383639),(1080,9298203974172413624452),(1081,3383607),(1082,1396146124611698710),(1083,30240126795798),(1084,3416445),(1085,28790415382),(1086,21475631121),(1087,1071984270166614182),(1088,153937466810400),(1089,66498963579883553704525964),(1090,51682885238806),(1091,210027525103638),(1092,68726389399593),(1093,8301953676907440758934),(1094,1540282755446104086),(1095,170427993726998),(1096,105015374364819),(1097,22817767511),(1098,3383679),(1099,3137917),(1100,6936791011218947203212),(1101,56630687752233),(1102,3383390),(1103,196819494412358),(1104,3137657),(1105,2629753),(1106,544988887534764064),(1107,9445872500154973225119),(1108,55531176124457),(1109,32040076422541273759072332),(1110,1139540463332327612),(1111,3137889),(1112,3800466180030438432800),(1113,75566387153120553030008978),(1114,210030746722342),(1115,3121461),(1116,1139548161390158012),(1117,102763269937208102918701134),(1118,616563055383340424267178508446),(1119,3416405),(1120,1008926177124515936),(1121,463922442357063727),(1122,111233719749015143296041008),(1123,270245117116547080),(1124,3449173),(1125,369332556396904484),(1126,9187491976835109216406),(1127,176473763921928),(1128,436899746759082016),(1129,1603336999258103813),(1130,176478864670768),(1131,3129469),(1132,77682819084263437972709545),(1133,3137857),(1134,8120565792),(1135,8389001248),(1136,16040698030),(1137,247724370334842902),(1138,247725470517608480),(1139,66524144902180),(1140,10330721647072387530757),(1141,9335097462319832539309),(1142,169328482099236),(1143,3137905),(1144,633901773859710819173389476008),(1145,66526963810336),(1146,32039854985043497118449708),(1147,7932928714643804070023),(1148,103366442524819),(1149,69219342092158518741434516),(1150,1153060609606779061),(1151,224857241894961),(1152,18858262596),(1153,16040648878),(1154,3416373),(1155,187470759501860),(1156,454908646904979492),(1157,68726255485010),(1158,76473745596118425104982184),(1159,454917443937665060),(1160,92370050818182),(1161,8781695141206178586793),(1162,1139511873076895892),(1163,6789226074075533926550),(1164,6308626464),(1165,3514709),(1166,1153058409375244457),(1167,2293777),(1168,126039962567322489535889461),(1169,3449209),(1170,176478864810032),(1171,3383655),(1172,4612235516962333753426),(1173,990879888884990013),(1174,950360688727212182),(1175,25636356147),(1176,9335052421375286984858),(1177,186923486953549),(1178,229252738285621),(1179,8191340761509778415758),(1180,6308888624),(1181,3022970),(1182,9334881263145949929620),(1183,1126021967399051411),(1184,1720563080654151735),(1185,8302016732799110881332),(1186,20871651350),(1187,391851654515187765),(1188,8117504253864033755205),(1189,14027366532),(1190,32988906012704),(1191,6493974569610265034885),(1192,208915598639164),(1193,138555311251631),(1194,25637412986),(1195,238047824592932),(1196,216195324518334472),(1197,616563056637840618469367021703),(1198,195719848542244),(1199,1017933926738911410),(1200,202314233544749),(1201,3449175),(1202,6308945942),(1203,549490837424848966),(1204,21475328017),(1205,3449161),(1206,3579091732649654616072),(1207,3579082725450534092808),(1208,549490835277103142),(1209,3911083585281550499844),(1210,1711498158918287452),(1211,9298203974172413624516),(1212,102767107193257751997022260),(1213,6936818032816711434380),(1214,828762948898160788),(1215,2793801),(1216,139102919516319),(1217,18790817824),(1218,9335097462319832735908),(1219,1837526928593756238),(1220,21475172384),(1221,7674638263316085088398),(1222,7748474768760792842387),(1223,170427993727014),(1224,68727597703255),(1225,1022421581367271574),(1226,67102098387169056237207694),(1227,17249042529),(1228,1603340847750471748),(1229,9298203974172413665476),(1230,549700692145365843807275499665),(1231,963862685744357416),(1232,1126024165750956215),(1233,1017933926738911415),(1234,3514711),(1235,111234163051921928396480529),(1236,8560320698774472663204),(1237,67707446749699107198189704),(1238,1711436586065633340),(1239,8389099568),(1240,8191322758108935544991),(1241,1139511873076895877),(1242,208915598712924),(1243,22817824836),(1244,8301958167859664371848),(1245,3221487638),(1246,8389435489),(1247,23689920544),(1248,68726389776471),(1249,7464738855454494224234230280069206),(1250,8191075032088595030158),(1251,193520556802080),(1252,23623114844),(1253,563017030878855200),(1254,4612235516959112167456),(1255,26642366473),(1256,162730472685576),(1257,117659824758836),(1258,761188610368110644),(1259,208915598884909),(1260,1711436586065240109),(1261,27716984926),(1262,3514697),(1263,2582850441485029261320),(1264,196819494264902),(1265,180326417072136),(1266,180325276237865),(1267,9150593988936689303702),(1268,50582098542614),(1269,22817841244),(1270,186923755470930),(1271,3121493),(1272,9335174021314206433439),(1273,549700692219197857197966221462),(1274,14564376673),(1275,9445872497403911454768),(1276,180324605132841),(1277,180326685523976),(1278,125356405727284),(1279,125356539945014),(1280,3911173663870832648210),(1281,454908646904995881),(1282,50582098542600),(1283,210015110307927),(1284,1062977070778040389),(1285,71939646596776408280129687),(1286,846777897297813668),(1287,68726389522470),(1288,1153058409375260853),(1289,3547447),(1290,77380587498728999716487330),(1291,180326148710470),(1293,68010194893611054185111712),(1294,1031425482020004013),(1295,1121496924677243028),(1296,3579082725450399875080),(1297,810740300292784168),(1298,9445872500154771898583),(1299,1603349094557589572),(1300,103915996954786),(1301,27716804678),(1302,1044962122310688903),(1303,180326685605958),(1304,8043708269821393158276),(1305,77380587498732848476881044),(1306,21476155452),(1307,2531609),(1308,1603372183831986244),(1309,1153060608063275196),(1310,1121499673590669445),(1311,1531393202660483108),(1312,27985150020),(1313,32987496456200),(1314,26391030841376),(1315,66525822763076),(1316,1040454673789214919),(1317,162730942472230),(1318,8389435440),(1319,986407080079646870),(1320,1153058408905760952),(1321,20670013493),(1322,6509895712),(1323,105015240097950),(1324,12819210398),(1325,1044962122512515238),(1326,1121523316177813670),(1327,117658348609669),(1328,187472101801992),(1329,3121509),(1330,68726255222820),(1331,8523409190731657134287),(1332,1013430327178879174),(1333,972895730301067411),(1334,9150553435095270719608),(1335,972895731106103367),(1336,2941257),(1337,1031448570488528965),(1338,238048294379570),(1339,8120967209),(1340,37782842991578438326140972),(1341,896317493198864519),(1342,59378191638545),(1343,7268809886546642665604),(1344,574474002033400409435856822470),(1345,169335864074290),(1346,108210298300759652438523911),(1347,170434436194357),(1348,102762605831893554693193732),(1349,569516195697485668369336287366),(1350,3440762),(1351,56631627276329),(1352,122112871452864041124741126),(1353,1657384041869451297),(1354,486445391383232548),(1355,196820836605990),(1356,77379554463065167451390111),(1357,9445746394416664912032),(1358,9445746396066469306528),(1359,227056064118822),(1360,13134568224771730079753),(1361,1121523316177961144),(1362,8523251547150365376687),(1363,1121523313090568342),(1364,9224227824150620029087),(1365,8389599326),(1366,846777897163235461),(1367,626464157218722869561577955476),(1368,126458199326803),(1369,841831266753511071165618438188),(1370,1022420481855627428),(1371,180324470497288),(1372,1022418282630906004),(1373,66525017374773),(1374,1076479072627450006),(1375,24696938593),(1376,8523224525002509566087),(1377,14905446644798959558688),(1378,1950115267191676969),(1379,8449437547608159715461),(1380,828762948898250902),(1381,1031436478075805861),(1382,626473526762809314453939830934),(1383,56630687694865),(1384,196819494412326),(1385,77380587552798587014054061),(1386,202316515500080),(1387,67102172214685994126139542),(1388,1333157302144147492),(1389,1153058409173942441),(1390,97318457376933),(1391,60150848751903525773131908),(1392,6494006103054195196039),(1393,1387164214124494853),(1394,180325276221481),(1395,1153058409375260841),(1396,2547834),(1397,186922480230409),(1398,1130533264211607716),(1399,138553766936645),(1400,8818584112559025389730),(1401,218256749289476),(1402,9334975842585475760268),(1403,25636380763),(1404,1121523316177797284),(1405,1130522268155822230),(1406,13208868674655000256595),(1407,21475631152),(1408,175925887311904),(1409,9445872501804106473676),(1410,8302016720153452175506),(1411,7932901679850289528979),(1412,118209647992979),(1413,123323420585954960200040480),(1414,549492487162134560),(1415,6510305312),(1416,180333263233032),(1417,20804198419),(1418,544961945942654984),(1419,3383355),(1420,193520556793888),(1421,68725987008544),(1422,1878126401019682868),(1423,74960153135183787734589590),(1424,1026918033095172228),(1425,162730942472228),(1426,162738794266665),(1427,18791718953),(1428,7674638261117061832837),(1429,1040457422433755271),(1430,180326685605929),(1431,22818824274),(1432,24696946735),(1433,193520556679200),(1434,8120434696),(1435,3137817),(1436,25703579728),(1437,1585335794821365792),(1438,633900261816965561004399517841),(1439,208915598712892),(1440,794672),(1441,8120967216),(1442,9150553421901131186296),(1443,3129451),(1444,74960337625144171764678804),(1445,9150431836806961201300),(1446,1720545485649223727),(1447,21476384800),(1448,29058474016),(1449,8120508448),(1450,101167352012950),(1451,1139542110049312935),(1452,1396146124343336982),(1453,140754468692149),(1454,235851754487900),(1455,1612345298024325127),(1456,13209309965288424726560),(1457,153934379614213),(1458,1612345298024915023),(1459,76473118411324069772697733),(1460,945823066162675414637872201732),(1461,25636356155),(1462,18790662151),(1463,13134536697925876686916),(1464,8120434710),(1465,210014908981327),(1466,68726255403068),(1467,108312969494662),(1468,186923150925843),(1469,1026940575633997924),(1470,1333121018260430853),(1471,28789964822),(1472,544961945942671368),(1474,1585320401457242144),(1475,7932955736241568268447),(1476,972895727079120967),(1477,103912238424156),(1478,195720251220036),(1479,3129403),(1480,262474119257702077044296835078),(1481,175930249535520),(1482,981902380337037398),(1483,3221487624),(1484,3221561376),(1485,63478101611936547758463753711916605492),(1486,1117010917370028152),(1487,186923151482948),(1488,4026794006),(1489,1139547059999326328),(1490,9335115471767049961634),(1491,8389435445),(1492,8523368657784918950023),(1493,436900847076114500),(1494,108207052182773765256306726),(1495,7674638256168252850309),(1496,968375087236694163),(1497,71939609694265668510605484),(1498,55531914305577),(1499,1824016129711661132),(1500,1783483733065326668),(1501,187471430713385),(1502,3383418),(1503,8523224525002106986646),(1504,335904),(1505,123159329734855),(1506,1585335794821480480),(1507,186931808608338),(1508,14462706768234515324934),(1509,486445391383396400),(1510,436900846270414856),(1511,70126220933327874010955926),(1512,1135007168165814326),(1513,794665),(1514,270246217567698966),(1515,626461136084909589234153734276),(1516,70126220951332925597876358),(1518,569517405619501529370367164550),(1519,881490688558545325553915420740),(1520,69823657410009289765077124),(1521,62870636662092569238446220),(1522,8523224525002509770911),(1523,53198639737299335484866695),(1524,950362887616233620),(1525,21475328041),(1526,16040730798),(1527,4665486585927598045062429685121126),(1528,99143944944950097314693188),(1529,1396172513025081391),(1530,1878069771003273284),(1531,51509735027116656698627264127892078596),(1532,13209345994085242626116),(1533,68009715161141307633746065),(1534,512564606734553706001419346056),(1535,1711436586065690677),(1536,4503209977636230447764000377847950),(1537,70126220951332925597876375),(1538,119861130453143),(1539,8120967260),(1540,8120967190),(1541,16040706239),(1542,1139547610023657656),(1543,66524480348192),(1544,29319919527919614859411478),(1545,1603411766250586180),(1546,196819494387791),(1547,6198786132583686111272),(1548,9335178527112722612397),(1549,9187550532977523703905),(1550,1121526065091354820),(1551,52896666541324006669254792),(1552,6752265023136403062824),(1553,815243901531111464),(1554,3800484180133484576809),(1555,24697512044),(1556,1121527164602982497),(1557,1153058409308528824),(1558,56631627497508),(1559,22012264465),(1560,1035925232349929606),(1561,1121522215793655977),(1562,5071174386037333283627667668852886),(1563,1031425481885761669),(1564,1603468391569203268),(1565,1139537714687090857),(1566,1024121),(1567,16040444047),(1568,68723168133158),(1569,1540278906820018231),(1570,202315508588581),(1571,210014841528342),(1572,66526292402229),(1573,1126026915805282482),(1574,270245118056071190),(1575,68726255165481),(1576,18791276566),(1577,1544788004340949014),(1578,231453372334148),(1579,75264155684703895750516887),(1580,8302034753247350751377),(1581,53329535434774),(1582,15906668685),(1583,626467786025566779028117192836),(1584,93098061459254595981475844),(1585,27649523780),(1586,77379554463065167384281233),(1587,3726683693039764258852),(1588,105016045478050),(1589,4501446951832616607794),(1590,59489849137681396957854288591679340626),(1591,237502900961340),(1592,549495785965469766),(1593,1612345298024587311),(1594,1153058409308528856),(1595,8302034751047790231645),(1596,999917878962176135),(1597,8191327264457945768071),(1598,8389058613),(1599,75264192600716641195188359),(1600,8523395679382683246727),(1602,486444291670540356),(1603,5131964674744637221160028231426193),(1604,1387164214124494889),(1605,197366028582950),(1606,1153060607593439420),(1607,1130525566757953671),(1608,626468994951359372060064514208),(1609,1121523316176773159),(1610,2629754),(1611,1139534415481462938),(1612,8302034751047790600351),(1613,170430141227061),(1614,24696455185),(1615,3014673),(1616,138554371571901),(1617,9224385468831423414426),(1618,1121523315305283753),(1619,24696717353),(1620,1013430327178879126),(1621,53332622835744),(1622,22884302856),(1623,1932166842198655008),(1624,69521425955105635693084806),(1625,463918595878076424),(1626,999919528296767638),(1627,9187518980837935972488),(1628,111230510583068039596974113),(1629,1613965),(1630,126457663250599),(1631,8523224525002509721750),(1632,98967322140813),(1633,846777347407683732),(1634,574474000446768720772995268740),(1635,4706091014078297540169694620868744),(1636,16040706225),(1638,77380403053828803833544864),(1639,71335183677961894102401192),(1640,636377653311096785366848798888),(1641,1040457421293019305),(1642,96717976517622334046126084),(1643,227055460081719),(1644,59848063818106017361830023),(1645,2531450),(1646,9187519006130528698534),(1647,8560320698773130354837),(1648,127558852722851),(1649,169328347848749),(1650,75264081708555524902273188),(1651,9150598490336890331256),(1652,56631023558711),(1653,1121523865061089449),(1654,1396149423549374502),(1655,196819494387799),(1656,196819494412375),(1657,1441321209106374688),(1658,544988887400448032),(1659,463918595878232086),(1660,195719848542285),(1661,195719848419405),(1662,3691421741),(1663,1139548160517742780),(1664,202315508604967),(1665,111225750647485610171416652),(1666,131404458836150),(1667,999917878961578119),(1668,8523409190731656716435),(1669,9445746397715736690721),(1670,68010268423848631332905102),(1671,32040039493016630860300332),(1672,9187528014426543669428),(1673,3088478),(1674,169328817692725),(1675,1013429776952729733),(1676,626467786025566779028117192839),(1677,491537),(1678,30829305680793252013326340),(1679,32038674249289996760563716),(1680,1612345298024448007),(1681,71939646596753318401589398),(1682,1071983720276615337),(1683,8412679160296561352741),(1684,66498963705999737574637701),(1685,762601289891174015509872132102),(1686,3129595),(1687,1139547610023649464),(1688,66524480274449),(1689,24696856624),(1690,32039854985043494433767428),(1691,851279296895164548),(1692,999917878961954963),(1693,8560118009301034123397),(1694,1153060608667254963),(1695,1067474069577007252),(1696,549710667369995814319500083332),(1697,8707908163811694452869),(1698,207266130001999),(1699,4564077015905960722182135312597124),(1700,8560329705974398263431),(1701,3911115110478472429574),(1702,991326),(1703,8120967228),(1704,102762605728309663215173636),(1705,1153060608667295932),(1706,22817767429),(1707,1071984270166999079),(1708,117661570228361),(1709,10920927384338698674184),(1710,1071984270166999175),(1712,9224371956932157210771),(1713,21475328045),(1714,6913007703),(1715,3383421),(1716,100066162040855),(1717,68726255525982),(1718,463909247747694630),(1719,27985420389),(1720,10920936392637465042952),(1721,7674732831760427630725),(1722,76472675441733133778714769),(1723,13691822229),(1724,2531453),(1725,21475860525),(1726,238054401302578),(1727,819750800968704151),(1728,1657368647431487533),(1729,180326685524009),(1730,109409527963689),(1731,153942903357462),(1732,7342619381939397869702),(1733,9187491977934352736390),(1734,67103352950426848959185046),(1735,27716804695),(1736,6509953056),(1737,68727597703228),(1738,1842030525804879918),(1739,262474420123940274566078980100),(1740,170435509936181),(1741,15034163287),(1742,1319612968828518444),(1743,1585388571379499040),(1744,67103315980377507874783391),(1745,7674566190327676338309),(1746,68726255444028),(1747,3726616139045353701412),(1748,123625283092460846325055492),(1750,15237452008780970213426),(1751,22817841239),(1752,27985223767),(1753,123706333732904),(1754,27985223762),(1755,153934379532295),(1756,15348082927576656674823),(1757,1396146124611772457),(1758,14094452012776959737950),(1759,991319),(1760,563009333827960900),(1761,11275468849),(1762,51083240913905368058355783),(1763,6936846556150277352343544537473028),(1764,62870046294216368882516103),(1765,19864559652),(1766,2150190460838878828985153447338023),(1767,8560329707621518287023),(1769,202317387915335),(1770,169328347815977),(1771,8818471509373664673942),(1772,59847953106111429574983815),(1773,93098061459255695694430212),(1774,13429788191944442880044),(1775,1783494179029753934),(1776,1139536064882180192),(1777,123709890478204),(1778,1477237308465381417),(1779,104465954168995),(1780,103915728519336),(1781,10773389486384832880644),(1782,8560320698775747829966),(1783,981897982156111924),(1784,837766848812695697),(1785,23891632229),(1786,981897982156128310),(1787,1135026966690889852),(1788,76170886956420413485514912),(1789,7047480489458133123112),(1790,24698003504),(1791,981897982156013608),(1792,1013432526134738996),(1793,7231862348606625349765),(1794,62870636630570120693031052),(1795,1040457421158686884),(1796,1819512527668027438),(1797,1603338098971279396),(1798,103371644106200397292126230),(1799,9445854489602069790888),(1800,1040457421158785193),(1801,53199193144132843315757192),(1802,810742502202318983),(1803,10604380193),(1804,14315123785353289572356),(1805,1031427681043259561),(1806,860288145685758111),(1807,53332152868886),(1808,7342659925882862485639),(1809,1387164214124494893),(1810,76170628652454438862200956),(1811,71335183677961894102442152),(1812,8264965591174996852832),(1813,47832446976019),(1814,6510272567),(1815,6752310067929776644246),(1816,8120623126),(1817,8120885303),(1818,1040457420286312617),(1819,69823915515787193500295318),(1820,8818367923833254756502),(1821,32040039506533477794332678),(1822,139102583685172),(1823,70126220964835477874401430),(1824,195720318345317),(1825,9150409306713055330424),(1826,20871569430),(1827,75264155684703894810968198),(1828,115460385735012015947432086),(1829,1044962122310992038),(1830,125354929791029),(1831,1153058409173934249),(1833,26391030824977),(1834,9445872502353861918882),(1835,8389402711),(1836,1116993323036344440),(1837,71335183677961894102368397),(1838,1117016417613045880),(1839,209460656488470),(1840,32038784961280735921094660),(1841,2809981),(1842,202317387636773),(1843,77379554481079565960872095),(1844,126039962567322495374630980),(1845,123709890871443),(1846,1139530566855147724),(1847,1035947775090065607),(1848,591805464999363113123472277637),(1849,6510133289),(1850,9445872500154570563743),(1851,9445872513899271258321),(1853,25636380751),(1854,194069976580101),(1855,70126147164347284642439316),(1856,37782843000590586591289390),(1857,9335169523762027266236),(1858,77380587498742194661343394),(1859,8523220018653901873302),(1860,70126147164344535259332741),(1861,1121527164602982598),(1863,1396182408629723183),(1864,67103352950414751847989380),(1865,139102583701558),(1866,1044961022799159429),(1867,175930249486384),(1868,8389099561),(1869,963857191810539654),(1871,463926293533605893),(1872,117659019255894),(1873,186923755151401),(1875,1135044010866114776),(1876,8302034751047588896913),(1877,68010268698602297154076817),(1880,68727597703221),(1881,22817767443),(1882,126457864577158)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2696031 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xdc053cca10a1d 0x2b7c0db8ac710ca 0x5414b84f51762 0x1d7a135c00f0a42) (w 0x387409d8179082a 0xb5c22a84630656 0x10443e84415802a 0x28c039839302f2)) (q (w 0x169c39e89dd072e 0x179e4678b008a3f 0x5ac28f87db00e6 0x105417580df0276) (w 0x11fc23a8479062e 0x32ec01b859b0582 0x44287842d06a2 0x14d414b84f5036e))) (q (q (w 0x3c290836d0a6e 0x99400c826b06fe 0x1ae4068850e882b 0x105410e8369085e) (w 0x9ac1c2829709ea 0x3622068c2650032 0x141465082c101b2 0x5414b801901a2)) (q (w 0x661328385001e 0x34618789150b99 0x166c06880c71b11 0xb9c1c383b1180a) (w 0xa5c27a82e314f6 0x6400780150a42 0xc2419785cc81a3 0xd2c0db80db0582)))) (q (q (q (w 0x16c1c383b1002a 0xad419780a684cb 0x1cfc3308b22814f 0x9ae6df85a70f9e) (w 0x9aa184c5350f29 0xc246df87cf04fa 0x29c160426b8a6e 0xda4135818d014f)) (q (w 0x99400680f1018e 0xe9c1d88c050b36 0xa5c27a805b070e 0x9960688019001e) (w 0xe9c1b480d9014d 0x29e0068013070e 0x20ac3bc81750165 0x39cc42d82410496))) (q (q (w 0x14d43ed87950da6 0x3c290836d0a6e 0x45c25a8d0c882b 0x90412580b688eb) (w 0x1e244f28e1d0802 0x216c39e876d13ba 0x10546df87cf0b3e 0x14413282eb06da)) (q (w 0x29c06d834b00ae 0x14dc290801901a2 0x3c00a84f5052e 0x1f3c1c1881e8497) (w 0x105403185cc882b 0xeac219859b061e 0x92c287835106d2 0x994175836d01b6))))) (q (q (q (q (w 0x148400c80d1014e 0xa5c00785350a6e 0x36fc3c440a789ea 0xb041958e1d0f2a) (w 0x6400a8535014e 0x3c290826505d6 0x387413540a7852e 0xbac053818d0366)) (q (w 0x54290829704ca 0x1e0200cc019001e 0xcb416040a784fa 0x79471c40d18366) (w 0x5414b822d1766 0xec42b9424b8032 0x27443e742658b9a 0x10560d9856684d7))) (q (q (w 0x2b0223cc0db01d5 0x375c299450581fa 0xc94195824a8a3f 0x2c02195c2c1064b) (w 0x3ec3c04567862e 0x18cc23685fc8c37 0x15e419f82390f42 0x329c02284050816)) (q (w 0x1cc0848a4b1646 0x1984320869b04fa 0x225439a88bf0e7e 0x169c39d87230e66) (w 0x1abc61e87dc8d5f 0x1abe007853709f2 0x169c39f8641164d 0x11e606c84788d73)))) (q (q (q (w 0x35c0d985911869 0xa5c19281130582 0x3c3578309002a 0x7a436987948613) (w 0x14d40db81b301d6 0xc241958325801e 0x2cf2184c6af052e 0x20ac04285ff0292)) (q (w 0x179c0b6816f0ef2 0x180c3ca80fb1c86 0xc5c2998a290ade 0x13d44be82c105b2) (w 0x1cc00c8015052e 0x14d435785370fb6 0x52618480df001e 0xc240a481b71cb1))) (q (q (w 0x52600785350d5e 0x2d42a88cbb0a1d 0x5e402680530af2 0x10440c6882b08f2) (w 0x329c59187790802 0x1974356872300e2 0x13d406f81090c7a 0x14e3ed807304fa)) (q (w 0xf42bc87a1067d 0x1a64653840508f2 0x18f431f88bf0e46 0xd32038c27d0c72) (w 0x2241d380b906d2 0x14cc369857317da 0x36c23c81e90126 0x5ac3bc87951d0e)))))) (q (q (q (q (q (w 0x14c038810d123e 0x1f6c42480730292 0x14d414b84f50d5e 0x14e00c800f0a6e) (w 0x15cc2b283a71921 0x1e5441586d3093a 0x99c197816b02de 0x7a4299829705d6)) (q (w 0x2c2406d8479064a 0x6427a8bc10f2a 0x18c40f85370fb6 0x1c6007853500a6) (w 0xb042cd842f0649 0x34412583270b92 0x207c14b84f500e2 0x3c29a805300c6))) (q (q (w 0x14d4031881f173a 0xb02038c053001e 0x3ac0db832f08f2 0x14c14b80fd01a3) (w 0xc2603187ce8293 0x14dc0a483258d72 0x5260388053001e 0x14dc0a480f50649)) (q (w 0x5260388053001e 0x3a1c24e85f70a65 0x1e2440a84010382 0x5ac0b78a4b194e) (w 0x11840318bc104fa 0x1c8c39f8661052e 0xc9618485a70e76 0x6c19683d10829)))) (q (q (q (w 0x172426884b70496 0x29ac2cd845b08c6 0x5241928185085e 0x14d429b801900e2) (w 0x13d414b8053001e 0x3ac0f4851e8497 0x5241928185062a 0x14d429b801900e2)) (q (w 0x13d414b8053001e 0x170c45d43278496 0x17ca1a6c5f90657 0xd3220ac5ef09b2) (w 0xb1421e80ab0b9e 0x116c21184c507be 0x1ccc44a8735117e 0xc9419384b70b4e))) (q (q (w 0x13d429a80530292 0x1c400785370032 0x147e03989d0869b 0x2af429981e901a1) (w 0xc94193834d08c6 0x14dc00c80710292 0xa5c029800f0a6a 0x1f42007c24b09ea)) (q (w 0x274c3f74019994e 0x1c6031881e80a7 0x3461ed83d51839 0x52648182250b99) (w 0x3aa125c5850d1d 0xb0c0db82bd0536 0x182c2148220864b 0xc9e032806b0c8e))))) (q (q (q (q (w 0x35c43ef8da10f05 0x1f9c0c6872c869b 0x1c8c3f484f50af2 0x1cfc3308b230e76) (w 0xd444fd87e704fa 0x169c39e89dd072e 0x37f428843d580e6 0xd441ea85130a7e)) (q (w 0x16744fd83970fce 0x1cf44ee807303de 0x2c8c0c6873b0e46 0x9f42d3873f0cc2) (w 0x198c213843887ab 0x38041a643db8d3e 0x10141c583db06fa 0x34cc2be87e50816))) (q (q (w 0x7041ea836d0092 0x198445f87231496 0x169c39f87350e76 0x36fc3f5827d05f2) (w 0x1cc2ce81ef00a6 0x2b5420588aa869b 0x179e6548d1687ab 0xc8419f82350ba9)) (q (w 0x17de48384388bab 0x2fea2ffc11502c9 0x10b41d4465d82ee 0x1a3e24f8e848753) (w 0x2a022b0c5430ac1 0x5cc4ce469f86fe 0x1ae627a8cdc8d5f 0x394a2edc3590bb5)))) (q (q (q (w 0x90c0a146c384f6 0xc1a121ccc1060e 0x3aa369c7991a7e 0x45c089872d8022) (w 0x38440d6880a8f43 0x18c40b47ad89ea 0x2ee44e7810c9017 0x1ac5798c50919f)) (q (w 0x12140b786b7021a 0x1c5c30c49078912 0x1866086806b00ca 0x1c5e0b780e91821) (w 0x245624e832f0285 0x267623c89110581 0xb224e8c4a317c1 0x226c41242fd85fa))) (q (q (w 0x27ee1798ca493a7 0xd7a034c0690211 0xa5414985850baa 0x29ae20d86e29433) (w 0x2064540c9810f1d 0x10645354b8380c6 0x2e7625c878e94d7 0x12745c18a6b09ca)) (q (w 0x2e0e031881902f2 0x9e45c785610aed 0x101456a835904e6 0x11b44554bb38a9e) (w 0x1c8c2fe8bb317b7 0x1cec45f889513ba 0x169c39a87330e7a 0xeec2e784c51072))))))) (q (q (q (q (q (q (w 0x20645c1845d107a 0x99c2b84bb380c6 0x3e41c0816707fe 0x11e404289148ae3) (w 0x2fee0bc8b0901d6 0x50c06f8c6902cd 0x2d4030802b0212 0x3432602c085175e)) (q (w 0x1b9c0798c358226 0x1e3c04c8571180a 0x12dc2d2873f0c82 0x1edc5358bb30dc6) (w 0x117441e8179093a 0x2a0403188191706 0x13923dbc0631032 0x1e3a535c419096e))) (q (q (w 0x18c40c4a8182ea 0x2a045ce84e69707 0x2e0c22e8601093a 0xe9c6478cb09503) (w 0x20143b94b9d8b22 0x1ede540883d0f6e 0x28661648a190599 0x592540c31f0e5d)) (q (w 0x2714089813918d2 0x5bc42689c89767 0x87c1128286909b 0x320e25c8796980b) (w 0x1e5a435c86b0211 0x3ec3cb4c91919a 0x332e42282149963 0x1f72648c0df1921)))) (q (q (q (w 0x1b5a66ec8211996 0x1d64443443f887e 0x1b5e389870f1426 0x11741b68cb108ad) (w 0x10140328a889a7f 0xd7451783970aaa 0x22fc43389dd1c82 0xd7644f870b0e22)) (q (w 0x2b440e08cb11259 0x108c11086c1124e 0x2bbc1ae88031a7e 0x21142dc853b106e) (w 0x337422e8ca5107e 0x11bc2204cb18fba 0x31cc2fc85fd1c82 0x1b1c49388950e06))) (q (q (w 0x13c428d82210d82 0x115c6be875c8a37 0x162c2c184230bf2 0xdc4658851b8a36) (w 0x2114577835d06da 0x20fc2dc853b106e 0x1f7466e845d194a 0xdb41b8851a98e7)) (q (w 0x13e44228aef06ba 0x17f419e86b286bb 0x1c8c3ae886d086e 0x1a0c5098905117e) (w 0xb2443b8afd0cfe 0x10e228dc28d0dae 0x28ac33886c11a56 0x115422c842306da))))) (q (q (q (q (w 0x146c06f80e101ca 0xd763f8828d06ba 0x37dc29383d90179 0xdfc27281810ae6) (w 0x115422c8d170b2a 0x15a403b81771952 0x2bbc21d41818f8e 0x4fc01b84831c0e)) (q (w 0x2140c683170272 0x22fc476886d029a 0x37c164867f120a 0x14e42b480770302) (w 0x1e5c0bb835d107e 0x117414684c50f8e 0x200c17987f11906 0x6063ee8c7305e2))) (q (q (w 0x1bc0b68281172d 0x6060c0877b06bb 0x20821ecc16d1095 0x6063ee81811996) (w 0x128c66b86370f89 0x18d4596451b8302 0x24c0f389948a4f 0x1dec5ec8c0314ba)) (q (w 0x310c0b5816d06da 0xb1431f89a50216 0x18d629a84f501d2 0x18d4342875b110d) (w 0x20da31ac79701d2 0x109441f86351152 0x6040f7889b00e6 0x16545d4451b8a36)))) (q (q (q (w 0x21841af463598fe 0x2f1a425c27d16fa 0x12e40c584e50846 0x1cc085816b0f2e) (w 0xdf24d2c45d0302 0x269407283db87b6 0x1004205840506da 0x2bbc5968a8f13f2)) (q (w 0x246c31f8845106e 0x146c41089dd0302 0x2be40db82f4934b 0x7f25e3caa30ad2) (w 0x2f1c41f8c438392 0x10141a88d4b0b86 0x11641b689e5072e 0x39407087970972))) (q (q (w 0x7bc3e3884501be 0x60422e8073058a 0x269428d882113ba 0x292c33e82cc98e7) (w 0x2f1c5888a5c8cfb 0x19f40e081c9107e 0x269463987970972 0x7bc3e389dd04fa)) (q (w 0x208422e8073058a 0x2fa24d2c1810a36 0xbf40008c9108f2 0x7c30b835f1c12) (w 0xc5c25c85690016 0x70c0c682370f2e 0x292c591833f038e 0x11743e3884504fa)))))) (q (q (q (q (q (w 0x1a14589865f0d32 0x60428d8821134a 0xb1c0bf8796978f 0x2f1c41f81c9059a) (w 0x11744d286850e22 0x5fe0c0851b1042 0x37c17381c10a3d 0x1b2c32086610212)) (q (w 0x60403988371b5e 0xa5c177845d1042 0x146e0bf88030002 0x214c3cb8a1d1c39) (w 0x20fc65987c701be 0x4177851b001e 0x604039817f1006 0x146e22e8821084a))) (q (q (w 0x379228fc42519ed 0x38ea115c4250456 0x39c07183b7095a 0x20fc115c22b0a3e) (w 0x20840c088450a3f 0x26e46fb471188ba 0x16c29684751992 0x362c6ac81e900ae)) (q (w 0x14d40bf880310be 0x269622e871109ea 0x2644bb8d7306d1 0x1e5c4d283a70832) (w 0x13d429a816d0ef6 0x34a24d2c16b0e22 0xc4c0ba8c4b08fe 0xd40a082430122)))) (q (q (q (w 0xabc0dc828b062e 0x6346608247055a 0xd442418af9183a 0x241445f84391126) (w 0x13d44d2810d0c72 0x60403981ef0e22 0xa9422e8821084a 0x2bbc50142438a36)) (q (w 0x109428d8243106e 0x90e0c0845d1042 0x2ed4365858912ad 0x19ca23fc1951d46) (w 0x1964339c8bf10ce 0x13440947119646 0x28a423c8ac9154a 0x346c3bd81790262))) (q (q (w 0x6345068a1f062e 0xa5c17787c70e22 0x5fc401847f0002 0x16e429e818104fa) (w 0x7bc23f800105de 0x90c0c0817f1006 0x7a435c49a5906e 0x2f72501c5351c7e)) (q (w 0x2a962cc8aa314f6 0x341c1c08e251b91 0x2646b94bb58972 0x32642d68df712ee) (w 0x2ed435f8d171532 0x6242ca8089154a 0x233465484591a72 0x1dec3cb80fb0972))))) (q (q (q (q (w 0x7bc3e3816b02da 0x200c12189a50302 0x9f40398b9702fe 0x2f040c046bf8302) (w 0x35644dc888a8f8f 0x297432e8dcf0136 0x2a8c16882cf0d72 0x165c115883f0a6a)) (q (w 0x1afc4108181108a 0x26943e3816d0ef6 0x8ae0bf88030486 0x1974167c38710bd) (w 0x38fc50186b905aa 0x147c29a84f51546 0x1afc4108181108a 0x26943e3816d0ef6))) (q (q (w 0x8ac0bf88030486 0x1acc42c417f8f2e 0x22fc43787231126 0x7d431c86370c7a) (w 0x1afc410817f01be 0x5fe262818104fa 0x328a0c0c9091195 0x11cc250422b822e)) (q (w 0x1ec2121c13f02c2 0xb5631b86410dea 0x187a250c4a91709 0x1ba445f886f15d6) (w 0x128621284a10dd6 0x147e0bf8dbf1091 0x20b416a84a10219 0x38b441642d58a3e)))) (q (q (q (w 0x16c26044a18a3e 0xfd404d8267070e 0x2c438409b9206 0x13d442f8bd9074e) (w 0x147c254882c8983 0x147c416816f110a 0xb542428d4a8c3f 0x18e445f84391126)) (q (w 0x1cc08680e301ce 0x1094422861f02de 0x38e3ee851f105a 0x142c65d81a9060d) (w 0x39e27a86d3183a 0x352a071cccb01c5 0x10ec21b84270852 0xc1e14b82e685ab))) (q (q (w 0x1a2a28fc8e91cc1 0x2114119861f971e 0x211460480e50a3e 0x3a3c58986411a9e) (w 0x1cfc34d83451426 0x169c399889502de 0x101c50b8cf48d7f 0x195433186a106fa)) (q (w 0x2dcc0e9864f0ca6 0x277434582ff19da 0x2bdc43789410e7a 0x147c1198733112a) (w 0xd147478c0901ca 0x19045098b130d36 0x5bc6a785a70e7e 0x12342e9437d8a26)))))))) (q (q (q (q (q (q (q (w 0xc6c5b988f5071a 0x21e41be838d8b7a 0x2bdc5098e8f0e6a 0xd141198733112a) (w 0x5bc2d3873f0d36 0x21e41c6437d9a9e 0x1cfc5098e8f0e6a 0x169c399889515ee)) (q (w 0x33643b9438d8466 0xeec37182810702 0x7c32786e70cc6 0x2dcc0e08d1d03a6) (w 0x1a2c4c082ff19da 0x1f54584838d0d7e 0x250440c878f0fd2 0x1ccc44a8af710de))) (q (q (w 0x39428f80df0466 0x1a6c1a28e8f1812 0x1cfc3208a131626 0xdf40b78d4f0b4e) (w 0x8841e3897285ff 0x15e21bec3590876 0xe362a9827d0e3e 0x13e42a5890d1041)) (q (w 0x117c23f87e308c2 0xdb46ec440783de 0x1e240e080df0eda 0xb242d489f9145a) (w 0x190435686dd058e 0x1b1c06d80d91426 0x6341108a330d96 0x140c40c85890b0e)))) (q (q (q (w 0x28ec1ac8e4109fa 0x1f8c19785f50aa2 0x109c332448d88fe 0x10ec11083e1077e) (w 0x246c281cb2d13f2 0x1274246870513ba 0x101c2d882ef0fea 0xd6440d88210c02)) (q (w 0x117c23f87e3098a 0x2e52203c54b08c2 0x1b7a0bec76102fa 0x2774281448d884e) (w 0x167c39a873d117e 0x11d40be8601103e 0xcbc20b84790126 0x37c3b68789093a))) (q (q (w 0x43408485a902d6 0xd640f7881b080e 0x1f8c5e9881500e6 0x208432084f908fe) (w 0x1034332417d8a96 0x2cb44fc842707c2 0x18f445f86ad0442 0xd640868a050c72)) (q (w 0x206c0b684c500e6 0xf841df8972880f 0x27e4110843b032e 0x1ac43658711165a) (w 0x11e401e817d04fa 0x101c3b68179082e 0x7bc40d847f0fc6 0x2054410835909f2))))) (q (q (q (q (w 0x29a20bec54b17a6 0x1fba1dfcdef0712 0x10360008407869a 0xe36206838d1ade) (w 0x1462206c16f1675 0x123c4944503838a 0xee46e6451f8aba 0x195c36084ad03ee)) (q (w 0xedc18d83210e8a 0x1fa43f989af1456 0x413e83e70fd6 0x29745888af887cf) (w 0x7dc59181c1031a 0x1576039896b0cb6 0x16f41f385a9951a 0xe343f3827d0002))) (q (q (w 0xdb442f43e780e6 0x1fac1f382088b63 0x396c0bc8e048413 0x1d9c200850b1c4e) (w 0x15e464f857d0aa2 0x1f241c687e704fa 0xf9e53c86da871b 0x8243f18e010765)) (q (w 0x13d4390838c8767 0x9f41d985350aba 0x108c62a438d8f92 0x4e42e981830e96) (w 0xd942a88ca10906 0x142c07383511976 0x15a40d7821715f2 0x14ec67585cf02ea)))) (q (q (q (w 0x9a073c4f508ba 0x273c0d1835b0106 0x2bf432486110c5a 0x199c3358b130772) (w 0x284c45f88790e1a 0x1d5c0b681cd039e 0xc6c190875d0eaa 0x26bc46b88df03fa)) (q (w 0x1e0c25c80e70fd2 0x42de87eb0f3e 0x14ec67587df09f2 0x8243f1845d071a) (w 0x10641d483be804f 0x1392041c9430836 0x1c3457e8083165e 0x235c3aa8757117e))) (q (q (w 0x1e7c25c80e70fd2 0x11741c680010b7a 0x1d9c0bc82090fc6 0x9e3c180270502) (w 0x16f44bc89ef1369 0x2c7435440838fce 0x250c534836d145e 0x12e40bb84e50802)) (q (w 0x20c24187830fce 0x9c3f387e10ece 0x8243f1800108ba 0x1bd43208c50804f) (w 0x122c0004083938e 0x1d6a073c0270fca 0x9c3f2885716ba 0x27b20c1c0e70002)))))) (q (q (q (q (q (w 0x1164211836d1776 0x181c63a41a388aa 0x244069859a8413 0x329c2ae87208123) (w 0xe921c6c27d0822 0xeb400043b38c32 0xeb601387e501ce 0x1bc45898b33119d)) (q (w 0x1d743ad8a130c82 0x5bc3f587df0bf2 0x9c3f280010b7a 0x393c1c687c8877f) (w 0xeb43f383bf0c0e 0x9c3f285cf0306 0x9cc57f41838002 0x39f40418af30cce))) (q (q (w 0x170437a869b0f82 0x5bc4e386eb10f2 0xeb61d687e68107 0x2c3216ec53b05b9) (w 0x173c2de82dd077e 0xeb401387e502de 0x25ba16ec00101ce 0xb743e480730822)) (q (w 0x39c01387e502de 0xeb645f82d485bb 0xddc208840d0dd6 0x9c3f280e706e2) (w 0x1fa416e87eb0002 0x36fc3f740018306 0x3a2437b40278002 0x2cac71b825d053e)))) (q (q (q (w 0x13d46928e350a6e 0x882073c0fb03be 0x1cd40c1c8bf0842 0x1fbc2d28733112a) (w 0x1e0c07387e70002 0x1f22013c0270fc6 0x9e0008027080e 0x39e2e184670bf5)) (q (w 0xd1c2bf82371541 0x20ca16ec2790aae 0x88403583270b0e 0x19dc35743bf821a) (w 0x269c51787670fce 0x115422c859106da 0x118c47984830946 0x13140b78411180e))) (q (q (w 0x1cf437889dd0f3e 0x3ec2d1873b0e46 0x1e0c00087ef00a6 0x10361b68a2a880f) (w 0x35d41428b2901b9 0x10b458f89430d5e 0x10344d88599085e 0x127464f876702ee)) (q (w 0x1f2420387e51c02 0x1ccc3cf87f1069a 0x1fa42d1873b0e46 0x1fbc013805301f6) (w 0x1fba013c7830002 0x9c029c001187a 0x17e42c18932804f 0x104457b84f91a06))))) (q (q (q (q (w 0x103611d833e880f 0xb1c164804505a9 0x284c3f584370b16 0x132439a88bf0e7e) (w 0x1f942d1873d0de2 0x43f780270fbe 0x22fc73d84068993 0x1c8c39988950e6a)) (q (w 0x1324245859f0e76 0x101e3f280010fde 0x2e6c73d85131721 0x10c01387df0fd6) (w 0x1f9c4fe8a2f13c6 0x27743918411080e 0x1cec4338927112a 0x167c39a87330e7a))) (q (q (w 0x10f42648489090a 0x101e3f280010fde 0x1fc400089910fdd 0x1f9420387e31c7a) (w 0x132642e85f8880f 0x6722bfc0e516d9 0x38c43ef419d864e 0xc9e00087ef004e)) (q (w 0x2f3c2f0853713f9 0xd343e48735117e 0x101c19380df1c02 0x22542fc824b0382) (w 0x1f7c71e85a50e66 0x43f787f1004e 0x9c63687e8804f 0x17e42fe85810b86)))) (q (q (q (w 0x101c26287eb0842 0x22544938735117e 0x43f785a50e66 0x47464b402780a6) (w 0x6bc2b186f71bde 0x13d429b850d0a12 0xdfc203835113fa 0xd343e48027070a)) (q (w 0x14c3f88e3d0f06 0x22fc2f080010fde 0x169439988950e6a 0x1cca029c0010fde) (w 0x1fa42d3811d9456 0x1fbc013836d00a6 0x12645ca40018002 0x3845fb40278926))) (q (q (w 0x1714149830080a7 0xc062d188348497 0xc9e25a84bb16f5 0xd3625f84bd16f5) (w 0x314c254888d17a9 0x2bc1ff440782de 0x106437d80ba815f 0x2be02880ae8843)) (q (w 0x20dc24584250e2d 0x1a1c18044a980c6 0x1bb44918c1101be 0x5bc4278bc50002) (w 0x1ecc25487f91c3a 0x122c21284a30112 0xd3440b8063106e 0xc0604583271046))))))) (q (q (q (q (q (q (w 0x24fc15081371551 0x2dec11686bd0b96 0x1ecc04c80970126 0xc04042808b0112) (w 0x108470f8822826f 0x3e402687f9102e 0x37c5bd86bd01ee 0x59c08b8113045a)) (q (w 0x1ecc09b81650bfe 0x214045808902e6 0x38b440b41378602 0x106402f882301f2) (w 0x96405780bb07d6 0x1fe41168d0504be 0x1d6a057c7b31c3a 0x10862de85f910f6))) (q (q (w 0x12a640b8063106e 0x8944ca80df01f2 0x2be3d98e1d015e 0x15cc73185331c19) (w 0x89418784810b2a 0x20dc21281170602 0x38b4411849500c6 0x22409b8e1d0ff2)) (q (w 0x17160458b7b0f66 0x1d3414985d507cd 0x391443d82c90d32 0x12bc2e2822d049e) (w 0x18c41b85bd0e92 0x3e402d8059102e 0x119408b816101be 0x5cc41880af16f6)))) (q (q (q (w 0x38743fc83010116 0x1663d98089026e 0x58406f80f30951 0x5cc02c86bd0226) (w 0x120202cc301010a 0xc3c18580d70266 0x2dec11686bd0862 0x26404b809302a6)) (q (w 0xc0409b805902b2 0x1ecc044808b010a 0x208c427883680b3 0x4fc1158497015f) (w 0x1ecc1168303061e 0x57404b805902e6 0x125c73580ae81af 0x23d2099c0d90002))) (q (q (w 0x371c42c413784e6 0x233440b8137095e 0xcfc01285a3106a 0x1a6c49a892312c6) (w 0x17e43ae87550eae 0x20c468a82ab0b16 0x184c247884f1046 0x16ec18b8cdb055e)) (q (w 0x24c46b0813f106e 0x119406b822f0266 0x44c02c817316f6 0x4066815d0132) (w 0xdac1ee40cd81b2 0x4fc181822d0492 0x206bce6b0836 0xca457a4133909e))))) (q (q (q (q (w 0x35c4118133106e 0x5cc3d980d9019a 0x25c04c811300b2 0x22545038816819b) (w 0x25444488745160e 0x120c73588371046 0x4e409d83170652 0x1ecc04c8097019a)) (q (w 0x336089805902e6 0x2e41e583ed16f5 0x4e409d8c6908e6 0x202c12140d78f66) (w 0x58402c8327069a 0x4cc41b415382e6 0x54c24d849f1046 0x1640b080d7026a))) (q (q (w 0x5bc5e6415382e6 0x208c20d832682bb 0x2e4030840102ba 0x54c09f8c690166) (w 0x58425180d701b2 0x1640b987b3019a 0x106473540cd8226 0x5bc4df89c881af)) (q (w 0x35c203882282a7 0x4ec40b83170172 0x3cc0678bb30ff2 0x5640ad80f1018e) (w 0x5cc3d980cd01be 0x101a066c11300b2 0x12ec0b240d7862e 0x35c4118e6b0132)))) (q (q (q (w 0x3cc3fc813b102e 0x5cc06f80f1018e 0x35e066811300b2 0x264735884f1045) (w 0xca441b8a290002 0x5cc089815f012e 0x252421c41598f66 0x276c3a286c117fe)) (q (w 0x205c20d84250b7a 0x213c41184b9064e 0xca4000883702b2 0x57c25180971452) (w 0x5cc3d980d702c6 0x35e066811300b2 0x2dec735849f015d 0x57c23980010132))) (q (q (w 0x33c09f889902c6 0x5cc08980cd01ae 0x225443140af80b2 0x341c22e8b48819b) (w 0x226c41740d78586 0x20d450f87f90d02 0x406b88171b7e 0x49c08a83110c26)) (q (w 0x5841ff87d318d2 0x134028807502ce 0x2d419384830f66 0x2dec04c84190172) (w 0x35e0ba84950936 0xac50f81030a01 0x2e45d986bd005a 0x106405a87b3064e)))))) (q (q (q (q (q (w 0x126c5bd809902ea 0x56621e8059092a 0x20d40ac86130001 0x127441b84831b7e) (w 0x1a7c444882e82b3 0x26742d685970b32 0x1fe417b845d1532 0x197409580fb155a)) (q (w 0x1f4c24e883702ca 0x2e45d986bd00ee 0x106405a87b3064e 0x126c5bd809902ea) (w 0x26720adc059092a 0x53c5a488cd0b32 0x56c6348139155a 0x56440b86130002))) (q (q (w 0x1af4015802d00ee 0x2d424e88370906 0x16420c80b91766 0xc9c24a8b7b0132) (w 0x35c3d981750936 0x35e24e883700b2 0x20820acc2950f79 0x122c21b415b81c6)) (q (w 0x90e5bc867a82bb 0x8aa14ac1c9000d 0x2d3412a422b896a 0x384a129c253039a) (w 0x57a12ac1ed1862 0x3aa0b1c16307f6 0xc3e07e830181ea 0xc9e027804d05d1)))) (q (q (q (w 0x1e221a6cdbf1031 0x18c40a43cb80c6 0xfee6df881687cf 0x391a203c0131b15) (w 0xd40fd80dd0026 0x10c629a84f5042e 0x86c00986891011 0x13d401a81b901ba)) (q (w 0x13d421882170a6a 0x13d421e8cdf0a6a 0xadc09944318a6a 0x1fd422e82170fee) (w 0x10c629a84f50862 0x2f426e82170da5 0x1a6c4b4876902ee 0x2ffc3c282010e9e))) (q (q (w 0x31d430385bd0d72 0x9042a887990436 0x200c18f81a90a16 0x429a84f50a3a) (w 0xaba100caa305e6 0x2af2239cbff116e 0x34c0c28df5028a 0xdc01981410286)) (q (w 0x352460d8369001a 0x3a4c2f585e90fee 0x142c1e9856d0c02 0x31d429a84f515f2) (w 0x51655182f30402 0xab44988caf0cf1 0x37d42cd828b01a6 0x42b185df0bd2))))) (q (q (q (q (w 0x38245db8bcc8403 0x2dc3b48d1b00de 0x14241b48cbb0776 0x37b421784110402) (w 0x1fdc6a4816f01d6 0x31d43fe86011d26 0x6bc0c682f30002 0x93c1fa8203040e)) (q (w 0x14b452e890304d2 0x14d4551814503f6 0x35e4157406f89ea 0x6340378803063e) (w 0x2a8c1798001028a 0x200c42787f680df 0x15cc1fe898a828b 0x2a8a101c21b17da))) (q (q (w 0x50a254c06f05ea 0x2be415b851d856a 0x1e642b683d707a6 0x5d465d81428b8b) (w 0x172c24d83688b97 0x142c01c82b7056a 0x2a8c29a84f50a12 0x15cc6bf8680856f)) (q (w 0x171410d88090d72 0x14d427a8175056e 0x12a43c28aa300de 0x202215bcc750c0e) (w 0x171610d84a98ae6 0xe343fb45cb8ada 0x1bc3e582b70c02 0xe343e5406f98ea)))) (q (q (q (w 0x174e1518184856f 0x29244818df5044a 0x317c006800b17b2 0x333a2ffce9309ea) (w 0x158c316c5730436 0x17fe27a85ff074e 0x306c3d1856f1ca9 0x2972327c53509ea)) (q (w 0x34c0f989310896 0x37d40c2842d060a 0x13d42f885ed0ac6 0x1da2329cc3b00de) (w 0x17d405b83171a36 0x3444c28563040e 0x15cc6648df504d2 0x193c6f686530b8e))) (q (q (w 0x30ac27a8c1b098a 0x81e74985351c1e 0x125c24f83df1be9 0xd4c32088bf0046) (w 0x271c46886f50dd6 0x1ff420882070906 0x2824468420782de 0x2bc2327c4830bd2)) (q (w 0x10bc2cd82010542 0x177c0c681af0dca 0x5bc3d18c1d15f2 0x17fc6a48c3b0822) (w 0x1bc2628c1b040e 0x806749853509ea 0x83c0f981150f09 0xda46bb8141005e))))))))) (q (q (q (q (q (q (q (q (w 0x30ec2b185eb0a0e 0x5cc3c245079976 0x9a403c8ded0172 0x2e940ed856f04ba) (w 0x193c1008cbb0a0e 0x17fc2088c3b1a92 0x13143d182070b5e 0x5bc29a84f51836)) (q (w 0xada03cc06f1d26 0x80603c84f511b2 0x1e4100891d056d 0x117474940798a6a) (w 0x1e603780790fee 0xda428581b7199d 0xe1c1d389770ada 0x14b4295821b03ce))) (q (q (w 0x14720f3c4f51012 0x142428581791976 0x15e464f85510ed2 0x13d413e855d0e42) (w 0x10c429a87f70f96 0x1e4401806f1856 0x22fc6dc81d48403 0xd440c684390d96)) (q (w 0x75621285090a16 0x806615820105e9 0xbc55b80bd0ed1 0xda435683510482) (w 0xf5c36389770ada 0x40ea88930f32 0x75624180730ffa 0x126c2848acb0a15)))) (q (q (q (w 0x157439085790aa2 0x136c26b81d504fa 0x1fd427a85130402 0x1bc3fb845d0f96) (w 0x59a0eac53500f2 0x302c6c5826900b6 0x13041fa89030f0a 0x79c0ea84d109c2)) (q (w 0x1fdc22e80790a6a 0x11743fa821500de 0x75603787fd0fee 0x14d4099c91d0265) (w 0x8060ea80791006 0x200a103c5350f59 0x81c00081d5109e 0x14d427a85af0d56))) (q (q (w 0x1be03780790402 0x10ea03cc8d5068d 0xe340ea420192fe 0x822037c06f0f96) (w 0x315c55341d5898a 0x7564fa81d48413 0x21c215bc56d199d 0xa7c71f834791c2)) (q (w 0x754306830f01d6 0x75629a84f51836 0xf5e0b785bd1399 0xf5c218c38d0fb9) (w 0x332413480b71b86 0x37b40688c1b0ae6 0x13d429a84c5074e 0x6bc0168c1d0aa2))))) (q (q (q (q (w 0x40ea836515f2 0x30fc60d43d7801e 0x1072283c53509ea 0x141c05b43ef87de) (w 0x14d427a8c1b07de 0x213c21843ef898a 0x25dc5bb802f196e 0x3429a84f507ae)) (q (w 0x3c00081d50016 0x334c1d0820883ab 0x13d417881df0e62 0x14a41d043d78a6a) (w 0x5bc49283448743 0xa1c218c3ef1b86 0xcc28586ff0aa2 0x117c3068b77005e))) (q (q (w 0x317c00684c51546 0x14d40ea83d7001e 0x2b74218450789ea 0x2be42a88cc1005a) (w 0xe9c62f8507183a 0xe84297885f03ca 0x306c2628aa308be 0xf5c0ea853509ea)) (q (w 0x367c2f843a1801e 0x1c9c3788079062e 0x10440b780798af6 0x2b741f7c3ef1b86) (w 0x2be42a88cc1005a 0xf5c0078c5f183a 0x10c627a853503aa 0x1bfc2a8828707dd)))) (q (q (q (w 0x2ddc01780330a16 0x16bc2c8842f0862 0x2af41fc845b18be 0x217c0f282d9074e) (w 0xf5c0ea8c1b0a5e 0x13d430683a1001e 0x29c03c40338a6a 0x16bc0b789810822)) (q (w 0x29c2bd40798b8e 0x104426686ef0e46 0x32d452784a302de 0x440c282d300f2) (w 0x333c2a8856318be 0xcc1bf89030436 0x75429a84f51836 0xce1d0800f07ae))) (q (q (w 0xf5c019838d0611 0xb6455e403383aa 0xce019806e80f3 0x2ddc14f842f1895) (w 0x29e29a84f50c1a 0x6e41d3800b059d 0x307457c8977048e 0x1d2a0eac53509ea)) (q (w 0x16f413e8bff0aba 0xa1e22e87d1105a 0x5fc18f85bd08e5 0x41438c750c0e) (w 0x3c60e818d0aa2 0x1174512428795f2 0x216c3b742cf8c02 0xb3c6f680b70743)))))) (q (q (q (q (q (w 0x8b46e7877d04d2 0x442e3842d1342 0x330400a84f50ac6 0x307412381b9005a) (w 0xdb429a8af9001e 0x1dba143c28706fe 0xfbe22e87d10d86 0x2dc1f780791545)) (q (w 0x2b7442f8bed07fa 0xa1c297852b03ca 0x330412381b9005a 0x13d460e8af9031a) (w 0xada03cc535001e 0x440c289030436 0xb4c16c8a5d06fe 0x3c29a84f51546))) (q (q (w 0x11743c54247861e 0x2a8c1238a0a850f 0xc3c07d8365050e 0x91e03c853509ea) (w 0xa1e0c28ca90c0d 0xe82169c3650021 0x173430084c30296 0x166c7138ccf043e)) (q (w 0x252c5f0842f07a6 0xb4c075836900f6 0x2a8c16882871976 0x3c306801518ea) (w 0xdb4296824700f2 0x13d429a852b06fe 0x9f403989de8297 0xdb40a5845d0fa2)))) (q (q (q (w 0x13d4296852b0382 0x52e03c83510a6a 0xc7c21386df0031 0x22fc49a84390876) (w 0xc7c24642878d52 0x22fc49a84390876 0x14bc0e08a4b0cb2 0xa1c572839706da)) (q (w 0x9f4039855d0e42 0x14d427a845d0fa2 0x86c4818afa850f 0x13d42858ccf014e) (w 0x1e2a053c00f0a6a 0x240a16cc8c1149e 0x180415b885f0436 0x2af405383d305b2))) (q (q (w 0x91c0a5828718ea 0x10f4055807906a2 0x3c000853509ea 0x21c203cc06f0066) (w 0x29e2cd8433001a 0x15cc13282d10762 0xadc10d821f0d72 0x14d455184f50c02)) (q (w 0x181a0a5cc75001e 0x52a123c81500c6 0x86c1a3414b87a6 0x52c2858ccf0072) (w 0x31d427a82470c02 0x2ffa0a5c00f0a6a 0x142c15585510b0a 0x246c0c686290e9a))))) (q (q (q (q (w 0x109421c85f70d96 0x3c0ea4247863e 0x18c300881484cb 0x87c2e680a6850f) (w 0xe1c1d383b1056e 0x14b429581e905a2 0x2a8c14382650296 0x3c29a84f518ea)) (q (w 0x13640b38882814f 0xb7c16d8c2b09c2 0x10cc2e6859b05a2 0x32ec15b800d043e) (w 0xfdc1f983691aee 0x362c0ea83a70762 0x14b40f4852b001e 0x29c22f84f50a6a))) (q (q (w 0x52e0bf882c814f 0x7520f4c3f51b15 0x86c66782b707a6 0x99629a84f51206) (w 0xe9c4bb8351048d 0x13d4053826510be 0x3c000814b0a6a 0x29e037803300f2)) (q (w 0x1aa41358c93072d 0x1f3c03989350cb2 0x91c1a881d4848f 0x3c00080a7063e) (w 0xcc0a5806f00f2 0x171c2e48b04814f 0x22e400681410286 0xf446bb8369093a)))) (q (q (q (w 0xd4465d8247062e 0x127449582ae8283 0x256432c816b120a 0x634660803503f2) (w 0x1cc0a08af9088a 0xa1c3e7881504fa 0x13d403c80a700c6 0xcc00780010a6a)) (q (w 0xce03783d700de 0x165c3b1844f0411 0x77c17882e305d2 0x27a2037c53919d6) (w 0x1e62418de106b2 0x5ac03c80df18b5 0x32dc01880350272 0x1dc186856b0be6))) (q (q (w 0xa2419d8a590c0e 0xc3c69d826d18d2 0x77c00a818b1b42 0x302c1fc83a715ce) (w 0x32fc06f85950b1e 0x99c48187630b2e 0xbc429c803300de 0xd64212890e80f3)) (q (w 0x8f470e878d0f12 0x31a427782bb031a 0x1d8c2cb8079002a 0xbc403782671206) (w 0x3312053c5390066 0x32dc02680ad019e 0x297c1448a59037e 0x1384037801518d2))))))) (q (q (q (q (q (q (w 0x50629c8ae719d6 0x331c1a7802b0279 0x50407b80f1029e 0x31a41788597197e) (w 0x1364270806f002a 0x29c29c8ae719d6 0x240c3b18ceb08be 0x14e4019806f04ce)) (q (w 0xc0c0ff407980f2 0x31c52c822d037e 0x8440268cc501e2 0x5403c8d3b0416) (w 0x1d8c2cb8cbf03be 0xcc03782671206 0x33a03cc2f10a72 0x6fc65b80b1015a))) (q (q (w 0xa2452c80c71986 0x546348a5f0202 0xa409c40a780de 0x51c6638adf0056) (w 0x31a405380f1029e 0x1bc02d844f002a 0xa629c82f119d6 0x181c28d8a650f19)) (q (w 0xc5c15282f10e02 0x31c52c81bf057a 0x82c1a5818d01e2 0xbc400a80291a76) (w 0x33ac0378ae703be 0x348c43f805b0a72 0xbc40ef80791226 0x1fd2014c5390066)))) (q (q (q (w 0x181c099406f842a 0xa440187f70a72 0x122c212890a80f3 0xcbc42a821c814f) (w 0x11c2056c2f30e02 0x22540c140b1976e 0x122405886910d26 0x5bc1ac841111a2)) (q (w 0x8842148616819f 0x1ac34d88bf08e2 0x25b437a86eb00ca 0x5bc20880cf099a) (w 0x1ff400080cf86b2 0x270a080c0330ff2 0x277438f85f30aa2 0x234438288670906))) (q (q (w 0x13bc55a818d12ba 0xcbc0568d490b1e 0x1fd41ac810105e6 0x1e4208816f00c6) (w 0x1ff429c85130fee 0x1e601480330ff2 0x1ff403c845d00dd 0x108c229406f8052)) (q (w 0x35ac485836d0946 0x10e2080c48b06de 0x1fe44ff899913fe 0x2ffc3a588c90daa) (w 0x180440185bd0aa6 0x329417980010b66 0xa43fc806f00f2 0x13b2014c0330a72))))) (q (q (q (q (w 0x3bc617406f8836 0x18e42418e6880f3 0x2a6a077c10d140a 0x319454e8df50836) (w 0x1da43fa845d02f2 0x27fc5e987f700f2 0x165460141338f96 0xdfc25b8a6708b2)) (q (w 0x18042a588028283 0x1f2c5e987f70266 0x44401987f90052 0xa43e580330ff2) (w 0x1b9407c8ba88223 0xaf40c687528267 0xc843364147943e 0x16f464a8e96829f))) (q (q (w 0x13920c5c27d0307 0x6fe25c80fb0bce 0x1b60b6806d1485 0xcc5d3818b0fa5) (w 0xbbc0a341d58052 0x3dc3c04147852e 0xa5c0a384791582 0x372a0a3c2ef0fa6)) (q (w 0xc5c5f586950cb6 0xa5c50f82bd031a 0x204c6c341ff85de 0x4be09781311452) (w 0x4bc506818d1b95 0x2fac34a865b0c76 0xc5c45e412f802a 0x11e43ce82ef025e)))) (q (q (q (w 0x2b0407b80df009a 0xa5c0a381ff08f2 0xcc0ea800105de 0x356a097c0290222) (w 0x127413e87250cb2 0x51e000860100e6 0x205c22e8e750f19 0x51e0318601028e)) (q (w 0x13b40eac41b1bfd 0x247c3b2817918ca 0xb3c1ac89210c72 0x1f4c184849d08ba) (w 0xcc0008601028e 0x23c4097817f0052 0x180408880290066 0x205a097c12f02fe))) (q (q (w 0x1ea0a3c30908fe 0x3dc56041ff8126 0x28a451e88f901d6 0xa5c177801517ca) (w 0x91e06787d28413 0xcc3c082090002 0x10f405581110052 0xc642a6426597a6)) (q (w 0x5443ee4289851e 0x5bc3e9899f0612 0xa4019826517a6 0x826104878a82a3) (w 0x9963e8847f1045 0xcc08882090002 0xa6014812f02a2 0x174a019c47d0ea9)))))) (q (q (q (q (q (w 0xe9c68c4111801a 0x13d4481857317b2 0x54630085b2825f 0x1c6a104c49d0c55) (w 0x1eb470888d9005e 0xade29a84f5123a 0x14e427a86ab040d 0xb463078bc8840f)) (q (w 0x24ea16cc7a90159 0xb6e64285770b02 0xa862e482a11895 0x284c45f875d0991) (w 0x26d216fc98f0cfe 0x564166430394c6 0x227434841598592 0x7c614681f0868f))) (q (q (w 0x5c00d821d1cd9 0x1b1210ec4990022 0x15bc097434b8b7a 0x4be29a8029058a) (w 0xcfa1b2c9a915f1 0x2df41af436f84a2 0xe860898168870f 0x1e22034c06902b1)) (q (w 0x370c47143d181d2 0x5ac0ba817907a2 0xfbe1c2853087af 0xe1e525831b070d) (w 0x20521f9c0170e59 0x4043ee43f79d42 0x52a080cbd30fa6 0x4043e888230a96)))) (q (q (q (w 0x2daa218c53513f6 0x292c42584458d66 0x196438f87551626 0x11ce13e80730cfe) (w 0x225439386b30bf9 0x11f613e86a713ba 0x2cb2261c4270441 0x22fc261847d0dbe)) (q (w 0x209c3e8882308e6 0x36c2d685e288e7 0x15442b485f50be6 0x5bc65582db0946) (w 0xd642088781065e 0x120c2398bd30fa6 0xa429a89fb002a 0x672218c4310b9e))) (q (q (w 0x219c2ed872305ba 0x39f4510869b117e 0x104437a86eb0dde 0x1f441ac816f1392) (w 0xb760e3867c833b 0x56425180df0345 0x22544308b7d0bfa 0x1b2c3608a130cc2)) (q (w 0x10ec13e807306b2 0x6745e9882706b2 0x208c5e987d282b3 0x6742188158833b) (w 0x44fd80290a6a 0x10c60398cac8347 0x1f4c18480a70941 0x122c42640a78fa2))))) (q (q (q (q (w 0x11f607480630942 0x29c23e88a91045 0x27ec01481a307ee 0x1f12053c5350002) (w 0x28620d1c4251202 0x21ec72286990e9a 0x68c1ad802901d2 0xa425088a91062)) (q (w 0xfca23ec53500c6 0x132624d8e6b092a 0x2f02283c17d102d 0xfca28dc4e702d6) (w 0x13b420d801b8036 0xd1c1a2816b1c2e 0x146c25184b90966 0xd1e28d84b704fa))) (q (q (w 0x116421a80df0861 0x299c1bf84b70846 0xb3c1a38483043a 0x13142a5814b0c02) (w 0x5e4037434786b2 0x2a74632801a80df 0x13921f9c17900de 0x1e3420c817701ae)) (q (w 0x116406f876b0ee2 0x3162276c37f096e 0x1e8409d451b8836 0x3aa402c800b01b6) (w 0x1e3406b84b90ad2 0x1dc45e0801502d6 0xd1e1a384ed0f72 0x3702276c5350a0e)))) (q (q (q (w 0x11f4276451d8aa6 0x17d223ec0a70002 0x13f434c8551169e 0x120c2c3863f0c02) (w 0x10ec21c83bf0296 0x131445f88671ade 0x14d43e98359014e 0xefe00089fb08fa)) (q (w 0x1f4c1ac8c2f0d52 0x44fd853508fa 0x10146e9839289db 0x242a27ec71f0d52) (w 0x102c1d28487084e 0x1aa42a984fd17e2 0x12741f945298d4a 0x14a40a585318c02))) (q (q (w 0x1d941df86390c32 0x1314014851309da 0x1f4c1ac87d7014e 0x44fd853508fa) (w 0x22ac2fd43bf887a 0x123c6b7875509fa 0x154c2de851d090e 0x2c5fd817f09db)) (q (w 0x1e043b284b90ad2 0x5421e83bf02da 0xd643eb80a7098a 0x27ec29a847d0fa6) (w 0x100416d43bf8002 0x154c3a484a309ca 0x1476212890b0906 0x1f4c3f0876502f2)))))))) (q (q (q (q (w 0x12844fd80290a6a 0xd641df87cf0612 0x14d4053847d0fa6 0x29e014800113f6) (w 0x13d40f38e7110e1 0x1f4c1ac851c877f 0x1d947548173077e 0x1d243b584a30f02)) (q (w 0x1f3c25080e9058a 0x20a23ec3090052 0x11f43e880838916 0x1f5c3e783090942) (w 0x29c753447d8052 0x128403183f68943 0x16a21fbc00113f6 0x128613e815b0b7a))) (q (q (w 0x20c40d183531a1d 0xc8418d81c30942 0x9f474c854b0cfa 0x1d2407489fb08fa) (w 0xfdc014815102b6 0x141a0d1c0a70002 0x27ec23e81a30942 0x29c00083f702a2)) (q (w 0xfde60184588347 0xb4e0db82d315f1 0x18f435684110729 0x1dba085c16f0216) (w 0x28c08587d114fa 0x254c0a488088147 0x350414d842f1896 0x5465482d301d6)))) (q (q (w 0x27ec01482c50282 0x2022085c4f518fe 0x312c0a485cd044a 0x3ac438829b0756) (w 0xa416284c109ea 0x142c1d585ca872b 0x11441ca81b705a6 0x13040a08c7f0216)) (w 0xa416284f50c0e 0x85c5b313f6 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1474612),(1,58280626585632),(2,762603102947862041928107343876),(3,66524144902182),(4,3173083187703512612868),(7,127008962437301),(8,119860593524869),(10,163),(11,119860593524871),(12,1657447819449729104),(13,14631420108),(14,657604719426961424),(17,102769025321356900470194208),(19,9335065932723589333078),(20,16711999542),(25,210569697656885),(29,7231938918596048126085),(32,10846928735012546469897),(41,51509735027116656698627264127892119556),(44,1026908135946821732),(49,2072663),(52,93702081674226838412795926),(54,4026867729),(55,9445746396616225038481),(56,139104865665144),(60,557073),(62,11275468937),(63,37178380014216029816602668),(65,68726591070263),(70,1121523314164293729),(71,56631157514281),(72,9224389968030521000091),(77,591805162583431761530969129119),(79,126455716831369),(80,557139212270719285252192338054),(81,67706044653005724860317718),(83,1121524415823806516),(85,7181353014),(86,9335174015813896446086),(87,8412431450776143954020),(88,96717976715815356159402016),(96,155037179535383),(98,1855502838491316229),(102,27716730963),(103,58280895062069),(104,1121523316177870989),(105,100067639189659),(106,6510313489),(107,8412728729034420265060),(113,16912449623),(115,25636347995),(117,9798992004),(118,828761848916811924),(119,77380587354569824060833800),(128,9298185952626340069473),(133,623997043992432376839017259189),(135,1139540462862303411),(136,626465972267852926118792691845),(142,25300885574),(150,7674638250120938897544),(151,626472924329257554420144963752),(153,4685771473528018408750400775684150),(155,32039854985043497118474284),(160,574474001996506921288236187816),(162,1135030263613931573),(163,9335079439671092756533),(164,1135045110847455431),(165,138555176222816),(166,68007944116079295816859781),(167,15089999660526044921902),(168,1139547610493493464),(169,6510313532),(172,554662427526966165094258892852),(173,16913186940),(174,186925366124626),(177,7637807818416556556438),(189,8707908163813707972805),(190,117654522871849),(191,138555177050236),(192,454908646904995876),(193,8389042224),(194,1139534965237276850),(195,66523205255204),(196,67103315912816914985115793),(197,8389042217),(206,125359359328356),(207,10773348927599370633253),(208,10773348923201055662084),(209,1121523315305529396),(216,436899746758787080),(220,810742502202318980),(221,828761849185280148),(222,1026915284316102788),(223,4564086919728838596097461105860741),(232,262460819745340580137078677510),(233,10847144907794660253702),(234,68010121075104611535298600),(243,623993719446428436608652329128),(244,9187555032727920631942),(245,819750800968704134),(246,1035923583082487942),(248,1950091627691679785),(249,1040433780048076967),(250,18790817814),(254,67077121957926),(255,6198822160831351955588),(256,22079569988),(257,1076457079575937169),(259,76171514154727765716672681),(260,9445872500154570506385),(265,76473118411300978417803400),(266,11342266455),(267,1044961022799282325),(268,1580821747216007212),(270,1139534415615705294),(272,22817841234),(273,5192923327529852774867304614977686),(275,68726389776454),(276,1711436586065551420),(277,1126023616599310495),(278,102266259734690),(280,1657520382855127085),(289,56494340011320367202136705047306887172),(291,8412471960629580046376),(293,1878034033922203674),(297,128462463042699176935047215),(298,4665370207171640728446653743300742),(301,62870489056614781230874760),(306,1026943871617859637),(309,10921436354321060249608),(311,175925014896672),(315,1783483730447704105),(323,1157564209166991456),(324,454896001514602537),(330,544992183452082217),(336,9335092958719131476115),(337,837769598330101906),(339,24763662384),(340,1657493991220199469),(347,1121523316177674409),(348,1130507972356915350),(359,1139547610023682263),(360,30830781591473526803578884),(362,1531282153596895238),(364,626472924034037565255924834449),(365,59380406550596),(366,247724370536087559),(367,414368552804851750),(368,51681073471536),(382,1396149423549374486),(383,4464589503479815790632),(384,968374535333134468),(385,196271214993500),(387,828762948898177174),(388,139102583586856),(391,118209782145156),(392,105015844151461),(393,124258908332187),(394,76473007717344430653874309),(402,8449455563656137965702),(403,855785096552194183),(404,139100905914530),(405,102763270013774794544791630),(419,616563963442930848024002732073),(420,887298196832829572),(421,8389435484),(422,126458199482470),(423,124804368744580),(426,262473817026211139640973705260),(430,17),(431,262460819782225059435908317188),(432,14500672110894157807622),(434,75264192600718290529656996),(435,15302492357),(436,13691822212),(437,15302434948),(439,175925887361063),(442,77379554490089513927573649),(445,360325355732647944),(446,102762716534888639605293060),(449,66525151658025),(451,49183971407716159712440243665362034706),(452,126457663250566),(454,1121523316176986153),(462,5192913424614001442187910292619424),(463,114859317102700197466578997),(464,8191210140077483253902),(465,68010194893606652984156305),(466,1837526928123871308),(468,1013430327178879111),(470,1878059324904423430),(471,932334193106534532),(473,84628718488134521171927072),(474,986377388634980484),(475,6912983127),(476,208930027315277),(479,623991906020796511071208128680),(480,37480722248671019294900268),(482,881443836964103230413219414052),(485,16980295838),(488,117658347823127),(490,911155908990462423599514525744),(491,8301998695859337224230),(492,2621457),(493,6896281739360678036236623191506950),(499,139103255052384),(500,1603350193733673028),(503,8781695141207319298183),(504,7637744768020833730696),(505,9445746396616225120401),(507,4706091024657837519533771406622888),(509,125358687854692),(515,9187491977934352736403),(518,175929175703597),(519,202316918300749),(521,6912925713),(522,9335178530961349091516),(523,76472970819332340091977876),(528,8389320726),(533,188022327394323),(536,22884458518),(537,119861130453138),(543,463922994260402198),(544,4021845121114304888878),(546,115465993135334473008111664),(565,6510329888),(566,22817792091),(568,1819630178432098336),(569,68917036616051798399754295),(570,8302021208908934291598),(572,12147925126),(573,1121499673590669476),(575,6778429481),(582,4575269964623270010961),(594,9445872502354197463202),(596,70126220951337323644436648),(608,76170886965429260531450024),(609,22817841243),(612,15101305038),(630,4612163455519669534788),(633,213861857525859),(635,1126026365982359730),(637,1531279405287620645),(638,228705666981956),(640,67102098400679855119319182),(641,1612345298024521769),(642,8523364137141049639047),(643,125358687567913),(653,8302034753247350726801),(655,563017030409273421),(659,59380406550569),(664,9335174021313803772049),(672,210030746722374),(674,69521204589670399349014662),(676,262474118076930293647676858374),(677,8389435433),(679,180326282944580),(686,15533280033379619045417),(687,37783433323425291303231529),(688,37480722248663321169739820),(691,175934544355360),(692,69823657410009289765150852),(694,138554371571884),(696,4665503919204764488503998788255879),(697,16040706222),(703,18790932487),(710,9150598493085333971064),(728,1044962122311254087),(736,208915598639163),(738,70126220951337323644428456),(746,1711543788650840109),(748,1711436585126035516),(749,229254953140260),(750,170980971159590),(752,25638371396),(770,24697774257),(773,213856219611140),(774,8560329705974398378119),(775,216055242866692),(776,218254266122244),(777,8389361717),(778,32989040255024),(779,222652312633348),(780,224868918812704),(781,968374536474124328),(782,1751958533056086060),(783,115456991043142465249198124),(784,22079078408),(785,3022969),(786,828762948898046100),(787,1769972931565568044),(788,3547445),(790,591806673962089733297628676264),(791,1751958535203831884),(792,24093081694),(793,37480722248671019093557292),(794,616564265785066216123553464455),(797,3449113),(799,3514649),(800,3547417),(801,1612459097813606447),(802,3350811),(804,3252517),(806,9445746397711977652305),(807,5213205735924504865742811975778336),(808,3252519),(810,3350823),(813,3449129),(814,8301967182756440096913),(816,3547433),(819,1783483730447679532),(820,1824016129241759820),(821,1819512527466643500),(822,1842030525603495980),(823,218259904036963),(825,27985223716),(826,207264116285476),(829,262474420308376188456381071364),(830,247724370536218646),(832,72241841050081336164081814),(835,1121500773102297238),(836,591805464999363113123472277638),(837,37480611392548597437677612),(839,9445872489157440684194),(845,3547457),(846,15436669071),(847,70126220951342823417462991),(849,3318109),(854,3481929),(855,67102135271651103913197713),(857,13577362137386958168112),(858,3318111),(859,1783483732595425356),(861,756685010740740136),(868,1261038134985228295),(870,463926292795129878),(872,463918595743858696),(875,24092532758),(878,963850593599782998),(879,4575269964623270068305),(881,1035947774888738918),(888,3514721),(889,1008886589873487968),(892,180325276221445),(895,9335097462319832473764),(896,139100570427539),(897,3481957),(899,9445746397714998403232),(900,3800484171886811750438),(902,3449191),(903,3481959),(913,3481969),(917,1860053722890649650),(919,66524480405536),(920,1121522215793647785),(923,68727597662268),(924,2793566),(928,779215654939140231),(929,1117012568181407864),(931,436900847075794976),(932,68725785681975),(936,3137893),(949,180241),(954,68727664902197),(955,20871528516),(963,86871217586308),(969,626473226191728011716364353695),(974,1121500773102297223),(976,927853684095934598),(978,68726255222832),(979,9445872513899271258316),(986,1837528577726980174),(987,139103657795686),(988,335889),(989,56631157514278),(991,66524480446514),(998,8120664096),(1004,24696946785),(1014,25638371420),(1023,32038674289823494663495684),(1026,991249),(1027,522466313918402277334697787524),(1029,139103523487844),(1030,6493974569610130817105),(1031,2941053),(1032,1116972980930379896),(1033,7047444454062500708488),(1038,68727597736033),(1044,3088509),(1053,229254952878133),(1057,1878069772278227021),(1059,13691822227),(1063,8389402677),(1064,101167217877125),(1065,855785096552554646),(1067,25636610142),(1069,573457),(1071,1044962122311254214),(1073,25636356179),(1074,846777897163571333),(1075,3416421),(1076,3023205),(1077,22078996488),(1078,169328817659957),(1081,3383607),(1082,1396146124611698710),(1083,30240126795798),(1084,3416445),(1086,21475631121),(1088,153937466810400),(1089,66498963579883553704525964),(1091,210027525103638),(1095,170427993726998),(1097,22817767511),(1098,3383679),(1099,3137917),(1101,56630687752233),(1102,3383390),(1103,196819494412358),(1104,3137657),(1105,2629753),(1106,544988887534764064),(1107,9445872500154973225119),(1109,32040076422541273759072332),(1110,1139540463332327612),(1111,3137889),(1112,3800466180030438432800),(1113,75566387153120553030008978),(1114,210030746722342),(1116,1139548161390158012),(1117,102763269937208102918701134),(1119,3416405),(1120,1008926177124515936),(1121,463922442357063727),(1122,111233719749015143296041008),(1123,270245117116547080),(1124,3449173),(1125,369332556396904484),(1128,436899746759082016),(1129,1603336999258103813),(1131,3129469),(1133,3137857),(1134,8120565792),(1135,8389001248),(1138,247725470517608480),(1139,66524144902180),(1140,10330721647072387530757),(1141,9335097462319832539309),(1142,169328482099236),(1143,3137905),(1145,66526963810336),(1146,32039854985043497118449708),(1147,7932928714643804070023),(1148,103366442524819),(1149,69219342092158518741434516),(1150,1153060609606779061),(1151,224857241894961),(1153,16040648878),(1154,3416373),(1155,10330654116170405888055),(1160,92370050818182),(1162,9335065910729732423820),(1163,6789226074075533926550),(1164,6308626464),(1165,3514709),(1166,1153058409375244457),(1167,2293777),(1168,126039962567322489535889461),(1169,3449209),(1171,3383655),(1174,950360688727212182),(1175,25636356147),(1176,9335052421375286984858),(1177,186923486953549),(1178,229252738285621),(1179,8191340761509778415758),(1180,6308888624),(1181,3022970),(1182,9334881263145949929620),(1183,1126021967399051411),(1186,20871651350),(1187,391851654515187765),(1190,32988906012704),(1191,6493974569610265034885),(1192,208915598639164),(1194,25637412986),(1195,238047824592932),(1197,616563056637840618469367021703),(1198,195719848542244),(1199,1017933926738911410),(1200,202314233544749),(1202,6308945942),(1203,549490837424848966),(1204,21475328017),(1205,3449161),(1206,3579091732649654616072),(1208,549490835277103142),(1209,3911083585281550499844),(1210,1711498158918287452),(1213,6936818032816711434380),(1214,828762948898160788),(1216,139102919516319),(1217,18790817824),(1218,9335097462319832735908),(1219,1837526928593756238),(1220,21475172384),(1221,7674638263316085088398),(1222,7748474768760792842387),(1223,170427993727014),(1225,1022421581367271574),(1226,67102098387169056237207694),(1227,17249042529),(1229,9298203974172413665476),(1233,1017933926738911415),(1235,111234163051921928396480529),(1237,67707446749699107198189704),(1238,1711436586065633340),(1239,8389099568),(1240,8191322758108935544991),(1241,1139511873076895877),(1242,208915598712924),(1243,22817824836),(1245,3221487638),(1246,8389435489),(1248,68726389776471),(1250,8191075032088595030158),(1251,193520556802080),(1252,23623114844),(1253,563017030878855200),(1255,26642366473),(1256,69823436044547667759497311),(1257,8486511133005321789481),(1258,761188610368110644),(1259,208915598884909),(1260,1711436586065240109),(1262,3514697),(1264,196819494264902),(1265,180326417072136),(1266,180325276237865),(1267,9150593988936689303702),(1268,50582098542614),(1269,22817841244),(1272,9335174021314206433439),(1273,549700692219197857197966221462),(1274,14564376673),(1275,9445872497403911454768),(1276,180324605132841),(1277,1121523315305259177),(1279,125356539945014),(1280,3911173663870832648210),(1282,50582098542600),(1286,846777897297813668),(1287,68726389522470),(1288,1153058409375260853),(1289,3547447),(1290,77380587498728999716487330),(1293,68010194893611054185111712),(1294,1031425482020004013),(1295,1121496924677243028),(1297,810740300292784168),(1299,1603349094557589572),(1300,103915996954786),(1301,27716804678),(1304,8043708269821393158276),(1305,77380587498732848476881044),(1306,21476155452),(1307,2531609),(1308,1603372183831986244),(1310,1121499673590669445),(1311,1531393202660483108),(1312,27985150020),(1314,26391030841376),(1315,66525822763076),(1316,1040454673789214919),(1317,162730942472230),(1318,8389435440),(1319,986407080079646870),(1320,1153058408905760952),(1321,20670013493),(1322,6509895712),(1323,105015240097950),(1325,1044962122512515238),(1326,1121523316177813670),(1327,117658348609669),(1328,187472101801992),(1332,1013430327178879174),(1333,68010194893611054184792209),(1334,9150553435095270719608),(1335,972895731106103367),(1336,2941257),(1337,1031448570488528965),(1338,238048294379570),(1339,8120967209),(1340,37782842991578438326140972),(1341,896317493198864519),(1343,7268809886546642665604),(1344,563016477431955488),(1345,169335864074290),(1346,108210298300759652438523911),(1347,170434436194357),(1348,102762605831893554693193732),(1349,569516195697485668369336287366),(1351,56631627276329),(1352,122112871452864041124741126),(1353,1657384041869451297),(1354,486445391383232548),(1355,196820836605990),(1359,227056064118822),(1361,1121523316177961144),(1365,8389599326),(1366,846777897163235461),(1367,626464157218722869561577955476),(1368,126458199326803),(1369,841831266753511071165618438188),(1370,1022420481855627428),(1372,1022418282630906004),(1373,66525017374773),(1374,1076479072627450006),(1375,24696938593),(1377,14905446644798959558688),(1378,1950115267191676969),(1379,8449437547608159715461),(1380,828762948898250902),(1382,626473526762809314453939830934),(1383,56630687694865),(1384,196819494412326),(1385,77380587552798587014054061),(1386,202316515500080),(1387,67102172214685994126139542),(1388,1333157302144147492),(1389,1153058409173942441),(1390,97318457376933),(1391,60150848751903525773131908),(1392,6494006103054195196039),(1393,1387164214124494853),(1396,2547834),(1398,1130533264211607716),(1399,138553766936645),(1401,218256749289476),(1403,25636380763),(1404,1121523316177797284),(1406,13208868674655000256595),(1407,21475631152),(1408,175925887311904),(1409,9445872501804106473676),(1412,118209647992979),(1413,123323420585954960200040480),(1415,6510305312),(1417,20804198419),(1418,544961945942654984),(1419,3383355),(1420,193520556793888),(1421,68725987008544),(1424,1026918033095172228),(1425,162730942472228),(1426,162738794266665),(1427,18791718953),(1429,1040457422433755271),(1430,180326685605929),(1432,24696946735),(1433,193520556679200),(1434,8120434696),(1435,3137817),(1436,25703579728),(1438,633900261816965561004399517841),(1439,208915598712892),(1440,794672),(1441,8120967216),(1442,9150553421901131186296),(1443,3129451),(1445,9150431836806961201300),(1446,1720545485649223727),(1448,29058474016),(1449,8120508448),(1450,101167352012950),(1451,1139542110049312935),(1452,1396146124343336982),(1453,140754468692149),(1455,1612345298024325127),(1456,13209309965288424726560),(1457,153934379614213),(1458,1612345298024915023),(1459,76473118411324069772697733),(1460,945823066162675414637872201732),(1461,25636356155),(1463,13134536697925876686916),(1464,8120434710),(1466,68726255403068),(1468,186923150925843),(1470,1333121018260430853),(1471,28789964822),(1472,544961945942671368),(1473,139103657705574),(1475,7932955736241568268447),(1476,972895727079120967),(1477,103912238424156),(1478,195720251220036),(1479,3129403),(1481,175930249535520),(1482,981902380337037398),(1484,3221561376),(1486,9261301474976778084557),(1487,186923151482948),(1488,4026794006),(1489,1139547059999326328),(1490,9335115471767049961634),(1491,8389435445),(1493,436900847076114500),(1494,108207052182773765256306726),(1495,7674638256168252850309),(1496,968375087236694163),(1500,1783483733065326668),(1502,3383418),(1503,8523224525002106986646),(1505,123159329734855),(1508,14462706768234515324934),(1509,486445391383396400),(1510,436900846270414856),(1511,70126220933327874010955926),(1512,1135007168165814326),(1513,794665),(1515,626461136084909589234153734276),(1517,102762605809384903076855884),(1519,881490688558545325553915420740),(1521,62870636662092569238446220),(1523,53198639737299335484866695),(1525,21475328041),(1527,4665486585927598045062429685121126),(1528,99143944944950097314693188),(1529,1396172513025081391),(1530,1878069771003273284),(1531,51509735027116656698627264127892078596),(1532,13209345994085242626116),(1533,76472860093831900956860550),(1534,512564606734553706001419346056),(1536,4503209977636230447764000377847950),(1538,12550807720),(1539,8120967260),(1541,16040706239),(1542,1139547610023657656),(1543,66524480348192),(1545,1603411766250586180),(1546,196819494387791),(1547,6198786132583686111272),(1548,9335178527112722612397),(1549,9187550532977523703905),(1550,1121526065091354820),(1551,52896666541324006669254792),(1552,6752265023136403062824),(1553,815243901531111464),(1554,3800484180133484576809),(1555,24697512044),(1556,1121527164602982497),(1557,1153058409308528824),(1558,56631627497508),(1559,22012264465),(1561,1121522215793655977),(1562,68010268423846432108322958),(1563,1031425481885761669),(1564,1603468391569203268),(1565,1139537714687090857),(1566,1024121),(1568,68723168133158),(1569,67077121957929),(1570,202315508588581),(1571,210014841528342),(1572,66526292402229),(1573,1126026915805282482),(1574,270245118056071190),(1575,68726255165481),(1576,18791276566),(1580,8302034753247350751377),(1582,15906668685),(1583,626467786025566779028117192836),(1584,93098061459254595981475844),(1585,27649523780),(1587,3726683693039764258852),(1588,105016045478050),(1589,4501446951832616607794),(1591,237502900961340),(1592,549495785965469766),(1594,1153058409308528856),(1595,8302034751047790231645),(1596,999917878962176135),(1597,8191327264457945768071),(1598,8389058613),(1600,8523395679382683246727),(1602,486444291670540356),(1603,5131964674744637221160028231426193),(1604,1387164214124494889),(1605,197366028582950),(1606,1153060607593439420),(1607,1130525566757953671),(1611,1139534415481462938),(1613,170430141227061),(1614,24696455185),(1615,3014673),(1616,138554371571901),(1619,24696717353),(1620,1013430327178879126),(1621,53332622835744),(1626,999919528296767638),(1628,111230510583068039596974113),(1629,1613965),(1630,126457663250599),(1633,846777347407683732),(1636,16040706225),(1638,77380403053828803833544864),(1639,71335183677961894102401192),(1640,636377653311096785366848798888),(1642,96717976517622334046126084),(1644,59848063818106017361830023),(1645,2531450),(1648,127558852722851),(1649,169328347848749),(1650,75264081708555524902273188),(1651,9150598490336890331256),(1652,56631023558711),(1654,1396149423549374502),(1655,196819494387799),(1656,196819494412375),(1657,1441321209106374688),(1659,463918595878232086),(1660,195719848542285),(1661,195719848419405),(1662,3691421741),(1663,1139548160517742780),(1664,202315508604967),(1665,111225750647485610171416652),(1666,131404458836150),(1668,8523409190731656716435),(1669,9445746397715736690721),(1670,68010268423848631332905102),(1671,32040039493016630860300332),(1672,9187528014426543669428),(1673,3088478),(1674,169328817692725),(1675,1013429776952729733),(1677,491537),(1678,30829305680793252013326340),(1679,32038674249289996760563716),(1680,1612345298024448007),(1683,8412679160296561352741),(1685,762601289891174015509872132102),(1686,3129595),(1687,1139547610023649464),(1688,66524480274449),(1689,24696856624),(1690,32039854985043494433767428),(1691,851279296895164548),(1692,999917878961954963),(1693,8560118009301034123397),(1694,1153060608667254963),(1697,8707908163811694452869),(1698,207266130001999),(1699,4564077015905960722182135312597124),(1700,8560329705974398263431),(1701,3911115110478472429574),(1702,991326),(1704,102762605728309663215173636),(1705,1153060608667295932),(1706,22817767429),(1707,1071984270166999079),(1708,117661570228361),(1709,10920927384338698674184),(1710,1071984270166999175),(1712,9224371956932157210771),(1713,21475328045),(1714,6913007703),(1715,3383421),(1716,100066162040855),(1718,463909247747694630),(1719,27985420389),(1721,7674732831760427630725),(1722,76472675441733133778714769),(1723,13691822229),(1724,2531453),(1725,21475860525),(1728,1657368647431487533),(1729,180326685524009),(1730,109409527963689),(1733,9187491977934352736390),(1734,67103352950426848959185046),(1735,27716804695),(1736,6509953056),(1737,68727597703228),(1738,1842030525804879918),(1739,262474420123940274566078980100),(1740,170435509936181),(1741,15034163287),(1742,1319612968828518444),(1745,7674566190327676338309),(1746,68726255444028),(1747,3726616139045353701412),(1748,123625283092460846325055492),(1750,15237452008780970213426),(1751,22817841239),(1752,27985223767),(1753,123706333732904),(1754,27985223762),(1755,153934379532295),(1757,1396146124611772457),(1758,14094452012776959737950),(1759,991319),(1761,11275468849),(1762,51083240913905368058355783),(1764,62870046294216368882516103),(1770,169328347815977),(1772,59847953106111429574983815),(1773,93098061459255695694430212),(1774,13429788191944442880044),(1775,1783494179029753934),(1777,123709890478204),(1779,104465954168995),(1780,103915728519336),(1781,10773389486384832880644),(1784,837766848812695697),(1785,23891632229),(1788,76170886956420413485514912),(1789,7047480489458133123112),(1790,24698003504),(1791,981897982156013608),(1793,7231862348606625349765),(1797,1603338098971279396),(1801,53199193144132843315757192),(1802,810742502202318983),(1803,10604380193),(1804,14315123785353289572356),(1805,1031427681043259561),(1806,860288145685758111),(1808,7342659925882862485639),(1809,1387164214124494893),(1812,8264965591174996852832),(1813,47832446976019),(1814,6510272567),(1815,6752310067929776644246),(1816,8120623126),(1817,8120885303),(1824,195720318345317),(1825,9150409306713055330424),(1828,115460385735012015947432086),(1829,1044962122310992038),(1830,125354929791029),(1831,1153058409173934249),(1833,26391030824977),(1834,9445872502353861918882),(1835,8389402711),(1836,1116993323036344440),(1838,1117016417613045880),(1839,209460656488470),(1840,32038784961280735921094660),(1842,202317387636773),(1843,77379554481079565960872095),(1845,123709890871443),(1846,1139530566855147724),(1847,1035947775090065607),(1850,9445872500154570563743),(1851,9445872513899271258321),(1853,25636380751),(1854,194069976580101),(1855,70126147164347284642439316),(1856,37782843000590586591289390),(1857,9335169523762027266236),(1860,70126147164344535259332741),(1861,1121527164602982598),(1863,1396182408629723183),(1864,67103352950414751847989380),(1865,139102583701558),(1866,1044961022799159429),(1868,8389099561),(1869,963857191810539654),(1871,463926293533605893),(1876,8302034751047588896913),(1877,68010268698602297154076817),(1880,68727597703221),(1881,22817767443),(1882,126457864577158)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2696031 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e8409d8085083d 0xad401d42d38016 0xf241e7807d0286 0x5d427282d30a36) (w 0x50425c84c908f2 0x16e44fd8029058a 0x152c3e8403b8016 0x12e4748407d9046)) (q (w 0x5468480f90076 0x42c080814b00fa 0xd1c3c0439593f6 0x1f41ca834793f6) (w 0x68c08581010296 0x1f600089fb014e 0x50431a803b1a8d 0x16cc00a8607068e))) (q (q (w 0x27ec0858029058a 0x68c00080a700fa 0x1f65dc8caa8077 0x273c00f89d112d9) (w 0x2c4a080c0e115e6 0x5bc1bd89cf128a 0x42c06f81008217 0x5bc244841100fa)) (q (w 0x11cc5e987d706b2 0x27ec0ce801502b2 0x18042e781a30052 0x29c01d80010b66) (w 0x4065998d3480fb 0x329a085c38d00f9 0x170c45541418816 0x17e42fe840502b3)))) (q (q (q (w 0x1c843ab81410032 0x42c413827d0aba 0x180403e81a3087a 0xec00089fb0b66) (w 0x37c0514019814e 0x32ec0178cb5016e 0x3324134855106a2 0x142c57c8bc3062a)) (q (w 0x2d9c1b6837f1206 0x1e042b483f7036e 0x30a40b78cab0946 0x5400c87d10822) (w 0x13d40d18029058a 0x16cc01d860100fa 0x6600089fb014e 0xee29a84f506c9))) (q (q (w 0xac462581490981 0xefc1d584330076 0x13d417986890026 0x1f601482c50a6a) (w 0x158c24c82b50be9 0x171c73640a3930a 0x29e50a85f10ade 0x29c24985e51165)) (q (w 0x2be460e82b1056a 0x1f447580a306d2 0xb1434480130016 0x14d467084f50052) (w 0x12741ce407d85e6 0x13d429681c107ae 0x117c2d7807d03ce 0xb1429a82f30032))))) (q (q (q (q (w 0x220a03ec0010052 0x5242198c4b0566 0x34401d801302ce 0xfd402b8c0b0756) (w 0x79c1df81e900b6 0x136426882070982 0x1f4615860109c2 0x401482c508be)) (q (w 0xe5a03ec5350032 0x197c1d389dd0b62 0x6340db81f906d2 0x460e850b06a2) (w 0x37f4039853509ea 0x1f4413e855d0e42 0x403e845d056e 0x11cc21d407d8032))) (q (q (w 0x173c1ac86a9117e 0x117403e88230052 0x2df416840a38032 0x10c433080e101ca) (w 0xb72053c27d0d96 0x102c05383db01ca 0x28c4fc8b2d07c2 0x10f428987d104fa)) (q (w 0x208c0148359104e 0x28e03e801908ba 0x2ad2053c2d90f15 0x2b46a484ef1472) (w 0xd643548867065e 0x2b600082f30a72 0x2b461780a70edd 0x208c1ac80010146)))) (q (q (q (w 0x28e03e801908ba 0x2c4c3648b631a3d 0x284c3208b9304de 0x14e448e40a78d36) (w 0x152c30387d1015b 0x117441180a30296 0x28e03e80190002 0x2de051845f0031)) (q (w 0x2dd2085cdb10c71 0x4241c785531526 0x36bc36387231102 0xa4074810b084a) (w 0x5066d886ce8217 0x1094074810b088e 0xd64276410b8052 0x1f3a085c10b1036))) (q (q (w 0x1804031817d015a 0x2b6000810b0296 0x38c01480e90841 0x2dc056881700c6) (w 0x203ec0a300fa 0x26c29640a39452 0x366c00c409b8a5e 0x2fc2056c07d098a)) (q (w 0xe94376835312d6 0x241c30c89c70d4a 0x39ec208816f161e 0x33b407281d2816f) (w 0xe9447a865505fa 0xd04599827304f2 0x190434c86f5068a 0x225473d80b70c7e)))))) (q (q (q (q (q (w 0x2de0b78b0f10e6 0x18dc37486191615 0x1f5c5878411016e 0xa42898bd302de) (w 0xfba056c0ad00fa 0x14e460d834f03c2 0x42e251889c816f 0x1340868bcf0c6e)) (q (w 0x7841c2821100c2 0x11e46a4845e8293 0x676197860682fb 0x181c1c2870101d5) (w 0x34ec29782111ab2 0x3b40ed825d0ade 0x67415e40ed82fa 0xff406f805e82fb))) (q (q (w 0x9b41028cc91376 0x265c19782bb0292 0x148c0be847908be 0x6407685970a4a) (w 0x448e82f3098a 0x1f40b780ad0a72 0x36405b845e80bf 0x131400c800101b6)) (q (w 0x306c2cb817d00fa 0xbcc03e84c500be 0x2b429c8001123a 0x37cc5dc84ca8033) (w 0x102438186eb139e 0x234436388bf01c2 0xd644f589e9140a 0x1f60888c5e80bf)))) (q (q (q (w 0x17c473b8c870f4d 0x1d541ec8d2d0eda 0x12740ba89210d26 0x205c1ac81470f56) (w 0x27d4143881500c6 0x2b600c80630f12 0xd6421d84831241 0xc1420382a2816f)) (q (w 0x11dc2f88c4b10be 0xe741fc8e6d0b8e 0x13d401482c509a6 0x2b422f86010a6a) (w 0x1e22076c019054a 0x357402b8c0b02d2 0x24442f8d8b00b6 0xa41628e6d0b8e))) (q (q (w 0x2b422f853509ea 0x3b400c82a500c6 0xfd46ab898e81db 0x4446cc8a5c8223) (w 0xc5c436867110e6 0x14d427a80290be2 0x76c17a41478032 0x1724116856f0a5a)) (q (w 0xa416280ed028e 0x18045698c2b0f56 0x2b422f853509ea 0x3b600c82a500c6) (w 0xc5c49a87551a59 0x30742fa85ed06a2 0x180400c80ed0ac6 0x3072076c0ad08be))))) (q (q (q (q (w 0x51e29a84f502f6 0x297429581fb025d 0x23b433888730222 0x14d427a8029031a) (w 0x1e22088c019054a 0x312c151830b02c6 0x3400584330206 0x2440888af906d2)) (q (w 0x136c01381470bca 0x30ac07684930932 0xa4162845f0c02 0x13d400c82a500c6) (w 0x38540f54027815a 0xfd42b78a5d03f6 0x641528029058a 0x15940f98a5c8123))) (q (q (w 0x24c40a38c5f0896 0x14d427a80270756 0xa8c00680d30b32 0xa41628019054a) (w 0x1840b588c6815b 0x7cc18b82110276 0x63466485af1876 0x3442f6862d0be6)) (q (w 0x2b400d85630076 0x164c06982a30196 0xa400c82a5058a 0x2b6614853509ea) (w 0xa342fc89570eb9 0x217c2248c4b0b76 0x61400d803b031a 0x13d400c8029015a)))) (q (q (q (w 0x6a056c0270a6a 0x2b4065c497093e 0x3ac1d0878a815b 0x9a4744844f0896) (w 0x14b46648c0b10be 0x30ec59581f3045a 0x2b400a853509ea 0x6a056c02708ba)) (q (w 0x1714667407d80fa 0xb14056807d0ac6 0x9c00c82a50052 0x12a203ec53509ea) (w 0x14d427a8029058a 0x32c24040ad844a 0x10b4189885f0896 0x1f42e4853509ea))) (q (q (w 0x10bc15040d1804e 0xec60e81af0692 0x2cac068801b0ac6 0x54013807d015a) (w 0xd443bb898e80fb 0x10bc07581af15f2 0x29740e084231656 0x2924295812f0052)) (q (w 0x9c29a84f508ba 0x2b603e8019054a 0x594342816b16fd 0xc2c06f80ff0596) (w 0xc4c1508c4b08b6 0x8b459585c9015a 0x98c09783f907fa 0x297429585650382))))))) (q (q (q (q (q (q (w 0x1f41d38a49028e 0xb1427a8535002a 0xa400c828d054a 0x2b8a03ec02708ba) (w 0x2b6035810d146e 0xb242148db50cfd 0x232a068caf30c22 0x33ec4b940ed9b4e)) (q (w 0x1adc2018caa81ff 0x21a46f941039772 0x12245798103157e 0x2c3c43b805f015a) (w 0x2c2088c28d02de 0x4345e6863f0d32 0x3840b78103139e 0xd4c468412f8822))) (q (q (w 0x20c4208812f0912 0x5bc43b8b0f0222 0xa400c807d028f 0x22fc39188c48293) (w 0x2b0c13986930d2e 0x2bcc30b866708e2 0x21dc18c80e101ca 0x1aca0b1c28d129a)) (q (w 0x88421d85831276 0x102c35b417b86b2 0x153c6808af30b86 0x1c8c163888f0bf2) (w 0x1b1c50988950d5a 0x66c0bd86cb0d82 0x5ee146835901da 0x194342863f0211)))) (q (q (q (w 0xa3457980d1111e 0x1adc45f84c281a3 0x17f420584050eaa 0xcf4333817b1272) (w 0x66c0cc81630632 0x58e1ac828d01da 0x2c4c0bdc0e51a39 0x19fc13982c7111e)) (q (w 0x3440b1883b0c2a 0x11fc1ac80ed0336 0x144c0a48823104e 0x173c0148019051a) (w 0x9e03e802708ba 0x10a4164817b131d 0x19fc33c891b0442 0xa3418c883b10da))) (q (q (w 0x34442db407d88fe 0xa9401482c50b66 0x2532076c0270032 0xd443bb41498632) (w 0x37c57c81c10596 0x2af40488a5d0846 0x13d4146837f0d3e 0xb1417a8c3b0a6a)) (q (w 0x2a8c00c82a50052 0x160c66d417b804e 0xec0c688cb11da 0x3ac1468351108e) (w 0x217c0468cc91d12 0x13d429a8c2902f6 0xa416282f51656 0x9c5518019054a))))) (q (q (q (q (w 0x19c4085848082fb 0x6c62588ed01a6 0x158c2f485df031a 0x10bc0be8c1d15f2) (w 0x33240468e8901d6 0x13d4595817b10be 0x31d417a85351852 0x641528029058a)) (q (w 0x263a046c0271546 0x19c412788730a92 0x63404888ed0ae6 0xbd461d81ef0a26) (w 0x641528029058a 0x392a048c0271546 0x144c0e08549049e 0xb7c244812e81a7))) (q (q (w 0x24457c835101a6 0x253443b831901ca 0x206c0b78cfd161e 0x30a417a81ef011a) (w 0xb1427a85351546 0xa940318029051a 0x332046c019004e 0x15a446586710946)) (q (w 0xa3400f819b15c6 0x640a380288123 0x2a8c132408d811a 0x6415282c505ea) (w 0x180404680270052 0x42c33840cd81da 0x6340d788ed0ad2 0xdfc0bd8e8a8217)))) (q (q (q (w 0x54085803b1182 0x64143878b1302 0x3b4300808d0052 0x199a01dc027019a) (w 0x19fc3aa8b4d00fa 0x3440b1883b0c2a 0xec41183590122 0xa1c4138cfd0f16)) (q (w 0xa428980ed0c02 0x6401380150b9e 0x2ba44474027811a 0x1224081403b8b7a) (w 0x2b4068805f161e 0x2114014828d02de 0x9c41b8019004e 0x352c24482de80bf))) (q (q (w 0xc6425580d3025e 0x253465580e101ca 0xa3467e8877161e 0x10440b780190052) (w 0x17c27a8535071a 0x6202fc027108a 0xa202fc05f109e 0x64013814b18fa)) (q (w 0x86c725401980be 0xa6074803a804f 0x2cfa01dc2f30001 0x12e440b405f912e) (w 0xd441cf407d8f1a 0x18a443c808d926a 0x24618f875d0eaa 0x1152056cb8f03a1)))))) (q (q (q (q (q (w 0x2a52066c42f01e6 0x34613c85570332 0x1ba076c5dd131d 0x95417141038936) (w 0x308470e8911010a 0x287c31281bb01ee 0x42e14b80190f36 0x12e4097c3b70f9d)) (q (w 0x29409d41478946 0x37fc610811708ea 0xe8c2728ea905a6 0x16ac04885f8814b) (w 0x2e9c24187d3014a 0x52c2de80011446 0x1f540a384c50c02 0x7b2048c10b0032))) (q (q (w 0xb94085c2e7066e 0x58e61086bb053e 0x2d405987230c09 0x13c46b80890eb2) (w 0x24c17282e71c3a 0x5ec14b80dc82f7 0x1e6c61081630026 0x6426286010296)) (q (w 0x345409b857c82f7 0x1d14338871d13b2 0x1f3c1db8d67095e 0x121c27281bf0802) (w 0x288c0a38483091e 0x5ec06d8001063e 0x18040a585bd0fae 0x4de00c87d5098a)))) (q (q (q (w 0x2f418f826d135d 0x36c01584df0002 0x2440428173026e 0x4de2e7860702e6) (w 0x33443278e950285 0x165c085899282f7 0x16ac06787d302f6 0x3ec545854502de)) (q (w 0x42088d650f9e 0x1f7430089b30fa2 0x1f543cd87d7026e 0x2140b9800b0032) (w 0x16540bd82468217 0x181c07d854502de 0xbbc2d687cf0002 0x1f5c0858d650b5e))) (q (q (w 0x5cc00580190faa 0x4de3e88411010a 0x2646f484c90285 0xbc6b980bd012e) (w 0x5ee0428173006e 0x15b20bec2411a85 0xac0a185110936 0x5f412d83331222)) (q (w 0x9b460287a50fa6 0x418f80850016 0x4ec0aa80a482fb 0x2f404c802b0992) (w 0x2140bd817d175e 0x14443e9415582e6 0x4fc1b98ca1044e 0x1e843e78037006a))))) (q (q (q (q (w 0x106420d81bf05a6 0xbbc2d6815509ba 0x18040a5810b0b5e 0x643ea8137098a) (w 0x42e04281730016 0x143c2c785950455 0x38c5d38ca10fa6 0xdc01a80010612)) (q (w 0x1e84169813f01b6 0x106420d8d170992 0x1f3c04281730016 0x9e417e868a826f) (w 0xd141a0888f04e6 0x15020aac69b1426 0x1f2c36b81550eba 0x1f5c0b7878101f6))) (q (q (w 0x18043e880df06da 0x5563ee80190faa 0x5f63ae87130a81 0x319a0c2c3ab1605) (w 0x20ccc3630336 0x36fc3e7419d90ca 0x161c27d82ac8347 0x22fc39f86290b12)) (q (w 0x399427f41bf8e6a 0x2ebc03d41d38aae 0x14475a41e78176 0x1a74044898b0166) (w 0x284c44a888683d3 0xa0f5c73f0e66 0x7ce3eb816f0916 0x59a0fdc6870001)))) (q (q (q (w 0x1402090c1690242 0x7cc3ee41698126 0x81e14d8000840b 0x8460b28c690165) (w 0x37fa112ca3d0001 0x91e25c8a4f1d52 0x4960928c6902bd 0x180c4d885910be5)) (q (w 0x39aa12ac4610672 0x2714092813f0976 0xac35d80c70192 0x5dc3cd80b9016a) (w 0x2f411f825a818f 0x492064c13102ee 0x1e6c05c80c7009a 0x3240ff813102ee))) (q (q (w 0x11d44e28c16818f 0x37fc25a81770152 0x1f4a054c4190836 0x1f746508aed174e) (w 0xca40008d371ac2 0x24c04b8c230d76 0x37fc25a80a90422 0x4c4063841b0832)) (q (w 0x2a60bb879b026a 0x2063c2390af1 0xaec00040c9834a 0x4d615f8000824b) (w 0x20d2c8510001 0xaf400041ff90a6 0x8fe17780008423 0x212dc2c10001)))))))) (q (q (q (q (q (q (q (w 0xa9406e42638586 0x36e06d800081bb 0x206cc0d90001 0xbb400041ab8356) (w 0x9a614b800084cb 0x2143c2990001 0x6cc00041ad835a 0x6de0db80008367)) (q (w 0xbd214bc2a505f1 0xa940dc4299854a 0xa6e19780008373 0x2150c32d0001) (w 0x283400042a391fa 0xace23d80008563 0x215ac2a51445 0x287c00042b79366))) (q (q (w 0xaf650880008577 0x215fcaad0001 0x189400041bb8376 0xb0e56480008583) (w 0x2165cac70001 0x2ae400042d1956a 0xb76584800085b3 0x216fcb4b0001)) (q (w 0x2d5c00042ed9466 0xbce3ce800085df 0x217acbef0001 0x308c00042f992b6) (w 0xc2e50e8000860b 0x2189cc370001 0x330c000431592fa 0xcbe5ad8000865b)))) (q (q (q (w 0x2199cacd0001 0x386c000433991f2 0x84e1098000868f 0x21a4c4170001) (w 0x24f4000434f8e02 0xdee73f800086cb 0x21c6c4790001 0x3c0004325864a)) (q (w 0xe3e48a8000801f 0x2183c3070001 0xa9462f400197f6 0xe560728db6854b) (w 0xe7607b80f10db9 0x14621cfc62113c5 0x23921d0c4370b0e 0x2fda1d3c1cd04e6))) (q (q (w 0x19fc3aa8b13171e 0x66440a849d1242 0xa3440d811106b2 0x34407681cd09e2) (w 0x19aa076cc7d1042 0x11bc25886b5039a 0x17e45c785fd0552 0x249c44a8723182a)) (q (w 0x1cfc399873b0c52 0x206c40f85a5000e 0x305445d4111851a 0x19c433c89271236) (w 0x170c2f8831710da 0xaa62dd85810b06 0x10ec21c848d0735 0x294c6958bf70042))))) (q (q (q (q (w 0x22fc4b58b1311da 0x7240e78a130c52 0x7f43ae87550eae 0x395412782a90bf2) (w 0x3b440b8cfd093a 0x208414687ab1036 0x472154c81518fa 0x4442d280070a2a)) (q (w 0x18041544111903e 0x31f441088150222 0x1ac1ab839e8223 0x2c4c5c78bf711ea) (w 0x12ac1468873112a 0x4762088cab094e 0x27242bb8d950f69 0x1a44374871d0682))) (q (q (w 0x32ac13c84ab023a 0x10440b783a71b22 0x44518411d851a 0xb642864011802e) (w 0x53e18d814e8553 0x154c2ad8d9d1bd5 0x200c18183e886af 0x44c07543038ff2)) (q (w 0xefe0b784ce873f 0x672071c06301c5 0xf2613482650536 0x116a1e7c37105a9) (w 0x15221ebc45709a2 0x18a45298a75063a 0x162c0ae868a87b7 0x21cc1648b5905fa)))) (q (q (q (w 0x8cc31c8637117e 0x206c5d08c511376 0x354c410415d82de 0x1fa17ec317063e) (w 0x22541f4c5f9171e 0x9cc13c84050816 0x39045e58c850dfa 0x9a21f7c4f106b2)) (q (w 0x2b440e082e70eea 0xfd62a985bd101e 0x2a5a02fc05f11ad 0x7f41fbc5851916) (w 0x7f43878a9687f3 0x36421fec98f0d06 0x120b8c28102e2 0x63c0c985890a06))) (q (q (w 0x1fd2002c2af0556 0xbaa0c7cd6907a2 0x16c710404d809a 0x10040bb84e480b7) (w 0x2b3c3b243d18eca 0x3ad453444079b86 0x91c2728dff01f2 0x29ac3c084b91d52)) (q (w 0x1f6c3b2845d02f2 0xedc2cf8c9f0f9e 0x1c8c3ab89230a26 0x254424587d10eb2) (w 0x91e42b875510f2 0x230c5fb806b0189 0xa2c13487cb1626 0x1f5c1318211031a)))))) (q (q (q (q (q (w 0x67c4e780c4882f 0x73433386490c22 0x1f2c58987bb039e 0x50c0408417047e) (w 0x284c44a84f90fae 0x1d5443c89d70eba 0xc5c18f831b0b7a 0x248c2d087db048e)) (q (w 0x1e02040c8570eae 0xea46ff851b028e 0x327c3e7876514d6 0x1c8c040838d076e) (w 0x1f44123831f0eb2 0x20642b85cf040a 0x204062c45d025d 0x1f6c10287d11b66))) (q (q (w 0x1d5c49185cf0b42 0x1240e8408190ae 0x51e0b7846a825f 0x67e13c840d0af1) (w 0x1d9430080c507e5 0x1f3c6a687db07b2 0x1f742fe875d0d36 0x1f42040c08101c6)) (q (w 0x1e02040c081028e 0xc7c04640c581f2 0x35343ed408d90f2 0x20604087d50032) (w 0x91e04280db0285 0x1f7400c8c3d0fb5 0x18cc11a8d32881b 0x142c01c83690776)))) (q (q (q (w 0x1f6427c85510a12 0x129c255873b0e46 0x173c3ed80810b46 0xe600c84f5081a) (w 0x158c11689a31bfd 0xeee27a879b0aca 0x232206c4050aed 0x168c39f87350c52)) (q (w 0x19d2046c0190fb6 0x338c00f862f1c32 0xa941f1840b0dbe 0x15442b185770af2) (w 0x18a43ee84f90fae 0x11b439d87230e7e 0xa962d18735117e 0x142c1a8818d147d))) (q (q (w 0x18a415284178a12 0x168c39a88bf0e7e 0x1f6c27a8081011a 0x34a01cc0390032) (w 0x161407282c7033e 0x13d43eb85f9188e 0x1c8c39f8a130d36 0x1ccc44a8b8f0e76)) (q (w 0x643ed87cb0b46 0x363201cc039001e 0xeea046c4590a42 0x191c20a861d049e) (w 0x1f7418b831d0632 0x7c41482ab18c2 0xb9c35d828b0b26 0xe141bf85211762))))) (q (q (q (q (w 0x1cfc31484f90fae 0x1e4c3c040d3801e 0x24b40f288290fba 0x234069845b0b22) (w 0x169c040879b0946 0x186c00c87db0072 0xe60078019052e 0x1abc15c89a70ec9)) (q (w 0x3ec10d833703ca 0x3ac43ee87811caa 0x1e6c01c87d10c12 0x1cf437880810946) (w 0x1f6c2d3873b0e46 0x311a01cc00f0032 0x169c399889501be 0xe43e580190fb6))) (q (q (w 0x6471887da811b 0x14ca069c0390f96 0x59c4ca826704be 0x5dc00083850126) (w 0xf643e887810eca 0x20425187d705fe 0x1cfc34d84f50a26 0x1f2c00c87db0b4e)) (q (w 0x1822046c039011a 0x39542a885bb19fe 0xc5c1278b310bf2 0xa340228a7507b6) (w 0x1f74069808d131e 0x284c289879b0fae 0x1c8c39988950e7e 0x643ed85a70e76)))) (q (q (q (w 0x1f6c61e80390f96 0x5bc00140398032 0x1f5c33689870007 0x8ec1538d32811b) (w 0x2bfa046c08d04f2 0x160c49988f504f2 0x1a6c45f88950bf2 0x15dc394871f0e3a)) (q (w 0x23620887d7011a 0x232069c16f1665 0x189a0f2c4a70956 0x1b842be8577046a) (w 0x1f5c45584b10816 0x167c39d8723087a 0x99e23785f88477 0x167c39988950102))) (q (q (w 0x99c11d42a58fb6 0x1ccc44a808103ca 0x142211dc7db0b3e 0xd4427785770aa2) (w 0x8ec2a78b65080a 0x1cec49389dd0e46 0x14fc2cf87330e7a 0xe43ea80810fb6)) (q (w 0x29a41d483888477 0x5dc755426788ba 0x28ac38e8c9f0eca 0xf943c082671bfe) (w 0x11743ea84a307be 0x139453581d4854f 0x1e04258817708ca 0x1b843e8843d0946))))))) (q (q (q (q (q (q (w 0x15dc3b282350c4e 0x11743eb8c9f0afa 0xc5c51a41d58fa2 0x16ec30085f109ce) (w 0x1a6c46b85f90fba 0x117438e88950e52 0x1d942008c58846b 0xa9c11a8c9f03aa)) (q (w 0x7943e8823b08ba 0x75601c80810946 0x106c20c82671bfd 0x117464f876518b2) (w 0x248c391859f0fb6 0x7965c787570eb2 0x1c8c37880d31a05 0x173c5c787590eb6))) (q (q (w 0x104425384ab040a 0x34e25181e50fa2 0x2a5a0f2c2731681 0x225449385f91a02) (w 0x8ee39d87230e66 0xf8c20582a51155 0x1f5c3ed859f0476 0x7540f287d5087a)) (q (w 0x20401c84f901a6 0x327c1e8857c854b 0xa9422e823504e6 0x7943e884a30f02) (w 0xe427c80d303aa 0x2e7473740398102 0x34e2c8845309c6 0x2a5a020c0410731)))) (q (q (q (w 0x114a0eac5f904a2 0x68a0aac45502aa 0x3a421f41a38072 0x68c3ed80190faa) (w 0x8d604080390f9e 0x45c04480a9027d 0xda46108dff0d5e 0x42c1d180a50a36)) (q (w 0x2960ba879b09ce 0x4c35780dd0615 0x42c0b18c210122 0x101c052879b0b5e) (w 0x1e040ba80190faa 0xc2410287d10f9e 0x128c0d187db0072 0x2a409d40138102))) (q (q (w 0x1abc08b8089027e 0x106461083691bfe 0x4c27481370836 0x643ea879b080e) (w 0x8143e8878102ea 0x1f3c0d187db0612 0x1f2c04084a30072 0xec41334013846a)) (q (w 0x27460040398032 0x135c26d84b701f2 0x6dc5c582de8103 0xb7404083050d76) (w 0x126c24a8dff0f02 0x120c24e87dd056a 0x1f6c6df87cf0026 0x24601e82d48103))))) (q (q (q (q (w 0x116a052c7d7060a 0x1aea054c42f01ea 0xb7c0db80a90122 0x12dc3eb80811716) (w 0x22fc0528dbf0f9e 0xad43ed859f0e6a 0x126c24a8dff07be 0x4c241849d0fba)) (q (w 0x1aec16e87808103 0x2a65c582df036e 0x36fc3e780810702 0x167c39a88bf014a) (w 0x37fc1ef82b50fb6 0x12743ee849b092a 0x2a2040c0130906 0x1f6c0098483056a))) (q (q (w 0xe0406284588153 0x29404080a9018b 0x12dc2cf8735117e 0xf7c3ed8dbf0f9e) (w 0xad424d84951bfe 0x4c241849d0fba 0x12dc22e80c48103 0xbcc1858dfa814b)) (q (w 0x1f3c67487cb047e 0x12546ff879b014a 0x12743ee82b50936 0x643ea80130906) (w 0xc4c0b18780814b 0x1f7415a8269047e 0x640098483093a 0x33a43e540a9814a)))) (q (q (q (w 0x643ea87cf0152 0x2a600984830102 0x7f43aa81cf0759 0x1f2c3eb85bd11ae) (w 0x1aea062c0190faa 0x9a411f8d390626 0x2a425b845d018a 0x120c15a8081014a)) (q (w 0x37fc1ef849d0fba 0x206009849b092a 0x2964c78045111d 0x2a604081f30fa1) (w 0x129c5c781e50119 0xefc37488950bfa 0x125c24f8dff07be 0x4c24180a90fba))) (q (q (w 0x4e04087d10822 0x8e21d83bd0045 0x2062c1895515f9 0x12ac20781d311e9) (w 0x1c8c5b08b8f094e 0x1a6c49388950bfa 0x1f5c37a86e90dde 0x23600987d309e2)) (q (w 0x1cd443388bf1871 0xd640738b9e8153 0x1ccc44a8735117e 0x31600987d30b4e) (w 0x9cc2fe8b431155 0x225405485550882 0x1f5c5c785a70e66 0x169c3998895087a)))))) (q (q (q (q (q (w 0x1b7a054c0130fa6 0x153c2fe40e78822 0x22541ac80c50152 0x169c39e89dd0e66) (w 0x232054c0130fa6 0x382a046c6eb10ce 0x16bc4338125031a 0x16ec2fc81550eaa)) (q (w 0x17d42f985910b26 0x272426684830946 0xa6c6428551011a 0x104410289bd02de) (w 0x1f4c3ea84f106b2 0x2a43ed80130032 0x3162a983ee811b 0x1f4422e81510fba))) (q (q (w 0x1f543e987d7011a 0x1f6c00980190a7a 0x2e9c3ee408d8152 0x14f43e9845d02a2) (w 0x2a43ed80130032 0x1f5c06740a9811a 0x2a43e880130fa6 0x304c2f9408d811a)) (q (w 0x36a2054c5bb0b02 0x12bc28f83a51d3e 0x110c21585bd095a 0x38c3eb83730282) (w 0x643ea84f1084a 0x2343e78dbf0fb6 0x872009c0130fa6 0xf7c00d408d8926)))) (q (q (q (w 0x120c24c849305aa 0x4de25d83748217 0x29045c68b6f1511 0x22fc1ac81bf0336) (w 0x1b8a0a0c73510ce 0x20c20aac7430032 0x1d444ae41639be6 0x16ec092818d0bf2)) (q (w 0x2e0c27888b90b26 0x66e40580190076 0xd645208bdf0871 0xf2a0d1c867117e) (w 0x2a42fd84a3114e 0x1cd44338359093a 0x11842d28733112a 0x66e0cd880b00e2))) (q (q (w 0x1274054c0a90bf1 0x1ccc44a873510ce 0x202c1ac80710b3e 0x66e14d819b0c02) (w 0x645c1860101d9 0x66c405806300e2 0x23b45fc814081db 0x1cf44ee862906b2)) (q (w 0x13c439f8a13150a 0x16943998927051a 0x50607683fb0336 0x16ec2f985511661) (w 0x263c05285490bf2 0x284c18b8319093a 0x1cec3918733112a 0x169439f86291c46))))) (q (q (q (q (w 0x5043df881b051a 0x3b41fd828d03de 0x66c0768c490336 0x3b4283801281db) (w 0x10fc1db40ed80c6 0x18c444f414181d2 0x1dc03a88108337 0x78c71741d38026)) (q (w 0x225445a41e381fa 0x9cc09741e5924e 0x4a0f9c5190a2e 0x16fc1144205868e) (w 0x1433d8d20843b 0x162414782910326 0x4b2002c2ab055e 0x116402a804f09aa))) (q (q (w 0x294407e8a5705ce 0x8fc1348a7b08ba 0x384072860a825b 0x8a66ed86470592) (w 0xb9211acdbf0fe9 0x6cc1e5839d1c3a 0x1eac13482b1044a 0x195a128c29b047e)) (q (w 0x41436b426783ca 0x195c54b834504d6 0x9f40f28c430d22 0x9ae0f780191032) (w 0x1ca2152cbd30025 0x12153c57916a2 0x1a4c49389051baa 0x206440d8b010d22)))) (q (q (q (w 0x154415340058032 0x4c13e800505fa 0x1615288150c02 0x6415e82510a79) (w 0x94615288150c02 0x345c1ce4005800a 0x1eac27486af126e 0xa9e19b80970436)) (q (w 0x5ec04f804d00f5 0x34f41ee80b50172 0x6c2b1808b0836 0x25c19b82a7096a) (w 0x4dc00c87ab094a 0x5b43b68789093a 0x2054300800502d6 0x5ec1b5404d854a))) (q (q (w 0x22c20d855107ba 0x349c0c2801b152a 0x127409b804d102e 0x5ac0b6876d0f12) (w 0x20543008251000a 0x9f400c8819054a 0x72413540058026 0x4c00287f5009b)) (q (w 0x3392002c0191032 0x206c001409f835a 0xe24e8483102a 0xa6c0d1417b8546) (w 0x2b6c40b85f90eaa 0x1401d817b0b76 0x61659c85f882f7 0x7ec07580f11d35))))))))) (q (q (q (q (q (q (q (q (w 0x38743c441a385e6 0x89419680c90346 0x68e3d587f50566 0x14300881502ba) (w 0x103c47a415d82f6 0x2a5443382790e3e 0x2e3c73d8441078a 0x1db2128c4f115ee)) (q (w 0x1c341ec889f1b8a 0x33641c6426b8d36 0x227c3b681c106da 0x1a6c38683d915a2) (w 0xda2152c75d0eae 0xb444c2850d057e 0xec29d81ad0426 0xb6c13c83548427))) (q (q (w 0xa9e22084111b22 0xa9a090c0550241 0x2e3c73d8585074e 0x206c15285f915ee) (w 0xa9600c881902de 0x1d743ab81d904d5 0x6ac103825113aa 0x98c108824f031a)) (q (w 0x84c40b82a506ca 0xb140ae80df031e 0x6440c881b0346 0x180440a80050076) (w 0x4720aec29b02f6 0x57400c88191036 0x37c1458c4c82f7 0x75c19b891705c6)))) (q (q (q (w 0xca40bd87f505e2 0x143d5816f0f12 0x7420bdc31702ba 0x227c5c7804906de) (w 0x1a4c385875515a2 0x393c40b80d11076 0x205430081110fea 0x140f7881b02f6)) (q (w 0xc5c0ae80191032 0x117c39888168093 0x4743fa84c5019e 0x1440d80191032) (w 0x2b456840cf82ba 0x1c2c38f87551662 0xc2fa89210aa2 0x7bc40d80ef00ca))) (q (q (w 0x205c1ac80d10092 0x1440a86011c9e 0x57406781110fea 0x2f8a001c0191032) (w 0x6c62e868f079a 0x37c424e81370bea 0x5ac0b6876d0f12 0x22e42e385c90006)) (q (w 0x44430087f51c9e 0x57402480cf102a 0x1eac00c8819000a 0x1619e85788007) (w 0x1c8c39a8551126a 0xc40f859f0e76 0x9e4559892e8093 0x16141478d45067e))))) (q (q (q (q (w 0x206c59880050556 0x22fc39f86290d36 0x1c8c39988950e6a 0xc40f859f0e76) (w 0x16024855106a6 0x4a024c1ad0025 0x83c00940ad9866 0x12fc25e88c0819f)) (q (w 0x9bc6ca834081df 0x47600c88188223 0x379c17181d70145 0x1e5a0aec26504d2) (w 0x5bc3c5417b987a 0x1de20d1c0fb031f 0x7920e8c76d1b7e 0x1e3c18387330382))) (q (q (w 0xf2c28280fd0b46 0x1e5c1a782b70f0e 0x173c0bd41d984d2 0x36fc283417b83b2) (w 0xafc0a68138840f 0xc5c4d64139810a 0x38742de81ff0272 0xadc0d2881702b6)) (q (w 0x1eac13480db0596 0x1b740278dc8829b 0x387405180890672 0xe740ff82e70586) (w 0x1eac39a8879029a 0x5361348dbf0b46 0x1b741ce809308e9 0x180c1a782b700c6)))) (q (q (q (w 0x132423084b509ce 0x53420c841b0036 0x5ec2ce816b03a2 0x6340c3414d82da) (w 0x26c440382b10026 0x387405181a515be 0xc1c0ff82c30382 0x3ec25c82dd16aa)) (q (w 0x536134817b029a 0x20920bdc16f0edd 0x168c282873303ca 0x38740d2816f0de6) (w 0x2d5418381ff0382 0x63c13480fb05ba 0x36fc40a4187829a 0x5340c3816f041f))) (q (q (w 0xacc1888ae0829b 0x36405180890de6 0xb0c70e833501b6 0x20ac0fd82c105ce) (w 0x5ac0b782690f5e 0x5b40bd818f029a 0xb460f82e2830f 0x4d40428e1d0146)) (q (w 0x38a406d81bb0422 0x5ec0c3816f0f5e 0x5ac134818f02da 0x106c26482d2805b) (w 0x25c06d8baf0832 0x3c407b825701d6 0x4d6134833705c6 0x28c07580db0271)))))) (q (q (q (q (q (w 0x4d400a80f101ee 0x1e3c67b8012826b 0x1e2421282150032 0x89419c878701fa) (w 0x4d43ca879101be 0x4e60a6816b005a 0x27e02f809f0f19 0x96404f8e990025)) (q (w 0x1004368409f84be 0x3d43c481e700e6 0x643c780df0f0e 0xe468b41878026) (w 0x9840c38baf14be 0xbcc171815d04ae 0x28c14d817f013e 0x1dfc1348139062e))) (q (q (w 0x5ac01681350f2a 0x634366409f829a 0x36c16582bb0ee2 0x643b6801d0ee6) (w 0x1de407d80f701e2 0x37c04f816d1c2e 0x30b204fc14d04d2 0x63417c876d084a)) (q (w 0x74159877103ba 0x36c06c80a30616 0x2d5417382c31c3a 0x640fd82c10ee6) (w 0x9a40b68e170ef2 0x7604f802d029a 0x1e246c7871d194d 0x100470e812d0f1e)))) (q (q (q (w 0x2b7405980bb0112 0x13c02a81dd0026 0x36c00c816b01d6 0xb0c05182b301b2) (w 0x7ec1608b5505ce 0x7404f802d04d2 0x69419c8810809f 0x1f0c19b8e1d0146)) (q (w 0x2c84092405583fe 0x28c18587411316 0x339c0ff83371c3a 0x154005809308ea) (w 0x7402787950f86 0x9a40a6802d013e 0x9f46fe400b82d6 0xb64508d2c803b))) (q (q (w 0xb467f86230039 0x2c14d82650026 0x262c1208254803b 0x13946e4809300a2) (w 0x339c000808909d2 0x12e44c0801d0ef2 0xa6c0b6823f02d6 0x2c10f821b093a)) (q (w 0x141c69687928003 0x169c3998dbf112a 0x4c11f800100e2 0x86c24e800b04ca) (w 0x12e409082ea8003 0x81c038401d81ee 0xd241c6801d005b 0x1bfa00ec01304d2))))) (q (q (q (q (w 0x3c0d9858f0a7e 0x86c000801d0f26 0x2c11f826502d6 0x22546de4001893a) (w 0x168c5ca87330ac6 0x1abc25184b51b7e 0x12740e880710cba 0xb407b829b1c3a)) (q (w 0xc41cf400f8026 0xe341c782df027a 0x27ca00ec49d0536 0x3dc00784b903c6) (w 0x5ac0008269003a 0x5b4005823f04ca 0x22409d4001802a 0xed405080db0312))) (q (q (w 0xb7407d8495022e 0x36409e400f8972 0xb5c0b0401d8226 0x24c007402d82ca) (w 0x45c25a8ccd005a 0x399c230400f847e 0x3c00d806f0836 0x3e00a823f0992)) (q (w 0x2e40c4823d05bd 0x4ac094812708c2 0x4dc20c802d09d6 0x5ac00784bb0132) (w 0x4301801504ca 0x1dea007c00b047e 0x40078779187a 0x60b6800b047e)))) (q (q (q (w 0x3e14d8d2d0bdd 0x15440078c3d1059 0x168439988950c12 0x5bc000823f1056) (w 0x1cec39185790016 0x994009827d0b42 0x2c11f80011056 0x30f43ca400182de)) (q (w 0x3e005823f0002 0x1e1c20286df0121 0x325c2e3811b1972 0x378c3cb879108ca) (w 0x301457082ea805b 0x3641c6811f061a 0xa6c134838f027e 0x17ec431832a809f))) (q (q (w 0x11602282d50d66 0xf7c0398a4b0212 0xb4027808b0022 0x1c8c187827d17d6) (w 0x190433088bf112a 0x1cd4399873b0d36 0x91c3c485a30e7e 0x1e5c6f1829b00c6)) (q (w 0x1e5470b8791001e 0x4c000816f031e 0x5ac0058265047e 0x9945a980128003) (w 0x29ac22e879503b2 0x5e43cb849d0002 0x99452b80ba8017 0x1e1c02b805100b6))))))) (q (q (q (q (q (q (w 0x46c22d84df03b2 0xcbc2168ca90f2a 0x9a425982cf192e 0x12740bc8247061e) (w 0x23da007c7970536 0xe3c027838d04ca 0x2c00780110116 0x9a40bc8247061e)) (q (w 0x2e3cb849d0536 0x23dc1e4834f0f0d 0x1e52007c26904ca 0x463cb81d91a5e) (w 0x4411f88dd0f29 0x4005875f0502 0x460008a548017 0x1e2c008800f0025))) (q (q (w 0x1e5c1e587970016 0x5bc05884cc8017 0x1bc439f869b0822 0x2da2007c59f0e7a) (w 0x278c2c1806500d6 0x225439a88bf0872 0x167c39e89dd0e66 0x12243fe800e8023)) (q (w 0x6dc099853e801f 0x27fc5768509035a 0x17cc2c8858f06a2 0xb42a887d8805b) (w 0x120c4008dbf0fea 0xa6c3c282dd0022 0x167c39d8723001e 0x118c603848917a2)))) (q (q (q (w 0x36fc3fa84c50ffa 0x2bb42f9400f9002 0xb61be8e408023 0xe72027c4bf18f5) (w 0x12e4077405181f6 0x15e0b6817a80ab 0x2ba02dcb1b01c5 0x5dc09b406f801a)) (q (w 0x27e42180e28123 0x15c2050c54306ad 0xa14009409d813a 0x2ce0d38012815f) (w 0x4a064c0c90025 0x14dc00940ef8a76 0x3de178801281e3 0x4a08dc2830025))) (q (q (w 0x1d4009407780ee 0x47e0d5801280eb 0x4a090c2650025 0x76c009412783ae) (w 0x4ae0f080128253 0x4a096c1df0025 0x6bc00941338352 0x4de0ee8012826b)) (q (w 0x4a01dc03b0025 0x83400941398416 0x4f60f781ec8027 0x6e20a6c1ef0379) (w 0x7bc17b415d83de 0x5ee0f7853e82cb 0x1ea0c3c1ef0a79 0x7bc14b407b83de))))) (q (q (q (q (w 0x6a60f78298834f 0x1dc20d5c0490a19 0xb2037c78d00de 0x1dc05e402d86e2) (w 0x185a043c087015e 0x6441c41ad9d66 0x46c5f141af9082 0x4dc72c82e88367)) (q (w 0x2f402580b8836f 0xc6018815c8097 0x57628783dd048a 0x358a015c02b00f5) (w 0xa44156407b863a 0x10c02381088373 0x46608c898c808f 0x249c44a80810e55))) (q (q (w 0x128c0e08bac8103 0x249c44a85fd1c92 0x17f45c48a2a8377 0x195c0fb41bd912a) (w 0x99c0fb41d7953e 0x270407141d984fa 0x776024831483b7 0x296a012c02511d9)) (q (w 0x2f9a0efc12d01e2 0x31a409c41e180ea 0x7241fe41e385c6 0x224057824c83cf) (w 0x4cc28541ed8266 0x32415841ef8aca 0x167400787f68193 0x4dc07e8306801f)))) (q (q (q (w 0xa8406440fd8242 0x23fc1d240c98242 0x7fe1198d8083f7 0x8421380e70735) (w 0x94473843b0872 0x1cd445f873f0c52 0x862d2873d13ba 0x96a012cb1319a9)) (q (w 0xe34075828b023e 0xb7406f80f90592 0x81e64780ea81cf 0x2d604280770169) (w 0x36b2029ccf300a5 0x1edc41f420b88d2 0x22c04a801a841b 0x6a025c04b0176))) (q (q (w 0x12c04ac41b0832 0x5e40ba875e8427 0x87e1c88438842b 0x7b2112c1c10271) (w 0xd4421d41ed8aca 0x15642ec42418a22 0x8766ef821d0d6e 0xfc412683cd0839)) (q (w 0x2f2122c089017a 0x2f60b98089015e 0x4ac03a80f91bb1 0x9b4406412b870a) (w 0x9da126c5790aee 0x118c63c424f95e6 0xb4410b425181d6 0x95e1c6832484ab)))))) (q (q (q (q (q (w 0x257a12cc23d1315 0x9fc64e4261850e 0x9962d0873b0e46 0x352a133c405194d) (w 0x14c628406780ce 0x14e0b7828d17e6 0x1d603a807701d5 0x23a4436831900a5)) (q (w 0x2bcc43a405382de 0x7a60f489b080ef 0x9ae3ec83c70161 0x62213bc3911aa1) (w 0x2b8409e427f897e 0x260413f801a8503 0x9fe00a85630aca 0x17ba141c25f1329))) (q (q (w 0x88a142c5910662 0x1744d84223802a 0x4441d2405d827a 0x4462538409098e) (w 0x32ec47d80310021 0x462f981430b1e 0xc61c980670731 0x36ec0f880a51cc1)) (q (w 0x225439f8b471426 0xa3c0a440678e66 0x50e2558146827b 0x4f40a181fb1b21) (w 0x12ac655414382de 0x2afc4778b46828f 0x50e24484850286 0x5265a3875102c5)))) (q (q (q (w 0x22c20b1c92f1505 0x16d20f8c4ab0806 0xa74172429781de 0xa6600a8e1d045a) (w 0x654612858b0301 0x6563db88248303 0x9f4170831713ed 0x1e2c357876e853b)) (q (w 0x1ca4320891f164e 0x173c14e84a30d66 0x86c0f387f704fa 0x65400a84831caa) (w 0x128c170429d8032 0x227438e42a184fa 0x365438c8ddd0af2 0x75c0e282a1063a))) (q (q (w 0x9f441385cf0946 0xa860398019032a 0x115419885911831 0xa9600a80fb0312) (w 0x11643b7836d10b5 0xa843c580fb054a 0x6540f387f70906 0x17ca150c8230032)) (q (w 0x1dbc18b818f04fe 0x164c3dc82e11232 0x11340eb81c105ce 0x79c3fb827d0946) (w 0x164402e82e683af 0x2b5c1988793021e 0x6413f81730d5e 0x1dbc3c5801501f6))))) (q (q (q (q (w 0x16bc03981d706ba 0x1fdc411829d0542 0x640ca848303ce 0x75e105849080bb) (w 0x187464486d90ce2 0xf0c1b181c51b2e 0x60414480d10e12 0x6542e7805d09e2)) (q (w 0x17613e88270032 0x21b420b83171159 0x1d743aa8629117e 0x128c02a85fd0ac6) (w 0x21cc54381bc8303 0x4c6ee8c268417 0x23b430e818d0e2a 0x82c338871d14a6))) (q (q (w 0x1dbc0e081cd00ea 0x334413835d07fa 0x1fdc67e878b0302 0x120c2e785b901ee) (w 0x208c0778019032a 0xcc40f640cd80ba 0x38740c087f683db 0x26ac03a811302be)) (q (w 0x158c5d2811b012e 0x1e2c0b98055097e 0xd743b781ed089a 0x6243c5415f802a) (w 0x60600a835d0ede 0x2141f58dd901d5 0x1d440989ab0176 0x5cc0b081670226)))) (q (q (q (w 0x4a05dc0970236 0x3e403a80eb026a 0x3bc08d80bb01e6 0x2144e280dc8513) (w 0x45400d813f0132 0x2abc5d2822d0ac6 0x26040b982890652 0x1fdc1fe878b0382)) (q (w 0x1dbc0f6815f0302 0x208c07780cd06ba 0x640ca848300ba 0x29bc0cd40cd802a) (w 0x1b0411085830846 0x57e07b80fb0376 0x2a445098b130c2d 0x17f40e786710eba))) (q (q (w 0xff410581991186 0x1e2a0c0c4f1051a 0x209c0c087f702be 0xd642118c6282bf) (w 0x3dc07d84550376 0x33e435184908303 0x73433886fd1522 0x13c41fe820b039e)) (q (w 0x1fdc0c0878a8337 0x57c25184670336 0x17f20cdc8270b9e 0x55c17242898eaa) (w 0xc5c2a8810f027e 0xa24433883b1c82 0x227a0abc4a301ee 0x22fc433870d005a)))))))) (q (q (q (q (q (w 0x17f40e787550eae 0x1fdc14683fd0332 0x1540b9808b02ae 0x209c251844d0f16) (w 0x6541ae876f09e2 0xd4122402d8032 0x784089807501d6 0x86c0b98d75027e)) (q (w 0x5404480af0662 0x1d44a780ea806b 0x25c05d80f301f2 0x7042a88ba50236) (w 0x6243fb83fd07de 0xb43c58173006a 0x3340cd835d0ede 0x120c4138019032a))) (q (q (w 0xb60a1801500ba 0x1d7a01ac5630035 0x1a6c2b3405586ba 0x329c06987290be2) (w 0x139c271816b0802 0xfcc73a805480bb 0x120c016845d0c02 0x12f40f48188805b)) (q (w 0x2ee00a8173085a 0x52c18f8e990295 0xfd414b8822819b 0x181c3fb80f701f6) (w 0x64412814b18fa 0x50c01680cd0f16 0x50c01680cc81a7 0x116450d8cbc819b)))) (q (q (q (w 0x6407b80fb1b1a 0x1da2079c45d0972 0x55e01c809506ba 0x117425c84e518fa) (w 0x1e12079c17501e6 0x2b4726419981ee 0x11740798c7d0332 0xb40a580d3019a)) (q (w 0xa62016c1430906 0x264c17481ef024e 0x2e3c0fd833e819b 0x1aa4385875517f2) (w 0xa02069c9350d26 0x163c10b82e7047a 0x22460c8d75021e 0x9fc0c48ad70662))) (q (q (w 0xd74400877901f6 0x20d428981e702f6 0x29fa079c01508fe 0x14243bc81b5047a) (w 0xac29087b90dfe 0x164428282e707ae 0x3064252810f0022 0x2efc56b83310aca)) (q (w 0x5d425c81a701f6 0x14ca0ccc01509ea 0x265408a825f1a0a 0x24c1c28d0d02ce) (w 0x59e0ba84b901f2 0x4fc01b811301b9 0x158c045815d0022 0x2d140158da28023))))) (q (q (q (w 0xffc2b786811aea 0x4400d837f0132 0xc5c3bc8ce702ce 0x66440086150f72) (w 0x2604079883d09ea 0x9f40d384b902ea 0x1e5400a847f106a 0x120c0a1882b0023)) (q (w 0x22542f0402b805a 0x43431c8637117e 0x38457989cf06b6 0x21dc1d3813d0cce) (w 0x3aa01bc28d19fa 0x2d605a8b45186a 0x2760bc8099013a 0x45406e80870459))) (q (q (w 0xca46ba813f0226 0x27400d808b0366 0x540bc898119ce 0x1de472e8795010f) (w 0x20ac015848306ba 0x2d204ec02d0286 0x8b205ac1750972 0x44c08a8075017a)) (q (w 0xca400d808b027e 0x339c05a80970132 0x544c081750256 0x2661ae87788117) (w 0x2743ca808b8116 0x50c41584830056 0x2b805a 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,12281348129),(1,139104932773974),(2,9335119972062235893793),(3,66524144902182),(4,3173083187703512612868),(5,100615918157876),(7,123157517115446),(8,626472621581244269400661860393),(9,8560081975006121230376),(10,163),(11,119860593524871),(12,2040039),(13,14631420108),(14,8117414157133750100020),(16,4575337524112688324613),(17,102769025321356900671537184),(18,792375320804620980441615220740),(19,1044962122310983846),(20,68725315657781),(21,1139528911278546997),(22,136903626825781),(24,812120705626203512130515574802),(25,210569697656885),(26,1139541013222342862),(27,477438189041524768),(28,136904298946775),(29,136901613223976),(32,812177524770745469035511873575),(34,63478101567300584071481572227507609623),(35,18791063559),(36,125905154768936),(37,65894131807253458274287751),(38,9187442375658234634281),(39,972895730904850567),(40,824246153117728854),(41,53175408141029460405740483468774006837),(42,1294480),(43,15033565217),(44,1026908135946821732),(45,6510272544),(46,42540427884267460145512614434547884073),(47,8389435452),(49,2072663),(51,13909092758696317042692),(52,93702081674226838412795926),(54,4026867729),(55,125354191388688),(56,139104865665144),(58,80274080735272),(59,14648110940649995681796),(60,557073),(61,21475270701),(62,1026944425064693846),(63,37178380014216029816602668),(64,124829560836991301821677618),(65,68726591070263),(67,2821381865941978369049053296534181577497157672),(69,5132063717807126274363134871273512),(70,139103322218702),(71,56631157514281),(72,9445746396615620681873),(74,123709689569425),(76,16644178040),(77,574474002033436437680166797471),(79,229256362385485),(80,37782953514402599168942084),(81,103915527094324),(82,170427993726983),(83,130870832136713835574009888),(84,115465550994509232006275140),(85,7181353014),(86,1121522215793655848),(87,97318390079528),(88,96717976715815356159402016),(89,95118829854760),(91,15386115922101539741749),(93,69521315270119999340273809),(94,7674624744819614875688),(96,155037179535383),(98,68726591119461),(99,202313361104933),(100,1139511322648936488),(101,16980353230),(102,5132024103120114798154685072195624),(103,8560118003803140194344),(104,56631627259949),(105,262474421784322899179404230709),(106,6510313489),(107,8412728729034420265060),(108,10000425012),(109,10000310324),(113,1015895),(115,767587811056431983827960102952),(117,9798992004),(118,1139536065151549495),(119,136904835899432),(120,128108608659496),(123,136901614297128),(126,968374534258720808),(127,107598309110354820305305604),(128,7139670653093488380734100601880580),(129,1153045214162165905),(133,12544925504538109886470),(135,1139540462862303411),(136,792313665255959400408278278185),(140,945858736152543379),(141,97318524297256),(142,136903559790678),(143,90718635196456),(144,101717106917416),(146,846777896962129972),(147,100617059360808),(148,127005338427432),(149,8523364123394603802664),(150,127005875298344),(151,262464748901864310168371920935),(153,125905692565544),(154,125905155432488),(155,100616522227752),(156,8560118009300832780328),(160,6912925751),(161,6510321717),(162,1135030263613931573),(163,53331683303456),(164,1867883),(165,138555176222816),(166,1026915284114505769),(167,1842040974185308206),(168,1139547610493493464),(169,6510313532),(170,981897982155620454),(171,9187491976835042295862),(172,37178380095291270349045836),(173,16913186940),(175,41376765163411805052878719539474767912),(177,1720544393519939637),(178,136351858475049),(180,549700390098369373137462763655),(184,794641),(189,136355080093737),(190,28991873094),(191,138555177050236),(192,5050869701976635827792741218951208),(193,8389042224),(194,8188166224),(195,128108541542441),(196,67103315912816914985115793),(197,8389042217),(199,15033679905),(202,139103656788064),(206,846777896961876020),(207,24698683437),(208,10773348923201055662084),(209,1008924526313136161),(210,101166680678452),(211,136351857418281),(212,101717039816745),(213,8560320698773867495464),(214,1824144772235837444),(215,8053940326),(216,436899746758787080),(217,62870599701049876713406504),(219,614075690251206363318582181928),(220,169328347742227),(221,124829560837025392051273831),(222,1860105407789449319),(223,207264720642101),(232,136353804320784),(233,9150242665829321605160),(234,1720571877149515823),(235,1022643653571264515631127035954),(236,56627600605192),(237,6913040471),(238,8449437548705657290792),(239,1040457421293019176),(241,4705987024999377424435598043922472),(242,27716804646),(245,25300492310),(246,1139536611417137192),(247,9335097462319832473640),(248,56631359037472),(249,7261365112529082190545011385663528),(250,18790817814),(253,3911115110478942519345),(254,67077121957926),(255,202315508719661),(256,22079569988),(257,1076457079575937169),(258,1031427681042202664),(259,9261265442881156563076),(260,9445872500154570506385),(261,15237983500608014311477),(262,126458937704550),(263,123159664599136),(264,846777896961998900),(265,68010120926460533521055879),(266,15100813328),(267,1044961022799282325),(268,1580821747216007212),(270,14611532742962956582972),(271,186922480312329),(272,22817841234),(273,633901773380108981307043995798),(274,8560118009300697546791),(275,68726389776454),(276,767615915334642638745739001860),(277,1126023616599310495),(278,102266259734690),(280,1657520382855127085),(282,117659958976566),(285,207264854704175),(287,136901614297140),(288,12544848947193272631388),(289,56494340011320367202136705047306887172),(290,554653963607405377578008191112),(291,8117414157132810461236),(293,1878034033922203674),(294,13577524293914598637676),(295,32038674289825143729610756),(296,74961665957369359581200516),(297,128462463042699176935047215),(298,70126146993212147130081332),(299,1031427681109983284),(300,7674624748119156465806),(301,846774597487591476),(304,1017933926738911284),(305,846777896022474804),(306,8120508433),(307,24696709161),(308,12282388532),(309,911220586890755697683055681568),(311,175925014896672),(315,841831266237002237098462330884),(319,76473302878758758077685905),(321,549703110365962472537952796814),(322,1153060608667181229),(323,12550823988),(330,544992183452082217),(331,1153058409173942312),(332,6789226073525979439254),(333,16980090932),(337,1153060609606778932),(340,70126147029240944149037108),(347,1139511873076502580),(349,1121496923536261172),(352,828762946817654836),(361,544756791260619565993913647237),(362,1531282153596895238),(364,1022418281489924148),(366,118208171499572),(374,77380587498732847335899188),(375,1139542110049198132),(378,4665486585927413501052801738653748),(384,968374535333134468),(385,76170739170731012766859318),(387,828762947891413044),(393,1031425481684066356),(403,855785096552194183),(404,139100905914530),(409,626473526762809309505466318900),(421,8389435484),(422,126458199482470),(423,139100570148916),(430,17),(431,262460819782225059435908317188),(432,14500672110894157807622),(435,15302492357),(436,13691822212),(445,70126147164345635039248436),(449,66525151658025),(451,49183971407716159712440243665362034706),(452,126457663250566),(454,10000318516),(455,9335065899184054960180),(458,153935319212039),(464,1612475590488326182),(466,1837526928123871308),(471,932334193106534532),(473,84628718488134521171927072),(475,6912983127),(476,208930027315277),(480,37480722248671019294900268),(487,12544263408314019799046),(490,911155908990462423599514525744),(492,2621457),(499,139103255052384),(500,14093789896760652841004),(503,59380742283365),(504,7637744768020833730696),(505,9445746396616225120401),(507,67626877771814),(508,6912663590),(509,125358687854692),(510,56628540252198),(518,24696946767),(521,6912925713),(523,102770058924569955711860789),(546,115465993135334473008111664),(568,1819630178432098336),(570,8302021208908934291598),(612,15101305038),(633,213861857525859),(635,1126026365982359730),(638,228705666981956),(640,67102098400679855119319182),(643,125358687567913),(655,563017030409273421),(659,59380406550569),(664,9335174021313803772049),(676,262474118076930293647676858374),(679,180326282944580),(687,37783433323425291303231529),(688,37480722248663321169739820),(694,138554371571884),(703,18790932487),(710,9150598493085333971064),(736,208915598639163),(746,1711543788650840109),(749,229254953140260),(774,8560329705974398378119),(775,216055242866692),(777,8389361717),(778,32989040255024),(780,224868918812704),(782,1751958533056086060),(783,115456991043142465249198124),(788,3547445),(797,3449113),(799,3514649),(800,3547417),(801,1612459097813606447),(802,3350811),(806,9445746397711977652305),(808,3252519),(813,3449129),(816,3547433),(819,1783483730447679532),(820,1824016129241759820),(821,1819512527466643500),(822,1842030525603495980),(823,218259904036963),(825,27985223716),(830,247724370536218646),(837,37480611392548597437677612),(845,3547457),(849,3318109),(854,3481929),(855,67102135271651103913197713),(857,13577362137386958168112),(858,3318111),(888,3514721),(892,180325276221445),(897,3481957),(899,9445746397714998403232),(902,3449191),(903,3481959),(913,3481969),(919,66524480405536),(923,68727597662268),(924,2793566),(929,1117012568181407864),(931,436900847075794976),(932,68725785681975),(949,180241),(978,68726255222832),(987,139103657795686),(998,8120664096),(1014,25638371420),(1023,32038674289823494663495684),(1026,991249),(1031,2941053),(1038,68727597736033),(1044,3088509),(1063,8389402677),(1067,25636610142),(1073,25636356179),(1075,3416421),(1077,22078996488),(1078,169328817659957),(1081,3383607),(1084,3416445),(1086,21475631121),(1095,170427993726998),(1097,22817767511),(1098,3383679),(1101,56630687752233),(1103,196819494412358),(1105,2629753),(1106,544988887534764064),(1109,32040076422541273759072332),(1111,3137889),(1117,102763269937208102918701134),(1119,3416405),(1124,3449173),(1128,436899746759082016),(1129,1603336999258103813),(1131,3129469),(1133,3137857),(1134,8120565792),(1135,8389001248),(1140,10330721647072387530757),(1145,66526963810336),(1146,32039854985043497118449708),(1167,2293777),(1171,3383655),(1183,1126021967399051411),(1187,391851654515187765),(1200,202314233544749),(1202,6308945942),(1203,549490837424848966),(1204,21475328017),(1205,3449161),(1208,549490835277103142),(1209,3911083585281550499844),(1210,1711498158918287452),(1213,6936818032816711434380),(1216,139102919516319),(1217,18790817824),(1220,21475172384),(1223,170427993727014),(1229,9298203974172413665476),(1237,67707446749699107198189704),(1239,8389099568),(1240,8191322758108935544991),(1242,208915598712924),(1243,22817824836),(1246,8389435489),(1248,68726389776471),(1251,193520556802080),(1252,23623114844),(1253,563017030878855200),(1255,26642366473),(1257,8486511133005321789481),(1259,208915598884909),(1262,3514697),(1264,196819494264902),(1266,180325276237865),(1267,9150593988936689303702),(1269,22817841244),(1272,9335174021314206433439),(1279,125356539945014),(1280,3911173663870832648210),(1282,50582098542600),(1287,68726389522470),(1289,3547447),(1299,1603349094557589572),(1301,27716804678),(1312,27985150020),(1314,26391030841376),(1315,66525822763076),(1317,162730942472230),(1318,8389435440),(1321,20670013493),(1328,187472101801992),(1334,9150553435095270719608),(1336,2941257),(1337,1031448570488528965),(1339,8120967209),(1340,37782842991578438326140972),(1344,563016477431955488),(1348,102762605831893554693193732),(1351,56631627276329),(1365,8389599326),(1368,126458199326803),(1373,66525017374773),(1375,24696938593),(1378,1950115267191676969),(1384,196819494412326),(1386,202316515500080),(1387,67102172214685994126139542),(1388,1333157302144147492),(1399,138553766936645),(1401,218256749289476),(1415,6510305312),(1417,20804198419),(1418,544961945942654984),(1419,3383355),(1420,193520556793888),(1425,162730942472228),(1426,162738794266665),(1430,180326685605929),(1432,24696946735),(1433,193520556679200),(1434,8120434696),(1435,3137817),(1438,633900261816965561004399517841),(1439,208915598712892),(1443,3129451),(1446,1720545485649223727),(1449,8120508448),(1455,1612345298024325127),(1456,13209309965288424726560),(1457,153934379614213),(1461,25636356155),(1464,8120434710),(1468,186923150925843),(1470,1333121018260430853),(1472,544961945942671368),(1473,139103657705574),(1475,7932955736241568268447),(1479,3129403),(1481,175930249535520),(1484,3221561376),(1489,1139547059999326328),(1491,8389435445),(1493,436900847076114500),(1496,968375087236694163),(1502,3383418),(1508,14462706768234515324934),(1512,1135007168165814326),(1513,794665),(1515,626461136084909589234153734276),(1517,102762605809384903076855884),(1523,53198639737299335484866695),(1525,21475328041),(1530,1878069771003273284),(1531,51509735027116656698627264127892078596),(1532,13209345994085242626116),(1534,512564606734553706001419346056),(1539,8120967260),(1542,1139547610023657656),(1543,66524480348192),(1546,196819494387791),(1559,22012264465),(1566,1024121),(1568,68723168133158),(1569,67077121957929),(1570,202315508588581),(1571,210014841528342),(1575,68726255165481),(1588,105016045478050),(1589,4501446951832616607794),(1591,237502900961340),(1592,549495785965469766),(1595,8302034751047790231645),(1598,8389058613),(1600,8523395679382683246727),(1602,486444291670540356),(1606,1153060607593439420),(1613,170430141227061),(1615,3014673),(1619,24696717353),(1628,111230510583068039596974113),(1629,1613965),(1649,169328347848749),(1651,9150598490336890331256),(1655,196819494387799),(1656,196819494412375),(1657,1441321209106374688),(1660,195719848542285),(1662,3691421741),(1663,1139548160517742780),(1664,202315508604967),(1669,9445746397715736690721),(1671,32040039493016630860300332),(1673,3088478),(1677,491537),(1678,30829305680793252013326340),(1685,762601289891174015509872132102),(1686,3129595),(1687,1139547610023649464),(1688,66524480274449),(1698,207266130001999),(1706,22817767429),(1709,10920927384338698674184),(1714,6913007703),(1715,3383421),(1718,463909247747694630),(1719,27985420389),(1723,13691822229),(1724,2531453),(1725,21475860525),(1729,180326685524009),(1730,109409527963689),(1736,6509953056),(1737,68727597703228),(1746,68726255444028),(1759,991319),(1770,169328347815977),(1772,59847953106111429574983815),(1774,13429788191944442880044),(1775,1783494179029753934),(1788,76170886956420413485514912),(1793,7231862348606625349765),(1801,53199193144132843315757192),(1806,860288145685758111),(1813,47832446976019),(1814,6510272567),(1817,8120885303),(1825,9150409306713055330424),(1829,1044962122310992038),(1833,26391030824977),(1834,9445872502353861918882),(1835,8389402711),(1839,209460656488470),(1853,25636380751),(1854,194069976580101),(1856,37782843000590586591289390),(1857,9335169523762027266236),(1863,1396182408629723183),(1865,139102583701558),(1868,8389099561),(1881,22817767443)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2696031 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0xb9c6bb85211335 0x164c09d80930712 0x45c23a89b10b1e 0x24420d842d0456) (w 0x1b43bc8ce70112 0x3ec2748ad70532 0x20d418f84b902ea 0x20043ca8849189e)) (q (w 0x69c301827d0c2a 0xc7c0a1882b0906 0x1b6016802b1092 0x4ec05d80f1042d) (w 0x2bc04481330b1e 0x624216822b022e 0x31f43bc880119ce 0x13a45d38d1b106a))) (q (q (w 0x20ac24184b902ea 0x1b4424831f0286 0x54016802b0c06 0x384a015c02d0f2a) (w 0x2cdc5c7402d8236 0x2761ad86f880db 0x280205ac3710961 0x9205dc429084e)) (q (w 0x34aa012c88f01ca 0x43401f8b790b16 0x2344083843713d6 0x1bac3208629117e) (w 0xac20889c90dea 0xd201fc82b02de 0x100c088403586fe 0x190434c86f5099e)))) (q (q (q (w 0x1cc3a3810d0c7e 0x20ac015816f1082 0x80404e403f807e 0x5411640dd86b6) (w 0x44600a832881e7 0xeba051c0150145 0x541994115802a 0x46e00a8e1c822f)) (q (w 0x1aba09ec0151ca9 0x540c44143802a 0x59e00a8c6882bb 0x26200ac01503c5) (w 0x127425c808b010e 0x22543f64087807e 0x22e31c8637117e 0x2122043c0870f29))) (q (q (w 0xac04380998c26 0xfc24e8010810f 0x460158099010e 0xb4088897b01e5) (w 0x2bc0598244807f 0x214016803f0222 0x116c1428142807f 0x88c065837f097e)) (q (w 0x2c4431408784fe 0x22fc44a8b47086e 0x1bd437586e90d36 0x104446884cf06a6) (w 0x46c066409982de 0x3bc07b81a3015f 0x2e3c680866c8163 0x225439183a515a2))))) (q (q (q (q (w 0x1b1c25584a7124e 0x10444f58bab0d82 0x3ec05740b386b2 0x3360158098815f) (w 0x1fdc07b80af0f15 0x644128827006e 0x2be22e882301de 0x18a45898a5317ed)) (q (w 0x5f2088c28d1426 0x73408886cb079e 0x1fdc1fe8cfd039e 0x209c057818f0162) (w 0x11744118019104a 0x33f4129807e815f 0x1fdc52985f9051a 0x2c45098629112a))) (q (q (w 0x1b2c36086c7031e 0x10ec2058405140a 0x2bc1ad80dd00d6 0x1dbc413882303da) (w 0x117400c882506ba 0xdc5b0812e80ff 0xde44f8ad101a2 0x17f445585c30bf1)) (q (w 0x1ab43818bf919f2 0x1b043638927112a 0x1fc1ac84f10876 0x10f40668827104a) (w 0x4422e80190056 0x334309882c80ff 0x1fc008845d0056 0x7140ea81f680ff)))) (q (q (q (w 0x2c6530843a815f 0x292c6ea8a530485 0x198431488bf03ea 0x329c394871f0c82) (w 0x209441380dd04fa 0x10da068c01908ba 0x18dc45f892713c2 0x2814086838b0c72)) (q (w 0x160c2c38c708223 0x5f621d84370716 0x22ac36085c31779 0x5f20c4c43d17b6) (w 0x102c20281890e72 0x264412882701a2 0x279204cc01908ba 0x22fc35684370176))) (q (q (w 0x1cc05886390c7a 0x2d7c53880308163 0xb542c3842706ee 0x35b2018c43716f2) (w 0x10ec16a838b0396 0x26403f40bb880a 0x61203fc0110056 0x45204cc5430a8e)) (q (w 0x10a469540d1809e 0x19c4360843b086e 0xa34045820b0afe 0x3dc0a887f7104a) (w 0x6427c80ad01de 0x45600c81948117 0x27ac41185310ee1 0x82c34886c107b2)))))) (q (q (q (q (q (w 0x55c104876882fb 0x1fdc4ff860100f2 0x1e6045811502fa 0x249c0c78a53006d) (w 0x1b040c0869b0c52 0x57c4f584a30d96 0x3dc0558c0d1046 0x22c08a8079058a)) (q (w 0x1fc066802b087a 0xd2c41740378022 0x22e309814a80f3 0x4406680370056) (w 0x45607b80ac806f 0xe820abc0fb0f15 0x2b140e486cb0e26 0x5f60de86c082bf))) (q (q (w 0x161c65380810e39 0x10dc05d858b0b06 0x1fdc13e815702fa 0x64412882702be) (w 0x2ee16281a88103 0x4420abc0190f6d 0xc2088c4011a16 0x1c7c0fa83df117e)) (q (w 0x17465380b1011a 0xfca018c0730222 0x12e425b8055011a 0x2ac30080190062) (w 0x303405d8157087a 0x20401c80110056 0xac03f80cd006e 0x334015808b0022)))) (q (q (q (w 0x213c41f40118022 0xde425789668057 0xde071881e8063 0x40c2c640558022) (w 0x346c4158779167a 0x180c241884f08c2 0x4418f87950b9e 0x70c33e405d80aa)) (q (w 0x184a03fc27101d2 0x14b202ac05500ba 0x17627a812d01e2 0xba2040ce5f167d) (w 0x1d6446b408b826e 0x2c646d88d6811b 0x38c05dc0031041 0x40e0088055019b))) (q (q (w 0x17c40b411198fa 0x15400887f5022a 0x213c40a405f863e 0xae015882482af) (w 0x208c4a381150289 0xac18f83731aca 0x117c5d380190b9e 0x44081815700aa)) (q (w 0xe62015c1030316 0x704507414590d6 0x50c0288135019e 0xdc40a28061017a) (w 0x2cdc0844145880a 0x377c45589cf10ae 0x184c243848f028a 0xa446bc82aa828b))))) (q (q (q (q (w 0x34a0a2c31f028a 0x85c28884ef06a2 0x44c09f813b0492 0x4cc04480bd00ea) (w 0x1e240a280df0286 0x3dc14b84d109be 0x5e408887f500be 0x123c243876d01de)) (q (w 0x184c68d88170906 0xc7c01584c5174e 0x6440c881b0206 0x1fea008c01100aa) (w 0x7ec4d740298052 0x377c3378c6b051e 0x123c212831f095e 0x16f45d38613090e))) (q (q (w 0x17ec019851080bf 0x1d4089813f0492 0x50c0998089017a 0x16f402f896501be) (w 0x4542da84d109be 0x854077802901ee 0x346c3c7882f0ee6 0xc7c00c8839174e)) (q (w 0x33ba014c6130906 0xaac04685890e1e 0x154014831f1af2 0x4600881030056) (w 0xd0c13985750081 0xa610e8651141e 0x4413e81830205 0x199c2a480768023)))) (q (q (q (w 0xce3e680108057 0xd145a680a50a91 0x284c34d898f168e 0x168c39988950e7e) (w 0xc7418c816f0022 0xf52019c16f0066 0x3a3c2fe8d0108de 0xaac18c85490bf2)) (q (w 0x326c4c780a500f6 0x1a6c1468033104e 0x225439f86291426 0x168c39d87230e66) (w 0x2afc02940338022 0x18a43208a130d36 0x168c39d87230e7e 0x8cc4b040418022))) (q (q (w 0x2054231820a80a7 0x1ccc2ce80411c66 0xce00880330b46 0x190403280470731) (w 0x10639e89dd0e7e 0x1a6c603826b11e5 0x167c39d87230e7e 0x1c8c55f816f0022)) (q (w 0x11e008859f0e76 0x120c411802d0279 0x3ac0d68221010a 0x4ac0b980bf0186) (w 0x1dbc030806b0012 0x247c020810d020e 0x1cd445f873f0c82 0x441f3859f0f16))))))) (q (q (q (q (q (q (w 0x2cd4213821e80ab 0x154202840b0cd2 0x167c39a88bf104e 0x57202ac0630022) (w 0x17404d84a30406 0x5cc55580f109ea 0x2cfc136876f1046 0x20b418f8a8112d2)) (q (w 0x209c238878b00aa 0x1674304873510f2 0x167c39f812d0d36 0x11c01987f70022) (w 0x17607d808680ab 0xf9c02e80b71045 0x442cf8735117e 0x18e414882c80bf))) (q (q (w 0x1540c7805700be 0x1fdc2ce88250c12 0x44023859f0066 0x3ec23181bc80ab) (w 0x167c399859d07ce 0x167c03180110f16 0x11c3fb80550022 0x3ec4f340338066)) (q (w 0x4453b8032808f 0x15e5a9801080ab 0x1fdc44780e100cd 0x356c0c9882300ba) (w 0x63c13e86091646 0x2094132876f00ae 0x1cfc3308a130b3a 0xf9c01980730b4a)))) (q (q (q (w 0x15e0088055105a 0x7d406f81a70375 0x15c14a87f708c6 0x19042ce882d07ce) (w 0xcc2d287330e7e 0x4461e801100aa 0x9647480248067 0x1560ff8c45055d)) (q (w 0x15e202840b04ed 0x1904509869b0049 0x96008859f0e7e 0x192c27986a303ad) (w 0x8841e181a10c8e 0x6e42148eb30872 0x27402080090522 0x22fc39f86290e66))) (q (q (w 0x167c39e89dd0e6a 0x1ac02b40098022 0x434679800900ca 0x18a4320869b16e2) (w 0x167c39a88bf0e7e 0x1314012c0250022 0x101454440578066 0x1c0df8cf91a02)) (q (w 0x15fc18e802b0452 0x284c146886d0042 0x1cd443388bf0c82 0x18a4529873b0e46) (w 0x1e008859f0e7e 0x177c0c68cb9055d 0x13d407884170a1a 0x218a010c35113fe))))) (q (q (q (q (w 0x10e421d833d0d66 0x58a015c0111576 0x3c4202850d17b6 0xd4c4ff802109ea) (w 0x254274802b06a2 0x1da424e89810972 0x18a426287fb0f0a 0x225439a88bf0e7e)) (q (w 0x167c39d87230e66 0x1c0b6816b0022 0x77c01a84168043 0x1cfc31484f501e2) (w 0x2f201ac735117e 0xd43b8815d012a 0x2f5a02ec4b91302 0x10b42e3893f026a))) (q (q (w 0x14341bf83ab0966 0x3c40ef80350c1a 0xd6402e878d09ea 0x1edc008859f06a2) (w 0x42c08480610056 0x131402080550012 0x22fc39f86290c82 0x1c8c39988950e6a)) (q (w 0x5b4008859f0e76 0x344a004c021000e 0x24202840b17b6 0x167c39a88bf098a) (w 0x9c0ae40098022 0x200c27a80f1025a 0xac00384b915de 0x2441f87970ef6)))) (q (q (q (w 0x225439a88bf098a 0x167c39d87230e66 0xcc02b816d0022 0x13d40788416800f) (w 0xac002835907f6 0x1c40c8821004a 0x1cfc3148033098a 0x1ccc44a8735117e)) (q (w 0x442cf873b0e46 0x131402281f4800b 0x2d1c39a88bf0c82 0x1c8c1338733112a) (w 0x9f43308a4b0e76 0x14008859f0e7e 0x167c3998895168e 0x42002c0110066))) (q (q (w 0x160028007987a 0x101420581590bf9 0x1ccc44a823b0bf2 0x338c06382ae8013) (w 0x28ac2e180b48043 0x1462012c8950bf2 0x92013c517025e 0x2e3c2fe866b0d6a)) (q (w 0x167c0048733112a 0x82004c011098a 0x1cfc314800900a6 0x442cf873b0e46) (w 0x22545a380050066 0x38c008859f0e66 0x8344124005800e 0x2608d8b86800f)))))) (q (q (q (q (q (w 0x46417281270675 0x4614f842f1762 0x125c16a83df002d 0x5e01e8483093e) (w 0x86079800504c1 0x1ccc0f580df0379 0x1401d80ac8057 0x1401d82968067)) (q (w 0x10604a84e4806b 0x4e40678167064d 0x11600281370242 0x14e62181c907ed) (w 0x8e26784ab0045 0x36c00d84bf04a1 0x3a0c64682ed0ac6 0x1416e89810536))) (q (q (w 0x8cc245861e8037 0x8c4524055800a 0xd141a08e8f00aa 0x284c34d816f168e) (w 0x1cd445f873f0c82 0x1cf43788733112a 0x3e00780238b46 0xe5416a4055898a)) (q (w 0xfe01f80ea80af 0x90202ecb190765 0x17e45f887912ea 0x122c424801b0f29) (w 0x207c26286090906 0x2d8c08040639c5a 0x18ec3788b131cf6 0x1a6401e8873112a)))) (q (q (q (w 0x2c3c12b86910d2a 0x5bc13e8165068a 0x1402a88011082 0x19e02a879480cb) (w 0xb44d5808501a1 0xbec13680f3012e 0xd040ff8323068a 0x2bcc0f681730d1a)) (q (w 0x6c4083877900c2 0x1044262846301aa 0x38c40f82dd1092 0x190434d816f1cfa) (w 0x272437787230dea 0x20040338063000a 0xb600280550092 0xb4424829b00c9))) (q (q (w 0x20a016c00500aa 0x154400802d1082 0x15612a8262805b 0x1d2c32088c900ad) (w 0x17202bc5d718de 0x1a6431d86f11666 0x15202ec16f0d2a 0x7240f24055800a)) (q (w 0xec077805480c3 0x181a02ac0050092 0x1426280638536 0xec07780550b6a) (w 0xb65e98005005a 0x492031c00500c5 0x140d24065800a 0x1ae002821080cf))))) (q (q (q (q (w 0x98a03bc00504b5 0x14134407b800a 0x2260028286810f 0xa8a046c0050535) (w 0x1415b4097800a 0x28e00280a28137 0xb62052c0050575 0x1416e40ad800a)) (q (w 0x2de002868a816b 0xbd205ec00505dd 0x140ce40bf800a 0x31e00283128187) (w 0xb02067c005022d 0x141a740d1800a 0x356002837a81a7 0xc1a06dc005071d))) (q (q (w 0x1406c40f7800a 0x406002823e81b3 0x91a081c0050719 0x140504107800a) (w 0x42e00282a88143 0xea086c0050355 0x14024403b800a 0x2e002800a8093)) (q (w 0x72088c005023d 0x14000401d800a 0x44e00281208003 0x77208ac0050409) (w 0x140734117800a 0x32600280c881cf 0x95a07ec00501f9 0x21e42ea4005800a)))) (q (q (q (w 0x1d743aa869b014e 0x17a053c5bd11ae 0x165c086405f890e 0x12406d80771976) (w 0x34b467f40db811a 0xca08cc08d0ac6 0x1664640411f88ba 0x48603d80650206)) (q (w 0x170c0cf8ad50781 0x1a4438e8ca70af2 0x9f4030808f1886 0x70c11b80b680c3) (w 0xfa047cb81162a 0x3c40958075042e 0x209405a817309ea 0x2014015878b0ede))) (q (q (w 0xb42ce85a308c6 0x23402a402b8092 0xae016802b1056 0x6c04680170009) (w 0x1cd40c6818f117e 0x5942cf8b1511ba 0x209400c882b0c12 0x13e413e807300c2)) (q (w 0xb4416802b104e 0x16d200dcc3d002f 0x154077803b00c6 0xae016801b1056) (w 0x20ac00c8c431049 0x5c2de802b0036 0xb41078017805a 0x20ac22f80328037)))))))) (q (q (q (q (q (q (q (w 0x6e00b802d0036 0x36fc415801913a5 0xb400b88150036 0x15dc6ee8434802f) (w 0x187420583530e2a 0x170c1b881cd11ea 0x17e451581e50b06 0x22fc39f869b033e)) (q (w 0x2e3c39d87230e6a 0x6e2d08733112a 0x6a015c03b1a5d 0x225427c8c3d168e) (w 0x1b8200dc5a70e66 0xf9445584b106c2 0x16042c185c30a2e 0x17e458985fd01ca))) (q (q (w 0x22fc39f8a13188e 0x1ccc44a89270e6a 0x235c003403f8b4e 0x169c3998895005a) (w 0xf7c45d40638036 0x21044c081190e86 0x21242fc85c30b06 0x5c08f802d0f2a)) (q (w 0x67c10c411980c6 0x249c01287230c86 0x1b04363869b1426 0x2e3c2fe81190d96) (w 0x20f4420843d005a 0x960318017023e 0x1d407581690425 0x260405a810701ce)))) (q (q (q (w 0x5dc25c849d011a 0x284c1ec87790f2a 0x2124012875d0d36 0x9600b811f00c6) (w 0x92c32280c10591 0x23d41d282930636 0xe4c2778a728183 0x10141b88c15081a)) (q (w 0x1c8c3ab870d12d6 0x121c16a40e78eb2 0x67c1dc80e70182 0x284c45f88790e46) (w 0x1d640e681cf0d36 0x17e40fe875d0eaa 0x20f401285bd1082 0x5c08f804900c6))) (q (q (w 0x3cc0448076804b 0x7ac5c787fe80c7 0x1cfc34d8b31033e 0x1cec3918733112a) (w 0x167c3998895168e 0xf4c1b4801f0aa2 0x3c408680490a16 0x55200fc02509ea)) (q (w 0x14b41bf81290042 0x18a010c5130a56 0x4a031c0bd0252 0x840318e4b04ba) (w 0x47c00f884903de 0xf4c1b4802f042e 0x43400b80490a16 0x4e01284f501e2))))) (q (q (q (q (w 0x392c14581c11881 0x173c2b6821b01aa 0x142c08683d30026 0x9427a80f1042e) (w 0x14c00340138092 0x212200fc013005a 0x48c03540218296 0x16640b085010172)) (q (w 0x254640809301f2 0x1625c8981000a 0x71c5b586b305a9 0x1cc5258267011e) (w 0x22543918beb168e 0x1cec34d8661117e 0x169c39f87350e66 0x96009827d005a))) (q (q (w 0x140c68e530ef1 0x594046812102ea 0x4c13e87950972 0x9401080170032) (w 0x15f200fc01f005a 0x3840844025880a 0x18e61e801e805f 0x70c1af8a791aa9)) (q (w 0x35ec0178a4b004a 0x18dc32b86c10e3a 0x1cc13e8d670d22 0xbc18d89ae805f) (w 0x16f46218063035e 0x4e009827d003e 0x7e0ad80cd00e1 0x207a017c26d0449)))) (q (q (q (w 0x3a47154063823a 0x30f406d815a80d7 0x13d40788175042e 0x5c00d8789069a) (w 0x6e6df80490026 0x139c0e884190991 0x1dac0ba84a309d6 0x3a423087490c06)) (q (w 0x207c3ca807102b6 0x4c00b801b00e3 0x26bc01783f88037 0xbe01d859d00c6) (w 0x6cc65d81310215 0x5043c787730146 0xbc07480490ed6 0x180427084df02b6))) (q (q (w 0x15418b80350066 0x6c00c80ef0076 0x6e00980170092 0x30f416a8445011d) (w 0x1c8c0e38beb04ce 0x2e0434d88bf112a 0x1cfc39a87330e76 0x206c40f85a704fa)) (q (w 0x6c0398013005a 0xbc6df8070805f 0x18a00bc013002e 0x2e0a017c59d009a) (w 0x6427c815b00c2 0xce009801b002e 0xd7c247840b01b9 0x19f4740831b0642)))))) (q (q (q (q (q (w 0x9f43a48e9900d6 0x226c41c80e900fe 0x5c00c802f0066 0x2b2009c0130036) (w 0x12a00bc1b30262 0x41c07580f902d2 0x2604046849d012a 0x5dc25c80b500ea)) (q (w 0x1da461e88030037 0x169439d8723193e 0x1fdc08f88010f0a 0x17a017c013005a) (w 0x8e447a85610b86 0x2c542bc840b031a 0x9f45c78267194e 0x16740bd87fd09f2))) (q (q (w 0x1cec39187350a26 0x1ccc4938895015e 0x168c39f866100e6 0x200a019c013005e) (w 0x1704050403593e2 0x100427284831aaa 0x7e46538579038a 0x22fc43c87231496)) (q (w 0x1d743aa87590cc2 0x9f425c807311ae 0x200422e803502ea 0x1e1425c802f0066) (w 0xce01680130fee 0x5dc0b2808d0009 0xbc13287690f0a 0xcc3fd80191002)))) (q (q (q (w 0x1601680130fee 0x20040028c3d1005 0x4c01987fb0032 0x37e400b8768800b) (w 0x137c3c284130146 0x16e42da84e109b2 0x124077803b00aa 0x1fec3fa8e930fee)) (q (w 0x1411a88010032 0x343a00bc013005a 0xc8418d81c5013e 0x17e474c81d90eaa) (w 0x1ff403983b70b7a 0x200400c87fb003e 0x143fa8017046a 0x23442440058026))) (q (q (w 0x1f32009c005022a 0x140008115062e 0x5409380a2802f 0x21c00b801301de) (w 0x1408a81130092 0x207c02d882a8027 0x31c06c80ea802b 0x140898117010e)) (q (w 0x5a00fc045002f 0x83a00bc00501fa 0x1408a83171b26 0x400a8013002e) (w 0x2cf200ac017000a 0x2aac24187890946 0x180c69887370eda 0x408a83171b7e))))) (q (q (q (q (w 0x4c2e78017000a 0xcdc0db4013802a 0x1e5406380a30206 0x4540898117010e) (w 0x7a009c013000a 0x454024801301de 0x45cc4013800a 0x4c13e8013000a)) (q (w 0x4e13e88de800b 0x2a200ac33d070d 0x10ec1ac88670906 0x235c416808d002f) (w 0x2254007882306b2 0x168c39a8733117e 0xd7c4b8400f800a 0x17040cb858b0852))) (q (q (w 0x22fc43c85db086a 0x16f41ac88570eaa 0x13344578b6a803f 0x25c0838206805b) (w 0x214075402f811a 0xbc5d1804f07e2 0x74c0b9802d0946 0x9e41398779016e)) (q (w 0xd141a0887d04da 0x51c3ca805d016a 0x26f420886091092 0x200441a884108c6) (w 0x2f4c002882b02de 0x46a007c00f1056 0xb94075802d80ce 0x44c04380fb016a)))) (q (q (q (w 0x20743c6402f81fa 0x2f4c01780050016 0x26c075400b801e 0xbc3c5403381a6) (w 0x64456c8008806b 0x26043822f04ea 0x2aac00080b7181d 0x208c5b5878b0012)) (q (w 0x9bc39988950cc2 0x168c39f869b0002 0x36140234009800a 0x128c3c580051046) (w 0xd416280ab0012 0x1e52004c00f0016 0x244158bd3005e 0x20740ad4009801e))) (q (q (w 0x207c01188148017 0x144045400f8012 0x32404d80330236 0x1fd45e9800b0226) (w 0x205c40a8789001e 0x260028009103e 0x40c075811100f5 0x311c1278ad48017)) (q (w 0x234a007cb8f0bfa 0x219c00785f90b02 0x1c8c39988950e6a 0x234a007c5a10e76) (w 0x1e32011c363136e 0xbc3c64033800a 0x3440888300806b 0xec07e8103014a))))))) (q (q (q (q (q (q (w 0x7ec0368618808b 0x7c42aa8d91074a 0x20fc0b783ef161e 0x11e0028845106e) (w 0x26f400288310105 0xc0a023c019008e 0x11c5e887fb13fe 0x11e0028019008a)) (q (w 0x11c05d89bd102d 0x52a023c009000a 0x208c4138825018a 0x140048019008e) (w 0x1d40b98be6808f 0x1e343b8826d00b2 0x2c0b781711b22 0x1401d80d3011a))) (q (q (w 0x63433987548093 0x43c2dd80650bf2 0xfbc2a8804b8be6 0x2c5c374404d8906) (w 0x1340a989c7016e 0x10446c8809904f2 0x5bc2e783f9039a 0xec0238049011a)) (q (w 0x134059404f8012 0xd6464285550aae 0x13c402780ab0822 0x11c01d808d0092) (w 0xa0c6ec40498012 0x26ac1f583ed17fa 0x1d40b98093017e 0xd1407c877304da)))) (q (q (q (w 0x51c02e878f07b2 0x20e43fd816f0822 0x2c02280190092 0xc01d808d01a6) (w 0xfa2024c009008e 0x32c52083df0eaa 0x155c0e6804b0906 0xfbc1fc85510aaa)) (q (w 0x11404687f706b2 0x644128823104e 0xc02480050076 0x2f4c001c009008e) (w 0x3dc0e08a448077 0x4080878b01f6 0xc13e8a8f0fee 0x6401d88251046))) (q (q (w 0x2052001c0050012 0x38c001c0030076 0x2092004c0031cae 0x36fc415801903b6) (w 0x1400488230006 0x5b413d83448007 0x33c09684f68013 0x3ac21780f51762)) (q (w 0x44c07e80c90186 0x1e5a01dc005010e 0xea022c803005e 0xf844b9403b811a) (w 0x8c1108397165a 0x1d5c45f886712d6 0x1cc24788d70eaa 0x153c02b402386b2))))) (q (q (q (q (w 0x19643548015003e 0x3840118a410abe 0xd6405385bd01ca 0x21e42ea8068802b) (w 0x1d5434d8a130c82 0x16f400a88d70eba 0x7245e440159082 0x7e5be81f70c1e)) (q (w 0x44c536801101d5 0xda008c0fd0206 0x3b47494023887a 0x3b201bc17f000a) (w 0x14c4174047800a 0x2fd2024c0050ff2 0x235c0c287550716 0x6c3c6404b844e))) (q (q (w 0xc41b88050ee2 0x1c1c1b3404d800a 0x40c07581111c06 0x2d441f80750256) (w 0x5e43cb803f0972 0xc26286030ef6 0x1a027c00507b2 0x1ccc44a8b47007e)) (q (w 0x5a003c003098a 0x225439a88bf062e 0xb3200bc3590e66 0xe6c02181051a3a) (w 0x1cf44ee809d148e 0x168439f8a131626 0x289c2fc403f86b2 0xcfc139803f0aea)))) (q (q (q (w 0x144c1ac80170f9a 0x1cfc34d804f000e 0x22545a3873510ce 0x1e02685a10e66) (w 0x30bc3b4801b0f09 0x2774003880313fe 0x1400185a10e7a 0xe0c0e3801e800f)) (q (w 0x3c57780731496 0x1cfc50986611626 0x9f442288370b42 0x482007c005000e) (w 0x1e3403e8317164a 0x1cfc34d866117d6 0x9f400180490b4e 0x24c12c403f800a))) (q (q (w 0x4840758095029a 0x7600e81071302 0x1cfc34d801717d5 0x594007803f0b42) (w 0xf407f400f800e 0xc5c03d81030442 0x143fc816517d6 0x2df41338b23031a)) (q (w 0x198445f88670e46 0x1cfc39a873b0d36 0x3c05587f90b42 0x1e002800704fa) (w 0x3e3bc801b0f29 0xc262802107b2 0x30bc0074017800e 0x5c34a896b06b2)))))) (q (q (q (q (q (w 0xc2628021106a 0x72007c005000e 0xc5c0b584b9093a 0x2fac1a287950ef2) (w 0x20f413e80030012 0x360a004c00500a6 0x292c01281c7003e 0x25ac32d87231626)) (q (w 0x1a4434a869710e6 0x9f40b280730012 0x20d44008021001e 0x1400184c5000e) (w 0xb4a004cc3d000f 0x13a408180eb0836 0x12e409580b50122 0xd2c41e84830f2a))) (q (q (w 0xf643bc817907de 0x154c42085cf0c06 0x540028003106a 0x2441a88010162) (w 0x9a003c005000e 0x13c45b08231171e 0x2254493873510ce 0x168439d87230e66)) (q (w 0xb1401d80448013 0x3e00380011312 0x260c01d40159146 0x8400786950c76) (w 0x400184c5002a 0x1401a400f800e 0x35145988a78802b 0x275c00a8553136a)))) (q (q (q (w 0x1a6c43c87231726 0x168439f87350e76 0x1c16280ab0002 0x2c8a00ac00f0b7a) (w 0x19042bc8b630142 0x1cec391873f0cc2 0xc6c34d826f0b4a 0x9f42d2872f0e7e)) (q (w 0x3c0038001002a 0x44006800a802b 0x3f44e58317005e 0x154c2de80010226) (w 0x1932005c005106a 0x12e4293834b02ea 0x20d42a9800b0f2a 0x3c2e78603002a))) (q (q (w 0x1e0028003000e 0x5fc015818702a1 0x14001845d0032 0x3600281488017) (w 0xf643b880d70081 0x235c0ba875d0d36 0x14001807d0f1a 0x5d404a8c76801f)) (q (w 0x1e3c3b980790972 0x3405883d9018a 0xc22e80390032 0x3c00280070016) (w 0x2c001845d0072 0x11c4104007800e 0x207a005c0070006 0x36003800b187a))))) (q (q (q (q (w 0x3400c804b1031 0x205c00585bd0aa6 0x1c3fa8005000e 0xb9c06f8b708017) (w 0x1a6c0048819025a 0x2ec40f85a10e7e 0xb14003881b102e 0x2c0898001010e)) (q (w 0x3661e8009800a 0x293418d832103e5 0x18c278880f1396 0x242de8553001a) (w 0xb14003881b102e 0x141c002800b0002 0x38c003c005000e 0x2e6df80068013))) (q (q (w 0x2002006c9c1000d 0x1c21e800300e2 0xdc001400f8016 0x20ba008c007087a) (w 0x1400380190282 0xc6c0fd8a4c802b 0x12bc005800d035e 0x5e0038749095a)) (q (w 0x1e94040829303f5 0x147c25784ad002e 0x340d78ab10e92 0x1c21e80e9002a) (w 0x562de80190016 0x543fc89c10ff5 0x3c0088019000e 0x8c003400f800a)))) (q (q (q (w 0xb472140118016 0x4b417382e30f2a 0x35bc3858cf1107a 0x3c04380070226) (w 0x14008800b106a 0x446f8010802b 0x4600a827d001e 0x1e3c006c00d0011)) (q (w 0x5600880190066 0x93401485d11125 0x1b0438e805900ea 0x1dc434887450d4e) (w 0xdcc6b3817500de 0x3401888310826 0x542de82c50006 0x3c00084250012))) (q (q (w 0x3692001c005000e 0x1c7c1d28b31029e 0x35bc28f848709fa 0x20bc03c855306b2) (w 0x640058003035e 0x4421280090b7a 0x240098005000e 0xf0002)) (w 0x0 0x0 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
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
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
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
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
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
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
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
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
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
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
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
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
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
  intro h10 h12 h14 h15 h28 h31 h32 h33 h36 h42 h44 h52 h55 h56 h58 h59 h63 h64 h78 h96 h100 h106 h120 h122 h123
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
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2696031 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4062,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1023,Z2011,Z3302⟩,⟨Z247,(R u56 (R u32 Z1202 32) 56),Z2325,Z3575⟩,⟨(R Z560 u76 76),(R Z1470 u31 31),(R (R Z2565 u52 52) u58 58),Z3778⟩,⟨(R u21 (R u1 Z847 1) 21),Z1809,(R u57 Z2923 57),(R Z3963 u15 15)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4131,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1064 85),(R (R Z2062 u100 100) u120 120),Z3333⟩,⟨(R Z349 u69 69),(R u121 Z1280 121),(R Z2376 u106 106),Z3645⟩,⟨(R u78 Z698 78),(R u32 Z1515 32),Z2630,Z3828⟩,⟨Z906,(R u37 Z1880 37),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z3985⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4156,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1106 85),Z2188,Z3439⟩,⟨(R u1 Z417 1),(R Z1339 u122 122),(R Z2429 u127 127),Z3707⟩,⟨(R u78 Z722 78),(R (R u32 (R (R Z1629 u28 28) u31 31) 32) u64 64),Z2700,Z3866⟩,⟨Z936,(R u37 Z1908 37),(R u57 Z3112 57),Z4011⟩⟩,⟨⟨Z141,(R u85 Z1167 85),(R (R (R Z2273 u76 76) u100 100) u106 106),Z3515⟩,⟨(R u12 Z515 12),Z1384,Z2480,Z3752⟩,⟨Z772,(R u42 Z1730 42),Z2778,Z3898⟩,⟨Z972,(R u37 Z1959 37),Z3187,Z4037⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z4088,(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,Z1036,(R u36 Z2022 36),(R (R (R Z3315 u96 96) u120 120) u127 127)⟩,⟨(R u78 Z287 78),(R (R Z1232 u96 96) u120 120),(R u42 Z2340 42),Z3591⟩,⟨(R (R (R u12 (R Z589 u10 10) 12) u28 28) u44 44),(R u85 Z1482 85),(R Z2588 u122 122),Z3784⟩,⟨(R u85 (R u65 Z873 65) 85),(R Z1814 u100 100),(R u57 Z2927 57),(R Z3971 u15 15)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4136,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1069 85),(R u57 (R u42 Z2074 42) 57),Z3339⟩,⟨Z386,(R (R Z1310 u28 28) u58 58),(R u63 Z2388 63),Z3653⟩,⟨(R u78 Z706 78),(R u78 Z1536 78),Z2639,Z3832⟩,⟨Z922,(R u101 Z1890 101),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),Z3997⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4165,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1111 85),Z2198,Z3491⟩,⟨(R u65 Z437 65),(R (R (R Z1364 u28 28) u31 31) u59 59),(R (R Z2456 u44 44) u64 64),Z3713⟩,⟨Z757,(R u101 (R u65 Z1692 65) 101),(R u101 (R u85 Z2736 85) 101),Z3875⟩,⟨Z945,(R u101 Z1932 101),(R u121 Z3138 121),Z4017⟩⟩,⟨⟨(R u12 Z155 12),(R u85 Z1171 85),(R u37 Z2281 37),Z3522⟩,⟨(R u12 Z522 12),(R Z1392 u123 123),Z2485,Z3758⟩,⟨Z776,(R (R Z1760 u100 100) u106 106),Z2799,Z3902⟩,⟨Z982,(R Z1983 u55 55),Z3198,Z4043⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4098,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1040,(R u56 (R u36 Z2028 36) 56),Z3321⟩,⟨(R u78 Z293 78),(R u57 Z1245 57),(R Z2353 u14 14),Z3614⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R u85 Z1490 85),(R Z2593 u122 122),Z3791⟩,⟨Z896,(R u36 Z1831 36),(R u121 Z2940 121),(R Z3975 u15 15)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4142,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1077 21),(R u121 Z2109 121),Z3425⟩,⟨Z396,Z1316,(R Z2404 u15 15),Z3660⟩,⟨(R u78 Z714 78),(R u78 Z1546 78),(R Z2645 u123 123),Z3854⟩,⟨Z926,(R u101 Z1895 101),Z3098,Z4001⟩⟩,⟨⟨(R u65 Z118 65),(R u21 Z1130 21),Z2211,Z3501⟩,⟨(R u65 Z447 65),Z1369,Z2467,Z3719⟩,⟨Z763,Z1712,Z2753,Z3880⟩,⟨Z957,(R u101 Z1936 101),Z3178,Z4025⟩⟩,⟨⟨(R u36 Z160 36),(R u56 Z1189 56),(R u37 Z2291 37),Z3563⟩,⟨Z550,Z1429,(R u57 Z2490 57),Z3762⟩,⟨(R u32 Z797 32),(R u36 Z1771 36),(R (R Z2854 u120 120) u127 127),Z3910⟩,⟨Z990,(R u101 Z1988 101),(R Z3207 u122 122),Z4048⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4126,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 (R Z1059 u5 5) 21),Z2046,Z3327⟩,⟨Z335,(R u121 Z1268 121),Z2369,Z3618⟩,⟨(R u78 Z650 78),(R u32 Z1501 32),(R (R (R Z2616 u52 52) u55 55) u59 59),Z3817⟩,⟨Z901,(R (R (R u36 Z1843 36) u44 44) u52 52),(R u121 Z2944 121),Z3981⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4148,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1083 21),(R (R (R u42 (R Z2141 u10 10) 42) u44 44) u58 58),Z3433⟩,⟨Z403,Z1331,Z2415,Z3666⟩,⟨(R u78 Z718 78),(R (R Z1601 u96 96) u127 127),Z2682,Z3861⟩,⟨Z930,(R u101 (R Z1904 u69 69) 101),(R (R Z3102 u122 122) u123 123),Z4005⟩⟩,⟨⟨(R u65 Z128 65),(R u85 Z1157 85),(R Z2221 u123 123),Z3509⟩,⟨(R u78 Z491 78),Z1375,Z2473,Z3742⟩,⟨Z767,(R u42 (R u36 Z1726 36) 42),(R u56 Z2767 56),Z3884⟩,⟨Z968,(R u101 Z1940 101),(R Z3182 u64 64),Z4029⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),(R u56 (R u32 Z1197 32) 56),(R u101 Z2316 101),Z3569⟩,⟨Z556,(R (R Z1446 u76 76) u96 96),Z2541,Z3769⟩,⟨(R u78 Z818 78),Z1782,(R (R u56 (R (R Z2881 u52 52) u55 55) 56) u64 64),Z3915⟩,⟨(R (R Z1015 u28 28) u52 52),(R u101 Z1998 101),(R (R u63 (R (R (R Z3233 u31 31) u55 55) u59 59) 63) u64 64),Z4057⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4063,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1026,(R u36 Z2016 36),(R (R (R Z3312 u96 96) u120 120) u127 127)⟩,⟨(R (R Z271 u5 5) u14 14),Z1214,Z2329,Z3577⟩,⟨(R Z562 u76 76),(R u85 Z1475 85),(R (R Z2567 u52 52) u58 58),Z3780⟩,⟨(R u21 (R u1 Z849 1) 21),Z1810,(R u57 Z2924 57),(R Z3964 u15 15)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4133,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1065 85),Z2064,Z3335⟩,⟨(R Z352 u69 69),Z1282,Z2382,Z3649⟩,⟨(R u78 Z702 78),(R Z1525 u14 14),Z2632,Z3829⟩,⟨Z908,(R u37 Z1885 37),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z3986⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4157,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1107 85),(R (R Z2191 u44 44) u59 59),Z3447⟩,⟨(R u1 Z421 1),(R Z1340 u122 122),(R Z2432 u127 127),Z3708⟩,⟨(R u78 Z723 78),(R (R u32 (R Z1630 u31 31) 32) u64 64),(R u37 (R u21 Z2710 21) 37),Z3868⟩,⟨Z941,(R u37 Z1910 37),(R u63 (R u57 Z3117 57) 63),Z4012⟩⟩,⟨⟨(R u12 Z149 12),(R u85 Z1168 85),(R (R (R Z2275 u76 76) u100 100) u106 106),Z3517⟩,⟨(R u12 Z516 12),(R Z1389 u123 123),Z2482,Z3754⟩,⟨Z773,(R u42 Z1732 42),Z2796,Z3899⟩,⟨Z979,(R u37 Z1960 37),Z3188,Z4040⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4090,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1037,(R u56 (R u36 Z2023 36) 56),Z3317⟩,⟨(R u78 Z288 78),Z1235,(R u42 Z2341 42),Z3598⟩,⟨(R (R (R u12 Z590 12) u28 28) u44 44),(R u85 Z1484 85),(R Z2589 u122 122),Z3786⟩,⟨(R u85 (R u65 Z875 65) 85),(R u36 Z1819 36),(R u57 Z2928 57),(R Z3972 u15 15)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4138,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1073 85),(R u57 Z2080 57),Z3341⟩,⟨Z389,(R (R (R Z1311 u10 10) u28 28) u58 58),(R u63 Z2390 63),Z3654⟩,⟨(R u78 Z707 78),(R u78 Z1543 78),(R Z2641 u123 123),Z3833⟩,⟨Z923,(R u101 Z1891 101),Z3095,Z3998⟩⟩,⟨⟨(R u65 Z115 65),(R u85 Z1112 85),Z2201,Z3495⟩,⟨(R u65 Z440 65),(R (R Z1365 u28 28) u59 59),(R (R Z2458 u44 44) u64 64),Z3715⟩,⟨Z759,(R u101 (R u65 Z1698 65) 101),(R u101 (R u85 Z2742 85) 101),Z3876⟩,⟨Z946,(R u101 Z1933 101),(R u121 Z3150 121),Z4018⟩⟩,⟨⟨(R u36 (R u12 Z156 12) 36),Z1180,(R u37 Z2284 37),Z3524⟩,⟨Z528,(R Z1393 u123 123),Z2486,Z3759⟩,⟨Z777,(R (R Z1762 u100 100) u106 106),(R Z2802 u120 120),Z3905⟩,⟨Z983,(R u101 Z1985 101),Z3199,Z4044⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4100,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1041,(R u36 Z2029 36),Z3322⟩,⟨Z331,(R u57 Z1248 57),Z2358,Z3615⟩,⟨(R u78 Z645 78),(R u85 Z1493 85),Z2594,Z3792⟩,⟨Z897,(R (R (R u36 Z1839 36) u44 44) u52 52),(R u121 Z2941 121),(R Z3976 u15 15)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4143,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1078 21),(R Z2112 u106 106),Z3427⟩,⟨Z400,Z1322,Z2409,Z3661⟩,⟨(R u78 Z715 78),(R Z1548 u96 96),(R Z2646 u123 123),Z3858⟩,⟨Z927,(R u101 Z1896 101),(R (R Z3099 u122 122) u123 123),Z4002⟩⟩,⟨⟨(R u65 Z125 65),(R u21 Z1141 21),(R Z2217 u123 123),Z3505⟩,⟨(R u65 Z449 65),Z1370,Z2468,Z3721⟩,⟨Z764,(R u42 (R u36 Z1723 36) 42),(R u56 Z2764 56),Z3881⟩,⟨Z959,(R u101 Z1937 101),(R (R Z3179 u58 58) u64 64),Z4026⟩⟩,⟨⟨(R u36 (R u12 Z161 12) 36),(R u56 (R u32 Z1191 32) 56),(R u101 Z2304 101),Z3564⟩,⟨Z551,Z1435,(R Z2511 u33 33),Z3763⟩,⟨(R u78 Z805 78),(R u36 Z1773 36),(R (R Z2856 u120 120) u127 127),Z3911⟩,⟨(R (R Z1011 u28 28) u52 52),(R u101 Z1995 101),(R Z3209 u122 122),Z4052⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4127,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1060 85),Z2052,Z3328⟩,⟨Z343,(R u121 Z1271 121),(R u78 Z2370 78),Z3619⟩,⟨(R u78 Z651 78),(R u32 Z1504 32),(R (R Z2618 u52 52) u59 59),Z3823⟩,⟨Z903,(R (R (R u36 Z1844 36) u44 44) u52 52),(R (R (R u121 Z2945 121) u122 122) u123 123),Z3982⟩⟩,⟨⟨⟨Z87,Z4149,Z87,Z87⟩,(R u21 Z1085 21),(R (R (R u42 (R Z2143 u10 10) 42) u44 44) u58 58),Z3434⟩,⟨Z404,(R Z1336 u122 122),Z2417,Z3668⟩,⟨(R u78 Z719 78),(R (R Z1603 u96 96) u127 127),Z2688,Z3862⟩,⟨Z931,Z1905,Z3105,Z4006⟩⟩,⟨⟨(R u65 Z129 65),(R u85 Z1158 85),(R Z2222 u123 123),Z3510⟩,⟨(R u78 Z502 78),Z1378,Z2474,Z3746⟩,⟨Z769,(R u42 (R u36 Z1727 36) 42),(R u56 Z2768 56),Z3885⟩,⟨Z969,(R u101 Z1941 101),(R Z3183 u58 58),Z4031⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),(R u32 Z1199 32),(R u101 Z2317 101),Z3570⟩,⟨Z557,Z1447,Z2551,Z3774⟩,⟨Z830,Z1785,(R (R u56 (R Z2883 u55 55) 56) u64 64),Z3916⟩,⟨Z1017,(R u101 Z1999 101),(R (R u63 (R (R Z3234 u31 31) u59 59) 63) u64 64),Z4058⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4084,(R u1 Z10 1),(R u1 Z10 1)⟩,Z1027,(R u56 (R u36 Z2017 36) 56),(R (R Z3313 u96 96) u127 127)⟩,⟨(R u78 Z284 78),Z1220,(R u42 Z2330 42),Z3578⟩,⟨(R u12 Z570 12),(R u85 Z1478 85),Z2580,Z3782⟩,⟨(R u85 (R u65 Z862 65) 85),Z1811,(R u57 Z2925 57),(R Z3965 u15 15)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4134,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1066 85),(R u57 (R u42 Z2067 42) 57),Z3337⟩,⟨Z383,Z1288,Z2383,Z3651⟩,⟨(R u78 Z703 78),(R u78 Z1532 78),Z2633,Z3830⟩,⟨Z920,(R u37 (R (R Z1888 u5 5) u33 33) 37),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),Z3990⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4158,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1108 85),(R (R Z2193 u44 44) u59 59),Z3449⟩,⟨(R Z429 u10 10),Z1341,Z2435,Z3710⟩,⟨Z751,(R (R u32 (R (R Z1631 u28 28) u31 31) 32) u64 64),(R u37 (R u21 Z2719 21) 37),Z3873⟩,⟨Z943,(R u37 Z1911 37),(R u63 (R u57 Z3118 57) 63),Z4013⟩⟩,⟨⟨(R u36 (R u12 Z150 12) 36),(R u85 Z1169 85),Z2276,Z3519⟩,⟨(R u12 Z520 12),(R Z1390 u123 123),Z2483,Z3755⟩,⟨Z774,Z1757,Z2797,Z3900⟩,⟨Z980,(R u37 Z1969 37),Z3192,Z4041⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4093,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1038,(R u36 Z2024 36),Z3318⟩,⟨Z289,(R u57 Z1239 57),Z2343,Z3601⟩,⟨(R (R (R u12 (R Z591 u10 10) 12) u28 28) u44 44),(R u85 Z1487 85),(R Z2591 u122 122),Z3787⟩,⟨Z883,(R u36 Z1822 36),(R (R (R u57 Z2929 57) u58 58) u59 59),(R Z3973 u15 15)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4139,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u121 Z2102 121),Z3378⟩,⟨Z391,(R (R (R Z1312 u10 10) u28 28) u58 58),(R u63 Z2394 63),Z3656⟩,⟨(R u78 Z708 78),Z1544,(R Z2642 u123 123),Z3835⟩,⟨Z924,(R u101 Z1892 101),Z3096,Z3999⟩⟩,⟨⟨(R u65 Z116 65),Z1128,Z2203,Z3496⟩,⟨(R u65 Z441 65),(R (R (R Z1366 u28 28) u31 31) u59 59),(R (R Z2460 u44 44) u64 64),Z3716⟩,⟨Z761,(R u101 (R u65 Z1703 65) 101),(R u101 (R u85 Z2745 85) 101),Z3878⟩,⟨Z954,(R u101 Z1934 101),(R Z3155 u127 127),Z4021⟩⟩,⟨⟨(R u12 Z158 12),Z1182,(R u37 Z2287 37),Z3525⟩,⟨Z532,Z1422,Z2487,Z3760⟩,⟨(R u32 (R u12 Z794 12) 32),Z1765,(R Z2803 u120 120),Z3908⟩,⟨Z985,(R u101 Z1986 101),(R Z3205 u122 122),Z4045⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4124,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 Z1044 21),(R u56 (R u36 Z2030 36) 56),Z3323⟩,⟨Z333,(R u57 Z1251 57),(R u78 Z2359 78),Z3616⟩,⟨(R u78 Z647 78),Z1496,Z2610,Z3810⟩,⟨Z898,(R (R u36 Z1840 36) u44 44),(R u121 Z2942 121),(R Z3978 u15 15)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4145,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1080 21),(R (R (R u42 Z2138 42) u44 44) u58 58),Z3430⟩,⟨Z401,Z1325,Z2412,Z3663⟩,⟨(R u78 Z716 78),Z1591,Z2675,Z3859⟩,⟨Z928,(R u101 Z1898 101),(R (R Z3100 u122 122) u123 123),Z4003⟩⟩,⟨⟨(R u65 Z126 65),(R (R Z1154 u31 31) u55 55),(R Z2219 u123 123),Z3506⟩,⟨(R u65 Z450 65),Z1372,Z2469,Z3722⟩,⟨Z765,(R u36 Z1724 36),(R u56 Z2765 56),Z3882⟩,⟨Z962,(R u101 Z1938 101),(R (R Z3180 u58 58) u64 64),Z4027⟩⟩,⟨⟨Z173,(R u32 Z1193 32),(R u101 Z2310 101),Z3566⟩,⟨Z554,(R (R Z1441 u76 76) u96 96),(R u121 Z2516 121),Z3764⟩,⟨(R u78 Z807 78),(R u36 Z1774 36),(R u56 Z2875 56),Z3912⟩,⟨(R (R Z1013 u28 28) u52 52),(R u101 Z1996 101),(R Z3210 u122 122),Z4055⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4128,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1061 85),(R (R Z2058 u100 100) u120 120),Z3329⟩,⟨Z344,(R u121 Z1274 121),(R u78 Z2371 78),Z3620⟩,⟨Z657,(R u32 Z1511 32),(R (R (R Z2619 u52 52) u55 55) u59 59),Z3826⟩,⟨Z904,(R u37 Z1873 37),Z3052,Z3983⟩⟩,⟨⟨⟨Z88,Z4151,Z88,Z88⟩,(R u85 Z1103 85),Z2170,Z3436⟩,⟨Z405,(R Z1337 u122 122),Z2421,Z3670⟩,⟨(R u78 Z720 78),(R u32 Z1620 32),(R (R Z2696 u100 100) u120 120),Z3863⟩,⟨Z932,(R u37 Z1906 37),(R u63 (R u57 Z3106 57) 63),Z4007⟩⟩,⟨⟨(R u65 Z130 65),(R u85 Z1159 85),Z2255,Z3512⟩,⟨(R (R Z509 u76 76) u106 106),Z1379,Z2475,Z3747⟩,⟨Z770,(R u36 Z1728 36),Z2770,Z3886⟩,⟨Z970,Z1957,(R (R Z3184 u58 58) u64 64),Z4032⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),(R u56 (R u32 Z1200 32) 56),(R u101 Z2320 101),Z3572⟩,⟨Z558,(R u21 Z1452 21),(R (R Z2562 u52 52) u58 58),Z3775⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z1791 u33 33),(R (R u56 (R (R Z2884 u52 52) u55 55) 56) u64 64),(R Z3961 u15 15)⟩,⟨Z1020,(R u101 Z2000 101),(R (R u63 (R (R (R Z3236 u31 31) u55 55) u59 59) 63) u64 64),Z4059⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4086,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1029,(R u56 Z2019 56),(R (R (R Z3314 u96 96) u120 120) u127 127)⟩,⟨Z285,(R (R Z1230 u96 96) u120 120),(R u42 Z2335 42),Z3579⟩,⟨(R (R (R u12 (R Z588 u10 10) 12) u28 28) u44 44),(R u85 Z1481 85),Z2586,Z3783⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z1813 u100 100),(R u57 Z2926 57),(R Z3968 u15 15)⟩⟩,⟨⟨⟨(R Z61 u10 10),Z4135,(R Z61 u10 10),(R Z61 u10 10)⟩,(R u85 Z1068 85),(R u57 (R u42 Z2070 42) 57),Z3338⟩,⟨Z384,Z1293,(R u63 Z2385 63),Z3652⟩,⟨(R u78 Z704 78),Z1533,Z2636,Z3831⟩,⟨Z921,(R u101 Z1889 101),(R (R (R (R (R Z3077 u28 28) u44 44) u52 52) u59 59) u64 64),Z3992⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4159,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1109 85),(R (R Z2194 u44 44) u59 59),Z3488⟩,⟨(R u65 Z434 65),(R (R (R Z1363 u28 28) u31 31) u59 59),Z2444,Z3712⟩,⟨Z756,(R (R u32 (R Z1632 u28 28) 32) u64 64),(R u37 (R u21 Z2720 21) 37),Z3874⟩,⟨Z944,(R u37 Z1913 37),(R u121 Z3137 121),Z4014⟩⟩,⟨⟨(R u36 Z151 36),(R u85 Z1170 85),(R u37 Z2278 37),Z3521⟩,⟨(R u12 Z521 12),(R Z1391 u123 123),Z2484,Z3756⟩,⟨Z775,(R (R Z1759 u100 100) u106 106),Z2798,Z3901⟩,⟨Z981,(R u37 Z1971 37),Z3193,Z4042⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4094,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1039,(R u56 Z2025 56),Z3319⟩,⟨(R u78 Z290 78),(R u57 Z1242 57),(R u42 Z2346 42),Z3613⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u85 Z1488 85),(R Z2592 u122 122),Z3789⟩,⟨Z894,(R u36 Z1825 36),(R u121 Z2939 121),(R Z3974 u15 15)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4141,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1076,(R u121 Z2106 121),Z3410⟩,⟨Z392,(R (R (R Z1314 u10 10) u28 28) u58 58),(R u63 Z2399 63),Z3658⟩,⟨(R u78 Z709 78),(R u78 Z1545 78),(R Z2644 u123 123),Z3841⟩,⟨Z925,(R u101 Z1894 101),Z3097,Z4000⟩⟩,⟨⟨(R u65 Z117 65),Z1129,Z2205,Z3500⟩,⟨(R u65 Z443 65),Z1368,(R (R Z2461 u44 44) u64 64),Z3718⟩,⟨Z762,(R u101 (R u65 Z1704 65) 101),(R u101 (R u85 Z2746 85) 101),Z3879⟩,⟨Z956,(R u101 Z1935 101),Z3158,Z4024⟩⟩,⟨⟨(R u36 (R u12 Z159 12) 36),(R u32 Z1187 32),(R u37 Z2290 37),Z3540⟩,⟨(R Z538 u15 15),Z1424,Z2488,Z3761⟩,⟨(R u32 (R u12 Z796 12) 32),(R u36 Z1770 36),Z2851,Z3909⟩,⟨Z989,(R u101 Z1987 101),(R Z3206 u122 122),Z4047⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4125,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1045 21),(R u56 Z2031 56),Z3325⟩,⟨Z334,(R u121 Z1265 121),(R u78 Z2365 78),Z3617⟩,⟨(R u78 Z648 78),Z1500,(R (R (R Z2615 u52 52) u55 55) u59 59),Z3816⟩,⟨Z899,(R (R (R u36 Z1842 36) u44 44) u52 52),(R u121 Z2943 121),(R Z3979 u15 15)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4146,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1081 21),(R (R (R u42 (R Z2140 u10 10) 42) u44 44) u58 58),Z3432⟩,⟨Z402,Z1328,Z2413,Z3665⟩,⟨(R u78 Z717 78),Z1596,Z2677,Z3860⟩,⟨Z929,(R u101 Z1901 101),(R (R Z3101 u122 122) u123 123),Z4004⟩⟩,⟨⟨(R u65 Z127 65),(R u85 Z1156 85),(R Z2220 u123 123),Z3508⟩,⟨Z455,Z1373,Z2472,Z3724⟩,⟨Z766,(R u36 Z1725 36),(R u56 Z2766 56),Z3883⟩,⟨Z967,(R u101 Z1939 101),(R (R Z3181 u58 58) u64 64),Z4028⟩⟩,⟨⟨Z179,(R u56 Z1195 56),(R u101 Z2313 101),Z3568⟩,⟨Z555,(R (R Z1445 u76 76) u96 96),Z2537,Z3765⟩,⟨Z812,(R u36 Z1775 36),(R (R u56 (R (R Z2880 u52 52) u55 55) 56) u64 64),Z3913⟩,⟨(R (R Z1014 u28 28) u52 52),(R u101 Z1997 101),(R (R u63 (R (R Z3232 u55 55) u59 59) 63) u64 64),Z4056⟩⟩⟩,⟨⟨⟨⟨Z35,Z4130,Z35,Z35⟩,(R u85 Z1062 85),(R (R Z2060 u100 100) u120 120),Z3331⟩,⟨Z346,(R u121 Z1277 121),(R u78 Z2375 78),Z3644⟩,⟨(R Z670 u69 69),(R u32 Z1513 32),Z2626,Z3827⟩,⟨Z905,(R u37 Z1876 37),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z3984⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4152,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1104 85),Z2181,Z3437⟩,⟨Z406,(R Z1338 u122 122),Z2426,Z3680⟩,⟨(R u78 Z721 78),(R (R u32 (R (R Z1628 u28 28) u31 31) 32) u64 64),(R (R Z2698 u100 100) u120 120),Z3864⟩,⟨Z934,(R u37 Z1907 37),(R u57 Z3111 57),Z4008⟩⟩,⟨⟨Z139,(R u85 Z1166 85),(R (R (R Z2271 u76 76) u100 100) u106 106),Z3514⟩,⟨Z512,Z1381,Z2478,Z3749⟩,⟨Z771,(R u42 Z1729 42),Z2771,(R Z3897 u15 15)⟩,⟨Z971,Z1958,Z3186,Z4034⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),(R u56 Z1201 56),(R u101 Z2322 101),Z3574⟩,⟨(R Z559 u76 76),(R u21 Z1456 21),(R (R Z2563 u52 52) u58 58),Z3776⟩,⟨(R u21 (R u1 Z842 1) 21),Z1808,(R (R u56 (R Z2885 u52 52) 56) u64 64),(R Z3962 u15 15)⟩,⟨Z1021,Z2009,(R u63 (R (R (R Z3237 u31 31) u55 55) u59 59) 63),Z4060⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
