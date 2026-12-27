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
private def s2695900 : Store4 := (node (node (node (node (node (lf 286727) (lf 4094042157) (lf 8389369947) (lf 3391829)) (node (lf 112711552868493) (lf 1396146124410372118) (lf 1062975421309026468) (lf 3383707)) (node (lf 14698143899) (lf 1728707) (lf 140754200363224) (lf 13087703092)) (node (lf 88255274378863047984037892) (lf 14966972615) (lf 3178789) (lf 88255274378863047984037892))) (node (node (lf 4630814725) (lf 11879702671) (lf 6510338139) (lf 3318163)) (node (lf 7674566190327676371080) (lf 136901614297269) (lf 1941739) (lf 136349106503696)) (node (lf 14832607373) (lf 5839052807) (lf 1711436586065690716) (lf 14362894422)) (node (lf 1368103) (lf 123159329751184) (lf 3195179) (lf 1368103))) (node (node (lf 4764917767) (lf 1466419) (lf 1585320401457348688) (lf 3506533)) (node (lf 14161240211) (lf 16845889723) (lf 1135037413930598572) (lf 11275624488)) (node (lf 7010483411371519295630) (lf 745549) (lf 25636585566) (lf 138553498501216)) (node (lf 26940786663461) (lf 1540282755446358086) (lf 3522871) (lf 26940786663461))) (node (node (lf 2751537157) (lf 1387141674136125476) (lf 9445746396616225063072) (lf 3408249)) (node (lf 118209782145171) (lf 12685058221) (lf 2056371) (lf 1925283)) (node (lf 319523) (lf 7315497029) (lf 3449251) (lf 319523)) (node (lf 8560118009301034107016) (lf 16644833497) (lf 3260743) (lf 8560118009301034107016)))) (node (node (node (lf 1204357) (lf 7315365933) (lf 8389369933) (lf 3539285)) (node (lf 113809185431687) (lf 105015777091735) (lf 127558852821190) (lf 10604380176)) (node (lf 120407194820755) (lf 6778626117) (lf 2056315) (lf 15436513332)) (node (lf 125905692598437) (lf 1712209) (lf 3326245) (lf 125905692598437))) (node (node (lf 13221568645) (lf 855780697969049742) (lf 123710025195735) (lf 3440993)) (node (lf 7674638256168252833928) (lf 136351858475176) (lf 8389501029) (lf 11275583528)) (node (lf 990895282853200012) (lf 127008023044231) (lf 1711436585126035516) (lf 16644595832)) (node (lf 100617059377319) (lf 679955) (lf 3309875) (lf 100617059377319))) (node (node (lf 11208302727) (lf 3959873587) (lf 141302345490649) (lf 3285391)) (node (lf 98966046916740) (lf 1548349) (lf 892977) (lf 12215148598)) (node (lf 8191210140627843072142) (lf 1794253) (lf 17249042656) (lf 138553766936676)) (node (lf 1333091880732491784) (lf 119311441748167) (lf 3244349) (lf 1333091880732491784))) (node (node (lf 139273) (lf 101716973740197) (lf 8634112179769926238370) (lf 3506553)) (node (lf 118209782145159) (lf 1135011022429913260) (lf 137454121795762) (lf 16912769148)) (node (lf 1368227) (lf 15906513101) (lf 3383707) (lf 1368227)) (node (lf 163831125213218) (lf 8255152219) (lf 3408201) (lf 163831125213218)))) (node (node (node (lf 1335431) (lf 12684992677) (lf 16980353243) (lf 3490135)) (node (lf 927837190414786694) (lf 100617327796375) (lf 127008761233574) (lf 98965710602256)) (node (lf 10403094669) (lf 6778626117) (lf 1007707) (lf 13087719478)) (node (lf 99517413499013) (lf 6510223437) (lf 3326247) (lf 99517413499013))) (node (node (lf 13221666949) (lf 3288670225) (lf 123710025097375) (lf 3539297)) (node (lf 10109185075051814371347) (lf 8254890043) (lf 8389500973) (lf 14362591318)) (node (lf 122606352326799) (lf 4765294601) (lf 139105067180253) (lf 15436791894)) (node (lf 127004935774343) (lf 14698569875) (lf 3473717) (lf 127004935774343))) (node (node (lf 11208417415) (lf 12550840499) (lf 141302345474257) (lf 3482023)) (node (lf 3691175943) (lf 4094074925) (lf 1007699) (lf 14362632278)) (node (lf 794657) (lf 1925327) (lf 3195139) (lf 16644923512)) (node (lf 101716168335497) (lf 999917878962176198) (lf 3408193) (lf 101716168335497))) (node (node (lf 92918464454789) (lf 846777897163571364) (lf 1603340847750594628) (lf 3375485)) (node (lf 18790744086) (lf 105015844126878) (lf 3080313) (lf 117659019165736)) (node (lf 29140078370853) (lf 13758931085) (lf 3375385) (lf 29140078370853)) (node (lf 1433763) (lf 16846135515) (lf 3539273) (lf 1433763)))) (node (node (node (lf 873787397950718084) (lf 15906218125) (lf 16980353229) (lf 3293533)) (node (lf 97316510998665) (lf 828762948696850582) (lf 136904835899561) (lf 123154966773776)) (node (lf 12684894357) (lf 125358017388738) (lf 16980598971) (lf 15436529718)) (node (lf 6641602578041397330052) (lf 123709085573265) (lf 3457321) (lf 6641602578041397330052))) (node (node (lf 1543577607) (lf 97318524493969) (lf 1008928926708908190) (lf 3342691)) (node (lf 14161191059) (lf 12685107355) (lf 139104127590605) (lf 1925278)) (node (lf 122608365592731) (lf 1477224662940811272) (lf 1153060609606910140) (lf 125359358771296)) (node (lf 127005875298439) (lf 22817685572) (lf 3408183) (lf 127005875298439))) (node (node (lf 1122313) (lf 12550824083) (lf 8302034753247350751392) (lf 3391859)) (node (lf 47832446984199) (lf 11658900734477227950124) (lf 679987) (lf 15302156388)) (node (lf 123705863954577) (lf 5436448837) (lf 3293443) (lf 123705863954577)) (node (lf 8560118009301034123428) (lf 999917328870719638) (lf 3522881) (lf 8560118009301034123428))) (node (node (lf 9731940485) (lf 846777897163456660) (lf 130307766132901) (lf 3473789)) (node (lf 155037179535378) (lf 21475229728) (lf 141303956185305) (lf 15771959336)) (node (lf 55528088969221) (lf 8707854109071898083468) (lf 3490073) (lf 55528088969221)) (node (lf 1925307) (lf 16846119067) (lf 3260747) (lf 1925307))))) (node (node (node (node (lf 286739) (lf 7315267629) (lf 6510321741) (lf 3424597)) (node (lf 11610988677) (lf 170427993604118) (lf 1062977070777794724) (lf 3408255)) (node (lf 12550627475) (lf 1859779) (lf 140754200363192) (lf 117659824472116)) (node (lf 88255274414894044026257412) (lf 13893165199) (lf 3195173) (lf 88255274414894044026257412))) (node (node (lf 9463472261) (lf 12819226791) (lf 6510338135) (lf 3342687)) (node (lf 7674638247921714299016) (lf 136901614297257) (lf 1925347) (lf 138548129792016)) (node (lf 846764701211852940) (lf 179226167271430) (lf 1711436586065690684) (lf 15033983072)) (node (lf 30239321546759) (lf 1728595) (lf 3244331) (lf 30239321546759))) (node (node (lf 4765048839) (lf 3691421747) (lf 1585320401457348640) (lf 3539301)) (node (lf 7748434236364146507923) (lf 12550824091) (lf 1067481769849749676) (lf 12080021539)) (node (lf 8191075032088930599054) (lf 22146662476) (lf 141304224751841) (lf 15436906596)) (node (lf 1333091880732508196) (lf 1540282755446358038) (lf 3359035) (lf 1333091880732508196))) (node (node (lf 73733) (lf 169328817643570) (lf 1859683) (lf 3424633)) (node (lf 100615985488007) (lf 139100905971885) (lf 1859795) (lf 16643981347)) (node (lf 417827) (lf 7315628109) (lf 3482023) (lf 417827)) (node (lf 368675) (lf 1794139) (lf 3293511) (lf 368675)))) (node (node (node (lf 1335429) (lf 11879686309) (lf 12839492374438441861196) (lf 3359063)) (node (lf 96217938927759) (lf 101717107859607) (lf 127558852821158) (lf 9663963152)) (node (lf 120409073901723) (lf 827461) (lf 1024123) (lf 15772057652)) (node (lf 99517145063557) (lf 6510223437) (lf 3211559) (lf 99517145063557))) (node (node (lf 11074117765) (lf 1450033) (lf 123710025195679) (lf 3473761)) (node (lf 1204243) (lf 136351858458792) (lf 7315693645) (lf 12080889908)) (node (lf 990895282450497676) (lf 963883583311200390) (lf 141304224768237) (lf 16913031292)) (node (lf 127005338443943) (lf 5839151123) (lf 3375413) (lf 127005338443943))) (node (node (lf 13355786375) (lf 3691405331) (lf 123709890961617) (lf 3408241)) (node (lf 1237015) (lf 4094124085) (lf 663601) (lf 1597475)) (node (lf 8191210140077751713934) (lf 1925325) (lf 17249009888) (lf 1925350)) (node (lf 101716168335525) (lf 122610110881991) (lf 3309885) (lf 101716168335525))) (node (node (lf 2751602697) (lf 103916265447589) (lf 1876069) (lf 3539321)) (node (lf 963857191810515078) (lf 105015911309471) (lf 2039929) (lf 98967321215016)) (node (lf 1466531) (lf 14027432077) (lf 3522835) (lf 1466531)) (node (lf 1433773) (lf 6376087635) (lf 3424585) (lf 1433773)))) (node (node (node (lf 1597575) (lf 11611185293) (lf 139103322218701) (lf 3539287)) (node (lf 927837191354310790) (lf 105015642742935) (lf 136904835916005) (lf 100065222246416)) (node (lf 14832328853) (lf 5167947781) (lf 1007675) (lf 117659958689846)) (node (lf 125906229502117) (lf 794705) (lf 3375401) (lf 125906229502117))) (node (node (lf 13221798021) (lf 401449) (lf 122610245099679) (lf 3162467)) (node (lf 10134659219) (lf 11585104750433446281242) (lf 68726792429645) (lf 15033679968)) (node (lf 87421577519247) (lf 5436399625) (lf 141304224653533) (lf 15772336214)) (node (lf 100617059360903) (lf 981902380672499858) (lf 3506485) (lf 100617059360903))) (node (node (lf 13355901063) (lf 12148170899) (lf 141302345441489) (lf 3506545)) (node (lf 5838659591) (lf 8389107765) (lf 1007667) (lf 15033172003)) (node (lf 6509830161) (lf 1794243) (lf 3227907) (lf 16913358972)) (node (lf 128105521225897) (lf 999917878962176150) (lf 3440961) (lf 128105521225897))) (node (node (lf 92368171745412) (lf 846777897163571348) (lf 1603340847750594596) (lf 3391869)) (node (lf 18790662152) (lf 4094042145) (lf 3080313) (lf 123156577386536)) (node (lf 55528357437477) (lf 15906611405) (lf 3408153) (lf 55528357437477)) (node (lf 1532079) (lf 16846151899) (lf 3162443) (lf 1532079)))) (node (node (node (lf 1089541) (lf 8707709976289488437388) (lf 1135030266232520908) (lf 3342685)) (node (lf 114908697043081) (lf 855785096552431766) (lf 128108541542568) (lf 125353990062096)) (node (lf 12684796045) (lf 112163408068740) (lf 16846119099) (lf 15772074038)) (node (lf 8412526040113757855906) (lf 123709085556881) (lf 3506473) (lf 8412526040113757855906))) (node (node (lf 2617319431) (lf 97318390276241) (lf 1843297) (lf 3391845)) (node (lf 10403111059) (lf 16845873339) (lf 139104127590573) (lf 16644292728)) (node (lf 105014031999119) (lf 180324605132808) (lf 1153060609606779068) (lf 15436873824)) (node (lf 6715398561535624495238) (lf 22817767492) (lf 3424567) (lf 6715398561535624495238))) (node (node (lf 2751537159) (lf 6863008549520194945170) (lf 9445746397716005191840) (lf 3539315)) (node (lf 10256777044238822162438) (lf 12685107381) (lf 1666398938913718322) (lf 1884195)) (node (lf 15100813457) (lf 6241787981) (lf 3326211) (lf 15100813457)) (node (lf 8560081976655523119240) (lf 136904298930391) (lf 3547567) (lf 8560081976655523119240))) (node (node (lf 95117487743109) (lf 1499191) (lf 1062977070778040516) (lf 3506557)) (node (lf 155037179789339) (lf 175925887369248) (lf 141303956185273) (lf 136350717116456)) (node (lf 55528894341157) (lf 14027448519) (lf 3522841) (lf 55528894341157)) (node (lf 1053944579064430754) (lf 9224371956933029675162) (lf 3293515) (lf 1053944579064430754))))) (node (node (node (node (lf 1161947396767268868) (lf 4094009381) (lf 8389402717) (lf 3473749)) (node (lf 13758734477) (lf 101717107957927) (lf 128108608413863) (lf 3441023)) (node (lf 14698111123) (lf 1613893) (lf 140754200232120) (lf 123157382692916)) (node (lf 99517413531813) (lf 14966972559) (lf 3227941) (lf 99517413531813))) (node (node (lf 10000343173) (lf 11745419407) (lf 6376087639) (lf 3375457)) (node (lf 7674638256168252850316) (lf 136901614280873) (lf 2056427) (lf 1294371)) (node (lf 990879889287708812) (lf 127008023109831) (lf 1711436586065559612) (lf 15302418532)) (node (lf 1324080283297005574) (lf 712787) (lf 3309867) (lf 1324080283297005574))) (node (node (lf 9597689991) (lf 3959857203) (lf 1585320401457250336) (lf 3309933)) (node (lf 12147925139) (lf 16845856923) (lf 1135037413930401964) (lf 12080930868)) (node (lf 8191210140627843104918) (lf 1695949) (lf 17249042680) (lf 15772450916)) (node (lf 1333088032240467976) (lf 1540278906820018198) (lf 3391803) (lf 1333088032240467976))) (node (node (lf 2751537157) (lf 169328347856932) (lf 194620269813794) (lf 3449251)) (node (lf 118208171532423) (lf 16980091061) (lf 1859763) (lf 16644333688)) (node (lf 811043) (lf 14027432133) (lf 3514795) (lf 811043)) (node (lf 483373) (lf 6376104027) (lf 3342663) (lf 483373)))) (node (node (node (lf 1597573) (lf 12685025453) (lf 139103322218715) (lf 3408215)) (node (lf 113810124972175) (lf 105015642841255) (lf 1044962122311188646) (lf 10939924496)) (node (lf 981886983952621714) (lf 565253) (lf 8389615707) (lf 136351522422836)) (node (lf 125906229469349) (lf 663629) (lf 3227943) (lf 125906229469349))) (node (node (lf 13221601413) (lf 3288703017) (lf 123710025162959) (lf 3490145)) (node (lf 1812127763) (lf 1531963) (lf 7315693613) (lf 12215107638)) (node (lf 990895282853150860) (lf 1035941177349128326) (lf 141304224768221) (lf 123159664394326)) (node (lf 100616656707719) (lf 14698602707) (lf 3391797) (lf 100616656707719))) (node (node (lf 11208351879) (lf 92484965266054652776169490) (lf 141302345474265) (lf 3441009)) (node (lf 3691175955) (lf 8389107771) (lf 202317387923504) (lf 1597603)) (node (lf 1318945) (lf 1695939) (lf 3162371) (lf 16644882552)) (node (lf 101716705222823) (lf 119311441649815) (lf 3350935) (lf 101716705222823))) (node (node (lf 335881) (lf 101716973625493) (lf 55531981545509) (lf 3187075)) (node (lf 963870385950048390) (lf 105015642808479) (lf 3080313) (lf 100066832859176)) (node (lf 1859747) (lf 14832738501) (lf 3227927) (lf 1859747)) (node (lf 1532077) (lf 6376087579) (lf 3457353) (lf 1532077)))) (node (node (node (lf 1335443) (lf 15906218149) (lf 15101305037) (lf 3178845)) (node (lf 88520417992841) (lf 855785096552530086) (lf 128108608659625) (lf 13087408144)) (node (lf 14832328845) (lf 6778560517) (lf 8255135803) (lf 123157516910646)) (node (lf 125905692565637) (lf 663569) (lf 3408169) (lf 125905692565637))) (node (node (lf 7231862348606289805445) (lf 3288670225) (lf 122609976598687) (lf 3228003)) (node (lf 10403094675) (lf 12819341499) (lf 68726792429613) (lf 15302115428)) (node (lf 105014032031895) (lf 5436383241) (lf 141304224653501) (lf 136353804124246)) (node (lf 127005875364007) (lf 186923151409220) (lf 3522869) (lf 127005875364007))) (node (node (lf 13356032135) (lf 12550856883) (lf 141302345441441) (lf 3539313)) (node (lf 5838921751) (lf 8389107757) (lf 811091) (lf 15033720928)) (node (lf 10805829777) (lf 1053962173398220994) (lf 3252619) (lf 138555109113976)) (node (lf 128105521160329) (lf 972895731106496662) (lf 3473729) (lf 128105521160329))) (node (node (lf 92368641532038) (lf 828761849185206420) (lf 1603336999258325028) (lf 3416479)) (node (lf 153933775552520) (lf 21475328048) (lf 3080313) (lf 125355600674856)) (node (lf 29139809902597) (lf 14832738445) (lf 3424537) (lf 29139809902597)) (node (lf 1925295) (lf 14967070875) (lf 3195211) (lf 1925295)))) (node (node (node (lf 2483101701) (lf 11879702695) (lf 1826911) (lf 3211615)) (node (lf 97317584773257) (lf 855784546461073558) (lf 136355080093864) (lf 15436218384)) (node (lf 14832279693) (lf 125357547602052) (lf 1135045110511911098) (lf 136351656640566)) (node (lf 8412490009117514285188) (lf 123159329751244) (lf 3522857) (lf 8412490009117514285188))) (node (node (lf 4764803079) (lf 97318457409704) (lf 53332690051105) (lf 3424613)) (node (lf 14161207443) (lf 12819325107) (lf 130307497500845) (lf 16912728188)) (node (lf 122608365592727) (lf 180325276237832) (lf 1139548160517701820) (lf 15772418144)) (node (lf 8486285992611741450374) (lf 1761367) (lf 3473719) (lf 8486285992611741450374))) (node (node (lf 73735) (lf 1482805) (lf 9445746397716005126304) (lf 3252619)) (node (lf 100615985488019) (lf 139100906021045) (lf 2056419) (lf 1884323)) (node (lf 1335331) (lf 7315529805) (lf 3350935) (lf 1335331)) (node (lf 8560118005452542083208) (lf 15034163414) (lf 3211591) (lf 8560118005452542083208))) (node (node (lf 11611021453) (lf 170427993702438) (lf 1062977070778040484) (lf 3539325)) (node (lf 10671579283) (lf 1614019) (lf 141303956054201) (lf 138549740404776)) (node (lf 55528894275589) (lf 14966989007) (lf 3293467) (lf 55528894275589)) (node (lf 1417261) (lf 1810525) (lf 3342667) (lf 1417261))))) (node (node (node (node (lf 1106053) (lf 7315234853) (lf 68725987057741) (lf 3490133)) (node (lf 87420906365063) (lf 105015777091751) (lf 127008828350631) (lf 3539327)) (node (lf 14698373275) (lf 630853) (lf 136904768684216) (lf 125356405981236)) (node (lf 95119098552453) (lf 999913480378695822) (lf 3309861) (lf 95119098552453))) (node (node (lf 11074084997) (lf 12819226767) (lf 1576312652513886294) (lf 3408225)) (node (lf 7674638256168252850312) (lf 101717040857256) (lf 1941613) (lf 1335454)) (node (lf 990895282853200020) (lf 118211393151111) (lf 14020088513050138345532) (lf 1884355)) (node (lf 1324087979878400006) (lf 745555) (lf 3326251) (lf 1324087979878400006))) (node (node (lf 10134560903) (lf 3557187603) (lf 1585320401323032608) (lf 3342701)) (node (lf 12147925125) (lf 9224227824150620029082) (lf 893009) (lf 12214255651)) (node (lf 8191210140627843104910) (lf 1679555) (lf 141304157634784) (lf 136354743648356)) (node (lf 1333091880732508168) (lf 1540282755446259734) (lf 3178813) (lf 1333091880732508168))) (node (node (lf 2751602697) (lf 169328817643556) (lf 15504023779) (lf 3473785)) (node (lf 118209782210711) (lf 16980091053) (lf 1728691) (lf 16912449571)) (node (lf 1351843) (lf 14832771277) (lf 3547567) (lf 1351843)) (node (lf 483363) (lf 6241869907) (lf 3375433) (lf 483363)))) (node (node (node (lf 1204359) (lf 15906250925) (lf 15101305051) (lf 3424599)) (node (lf 113810124955783) (lf 105015642841239) (lf 127558852591782) (lf 92368640737296)) (node (lf 10805797013) (lf 6778560517) (lf 8389615675) (lf 138550545711156)) (node (lf 125905424130181) (lf 5436448785) (lf 3309863) (lf 125905424130181))) (node (node (lf 11074183301) (lf 401453) (lf 123710025162911) (lf 3514795)) (node (lf 5570224147) (lf 4094124083) (lf 8389501005) (lf 1597598)) (node (lf 105014166282391) (lf 5436399685) (lf 141304224768189) (lf 125358687682646)) (node (lf 127005875314855) (lf 14430134419) (lf 3424565) (lf 127005875314855))) (node (node (lf 13355835527) (lf 12282405043) (lf 123709890961569) (lf 3457393)) (node (lf 5838659603) (lf 68723570860085) (lf 1007715) (lf 14362001443)) (node (lf 270353) (lf 1794255) (lf 3187075) (lf 16913318012)) (node (lf 128104984289447) (lf 118211661586583) (lf 3375425) (lf 128104984289447))) (node (node (lf 92918464454791) (lf 103915996881045) (lf 59930162274341) (lf 3219847)) (node (lf 2214780937) (lf 105015844192430) (lf 3080313) (lf 13087604776)) (node (lf 1351717) (lf 15906480325) (lf 3277079) (lf 1351717)) (node (lf 1925293) (lf 14967087323) (lf 3490121) (lf 1925293)))) (node (node (node (lf 1597587) (lf 15906349229) (lf 16980386013) (lf 3277149)) (node (lf 114910844559503) (lf 855785096552530070) (lf 136904835915945) (lf 117657408552976)) (node (lf 14832607387) (lf 125907840311429) (lf 16980599003) (lf 125356540198966)) (node (lf 125906229436549) (lf 6510223377) (lf 3424553) (lf 125906229436549))) (node (node (lf 1105927) (lf 401425) (lf 1008928926708973774) (lf 3309923)) (node (lf 12013707411) (lf 12685107379) (lf 13429788191944442740780) (lf 1884318)) (node (lf 105014032031887) (lf 180325276237892) (lf 1153060609606910172) (lf 138552827412566)) (node (lf 127005338427527) (lf 22817767506) (lf 3359031) (lf 127005338427527))) (node (node (lf 7305658333200028598407) (lf 12282388627) (lf 9445746397716005191888) (lf 3359091)) (node (lf 47832446984211) (lf 68723570810925) (lf 811059) (lf 15301640227)) (node (lf 15100813471) (lf 1679437) (lf 3260675) (lf 15100813471)) (node (lf 6789194545579406164104) (lf 999917878962077846) (lf 3506497) (lf 6789194545579406164104))) (node (node (lf 92368641532036) (lf 846776247694688404) (lf 1603340847750348836) (lf 3441021)) (node (lf 18790744072) (lf 21475328032) (lf 3080313) (lf 15436415016)) (node (lf 55528894308389) (lf 15906480269) (lf 3473689) (lf 55528894308389)) (node (lf 1532067) (lf 14698569883) (lf 3244363) (lf 1532067)))) (node (node (node (lf 4630585349) (lf 12819243183) (lf 53332690034775) (lf 3277151)) (node (lf 6493974569610265067656) (lf 101717107974313) (lf 136355080077480) (lf 15771762704)) (node (lf 14832607381) (lf 1630279) (lf 2072701) (lf 138550679928886)) (node (lf 8412526040113556504708) (lf 114912791199888) (lf 3162411) (lf 8412526040113556504708))) (node (node (lf 2617434119) (lf 97318457409680) (lf 53332689952801) (lf 3457381)) (node (lf 12013756563) (lf 12819325083) (lf 139104127393965) (lf 11274616867)) (node (lf 122608365592719) (lf 180325276221448) (lf 1153060608667254972) (lf 136354475212896)) (node (lf 1384489) (lf 52232641372183) (lf 3506487) (lf 1384489))) (node (node (lf 2751537159) (lf 33538661834789) (lf 9445746397715736690848) (lf 3375481)) (node (lf 118208171532435) (lf 16980091067) (lf 2056403) (lf 1925155)) (node (lf 303139) (lf 6241755205) (lf 3416479) (lf 303139)) (node (lf 8560118009301034123400) (lf 16644776150) (lf 3227975) (lf 8560118009301034123400))) (node (node (lf 13758505101) (lf 170427993702422) (lf 1044961022799544484) (lf 3359103)) (node (lf 12550660251) (lf 1630403) (lf 136904835801273) (lf 100067638165556)) (node (lf 88253503491431971867082756) (lf 14027448463) (lf 3326235) (lf 88253503491431971867082756)) (node (lf 3288703013) (lf 6510321755) (lf 3375445) (lf 3288703013))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d5e2ba86650c51 0xb8413c47598886 0xa5a3adc0c70322 0x62c13c475d849e) (w 0x142c2a0475f818e 0x1d8e1d283c28ec3 0x1d9610882130245 0x1d9e29084d10769)) (q (w 0x15842b186770c0a 0xc2c23b863d0c7e 0x13442a047698952 0x52402983868ed7) (w 0x7cc10f810d0862 0x1dbe33a863a8edb 0x1dc626684770c96 0x15c42b4860b078d))) (q (q (w 0x90c131477381ea 0x1dde340860a8eeb 0x15c43bcc6810b6d 0x90c078827f0ef7) (w 0x1dfe33a86728efb 0x168c0f447818c4e 0x142a985550b47 0x1e16272848a8f07)) (q (w 0x4323c3c0d501e1 0x1e26092812d0572 0x9fa3c5c7770ae1 0x16fc3c6c54109a6) (w 0x18442b085650d0a 0x13641e1478f8c1e 0x1e4e121827e8f23 0x1e5612c825705dd)))) (q (q (q (w 0x19fa3cbc3a5076d 0x31409147998d02 0x1dfc325479b81fa 0x19fc340865e8f3b) (w 0x198c279479f89e2 0x1e8e31487a18ac2 0x1e9630586810bfd 0x17d23d3c6750ba1)) (q (w 0x1a0431247a98cde 0x136a3d6c67f0f57 0x150232bc5690cae 0x16ba3d7c5690cfe) (w 0x1de42d547b18cca 0x1ed626a84748f67 0x189c3dbc6750c01 0x1eae3d5860a8f73))) (q (q (w 0x175c316c62f0c59 0x16b23dec4450f77 0x199430147bf8f4e 0x15942d982648f83) (w 0x10bc1e947c38c0e 0x157c31384468f8b 0x198427947c78c02 0x18043e5c55f0f93)) (q (w 0x7ea3e6c3a50772 0x59c0c2818d0e8a 0x1f460d880568f9f 0x174a3e9c6810b9d) (w 0x1f5617c87a18f42 0x19fc2b485cf05f1 0x1f663bc85ce8faf 0x16b23edc2f904fa))))) (q (q (q (q (w 0x90c13287cb8f96 0x9f23efc01d0fbb 0x90c13247e18b6e 0x1e8e3d184448fc7) (w 0xd0c2d286210bf5 0x6b414c47e583d2 0x1fa612982728fcf 0x169e0f4855d0b4d)) (q (w 0x1fae2d686750cc1 0x14ea3f6c76b0781 0x1ef417c47ef85ca 0x15b632e856c8f7b) (w 0x15843f8c5d305f1 0x1fd610581fa8fe7 0x623fbc6750b59 0x16ca394c6e50e52))) (q (q (w 0xee23fcc6070c5e 0x1fee12187c38f86 0x1ff631f86510c09 0x200623a87ff8772) (w 0x123a401c0fd0031 0xb941394805835e 0x1f4c33f4807849e 0x1f1e3e383ba8fa7)) (q (w 0x140a404c62f0c0d 0x129c29f480b854a 0x203e3328662901b 0x1edc33048118ba6) (w 0x205628885409027 0x150240bc4e70531 0x145c1fd481989a6 0x207620883549037)))) (q (q (q (w 0x7a240fc4d90771 0x158c33345a58b4a 0xfea2b1c64f09de 0xf0a410c3b1020a) (w 0x157c2dc48238ed6 0x1a9c3578018904b 0x5ac14c86c88d5f 0x1f6417b482782d2)) (q (w 0x1ec63d886769053 0xbda415c6650ced 0x16b42af882d8ba2 0x142c292482f84c6) (w 0x20ce28585229063 0x7d40f983f30a39 0xf4c20e8540906b 0xa0c13e80cb09a6))) (q (q (w 0x173c2b485b70cfe 0x15a43f0483785f2 0x9f241cc5ab0fc3 0x1e9c33948299052) (w 0x20f633a85949077 0xdbc262483f8b5a 0xe041fa84369083 0x13a221bc1490282)) (q (w 0x159c33e48438a36 0x211e21183c0908b 0x159434286110fd9 0x9f42dd85bf0ac2) (w 0x199430747ed8846 0x15041e086850c1f 0x108c3f684d309b2 0x21260aa81488fdb)))))) (q (q (q (q (q (w 0x18a4425c6650bd5 0x17044228522909b 0x16ee33285ba908b 0x1312427c65d0aa5) (w 0x214623d847f042a 0x1314107821503c1 0x215617181fa90a7 0x21522cbc6650b2d)) (q (w 0x213c2fb485585ba 0x1492427c343000a 0x93c13a47818f02 0x180433a85e890af) (w 0x216e20883fa90b3 0x216a42ec7e10bcd 0x12e423e485b8202 0x218628c84e890bf))) (q (q (w 0x640fd886384b2 0x11ec23e83170312 0x90c13e48658972 0xb7c17381fa90cf) (w 0x207620c881c90d3 0x6425f803106f1 0x3fc05a835503f6 0x21a409681290202)) (q (w 0x145c410486b903a 0x1fc03c83550032 0x86a436c81d10d6 0x2d40fd8019005e) (w 0x14f409681290a32 0xe741b4836b012e 0x244049886910da 0x25e40e8169044a)))) (q (q (q (w 0x5240a182bf05dd 0x156e2ae855a90db 0x21022aec2530185 0x11f40f0847f041e) (w 0x15220f0c2a5031a 0x135423848418876 0x180431d83b510df 0x8440fd48718abe)) (q (w 0x1d7413a827305d6 0x31400c4873849e 0x21de12a84e890eb 0x184243cc3ad0a36) (w 0x21f62df887b8c5e 0x21fe1348285054d 0x643f4c0c50fd1 0x31440348818ebe))) (q (q (w 0x221612a81fa9107 0x1482443c0c7100d 0x13541dc48898a16 0x223628b84e89117) (w 0x14641aa84bf03f5 0x21a429f853b0a2e 0xe4c222488f903a 0x224e25487169123)) (q (w 0x90c0a882d3105d 0xe4c22348958e0e 0x189c44cc151112f 0x225244dc6730abe) (w 0x148425384a908fa 0x6ea44ac4051136 0x148a0e6c21d039a 0xb4c17d889b9076))))) (q (q (q (q (w 0x5441698828913b 0x8cc0e3489f8486 0x17bc2b2859b1143 0x228e0368393067a) (w 0x17c243ec87d0501 0x12c429148a58ace 0x1d82454c2d3114f 0x17ba455c5690cfe)) (q (w 0x22be2cd88ad8c5e 0x15ea458c1550289 0x12a444e457b8ace 0x1b419e489d8466) (w 0x22d606580f49167 0xeea45bc3930999 0xc2c1da48b98616 0x140c0e588949177))) (q (q (w 0x121c24286ff0a16 0x1f0433b4895835e 0xc1429083bb117b 0x22fe23e847f094e) (w 0x19dc2b086031171 0x227e0d0889e9183 0x181c29284d1076d 0x16cc2b085650cee)) (q (w 0x227c44a45af8b5e 0x1c5a303c4851016 0xb4c45f85251182 0x140c0e586070a16) (w 0x22540d78405090e 0x12303c4851016 0xeda2a9c5550aa6 0x19dc26c85610c06)))) (q (q (q (w 0x15562d7852504c6 0x3da41ec83d0c01 0xb4c2aa47598eb2 0x227e2858405112b) (w 0x19dc460c4a90a41 0xc2c1dd86030ac2 0x5bc45f86f50c07 0x225628588949187)) (q (w 0x7cc28e83f90185 0x65c0dd84e90032 0x1bac150826904da 0xf3445181690df2) (w 0x140428183dd0792 0x10ec18f82ff117e 0x121c24280550342 0x227c30384050a3e))) (q (q (w 0x228c37a42698a16 0xc7c1348769118b 0x9a630384050342 0x231e202850b117d) (w 0x3da464c30b0675 0x1b42b988cb82a2 0x233e0d088c4919b 0x157c466850b1185)) (q (w 0x233c18583bb0c02 0xc7c134816f118e 0x181c2028487090a 0x181e07f814484d3) (w 0x210a461c43b07b9 0x1b419d4843875a 0x23361858706918f 0x1482467c30b0e2d))))))) (q (q (q (q (q (q (w 0x18041db48d186c2 0xbc43a48d38abe 0x6d4442829690eb 0xc2c37a48d582d2) (w 0xc7246bc8cf035e 0x17ac19b48d98066 0x236e22386290ac2 0x13a246ec24f04e1)) (q (w 0x235412a88df8582 0x23860da816903f6 0x17022cec5670b39 0x6ac0fd48e38ace) (w 0x9a428f884091cb 0x23a61c9833c91cf 0x159c2da48eb80da 0x16d60c988dc8acf))) (q (q (w 0x111a476c2a110ad 0x16bc13148ef909a 0x225437545af89a6 0x23ce1c9833691e3) (w 0x23d629088bd076d 0xd0a47bc4cf08e1 0xb6c0fd45f78bee 0x20ec29448f985c2)) (q (w 0x193e328864e91f7 0x23f622384cd0c56 0x1bd41c9830b11b5 0x23fe185833691b7) (w 0x1fbc480c4e104ed 0x24161c988fe9207 0x640fd83af10c5 0x15ca431c18f0312)))) (q (q (q (w 0x662483c5ad0cea 0xdb429f826b0422 0x242623d80330636 0x17a243fc1cb10fd) (w 0x243623b890b8ede 0x1dc2484c4b91211 0x228c3478237072e 0x874013830b0146)) (q (w 0x7ec0ce88c5044a 0x129c25f837706d2 0x12940b781a102d2 0xbfc40e47718a32) (w 0x9ac108819a921f 0x1dc4487853f1223 0x145c25283551212 0xc7c17f887f09d2))) (q (q (w 0xf2428181cb02d2 0xc9424384850a02 0x17ac47f88c48ee3 0x54422286290ac2) (w 0x23641bc83891213 0x99246cc31f05fe 0x16b4300890f903e 0x189c48ac55f1227)) (q (w 0x228c3758393088a 0x107446c847b060a 0xa2c0fd83d30426 0x12140b481b50542) (w 0x5bc0e58151090e 0xc941aa831f0342 0x1cc05148d985fe 0x245e019836506e2))))) (q (q (q (q (w 0x228a48cc8ad066d 0x55404f491b863e 0x11ec0ce80270056 0x8dc354868f122e) (w 0x87448d86ed106e 0x23640dd81eb044a 0x14b428b851906aa 0x5a417f84e9094a)) (q (w 0xc94243848500aa 0x72c0a8887f09fa 0x236a46cc1a10ee2 0xff40a8831f1146) (w 0xcc23d89110a7a 0x236426f83af0032 0x121402a816905fe 0x23660d081cb090e))) (q (q (w 0x23fa488c76f0b29 0x23141c9830b121a 0x13a41d683550972 0x236425084a70a56) (w 0xc7c17f81cb10fe 0x5bc19284870342 0xcc401487f8ee2 0x236601782729007)) (q (w 0x200c23d819d0336 0x14ac29786a90296 0x2124354419b89d2 0x173c17c82370d1e) (w 0x90413e85b70ad2 0x7ac11282230336 0x6840b481bb0dda 0x200e01380728337)))) (q (q (q (w 0x65446d83fd0259 0x21261098211005e 0x95c14b886b05e1 0x27c1d088490032) (w 0x1be421d831f05fe 0x2126109820b03da 0xc1417c87a71225 0x1a3c3758379046e)) (q (w 0xd540aa88830742 0xa5c296851705e2 0xbfc00c825709d2 0x7b437c816f0876) (w 0x17a21d0c2150426 0x235c37588ff122a 0xe4c0ca8191118a 0x6460d0816f1146))) (q (q (w 0x6441d080971091 0x66c13d81b511c2 0xc7c0a888a30df2 0xf2c0d081690876) (w 0x141c1e683c91006 0x121c192877110fe 0x64617f8055090a 0x7ea0cdc21104e5)) (q (w 0xe860c2825310c2 0x14b643388251225 0x18ec3b8c88b08e9 0x23fc2f4855f0c02) (w 0x1c5c29687068c77 0x20e43f1452d8c76 0x14b446688d70486 0x11ea296c3930342)))))) (q (q (q (q (q (w 0x218c1a584a10636 0xe8425284e88c77 0x6431d852d04a6 0x1540b4831f05fe) (w 0x6fc0b78487090a 0x14b21d0c1ab035e 0x6bc1d0818b031e 0x141c1e48191037e)) (q (w 0x121418f816f10fe 0x9c429784e88323 0x20a438d81fa8743 0x6840b482c905c6) (w 0x94400c81510ebe 0xbfc1d0824104a6 0x21b21d0c05502d2 0x19442f64097812e))) (q (q (w 0x25a2f6c5770a5b 0x10ec048809782aa 0x52a31dc2ff00aa 0x146427482c3057a) (w 0x2fe05f825a8f4f 0xe4c47f824310b9 0x209634d86910d26 0x209411d80810435)) (q (w 0x14bc28b847d06aa 0x52c05f84e90a56 0x18ec3d382ef03f6 0x5a41d082ff0342) (w 0x1f410d4081863e 0x14f2297c23b10d2 0x146427482b7103a 0xade17f852f03f6)))) (q (q (q (w 0x28c11587db0d59 0x641bb836900e2 0x5a40f682590986 0x14be12081af0342) (w 0x2fc25f83fb06a9 0x14ac274852f03f6 0x5a417f82b70a66 0x6ac04981af090e)) (q (w 0xb0c0fd409380aa 0x14ac25d83fb09d2 0x219423e83550a66 0xadc0498824856f) (w 0x1540a881a10102 0x6bc0d583a105fe 0xc7c0b48485090e 0x2fc45886b88103))) (q (q (w 0x129434f82ef09d2 0x6ac1d0808103f2 0x2060b48487035e 0x1c6c38582430fb5) (w 0x15842f588fe8127 0xbe412185d30e0e 0x17b407b452f8fb6 0x1c5c03488ff0ac3)) (q (w 0xe5c04982b70a5e 0xe840a88081046e 0x141c1e583cd0792 0x6840b4831f05fe) (w 0x6bc192848700aa 0x3c2040c4850356 0x1c5c1c988ff0bda 0xe4c45288fe8127))))) (q (q (q (q (w 0x1df414187070b82 0xada049c1510126 0x32c049847d0942 0x24e18f82ff07a6) (w 0x153c2c089050301 0x9940af80050a9a 0x8bc2b485ab0bce 0x1f6c06680d10b6e)) (q (w 0xade121877d10ce 0x15421d80970d55 0x14ba04bc70b05fe 0x25c348823710be) (w 0xadc38583550726 0x6c0a881a1063e 0xbfc02a81690032 0xade42c83b8812f))) (q (q (w 0x217c38b88d711fe 0x25c38d839306aa 0xe8c1d783ad079e 0x5a418f82ff0126) (w 0x121c24280550342 0x6ac0d781bf064a 0x23fc42684448127 0x25e38b839302a2)) (q (w 0x19fc1d0c81904f9 0x1894297c5690b6e 0xe4c2e0c151088a 0x10740d0831f012e) (w 0xc41fa812a812f 0x14cc18d802d06aa 0x11fc42f84a10a6a 0x13f4049809708fa)))) (q (q (q (w 0x121c17f8081054a 0x12140d78191064a 0x90c16488288103 0x129438d870b0a72) (w 0x202c0a8888f0942 0xbfc0d781ab0102 0xc9424281a102d2 0x5240aa868e8103)) (q (w 0x1df43ed80cb046e 0x9043ed40938486 0x43c3478277046e 0x25e0a4814b02aa) (w 0x1a3c0aa80790259 0x20dc00c8237018e 0x25c1e683cf01be 0x1aa404986eb05ca))) (q (q (w 0xc7c17f81511146 0x25e45186ec8127 0x24e17f881d0125 0x1aa21fac2a111b9) (w 0x12fc1aa83fb0202 0xbfc37c881d0a7a 0x17ac11587f28bdb 0x231404288ff0436)) (q (w 0x14ac28b847d06aa 0xf341e488e10bda 0x5441c985070796 0x21a417f8325111e) (w 0x1be42428487036a 0xc7c0d088a302d2 0xb1c07f86a88bdb 0x14f41aa84bf03f6)))))))) (q (q (q (q (q (q (q (w 0xbfc40e84df075a 0x242231dc6f910d2 0x13a420e852b08fa 0xa1427e863b07a6) (w 0x17b444782870516 0xc940b482ff036a 0x1be424284870726 0x17b618f81a11146)) (q (w 0x88c2e0841d0125 0x17b40dd8097044a 0x5a418f88a30df2 0xe4c19280550342) (w 0x1a3a040c0810322 0x23a2049c06d00d2 0x111a04bc06d0ac2 0x1d720c8c0f70eae))) (q (q (w 0x12ec23e45618542 0x219c3bd80f68b83 0x18ee3db85728bdb 0x1534002467f8772) (w 0x1b40e2454d8a9e 0x1dee15288808a9f 0x33416882cb0f05 0x1df4414805d00c6)) (q (w 0x1c3c2f6c2430bda 0x228c28186fd054a 0x10ec18f854902a2 0x1c7c37384850342) (w 0x6bc45186fc8f4f 0xc7c47380810f4e 0x16fc14140818342 0x3541e286110aca)))) (q (q (q (w 0xe940d0831f0e3e 0xfd443a82728acb 0x6d412782a111f2 0xbfc0b480550ea6) (w 0x159604087370aca 0x1f8c1e287770b55 0x1662308c3a501aa 0x1e9e2bb85998ca2)) (q (w 0x3da3edc31f108d 0x15a42b887f380da 0x1bf40a887db0c16 0xc7c308871f035e) (w 0x1e2c1e24611874a 0x1f6e1d280d50f0e 0x18042af85730fe5 0x1d2423f83050772))) (q (q (w 0x1c7c0d786fd02ee 0x121418f81510fb6 0x18440b783a5090e 0x20439b85650e1e) (w 0x15962b38264890f 0x18061db863b01e1 0x18460af816304c9 0x9a23edc23305f1)) (q (w 0x3d2134c4871082 0x228c378448781a2 0x209618f81af103b 0x3dc1dc83350889) (w 0x15a42b885ff0c4a 0xe9421188470c16 0x15d2414c151063e 0x20de2e985758cca))))) (q (q (q (q (w 0x1c4a41cc2f901e2 0x20a436785ed104a 0x1baa2f6c1510342 0x1fb437f81af1146) (w 0x20960d0831f0e06 0xa8444188870031 0x20a602a816905fe 0x29c21b80591169)) (q (w 0xe241cb869302aa 0x15a42b88625088a 0x1fb442386ad0c16 0x54421d831f0846) (w 0x6ec1128223043a 0xbfc41482e50ef6 0x209402a81a102d2 0xe9404082690bda))) (q (q (w 0xb943bd881c886f 0xbfc2f68825086e 0x1540d08169063e 0x732040c08104d2) (w 0xbfc19541cd82d2 0xcae03180f684d3 0x111221bc2430501 0x20dc07a45698996)) (q (w 0x182e03680f48bdb 0x14823bdc4230885 0x1fb6254855f0ce6 0x149240ec07d0149) (w 0x16b4339826309a6 0x1eac222455f8abe 0x29c03f839c8b5b 0x1eec2234673813e)))) (q (q (q (w 0x16dc34085928f57 0x2d605a81428b6f 0x13a23ddc3fd0a41 0x1872162c2c50586) (w 0xba23d4c3430f52 0x19ec46042b98572 0x2096211876085d3 0x1f6617c87d90505)) (q (w 0x11f2414c2a10a05 0x22bc19d483786de 0xdec22c4847838e 0x14a445e83b49093) (w 0x52435945298616 0x218626b847290bb 0x1e9c07b486384ca 0x21ae0368865838e))) (q (q (w 0x71a43ac32507b9 0x7b411e487f80da 0xbc2440c21f05e2 0x1232441c1eb03da) (w 0x228e249888f88ce 0x2296004800701d5 0x18f2457c859067d 0x11dc29188b19056)) (q (w 0x231621683d0916b 0x235e12788d907e9 0x23661d6842907a1 0x236e07083af07a9) (w 0x1ca23b8c30b0ee1 0x133c29048e181c2 0x1e941db48e788e2 0xc1424048e98ec6)))))) (q (q (q (q (q (w 0x9440ce8270920b 0x15414c490983da 0x242c19d490d80a6 0x2456109812c9227) (w 0x193248bc4670915 0x88c0de491b8cca 0x24762738817052e 0x11c231ec6650c79)) (q (w 0x23341dc46658ffa 0x117a48fc3a50ffb 0x10542304921885e 0x10a4207845a9247) (w 0x249e2548522924b 0x22d2494c31f0921 0x11da45ac30b0952 0x22c4293492b866a))) (q (q (w 0x194431f452788ee 0x194624985068c7f 0xa522f5c91b0bd5 0x20ac331491b836a) (w 0x198e28584ed0a4a 0xde2415c7770cbd 0xf0a496c4a7060a 0x20ae1d284ed1056)) (q (w 0xb1a497c4170a75 0x1e7c3b0493181fe 0x9401382788f3f 0x13b440983b69267) (w 0xe943984813874a 0x1fd610f87f4926b 0x13b249bc04b0919 0xcf42f7862f0cd2)))) (q (q (q (w 0x14843ce84cc8bdf 0xed445e85208f3b 0x24ee27282709273 0x9d249ec395067d) (w 0xda4230493f89ca 0x156e2ad80049283 0xcfa3cec50b0f39 0x6e414c494380d6)) (q (w 0x251e0458148928b 0x9d24a4c2b505e1 0x88c14c494b832e 0x7ec4a6c24f0eba) (w 0x25224a8c519129f 0x9d24a4c75d129a 0xadc19d419b8336 0x2556254889a92a7))) (q (q (w 0x5222ecc5db0bb1 0x255e176829b044a 0x8f24acc3950999 0x21cc4a4495b8416) (w 0x21ce1278273129a 0x2526024804d013d 0xa524aec0b909d1 0x119c244495f80a2)) (q (w 0x23a61d288e892c3 0x120245ac50b1169 0xc2c3a4496389ba 0xac109819c92cb) (w 0x5ac12d496782ce 0x1476252851c84b7 0x11a2196c2ff0659 0xbf418c44698606))))) (q (q (q (q (w 0xece18083b28633 0xc7218dc2fd0635 0x5a40dd431d85fa 0x6f60b481bc8377) (w 0x1312261c4a10985 0x128426044c58942 0x6760b3819c8983 0x67a0ccc1670331)) (q (w 0xb0c05f419f82ce 0xb0e0b387f4817f 0x6920d3c161034d 0x58c12641a582c2) (w 0x5fe0af817e849b 0x60a0c0c15f0301 0xa8446b418382be 0x214e25088528feb))) (q (q (w 0x1db246bc1f71211 0x57c3c142218442 0x15662ac80048edb 0x122a8c5510009) (w 0x15ac05840058aae 0x155e2cf81e88163 0x9320f4c5a103d1 0x170c159424d8b52)) (q (w 0xace2e282b28ad7 0xd0a2cfc5f30685 0x17e41a145a18bea 0x170e2fd83428b53) (w 0x11921a1c5fd0685 0x18e423245c58c6a 0x17d631b84648be7 0x136a232c63308c9)))) (q (q (q (w 0x196c26d45f98cb2 0x15ae340856a89b7 0x17e2159c6750565 0x18bc2bc45f98cea) (w 0x2c62ed80b08af3 0x167a2abc66d0aad 0x19b4232459f8cda 0x160e337858288cb)) (q (w 0x7a22a8c66f0aa1 0x19bc2d041e98cde 0x161632e85848b43 0x177a2c6c65d0b19) (w 0x19742e245db8cba 0x177e32485e08b8b 0x16a2002c6490009 0x18842be45a98c92))) (q (q (w 0x178631085e28afb 0x15622f1c6210c31 0x18842e145598c42 0x16262e685888b87) (w 0x16422bfc5cd0afd 0xd3400c45918b9a 0xc061808018869b 0x6217ec2fd0031)) (q (w 0xbfc00c45cd8d96 0xc0e181801885ff 0x621a3c3470031 0x1bbc00c435386a6) (w 0x17f639280188bf7 0x6230cc72b0031 0x1c4400c46218e42 0x18ce39380188c5f))))))) (q (q (q (q (q (q (w 0x6231ac7230031 0x1a5400c46378e02 0x5e00b83548033 0xd5231cc6cd06a9) (w 0x4c1aa400d801a 0xd5637086388027 0x2fa234c16d08d1 0x5742e640bf82d6)) (q (w 0xc0e0b683028b9b 0x17d22f9c1650be5 0x59423245f582ca 0x17160b285c488cb) (w 0x17f22fdc6c10bf5 0x1ba430c45fd8db2 0x188636886208c33 0x18ca317c6c90c5d))) (q (q (w 0x1b5431a46338dba 0x18de36286368c6b 0xa6a00cc68d0031 0x3c110463991aa) (w 0x78624c81e08443 0xbea324c17710c5 0x9143c146598f42 0x98c0ba865b848e)) (q (w 0x5c394465d84ce 0x19b63a8800d0026 0x133c2e8876f08e5 0x5dc254889d05f6) (w 0x18f443082608cdf 0x148c33e86770ace 0x123233ac1770952 0x238c13f4681835e)))) (q (q (q (w 0x14ea34ac6870d1b 0x8fa365c4c3042e 0x1fac131423f843e 0x204417b46cd89de) (w 0x12a44ac46e189e2 0xc842a946ef846e 0xf1e1e183c70756 0xc02380c2370fa9)) (q (w 0x14da388c817035a 0x1e3c3b146cb8d96 0x1c8e0d7848a8e43 0x133c2d8863f08e5) (w 0x12a40bb867504c2 0x8cc169866e8e4b 0x19d426987248cdf 0x1c96120827e8ceb))) (q (q (w 0x1c9e10f8227013d 0x944395c02f04e1 0x193c45b478391ae 0x8cc25482fb0baa) (w 0xea41d3884e8bab 0x20461c9833e8fd7 0x213e07b863b0775 0x11d2430c8ef067d)) (q (w 0x1edc1dd486382de 0x1edc40f8262913b 0x16bc2aa481f8fee 0x16be0a887da8aab) (w 0x22de27b866b0bb2 0x9cc01782150339 0x14fc29d84e104e2 0x235e0d081c291ab))))) (q (q (q (q (w 0x1e0e128878304e5 0x4a2477c0cd0aa5 0x108440a49098832 0x25a61c8834292b3) (w 0x14f2056c0ad01f1 0x171c16c40f989c2 0x54417c45c78aae 0x25b611982fa92d7)) (q (w 0x25be0b0815f0385 0x145c21983ad10b5 0xebc06f80c290b7 0x31407e825312e3) (w 0x36c002856e92e7 0x170c32284b6800b 0x191606680f08adf 0x111c4bac4030685))) (q (q (w 0x25643d6844292ef 0x9fa4bcc3ff0842 0x25f6066897b8496 0x13dc4bfc5990ccd) (w 0x26063db83b889ef 0x110a4c1c3ff0769 0xeda4c2c3ff0842 0x18943db87990ed6)) (q (w 0x3da4c3c4430c4e 0x82c0ce49898aea 0x263603681c89317 0x17ac19f498f82de) (w 0x264e03c80a89323 0x110428984030fc9 0xcfa4cac9590a82 0x27a4cbc06d0616)))) (q (q (q (w 0x111a4ccc08700fa 0x11cc36b43918722 0x23ba4cdc15f02ca 0x1e643c648ef81a2) (w 0x267628589268f1b 0x22224cfc50f0a49 0x12a444449a18efe 0x37c07287289347)) (q (w 0x238607488e0934b 0x269e13b824f0551 0xb2417b49a984f2 0x19ac2bd87f29357) (w 0x57c0e249ad89ea 0xc4443849af82c2 0xb344cf49b18966 0x12cc1ac88e6933f))) (q (q (w 0x26ce03080f691cf 0x19aa4dac63f0ccd 0xd8c23b49b78af6 0x1b44d749b986be) (w 0x26f628985409377 0x13d24dfc4d708e1 0x23dc29149c1936e 0x121e02d848691ef)) (q (w 0xeda4e1c0cb0c15 0x4c2fe49c5815e 0x7224e3c00d002e 0x3c24e4c17900c2) (w 0x13dc0e349c19382 0x13d44bf81c89397 0x1e9e3d381c892ff 0x22b433449cd81ee)))))) (q (q (q (q (q (w 0x2746073829c939f 0x21c24e9c2c90cc5 0x36a4eac35906ba 0xd743b340db8ada) (w 0x176c2fb456d86b2 0xb3417b49d78646 0x34009862093b3 0xcfa4edc733002e)) (q (w 0x174a426c445109a 0x277617c89899312 0x238c14149df80da 0x1d66036875893c3) (w 0x19b24f1c3a70769 0x1e324f2c4190822 0xbe42e7878d8ef2 0x15dc296833e93cf))) (q (q (w 0x27ae458847093d3 0x2924f6c89d0c4d 0xaec3c149ef80f2 0x23743fa819c8f07) (w 0xc1419d49f18542 0xb5425a852693e7 0x1ed41da452782e6 0x27d644189f08f6b)) (q (w 0x170a44dc89b05ed 0x10842fb49f78842 0x260e1d3898293f3 0x231a3f0c7e10b25) (w 0x7124fdc6050a5a 0x1e641d047e18fc2 0x1b411989dc8743 0x27fe202844293fb)))) (q (q (q (w 0x28060b5816704e1 0x1112501c5dd0645 0x1232502c0f70eae 0x1c7a503c3d909c6) (w 0x12a44384a09880a 0x27f2506c4051417 0x1de413f4a0f82a2 0x23ec17d4a118b9e)) (q (w 0xbea47dc2d50962 0x22341aa483b9076 0x284e18182ff02d6 0x11a23f8c5750fe1) (w 0x209c48e44698946 0xeda48ec27b079e 0x9ca3dcc4430f72 0xebc180472b8e56))) (q (q (w 0x1c964718724942b 0x246a50bc08b0149 0x139c13b4a1985da 0x21c03c86329437) (w 0x5544b980a70152 0xcdc02e8322943b 0xc7c19b4a1f867e 0x288e0d482949443)) (q (w 0x148a512c20702fd 0xb0428e4a2785a6 0x28ae05e83b29453 0x242516c62d0cd1) (w 0x10ac0a28143044e 0x150c2824091869e 0xc2c44e87c8945f 0xe544c886ee8f93))))) (q (q (q (q (w 0x1eee3dd84588ddf 0x24da4c8c4a70905 0x1ddc1e149378092 0x11c2221c4430c4a) (w 0xe4c3d14a31894e 0x1edc313877a8f47 0x12ec29e477b876e 0x1224040848a9467)) (q (w 0x124c233847a8103 0x22c10e809e946b 0x28e606285fa946f 0x257e127895f0ac1) (w 0x2020dec0510379 0x140a51dc49308ce 0x34c2ad4a3d8926 0x17dc1a183c7019e))) (q (q (w 0x24f6034893c878f 0x14fc28c8215129d 0xee24a7c8dd0a76 0xb842da4a3f8cca) (w 0x2906063894a8b6b 0x28e2521c86f0771 0xfac1db4a39818e 0x58c13e43eb87ca)) (q (w 0xf12523c161148b 0x1de432f4a4981aa 0x293613f8a4b89e2 0x19d2527c46709d1) (w 0x5440784a5185a6 0x2956211878e94a7 0x98a52bc7c10769 0x26d423847f98ff2)))) (q (q (q (w 0x56c22c49b589de 0x296e1c4845894b3 0xcea424c42d1091 0x195a4e7c4f1139e) (w 0x1a343094a5d8a16 0x29861cc845e94bf 0x4b2531c5670c85 0x16ac1314a65829a)) (q (w 0xf6c3e24a678cae 0x29a633e88308f8b 0x190a535ca1105ed 0x124c2804a6d8bb2) (w 0x29c61fe845894df 0x29ce1e8805307a5 0x29d6072832707ad 0x122253bc0e507b1))) (q (q (w 0x55c22d4a798652 0x29f606a828094f7 0x14ea526c4d31499 0x137c5394a7f89be) (w 0x25064a0853e9503 0x11fa541c2190989 0x10a440d4a8588ce 0x1fe63fc83b8950f)) (q (w 0x1162453c2d5114d 0x1e4a544c41502ae 0x85c2624a8b81aa 0x2a3e20783fa951b) (w 0x174a548c4970a0d 0x5442224a939096 0x14d40188278952b 0x11fc23e885f0636))))))))) (q (q (q (q (q (q (q (q (w 0x3ca54bc2a5031a 0x1e40914a998c76 0x2a760d881dc9537 0x77254fc3ad07a5) (w 0x129c2664aa1835e 0xe2422e4aa38a7a 0x2a9e02a832c954b 0x98a554c1af0531)) (q (w 0x69a555c2970482 0x84c0cc4aad8b1a 0x2ac614f8272955f 0x2ace14f818d10ad) (w 0x285255ac2d305ed 0x28561eb83d30652 0x1f4619480870fa1 0x2ade20a807f0249))) (q (q (w 0x2ae61b183e50685 0x1a0255dc0330331 0x12a44da4abd88ce 0x2d605980b4936b) (w 0x2a1e20683ad150d 0xbac42a8a3303f5 0x940eb4abf85da 0x196c1314ac1805e)) (q (w 0x12f625e84808cb7 0x208a55ec4951579 0x142c26d48238846 0xa042a188e30dce) (w 0x58c0b080d507ba 0x136e1d283bd02ca 0x9f43bc85cf05e9 0x26ba561c16302c2)))) (q (q (q (w 0xbb435249af8b32 0x173407186a4958b 0x93c13980b3158f 0x2b1442a87f50542) (w 0x2572564c15d0dbe 0x7ec2e684690582 0x5740c281ad035e 0x253a4aec24f0dbe)) (q (w 0x283c3698543082e 0x2b2414c895d0d7e 0x215413882730fea 0x93c0ae86df158a) (w 0xbac352494f8542 0x9c40c98ac983f6 0x57436f8ac510aa 0x2156150894f049e))) (q (q (w 0x257c05988870b99 0x201c15088550ac2 0x31c2e648558542 0x2cc35280e3129f) (w 0x2b061068ac0958b 0x21fc1d285f90b29 0x1afc1ed82330d9e 0x58c0b08ab30ca2)) (q (w 0x2154373850b02ca 0x266a565c2a10db6 0x1b5c25489271162 0x2154373850b1596) (w 0xa8412782730592 0x1afc2ea86d69163 0x20a436d84970926 0xb2445886d302a2))))) (q (q (q (q (w 0x2154373824f04e6 0x22c42a48ac50542 0x23e22eac855158a 0x2534458c6df02ba) (w 0x2522562c5d50542 0x7ec16185cd0426 0x1a9434582eb018a 0x1b7c0ae814d029e)) (q (w 0x25760c6895c8d17 0x2b2e033823113b9 0xa844a6815d1591 0x64c2ea85610dbe) (w 0xa841278ac504e2 0xbe4536899a82bb 0x57436b82330952 0x1afc42a86e70d16))) (q (q (w 0x1fd4138829912ba 0x25341278ac504e6 0x5762ea85610542 0x12a44b789111335) (w 0x124c35f86d70466 0x125436d45d5892e 0x19ac2ce89bb0d7e 0x1b7e18584748d17)) (q (w 0x19843b7868b0dae 0x1b8c0b2815f09da 0x1f9e07487e68d17 0x26ea345c15d0d15) (w 0x57c36f44f789ee 0x3da42ac6d702ca 0x253a488c4f1136e 0x93c14c81ad018a)))) (q (q (q (w 0x940ee495d853e 0x1a2c1498ac70316 0x253a345c0b3053e 0x2cc345829500a2) (w 0x14614f824f12ba 0xa6c06e80e30b99 0x62c45881a905da 0xa7c127827304ea)) (q (w 0x245a028c6a500a2 0x13dc37145cd836a 0x14602886bf02ba 0x9f20aec06701ed) (w 0x58c0b084f79496 0x1a9602886c70d17 0x5842a184f70dc5 0x13de02886c702c6))) (q (q (w 0x57c0b181610fc1 0x13dc28182a50d7e 0x1a9437180510d8e 0x140c15286bf00da) (w 0x13de35286e309ee 0x7142c987791489 0x1b1c0af816100da 0x125c36d47e180a2)) (q (w 0x13dc3f086bf1163 0xf0a27bc6a50dc6 0x26bc2de46a590fa 0x1bc3e8487d80da) (w 0xd861b083368fa3 0x25642e185cb05b1 0x9f456188e30d0e 0x79c0f1816302c2)))))) (q (q (q (q (q (w 0x13dc369851f04ba 0x132425580510d8e 0x1b4c51d86d71336 0x238c52341e389ee) (w 0x14436381e30c86 0x79e34586e283c7 0x14436386db03c6 0xa943f086be83c7)) (q (w 0x172e1b7831a89ef 0x101444b468b8052 0x18b40f186e702a2 0x144363827d0b7e) (w 0x1b6a36bc16102c6 0xf6c28385d58baa 0x78c37386d70da6 0x136c28344f789ee))) (q (q (w 0x14436385d50a06 0x13dc36781e30dce 0x136e2cc89ba83c7 0x1afc06a887d0501) (w 0x58c0b081e3054a 0x13dc36780510d8e 0x58c0b08a7c83c7 0x13de34185408503)) (q (w 0x14436381e303cd 0x78e1b4847a80a3 0x141a0f3c8670d8d 0x1ecc14045d58546) (w 0x144361815f0fc6 0x1b0c2d5861082bf 0x5940b18a5d00a2 0x1f2c3084163874a)))) (q (q (q (w 0x20320b2c0510d86 0x86426142818592 0x100c1c846d786ee 0x5960b286e28723) (w 0x1b6e15188b10a05 0x184426dc4db0b61 0x57c36386db0d7e 0x1b6e02886c302ca)) (q (w 0x184602886110d85 0x18442d8859912dd 0xf742ea45998466 0x22c41de815f0d8e) (w 0x1b9c2a185990d7e 0x57e0b286db02c6 0x17e20b1c37d08c1 0xd6c26645998a22))) (q (q (w 0x95449846c786c6 0x5842ea81e68db7 0x16ac3bc80510d86 0x21520f3c4db0d7e) (w 0x36c4fc46e38932 0x3c4222840310ce 0x1b4c0a883931132 0x40b081e707b6)) (q (w 0x1b3c02886c30006 0x15e42d5877902be 0x1afc37185b30c5a 0x18442d8863f09b6) (w 0xcc18d400182ca 0x14620989408007 0x2fc080851d09d1 0xddc54140db858a))))) (q (q (q (q (w 0x586150895e82bf 0x2ada0b2c0e50fa1 0x10244d841e782b6 0x8861a7822089b7) (w 0x23ea308c14f1595 0x126454b46bf845e 0x1d400380768d87 0x1de1ad89d480eb)) (q (w 0x15b2367c35b11cd 0xffc4ba456d8812 0x1b5e36b812c8da7 0x1b8e279881f0cc1) (w 0xed2373c17d04c9 0x11b449c47cb915e 0x140a236c4cf09aa 0x55c08647d18546))) (q (q (w 0x145c20887ee8fc3 0x11a623484e890ab 0x11d243ec36f0a7d 0x116a457c26514c6) (w 0x1e2c3b148b187be 0x12640ec478b81e2 0x23ee157827c91cf 0x271a49cc0d501e5)) (q (w 0x33c1e149418e8a 0x13b451684468787 0xc242558470929f 0x255417d495d89aa) (w 0x102446883b492ab 0x60a4afc77f0f6e 0x58c22d496f83fe 0x25d620b853c82c7)))) (q (q (q (w 0xbd24cdc24f1561 0xf5a4d7c2431422 0x28524d8c0470096 0x54004842f01be) (w 0x26ee0ac8142936f 0x1f924e3c3130771 0x19a24eac001084a 0xbd248cc4f11232)) (q (w 0x291633e8a118bb2 0x32523c24504c5 0x1982525c39b0732 0x44ca487190e2) (w 0x1976000865c932b 0x15422a6c0010a99 0x43f545518002 0x156e000855a8fd7))) (q (q (w 0x15622a9c0010aa5 0x42d245598002 0x169e00085a68b4b 0x155a2d1c0010b45) (w 0x40f445578002 0x16000800483d3 0x171a3f2c0010fc9 0x447745c78002)) (q (w 0xf1e00083c691df 0x1d0a000c0010cb5 0x69232dc4970932 0x169252ec5590b1e) (w 0x1e1414c4a638ab2 0x6bc24a848a94db 0x4340954a7d88ce 0x2a0e004802f0056))))))) (q (q (q (q (q (q (w 0x2a5e0c085590b0d 0x261a558c3db145d 0xffc3dc49878846 0x4c31a441f883e) (w 0x1ee639e8017001a 0xf4a55bc55b0685 0x21f2561c3af01c2 0x9c0ec436d86da)) (q (w 0x138429b41df83be 0x86410b812c90fb 0x23960b488e4958b 0xf5a489c91308e1) (w 0x2372563ca15065a 0xca42464ac9853e 0x6a44424acb8362 0x2216151829b052e))) (q (q (w 0x1202566c307156d 0x1fac1dc4acf8636 0x24a60d0892895a3 0x14e2569c1af0921) (w 0x11f256ac4a1094a 0xd2c23d80038006 0x12421a5c4a30942 0x24a443f4ad78342)) (q (w 0x122a56cc4a31166 0x12c1344adb8342 0x2b7e1828a2095bb 0x1222570c1770391) (w 0x128c571c48b00aa 0x29de1948a7695cb 0x1f92573c57b01e5 0x6f414b4ae98962)))) (q (q (q (w 0x212c56c41bd852a 0x133432a864d0b3a 0x2bae0d0887e8cab 0xc6a576c59d10fd) (w 0x2aec23d4aef8062 0x12840f78abb88fa 0x13c4364af18946 0x3544f34af380a6)) (q (w 0x2bd618588c693cf 0xc7c27a8669115a 0x2be618f88fe95ef 0x7d43a287cf08f9) (w 0x2bee25184a103f2 0xe82391c4a30e45 0xe86335865f11c6 0x9a257ec0c705fd))) (q (q (w 0x205c1e94aff87b6 0x2b4e2518ad29603 0x11ce102820908e5 0x2c0e16582d10b4d) (w 0x1c2a3dfc7bf05e9 0xf72582c405112a 0x5443de4b07877a 0x16162c285a28f7b)) (q (w 0x2c2628684010a41 0x1dee1d281510ef5 0x2c2e25184a108f9 0x122439e8aff0a01) (w 0xd443a580810372 0x122c3a54b0d8946 0x2c362518b0d161f 0x2c462458ae50375))))) (q (q (q (q (w 0x2c4e39983db0a01 0x225c58ac4170e79 0xb2417b85d70c5a 0x128429b83fd15aa) (w 0x2c5256ac753094a 0x1d4c29b8ad502a2 0x2c4256ac4a1094a 0x2c12588c4a303ea)) (q (w 0x1c6a582cad5054a 0xa9438582d30eea 0x2c4a56acb0d15aa 0x2b542d587791516) (w 0xa943858b050e7a 0x1d2a56acb0d0e36 0x2c3456a8b059622 0x105c29b4ad58a06))) (q (q (w 0x1cf4586c4a1094a 0xff44f688969623 0x128425282e50a7a 0x8bc3f249ed8616) (w 0xb2440f882c9627 0x1c2c3e383fd0a7a 0xe4c3a2830b13da 0x54425084a50696)) (q (w 0xd2e56a85430e7a 0xbd457d82330df1 0x684433482d924e 0x128c391848b0e36) (w 0xd2c4208ad48e47 0x2b9457f84889083 0x1cf43a584a306a2 0x2c121a8c5071082)))) (q (q (q (w 0x21061a882a1054a 0x19f447187230e95 0xb4c33a89270df2 0x1d4c28588410e16) (w 0x72c587434b8696 0x1d14585884115e2 0xd2e25183510696 0x22d21a8c16f04cd)) (q (w 0x242c19b46758592 0x125c3a5472388e2 0x242e1a586f91083 0xb2416989f10e15) (w 0x27b648581bf03de 0x195256ac24104f9 0x6fc235849b0952 0x8cc21187bc8cab))) (q (q (w 0x283c48547bd8726 0x2bc625587e495cb 0x279c38d4b05895a 0x255438582c913e2) (w 0x28bc3a9850b0cde 0x2b9439e823303de 0x2c2e48581bf0e8a 0x13e4587cae51621)) (q (w 0xb244f84b118696 0x142c33789550e16 0x279c38d8b110ea6 0x1d1411981ef1616) (w 0x15024f3c90b037e 0x2ac43a9850b0fae 0x1cf411989e70e66 0x1d2a3ebc90b15ca)))))) (q (q (q (q (q (w 0xd2c3eb89e78926 0xb3416a89d48faf 0x142c1c689551617 0x28bc58ac7530caa) (w 0x2b9439e82330696 0x2c5e3a287d71216 0x25f44e484870ab1 0x1de42cb85750b4a)) (q (w 0x1c6c17c85cf0ba6 0xb2416682d513e2 0x19bc285870b12aa 0x2c5c3998ab10ea6) (w 0x2b9439e823303de 0x7be3a2890b037e 0xf6c3998b111629 0x1cf4119834b03de))) (q (q (w 0x1d143eb890b15ca 0x19be4c482fa83df 0x7be1a589e703dd 0x1d843c787910d29) (w 0x2914493469581aa 0x242c11989ed0f1f 0x10bc3dd47d78e8a 0x1a5434187330efe)) (q (w 0xe243eb871b0ec2 0x242c119834b0caa 0x142c3a284a9029a 0x7bc35c8a2f0ea6) (w 0x11c23ddcae50e7a 0xc2c3b4863d08da 0x11641fe85210cee 0x107425486550712)))) (q (q (q (w 0x28bc3a9850b0f76 0x53448582330696 0x1d14572873d03de 0x148445e88ba88db) (w 0x107422e83fd0ed3 0x1f5c38d83890d2a 0x1d4c254850b0caa 0xf6c39983a5161a)) (q (w 0xd2c3a2846d09f2 0x7bc0a6890b0466 0xd2c4f38ae50e7a 0x11b61c684cc83df) (w 0x2c3a27cc2c905e9 0x1eee1a581ef09f6 0x1a7a3ebc8410695 0xe5435c845f02b2))) (q (q (w 0x1a5432a841d0712 0x1cf411984ff09f6 0x1c2c150871b141e 0xd2c249874514a2) (w 0x1eec3a987d70df2 0x27242a9465583de 0x68c3bc859712fa 0xbe443285cf0ba6)) (q (w 0x116c1fe879c8d3f 0x1ae4490842f0712 0xb542d1869f029a 0x1954399878f059a) (w 0xa8438d8a0f0e7a 0x2944254806d0e16 0x13fc27d84930e8a 0x1d4c285834b03de))))) (q (q (q (q (w 0x1f5c37c82330f76 0xd2e3e982f483df 0x1d2a32ac04f0659 0xc2c1dc41ef83de) (w 0x1e7603188ee8d3f 0x1f7413182050b45 0x7bc3a8806311de 0x10143e447bb8486)) (q (w 0x11d451284708f93 0x1f5e185881e8fa7 0xc2c420c40113c5 0x5cc11681c890cb) (w 0x19a445689969217 0xc5423a495589e2 0xb944ba447582f2 0x25d24c4c4a1094a))) (q (q (w 0x1cf425084a509f2 0x1d4427a866b0bb2 0x1be411984f983de 0x7bc3cf875093cf) (w 0x19ac2ce8ad893db 0x13d41198669115a 0x14824f8c1ef0ea2 0xe2422e83fd098e)) (q (w 0x1dfc4f6841d13e2 0x13d40a6850b0cc2 0x1be43a581ef0ea2 0x279c3a9854505f2) (w 0x19ac2ec873d0466 0x7bc3a886f909ea 0x27b61f587e493cf 0x1c2a4f8c06d067d)))) (q (q (q (w 0x68c2a94a259312 0x2b643a54a2f8b46 0x19a4456866b0b3a 0xe4c0f7875109ea) (w 0x1be637c89e70466 0xbd24f3c2330999 0xf942904ad98466 0x34c2ad4ae58a1a)) (q (w 0xb3c2914b0d819e 0x1f92587c7e50a1e 0x29f43a24b11880e 0x8243f2874b0956) (w 0x289258ac6f9099a 0x2be45694a2585a2 0x2c541a0874b096e 0x169c32386f9099a))) (q (q (w 0x12de16489748683 0x1c8a27cc4f90ea5 0x29f418f87450612 0x132c3a587e515a6) (w 0x26f426785110992 0x1e6411786f90a82 0x7bc3a884f50cbe 0x293401f81a48613)) (q (w 0x162c184871b0742 0x1e642a089bd03d2 0x1be40df84f10cbe 0x13e411781ef0ea2) (w 0xc260f787510f3e 0x1c2c3a284951059 0x13e637c8775124e 0x191e185888b1369)))))))) (q (q (q (q (q (q (q (w 0x2bea391c1ef0ea2 0x1c2c3918745092a 0x176437c84f905a6 0x1dfc3db866b0ace) (w 0x7bc3a884f10cc2 0x1d1418589b489f3 0x9f40d0848b092a 0x128c27c84d3099e)) (q (w 0x1d44278866b11c6 0x120227cc6f903de 0xbd2391c7450f9e 0x20b616a87cf845e) (w 0xc244dac1510f45 0x102a184c1ef0ea2 0xd7c2d4c5a90c2e 0x133417986e28c2f))) (q (q (w 0x193c1ad836306be 0xfac2d484ed0cce 0xc2427686610f6e 0x262438581ef0ea2) (w 0x1f92569c73d0ea6 0xbcc165834106b2 0xeec26c86cd144a 0x26243858ad3076e)) (q (w 0x199c3278669115a 0xc2433087b707d6 0x7bc3a8875309da 0x12dc17b43418e7a) (w 0x19ac2ec84a1094a 0x7bc3a8875309da 0x1db21a0c73d0682 0xfc0108a250596)))) (q (q (q (w 0x9f413f82650d9a 0xeec4c484d90e16 0x238c4be8ad3076e 0x19843db866b0ace) (w 0x1d4439e875309da 0xd661a0871b03de 0x262438582cb0f75 0x3dc2b385d905ee)) (q (w 0x13b4335857b01e2 0xd6438d81ef0ea2 0xd0639e87530682 0x1284252854b0a71) (w 0x176417b82c90876 0x7bc3a884f50cd6 0xd061a0875302a2 0x151440983fd1161))) (q (q (w 0xd0428f8309083a 0x53439981ef0ea2 0x12a4182872286b3 0x7d41f28ae513c6) (w 0x1be425184a103f2 0x1cf20fac3410612 0x7c55b41f986b2 0x3dc20480cf01a6)) (q (w 0x7e43e6881301e2 0x1edc335857b03ea 0x1ccc27a86610efe 0x1c2c0f787510682) (w 0xd660f4858a83eb 0x2ad2250c1a50492 0x128e27a866b0bb2 0x7d40f787510682))))) (q (q (q (q (w 0x2aa43a541f583f2 0x1be414f824f01ce 0x1d2c27c834083f3 0x7d435c81f90e36) (w 0x1c6c53e874a83eb 0xb4c49387450eea 0x142c0fa870b0df2 0x19843bf866b0ace)) (q (w 0x7bc3a8834109de 0x7e61ac81a483eb 0x229c44c89d91621 0x1dfc33585d902a2) (w 0x13d4334862d0cc2 0xd0428581ef0ea2 0x7be0fa83090842 0x19720fac3a512bd))) (q (q (w 0x14da184c26702e2 0x3642a9434187fa 0x219c0e0826086b3 0x1764471856705ea) (w 0x129618683ba8383 0x17f225bc2090999 0x1c0227cc0c7018a 0xf944f1465d829e)) (q (w 0x1be61f486568d73 0x1edc380c3a50d3d 0x1c6e27986610e17 0x148a391cb0d0685) (w 0x1edc34f44b5896a 0x1cf60d381c48e67 0x10f44e08b0d0da5 0x19843db83a5076e)))) (q (q (q (w 0x16c079474589e6 0x1d46586855b0e97 0x195c0c181e50499 0x162c2c383e90e7a) (w 0x15642f9806d078e 0x33c06a8b0d0aa2 0x1d4e1af877701a6 0x7242c6822d0b45)) (q (w 0x1d4c00f80210e7a 0x34c06a8799137a 0x143e28785228ea7 0x1eee01082330391) (w 0x195a4c4c06d01e5 0x25bc0e34a25855e 0x17cc37c41c5838a 0x156430d824d0816))) (q (q (w 0x33c06a835f161a 0x9741d2830d01a6 0x1e6438d89bd0f3e 0x19843db83b70772) (w 0x20ac279865f074a 0xf0419880f702a2 0x197c3bb866b0af6 0x19843db83a50772)) (q (w 0xd7c391424d89e6 0xfac1d283b70772 0x93427986610f6e 0x1edc1d283b9061a) (w 0x3ca126c4f30cc2 0x3da38dc3c50662 0x15ec3a2843d003e 0xe941dc83b70cd6)))))) (q (q (q (q (q (w 0x1d1627986610f6e 0x19ac2bd824d0e35 0xe941dc865f0eee 0x93627986610f6e) (w 0xe9438dc71b0771 0x2b4e11b84cc956b 0x1e6420583e90a81 0x33c2bd87510c36)) (q (w 0x1edc1dc83b706be 0x13cc32f866b0cc2 0xf1a30dc3a51056 0x197c3bb861b0802) (w 0xe941db83b906be 0x186e27986610f6e 0x197c17982670ea5 0x20ac33585670b3a))) (q (q (w 0x1edc1d283b9076e 0x26cc0e484f30cc2 0x186c18a801f0042 0x16742bd83a50772) (w 0x13cc33087b70cd6 0x1ddc3918ab48c37 0xedc1dc835f07d6 0x11ac48f4751874a)) (q (w 0x19843db87508ea7 0x13cc32f866b0af6 0x7d41a1461b8c36 0xee20fac4250a16) (w 0x19843db83a50f76 0x184279866b0b3a 0xcc4465461b8c36 0xe941e083b90ea3)))) (q (q (q (w 0x19843db866b0af6 0x108c279865f0eee 0x5ec133461b8c36 0xfa41a147bb85a2) (w 0xfa61af8b0d0a82 0xfa4010881904c9 0xee43cc866b0ace 0x19843db86eb076e)) (q (w 0x20ac279865f074a 0x102a1f4c61b049a 0x1854010826705a6 0x2ad41a1859f161a) (w 0x1ddc33585670af6 0xedc1dc835f0cbe 0x1bac1f483eb074a 0x13cc33087b70c36))) (q (q (w 0x1d441e0424d849a 0x1ddc1dc824d0e8a 0x198432f857b0f6e 0x9361d284f30cd6) (w 0x143a1f4c2d50969 0xc3455b44b5859a 0x1d1655685a28c2b 0x2542158c2b10cad)) (q (w 0x6e4246475183de 0x254628485409197 0x2ab60b882d104cd 0x2bee2a085110685) (w 0x2c462a085110b51 0x15a58ac1710ed9 0x170c2fa4b17810e 0x102420085f69633))))) (q (q (q (q (w 0x69e2c881a69637 0x185618383210c29 0x16a258ec1571161 0xac55746c78d8e) (w 0x1b1e1f286c6955f 0x25ea12fc25f0cad 0x12ec0cc465781ae 0x7ee0f781fa92f7)) (q (w 0x78231cc1ef0c71 0x7bc43441e183de 0x23e60f788f890d3 0xb0a428c1ef10a1) (w 0x7bc43942c383de 0x360f7800c90e7 0x5a009c1ef0025 0x7bc55f401783de))) (q (q (w 0x292e0f78a4a957f 0x2392442c1ef1109 0xd6c19b41ef83de 0xac612482b091cb) (w 0xf1258fc2070305 0x70a590c0d90642 0x3431b4b23963e 0x3400b862e964b)) (q (w 0x2ca600b8618964f 0x3400b80130c65 0x5c0098b249657 0x5ac0b38274964b) (w 0x3400b85fa965b 0x2cc603c8034965f 0x2a12599c03d0789 0x4c5944b35892a)))) (q (q (q (w 0xb442d24b29801a 0x12a423b4b378596 0x2cee0c68b349673 0x2b2259ec08b013d) (w 0xbac0fd4b3f831a 0x6145644b4185da 0x2d16108853e9687 0x2d1e39d8abd0e71)) (q (w 0x2d26168817b04c1 0x2ca20ebc04703ad 0x4c5974b4b8736 0x2c9e0098b26965f) (w 0x2a5e01082d1152d 0x2aa25a6c315156d 0x8bc3634b4f849e 0x7a40fa8313076a))) (q (q (w 0x162c2c885a10aa2 0xa0c1248043034a 0x7a61d283c504fe 0x15420fac30d1599) (w 0x6942c585a1138e 0x150406b83a10a22 0x1e6433087b70c36 0x1ddc1d283c10082)) (q (w 0xc4e41584ed0cbe 0xe8606e80e30c69 0x1edc335857b0e35 0x19841d2865f0eee) (w 0x201c35e471b89da 0x2b360fa83b8938f 0x13b433087b7074a 0x1c6c06980cf084a))))))) (q (q (q (q (q (q (w 0x1edc30d81e88e37 0x193c32f87770cc2 0x195c21284230cce 0x354276866b11c6) (w 0x16662f9859883d3 0xc4a30dc18d1509 0x132417a41e983d2 0x142c16983138a46)) (q (w 0x2d0430381fa950b 0xc7c55e86b68c0f 0x154c58d4b51878a 0x2d5638d879e96a7) (w 0x197c3cc835f1621 0x2d5421d871b09da 0xffc1e34b118f9a 0xe941e0831f168e))) (q (q (w 0x1ddc1af830d0616 0x1f3458884ed0cbe 0xffc30a43c78e36 0x33c1e08b110e2a) (w 0x13cc32f882b0eee 0x1c6c1d287cd078e 0x219a126c24d1026 0x156c2cc43c7834a)) (q (w 0x1666186830b03ea 0x1b920f4c1e90499 0x9360b386c511da 0x66c47c8b411445) (w 0x1ca238dc24f04e6 0x22ea3e6c0e301ba 0x239c33b87070f82 0xff4164820d1062)))) (q (q (q (w 0x1d9404181250246 0x18dc14a8b41026a 0x1c223b2c0e301ba 0xe943b28813835e) (w 0x7a43868157049a 0x239e24b848a9057 0x9cc0b786750d69 0x1aac476824f1566)) (q (w 0x271c3554a238d76 0x93438d8a22938f 0x261a559c8070eaa 0x2aca4c3c151080a) (w 0x1f3435d4ab383d2 0x2d0447c8b429623 0xa6c35d8b4385da 0x31c39481ad1622))) (q (q (w 0x7a43728ab3018a 0xc2c03486ee9567 0x1c6c51189c68ddf 0x3aa126c1e9049a) (w 0xa545a1821f03ae 0x75e12788f90352 0x5b40b488e70db9 0x3141de826f03ae)) (q (w 0xa540d7863283af 0x1232137c0e31682 0x1adc400849708c6 0x1ad40d6890d0616) (w 0xe941de826f01d6 0x28040c2816f049e 0x31c0eb83f5167e 0x75e559824d018a))))) (q (q (q (q (w 0xbc4388830311bd 0x21cc5a180c5018e 0x253414c8169035a 0x2acc12781d70ac2) (w 0xa4c5608b4083af 0x108c20288e8849b 0x1aaa38dc70504df 0x271e36288df9682)) (q (w 0x220c387812f0ec9 0xa3c14986c505ce 0x1c3436283a511be 0x1e12147c1d703d2) (w 0x1d963848293892e 0x237e0f481d70e1a 0xa52511c4970e11 0xa3e14788df91be))) (q (q (w 0x1c3c355882b0e35 0xa3c0d4829110d2 0xa3e06581d70d8a 0x936059824d0191) (w 0x1b141268883138d 0x204c0eb828f11be 0x20c091424d83ae 0x2d0409a812f0c6e)) (q (w 0x1b1435580e301ba 0x1c22126c24d03ae 0x13940f4870d11ce 0x9343b28294851f) (w 0x204c0f481d70e1a 0x288c0ee424d83ae 0x2d040648187004a 0x1b1414786ab052a)))) (q (q (q (w 0x75c0f4870d0166 0x9360eb8813049a 0xa62147c543125d 0x1c3438482938526) (w 0x204c12681e903ae 0x125c28141d783ae 0x1c6e0c485c0849b 0x75c151829f0e19)) (q (w 0x1a435041d783d2 0x204e4c085b88ecb 0x5bc400482b874a 0xff429448df84e2) (w 0xb242a284a908b6 0xee2294c51f074a 0x14a446f492f9532 0x20ac13f824109ae))) (q (q (w 0xf7c06a8695083a 0x55c1d283bd0616 0x7a438e81e90d76 0x9be06a826e8a53) (w 0x75c38e85290e7e 0xe6c336452983d2 0x135c46f49818732 0x1824471827f0482)) (q (w 0xb941d2830b0772 0x19b246fc1e90eaa 0x35446f49c78862 0x1d8a46fc1e90e3a) (w 0x354511c42314aa 0x75c29488de9567 0x1aec20e8b1c8a53 0x147c1de85450d2a)))))) (q (q (q (q (q (w 0x2b0638e873f11bf 0x15e458ec87b1569 0x2d0e2dc85bf0f6e 0x9c45a3c24104fe) (w 0x7a41fe8ac096ab 0x19f439282749583 0xb2446f8831023e 0x2b045aa871d031a)) (q (w 0x1cfc3a3818d0e3a 0x7a438e80d503d2 0x14a40eb871d04de 0x1bc4cc426f83d2) (w 0x6341728b548e4b 0x7a43aa81e90e8e 0x7ea46fc1e90e3a 0x87c0a449998976))) (q (q (w 0x9bc06a88de9583 0x75c0f4871d0a52 0x14a62e5847c84df 0x2a743a148df88fe) (w 0x217c18d4a9d8cb6 0x1a36346867c90bf 0x20ac31f89bf04fd 0x12a406a83b90c0a)) (q (w 0xe943a7830b16ab 0x2d5e3a181d70e32 0x2d660d5823903b1 0x31447381b10c5d) (w 0x23e413c893b0ebe 0x1c7c377869316b2 0x9fa364c4970d92 0x9fa5acc0d51056)))) (q (q (q (w 0x6840ee48139026 0x354079828300b2 0xee4304857b11c6 0x9bc24b83a50616) (w 0x9bc5ab81d70d92 0x3545a382748d93 0x2a74025848e968f 0x2d0c14184f90342)) (q (w 0x1b2438b80d5168e 0x9bc0eb8b57092e 0x18fc25488f689f3 0xee4404867b0c0a) (w 0x23de1d286c98616 0x1c7c44987ff08ed 0x2d623ffc30b074a 0xc2c3ff880109ae))) (q (q (w 0x13e40b781d7074a 0x2c840318a5c89f3 0x17fc2bd877701e6 0x184a3ffc0d50c12) (w 0x292402e889395ce 0xee454ec61503ea 0x1094141897d0ffe 0x6fc1d286951686)) (q (w 0x13e438b874901aa 0x93438c44f983ae 0x2a4438c4ae78a86 0x2b9e1de8ae707ba) (w 0x3544be87ff0505 0x6fc3ffc60911c6 0x2b9c18583a50772 0x2b9e27c826f03ae))))) (q (q (q (q (w 0x2d1e2a1824d0e85 0x2d1c1ee8a910e85 0x9bc1de84f915ce 0x784345847c89f3) (w 0x63424c84670c36 0x85c1b784c48c37 0x24fc13c847f08fa 0x172a345c18d0932)) (q (w 0x172e23f847d0062 0x10940fa80370c65 0x25f41dc8a41018a 0x3543ff86951686) (w 0x6fc1d287190e9e 0x126434585cb09ca 0xf742a1861b031a 0x13e424c85071016))) (q (q (w 0x9be13781d7077a 0x180227cc23b0e49 0xc7c5244601880a 0xc441b18a3e8c37) (w 0x1a2e2578ae886c7 0xa0a392c0c50c5d 0x5a415c0d51056 0x1bfa573c40f082a)) (q (w 0x1c1c46681d716aa 0x2ba61d2826f0e1e 0x684384846711cd 0x1c340eb86ff1056) (w 0x1222415c26f03d2 0x2d0c32b4b4784d2 0x2d1c01b81f516ab 0x1c242338851068a)))) (q (q (q (w 0x1a54212882b060a 0x35424c870f077a 0x7a438681d70dfe 0xed2415c26f15d2) (w 0x133c17446658cca 0x12a41da86651012 0x150c126870885d3 0x7a4137870d1056)) (q (w 0x1c1455986fe9057 0x9be0eb826f1056 0x20ae1d287ff0771 0x1c740df87470616) (w 0x7a413782a503ae 0x22ec3d28b2095d3 0x29ec35d47a5874a 0xef41ef851f0a8a))) (q (w 0x10741fe81e90e7e 0xa9438e8695054a 0x1fc407a4b5783d2 0x22fa5acc069046e) (w 0x1d34269849508ce 0x63406a8b4304fe 0xa9438e82a503d2 0x45fcb5703d2)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,11363464594522737000452),(1,8707908163813707972805),(2,3173083187703512612868),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,657604719426961424),(40,77380587521266241387331744),(58,11275468937),(59,229254953050189),(64,1121523866068074593),(72,557139212270719285252192338054),(73,11275468809),(75,53331011903520),(86,155037179535383),(88,15975249690491451785235),(90,8191075032088595030158),(95,100067639189659),(109,76170665509898944110649499),(124,1139540462862303411),(174,153934379614225),(175,16913375373),(176,1121500773102297223),(177,9445746396616225054880),(178,8523364128893101547655),(191,10773132750418941878276),(192,10773348923201055662084),(193,10773348927599370608644),(200,436899746758787080),(204,810742502202318980),(205,828761849185280148),(206,1026915284316102788),(207,1026919682631049348),(210,161630893957126),(211,224853752078342),(221,819750800968704134),(222,69520245219352135872135336),(224,15975150614050240872489),(226,732948758531360015135107252228),(230,833265998501306502),(235,100616656052276),(239,8560118009301034123397),(240,76171514145718916993065096),(241,8560320698774741164228),(243,1013422626436186257),(244,991319),(247,1040433780048076967),(250,49482653908998),(252,261232970327973894),(253,102266259734690),(272,557135889458790364289495687303),(287,105015240130704),(294,1153058409308160169),(301,837769598330101906),(303,124826092322162294972129317),(308,117661570228358),(311,101166411866164),(320,1153060607592603709),(327,1139548161390158012),(329,75264155495535668031176854),(344,15237452002731642806327),(345,15385134029617613914138),(347,22079488068),(348,1135011022027194523),(353,105015844151461),(354,124258908332187),(372,563005484933201988),(382,887298196832829572),(383,896305396087570564),(384,950348591616016516),(385,124804368744580),(388,1387141674136051718),(393,1711543788650840124),(396,15302492357),(397,13691822212),(398,15302434948),(405,18790744069),(406,126457663250566),(416,1153060609606910045),(417,27381153868),(419,923326993851793540),(421,25703186480),(422,932334193106534532),(424,169335864131637),(425,986377388634980484),(426,119860593524899),(428,14647106637931078631428),(432,1477240606530576454),(433,454917444675977293),(438,1153060606586691772),(456,193520556679200),(464,8264965591174996852832),(473,119861130453138),(481,1540282755446358035),(483,11438305414230495789062),(500,1711436586065633325),(501,22817792091),(506,1121499673590669476),(527,436899197473144864),(539,1396146124611698710),(545,29319919527919614859411478),(562,26106167395),(564,1126026365982359730),(566,202317387898928),(569,1603336999258267693),(570,1603336999258103813),(579,1261038134985228295),(592,2029371555880987058182),(593,68727597342752),(594,22817767429),(602,208915598770235),(603,1657368647431487533),(606,8449626711987856973988),(608,138554371768492),(609,130307430383788),(610,138554371571884),(621,229256563826765),(635,27918286942),(636,6383334645812132192391),(647,1711436585125773371),(654,138555311210682),(659,37783433323425291303231529),(660,8560320698773935521924),(662,3481929),(663,227055459819558),(678,213856219611140),(679,162730472685604),(680,216055242866692),(681,218254266122244),(682,68725651243061),(683,26105823276),(684,222652312633348),(685,224851335888900),(686,7748447747163028619411),(687,1878069770264739893),(688,1121500773102297238),(689,3022969),(690,238047824592932),(691,3547445),(692,1585320401456996384),(693,15237560077027937501210),(694,1711554783766782029),(695,4575283477620973994028),(698,3449113),(700,3514649),(701,3547417),(702,3318043),(703,3350811),(705,3219749),(706,19663372332),(708,3350821),(710,3252519),(712,3350823),(715,3449129),(716,15384953890579717177350),(718,3547433),(719,26106085452),(720,26374520908),(721,26575585324),(722,27112456236),(723,27448000556),(724,558499136593936460),(726,1544788004810915872),(727,21475631145),(730,1031425482020004013),(731,2548009),(733,3449143),(736,9335097462319832473764),(737,27179827276),(738,26643038307),(739,558479892791328812),(741,1044961022799282325),(742,1044962122512392367),(746,1121523865061089449),(748,3547457),(749,3252551),(751,3285319),(752,3318087),(753,3318109),(757,3023177),(758,176473763921928),(759,66525822763016),(761,27381235811),(762,27112800355),(763,26575847500),(764,1878068121400131634),(765,756685010740740136),(766,1026900988382969956),(768,563003285238448150),(769,68727664844892),(771,549700692219197857197966221462),(773,153934379614230),(775,3449175),(776,335889),(778,405371799984447506),(779,558499136593936453),(780,1134987379439861884),(781,1540340479806816311),(784,963850593599782998),(790,3514721),(791,819735405523927094),(793,126453636186244),(794,1008886589873487968),(795,810728206269186100),(796,8523251547150365327510),(797,2793753),(798,3449189),(799,3481957),(802,153935319138323),(803,186925366321253),(804,13135468948546837192745),(807,3481969),(808,1121523316177961144),(810,126457663250575),(811,170430141227027),(812,66524480405536),(813,136904835407972),(814,991249),(817,68727597662268),(818,3984951637365872017476),(822,1117012568181407864),(823,32988570320904),(825,67707446749699107198189704),(826,103912238260260),(831,18858262596),(832,8560329705973257527465),(837,68726792339514),(838,209460656488470),(842,68725785681975),(847,22817841234),(850,28412966863738020437475350),(855,86871217586308),(860,186923352809540),(863,68725651120160),(865,77682819084263437972709545),(867,13577362137386958168112),(868,68726255403068),(869,9445872513899271258316),(870,66524480446514),(871,14021128846212858519629),(873,27381211229),(875,8744783632612264771732),(877,9224227824150620070047),(879,195719848542244),(880,8120664096),(881,66525017374773),(883,1387164214124494853),(887,8389435409),(892,15237452008780970213426),(896,22817841239),(901,27985223767),(904,522466313918402277334697787524),(909,9335097462319832473769),(912,51682885427222),(913,405371800319614980),(914,6715430076285440786486),(915,7047444454062500708488),(916,1116972980930379896),(917,846777897163571333),(921,27985223762),(926,89471357580214822426968070),(930,261238468154548230),(933,153934379532295),(936,626473526762809314453939830934),(937,1531322836131176500),(939,2892057),(940,436900847075794976),(941,101167217877125),(942,855785096552554646),(943,846777897163497605),(944,25636610142),(945,188022797295638),(946,136349106503689),(947,14021056788619290443844),(948,4612235516962333753426),(949,25636356179),(950,2140020491276085411844),(951,3416421),(952,195735887585316),(953,3468379737510031573000),(954,169328817659957),(955,3383639),(956,3383607),(957,6510313559),(958,30240126795798),(959,3416445),(960,1589839396126556220),(961,9261292448533922095272),(962,127558852436134),(963,153937466810400),(964,66498963579883553704525964),(965,51682885238806),(966,227055459819542),(967,563017030409093168),(968,1540282755446104086),(969,170427993726998),(970,105015374364819),(971,22817767511),(972,3383679),(973,6936791011218947203212),(974,218256749289481),(975,8389599326),(976,2629753),(977,66526963810336),(978,454914145738219527),(979,1265537886321934344),(980,23555948620),(981,1445708812874547232),(982,3137889),(983,27716960350),(984,3121461),(985,2548021),(986,13135613059886018494500),(987,3416405),(988,1008926177124515936),(989,169331569106989),(990,6510272553),(991,20737130544),(992,3449173),(993,369332556396904484),(994,9187491976835109216406),(995,436899746759082016),(996,68727597736033),(997,414376251064090632),(998,9150409306713055330424),(999,21475328045),(1000,1153058409375260841),(1001,881501563282706316697627066372),(1002,8120565792),(1003,229254952878133),(1004,247724370334842902),(1005,21475172384),(1006,66524144902180),(1007,544965795038437381),(1008,8302016720153452175506),(1009,169328482099236),(1010,49483123998764),(1011,7932928714643804070023),(1012,103366442524819),(1013,45634832875524),(1014,1878069772278341724),(1015,1153060609606779061),(1016,18857984032),(1017,18790817824),(1018,1121499673590669445),(1019,3416373),(1020,369332556866691122),(1021,369332556531146788),(1022,1531349229711802420),(1023,1535775307192524840),(1024,454917443937665060),(1025,92370050818182),(1026,1044962120432017577),(1027,1139511873076895892),(1028,3514709),(1029,1153058409375244457),(1030,1153060607593250925),(1031,3449209),(1032,180326417072136),(1033,369332556531122198),(1034,25636356187),(1035,950360688727212182),(1036,25636356147),(1037,9335052421375286984858),(1038,7674638263316085088398),(1039,229252738285621),(1040,1126021967399051411),(1041,1720563080654151702),(1042,210015110307927),(1043,101166009729078),(1044,1153058409375260853),(1045,47833319661608),(1046,21475860525),(1047,32988906012704),(1048,208915598639164),(1049,208915598770236),(1050,138555311251631),(1051,8560320698774472663204),(1052,3221487638),(1053,209460992016416),(1054,2793769),(1055,2531625),(1056,186925366075460),(1057,1017933926738911410),(1058,1400688211777126460),(1059,2582850441485029261320),(1060,68010194893611054185111712),(1061,3449161),(1062,3579091732649654616072),(1063,50582098542600),(1064,9298203974172413624516),(1065,76171071437359852419358856),(1066,140754468692149),(1067,828762948898160788),(1068,2793801),(1069,139102919516319),(1070,67708037108559861022572640),(1071,76473118411324069235687556),(1072,3579082725450399875080),(1073,1603372183831986244),(1074,186925366157403),(1075,170427993727014),(1076,139100905914530),(1077,26391030841376),(1078,67102098387169056237207694),(1079,1603340847750471748),(1080,1697916439925325892),(1081,6789226077373598974100),(1082,1040454673789214919),(1083,1126024165750956215),(1084,1017933926738911415),(1085,3514711),(1086,1153060608667254963),(1087,162730942472230),(1088,105015240097950),(1089,12819210398),(1090,75262642858011976906588310),(1091,1139511873076895877),(1092,208915598770268),(1093,22817824836),(1094,1139534965237235890),(1095,1044962122512515238),(1096,193520556818464),(1097,23018520584),(1098,8389361717),(1099,193520556802080),(1100,23623114844),(1101,563017030878855200),(1102,27985150020),(1103,8389402677),(1104,162730472685576),(1105,1121523316177813670),(1106,117658348609669),(1107,208915598884909),(1108,1711436586065240109),(1109,27716984926),(1110,3514697),(1111,3726683693039764258852),(1112,77380403053828803833544864),(1113,180325276237865),(1114,68726255222820),(1115,8120967209),(1116,22817841244),(1117,186923755470930),(1118,3121493),(1119,567032457527291429783081844823),(1120,1711436586065633372),(1121,14564376673),(1122,8302007728900404797638),(1123,180324605132841),(1124,180326685523976),(1125,8560329705973257527431),(1126,125356405727284),(1127,125356539945014),(1128,14020088513049064480837),(1129,27985150034),(1130,633901773084911518939671339176),(1131,1333157302144147492),(1132,1013430327178879174),(1133,972895730301067411),(1134,846777897297813668),(1135,1044961022799282308),(1136,9150553435095270719608),(1137,3547447),(1138,1477231810236170308),(1139,1121523315976249510),(1140,51683221233686),(1141,180326417088553),(1142,1121496924677243028),(1143,218256749289476),(1144,810740300292784168),(1145,180326417088580),(1146,563017030879117394),(1147,68726255444028),(1148,103915996954786),(1149,1396149423549374502),(1150,3984933619668022067232),(1151,180326685605958),(1152,1130506872711053460),(1153,77380587498732848476881044),(1154,1062975421308764229),(1155,2531609),(1156,9334975842585475760268),(1157,1333121018059104264),(1158,896317493198864519),(1159,1531393202660483108),(1160,8120434696),(1161,3984951637364395507720),(1162,8117414164280978440340),(1163,127558852845734),(1164,66525822763076),(1165,8523251547150365376687),(1166,569517405619501529370367164550),(1167,1531349229711843380),(1168,77379554463065167451390111),(1169,9445746394416664912032),(1170,9445746396066469306528),(1171,1711436586065633340),(1172,127008760193063),(1173,13134568224771730079753),(1174,8117504253864033755205),(1175,45084540321800),(1176,9224227824150620029087),(1177,846777897163235461),(1178,15436791891),(1179,1044962122310688903),(1180,153937466810376),(1181,1022420481855627428),(1182,22012264465),(1183,1022418282630906004),(1184,1026940575633997924),(1185,1477224662806372369),(1186,8523224525002509566087),(1187,67102393539577835217404049),(1188,6494006103054195196039),(1189,8449437547608159715461),(1190,828762948898250902),(1191,544988887400448032),(1192,25637642334),(1193,45084674916360),(1194,66527232131113),(1195,67102172214685994126139542),(1196,25636380763),(1197,97318457376933),(1198,195719848419405),(1199,1878069772278186061),(1200,127558852845766),(1201,1130533264211607716),(1202,138553766936645),(1203,125355601207437),(1204,224306882363473),(1205,21475631152),(1206,175925887311904),(1207,10773348927599706152964),(1208,7932901679850289528979),(1209,118209647992979),(1210,1139548160517742780),(1211,15054128484548182933536),(1212,6510305312),(1213,76473302878739515617616004),(1214,20804198419),(1215,544961945942654984),(1216,9150598490336890331256),(1217,186923487027268),(1218,193520556793888),(1219,8389402711),(1220,18790817814),(1221,1026918033095172228),(1222,162730942472228),(1223,162738794266665),(1224,1044961020786016365),(1225,7674638256168252801157),(1226,14094897792715554684972),(1227,180326685605929),(1228,9335119980315284979874),(1229,846777347407683732),(1230,208915598712892),(1231,208915598639163),(1232,229256563884124),(1233,208915598712924),(1234,9150553421901131186296),(1235,74960337625144171764678804),(1236,9150431836806961201300),(1237,21476384800),(1238,8120508448),(1239,270246217769156630),(1240,999917878961578119),(1241,153934379614213),(1242,8120967262),(1243,8523409190731656716435),(1244,1603336998922854436),(1245,68010268423848631332905102),(1246,25636356155),(1247,1603340847750348851),(1248,8120434710),(1249,153941761663008),(1250,186923150925843),(1251,74961702855362755492569208),(1252,1333121018260430853),(1253,544961945942671368),(1254,216195324518334472),(1255,66525151657992),(1256,7932955736241568268447),(1257,103912238424156),(1258,427889798456754220),(1259,405371250564194310),(1260,175930249535520),(1261,981902380337037398),(1262,3221487624),(1263,3221561376),(1264,238047958712342),(1265,186923151482948),(1266,1139547059999326328),(1267,202317387923497),(1268,154486752968712),(1269,1715930838434857028),(1270,1531276105209036844),(1271,7674638256168252850309),(1272,180325276221481),(1273,180333127974920),(1274,616563055383340424267178508446),(1275,222657614962764),(1276,217709812637772),(1277,187471430713385),(1278,335904),(1279,1585335794821480480),(1280,103366442524835),(1281,215510050988038),(1282,436900846270414856),(1283,70126220933327874010955926),(1284,1135007168165814326),(1285,1878069770868981828),(1286,1878069770869022788),(1287,794665),(1288,29058629680),(1289,626461136084909589234153734276),(1290,69823657410009289765077124),(1291,62870636662092569238446220),(1292,8523224525002509770911),(1293,950362887616233620),(1294,569517405508739995735159873672),(1295,1477359903944867908),(1296,180333262274628),(1297,53332152868886),(1298,15237560097920202022971),(1299,1711436586065690677),(1300,138555311210687),(1301,119861130453143),(1302,3088737),(1303,17531453724441157293981700),(1304,1603411766250586180),(1305,9335178527112722612397),(1306,1121526065091354820),(1307,52896666541324006669254792),(1308,815243901531111464),(1309,136904701681761),(1310,1153058409308528824),(1311,486444291670556740),(1312,1031425481885761669),(1313,1603468391569203268),(1314,25568968752),(1315,169328817692725),(1316,1540278906820018231),(1317,1013429776952729733),(1318,67628085731350),(1319,1126026915805282482),(1320,68726255165481),(1321,18791276566),(1322,1544788004340949014),(1323,231453372334148),(1324,8302034753247350751377),(1325,8302034753247350358097),(1326,180165426779570180),(1327,188569935560726),(1328,77379554490087314904318097),(1329,261232968851308548),(1330,990895282047778849),(1331,4501446951832616607794),(1332,237502900961340),(1333,270246217567698966),(1334,8560329682882506571926),(1335,1153058409308528856),(1336,8302034751047790231645),(1337,999917878962176135),(1338,8191327264457945768071),(1339,8523395679382683246727),(1340,1044962122311327879),(1341,9445746397716005191839),(1342,127008962437289),(1343,1153060607593439420),(1344,1130525566757953671),(1345,66498963705999737574637701),(1346,208928685137973),(1347,1139534415481462938),(1348,8302034751047790600351),(1349,170430141227061),(1350,138554371571901),(1351,9224385468831423414426),(1352,1121523315305283753),(1353,2695489),(1354,193520556818512),(1355,247608864078205897098620190726),(1356,22884302856),(1357,6936696432327499325573),(1358,27204041044131088179576850),(1359,999919528296767638),(1360,70126220762173494038659208),(1361,111230510583068046844887088),(1362,9445746397716004733009),(1363,126457663250599),(1364,8523224525002509721750),(1365,93094298701837402898923573),(1366,169328347815977),(1367,98967322140813),(1368,1139547610023649464),(1369,6510272567),(1370,1540418008328626198),(1371,405365749113208836),(1372,224307687710813),(1373,71335183677961894102401192),(1374,1040457421293019305),(1375,5132068668962635908014202881851551),(1376,67101913924231918769062030),(1377,999917878961954963),(1378,1067474069577007252),(1379,549710667369995814319500083332),(1380,846777347407683748),(1381,8560329705974398263431),(1382,1531273356832292870),(1383,8707894651364081696900),(1384,1531265659311276036),(1385,202317387923473),(1386,170436315242534),(1387,127008761233447),(1388,21475328041),(1389,127558852821031),(1390,117661570228361),(1391,180333263233104),(1392,10920927384338698674184),(1393,127558852821127),(1394,1711436585126060123),(1395,123709890871443),(1396,1026920232184897588),(1397,162738928484393),(1398,238047488974886),(1399,13691822229),(1400,490947890760859692),(1401,67102725612504056029503623),(1402,180326685524009),(1403,109409527963689),(1404,180333262446672),(1405,224326008422476),(1406,7342619381939397869702),(1407,9187491977934352736390),(1408,67103352950426848959185046),(1409,27448025141),(1410,59930162446394),(1411,15034163287),(1412,208915598770267),(1413,563002186062725181),(1414,224855966539780),(1415,114852565035846441864962092),(1416,1116993323036344440),(1417,49483123998769),(1418,17531379923951863141023748),(1419,59847953106111429574983815),(1420,54982225903692),(1421,26576134237),(1422,1932231175909859350),(1423,10773389486384832880644),(1424,1540278906819895303),(1425,6004316232610755275095886044381188),(1426,981897982156111924),(1427,981897982156128310),(1428,1135026966690889852),(1429,126458468614348),(1430,101167217795220),(1431,981897982156013608),(1432,7231862348606625349765),(1433,12617964804666367746055),(1434,1040457421158686884),(1435,27112480821),(1436,1603350193599184932),(1437,1040457421158785193),(1438,53199193144132843315757192),(1439,1031427681043259561),(1440,860288145685758111),(1441,20871569430),(1442,9445872506202152607909),(1443,8560329705974331457670),(1444,1387164214124494893),(1445,76170628652454438862200956),(1446,3726647668641865285638),(1447,8523224525002711048342),(1448,846820204626642571733232140310),(1449,563001081920012292),(1450,47832446976019),(1452,2147663889)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2695900,get4 s2695900 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2695900 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe9445f81510c01 0x7a4152871d01aa 0x16a41af882a8c03 0x119c2e582769057) (w 0xb943a68241092a 0x63406a8b4304fe 0x1b1a45fc1e90eaa 0x180445f4b5785e6)) (q (w 0x75c152871d15d2 0x1aaa137c1e904de 0x18c5a9460182ae 0x1ddc4be80f31642) (w 0x18242ff88e30af6 0x1bfc06a83a5123e 0xa0a45fc26f03ae 0x1564471858f034a))) (q (q (w 0xe9445d87a50c12 0x15ec4be80f300c6 0x22fc1db860911c6 0x1bfc0df80d5074a) (w 0x1e96137870703ae 0x1c8245fc9e901e9 0x135c1b149e981aa 0xf9447185a904fe)) (q (w 0xe9448f89e90c12 0x75c37f870701aa 0xeda1b1c26f0f4a 0xe941b187a58ffe) (w 0x9bc0eb86ff037e 0x228c3bb861a86c7 0xe941dc87090bfe 0xe9454e81e90e1a)))) (q (q (q (w 0x25f414181a101aa 0x186e20080d51686 0x20aa48fc31b10a1 0x35439083e50c36) (w 0x6fc0eb86ff06c6 0x14b419e436384de 0xd8c1d287a48c37 0x9bc0df81d70dfe)) (q (w 0x1e960a78b5886c7 0xd8a415c41714f5 0x9bc37f80d51446 0xc2c33241d783ae) (w 0x10342098b2484df 0xe94121881286c7 0x1eec0be80008ccb 0xee4304856704ce))) (q (q (w 0x204e02e80f28f77 0x1f5c3dd857301a6 0xb4c53dc3a50616 0x1ecc5454a9d83ae) (w 0x29ec0eb47b38eea 0xc7c402874e95d3 0xa4a5a9c3a5078a 0x1ddc5a94293835e)) (q (w 0xee43a785ff092e 0x17fa5a9c3a512ca 0x97e1dc880104be 0x2d662b386e714c5) (w 0x33c069860909ae 0x25945a983b904be 0xb442a28a9d074a 0x2d4e0eb8ae90596))))) (q (q (q (q (w 0xe944b28af1147d 0xb2c5a98511099e 0x75c54e8ae905a2 0x1dd45ab83b695d3) (w 0x16f43fb87b70c9e 0x2a2c3be87210b72 0xe94574871f01aa 0x16f654e843b03ae)) (q (w 0x4d4041820d0251 0x77c27282951682 0x37407185fd11ce 0x196c36c81af0526) (w 0x22541fe865b8e86 0x2ba60eb86b502ae 0x19f417a84c9144d 0x2bc63fb85670ba2))) (q (q (w 0x1c5c5a9c24304c6 0x142c0eb82d315d2 0x2d5e5a18a8a95d3 0xa8c38b8b5b81aa) (w 0x75c2de874915d2 0xc144c845bd8a8a 0xb4c3bf881f144e 0x18342b383511323)) (q (w 0x17e21a8c2d30c26 0x16e418384251632 0xe9413f86650e42 0x98a309c50b0486) (w 0x10040fa46658ace 0x182433e83b91062 0x184c06c80d70cca 0x2ba612182d3074a)))) (q (q (q (w 0x202455a4b5d88d6 0x16ac2d987770af2 0x239e0d788e696bf 0x91c5334b6188ce) (w 0xd0c319801b0ab6 0x2c6406e80e3157a 0xf145a8831f0642 0x142c169846b06a2)) (q (w 0x100420483a50196 0x2c660eb8499112a 0x11f41b78ac50989 0x5bc23385cb08fe) (w 0x2d7c1fe82670e32 0x12643568157112a 0x2c6430980cb05a6 0x184e065846b03ae))) (q (q (w 0x129c1dc88bd144d 0x2c6623f847d060a 0x207c5a8c57301e5 0x91c55b8021003a) (w 0xf1413182670642 0xd445af84090802 0xb4c24c83a5112a 0xcfa1a8c50b03ae)) (q (w 0xbdc26580ef03ea 0x26442e885e905ea 0xb4c2aa84010a16 0x22122aac0d3019e) (w 0x15540b381891682 0x1ada2aac1d70932 0xd4415185550526 0x5bc2338b1886a3)))))) (q (q (q (q (q (w 0xe945af82670e32 0x2b322aac50b05a6 0x5bc13385b31012 0x34c38c84671632) (w 0x22542008555019e 0xb4c23583a515d2 0x155624c850b03ae 0x15142de861306a2)) (q (w 0x184e5b0874e86a3 0x32c3098b570e3d 0xa4c3a7461383ae 0x184e30982a30527) (w 0x184c442cb5b0e3d 0x16f40eb854506a2 0x23fa2a3c54706a3 0x2a7439c45bd8bd2))) (q (q (w 0x75c44f83510c27 0x2ba648682fe9323 0x54406584230f15 0x2c661a889910e82) (w 0x151c15189910525 0x3543be42939632 0x75c1498b198e3e 0xd444c8874102a2)) (q (w 0x126458385d48527 0x151e1a885470526 0xd4438a8b5d03ad 0x75a149c5470526) (w 0x1c7a149c293113e 0xa4c3a085471566 0x238c545429386a2 0x102420087e486a3)))) (q (q (q (w 0x264624c85068a8f 0x19ba174c30b05d1 0x53c034866f846e 0x19b41cd86a116af) (w 0x118422d81630856 0xbb414e4b5d87be 0xff40ab8b5c96bf 0x7a41de88950d76)) (q (w 0xa4c39f81d705a6 0x75c44f81e90eaa 0x1ad25aec1e90eaa 0x1f425b1c2d314f6) (w 0x133c51f4b658932 0x2d8c0ab865a947f 0xa8c44a83fd153a 0xa4c5ae8b6503ae))) (q (q (w 0x1ecc2aa87168cb7 0x75c1698b5d153a 0x93232dc65b0aab 0x2a763a787b38546) (w 0xc2c1dc83510c11 0x2a744424351874a 0x2d7414981d70cb6 0x75c44f86128cb7)) (q (w 0x196c1498b5d16ca 0x2a7438f45558aaa 0x15545ae829306a2 0x2d9458c435183ae) (w 0x1d040a883510e92 0xa4c0eb865b0aaa 0x1014174429396ba 0x155618f848e86a3))))) (q (q (q (q (w 0xcea15bc2b71021 0xb2c296876d003a 0xee43fc860505a2 0xbe2309c2430ff6) (w 0x1db60a9865b846e 0x22161dc8617076d 0x147c1d28a9d8f6e 0x184a58cc4250526)) (q (w 0x195c59083bf03ea 0x2c642dc860d04fe 0x75c12183a5084a 0x15442c583c68c27) (w 0x90c52f8762878f 0x994168818094bf 0xc445a64b1984c6 0x9fc54e85b88623))) (q (q (w 0x13325a6c243074a 0xefc07882f3160a 0x55c22c838911fe 0x15ec296864f082e) (w 0xee416586090c0a 0xef41ef830b14f6 0x10940eb841d074a 0x2d760f482930d76)) (q (w 0x135c269825f0f75 0x1eee123831104bf 0x182416882cb16b1 0xc4618883b90ff2) (w 0x15cc3068b3301e5 0x2d7439f47f981a6 0x2af43a64b3383d2 0x2d661e2831f157b)))) (q (q (q (w 0x1c745ac8a9d0c19 0x109428f83a50c26 0x7a459987470526 0x105c0ab8a5a8c27) (w 0xee4302852d066e 0xe941de81f507be 0x2a5c1324a5b8526 0x107452d4a9784c6)) (q (w 0x33c39f86bb084a 0x184e0f48613077e 0xcec1c680630e45 0xee4302852d066e) (w 0x296e06783a503ea 0x10943098a9d0ff1 0x108c149851f074a 0x1d8c399860c8c27))) (q (q (w 0x1eec1884b33874a 0x2ccc06780d30623 0x17fa3ddc3a503ae 0x1eec28887010f5e) (w 0x1edc30b83b88f77 0xe943b188e90c1a 0x1c7453e874c8c2f 0x1d1c28f861701aa)) (q (w 0x7a430982930f76 0xc7c55e871c8c2f 0x183c55a83c101aa 0x1a0c342857b0f6e) (w 0x1d1c30b88150d0e 0x184c0f483a50f76 0x185e0a8878a8c27 0x22463db86271121))))))) (q (q (q (q (q (q (w 0x2c341e089690b59 0xf02198c01f0662 0x3dc2b887770c2a 0xcc606783a50662) (w 0x2d322d6c55b0da5 0xb2409648e9884a 0x224419883b8956b 0x185c0a883a5083e)) (q (w 0x184c20fc4230663 0x185e06a8a5e8c27 0xef41ee8a910e75 0x184c14985430546) (w 0x2af61df8a5a9123 0x1c54474c0d511d1 0x150c28f81d71122 0x1c52599c6130526))) (q (q (w 0x75c59988910c2e 0x224614986130a86 0x2242599c16f04c9 0x234c2dc4b4d8846) (w 0xf1e18683c70b5a 0x189c2ad86d30881 0x1fec15b87b7003a 0x35c06c83a50772)) (q (w 0xcc215bc39314be 0x16a2198c891169a 0x156c2f945ad871a 0x1fee47486168be7) (w 0x3c4448c2f30999 0x117406784a70712 0x105c0ab83110a7e 0x1edc2bd864f0ff2)))) (q (q (q (w 0xee416486090c0a 0x1adc188c30b14f6 0x2d943d987430e76 0xcc43098293074a) (w 0xe9418848d383ae 0xa4c1988425083a 0xc46356871503ae 0x125c474c31f0911)) (q (w 0x296c1e24a5f88ce 0x1edc3bb87f914be 0x221430983a50bfe 0x234c38c83110e2e) (w 0x109420e851f074a 0x1eec3a143118526 0xcc43098b650f66 0x72e0e5848a91a7))) (q (q (w 0xe941dc830508fe 0x936233824d092e 0x17fc3bb88e90781 0x125c38b8467049a) (w 0xc4446987190f76 0x107c1988613074a 0x147c3fd81d6849b 0xf1a149c24d0526)) (q (w 0x288c15b80d901ae 0x6fc1d282930846 0x2c52126c24d03ae 0xc2c3e1429382ea) (w 0xac414942b782ee 0x9940ba85f30bfe 0x90c304856704c6 0xe041bd845c8527))))) (q (q (q (q (w 0xadc26b88008563 0x1d8a188c177056f 0x68445143319126 0xc2c15b43c7863e) (w 0x1e9c07942b782ee 0x99c14086488be7 0x153e2ce854e8503 0x7ea324c9671201)) (q (w 0x241c07947a79262 0x3640d186a48f77 0x11ec4bd847e81b3 0x1fee31384408d4b) (w 0x2d0414e81b50f4d 0x1b6e36d81fa8f4f 0x11f2449c28f0e75 0x1552469cabb0416))) (q (q (w 0x2d0431c45558342 0x19c0a789cc8c73 0x272441e83b89203 0x156459b483d862a) (w 0x259e28c8998920f 0x14f425d8b410db5 0x34c02d83308db7 0x25e0a8809680b7)) (q (w 0x1b2a4bdc70b0c4d 0x56c053499986d2 0x14ec4b3853e94b7 0x266429b496790d2) (w 0xef41ee8a6e9333 0xadc3de873b0e72 0x2b742464a5f874a 0x13fc04580a109ca)))) (q (q (q (w 0x6d4230869b053a 0xda431c8b4116ae 0xb24434834506ee 0x14dc29d86cb042e) (w 0xdde0ab86d9082e 0x11741cc86110d35 0x12fc29f448d8862 0x2d7a56ec86903f6)) (q (w 0x250456e8b15836a 0x138428b8519091a 0x55c36c841706ee 0x15cc2128a9c86ef) (w 0xddc06580f30662 0x1b45ad86b50e2e 0xe9415b851f077a 0x124c2e643778876))) (q (q (w 0x59c42f86a4891b 0xc6c352485f8016 0x217c2e68966953b 0x124c2338503054e) (w 0xdde52f841706ee 0xc7c2ce8aeb1145 0x1b41dc89530c12 0x12ec5a285c090bf)) (q (w 0xe9415b874292a7 0x279c19783b895bb 0x1ddc32788090782 0xc242d585b10b66) (w 0x224c29b82c9094e 0x292c4f74309874a 0x53c07e869d0c66 0x8740d9886b0282)))))) (q (q (q (q (q (w 0x145c14e81a1044a 0x55c5a0830909c2 0x16c19886b70196 0x1b7411984170876) (w 0x182202dc1eb00da 0x1c620d9c2331422 0x3ca02dc61700b6 0x1edc2bd87f9157a)) (q (w 0x10941d288850c12 0x1b744b3805b0613 0x105c21d851f00da 0x16e52f837715ba) (w 0x29bc222897b0de9 0xf74211839302a2 0x3ea1bbc3bd0de6 0x33c058876307da))) (q (q (w 0x1b9c59b857d0ab2 0x159c3bb87f904be 0x18242ff87b70596 0xe9418583b914f6) (w 0x140c24682a68163 0x2c437a849312ce 0x16c1bb86c1082e 0x273202dc05b0dee)) (q (w 0x5bc015802f14ca 0x11fc35285350a66 0x1b442f8305146a 0x1ce423384930466) (w 0xe943de82b70a86 0x16c2a187bd0e76 0x150c20f86f28163 0x2bea02dc0b100b6)))) (q (q (q (w 0x231c1df8b0d071a 0x1b441e892f132e 0x14b41858233074a 0x2c62ff86050f32) (w 0x105c4b340fb8ea6 0x140c153848d04bf 0x1b1407d87070926 0x1bac3de87050a86)) (q (w 0x16e02d870900b6 0x1f9207dc17104c1 0xb443bd840307fe 0x68457642618596) (w 0x13844a882990d0e 0x32c31c81eb0db6 0x1b94155806d0662 0x1cfc20b82c90e8e))) (q (q (w 0x8cc1d282b704c2 0xdde02d870d0df6 0x2141098083159d 0x3041fb83b28107) (w 0x16c1bb86ba810b 0xc1c1c689f08183 0x221430289d50a5a 0xb2c168851f084a)) (q (w 0x13da1bbc3a504c2 0xee444285990a22 0x36439080d70526 0x147c060871d0486) (w 0xddc1d282b704c2 0x1d3402d870d0df6 0xd2c4a840c180b6 0x18e40f582e70db6))))) (q (q (q (q (w 0x1b419886bb0196 0x1d1c11986e50556 0x1cfc20b83a5056e 0x1c3437d80c10f7a) (w 0x206413140d980b6 0x10940d9888484c3 0x1ef41d2851f01b2 0x36602d86fb0182)) (q (w 0x95443b8085058d 0xa4e182881e8367 0x98a15bc05f038d 0x1d32163c2430f7e) (w 0x304163871d01b2 0x16c37d82330e1a 0x7ec29580828183 0x119c2708b1504be))) (q (q (w 0x36614f8b4e8107 0x1fa21a5cb2d10e5 0x55427c437785ca 0xfde43486da877f) (w 0x235220fc06d1271 0x150c246c2e5082e 0xe845a0856089ef 0x1b5415088870b6a)) (q (w 0x11e429f44f98d66 0x14ce172841711ba 0x1a7a29ac7bd0e29 0x1ef439c80b18162) (w 0x1ef427c4537874a 0x2c227cc5350a6e 0x124c24640b1874a 0x150c41482a10a6b)))) (q (q (q (w 0x14cc24d453789f2 0x150c15088290a6e 0xdec244453389f2 0x12e4593843108ba) (w 0x215420b81570a7e 0x150c249846705ca 0x1ab405887170e32 0xee227cc4f90a66)) (q (w 0x1ddc32b8a490c2a 0x15c421287b70ef2 0x35420f83310ae6 0x13e61d2806d09f2) (w 0x111437a87330c4d 0xef41ee81510ca2 0x108c1c986f3074a 0x14d428145338de6))) (q (q (w 0x1bb415085330a86 0xa84246453389f2 0x13e429986f6891b 0x13e455986f28a67) (w 0xe6459745358a66 0x215429f845d0972 0x1a3c0ac82e5082e 0x1c843d286f5083a)) (q (w 0xe943ff80d50d3e 0x14cc35485350a86 0x3da02dc05b09f2 0x16a27cc14f00d2) (w 0x10ac4e3405b849a 0x16c30980c08a67 0x16c3de873e8183 0x14de30986fa8a6b)))))))) (q (q (q (q (q (q (q (w 0x1bea29ac05b0a6a 0x2c437d457d8fe6 0x16c060825d03ae 0x2d044a386068163) (w 0x15f411987f08b33 0x15f602d86130df6 0xd9414e813908b1 0x1204394831b0372)) (q (w 0x4b40948193018e 0x14ac04181fb0f36 0x2c541fb825f0a32 0xcc43a680cb08ce) (w 0xef41ef824f0dca 0x14d420b86bb029a 0xb9459f86fb00da 0x2c43a3871d0afa))) (q (q (w 0x51a041c05b0182 0x40455f83f70116 0xe641cd866d0a2e 0x105c041841d08b2) (w 0x5340a786bb0d42 0x2c43a383df0afa 0x1c7406086e5077a 0x20e4f4853500b6)) (q (w 0x147c041806d0611 0x16c29b85350876 0xe5c3d5876c80b7 0xe6422e408382a6) (w 0x4b432489748163 0x30617284170dae 0x11c209ccac110d9 0xd9418d4153960a)))) (q (q (q (w 0x1034215845a8613 0x16e0f4805a872f 0x1aba085c10b07f5 0x137429d4535802e) (w 0x15f616582628a6f 0x5dc3fb876f0501 0x16c618f89f28503 0x184e03683931409)) (q (w 0xa6230ac0cb1311 0x7ea30bc16b02d2 0x2cdc17b4649836a 0x18e630b86388caf) (w 0x4040998a4b0141 0x10c404681488267 0x5241be80a68daf 0x7fc26646db811a))) (q (q (w 0x175c4b54721840e 0x1d4e0a880f10af2 0x285a3bdc21f03f5 0x1eae434807f0472) (w 0x15da3decb1510d1 0x13e403483950c36 0xc0c17f86808c37 0x2d040c38aa08f7f)) (q (w 0x38c06e87bf0512 0x1fe626e848a8fe3 0x4ce03c81570265 0x2a8a3ffc5590cad) (w 0xbea414c2c905e6 0x7fe168826703fe 0x20f6168822f058d 0x1b8242fc497054d))))) (q (q (q (q (w 0xc843b9487382a2 0x208a190c0d300ba 0x208400b477381aa 0x13b451688989047) (w 0xb401480a09127 0x8cc11b868e91ab 0x8fe441823e925f 0x99a49cc0870141)) (q (w 0x241241fc1c9107e 0x28c3474905894e 0x2546119898c928f 0x19624bdca010d89) (w 0xc3c40849c78466 0x119c24e430f80ca 0x129c0b784810906 0x250c26681c9060a))) (q (q (w 0xd62035c23500d6 0xd9423d40d781ae 0x38c14e435986d2 0xeae1d583c29287) (w 0x250a1e1c2450af9 0xc2c506457d8372 0x22bc26c88009287 0xf62400c1770616)) (q (w 0xf841eb49e98746 0x924345852293e7 0x28362858b529403 0x122c24480550375) (w 0x15e44048b1c9423 0x297e145848a945b 0xd241a7815b073d 0x115e206845b08ae)))) (q (q (q (w 0x29964668a430e0d 0x13a253dc1591161 0x1a22551c16b02da 0x15414e4abd829e) (w 0x2b0602d8702957f 0x1922567c42f08b9 0x1926233849102d2 0xcb256ec05b13b5)) (q (w 0x2982575c37b0026 0x10a422b4a61885a 0x2bb6217882a88af 0x15ec07b801f0775) (w 0x2bee31387b70c62 0x2c3612787cd0539 0x122258ac54b0a7d 0x3ea58ec4670926))) (q (q (w 0x7c3f540fb85ae 0x3dc1dd83b70072 0x38406142d781e2 0xf42596c3af04ae) (w 0x1e3a5a2c2ff0602 0x16c389478f8a16 0x1ae1ca806a969b 0x17525a7c49308fd)) (q (w 0x125c5504b53892e 0xa44294aa18546 0x2d6650786f090a7 0x2d6e46689f10dd5) (w 0x2d7640084d50d3d 0x2a225afc4930915 0xd7c4724b638736 0x1ea63d4842691cb)))))) (q (q (q (q (q (w 0x20ca5b2c05f0fd5 0x20ce27686610efe 0xd525b3c4b90901 0xea41db4b69875a) (w 0x2db61bd832c96d7 0x3da549ca9305f1 0x2b2439280f10f3a 0x17dc59b86c504ee)) (q (w 0x44005816b0b86 0x1b0420182c902ce 0x17642bd896b0466 0x1e8c449866b07ca) (w 0x1c960a886e109ea 0x12441928b691425 0x5a4008800b002a 0x2c319479d82da))) (q (q (w 0x17ea5b4c011002a 0x124424b831f012e 0x4400580150916 0x1b945b4816d02d2) (w 0xff445d47258e4a 0x2dbe276872896d3 0xe4c20289430ff5 0xc1c257876696e3)) (q (w 0x13d44d0866096e7 0x2dd62a485009343 0x2dde0b681690915 0x244c2f484d50e65) (w 0x12a4036830b118e 0xbe40a684609227 0x17c400c85d90736 0x8cc18588c70c36)))) (q (q (q (w 0x104c008800b002a 0x150c3ce87250daa 0x17ec18f89130dd2 0x2d7c2fe8b77092e) (w 0x5b439286d507b6 0x44005801502d2 0x244e0b681690922 0x541d9851d1545)) (q (w 0x9a402d834f03ee 0x5a448986d10922 0x54319801102da 0x2a2489c0110016) (w 0x2dde18d837106ca 0x13d4330877f1339 0x5400589130e52 0xc2422e4b798022))) (q (q (w 0x129c21781570902 0x20c429183fd0d4e 0x5b40b385450a16 0xbea5bdc00b0a3e) (w 0x1b625bec237029e 0x19843bf8b7916f6 0x1ca439286d509ea 0x4400a800b1226)) (q (w 0x5760a7815c96f3 0xfac2d38623084d 0x1edc1de87250f3e 0x244c39484f50cc2) (w 0xb3400880150016 0x191a5bccb7905aa 0x191e27a86610f6e 0x1b642e584950c65))))) (q (q (q (q (w 0x59c55183a30d3e 0x54008800b02da 0x1fc1cd80a896f7 0x1fe43ce81d503a6) (w 0x1b540ad81690dba 0x643748b7b0e4a 0x19843db82a90cba 0x54489872909e2)) (q (w 0x12420e9c0110016 0xe2422c86dd0792 0x5b40b48aa31052 0x7560a687250daa) (w 0x22cc30e838d0b41 0x150418f83eb084e 0x75426f850907b2 0xbe4353842f01ce))) (q (q (w 0x2b242fd823305ea 0x1e64456864f03a6 0x19a433385d90f6e 0x13c433586610cbe) (w 0xb9420b897b04ee 0x59c0b58b790dd2 0xef412e87250daa 0x5400589130e52)) (q (w 0x142c189416b8022 0x5ac0f486d083a7 0x5400589130e52 0x1764542416b8022) (w 0x75633586610efe 0x16c374831389e2 0x244c394816b0c6e 0xf2600880150016)))) (q (q (q (w 0x11c2158c2b104d1 0x2ad4371461d901a 0x1a9e182831b06e2 0x1ca40b583130c6d) (w 0x4400a800b1226 0xaac53e86328f3b 0x5ac13d80e7104e 0x2c1e486211226)) (q (w 0xd52406c011002a 0x32436b86a716ce 0x6420b885b02ae 0xbbc3c9865d0196) (w 0x5b40b3880d0c5e 0x1c9436a81f703e2 0x1884277866b11c6 0x1ba40b586370792))) (q (q (w 0x2c48987290f3a 0x16a200cc011002a 0xeec1d3816b92ba 0x642fe830b0d3e) (w 0x19843b787b70e4a 0x244c394879d09de 0x1abc00880150016 0x2e00880150016)) (q (w 0xf42008c0e70b31 0x1244319401987b6 0x18bc141816d8342 0xc0c1ec80cb01ce) (w 0x238c005830105fe 0x6439484f10cd6 0xc0417f86af085e 0x5443dc41f18016))))))) (q (q (q (q (q (q (w 0xd1c1a6835303e2 0x1ef429f41f18016 0x100429241f790fa 0xf26257852086ab) (w 0x2c31984970f7d 0x1a9c30985fa8d4f 0xf643e2841d0f72 0xbfc1a986af01ce)) (q (w 0x2c1808347069a 0x5b4297461383e2 0x173c00582ff0606 0x270c1ec416d85f2) (w 0x174c2ba816d083a 0xc0417f823305f2 0x184c31781f10016 0x16fc2bc8a5282db))) (q (q (w 0x18cc24b84888c27 0x17ec00582ff0606 0x1a9e5b7816d82da 0x107421785690f71) (w 0x270406586af07b2 0x19a42ec862d05f2 0xbfc1a986a70cd6 0x2c1808347069a)) (q (w 0x5b60b6872903e2 0x14820f8c40916e5 0x1fb433045698d16 0x75c4ed46a78a16) (w 0xd4c1a3834d02da 0x6f2392c25d0016 0x1c94514851d03e6 0xd1c1a9816d15ba)))) (q (q (q (w 0x93c27482a1069a 0x6f6181800b0602 0x129c2548a351281 0x147424987828f3b) (w 0x93c27481bd0912 0xc0417f83030542 0xd4c0b68add0e4a 0x6f6005834d068e)) (q (w 0xe9420f863b0d3d 0x2c6c06b827e8603 0x2ce4238817909ae 0x182430288e30c7e) (w 0xe943b483b90616 0x124c2fe830b0c5e 0x6f417f83030912 0x18643ce87250bf6))) (q (q (w 0x5b44ed82fd15ba 0x2c1a98347069a 0x124c2fe830b147e 0xbf4181879d0912) (w 0x18644ed83a505fe 0xd1c1a9816d15ba 0x35e319800b069a 0x2b1424082111229)) (q (w 0xe4c4a185bc837b 0x294412685fa8b7b 0x5b44ed805b0c32 0x2c1a98347069a) (w 0x214206bc0d70c6e 0x18cc06b89410926 0x276c02d82fd0606 0xd4c1a3834d02da))))) (q (q (q (q (w 0x7a44ed40d78016 0xd4c1a3834d02da 0x35e06b87290016 0x5a181c42914e5) (w 0x119c19284e907f2 0x1b945a08b0c868f 0x78e0f188508c77 0x148426884cf04dd)) (q (w 0x204401e89d684df 0xffc1c9872591fe 0x1ed23c1c30b0806 0x27a3cec7b70ede) (w 0x3d21bfc0a906fe 0x23123dac05d007e 0x4c405447bd864a 0x2ec09141318146))) (q (q (w 0xae409640bb8166 0x135430e42b9824a 0x1dbc40f83b90592 0x10a454f461d8f6e) (w 0x1fb62338b4e8f7f 0x2de01780b705fd 0x182a406c42f158d 0xe64592460b8eae)) (q (w 0x13543b447578736 0x230433b863d08e2 0xb542a348278a16 0x21f6119878f059a) (w 0x171a462c42f0d55 0x16c3874913845e 0x17c42bd84f8922b 0x14e426e808092f7)))) (q (q (q (w 0x1fe41a084469387 0xbdc0f785d70c5a 0x270c16482e705be 0x1c1a1a0c4970726) (w 0xe4c51d848f15f2 0x7bc2e9884b1387 0xb2410b82df05ee 0x1c240a884970682)) (q (w 0x106429b42df8e1e 0xd0451d80810986 0x1c3c3848151092e 0x278432142df85be) (w 0x118c1ec84710196 0x129c0d0808109c6 0x10d425d8707119a 0xb7c25f8b25064a))) (q (q (w 0x544355885b0682 0x1c3c24b87b30dfe 0x130e48a87030e12 0x281c02c80cb117d) (w 0x10d419284c303b6 0x12fc10788cd164a 0xd0416f82150976 0x544355839310b6)) (q (w 0x1c0c38484970e1e 0xf3453641db922a 0xd0607386aa85bf 0xb7c34084e51552) (w 0x184c14142df835e 0x11141c889f88987 0xbdc47d89128c87 0x1a062ec88e312d6)))))) (q (q (q (q (q (w 0x7d419180630671 0x18c432185db11de 0x34406686810be2 0xce64bc83930986) (w 0x1c2424b85f11385 0x1ed41958a5c8987 0x238c2bd864392fa 0x1bfc19c81a10986)) (q (w 0x125c0df84fd05be 0x2454381870902a2 0x190c34041db83b6 0x5440df88e30af6) (w 0x1c240ed8b530dfe 0x39406f8b4485bf 0x6844e144c3942a 0x1bfc16f85f10672))) (q (q (w 0x54424b81db16a6 0x20420edc9150e12 0xc3c46688bb16ca 0x28ec38384ab0e0e) (w 0x189c31487b71096 0x76c375844711fa 0x1bac11981510726 0x17c19142df83b6)) (q (w 0x17741c988ff1022 0xffc20188cd0b42 0x28ec0a88a930e0e 0x1bac119891505be) (w 0x39c15341db83b6 0x76e0ed870885bf 0x1aac1ed854315d9 0x2b040ed87050e1e)))) (q (q (q (w 0x17ac4f341db8e1e 0xce61fe8aa4861f 0x214a2f5c3830ca9 0x63c23e847f06de) (w 0x1956031833e8c87 0x110620287810881 0x1a0620a836508b9 0x27aa3c0c249145d)) (q (w 0x22ec46087b389aa 0x1ed638388cd0952 0x2c7424580550561 0x732158c49308ce) (w 0x156244848b00aa 0x14720e6c1d70dd5 0x75e16284e907f2 0x30a429c0ff0245))) (q (q (w 0x1e6441248c184b2 0xf6247ec4f50cbe 0x1742a9491381ce 0x7a4381491580c6) (w 0xfec08086aa92d7 0xf5a4e1c445083a 0xcea1a0c41d0682 0x55400849d78646)) (q (w 0x264e03889928023 0x278623384951595 0xa624f5c32907a9 0x27024fcc25701c2) (w 0x125438d4a0782a2 0xdc418d4a2988ce 0x12a4532402d805a 0xdc63b787b70e0e))))) (q (q (q (q (w 0x1edc18584a91485 0x8343bd4a3f8ede 0x134c07d420d856a 0x1dfc3358567114e) (w 0x1f7c07b40fb8cc2 0x1244233849e8ef7 0xc7c0e381a1091e 0x6fc4f8833b0996)) (q (w 0x2b5c0e3448f80da 0x24c07947df8466 0x22be26a88ae94cb 0x93c139828b0ab9) (w 0xad41438272950b 0x9ac46f4a93849e 0x2423381b30eba 0x2f605e83af09be))) (q (q (w 0x2e405e8a930915 0x9b42e540bd88ce 0x245c54280b30eba 0x13a416282bb0582) (w 0x2f61278467017a 0x11f410b80c504ed 0x119c0da81fb0326 0x5605e8015049e)) (q (w 0x64c23e821704ed 0x119c00a848a817b 0x131416e81fa802b 0x172c18b80bd04ee) (w 0xbfc0cb847f08fa 0x12242e681690372 0x5412784670916 0x13bc2a7866a802b)))) (q (q (q (w 0x6ce03689ce82d3 0x14722a7c3291195 0x232e1a482c10972 0x223246fc26d1659) (w 0xc5c5b3488d875a 0x17da48bc197001a 0xcec48a85410d72 0x197c3cc86610f6e)) (q (w 0x1ae627a8669115a 0x53435d82c90f35 0x17c42ec82f905ea 0x1bec119806d0676) (w 0x2ac182802d0d72 0x273e1cd8a5a8d73 0xcf41ca89510d1d 0x167445689cf0126))) (q (q (w 0x1aec27a866b0cd2 0x7ec1138419162a 0x64c13582c31682 0xb0435c848102de) (w 0xd5c25c80730a12 0xebc00b829d09d2 0x245c0b689f901c2 0x124c1278467111a)) (q (w 0x121418f800b092a 0x1ae61928329002a 0x17be1ca80930bdd 0xcf42f8857b02b9) (w 0x17bc37d8765072a 0xd606380348bdf 0xebc14e88cb09d1 0x57c01a816d01c2))))))))) (q (q (q (q (q (q (q (q (w 0x16740e4816f0902 0x13d40d9866b060a 0x1a84347806d0466 0x93c23380750bde) (w 0xca418f84950926 0x14723b2c015090a 0x3142ae84e90206 0x93c23380e1075e)) (q (w 0x1bec04b873e9197 0x1e240f3814d0dc2 0x1fc1a48b41021a 0x25404e822883cf) (w 0xdcc0f389d10f12 0xb2417088f905b6 0x31c01a82770902 0x232c17f8197062e))) (q (q (w 0x93c233876500fe 0xc7c00584950926 0xd241948015090a 0x2a3424040958d72) (w 0x252c395803103cf 0x119c4fc8ae9032e 0x54242800b049e 0x56c2f786888453)) (q (w 0xf841708b41024a 0x17be005828907a6 0xcdc0ad83930de5 0x22b419d809300da) (w 0x25b2049c4f50cd2 0x24c37d806d0bda 0xa740658125029a 0xfc41f982c90bde)))) (q (q (q (w 0xc4274827707f2 0x12041d68305005a 0x93c2338197001a 0x121418f84950926) (w 0x2541148325002a 0x237c24040938d72 0x5b418d83af068e 0xca412784670126)) (q (w 0x24e35c80950452 0x2a3413b80c515f9 0x93c04a809308f2 0x1ae419480150016) (w 0xb04403851c8127 0x2540598afc812b 0x9a41a78a2b09d2 0x119c14a890d0532))) (q (q (w 0x540058485049e 0xb9428e40958126 0x65c06382770576 0x9a41a7800b05fe) (w 0xb940f3422980a6 0x16744c641e784d6 0x7a427a86f10cd6 0xd1e24986ba8577)) (q (w 0x7a437882330575 0x9da15dc495068e 0xaec0b781e783ce 0x2406e80b30636) (w 0xd3c51584e90452 0x119c0298269068a 0x2540498015049e 0xc6c06281e68453))))) (q (q (q (q (w 0x240078269068a 0x1a840ab809e801f 0x186c10782190e7e 0x1bec35d863b012e) (w 0x121418f84950926 0x10ac4dd41e7802a 0x86405143f18202 0x22cc5a08389041e)) (q (w 0x19a434b88ad0d62 0x7a437884ed0c36 0x8a414e831f03ce 0x31c17f804f0096) (w 0x12140498095001e 0x2c233824f092a 0x6cc39a40a3802a 0x16c28e41e78de2))) (q (q (w 0xecc27482c103ce 0x1204182831b0692 0xa7418f80c70146 0x24c04a800f0452) (w 0x542498495090a 0x1ac2007c467049e 0xb845a086bb03d2 0x2c249800f04ee)) (q (w 0x1214114829d0126 0xaea007c24f002a 0x3c0b781931682 0x12141278229053a) (w 0x3e04980150016 0x24e0c982e304ed 0x1bc204ac00f0c91 0x64c25e40a39142)))) (q (q (q (w 0x86606380d683cf 0x2cb2114c0e91289 0x21fa0ebc3af03ae 0x19ac2ce823315ae) (w 0xa2c24842bb89da 0x5bc56b81c28517 0x2520e1c00f08ce 0x9dc16dc2db05c2)) (q (w 0x19ac2ce81c305c3 0x70e119824f09da 0x75e127846703ad 0x35c1f9c1b90921) (w 0x119c16d8277032e 0x1bc40eb800f049e 0x75e00a81e9092a 0x75a23cc0e70d51))) (q (q (w 0xfcc51c41c38386 0x125400784670576 0x18520e1c1c3002a 0x75e27a866b0af6) (w 0x1e9a10cc0c50431 0x9dc061819309be 0x2c12782db01fa 0xb6e00a81c3068e)) (q (w 0x35c0dc863b0d75 0x5424981970326 0x93c16d82e1068f 0xa2c42b42db8386) (w 0xa2e16d800f08ce 0xb6c14581971621 0x70e00a84930386 0x70c145c3f30431)))))) (q (q (q (q (q (w 0xa2a0e1c00f08ce 0xd1a145c00f08ce 0x146413b84e9075e 0xa2c049809505ba) (w 0x16c39a824f08ce 0x24e00a84930386 0x65c172821904ed 0x93c074828b81ae)) (q (w 0x16c37842db8386 0xb6c0ebc1d705bb 0x24c0e18015092a 0xb6c07081d685b7) (w 0x24c0e18015092a 0xaee15d82dc83af 0x5c171836d03cd 0x1464224842d012a))) (q (q (w 0x236c27483d907c2 0x75c15d888d075e 0x124c24a800f0126 0x119c12781c3002a) (w 0x24e2888884802b 0xa2a04ac06d1141 0x70c00784910372 0x3e00a8467049e)) (q (w 0x1cd200ac96b0e19 0x2b943f241c380b6 0x21c427a41d78ec2 0x94c06b41e78616) (w 0xa2e13c819704e6 0x16042a683a90d3d 0x1f4a15dc05d00c6 0x233438382bb1116)))) (q (q (q (w 0x1b403186eb14fa 0x1c2423387de85b7 0x6fc19e8b5b063e 0x123c38442e180da) (w 0x145451282f4868f 0x11942cf8557074e 0xbd20c1c1830b02 0x176432f8183040a)) (q (w 0x8cc335859d131a 0xcec18683071192 0x1b427a8669115a 0x133419783468307) (w 0xb8626382e0865f 0x17742d083a70771 0x60c170832e868f 0x199c2ce88ad0c9e))) (q (q (w 0x8cc27a866b0cd2 0x1efc525418389d6 0xbd41018522865f 0xd741b0420385aa) (w 0x19843bf88e51112 0xd762768669115a 0x2da1b0c0ff028d 0x56436b40b782ce)) (q (w 0xc0e1d6830282cf 0x16621f9c3250911 0x119c5af448f82aa 0x1456185879c897b) (w 0x4b2035c1bf00d5 0x84655782b90422 0x15360af8ac50571 0x3f42ccc00d01ad))))) (q (q (q (q (w 0x634294459f8202 0x1cba294c4671676 0x23bc52945ed80b6 0x5442fb80f700c6) (w 0x156a2f7c40307fe 0x3dc031805d0c8a 0x54406a84428ab7 0x105c172812c8c2b)) (q (w 0x86440182768c77 0x192620e8a148c8b 0x2a42157c2af04fd 0x18407946b9854a) (w 0x134c1018a2e8daf 0x2caa3b2c24b0492 0x216c35b479d8736 0x1f7e02d87310f4f))) (q (q (w 0xde23cec3990f39 0x1d0c18288038972 0x14442d488bb076a 0xd5c28f85410ed6) (w 0x21c621786b6900f 0x105c3ef879d08b2 0x1f7e02d873102b6 0x1ea2403c07f100d)) (q (w 0x1e64403888587d6 0x13d4330865f0f6e 0x1d341ab84170876 0x16c39887df07b6) (w 0x22861938386900f 0x35c10c80790c75 0x522465c15b12e6 0x3cc09680cb041a)))) (q (q (q (w 0x27bc0508059004a 0x3f44dd48db80f2 0x236c31980df11bf 0x15ec35b808d1142) (w 0x2cac21684f30cd6 0x105c36e879d100e 0x1f7c1ed874d02b6 0x1cc43d3805b0e62)) (q (w 0x10b422c463380b6 0x55c35b46dd8732 0x1e9e02d87308f3b 0x105c3ce887108b5) (w 0x1e763d383db0a86 0x1d34319865d0d39 0x1d9414146338f3a 0x8340a3476584fe))) (q (q (w 0x2d605a80fd0246 0x182e0a8860b1131 0x8f60f681f30479 0x1af23cec42f0d79) (w 0x1bf23efc0cb0f8a 0x1d3a403c737049a 0x1bf440383db1522 0x1541ba80a8900f)) (q (w 0x138c19284591652 0x1efc1e983d71496 0x1ba4261807102b2 0x2cd44b283ba80ab) (w 0x48c094803107fa 0x4cc03c816f0592 0x1fdc3db87e30eea 0x154065827f0b72))))))) (q (q (q (q (q (q (w 0x1d3c24b84c300e2 0x90c37486bd02b2 0xa94387879d07b6 0x1bf440382a30e3e) (w 0x53c11b89dc80ab 0x154351806980d2 0xdd60a7865a80ab 0x1bf402a824d0e6d)) (q (w 0xc3e187899680ab 0x119c43d88e91491 0x2b6c141465b8926 0x119c249865b0b7e) (w 0xc043a4465b81aa 0x1541d2874f0cb6 0x29e427189ea8cb7 0x27244858a2e8f3b))) (q (q (w 0xe8c5b448078466 0x1af4217801908b2 0x15403680f5029a 0xd1c191401987b6) (w 0xc7c00c80d101eb 0x265c4638389071a 0x20242bc874912ca 0x196c39b88ad00aa)) (q (w 0x1fb40cb82a68033 0x1d3c1a3c6510986 0xf5c18f833b060a 0x1ba406586bd085e) (w 0xf6c036827b037e 0x196c39b88ad00aa 0x16dc14148718032 0x16c445145b790fe)))) (q (q (q (w 0x16dc0d0874f068e 0x6443886bd085e 0x6fc37488ad0466 0x1cdc1ed806d04f6) (w 0x286a00cc0550cb6 0xabc0ed87df0432 0x6c2ac8a2f166e 0xb2421784c3000e)) (q (w 0x68c0b782050d7a 0x8cc43f898d05ea 0x166c2eb83db0dd2 0x1cdc00c85bf12fa) (w 0x663a780550cb6 0x32c14c81a10129 0x18242bd859d01e6 0x15403687490e02))) (q (q (w 0x93c15083db0e6e 0x25600c871f03b6 0x76c04a800f0e9d 0x122a04ac0190e3e) (w 0x1c7c2448aff0372 0x1d3c23384930032 0x214446a831a868f 0xd1c1a28399011a)) (q (w 0x124c0a786a30d7a 0xd1e0a6874f08ce 0x55c52783f91505 0x4ac1088085058a) (w 0x66412082c9005e 0x2abc10a826504ce 0xff43f68a3502de 0x1edc1dc8797060a))))) (q (q (q (q (w 0xd1c07b85730fee 0x1b40df874f08ce 0xf6c39b83a500aa 0xc42108c09504ba) (w 0x254108874912ca 0x1541ed8737074a 0x182426b85648423 0x5de0bb8b5d1002)) (q (w 0x16543db876f0ee1 0x11c3934311931a 0x23e410c894d1236 0x2d5c351815b0236) (w 0x5bc46e88ed0592 0x93c15086e90622 0x6438f817703b6 0x141c24d80550466))) (q (q (w 0x6fc0bb81db0542 0x84402a80190e3e 0x6e425e43478e92 0x1944486891c87f3) (w 0x2d2c49c456589ce 0x166e21789b1064e 0x2ca4428808d11a9 0x292c4908a8909f6)) (q (w 0x1f42b2859b0c32 0xf5c561801109c6 0x39c21787c50f7e 0x5340a786a30d7a) (w 0xd1c02a81bf0dd2 0x277400c871f0422 0x159602a823300da 0x2d1a2cdc9fd00a9)))) (q (q (q (w 0xfe425e828702ce 0x1d3c24984670ca2 0x166c0a786a30aca 0x6438f8211068e) (w 0x1b1c3b140198d7a 0x1edc3bb864f0f2e 0x26242b985710aee 0x159439b80190196)) (q (w 0x6621d80550466 0x106a02ac101151d 0x846094814307de 0xd1e00c81e90ea9) (w 0xfe61a38ab30e81 0x1e2c1a384230e81 0x106e1a3874102a2 0xee43cb83ff03e9))) (q (q (w 0x33c06985730f6e 0x106c0a8806d01ee 0x1bf41a38741074a 0xb40c482b8819f) (w 0x119c2a68a3508fa 0x33e12680ce81a7 0xedc1d383a903e9 0x93c14c42b98776)) (q (w 0x106e3bd8906868f 0xc8c4b488e5129d 0x163c2c885a10bc2 0x171c47d81a50b16) (w 0x1ddc3b98669115a 0x80432f879912b2 0xbe450380d10836 0x15ec471897d0bb2)))))) (q (q (q (q (q (w 0x54443984f50cd6 0x1a2c20385208837 0x106c28582cd0fca 0x1e644ac86610efe) (w 0x176417c82010cbe 0x21cc0a884f50cd6 0x168433d8b08880f 0xc8c34f85dd1012)) (q (w 0x231c1c6803f0fd6 0x133443f80f31392 0x15cc2ca85e90c96 0xc2c51f84a90466) (w 0x13dc39b441b80da 0x1c0c1ef846b0836 0x13de0df83dd02ee 0x32c34b831f162d))) (q (q (w 0x231c49b86b10342 0x188413e827f02ba 0x314471857b0a5a 0x240c3048605018e) (w 0x135c26a816f0d3e 0xc2c23884770e62 0xb9429f84a70a6e 0x16a223bc1770e06)) (q (w 0x1a7c26bc35b074e 0x202429bc9970776 0x105c23b8641115a 0x13dc27f82a10e26) (w 0x10ec18587370a86 0xf7c1ee81770e06 0x143c3f244778836 0x18fc33c84a903e2)))) (q (q (q (w 0x13de320880910ca 0x1460b1805113b5 0x19a43db88ad0a6d 0x150c39a84ed0cc2) (w 0x86404383f100a2 0x1ac420b82e50182 0x5740a680cb0d2e 0x6fc23b80f701e6)) (q (w 0x283c396806d0616 0x15ec23581770e06 0x16a2028c41b0e6e 0x1a7c4cb83a7071e) (w 0x15cc2bb87b70a5a 0x1b418580f7109e 0x1faa0aec14f0876 0x1a7c1dd817906b6))) (q (q (w 0x17c43048311132e 0x86401b80510466 0x57434b815b0182 0x11ac0df81770e06) (w 0x283c39687370616 0x291428740518836 0x60c386415d859a 0x265a188c1db02f3)) (q (w 0x12a4266864d1096 0x28fc188435b8622 0xb342a383b4871f 0x11c432084f71012) (w 0x10c24887eb08c6 0x242c46381a1063e 0x16542f489c910fe 0x11de03682330952))))) (q (q (q (q (w 0x23341ad838d071e 0x1c24119831108d6 0xd6e35384f28623 0xe3e25984090ed1) (w 0x183c0e383c70781 0x1d8434386850b3a 0x165c17085228783 0x17442e9877f1096)) (q (w 0x76c285823305ea 0x228c2d887ec85c3 0x71c4c681a102de 0x12ce036884b0b2e) (w 0x151c1c683070f95 0xb8416682d51616 0xe940ed87090782 0x1b418887070466))) (q (q (w 0x2c2c2a383c885c3 0x20b417a8761059a 0x142c2e986770d0a 0x73617081cc8783) (w 0x1fb2170c5470ad1 0x181c5928195062e 0x2c742e687bf064a 0x10bc16f81570986)) (q (w 0x124c32882a70d56 0x1c0c1ed86c50e12 0xe8c52b42df839a 0x48c29080db0cee) (w 0xc5c2538a8d07fa 0x11f40698305005a 0x130c0c785cb0fda 0x12642ea851f02ae)))) (q (q (q (w 0x10bc384846707b6 0x76c28586c50d56 0x34e0e6870305be 0x142c3da88bd1345) (w 0xdc42f440db8e0e 0x1d5c46c831f11fe 0x10bc0ac84590712 0x36c1fe86ab0e0e)) (q (w 0x34c38386ef0d22 0x73438181db07b6 0x18c42bd8a5281a7 0x10140ed40db912e) (w 0x189a0e6c0d30e0a 0x22ea16fc8971286 0xf5c1d1831f13f6 0x20ec1f4437187a6))) (q (q (w 0x13a21e4c2d5045a 0xd0a042c085017e 0x54416f40bf8ab6 0x34c38281cd03b6) (w 0x73451d8706839b 0x168a069c0d30e0a 0x1afc57d80db11de 0x225c313877f133e)) (q (w 0x34c38440db82a2 0x34c0f4870c81a7 0x34c323870c839b 0xf841a089b483b7) (w 0xb7e069870d0e0a 0xd0624884e31225 0xd0418f82db1191 0x1dbc3db81af085e)))))))) (q (q (q (q (q (q (w 0x19a445687070cc2 0xb6e069870d09e6 0x1c1416f83931441 0x1aac53e88cd05b6) (w 0x1c0c2798669115a 0x736069870d039a 0x34c0e681790dd5 0x14441f28540839b)) (q (w 0x6842c18b2285b7 0xc7c19184910bba 0x204419b806500be 0x814495405f8726) (w 0x8bc25682fb099a 0xaec26a87d280cb 0xb7e07b869f00c6 0x1f920e6c1cd0e11))) (q (q (w 0xc1c21e856f133e 0x119c104805f132a 0xbe41c9870913ce 0x7a411982f512b2) (w 0x16742ec83110e0e 0x1e64330877f0cd6 0x19a431688ad0cbe 0x1c1427a86670c9e)) (q (w 0x17e069870d0dd6 0x119c2448adf08f5 0xae2104c3930e12 0x136413e827f007e) (w 0x1edc33588e3076e 0x73437f84f10cc2 0x223217dc0d30e1a 0x1c92188c27d0482)))) (q (q (q (w 0xef4191c707119a 0x19a445683ff0806 0x34c38682fb09da 0x1c221a0c7050726) (w 0xd0602f8341092a 0x2cd405b814d024d 0xeb444689c3020e 0x2c944348519060a)) (q (w 0xc940d581ef066e 0x12e4244848b063e 0x27842338a290412 0x22b438786c50e12) (w 0x101427686690c5a 0x1c3402f82fb07fa 0xd04382839301a6 0x19a445683930646))) (q (q (w 0xbec20183ff09da 0x1c14069870d077a 0x34c47e870c80bf 0x17c3818ac10e1e) (w 0xc7c4f4405f8e0a 0x19843db88ff0d3e 0x204a05bc669115a 0x34c0bc410781a2)) (q (w 0x82615d817e82f3 0x1ff215dc60100bd 0x13640d0849108ce 0x238c384827f0506) (w 0x13cc33087b70cd6 0x34c38681cd0dfe 0x18dc0e7899285f7 0x138c1d784890922))))) (q (q (q (q (w 0xaec384816507b2 0x216c3ab81830dd6 0x23141ba86910d56 0x176402f82fb0196) (w 0x1c3c56084f30cd6 0x1c1a0e7c0d30e1a 0x1c1a15dc49503b6 0x1bac0ed82bb12c2)) (q (w 0x5e638481cf02f2 0x221200ac0d30029 0x19843db805f0876 0xd741de879f09de) (w 0x5e418f80d30e1a 0x200c4664015802a 0x1ea41f289e3060a 0x2c943ab835700fe))) (q (q (w 0xef421d878d10b6 0x17c0bc832506c6 0x1a4432f86610f6e 0x19ac2ec86ab06ea) (w 0x543878ac109e6 0x34c38681cd0dfe 0x2c940848a86839f 0x11ec0c784b90c6e)) (q (w 0x2334233849508fe 0xca4192805f060a 0x1aac0c186eb02f2 0x1c3400a870f1582) (w 0x18c568401581a6 0x5419b833b071a 0x5e418f81cf01a2 0x19a445686610f6e)))) (q (q (q (w 0x1c340e686ff09e6 0x276a00ac70901a6 0x234202fc40d0826 0x92415940d386be) (w 0x13c43a341098a26 0x10ac218894082f3 0x10d421989408307 0x108c3c88a6a839b)) (q (w 0xe1a0e7c15114aa 0x884053409b8136 0x12c04d41db8732 0x10141d286148137) (w 0x5e2110c05b0e92 0x203c22180cb0ac2 0x227c4ff80150c52 0x88438b8b4102a2))) (q (q (w 0xe9420e807d0db2 0x1cbc02d8749080a 0x1fc0c18739039a 0x964090893082f3) (w 0x7ec2fe851b1042 0x23404580871282 0x1e403f807d0db2 0x288c39c412182f2)) (q (w 0x11c38b872f03b6 0x25042fe80e301ca 0x40407e81fb0196 0x4840a383610292) (w 0x1fc03e81550db2 0x1cba090c17900f2 0x15c39c80e51566 0x26c053837b0732)))))) (q (q (q (q (w 0x1c5c0fd8223043e 0xe1a02bc6d91682 0x1cbc55987390732 0x7cc579886d01ca) (w 0x1b645a0871700ae 0x92410182e080af 0x28b413f85d70cf6 0x1d24285809b9686)) (q (w 0x32c072872f00b6 0x25041f181010286 0x5e403f815500ae 0x1f40908b410e2e) (w 0x109404d40578db2 0x16c3a4850b0d2a 0x50c06580df0e5e 0x55402b85fd01fa))) (q (q (w 0x2d0438b817900f2 0x15e36c807d0242 0xaf4061811d07f5 0x7ec2fe83b10582) (w 0x22c04381371282 0x48402b813b011a 0x1f403f807902f2 0x227c3a440578db2)) (q (w 0x1044061c7390137 0xad4160812900aa 0x15c0aa86d903f6 0x30a08ec13f0116) (w 0x31400a841115ce 0x102452387e48243 0x14241648af1112a 0x206c41181290e92)))) (q (w 0xf8c08e81fd0242 0x3f402b81551282 0x5405c813f011a 0xc741bc40b9818a) (w 0x4a415a81fb042e 0x8ecae70736 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,11363464594522737000452),(1,8707908163813707972805),(2,3173083187703512612868),(5,163),(6,119860593524869),(7,127008962437301),(8,67103315912816914985115793),(9,119860593524871),(10,1474612),(11,119860593524883),(12,138555177050236),(22,1613965),(26,7231938918596048126085),(40,117654522871849),(42,9224385468831423414431),(43,1026908135946821732),(45,2072663),(47,9335065932723589333078),(50,111234310927533774389641225),(52,17),(53,111233277801860082050605073),(58,11275468937),(59,229254953050189),(64,1121523866068074593),(65,6510313489),(66,9224389968030521000091),(72,557139212270719285252192338054),(73,1531292051282067538),(74,9298280533166451032116),(75,6510133289),(77,1135032457134612533),(81,10921436354321060249608),(86,155037179535383),(88,77379554490089513927573649),(90,549698878387692532639506481292),(91,13909844948901845311568),(92,4624894526900683914143283180331108),(93,846764701010518156),(94,70126147164347284642439316),(95,1261057378787713056),(96,76472970819332340091977876),(97,1135032465456136245),(103,16912449623),(105,1711436586065436741),(107,9798992004),(108,1040432131384615062),(109,68725987049527),(122,12544173321476656103430),(124,1139540462862303411),(125,1697925782552551465),(131,18790932487),(132,1878034033922203674),(133,75566055071195379099197599),(142,20828907446226936964122300396116251991288126210180),(152,67405289081771194986889352),(153,68007944116079295816859781),(156,67102098400679855119319182),(169,13134536697925675286586),(174,68726724976688),(175,16913375373),(176,1121500773102297223),(177,9445746396616225054880),(178,8523364128893101547655),(179,8301967182756440096913),(180,66523205255204),(181,107598973193148621682065491),(182,118207298977924),(187,6778429481),(191,10773132750418941878276),(192,10773348923201055662084),(193,8412728730136951906404),(200,436899746758787080),(204,810742502202318980),(205,828761849185280148),(206,1026915284316102788),(207,1026919682631049348),(210,161630893957126),(211,224853752078342),(217,66525151658025),(221,819750800968704134),(222,69219342092158518741434516),(224,15975150614050240872489),(225,139104865665144),(226,732948758531360015135107252228),(229,8560329705972384997541),(230,8412719718539650654308),(231,436896996637728790),(233,208928685137980),(234,25301065781),(235,115466435861702437593628716),(239,8560118009301034123397),(240,76171514145718916993065096),(241,9298203974172413665476),(243,66527702065244),(244,991319),(247,1040433780048076967),(248,208930027315277),(250,49482653908998),(251,5192923327529852774867304614977686),(252,261232970327973894),(253,102266259734690),(255,1441321209106374688),(257,1711543788650840109),(260,841829754009663420360179130372),(262,105016045478050),(264,41875225632112429416276186913444053132),(268,12147925126),(276,8523364137141049639047),(286,12550807720),(287,105015240016016),(294,1384535),(301,837769598330101906),(303,9445872502354197463202),(304,1720544388754931765),(308,117661570228358),(311,1711436585126109276),(320,126039962567322489535766569),(325,8449455563656137965702),(327,1139548161390158012),(329,229261395329077),(343,1396149423549374486),(344,633900564269812921492781580448),(347,1333091880732508167),(348,22817767430),(353,105015844151461),(354,124258908332187),(355,32989040255024),(363,1531377811108495392),(365,25636347995),(366,139102583586856),(367,881516076996489581434625130528),(372,68726255485010),(382,887298196832829572),(383,896305396087570564),(384,55531176124457),(385,1013430327178879111),(388,14027366532),(391,59380406550569),(392,93701086090568984810676262),(393,8389599285),(396,15302492357),(397,13691822212),(398,15302434948),(400,51682885238791),(405,18790744069),(406,126457663250566),(407,68010047315151562520797317),(408,51682885156872),(412,9445746397711977652305),(417,27381153868),(419,828762948898177174),(421,828762948898046100),(422,932334193106534532),(424,68726255525970),(425,986377388634980484),(426,1711436586065551420),(428,1044961022799651021),(429,68727597736028),(430,68727597539398),(438,1153060606586691772),(440,549710667369743579201369833513),(442,2621457),(443,139100570427539),(447,7637744768020833730696),(455,563017030409273421),(456,193520556679200),(459,77380587521267891392741535),(464,8264965591174996852832),(469,188022797295635),(473,119861130453138),(479,779215654939140231),(480,230905831153712),(481,20670013493),(483,1121523316176773159),(484,4612235513110284541984),(501,22817792091),(504,8302021208908934291598),(505,1044962122311327951),(506,1121499673590669476),(507,626473226191728011716364353695),(508,138546787311671),(515,66526963490856),(525,68726255435817),(527,153937466810409),(539,1396146124611698710),(544,4612235510914549940284),(555,9445872500154771898583),(562,26106167395),(564,1126026365982359730),(566,202317387898928),(569,1603336999258267693),(570,1603336999258103813),(571,125736808198688971841634345),(572,968374536474124328),(579,1261038134985228295),(582,633901773859710819173389476008),(583,67102135271651103913197713),(592,2029371555880987058182),(593,68727597342752),(594,22817767429),(601,15533280033379619045417),(602,208915598770235),(603,1657368647431487533),(606,136904701681830),(608,138554371768492),(609,69823657410009289765150852),(610,138554371571884),(619,558499136593879121),(621,229256563826765),(636,2293777),(650,229254953140260),(654,138555311210682),(659,37783433323425291303231529),(660,8560329707621384003716),(662,3481929),(663,227055459819558),(665,9150598493085333971064),(666,8043708269821393158276),(675,68725718335532),(678,9298226487219660783764),(679,8560329705974398378119),(680,216055242866692),(681,218254266122244),(682,127558851551271),(683,26105823276),(684,222652312633348),(685,224868918812704),(686,7748447747163028619411),(687,1878069770264739893),(688,1121500773102297238),(689,3022969),(691,3547445),(693,15237560077027937501210),(694,1711554783766782029),(698,3449113),(700,3514649),(701,3547417),(702,8523251546600273862791),(703,3350811),(706,19663372332),(708,3350821),(710,3252519),(712,3350823),(715,3449129),(716,981897982155833478),(718,3547433),(719,927853684095934598),(720,26374520908),(721,26575585324),(722,27112456236),(723,27448000556),(724,558499136593936460),(726,558499136593936465),(727,21475631145),(730,1031425482020004013),(731,247724370536218646),(733,3449143),(734,68726255525958),(736,9335097462319832473764),(737,27179827276),(738,26643038307),(739,558479892791328812),(741,1044961022799282325),(742,1044962122512392367),(746,1121523865061089449),(748,3547457),(749,3252551),(751,3285319),(752,3318087),(753,3318109),(757,15436669071),(758,139103523487844),(759,153938138210359),(761,216195324518252552),(762,27112800355),(763,26575847500),(764,1878068121400131634),(765,756685010740740136),(766,1026900988382969956),(769,68727664844892),(773,53332488298518),(776,335889),(777,20871651350),(779,101167352012950),(781,573457),(782,126039962567322489535889461),(784,963850593599782998),(790,3514721),(791,819735405523927094),(793,16980426977),(794,1008886589873487968),(796,8523224525002106986646),(797,9335065910729732423820),(798,3449189),(799,3481957),(801,76170886956420411069636741),(802,6936791021115155751046),(804,69823436044547667759497311),(807,3481969),(808,1121523316177961144),(810,180325276221445),(811,222122824081440),(812,66524480405536),(814,991249),(817,68727597662268),(818,238048294379570),(822,1117012568181407864),(823,32987496456200),(825,67707446749699107198189704),(826,103912238260260),(831,18858262596),(832,9445746397714998403232),(838,209460656488470),(842,68725785681975),(847,22817841234),(850,626467786025566774630070681732),(855,86871217586308),(860,1121523315305259177),(865,77682819084263437972709545),(867,13577362137386958168112),(868,68726255403068),(869,9445872513899271258316),(870,66524480446514),(871,14021128846212858519629),(873,27381211229),(875,153934379532293),(877,512564606734553706001419346056),(878,68010194893611054184792209),(879,195719848542244),(880,8120664096),(881,66525017374773),(883,1387164214124494853),(892,15237452008780970213426),(896,22817841239),(901,27985223767),(904,522466313918402277334697787524),(909,9335097462319832473769),(912,202315508588581),(913,405371800319614980),(915,7047444454062500708488),(916,1116972980930379896),(917,846777897163571333),(921,27985223762),(926,89471357580214822426968070),(930,261238468154548230),(933,153934379532295),(936,626473526762809314453939830934),(937,6509953046),(940,436900847075794976),(941,101167217877125),(942,855785096552554646),(943,846777897163497605),(944,25636610142),(946,940931155360002485149975625732),(947,14021056788619290443844),(949,25636356179),(950,21475631121),(951,3416421),(954,169328817659957),(955,3383639),(956,3383607),(957,10330721647072387530757),(958,30240126795798),(959,3416445),(960,16624611785777595736539140),(961,1477236209625047126),(962,127558852436134),(963,153937466810400),(964,66498963579883553704525964),(966,227055459819542),(967,68726255222832),(969,170427993726998),(970,105015374364819),(972,3383679),(973,6936791011218947203212),(974,8560329700476839968903),(975,8389599326),(976,2629753),(977,66526963810336),(978,180241),(979,16980426966),(980,432397797070389324),(981,5131964674744637221160028231426193),(982,3137889),(983,27716960350),(984,3121461),(985,1715930838434734148),(987,3416405),(988,1008926177124515936),(989,20736819208),(990,8523409190731657134287),(991,1013430327178879126),(992,3449173),(993,369332556396904484),(994,9187491976835109216406),(995,436899746759082016),(996,68727597736033),(998,9150409306713055330424),(999,21475328045),(1000,1153058409375260841),(1002,8120565792),(1003,229254952878133),(1004,247724370334842902),(1005,21475172384),(1006,66524144902180),(1008,8302016720153452175506),(1009,169328482099236),(1010,49483123998764),(1011,7932928714643804070023),(1012,103366442524819),(1013,45634832875524),(1014,1121523316177797284),(1015,1153060609606779061),(1016,4706091014078297540169694620868744),(1017,18790817824),(1018,1121499673590669445),(1019,3416373),(1020,138004280434854),(1021,1873550777609060432),(1023,11806154915547757723652),(1026,1044962120432017577),(1027,732891030773960425199361998856),(1029,1153058409375244457),(1030,4564077015905960722182135312597124),(1032,180326417072136),(1034,25636356187),(1035,950360688727212182),(1036,25636356147),(1038,7674638263316085088398),(1039,229252738285621),(1040,1126021967399051411),(1042,210015110307927),(1043,563009333827960900),(1044,111230510583068039596974113),(1045,9445872500154973225119),(1046,21475860525),(1047,32988906012704),(1048,208915598639164),(1049,68727597793340),(1050,138555311251631),(1051,8560320698774472663204),(1052,3221487638),(1054,3691421741),(1055,2213848006016427655176),(1056,186925366075460),(1057,1017933926738911410),(1058,1400688211777126460),(1059,2582850441485029261320),(1060,68010194893611054185111712),(1061,3449161),(1062,3579091732649654616072),(1064,9298203974172413624516),(1065,6936818032816711434380),(1066,140754468692149),(1067,828762948898160788),(1068,2793801),(1069,139102919516319),(1070,67708037108559861022572640),(1071,9187528014426543669428),(1072,3579082725450399875080),(1073,1603372183831986244),(1074,186925366157403),(1075,170427993727014),(1076,139100905914530),(1077,26391030841376),(1078,67102098387169056237207694),(1079,1603340847750471748),(1082,1040454673789214919),(1083,1126024165750956215),(1084,1017933926738911415),(1086,68726255493161),(1087,162730942472230),(1088,105015240097950),(1089,12819210398),(1090,1531276656240148556),(1091,1139511873076895877),(1092,208915598770268),(1093,22817824836),(1094,1139534965237276850),(1095,1044962122512515238),(1096,1657384041869451297),(1097,8120967260),(1098,8389361717),(1099,193520556802080),(1100,23623114844),(1101,563017030878855200),(1102,27985150020),(1103,8389402677),(1104,8191322757010027561095),(1106,117658348609669),(1107,208915598884909),(1108,1711436586065240109),(1109,27716984926),(1110,3514697),(1111,3726616139045353701412),(1112,77380403053828803833544864),(1113,180325276237865),(1114,68726255222820),(1115,8120967209),(1116,22817841244),(1119,360325355732647944),(1120,7748474768760792842387),(1121,14564376673),(1123,180324605132841),(1125,76472860093831900956860550),(1127,125356539945014),(1129,71335183677961894102442152),(1131,1333157302144147492),(1132,1013430327178879174),(1134,846777897297813668),(1135,68010268423846432108322958),(1136,9150553435095270719608),(1137,3547447),(1139,1121523315976364201),(1141,180326417088553),(1142,1121496924677243028),(1143,218256749289476),(1144,810740300292784168),(1145,180326417088580),(1146,563017030879117394),(1147,68726255444028),(1148,103915996954786),(1149,1396149423549374502),(1152,26391030824977),(1153,77380587498732848476881044),(1154,1031448570488528965),(1155,274748715535745028),(1156,9334975842585475760268),(1157,1333121018059104264),(1159,1531393202660483108),(1160,8120434696),(1161,8191322758108935544991),(1162,26642366473),(1163,76473007717344430653874309),(1164,66525822763076),(1167,9298203974172413624452),(1168,77379554463065167451390111),(1169,9445746394416664912032),(1170,9445746396066469306528),(1171,1711436586065633340),(1172,127008760193063),(1174,8117504253864033755205),(1175,11275468849),(1177,846777897163235461),(1178,15436791891),(1180,62870046294216368882516103),(1181,1022420481855627428),(1182,22012264465),(1183,1022418282630906004),(1184,1026940575633997924),(1186,8523224525002509566087),(1187,515036255277526834930159779856),(1188,6494006103054195196039),(1189,8449437547608159715461),(1190,828762948898250902),(1192,19864559652),(1193,77380587552798587014054061),(1194,66527232131113),(1195,67102172214685994126139542),(1197,97318457376933),(1198,195719848419405),(1199,1878069772278186061),(1200,127558852845766),(1201,1130533264211607716),(1202,138553766936645),(1203,9445872502353861918882),(1206,175925887311904),(1207,10773348927599706152964),(1208,7932901679850289528979),(1209,118209647992979),(1210,1139548160517742780),(1211,15054128484548182933536),(1212,6510305312),(1213,2695185),(1214,20804198419),(1215,544961945942654984),(1216,9150598490336890331256),(1217,186923487027268),(1218,193520556793888),(1219,8389402711),(1220,18790817814),(1221,1026918033095172228),(1222,162730942472228),(1223,162738794266665),(1224,1121522215793655977),(1227,180326685605929),(1228,9445872513899271258321),(1229,846777347407683732),(1230,208915598712892),(1232,68727597793372),(1233,208915598712924),(1234,9150553421901131186296),(1235,74960337625144171764678804),(1236,9150431836806961201300),(1237,21476384800),(1238,8120508448),(1239,270246217769156630),(1241,153934379614213),(1243,8523409190731656716435),(1244,1603336998922854436),(1246,25636356155),(1247,1603340847750348851),(1248,8120434710),(1250,186923150925843),(1251,66524480348192),(1252,1333121018260430853),(1253,544961945942671368),(1254,216195324518334472),(1256,7932955736241568268447),(1257,103912238424156),(1258,427889798456754220),(1259,12102532333115552104454),(1260,175930249535520),(1262,3221487624),(1263,3221561376),(1264,1040457422433755271),(1265,186923151482948),(1266,1139547059999326328),(1267,202317387923497),(1269,8523368657784918950023),(1270,1531276105209036844),(1271,7674638256168252850309),(1272,180325276221481),(1273,9150593988936689303702),(1274,616563055383340424267178508446),(1275,222657614962764),(1276,968375087236694163),(1278,335904),(1280,114852565098896835574423603),(1281,215510050988038),(1282,436900846270414856),(1284,1135007168165814326),(1285,1878069770868981828),(1286,68723503718453),(1287,794665),(1288,8560329705972183711912),(1289,626461136084909589234153734276),(1290,69823657410009289765077124),(1291,62870636662092569238446220),(1292,8523224525002509770911),(1294,569517405508739995735159873672),(1295,1477359903944867908),(1299,1711436586065690677),(1300,1139537714687090857),(1302,28790415382),(1303,17531453724441157293981700),(1304,1603411766250586180),(1305,9335178527112722612397),(1306,1121526065091354820),(1307,52896666541324006669254792),(1308,815243901531111464),(1309,136904701681761),(1310,1153058409308528824),(1311,27985420389),(1312,1031425481885761669),(1313,1603468391569203268),(1315,169328817692725),(1318,67628085731350),(1319,1126026915805282482),(1320,68726255165481),(1324,8302034753247350751377),(1326,180165426779570180),(1327,8560329705972385112215),(1328,77379554463065167384281233),(1329,261232968851308548),(1330,153942903357462),(1331,4501446951832616607794),(1332,237502900961340),(1334,8560329682882506571926),(1335,1153058409308528856),(1336,8302034751047790231645),(1337,999917878962176135),(1338,8191327264457945768071),(1339,8523395679382683246727),(1340,1044962122311327879),(1341,633900261816965561004399517841),(1343,1153060607593439420),(1344,1130525566757953671),(1347,1139534415481462938),(1349,170430141227061),(1350,138554371571901),(1352,1121523315305283753),(1354,193520556818512),(1355,762601289891174015509872132102),(1356,22884302856),(1357,6936696432327499325573),(1358,626467786025566779028117192836),(1360,9187518980837935972488),(1363,126457663250599),(1365,93094298701837402898923573),(1366,169328347815977),(1367,98967322140813),(1368,1139547610023649464),(1369,6510272567),(1370,990879888884990013),(1371,405365749113208836),(1372,224307687710813),(1373,71335183677961894102401192),(1374,10604380193),(1375,7342659925882862485639),(1378,1067474069577007252),(1379,549710667369995814319500083332),(1381,8560329705974398263431),(1382,1531273356832292870),(1383,77379554481079565960872095),(1384,1531265659311276036),(1385,202317387923473),(1386,170436315242534),(1388,21475328041),(1389,127558852821031),(1390,1139530566855147724),(1392,10920927384338698674184),(1393,127558852821127),(1394,1711436585126060123),(1395,123709890871443),(1396,60150848751903525773131908),(1397,1035947775090065607),(1398,9445872500154570563743),(1399,13691822229),(1402,180326685524009),(1403,109409527963689),(1405,194069976580101),(1407,9187491977934352736390),(1408,67103352950426848959185046),(1409,27448025141),(1410,59930162446394),(1411,15034163287),(1412,208915598770267),(1413,563002186062725181),(1415,114852565035846441864962092),(1416,1116993323036344440),(1417,49483123998769),(1418,9335169523762027266236),(1419,59847953106111429574983815),(1420,93098061459254595981475844),(1421,26576134237),(1422,136904701681862),(1423,10773389486384832880644),(1424,1540278906819895303),(1427,981897982156128310),(1429,126458468614348),(1431,981897982156013608),(1432,7231862348606625349765),(1433,169335864074290),(1435,27112480821),(1437,1040457421158785193),(1438,53199193144132843315757192),(1439,1031427681043259561),(1440,860288145685758111),(1441,20871569430),(1442,67103352950414751847989380),(1443,8560329705974331457670),(1444,1387164214124494893),(1446,139102583701558),(1448,27917467656),(1450,47832446976019),(1451,491537),(1452,117659019255894),(1456,1121523316177690793),(1457,8302034751047588896913),(1461,22817767443),(1462,126457864577158),(1464,68726255525982),(1466,1135044010866114776),(1467,7268809886546642665604),(1470,21475328017)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2695900 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2422090c89f0029 0x1ce4090874910d2 0x1b6406280b9023a 0x23407e805702aa) (w 0x209439740b98116 0x1e5433889710f32 0x2b9c3a487391062 0x494164886907fa)) (q (w 0x23404580b90246 0x3f402b81550db2 0xd9c1be89408173 0x49410683ef014a) (w 0x84208ec6d90246 0x15c0c181cd0bda 0x1d2209bc1550286 0x105420c87390242))) (q (q (w 0x50c08e811f026e 0x281208fc15500ae 0xe6c0c1413782a2 0x1641c481370e72) (w 0x4a4106809f014a 0x107408e80c5023e 0x55436c80b90286 0x2b9a05cc0fd00ae)) (q (w 0x73c39c411d8732 0x1cbc16480a5023a 0x2ec05a8717024a 0x4f406e80b301be) (w 0x1b6405c80cb0276 0x2e607e805702aa 0x51a08ec2c9039d 0x1ce4573808d0862)))) (q (q (q (w 0x1c5c092872f023a 0x32c06e80b301be 0x2e407e805702aa 0x2b9c44f873881bf) (w 0x1d2447c8015011a 0x3f40a0808b10d2 0xee208ec6d902aa 0x19c42ff8a27125a)) (q (w 0xe6c1d2850b1156 0x1ce421781830e5e 0x543a4811d113e 0x107404588f910d2) (w 0x1b6406f81450282 0x2e407e805702aa 0x2b9c20c80c281bf 0xfbc00a808d1282))) (q (q (w 0x4a43cd81450282 0x3f405c80df0176 0x110205cc05702aa 0x142c20e839305a6) (w 0x32456284c08187 0x1ce420a839b06f2 0x15c0aa831d0186 0x30e28f825d0172)) (q (w 0x23d43db84c70ff5 0x60c39c8405076e 0x30e285841d0186 0xe4c3db86271529) (w 0x10bc0a8873881bf 0xb240ff8000823b 0x17642b380c9025a 0xc3408e84450c62))))) (q (q (q (q (w 0xdc02b80df0772 0x7341c98419083a 0x1cbc217873902aa 0x974061874900b6) (w 0x207a061c0b90bfa 0x32409682c903ea 0xe4c08e84450c4e 0x107401b80570832)) (q (w 0x7341d483a704ba 0x1ce405c85fd02aa 0x30c1d2872f085e 0x1cbc21787390136) (w 0xe1a04dc0c3074a 0xe6405081830096 0x103c20a8941011a 0x3b409c40c382ae))) (q (q (w 0x17f4013802511da 0x1b640c180a5016a 0x2340ab83990142 0x15c20784151282) (w 0x225400a40df877a 0xff40f4874701be 0x1d0a06fc4170e92 0x191427d84e507e6)) (q (w 0x24cc15483db1242 0x51c0b3811701ce 0x29405a85fd00e2 0xe6405086d90306) (w 0x10544a0808d02ae 0x191208ec057081e 0x4d44d387c509ce 0x47410681231266)))) (q (q (q (w 0x37c3978895002a 0x17f4012802700e2 0x28420b874907fa 0x15c1cc80a5016a) (w 0x60c2078941011a 0x30c36c8157082a 0x92c3c040b580ae 0x37e06787368187)) (q (w 0x50202ac42b00a9 0x35a08ec145070a 0x4de074811f81c2 0x4ee02480470535) (w 0x1ac209ec1e90e61 0x16c396413f80b6 0x5160f4872e8283 0x2a422885cb0a99))) (q (q (w 0x17645be869302b2 0x289c35681d10cfa 0x29bc2a4850b097a 0x11f410784a702be) (w 0x1c6c38f82d30312 0xa9400a849308ce 0x1ec413341678ca2 0x20438a4179944e)) (q (w 0x11f41b784c50a86 0x29bc24984670fda 0x124c23381cb02ce 0xa9c32840818ca2) (w 0x9ac09641678102 0xdcc1b787ed04da 0x4b20afc15f098a 0xc6a0c1c157005a)))))) (q (q (q (q (q (w 0x9b41358183082a 0x119c23d847d0066 0x28420c1c6510926 0x60c0af81cd83d6) (w 0x204249846702ae 0x15240b386ad0ca2 0x734262408194de 0x150c51d871482bf)) (q (w 0x2232040ca6f0102 0xf6c5a6416784b6 0x60e0408a3b0e2a 0xc6c23e81971575) (w 0x9a41a28851098a 0x122c24481eb036e 0x124c0dbc4671422 0x20438a83db0306))) (q (q (w 0x1c541ed8713049a 0x202c09040818102 0x60e24985288243 0x2020e7c8590775) (w 0x131455d40819476 0xd140038b4683a3 0x1fb442882150332 0x76e2498467146a)) (q (w 0x8cc51384b30ced 0xf6c37987410a16 0xb4c285817883eb 0x7d453785490032) (w 0x28d40b784a7002a 0x115a0bcc7ed001e 0x1a620fac54307b6 0x17340fd42118c36)))) (q (q (q (w 0x3428b83ad10ee 0x66400584670972 0x1fb40078a35042a 0x12240bc83250926) (w 0x1aca0bcc49308ce 0x297c328421587b6 0x124c23380e7042a 0x22343df8548842b)) (q (w 0x92e18b800c8443 0x150c21c81310421 0x234c55d81ed0a3a 0x28541d7836f09d2) (w 0x35c18d80730612 0xa14110802d0496 0x153c0058a6f0ca2 0x122c10a8179001e))) (q (q (w 0x124c2448325063e 0x1b4423413188ce 0x4c41ed86f30466 0x122c24481a1063e) (w 0x5e4182849308ce 0x247a098c0811476 0x5e627483b30012 0x1cb2108c4d3144d)) (q (w 0x5e210ac05b0a86 0xd3c0e881ed0a3a 0x6e41428269068a 0x194410a848b0912) (w 0x3c249846714de 0x11340a4878882f3 0xa441468a3d08aa 0xecc28e84e9050a))))) (q (q (q (q (w 0xb40e8800903da 0xe0c1c0831b15de 0x2bfc0ed8345069e 0x122c0dc8489001e) (w 0x5e41ee84670926 0x6e600c874082f3 0x20451d813102f1 0x28c1e3833a82f3)) (q (w 0x1b440f85950bd2 0x14643f040a38de2 0x24095812d0a2e 0x2bbc18d8417051e) (w 0xb405182c906da 0x2ad413340a3860a 0x16540a687f7082e 0x2abc01781c9139a))) (q (q (w 0x28c3f686a502de 0x1bc4396823300da 0x4c40bc805b042a 0x3c00a849308ce) (w 0x2045b080811476 0xa5427288e6805f 0x2ea040c1af0546 0x67c550809d0132)) (q (w 0x8fc44180b31336 0x2c10688a501d6 0x8c09140998102 0x4bc3f88ae9004a) (w 0x83404c80dd026a 0x20402983cd0016 0x8e24b82a30baa 0x152404a88b50d69)))) (q (q (q (w 0xb2412e82a306ee 0x2cc441819f04e6 0x76417f816f01ba 0xa8c005802303be) (w 0x175404087d1035e 0x29b43c28053092e 0xbc15181af100a 0x9343894023892e)) (q (w 0x125c2a481208103 0x256011871f0e2a 0x101404cc3a505d1 0xb943af816c813b) (w 0x195a051c2a506ee 0x2cdc40f40b393ee 0x100c05989f70ba2 0x54418583930f8e))) (q (q (w 0x1a7c1d485588177 0x18c2ec87b70cae 0x2134318862700ba 0x5441c980bb088a) (w 0x1c5c00a80bb8616 0x22b43c140eb805e 0x5bc36f87c70c82 0x28c56584631276)) (q (w 0xc2c07582a505ca 0xe4c0a8805b0e26 0x1c5c24b8715012a 0x20204ac023005e) (w 0x206011809507b6 0xc7c20e83a307a1 0x10142de8b7105d2 0x21bc46783b881d7))))))) (q (q (q (q (q (q (w 0x1f0431e8717119e 0x142c2548a270cee 0x5428085430e3e 0x20404a8a91054a) (w 0xbc24b80230e2e 0x2061cd84608047 0x248a04ac97b1279 0x29844928b270736)) (q (w 0x1a4c38983db02b6 0x233c5078715012a 0x138c24440958dda 0x1c7a090c3250f7a) (w 0x1c5404a85430836 0x1c5c01186ed141e 0x21f40674095805e 0x26438b412b80b6))) (q (q (w 0x4ac02d80cf005e 0x1bb40178717012a 0x28fc23b40958046 0x18bc07289ea8133) (w 0x18f44df82628257 0xc2c33e86770ace 0x5bc33a412f933a 0x169a098c8ed04e6)) (q (w 0x844131413585aa 0x12a4169812e82f3 0x229c3d88aac825f 0x171453382450fca) (w 0xe94169850b1636 0x22540cfc4010812 0x285404d86b483a3 0x116204dc00b026e)))) (q (q (q (w 0x1ad421780e7065e 0x56c0e8872f0136 0x53c033866e8137 0x26c1fe889480cf) (w 0x26e16980670d36 0xf6c44a819f0e5d 0xbc09786f50136 0x4c204dc0950046)) (q (w 0x1aa2098c24f0542 0x4c410c894501c6 0x4c615086f5049e 0x2b642e9859712a1) (w 0x23b4139816f0592 0x29920cfc2a1049e 0x46408d88f90e4e 0x23740b789508233))) (q (q (w 0x174c2cb85750232 0x27d208cc00b15b2 0x58415081190592 0x38c06580470432) (w 0x4c40cf8219128a 0x26c00a82a1049e 0x11e0118095005e 0x8cc140859515c1)) (q (w 0x542a1806d082e 0xf6c57686b48137 0x16c2a1809b0e5e 0x11841cd8b2e8137) (w 0x13e4347815b14c2 0x7d4185861d0ae6 0x1bd416e841707b6 0xbc00a85430136))))) (q (q (q (q (w 0x123402380190046 0x150c04a8023005e 0x1cba023c0470032 0x251204dc2dd02ee) (w 0x1fd43f480d701c6 0xa840058a1911f2 0x2ec37a4119849e 0xbc3548119002a)) (q (w 0x1eca05dc0950046 0x101413783510616 0x283c05d41318952 0x46608c86b28177) (w 0x58637981770e71 0xbc04a8119002a 0x8e01180470176 0x1f92017c2930d05))) (q (q (w 0x240b340478ada 0x2ee2a18500812b 0x2cec361802903c1 0x124c233880b0a52) (w 0x119c32181828233 0x22a45874167892e 0x67e2a88a028307 0x293a0b2c1650145)) (q (w 0xa0a0e8c51904b2 0x54a0edc27f0186 0x15044de84cf0a22 0x17443b785cf0f32) (w 0x70612181c082a7 0x11cc3f28b0508d9 0x26f42a084cf0a22 0x5c0b68adc83bf)))) (q (q (q (w 0x5b6209800d0026 0x35a0f0c50b0c05 0x20dc3f642118172 0x8fe4e48a2e8443) (w 0x1de43bf8a0104fd 0x142c17a85cf0ba2 0x96636b81da849b 0x1f62134c0d50d61)) (q (w 0x55c0ad8269125e 0xb3411f4269829a 0x8cc126423f90fe 0x9b60098598849b) (w 0x6e2137cb590e59 0x1bf2140c73905d2 0x3ae50786f501d6 0x16e42ca880704f9))) (q (q (w 0xa0450584d90752 0x574036830b0046 0x6e424987390952 0x1ce40dc887d0466) (w 0x124c35c80eb0de6 0xa1636389bc8503 0x1a0c4be887f100e 0x1b42dc85950c96)) (q (w 0x1b1c0ef428d8466 0x17643cc865315b2 0x8cc2f885e7115a 0xa461d3869e851f) (w 0x1dbc14785ad132d 0xa343db8291051a 0xcfa146c6f30e72 0x1de4296897d122a)))))) (q (q (q (q (q (w 0x17bc2fb85710aee 0xc2c20183ff0726 0x1ae41468a0f0dea 0xa0428f80230926) (w 0x193c03282088503 0x17643db876f0a2a 0x189c3158afb10c2 0x54444c83930c62)) (q (w 0x16da032c6f30616 0x32c1b842098346 0x27240ef81db083a 0x18fc3278ad91216) (w 0x1764471859d0f32 0xc2c30485ff0c0a 0xc2c1dd823300da 0x283c37a406580ca))) (q (q (w 0xa0403241df8e72 0x1ae4011849303be 0x1b454c4281802a 0xb7404e83f8851f) (w 0x182a04ec6f30dea 0x35402d83f9080a 0xa4418087388523 0x8c140826f013a)) (q (w 0x27624980150d72 0xa061d2867f083d 0x2d0c2eb867b0ec9 0xc3401180d5145a) (w 0x16c01183f90502 0x76e2dd81da8523 0x1054573840f04d9 0xace028872e8527)))) (q (q (q (w 0xad622d814d13f9 0xe6c00bc01704d9 0xbe40a68abd08c2 0x1074217842902a6) (w 0x54e119830b056a 0x12a4187838d0131 0x10b40a940998616 0x32c1474153856a)) (q (w 0x10b41d183d7076a 0xff40b687bd064a 0x6e42a181f502a6 0x54e185843b0132) (w 0x5a040c15b0101 0x56c040892514c2 0x56405a845882db 0x1e9434d86b50732))) (q (q (w 0xc9421683d70196 0x9b61cd8a5883eb 0x1c063859f0249 0x10bc2618b6300ae) (w 0x2c0a686b5016a 0x7d4308869b13fa 0x124c159815382a6 0xad6254882683eb)) (q (w 0x27400a829103e9 0x129c4d5853e83eb 0x15e42a184710bae 0xb7c0dc83fd09aa) (w 0x1dbc51f83bb0772 0xc2c04e843b0f6e 0x1ae40fa84930dea 0x24f42f48291802a))))) (q (q (q (q (w 0x124c0fa86f50616 0xba215dc0150d72 0xe341a18401074e 0xb062f285e9143e) (w 0x6e42a1841702d9 0xa442b9855b0582 0x10ec01182bb0d1e 0x7d437a830b013a)) (q (w 0xef400a86b90926 0x1a0c3d4854082db 0xad42008409147e 0x232c00c82918a16) (w 0x1a3c21784c3000e 0xef40b6814f0d52 0xc2c04e843b0016 0x1ae424981f50dea))) (q (q (w 0x2c840d2409d802a 0x28fc2dc860d0506 0xba406a8b1b0b1a 0x124c0b6c6f5074a) (w 0xb741fc86b90046 0x1ae40fa809d0de2 0x5b204ec023002a 0x1bc41fc827b036e)) (q (w 0x36a0b6c2dd0046 0x2745ba40db880a 0x7d402d826e83eb 0x6da0fac0150d72) (w 0x2752137c02304f6 0xb541668281060e 0x35435c816d049a 0x2ec06f8695084a)))) (q (q (q (w 0x27400a81f50046 0x93413782b2849b 0x7d405d86b902da 0x1fb20b6c09d002a) (w 0x28420fac1970496 0x94c1d78a4f106a 0x1efc0fa80d7158e 0x8c13d81210016)) (q (w 0x9362338a790d72 0x293c28e81f31421 0x35c48f82530692 0x94e011827b08ce) (w 0x7d423e834902bd 0x9341e78253032e 0x15244b0812114f2 0x1ae4011827b08ce))) (q (q (w 0x1e41cf415f8a02 0x7d6003859f024a 0x1d4096826b0069 0x7d4136836506d6) (w 0xa4c10c815708b2 0x141c35c8121085e 0x106c3794075800e 0x10bc5a2424d8e72)) (q (w 0x2c4db80e500ea 0x57c07581b9049a 0x1aa2129c6b9077a 0x94c0a9c6b902a6) (w 0x3ac0dc83bd049a 0x1ae404e816d02be 0x1d440640eb802a 0x15240a981210f3a)))))))) (q (q (q (q (q (q (q (w 0x3ac0af85010016 0x1d60b68015013a 0x245400d86491099 0x25f2075c0cd11de) (w 0x54445f89150c26 0x48406580ea8243 0x100c1ff83930bee 0x194146830b02a2)) (q (w 0x8c35c81df0016 0x14042a1851f02da 0x19604e8075002a 0x121c075c391156d) (w 0x28ec03241219366 0x1ee41928b1c82a7 0xc9448b80d682bf 0x216c2338b1d15c6))) (q (q (w 0x5b40a986b312e6 0x54280854300ca 0x882032c09d00ea 0xac203ac49308ce) (w 0x122c0d08269082e 0xf7427e81b708ce 0x9ec24982a500ca 0x6da04ec0150046)) (q (w 0x27451e854302ce 0x54011827b07ba 0x217204ec49300ca 0xbe41118225029a) (w 0x122c50883cd0796 0x8cc25985d3163a 0x2741ed81190de6 0x8c13d84670926)))) (q (q (q (w 0xeea04ec065002a 0xc2c2f487b7051a 0x27439c80230a3e 0x67a08cc06507b6) (w 0x33406881539392 0x8cc304828f0b3a 0x3d4068820882cf 0x231c4cb838d02ce)) (q (w 0xef437982330232 0xf6c39c80230616 0x1aca07ac09d00ca 0x218c49d411982ca) (w 0xb940518acb08c6 0x125c18585e90ede 0x1a62051c015054a 0x3d4051893d0232))) (q (q (w 0xf6c39c830b002a 0x298a051c09d00ca 0x27644be84871366 0x3d62ec88e30af6) (w 0x1bcc08cc4971015 0x28c0dc80990a92 0x19400a83db0e72 0xf740324099813a)) (q (w 0x1c2c2b940a38132 0x12a444886c882cb 0x193c3c380f30666 0x5941d287010c0a) (w 0x18320b2c02301aa 0x3540b283c50e16 0xa420b2c023074a 0x1bc20b2c1650616))))) (q (q (q (q (w 0x150c02d80510232 0x14600a81650372 0xa0c13f8b210941 0x17442dc860d105a) (w 0x17e412485a68233 0x229c2e183430bea 0x109408c877f12be 0x3540df850b0d2a)) (q (w 0xe9402d80cf0046 0xf0445381da8233 0x8cc02d80cf0a16 0x8c06a8281061a) (w 0x1cbc3bf81190dea 0x46437a806d16a2 0x28c028872f01aa 0x14604c809d0046))) (q (q (w 0x19204cc8f90029 0x196028843b160e 0x18a4183884b143d 0x156c44b85e50686) (w 0xe4c0a889790bde 0x23ec06881a4813b 0xd0c3f28591055e 0xbe417b8391045e)) (q (w 0x15e42bd85d70c62 0x5444bc8779013a 0x18942ad8976813b 0x25e41c9809d0ae2) (w 0x1440118a0f02a2 0x25454e405180ca 0x26643d586ca80cb 0xdd43fc86970a76)))) (q (q (q (w 0x105c0ab861d0ba2 0x1cbc185809b0da2 0x125c13e81a100b6 0x230c10a872d0136) (w 0x14402d82430d62 0xff430e40958046 0x85404dc30b0776 0x1edc028805b0e5e)) (q (w 0x28e1af8a1e813b 0x2542dc88c30139 0x1de456d8866812b 0xb243ba809d8b56) (w 0x124c23380230a76 0x6ac153411980a2 0x46428c81fb0916 0x28f4368802304f6))) (q (q (w 0x124c233854312a6 0x97402d809507ba 0xc51a411980a2 0x1f8a001c49308ce) (w 0x119c011816f013a 0x1ac204ec0510926 0x293c12d82bd023a 0x2400383b301da)) (q (w 0x21404e87ed0636 0x113c02f80030a62 0xf7408c840d0826 0x97402d802304f6) (w 0xe04a846700a2 0x17e2088419002d 0x119c51481ef0915 0x19400b40858926)))))) (q (q (q (q (q (w 0x12e40e68aba80cb 0x8c13d808500ca 0x119c001805104ba 0x9ec50840658926) (w 0x7cc24984670046 0xf2c02f83fa810b 0x119c1d682c50912 0xc03285190926)) (q (w 0xbf41d781d0812b 0x12e403a8a35031e 0x2144f08095002e 0x196005800300ca) (w 0x124c03288750911 0x19600183db08ce 0x9fc1d487330b71 0x1f0a042c8ef0aa6))) (q (q (w 0x25743f54095915e 0x15e42eb80b2813b 0x17dc48a80f7140a 0x3b61c980cd02a2) (w 0x3b420183070f8d 0x5443be89790726 0x3ca076c02300a2 0x1e4c02e85bf0af2)) (q (w 0x21612188ef010a 0x2540bd82cb0b45 0x297208cc30b0486 0x9f43c9897d01a2) (w 0x46408ec7d70b72 0xc2c04a817d010a 0x90c076873902ee 0xc1ed802300a2)))) (q (q (q (w 0xb2c08e400380ca 0x1412032c1770486 0x8c13d850110be 0x256001805104ba) (w 0x1eba08cc2cb105d 0x1f0c2d5841d09a2 0x6c0be86e70986 0x19440b0411d8486)) (q (w 0x14412e827b054e 0x150c07680030046 0x119c0e54161812a 0x59403a815e82cb) (w 0x3b410a86b310b6 0x2a4424b80950a86 0x168a03ac00302c2 0xc2c08e808500ca))) (q (q (w 0x20f435980750e72 0x8c04a8543042a 0x3b402880030016 0x1961698a0c8007) (w 0x14400181b90046 0x1324422400381da 0x35416989af1516 0xa9400a40238a16)) (q (w 0x1ad4217872e80a3 0x2162a389a280eb 0x105404040958efe 0xeb4219810a81db) (w 0x47639580148217 0x2db20afc1e90de1 0x1f440e809f0096 0xc37b41618bd6))))) (q (q (q (q (w 0x59e2b0801482cb 0x43e0a5810f0291 0x14f20a5c0870271 0xbbc2a2891309be) (w 0xe3419f416d87be 0x61400a40d381a6 0x5f6138801482f7 0x520c2c2750029)) (q (w 0x1d7400a419f8eb6 0x6de1398014834b 0x520e5c2a10029 0x9e400a41cd84ee) (w 0x76e3af801483a3 0x52064c25d0191 0x31400a40c7818e 0x62e0c58014818b))) (q (q (w 0x520efc29f0029 0x94400a41ef849e 0x6360c6801483e7 0x520c9c1930029) (w 0x9741554197832e 0x66612e81988413 0x5210ac2e50029 0x1fbc00a422185c6)) (q (w 0x93e46e8014849b 0x23c2128c3f50029 0x221c00a425384ba 0x976476801484b7) (w 0x52134c9330029 0xd2c00a419b8336 0x9b64a6801484d7 0x52137c94b0029)))) (q (q (q (w 0x24fc00a42719276 0x9d64b9801484e7 0x5213bc9a90029 0x287400a42799206) (w 0xa3651c80148503 0x52147c5b50029 0x157400a42919482 0xa8642b8014853f)) (q (w 0x52152c8550029 0x36400a42a78ea2 0xaae59d801481b3 0x52157c7e90029) (w 0x30400a42b1967e 0xad61bb80148183 0x5201ac0350029 0x2f400a42bb922e))) (q (q (w 0x86610c8014817b 0x52145c28b0029 0x18ec00a400f801e 0xb061a38014857b) (w 0x243a00ac8cb0029 0x1d2a00fc01f003a 0x1ea43b042c581a2 0x1674275806a85bb)) (q (w 0x193c33488ad0cd6 0xcf2035c4ed0cce 0x60a0e3c1c71252 0x142c330877f1612) (w 0x38c06e86208307 0x4c006853485bf 0x4e139847e801b 0x156209ac2cd0269))))))) (q (q (q (q (q (q (w 0x2c7a139ca2f056e 0xade25484b10b0a 0x5e63fb877f02f1 0x1d3c3a6835b0e85) (w 0xb8e07e80d685c3 0x472067c05b019d 0xb960f781df042a 0xba61ea844907b1)) (q (w 0xf0c33282d103f1 0x14c55f42ef8ace 0xbee07286a880a7 0x1f9432f87991029) (w 0x197c3cc89bd05a2 0xc1c1c68a1e85fb 0xb442d285e105fa 0x26f433488ad03d2))) (q (q (w 0x3c130865f0f32 0x197c3cc866b0ace 0x1bdc00186fb09da 0x144401f8acc84c3) (w 0x14bc3c6876b12fa 0x1edc33588e30a82 0x13b432f87990cc2 0x1bb437b80030df6)) (q (w 0x4b2130c26105fb 0x23ca17fc079018e 0x2684253847b060a 0xc7c2788669115a) (w 0xc37d84670912 0x130a180c6fd080a 0x11ec23e803307c2 0x1aa4233841d0d82)))) (q (q (q (w 0xc5e001843b04c2 0x7ec2e6827d0dd9 0x223428b810b0482 0xc5c25d84b9165e) (w 0x13c4354866b11c6 0x122424583250342 0x1bec23386c10602 0xc44597410b8006)) (q (w 0x1ea2180c4670972 0xc0437e835d1612 0x238c25383bd04c2 0x13b4330877f0cd6) (w 0x68437680030df6 0x13b41ae81828603 0x7ec43c8b2e8307 0x119c36084bb0972))) (q (q (w 0xc440c186fc8623 0x1bec180800f0b9a 0xc7c245810b0006 0x129c2338489064a) (w 0xe5402c89468217 0x19a445683370676 0x6ec10e822509e6 0x122c57180030df6)) (q (w 0x243a0c1c489063e 0x19ac33085670f6e 0xc240c1800f09da 0xc14016816f0066) (w 0x1bec085847b08fa 0x243a019c4670006 0x11ec23e830502de 0xb4416585848217))))) (q (q (q (q (w 0x90400d82631632 0x12144fc82990bf6 0x19ac2b3846b0652 0xfdc354401b801e) (w 0x205c0da81d50dfa 0x107400d83d909be 0x13d4130800f0d82 0x11e400186fb0066)) (q (w 0x6e00780030412 0x75c01d84c70679 0xce0f888a703f2 0x223415d84c30d51) (w 0xc941e680330dfa 0x9240d08491063e 0x293413f82830482 0x107436080cb0f26))) (q (q (w 0x19ac471846704c2 0x1e64330877f0f6e 0x13d433488ad0cbe 0x6c37680030df6) (w 0x17ec15482b48067 0x124419483250576 0xa0c12081a1111a 0x238c233879304fe)) (q (w 0xc37d84f50cd6 0x124201dc01b0dda 0x21c0a4886d0446 0x1a3c0ac80150652) (w 0x101c1ba86f30d52 0x17642338261083a 0xc37d84f50cd6 0xce00d80330dda)))) (q (q (q (w 0x219c121803f05dd 0x238c37e803b0066 0xc37d84f50cd6 0x27b200dc01b0dda) (w 0x142c0e988a7059a 0x1764130801b03e2 0x19843bf87b70cd6 0x6e00186fb09ea)) (q (w 0xcb2019c5dd143d 0xee1ed88d90606 0x6e0af801b0ded 0x6c0a4c1650df5) (w 0xc1a7803a8037 0x10b404783868077 0x274c13b415f8896 0x57c14685fb032e))) (q (q (w 0x103c59786a904ea 0x105c37e8253082a 0x7a4378801b07fa 0xdc15c415f8df6) (w 0x9d43544183851a 0x274c13b81970bf6 0x1bc40af8327036b 0x19843db818303d2)) (q (w 0x2cbc12986fb09da 0x105c37e8415081e 0x6d20afc01b07fa 0x1bec00d83fd04a6) (w 0xc9c17d83d6836b 0x1edc0c1815f036a 0x1bc421684ed0cc2 0x103c59786fb03d2)))))) (q (q (q (q (q (w 0x105c37e8253082a 0x57e0b2801b07fa 0x60e433803f0f25 0x1bec00d83fd1125) (w 0x6e0af86f302ca 0xeec1dc84d7016d 0xbf4354842f01ce 0x198421d830b0f6e)) (q (w 0x147c00d86f509ea 0xfac0b583b8816f 0x28fc330415f8776 0x1dbc3db8a4282cb) (w 0x2dc379416b8cc2 0xc2c4f1898307ca 0x59437e86610f6e 0x2de00d86f509ea))) (q (q (w 0x12ac26385a10065 0x19a445683bd02d6 0xce00d86f509ea 0x13340b5c3930b59) (w 0x193c256822f03ce 0xca0dac4f50cce 0x6c37a830b016e 0x28c429e401b8292)) (q (w 0x522019c509099e 0x6e00d86f103d2 0x2c205bc3fd0571 0xc59540b18862) (w 0x9cc2d241498cda 0x75e00187a68377 0x150420e882b027d 0x1dbc18584170066)))) (q (q (q (w 0x13cc32f87990cc2 0x75c2f681c307be 0xcc0af854083cf 0x1edc28f843b082e) (w 0x197c3cc86610ede 0x17b418581c309da 0x57e10a81e70a86 0x7e20ebc1d70385)) (q (w 0x238c16588670306 0x13cc33585671692 0x90c0df86cd0486 0x57e0af81d7028a) (w 0x16c0af82b30035 0x1c4037872882bf 0xac400d41d78036 0x896286835483cf))) (q (q (w 0x94e3db877f0ecd 0x43a130c1e90e25 0xc398410f809a 0xe5c040801684e7) (w 0x50434b86b102c6 0x9cc0a8814f07be 0xe545694163829a 0xac61d3816a851b)) (q (w 0x207c1dd83b91052 0x19843db852b0a3e 0x58c27686670c9e 0x15020b1c2730e6a) (w 0xb443f2851107d6 0x27b440c42bb8596 0x98c12282f5045e 0x19ac2b385d90576))))) (q (q (q (q (w 0x197c3cc86610f6e 0xc1c139873509da 0x63400d416382c6 0xbbe4c8801a8577) (w 0xbda0eec1dd0035 0x1e6416e42fb9606 0x13c420084090cbe 0xbf635e81e90cc6)) (q (w 0x1a82180c1510d65 0x1ada181c69703d2 0x1abc09f83098452 0x7bc35e82b504b6) (w 0xc260f783088623 0x19ac2ce887f0035 0xa7a18bc1a109e2 0x76c35780c5075e))) (q (q (w 0x7a435882c1062e 0x1abc0638a9a83b7 0xbc415f81db01c2 0x7a43588abd029a) (w 0x10ec17e82f30592 0x27a0edc3110a3e 0x384357807904d2 0x76c1368227043e)) (q (w 0x10ec0a682fd0592 0x1ac4184851f157a 0x1ad20edc31103d2 0x1abc063826f02ca) (w 0xc240ed81a501c2 0x7bc0f484f10d62 0x10743cf41db8622 0x89e0f482b2843f)))) (q (q (q (w 0x1e413481330245 0x48c16489268247 0x37c5a0850b034a 0x9bc12d819f0e5e) (w 0x4ce36881ef018e 0xabc31080491271 0x9b45a0809900fa 0x4cc16f81a50532)) (q (w 0x13c436886610efe 0xfc2099c1ef03d2 0x16c31082df010e 0x116c2a282b504b6) (w 0x5c14983df0856 0xc0c09983990736 0x53c0ed84eb029a 0x6c0b781688267))) (q (q (w 0x2ba44898711049e 0x6845a08099033e 0x185c16081a504da 0x4cc073842f04ea) (w 0x1a62099c1ef03b6 0x8a439d416982a2 0x2d040cf81510c6a 0x39c13a8617034a)) (q (w 0x76e099830103de 0x76c0a881e90e59 0xb0c4a441338266 0x26403e863504a2) (w 0x2d0417580c7018a 0x59c135829904da 0x5440f786d50e7e 0x5a41808133029a))))))))) (q (q (q (q (q (q (q (q (w 0x28dc14a41db829e 0x1e45a08099004e 0x31c0cd81b7030a 0x76c0a886d50742) (w 0x7bc180814f02d2 0xa4c0fa4027829a 0x31c4f783990736 0x38c10e80d70116)) (q (w 0x7bc176829501ba 0x35c0638122830b 0x2c06e80e30132 0xc35b40dd830a) (w 0x9c06e86bb0247 0x1a7206ec133029a 0x6160a786a10006 0x61206ec13301ba))) (q (q (w 0x2d0435b41858266 0x6b44ad809f00fa 0x53406b8049009a 0x94406280c70006) (w 0x185c14c826d0132 0x3740f7816704d6 0xabc3944049830a 0xbb45a08099033e)) (q (w 0x5f2026c1a50dca 0xa3c1df881d1316 0x6941768b410132 0x1c04383f11302) (w 0x12435d86e5009a 0x4cc01380dd030a 0x2282003c14d03de 0x5c10c8389011e)))) (q (q (q (w 0x129c25f8ac513ce 0x3c24f402790b6 0x72c0ef86330916 0x12600384dd050e) (w 0x1244ba8563004d 0x8540ef801b029a 0x9e2178007082e 0x12c40e820f02d9)) (q (w 0x117422c8939010e 0x1a844c0801500fa 0x534217885b004e 0x105c10a814f0396) (w 0x5600381ed03d6 0x7a4159800f0e61 0x6c0e580150386 0xa7200ac00703be))) (q (q (w 0x9e071842f021e 0x86401382270385 0x9e00d81ef0182 0x64c26e849d0b81) (w 0x5401383f7001e 0x72c0ef814d03d6 0x18ca00ac417000e 0x9e0f78b410afa)) (q (w 0x9dc093802b05c5 0x105c10a8219057a 0x77c0a68015004e 0x5600580070396) (w 0x31c008807d0249 0x103c08083530122 0x9e217827501ce 0x12607e80c5024d))))) (q (q (q (q (w 0x1360a382890285 0x22c40268087004d 0x9e0e581010856 0x2041cd8acf07bd) (w 0x72c1498027002e 0x82c13b40278016 0x44c1ef80a50022 0x13422f8117022a)) (q (w 0x10c404680b10732 0x2c0ef814d004e 0x1c0e580150a8a 0x1a74007869a804f) (w 0x27c44f3846f009b 0xe2410f845c8103 0x53414989510102 0x22b4335859d0a8a))) (q (q (w 0x13bc333864f0cd2 0x77c00d80150d46 0x72c0a780270d42 0x131c4444081800e) (w 0x5341c4845d07fa 0x279c254804c811f 0x193c0408431011e 0x13bc33086670efe)) (q (w 0x151401386a10d46 0x77c00d81cb002a 0x1ce200ac14f000e 0x131c39d800f12aa) (w 0x72c39f81df0036 0x9e0038151002a 0x26f440a81b50fc9 0x1d0402d8077110a)))) (q (q (q (w 0x1cec007873902ca 0x1e643278027099a 0x198432f86670f6e 0x77c00d823309de) (w 0x1c0e580150e7e 0x3c35b401582a2 0x1aec27781650d6a 0x3e00381cb002a)) (q (w 0xafc11e89490539 0x4a40628219021a 0x9e10a81ef057a 0x1b1c2a0876b0125) (w 0x21fc079803f0572 0x1e64327823300da 0x199c2bd859d0f6e 0x13c433586610cbe))) (q (q (w 0x540a886bb001e 0x1c0ef81cb0036 0x77c4d6801a800f 0x1b741ed86bb0622) (w 0x56c35e8417000e 0x77c44080a6801f 0x1abc027804b00a6 0x4141ec84530622)) (q (w 0x2a1c15283ad0f7e 0xbfc09b81ef0852 0x1af410a841702b6 0x8640ef87e6802b) (w 0x3403f82bd004e 0xbfc09b800f002a 0x105c10a81ef02b6 0x1f5435d400d8d7a)))))) (q (q (q (q (q (w 0x1a2411b83110396 0x362006c007001a 0x283c00d82e5026e 0x1af400686b30d6e) (w 0x1112006c6bd027e 0x17641c981510166 0x13b4334862d0cd6 0x17403187ea801f)) (q (w 0x19843db83b91022 0x562768669115a 0x712007c403001d 0x1b4475873d0086) (w 0xc34155896f0036 0x287c18288cf0616 0x1c642c485910bb6 0xe4c26686d30bee))) (q (q (w 0x9e1ff840303d2 0x6340cb812b0939 0xc14467896308f6 0x12e29e84df09ba) (w 0x1c4c02584a7004d 0x541fe871d03d2 0x3c10a86ad04ea 0x199c2ce88ad0c9e)) (q (w 0x2824276866b0cd2 0x10ec1f088930806 0x3e38e81e90e26 0x187200ac9630a79) (w 0x10d453a40278616 0x13607382de8097 0x2e2027c14f02d1 0x56405840538012)))) (q (q (q (w 0x24616981788103 0x6a049c23b0035 0x5ec00d409f830e 0x2e624c801a8163) (w 0x6a060c4950035 0x8e400d40d98546 0x1c6038801a81bb 0x6a037c06f0035)) (q (w 0x77c00d40e38316 0x4360d4801a820b 0x6a087c1ab0035 0x6bc00d41138362) (w 0x45e0c4801a822b 0x6a093c18f0035 0x14400d412b835a 0x6e0ec801a80a3))) (q (q (w 0x662099c1bf0339 0x6fc1544137837e 0x51e0df849e827f 0x1ca0b2c1bf0935) (w 0x6fc1044073837e 0x5a615d847e82cf 0x14e35a80530d35 0x1ec04980710151)) (q (w 0x5b65b5855880f7 0xa6a0bcc0dd142d 0x2920bdc12b1622 0x4da022c0a9008a) (w 0xde4109802b8056 0x9403941378902 0x1ce16887ce804b 0x3ca0c2c24704c9))))) (q (q (q (q (w 0x2302020c03d0082 0xaec15041038206 0x62601087e2830f 0x223a0c5c2cf148d) (w 0x99a0c6c1150182 0x5d441f418f8f76 0x24c10d406180c2 0x11f20c9c11700fa)) (q (w 0x93a0cbc4bb022e 0x3c38a40b18162 0x3a4160400f89d6 0x2c2074c1050256) (w 0x12da058c1050442 0x5ac19f41998402 0xeec1dc801d074e 0x19ac2b381890fba))) (q (q (w 0x19a445686610f6e 0x25f43ff416b89e6 0x66e54080d68313 0x28603c80710141) (w 0x1d3a0cec3e70df1 0x22400b41a58c66 0x11602280a700fe 0x2261cd8399002d)) (q (w 0x29e0ad81570d11 0x64a0d4c3350771 0x11c26641938976 0xc141dd40479612) (w 0xe720d5c4a70906 0x2a41bf821b06d2 0xac41dd41ad80fa 0x24c05441af8d3e)))) (q (q (q (w 0x94a054c15500fa 0x2c5a0d8c4a7060a 0xca4089806f01ca 0x26240668a2e8227) (w 0x241458441b590fe 0x6fe3bf87b71082 0x71606b83e114e5 0xa2a0e5c2710b95)) (q (w 0x82c40e41d98432 0x77e0f9884283b7 0x21fc45981470aa9 0x13ac11a839500d6) (w 0x19a4456866b0b3a 0x1c4b6406b89de 0x19ac2ec80fb05aa 0x1bc03880d681f7))) (q (q (w 0x1c6477843680df 0x2b420a3c1611225 0x2d045554161866a 0x7ae00581fd05a2) (w 0x216c00b84350021 0x7b600584b90976 0x14e20f9c22310d9 0x7da100c4df05ce)) (q (w 0xbec1a141f78016 0x826210838b087e 0xb40de802b0029 0x5629e812d09ba) (w 0x238c0e08183120d 0x91408c402b8cd6 0x1f940f586b68233 0x170c32b85d10fee))))))) (q (q (q (q (q (q (w 0x4b40658838825b 0x4b60a881191626 0x7f43f241bd8006 0x54408c812d0c72) (w 0xffc0de86bb01ce 0x7b4350412d8806 0x1d343a384f903ee 0x17442e980270aea)) (q (w 0x10ec2a585c30cae 0x36435d80e702a2 0x100c1ff83fd025a 0x4b60018718804f) (w 0x1f9441e81bd8e3a 0x100c1ff81510232 0x1edc00f4027804e 0x27742e888ef0fee))) (q (q (w 0x17dc58986570ea6 0x46420183ff0b86 0x2064599401f82a2 0x9c20287548233) (w 0x7ae05c85028383 0x70420280030e9d 0x95414b4027804e 0x7060058b4103f6)) (q (w 0x10c369801f034d 0x8cc0a8809710d6 0x18cc39d401f804e 0x10e0ce840a804f) (w 0x5a04bc2e70325 0x7c01341938972 0x51c008419d8006 0x2c0aa83ad0866)))) (q (q (q (w 0x69e001873a828f 0x13ec1ac420f803e 0x21245538aeb1602 0x1f143df83d709c6) (w 0x116422d800301ce 0x1a4a109c42f07b6 0x22411982c700ce 0x116416982130076)) (q (w 0xc3a1842f07b6 0xff4091815714a2 0x83c00f819d0372 0xf5c4248aa68247) (w 0xc06c80e71602 0x1c62109c3db085e 0xc0ab821300ca 0x83c09180030d6e))) (q (q (w 0x7c1fe819d0372 0x6541058b768247 0x18442e0847b0d42 0xa641748025090a) (w 0x3e400a84df0452 0xb9c25d8a3304be 0x59c073863912ae 0x2c2338157085e)) (q (w 0xc407e80c8804b 0x1fc09b80150252 0x2341c340158972 0x260400a8017064a) (w 0xb1c30882c90d42 0x1d3423380250e3a 0x8cc217815710b6 0x5635d81770e8e))))) (q (q (q (q (w 0x48c1fe801f0e7e 0x269446f80d6804b 0x48c3a640318142 0x55c21780308143) (w 0x1bc05481fa8063 0x1fc09480fd01fe 0x22c0468869002e 0x55c08989810062)) (q (w 0x1a82018c00b10b6 0x1aec018c03100d2 0x1cfc1fe80250142 0x78a012c123003e) (w 0xcb414c8aef090a 0x13742708125010e 0x15408083f11226 0x1f4040839b075a))) (q (q (w 0x70403386a11302 0x55c073845d12ae 0x29443a382d3085e 0xb1c38e86bb0eaa) (w 0xff40b385450466 0x1d54169801f0e7e 0x172a033c123004a 0x137409281470182)) (q (w 0x404049807d022e 0x260400883ad00aa 0x1d1c03286a10e3a 0x55c22e812f16ae) (w 0x7c39f83fd085e 0x1514033875505a6 0x1aec0058123004a 0x37459e401f8246)))) (q (q (q (w 0x1561868654804b 0x5c43fb818b0fc9 0x1b44c485f30ae6 0x1e4c068818880cb) (w 0x271426c8a9680cf 0xedc45c80f70072 0x159c3db87c701e2 0x226431886270af6)) (q (w 0x1cfc0a8801f0726 0x1a619281928073 0x175c3188209088d 0x1d6407b85790af6) (w 0x1cfc00f815100da 0x73c02a40398072 0x2c0fd407f861a 0x2860058868811b))) (q (q (w 0xd3204cc00b0131 0x2c15340c98016 0x3e60058b4081bb 0x123a07fc00b12cd) (w 0x2c00841018016 0x2e005820c8023 0xe420b80310e99 0x22543aa40318d76)) (q (w 0xc600f80310247 0xc401c84170029 0x23200ac01f0246 0xc601280a110a6) (w 0x284049809f0359 0xc603c80250062 0x10d41ec82010201 0x7b40fb805f064a)))))) (q (q (q (q (q (w 0x15ec3db82d68073 0x111c18386310c4e 0x7c0a883930f8e 0x24e02580c880bf) (w 0x5402f8003004d 0x27e0f08742804f 0x9c00f88950371 0xbba00ac01500be)) (q (w 0x227c3a7401f81b2 0x10042048064804f 0x196067873480bf 0x3b429940a1802a) (w 0x2d5c39f86a114f6 0x15141fe889f07be 0x5416986bb0a3e 0x28605088950142))) (q (q (w 0x119c08a80c10915 0x2ae410385a68193 0x1fdc2af80910316 0xb4c079818f0ae6) (w 0x1ee03d808c8123 0xa6a076c68d1339 0xcac2ac41238256 0x15ec3bb86570756)) (q (w 0x111431886250bb2 0xe4c0a884230642 0x4de0678272824b 0x1cea0a3c0150142) (w 0x147c0508003004e 0x9cc0504027828e 0x8c38c4015802a 0x4040fe85468047)))) (q (q (q (w 0x91c48a80910196 0x2c6c2e28a67048a 0x4bc44a83a505a6 0x22a400040918a16) (w 0x19ec2d9805d00c6 0x142c1698a2d0662 0x150401784828003 0x1bc07e8129042e)) (q (w 0x40408b807d0152 0x142c04880010196 0x7c281844908a6 0x29c05c802301b2) (w 0x2d5c35b87430d3a 0xff41698003025e 0x51c01380a1112a 0x1c8c02f4001802a))) (q (q (w 0x2254204840100c2 0x51c11982d3002a 0x7e403840018002 0xb2c0fc40158b46) (w 0x219c0c1807304c6 0x159c47185d90486 0x7e00084f10cd6 0x15ec02e80410679)) (q (w 0x8e33488ad0cd6 0x195c05985e10145 0xe4c44981250f46 0x19a4456866b0bb2) (w 0x9e0a8800109e2 0xff439c802501fd 0x35c0b6869f00f2 0x44c0aa80ab015e))))) (q (q (q (q (w 0x1a6402c8063000a 0x13e401180f701e2 0x19843db866b0af6 0x40a084ed0d66) (w 0x24441d381a8805f 0x1edc017838d0b86 0x16c00084ed0cc2 0xbc2518740805f)) (q (w 0x1764275854b0cae 0x7c00084ed0cd6 0x39c01c402f804e 0xe404d87388073) (w 0x13b433087b70282 0x7543a040418002 0xbc180804f0082 0x1c54275873b0a96))) (q (q (w 0x401384ed003e 0x9e07389f2803f 0xbe00088b7003d 0xaa020c9ad0001) (w 0xe438a8793019a 0x263457081750e72 0x10418082330a96 0x13ac39d806b0d32)) (q (w 0x13cc335859d11c6 0x1d040a0801f00da 0x41898001005e 0xae3bd8066803f) (w 0xbe0cc872104cd 0xaa01cc38d02c1 0x19ac2bd88e30bb2 0x10a015c00109da)))) (q (q (q (w 0x16042c384650bc6 0xee434f835f0302 0x91c0c283a916d6 0x197c02a8023000a) (w 0x19843db866b0ace 0x42768669115a 0x1740318038800b 0x270407b81ff000a)) (q (w 0x19ac2b3857b0bb2 0x427686610f6e 0x7c21d802b8056 0x41c16880148073) (w 0x15ec471877502d6 0x13b433585670786 0x1b1c3b540158002 0x1b8c1dc83bb05e6))) (q (q (w 0x221408c40418002 0x233c23380c108fe 0x1c640208305060e 0x1edc33585670876) (w 0x193c32f87990cc2 0x5400084ed0cce 0x634034810a8087 0x19ac2b384670182)) (q (w 0x2a2027c6610f6e 0x13c34d80110112 0x284a008c42f10b6 0xeb428b8821024e) (w 0x11fc19283490852 0x3040c6804f0a9e 0xc2c00886b508ce 0x18cc00084ed060a)))))))) (q (q (q (q (q (q (w 0x2dc07980590082 0x10ec011802f000a 0x1edc33585670af6 0x193c32f87990cc2) (w 0x53c00084ed0cce 0x1ba002c043002a 0x44027869b00a6 0x32435a401190b6)) (q (w 0x46319814f0022 0x14008830b035d 0x13b433087b70086 0x32438f40058002) (w 0x1d3c020801512ca 0x19843db843b000a 0x199c327865f0f32 0x7c01c800109da))) (q (q (w 0x119c060810a800b 0x1040b1830b028a 0x1cc439b84170056 0x159c00f843b000a) (w 0x1e6433087b70cd6 0x13b4333864f0cbe 0x6d43a240058002 0x15ec4c483c3007e)) (q (w 0x5d40b8887f0ace 0x19ac119859d131a 0x16002800109da 0x14000c3130001) (w 0x1cea000c001019e 0x3e44e84005834a 0x102420082dc8023 0xa5c08682f0802b)))) (q (q (q (w 0x95c1d789f90206 0x8e01b80b6803f 0x234015c00103bd 0x402882ee805f) (w 0x402881ea8073 0x774005813a807f 0x409581050036 0x6e0d588888017)) (q (w 0x31c00b84350389 0x2c5453f82790972 0x413a885b042a 0x17642d784068083) (w 0x3c021c4f10cd6 0xae2027c43b001f 0xc406b405b858a 0x1764c280be8063))) (q (q (w 0x10143aa80410d75 0x1cd421d854b07fa 0x26cc075405f9566 0x1de42ba862d12fa) (w 0x173c2e985d7006e 0x4fc17c897903b2 0x13c38e81510466 0x6c423e40618002)) (q (w 0x13c35d406388fe 0x19cc03c809280cf 0x8ac046808b004a 0x66416c82f9055a) (w 0x25c0aa85c905ee 0x3c4350805911de 0x10ec1f080830322 0x1cd413a87550726))))) (q (q (q (q (w 0x17640a88afb019e 0x18ac32786310af6 0x19c02f80011132 0x402782bb0e3a) (w 0x1d5410a806080b3 0x36c000804f00b2 0x2b52027c04f0e3a 0x403181cd0b72)) (q (w 0x72c0e840598b96 0x15ec3e0805a80bf 0x16e2928a690cee 0x15d4316839100b9) (w 0x1760a885d30bae 0x14405c800100bd 0x48202fc0010576 0x1de42ba862d12fa))) (q (q (w 0x25e42e785d30bae 0x186119815105f2 0x10ec031c2150a91 0x18402f803f0002) (w 0x4b40274061809e 0x4031404f80c2 0x18e000817c80c3 0x6da033c001033d)) (q (w 0x40e640698002 0x1ce00081d080e3 0x7ba03ec00102fd 0x410a40838002) (w 0x236000824c8117 0x262048c00104b5 0x412e40938002 0x2660008274812f)))) (q (q (q (w 0xa0204dc0010b8d 0x408e40a18002 0x29e00082908147 0x9aa054c00101b9) (w 0x415a40ab8002 0xd60008034815f 0xaf2059c0010179 0x406240b78002)) (q (w 0x2fe0008218817b 0xada062c00105fd 0x400940c78002 0x32600081688027) (w 0xaea028c00100a1 0x400640d98002 0x37600080e2801b 0x1a024c0010091))) (q (q (w 0x408240078002 0x3ae00081e681c7 0x2c2078c001030d 0x407440b18002) (w 0x600081d881d3 0x1dfc3cc80150035 0x13c4330865f0f6e 0x1dfc1014015809e)) (q (w 0x1a1c34185d901ea 0x1004204850b05ba 0xb427280c88037 0x22c06c80b700e2) (w 0x2de1ed803880e3 0x18c05f84e714ed 0x81404d406380e6 0x172c01840f792fe)))))) (q (q (q (q (w 0x119c060811300de 0x1a6439d809902aa 0x364027865d0d66 0x1cfc045805e8063) (w 0x2018c04f0062 0x1edc020808b0046 0x1f54330816f0602 0x152c09f84ed12fe)) (q (w 0x1b439d80030e7e 0x13c3a080310466 0x54060873a8047 0x8c02780d9077a) (w 0x14403085028063 0xc439f805f0172 0x5bc0df4031809e 0x1e6411982dd12fe))) (q (q (w 0xef432f873b08ce 0x1edc3bf81f100da 0x13c01884f10cc2 0x69c39f40238046) (w 0x8e02780230063 0x1cb4018c1e90061 0x2ac2011c04f0046 0x22143b0404180a2)) (q (w 0xef4027800503e2 0x1e64330877f0f6e 0x9fa030c4f50cbe 0xb34084857f015a) (w 0x2b63f283430492 0x8c05b80610e99 0xe341f187a880c3 0x68419b80170a5e)))) (q (w 0x1224245831f064a 0x19a4456865f077a 0xdbc182804f09da 0x30406480d908fa) (w 0xbc06108ce 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,125906699354246),(1,2040039),(2,15436054624),(3,1499169),(5,8560140531147125874728),(6,12282216572),(7,123157517115489),(8,7932924208294994952351),(9,8560320682280388690068),(10,70126146966179551632105558),(11,8449577159742538047528),(12,138555177050236),(13,37782474056701361980252192),(15,532369834232635773340785729576),(17,15369765046),(18,52896408282395678191190056),(19,74961665957369358776197279),(21,124259512541371),(22,1613965),(23,1017933926738804908),(24,15033172055),(25,107603732989098573951705156),(26,882795696314450053),(28,136904567357480),(29,136904298946775),(31,140754200338472),(32,1139547610023649320),(33,8120967223),(34,65894131807253458274287751),(35,940945663576642534260844396588),(36,990895282853240979),(37,972895730904850567),(38,824246153117728854),(39,15369420897),(40,16711622696),(41,125354191388688),(42,22012362757),(43,1026908135946821732),(44,4706086072896425765178993799520294),(45,4612235508163488964649),(46,21542740023),(47,136904567128104),(48,1035953822806491176),(49,69823657405490848207241375),(50,136353804157048),(51,12349448325),(52,103366442500244),(53,127001713516561),(55,80274080735272),(56,76473118411323516996714536),(57,103366442385556),(58,1026944425064693846),(59,229254953050189),(61,62871005592470442862485544),(62,1315075283132653572),(63,6174670853),(64,9445746396615620681873),(65,1499315),(66,1711436584655994924),(68,123709689569425),(69,2072765),(70,140754468946140),(71,114857398609787481225830433),(72,139100570443909),(73,1548462),(74,1878069770868703276),(75,136901479923860),(76,14429708435),(77,68173815037996),(78,1603336998251184132),(79,126459139039324),(80,69521167664638362840604808),(81,103366442500229),(83,125906430869637),(84,9335183005970855198870),(85,101167351906452),(86,126041954239150227930406956),(87,16980050067),(88,139100503253032),(89,8560320698772660527252),(90,8412728729034420265060),(91,1121522216397889576),(92,136904835899432),(93,1139547610493493464),(94,1220755),(95,1220742),(96,128108608659496),(97,2029371555881054167044),(98,990895282853126277),(99,563009880697643012),(100,1044961022799544360),(103,1015895),(105,14021002745424701399048),(107,9798992004),(108,15369281576),(109,8389402679),(110,11074052136),(111,16913186940),(113,12416639016),(116,118209782013992),(117,125906699345960),(118,4612140914978792554518),(120,1031425482019733544),(122,15975443348025415901216),(123,37481164794870808455749640),(124,105015642783903),(125,1697957673221595177),(135,127005338427432),(137,8523364123394603802664),(138,127005875298344),(143,968374535333134468),(145,7010591510956447162408),(152,8389435489),(153,1026915284114505769),(154,27448549437),(155,16711860348),(156,67102098400679855119319182),(158,15436791929),(159,136351858475049),(164,119860593524856),(165,549700390098369373137462763655),(169,732891031807050154769559732230),(174,68726724976688),(175,1139536065151549495),(178,128108541542441),(188,62870599701049876713406504),(189,614075690251206363318582181928),(203,9335097462319832473640),(205,9261265442881156563076),(211,16711942240),(217,66525151658025),(220,138555176222816),(221,732878034710687579945486663684),(222,12214796342),(225,139104865665144),(227,812178134805274562446038999048),(233,208928685137980),(235,9150242665829321605160),(237,7674624748119156465806),(240,8389435484),(244,991319),(248,208930027315277),(249,549703110365962472537952796814),(250,544756791260619565993913647237),(257,1711543788650840109),(264,8412431449675894128740),(274,208915598630972),(287,6003902758218343486327861125914642),(293,1031444175261311109),(300,11438242363835108630550),(304,117659958976566),(313,16711860310),(322,115465993135334473008111664),(326,24696946705),(329,15101305038),(345,125358687567913),(348,22817767430),(365,25636347995),(366,14093875475050117382220),(368,1135043460976115804),(385,136353804320784),(391,59380406550569),(396,15302492357),(397,13691822212),(412,9445746397711977652305),(417,27381153868),(442,2621457),(447,7637744768020833730696),(455,563017030409273421),(484,4612235513110284541984),(564,1126026365982359730),(570,1603336999258103813),(594,22817767429),(602,208915598770235),(610,138554371571884),(621,229256563826765),(659,37783433323425291303231529),(675,68725718335532),(683,26105823276),(693,15237560077027937501210),(698,3449113),(701,3547417),(715,3449129),(718,3547433),(724,558499136593936460),(731,247724370536218646),(741,1044961022799282325),(748,3547457),(751,3285319),(807,3481969),(812,66524480405536),(814,991249),(825,67707446749699107198189704),(832,9445746397714998403232),(842,68725785681975),(847,22817841234),(867,13577362137386958168112),(871,14021128846212858519629),(875,153934379532293),(877,512564606734553706001419346056),(880,8120664096),(944,25636610142),(950,21475631121),(951,3416421),(956,3383607),(959,3416445),(967,68726255222832),(972,3383679),(975,8389599326),(976,2629753),(978,180241),(982,3137889),(987,3416405),(996,68727597736033),(998,9150409306713055330424),(1005,21475172384),(1010,49483123998764),(1013,45634832875524),(1017,18790817824),(1046,21475860525),(1049,68727597793340),(1061,3449161),(1069,139102919516319),(1074,186925366157403),(1087,162730942472230),(1090,1531276656240148556),(1093,22817824836),(1101,563017030878855200),(1102,27985150020),(1107,208915598884909),(1110,3514697),(1127,125356539945014),(1131,1333157302144147492),(1136,9150553435095270719608),(1137,3547447),(1147,68726255444028),(1152,26391030824977),(1157,1333121018059104264),(1160,8120434696),(1164,66525822763076),(1178,15436791891),(1182,22012264465),(1199,1878069772278186061),(1202,138553766936645),(1214,20804198419),(1219,8389402711),(1222,162730942472228),(1223,162738794266665),(1232,68727597793372),(1233,208915598712924),(1241,153934379614213),(1244,1603336998922854436),(1246,25636356155),(1248,8120434710),(1251,66524480348192),(1252,1333121018260430853),(1253,544961945942671368),(1259,12102532333115552104454),(1260,175930249535520),(1263,3221561376),(1266,1139547059999326328),(1267,202317387923497),(1276,968375087236694163),(1287,794665),(1295,1477359903944867908),(1303,17531453724441157293981700),(1326,180165426779570180),(1336,8302034751047790231645),(1339,8523395679382683246727),(1350,138554371571901),(1388,21475328041),(1394,1711436585126060123),(1402,180326685524009),(1403,109409527963689),(1413,563002186062725181),(1417,49483123998769),(1419,59847953106111429574983815),(1432,7231862348606625349765),(1446,139102583701558),(1450,47832446976019)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2695900 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0xc94087802f0291 0x1d540cb84890916 0x11f41b780b7002e 0x304064802301b2) (w 0xb7200bc06108ce 0x238c20484010d0e 0x9040d0827d00b2 0x131454680b30916)) (q (w 0x3241b780170a3e 0x119c06085cb08fa 0xef402780d900c2 0x160278004802f) (w 0x1a2017c1b90ea9 0x50c09c80a50222 0x29dc04380e509ce 0x10bc42d80010112))) (q (q (w 0x26f436382b88003 0x1b443f80f70346 0x1edc3cc864f15b2 0x197c33385d90b3a) (w 0x13c27a866b0cc2 0x1a8202cc0170466 0x55c000816f1202 0x10bc09f808b00c6)) (q (w 0xc00b82330d76 0x13c02c802f0046 0x3340794005800a 0x1dfc0f8888480b3) (w 0x17944eb40618f6e 0x6ec09a80210346 0x2b6441681c910fe 0x1842e885950bd2)))) (q (q (q (w 0x1de43cc897d0ec2 0x1292010c06d0466 0x16443f8a2f0a8e 0x15c42c985ff105a) (w 0x1b411980210b9e 0x2b41f687608043 0x17443bc87990ad6 0x57456c84af0b9e)) (q (w 0x840f28249059a 0x1428583bd009e 0x71a002c0170466 0xb7457284c70992) (w 0x1e64335859d0f3e 0x19a445680d30cbe 0x13cc330877f0a16 0x861398734802f))) (q (q (w 0x37a02cc0d516a9 0x55c2e5801500e2 0x1ac409e84670182 0x7a406c80050046) (w 0xc0c1cc8292802b 0x55c20e845f08b6 0xf7c34a85450f4a 0x1aec0e180df01aa)) (q (w 0x8c00a80618e6a 0x46c0094015800a 0x1a740498179005a 0x35406c87a50d6e) (w 0xe422a845304e6 0x2e4028805f007e 0x1401180150006 0x229c11280ac8027))))) (q (q (q (q (w 0x17443bc877f12be 0x562858ad90b9e 0x5c15c828501ed 0x193c0d1846715b2) (w 0x4f42ec87b70f32 0x198432f86671396 0x1cd427a82330cd6 0x4c0368005009e)) (q (w 0xe40f480608073 0x4dc011c0050046 0xe3403f4039800a 0xb3416a8a2f0812) (w 0x5402c85b71616 0x24d406a82330d2a 0x8c00182730072 0x112002c0050026))) (q (q (w 0x31406b80e50296 0x216c04584170112 0x564217809900de 0xe24015807a8027) (w 0xc7c19283370496 0xa40ac80250912 0xb4146831b0d26 0x324253836f060a)) (q (w 0x1c6423380c108fa 0x193c33488ad01b2 0x1c7435684f30cce 0x140278715016e) (w 0x4fc0458000802b 0x1ac34986ad02b2 0x1c64001871d002a 0x602780050e2a)))) (q (q (q (w 0x119c00080170e3d 0x1c7400a83bd00da 0x1402787190006 0x413081bc8003) (w 0xb243704001800a 0x16000800701d6 0x20c05380bd01ad 0x2c00080e301e2)) (q (w 0x2fc176817a8017 0x20c35d80a70126 0x407580e301e2 0x2e40054005800a) (w 0x407580d9000a 0x400389de800b 0x60028233000a 0xb72002c2f3047d))) (q (q (w 0x2e3db886509b6 0x187c03b85df143d 0xcc2a084270b52 0xc2c3b783fd05b6) (w 0x1d0404580158776 0x3c39c830b0016 0x19a43db8799115a 0x427886610cbe)) (q (w 0x11143d689bc801f 0x234062819a802f 0x1e406b40238116 0x8c4f2804b06fe) (w 0x75c0aa8017083a 0x8ac11786a10136 0x26417c82f70eda 0x152c3aa86bb00ba)))))) (q (q (q (q (q (w 0x1d1c1f081310726 0x439f81510e3a 0x3e007873f141e 0x35c00bc06701f1) (w 0x20c0738099052e 0x1ad2011c0e901c6 0x8c000800d0f92 0x35a006c00f141e)) (q (w 0x1aca012c0af0122 0x235c00840298046 0x20c0fe822d02e6 0x1c04d89c68023) (w 0x26f435980110f3e 0x197c3cc859d0e72 0x4600084f10cd6 0x439c8af7004d))) (q (q (w 0xa4008841d0d66 0x1aea006c00f001a 0x3439f8a0f0046 0x1f2406f400d801e) (w 0x1cd4021872c801f 0x1340914011801a 0x2c4048802501f2 0x1c4c507800f01c6)) (q (w 0x1cbc39686b10022 0x36000800d0e6a 0x2fc06b80dd00e5 0xc544458474801f) (w 0x9601186b48023 0x25c05580dd023d 0x9e02880e9017e 0x1c6400180db0e9d)))) (q (q (q (w 0x341398003004e 0xa600680030e76 0xdf436d81f3162d 0x21c050867306f6) (w 0x1a74115806f02aa 0x1adc1ba82f901ca 0xc38c815100ba 0x22c057800f004e)) (q (w 0x34014827300a2 0x1cec507800d034e 0x33c006c00d0006 0x32013c00d130e) (w 0xbe2006c0270062 0x11a2013c14f0462 0x3844fc80a9022a 0x2c405180d7075e))) (q (q (w 0x404180e301d2 0x1c7c01186bc8053 0xa604580288057 0x6c07a86090775) (w 0x142c006843b0792 0x443f5869e8037 0xb7434187b70ede 0x3421d84010812)) (q (w 0x1654002805a8023 0x334008889d0a4e 0xc2c00d850b01a2 0x1dfc1018258800b) (w 0x1a0c2ec88e30af6 0x242c06140118d0e 0x1654141827f0dae 0x4400585b90ae6))))) (q (q (q (q (w 0x142c006843b000a 0x7c06b400580da 0x3a405f80e311c2 0x461de80648017) (w 0x64000815f1699 0x7e000815e8037 0x1ad2016c0010e85 0x1d2432e869b0026)) (q (w 0xc62018c001001a 0x35c06e8b310d02 0x1d3c0378113017e 0x56c35e842f0132) (w 0xdd400685450d46 0xb2400a40338002 0x19a445686610f6e 0x3421d865f0f32))) (q (q (w 0x297414140158616 0x246419f803d01de 0x25f433488ad00aa 0xc2c277866b11c6) (w 0x5437082f50996 0x13bc33585d90066 0x4c35640318062 0x1c7c467893d0d26)) (q (w 0x13bc33488ad0062 0x54a018c001001a 0x259443f81b30346 0x19ac471859d12fa) (w 0xc4119874909de 0x263c03140338002 0x2b6435a80750592 0x13d433585d90b3a)))) (q (q (q (w 0x4119800d005a 0x4cc04381da8073 0x216c03180d70112 0x2b6201ec049018a) (w 0x13bc33585d9002a 0xc409f80330072 0x1a7c01b809c802b 0x2b641648073017e)) (q (w 0x5bc0008717027e 0x1edc3b789c9131a 0x19ac33085d90b3a 0x8cc00a871709de) (w 0x1aea00ac0010062 0xdd4009c6a10026 0x54006843b005e 0xc2c49e80128063))) (q (q (w 0x1d1c01885d31096 0x54006843b005e 0x105c01e40138002 0x1a84164814d085e) (w 0x9c56c82f90d76 0x43a68233001a 0x68c0a98af4804f 0x212c2cb897d10fe)) (q (w 0x9c2e785d30ef2 0xbc0098233027e 0x10ec00a87470e3a 0xd2009c001001a) (w 0x1bc182821101ba 0x14c50f811300ae 0x131c17086b50d36 0x109c57282db0952))))))) (q (q (q (q (q (w 0x74c09a85e50c46 0x17643bf8799115a 0x19ac330865f0cd2 0x10ec3cf84ef0cba) (w 0x4009851f001a 0x22405a845c802b 0x12a41f186b50d36 0x23c31189e7084e)) (q (w 0x2b6417c8135029a 0x10742ec877f0c9e 0x197433586610cce 0x5411984f30f3e) (w 0x147c2a2800d0876 0x7d200ac0010026 0x117405f80d70736 0x10bc08980990102))) (q (q (w 0x7843a683fd0d76 0x15141ba86a102b6 0x400687470a3e 0x268c25a8546804f) (w 0x142c2e8877f114e 0x1401340318952 0x543a3871d0062 0xaa002c0010026)) (q (w 0x1c3ed827b0052 0x563d08013800a 0x174c2ba87f30051 0x10ec00a802f0026) (w 0x4e0028007001a 0x229c04280010049 0x19842ec877f13b2 0x1400384ef0cd6)))) (q (q (q (w 0x263200ac0130a16 0x15ec02389b3018e 0x1dfc3db866b0b3a 0x13cc33086670c9e) (w 0x13cc32c80fb059a 0x1400380150466 0x2400740158026 0x226c16480230016)) (q (w 0x142c00380e301d2 0x2600087470952 0xc3c0f081570671 0x12a400486bb085e) (w 0x147c2a280150e8e 0x400680050026 0x1040b280ba800b 0x341ed80030032))) (q (q (w 0x22453840098002 0x1a7404f842f02ae 0xc01883750d6e 0x2400683db0076) (w 0xc0168001000a 0x7c39b4005800a 0x2442004c005001a 0x133403e801d05e6)) (q (w 0x155c36789b90b02 0x1f943b7877f0c9e 0x198433382cd05aa 0x2684277883307ca) (w 0x2425487350f3e 0x9cc00080050e5e 0x7c0064009800a 0x20b416680948017))))) (q (q (q (w 0x176456c800b0e6e 0x84277866b0cc2 0x1439787130012 0x32c4e040098002) (w 0x1cd439881150532 0x1c041800504e6 0x14159800901c6 0x2606780058002)) (q (w 0x1c72005c1e90009 0x141de800d00c2 0x6c006400f8016 0x1d0a006c005077a) (w 0x1a52009c0010006 0x2c4a00ac0051616 0x543c780ed0492 0x24d434a838f084a))) (q (q (w 0x141de80d50026 0xc38c850b0006 0x12006c00f001a 0x1f32007c00b0022) (w 0xa6414a86bb002e 0x20c071874d022a 0xbe2008c00b001a 0x2c00787470062)) (q (w 0x44119800d000e 0x4d447b40078002 0x27c1c784010686 0x2428580030e86) (w 0x40028007074a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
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
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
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
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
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
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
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
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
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
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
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
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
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
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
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
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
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
  have u53 := (R u55 (R u37 (R u21 Z2716 21) 37) 55)
  have u119 := (R u55 Z2806 55)
  have u51 := (R u63 (R u56 (R u55 Z2811 55) 56) 63)
  have u39 := (R u63 (R u56 (R u55 Z2814 55) 56) 63)
  have u23 := (R u63 (R u56 (R u55 Z2815 55) 56) 63)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2695900 := ⟨⟨⟨⟨⟨(R u1 Z10 1),(R u21 Z1078 21),(R u42 Z2335 42),Z3708⟩,⟨Z289,(R (R Z1365 u28 28) u59 59),(R Z2592 u122 122),Z3881⟩,⟨(R u78 Z648 78),(R u101 (R u65 Z1703 65) 101),(R (R Z3099 u122 122) u123 123),Z4037⟩,⟨Z906,(R u101 Z1995 101),Z3488,Z906⟩⟩,⟨⟨(R u1 Z45 1),(R u85 Z1158 85),(R u63 Z2385 63),Z3756⟩,⟨Z401,Z1424,(R u101 (R u85 Z2736 85) 101),Z3915⟩,⟨(R u78 Z717 78),(R u36 Z1774 36),(R (R Z3179 u58 58) u64 64),Z4084⟩,⟨Z936,(R (R Z2062 u100 100) u120 120),Z3519,Z936⟩⟩,⟨⟨(R u1 Z103 1),Z1235,(R (R Z2456 u44 44) u64 64),Z3782⟩,⟨(R u65 Z450 65),(R u85 Z1488 85),(R Z2801 u120 120),Z3982⟩,⟨Z771,(R u37 Z1875 37),(R (R u63 (R (R Z3234 u31 31) u59 59) 63) u64 64),Z4139⟩,⟨Z990,(R (R Z2191 u44 44) u59 59),Z3579,Z990⟩⟩,⟨⟨(R u12 Z155 12),(R (R Z1310 u28 28) u58 58),Z2487,Z3859⟩,⟨Z554,(R u78 Z1543 78),(R u121 Z2941 121),Z4008⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1911 37),Z3333,(R u21 (R u1 Z842 1) 21)⟩,⟨Z1041,(R (R (R Z2275 u76 76) u100 100) u106 106),Z3647,Z1041⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u21 Z1085 21),(R u42 Z2346 42),Z3715⟩,⟨Z333,Z1373,(R (R Z2641 u119 119) u123 123),(R Z3897 u15 15)⟩,⟨Z657,(R u36 Z1724 36),Z3105,(R Z4043 u51 51)⟩,⟨Z922,Z2011,Z3496,Z922⟩⟩,⟨⟨(R u65 Z65 65),(R Z1180 u119 119),Z2409,Z3760⟩,⟨Z405,(R (R Z1445 u76 76) u96 96),(R u56 Z2764 56),(R Z3963 u15 15)⟩,⟨(R u78 Z721 78),Z1811,(R (R Z3184 u58 58) u64 64),Z4098⟩,⟨Z967,(R u57 (R u42 Z2074 42) 57),Z3560,Z967⟩⟩,⟨⟨(R u65 Z117 65),(R u57 Z1248 57),Z2467,Z3823⟩,⟨(R (R Z509 u76 76) u106 106),Z1500,(R u56 (R u55 Z2863 55) 56),Z3986⟩,⟨Z775,(R u101 Z1891 101),(R (R (R Z3314 u96 96) u120 120) u127 127),Z4146⟩,⟨(R (R Z1015 u28 28) u52 52),Z2198,Z3601,(R (R Z1015 u28 28) u52 52)⟩⟩,⟨⟨(R u36 (R u12 Z159 12) 36),Z1316,Z2537,Z3863⟩,⟨Z558,(R Z1548 u96 96),(R (R (R u121 Z2945 121) u122 122) u123 123),Z4014⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1934 101),Z3341,(R u85 (R u65 Z868 65) 85)⟩,⟨(R (R (R u21 (R Z1059 u5 5) 21) u23 23) u53 53),(R u37 Z2284 37),Z3653,(R (R (R u21 (R Z1059 u5 5) 21) u23 23) u53 53)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u85 Z1107 85),(R u78 Z2365 78),Z3722⟩,⟨(R Z349 u69 69),Z1381,(R (R Z2646 u119 119) u123 123),Z3901⟩,⟨(R u78 Z702 78),(R u42 Z1729 42),(R u63 (R u57 Z3117 57) 63),Z4052⟩,⟨Z926,(R u56 Z2025 56),Z3506,Z926⟩⟩,⟨⟨(R u65 Z70 65),(R u32 Z1199 32),Z2417,Z3764⟩,⟨(R Z429 u10 10),(R u21 Z1456 21),(R u56 Z2768 56),(R Z3971 u15 15)⟩,⟨Z759,(R u36 Z1822 36),Z3192,(R Z4126 u51 51)⟩,⟨Z972,(R u121 Z2109 121),Z3568,Z972⟩⟩,⟨⟨(R u65 Z128 65),(R u121 Z1268 121),Z2475,Z3830⟩,⟨(R u12 Z520 12),(R u32 Z1511 32),(R u57 Z2924 57),Z3998⟩,⟨(R u32 (R u12 Z796 12) 32),(R u101 Z1896 101),Z3319,Z4157⟩,⟨Z1023,(R Z2217 u123 123),Z3615,Z1023⟩⟩,⟨⟨Z179,(R Z1336 u122 122),(R (R Z2562 u52 52) u58 58),Z3873⟩,⟨(R (R (R u12 (R Z588 u10 10) 12) u28 28) u44 44),(R (R Z1603 u96 96) u127 127),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z4024⟩,⟨Z894,(R u101 Z1938 101),Z3432,Z894⟩,⟨(R u85 Z1065 85),(R u101 Z2310 101),Z3660,(R u85 Z1065 85)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u85 Z1112 85),(R u78 Z2375 78),Z3747⟩,⟨Z391,(R Z1391 u123 123),Z2688,Z3909⟩,⟨(R u78 Z709 78),(R (R Z1759 u100 100) u106 106),(R u121 Z3138 121),(R Z4058 u51 51)⟩,⟨Z930,Z2046,Z3512,Z930⟩⟩,⟨⟨(R u1 Z90 1),Z1214,(R Z2432 u127 127),Z3774⟩,⟨(R u65 Z441 65),(R u85 Z1481 85),Z2796,(R Z3976 u15 15)⟩,⟨Z766,(R (R u36 Z1840 36) u44 44),(R Z3206 u122 122),Z4133⟩,⟨Z982,(R (R (R u42 (R Z2141 u10 10) 42) u44 44) u58 58),Z3574,Z982⟩⟩,⟨⟨Z141,(R u121 Z1280 121),Z2483,Z3835⟩,⟨Z532,(R Z1525 u14 14),(R u57 Z2928 57),Z4002⟩,⟨Z812,(R u37 Z1906 37),Z3325,Z812⟩,⟨Z1037,(R Z2222 u123 123),Z3619,Z1037⟩⟩,⟨⟨(R u78 Z284 78),(R Z1340 u122 122),Z2580,Z3877⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R (R u32 (R (R Z1631 u28 28) u31 31) 32) u64 64),Z3095,Z4029⟩,⟨Z899,Z1957,Z3437,Z899⟩,⟨(R u85 Z1073 85),(R u101 Z2322 101),Z3666,(R u85 Z1073 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u21 Z1080 21),(R u42 Z2340 42),Z3710⟩,⟨(R u78 Z290 78),(R (R (R Z1366 u28 28) u31 31) u59 59),(R Z2593 u122 122),Z3882⟩,⟨(R u78 Z650 78),(R u101 (R u65 Z1704 65) 101),(R (R Z3100 u122 122) u123 123),Z4040⟩,⟨Z908,(R u101 Z1997 101),Z3489,Z908⟩⟩,⟨⟨(R u65 Z62 65),(R u85 Z1166 85),(R u63 Z2388 63),Z3757⟩,⟨Z402,Z1429,(R u101 (R u85 Z2745 85) 101),Z3916⟩,⟨(R u78 Z718 78),(R (R (R Z1791 u33 33) u39 39) u51 51),(R (R Z3180 u58 58) u64 64),Z4086⟩,⟨Z944,Z2064,Z3521,Z944⟩⟩,⟨⟨(R u1 Z104 1),(R u57 Z1239 57),(R (R Z2458 u44 44) u64 64),Z3783⟩,⟨Z455,(R u85 Z1490 85),(R Z2802 u120 120),Z3983⟩,⟨Z772,(R (R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39) u53 53),Z3302,(R Z4141 u51 51)⟩,⟨(R (R Z1011 u28 28) u52 52),(R (R Z2193 u44 44) u59 59),Z3589,(R (R Z1011 u28 28) u52 52)⟩⟩,⟨⟨(R u36 (R u12 Z156 12) 36),(R (R (R Z1311 u10 10) u28 28) u58 58),Z2488,Z3860⟩,⟨Z555,Z1544,(R u121 Z2942 121),Z4011⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 Z1913 37),Z3335,(R u21 (R u1 Z847 1) 21)⟩,⟨(R u21 Z1045 21),Z2276,Z3649,(R u21 Z1045 21)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u85 Z1103 85),(R Z2353 u14 14),Z3716⟩,⟨Z334,Z1375,(R (R Z2642 u119 119) u123 123),Z3898⟩,⟨Z660,(R u42 (R u36 Z1726 36) 42),(R u63 (R u57 Z3106 57) 63),Z4045⟩,⟨Z923,(R u36 Z2022 36),Z3500,Z923⟩⟩,⟨⟨(R u65 Z67 65),Z1182,Z2412,Z3761⟩,⟨Z406,(R (R Z1446 u76 76) u96 96),(R u56 Z2765 56),(R Z3964 u15 15)⟩,⟨(R u78 Z722 78),(R Z1813 u100 100),Z3186,Z4100⟩,⟨Z969,(R u57 Z2080 57),Z3563,Z969⟩⟩,⟨⟨(R u65 Z118 65),(R u57 Z1251 57),Z2472,Z3827⟩,⟨Z512,(R u32 Z1501 32),(R u56 (R u55 Z2869 55) 56),Z3990⟩,⟨Z776,(R u101 Z1892 101),(R (R (R Z3315 u96 96) u120 120) u127 127),(R Z4149 u51 51)⟩,⟨Z1017,Z2201,Z3603,Z1017⟩⟩,⟨⟨(R u36 Z160 36),Z1325,Z2541,Z3864⟩,⟨(R Z560 u76 76),Z1591,Z3052,Z4017⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1935 101),Z3410,(R u85 (R u65 Z873 65) 85)⟩,⟨(R u85 Z1060 85),(R u37 Z2287 37),Z3654,(R u85 Z1060 85)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u85 Z1108 85),Z2369,Z3724⟩,⟨(R Z352 u69 69),Z1384,Z2675,Z3902⟩,⟨(R u78 Z704 78),(R u42 Z1730 42),(R u63 (R u57 Z3118 57) 63),Z4055⟩,⟨Z927,(R u56 (R u36 Z2028 36) 56),Z3508,Z927⟩⟩,⟨⟨(R u65 Z71 65),(R u56 (R u32 Z1200 32) 56),Z2421,Z3765⟩,⟨(R u65 Z434 65),(R Z1470 u31 31),Z2770,(R Z3972 u15 15)⟩,⟨Z761,(R u36 Z1825 36),Z3198,Z4128⟩,⟨Z979,(R Z2112 u106 106),Z3569,Z979⟩⟩,⟨⟨(R u65 Z129 65),(R u121 Z1271 121),Z2478,Z3831⟩,⟨(R u12 Z521 12),(R u32 Z1513 32),(R u57 Z2925 57),Z3999⟩,⟨(R u32 Z797 32),(R u101 Z1898 101),Z3321,Z4159⟩,⟨Z1033,(R Z2219 u123 123),Z3616,Z1033⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),(R Z1337 u122 122),(R (R Z2563 u52 52) u58 58),Z3874⟩,⟨(R (R (R u12 (R Z589 u10 10) 12) u28 28) u44 44),(R u32 Z1620 32),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),Z4025⟩,⟨Z896,(R u101 Z1939 101),Z3433,Z896⟩,⟨(R u85 Z1066 85),(R u101 Z2316 101),Z3661,(R u85 Z1066 85)⟩⟩⟩,⟨⟨⟨Z35,Z1128,(R Z2376 u106 106),Z3749⟩,⟨Z392,(R Z1392 u123 123),(R (R Z2696 u100 100) u120 120),Z3910⟩,⟨(R u78 Z714 78),(R (R Z1760 u100 100) u106 106),(R u121 Z3150 121),Z4060⟩,⟨Z931,Z2052,Z3514,Z931⟩⟩,⟨⟨(R u1 Z91 1),Z1220,Z2435,Z3776⟩,⟨(R u65 Z443 65),(R u85 Z1482 85),Z2797,(R Z3978 u15 15)⟩,⟨Z767,(R (R (R u36 Z1842 36) u44 44) u52 52),(R Z3207 u122 122),(R Z4134 u51 51)⟩,⟨Z983,(R (R (R u42 (R Z2143 u10 10) 42) u44 44) u58 58),Z3575,Z983⟩⟩,⟨⟨(R u12 Z149 12),Z1282,Z2484,Z3841⟩,⟨(R Z538 u15 15),(R u78 Z1532 78),(R (R (R u57 Z2929 57) u58 58) u59 59),(R Z4003 u51 51)⟩,⟨(R u78 Z818 78),(R u37 Z1907 37),Z3327,(R u78 Z818 78)⟩,⟨Z1038,Z2255,Z3620,Z1038⟩⟩,⟨⟨Z285,Z1341,(R Z2588 u122 122),Z3878⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R (R u32 (R Z1632 u28 28) 32) u64 64),Z3096,Z4031⟩,⟨Z901,(R u101 Z1985 101),Z3439,Z901⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2325,Z3668,(R u85 (R Z1075 u69 69) 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),(R u21 Z1081 21),(R u42 Z2341 42),Z3712⟩,⟨(R u78 Z293 78),Z1369,Z2630,Z3883⟩,⟨(R u78 Z651 78),Z1712,(R (R Z3101 u122 122) u123 123),Z4041⟩,⟨Z920,(R u101 Z1999 101),Z3491,Z920⟩⟩,⟨⟨(R u65 Z63 65),(R u85 Z1167 85),(R u63 Z2394 63),Z3758⟩,⟨Z403,Z1435,(R u101 (R u85 Z2746 85) 101),(R Z3961 u15 15)⟩,⟨(R u78 Z719 78),Z1808,(R (R Z3181 u58 58) u64 64),Z4088⟩,⟨(R (R Z959 u23 23) u51 51),(R u57 (R u42 Z2067 42) 57),Z3524,(R (R Z959 u23 23) u51 51)⟩⟩,⟨⟨(R u65 Z115 65),(R u57 Z1242 57),(R (R Z2460 u44 44) u64 64),Z3816⟩,⟨(R u78 Z491 78),(R u85 Z1493 85),(R Z2803 u120 120),Z3984⟩,⟨Z773,(R u101 Z1889 101),(R (R (R Z3312 u96 96) u120 120) u127 127),Z4143⟩,⟨(R (R Z1013 u28 28) u52 52),(R (R Z2194 u44 44) u59 59),Z3591,(R (R Z1013 u28 28) u52 52)⟩⟩,⟨⟨(R u36 Z157 36),(R (R (R Z1312 u10 10) u28 28) u58 58),(R (R (R Z2511 u33 33) u51 51) u53 53),Z3861⟩,⟨Z556,(R u78 Z1545 78),(R u121 Z2943 121),Z4012⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1932 101),Z3337,(R u21 (R u1 Z849 1) 21)⟩,⟨(R u21 Z1046 21),(R u37 Z2278 37),Z3651,(R u21 Z1046 21)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u85 Z1104 85),Z2358,Z3718⟩,⟨Z335,Z1378,(R Z2644 u123 123),Z3899⟩,⟨(R Z670 u69 69),(R u42 (R u36 Z1727 36) 42),(R u57 Z3111 57),Z4047⟩,⟨Z924,(R u56 (R u36 Z2023 36) 56),Z3501,Z924⟩⟩,⟨⟨(R u65 Z68 65),(R u32 Z1193 32),Z2413,Z3762⟩,⟨(R u1 Z417 1),Z1447,(R u56 Z2766 56),(R Z3965 u15 15)⟩,⟨(R u78 Z723 78),(R Z1814 u100 100),Z3187,Z4124⟩,⟨Z970,(R u121 Z2102 121),Z3564,Z970⟩⟩,⟨⟨(R u65 Z126 65),Z1256,Z2473,Z3828⟩,⟨(R u12 Z515 12),(R u32 Z1504 32),(R (R u56 (R Z2885 u52 52) 56) u64 64),Z3992⟩,⟨Z777,(R u101 Z1894 101),Z3317,(R Z4151 u51 51)⟩,⟨Z1020,Z2205,Z3613,Z1020⟩⟩,⟨⟨(R u36 (R u12 Z161 12) 36),Z1328,Z2551,Z3866⟩,⟨(R Z562 u76 76),Z1596,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z4018⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1936 101),Z3425,(R u85 (R u65 Z875 65) 85)⟩,⟨(R u85 Z1062 85),(R u37 Z2291 37),Z3656,(R u85 Z1062 85)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u85 Z1109 85),(R u78 Z2370 78),Z3742⟩,⟨Z384,(R Z1389 u123 123),Z2677,Z3905⟩,⟨(R u78 Z706 78),(R u42 Z1732 42),(R u57 Z3124 57),Z4056⟩,⟨Z928,(R u56 (R u36 Z2030 36) 56),Z3509,Z928⟩⟩,⟨⟨Z87,(R u56 Z1201 56),Z2426,Z3769⟩,⟨(R u65 Z437 65),(R u85 Z1475 85),Z2771,(R Z3973 u15 15)⟩,⟨Z762,(R u36 Z1831 36),Z3199,Z4130⟩,⟨Z980,(R (R (R u42 Z2138 42) u44 44) u58 58),Z3570,Z980⟩⟩,⟨⟨(R u65 Z130 65),(R u121 Z1274 121),Z2480,Z3832⟩,⟨(R u12 Z522 12),(R u32 Z1515 32),(R u57 Z2926 57),Z4000⟩,⟨(R u78 Z805 78),(R u101 (R Z1904 u69 69) 101),Z3322,Z4165⟩,⟨Z1035,(R Z2220 u123 123),Z3617,Z1035⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),(R Z1338 u122 122),(R (R Z2565 u52 52) u58 58),Z3875⟩,⟨(R (R (R u12 Z590 12) u28 28) u44 44),(R (R u32 (R (R Z1628 u28 28) u31 31) 32) u64 64),(R (R (R (R (R Z3077 u28 28) u44 44) u52 52) u59 59) u64 64),Z4026⟩,⟨Z897,(R u101 Z1940 101),Z3434,Z897⟩,⟨(R u85 Z1068 85),(R u101 Z2317 101),Z3663,(R u85 Z1068 85)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u85 Z1156 85),Z2382,Z3752⟩,⟨Z396,(R Z1393 u123 123),(R (R Z2698 u100 100) u120 120),(R Z3911 u51 51)⟩,⟨(R u78 Z715 78),(R (R Z1762 u100 100) u106 106),(R Z3155 u127 127),Z4062⟩,⟨Z932,(R (R Z2058 u100 100) u120 120),Z3515,Z932⟩⟩,⟨⟨(R u1 Z92 1),(R (R Z1230 u96 96) u120 120),Z2439,Z3778⟩,⟨(R u65 Z447 65),(R u85 Z1484 85),Z2798,(R Z3979 u15 15)⟩,⟨Z769,(R (R (R u36 Z1843 36) u44 44) u52 52),(R Z3209 u122 122),Z4136⟩,⟨Z985,Z2170,Z3577,Z985⟩⟩,⟨⟨(R u36 (R u12 Z150 12) 36),Z1288,Z2485,Z3854⟩,⟨Z550,Z1533,(R u121 Z2939 121),(R Z4004 u51 51)⟩,⟨Z830,(R u37 Z1908 37),Z3328,Z830⟩,⟨Z1039,(R (R (R Z2271 u76 76) u100 100) u106 106),Z3644,Z1039⟩⟩,⟨⟨(R u78 Z287 78),(R (R (R Z1363 u28 28) u31 31) u59 59),(R Z2589 u122 122),Z3879⟩,⟨(R u78 Z645 78),(R u101 (R u65 Z1692 65) 101),Z3097,Z4032⟩,⟨Z903,(R u101 Z1986 101),Z3447,Z903⟩,⟨Z1076,Z2329,Z3670,Z1076⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u21 Z1083 21),Z2343,Z3713⟩,⟨Z331,Z1372,Z2636,Z3886⟩,⟨(R u78 Z654 78),(R u42 (R u36 Z1723 36) 42),(R (R Z3102 u122 122) u123 123),Z4042⟩,⟨Z921,(R Z2009 u119 119),Z3495,Z921⟩⟩,⟨⟨(R u65 Z64 65),(R u85 Z1169 85),(R (R Z2404 u15 15) u39 39),Z3759⟩,⟨Z404,(R (R Z1441 u76 76) u96 96),Z2753,(R Z3962 u15 15)⟩,⟨(R u78 Z720 78),Z1809,(R Z3183 u58 58),(R Z4090 u51 51)⟩,⟨(R (R Z962 u23 23) u51 51),(R u57 (R u42 Z2070 42) 57),Z3525,(R (R Z962 u23 23) u51 51)⟩⟩,⟨⟨(R u65 Z116 65),(R u57 Z1245 57),(R (R Z2461 u44 44) u64 64),Z3817⟩,⟨(R u78 Z502 78),Z1496,(R u56 (R u55 Z2862 55) 56),Z3985⟩,⟨Z774,(R u101 Z1890 101),(R (R Z3313 u96 96) u127 127),Z4145⟩,⟨(R (R Z1014 u28 28) u52 52),(R (R Z2195 u44 44) u59 59),Z3598,(R (R Z1014 u28 28) u52 52)⟩⟩,⟨⟨(R u12 Z158 12),(R (R (R Z1314 u10 10) u28 28) u58 58),(R u121 Z2516 121),Z3862⟩,⟨Z557,(R u78 Z1546 78),(R u121 Z2944 121),Z4013⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1933 101),Z3339,(R u85 (R u65 Z862 65) 85)⟩,⟨(R u21 Z1053 21),(R u37 Z2281 37),Z3652,(R u21 Z1053 21)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1106 85),(R u78 Z2359 78),Z3719⟩,⟨Z344,Z1379,(R (R Z2645 u119 119) u123 123),Z3900⟩,⟨(R u78 Z698 78),(R u36 Z1728 36),(R u57 Z3112 57),Z4048⟩,⟨Z925,(R u36 Z2024 36),Z3505,Z925⟩⟩,⟨⟨(R u65 Z69 65),(R u56 (R u32 Z1197 32) 56),Z2415,Z3763⟩,⟨(R u1 Z421 1),(R u21 Z1452 21),(R u56 Z2767 56),(R Z3968 u15 15)⟩,⟨Z756,(R u36 Z1819 36),Z3188,Z4125⟩,⟨Z971,(R u121 Z2106 121),Z3566,Z971⟩⟩,⟨⟨(R u65 Z127 65),(R u121 Z1265 121),Z2474,Z3829⟩,⟨(R u12 Z516 12),Z1507,(R u57 Z2923 57),Z3997⟩,⟨(R u32 (R u12 Z794 12) 32),(R u101 Z1895 101),Z3318,(R Z4152 u51 51)⟩,⟨Z1022,Z2211,Z3614,Z1022⟩⟩,⟨⟨Z173,Z1331,Z2560,Z3868⟩,⟨(R u12 Z570 12),(R (R Z1601 u96 96) u127 127),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z4021⟩,⟨Z883,(R u101 Z1937 101),Z3427,Z883⟩,⟨(R u85 Z1064 85),(R u101 Z2304 101),Z3658,(R u85 Z1064 85)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u85 Z1111 85),(R u78 Z2371 78),Z3746⟩,⟨Z389,(R Z1390 u123 123),Z2682,Z3908⟩,⟨(R u78 Z707 78),Z1757,(R u121 Z3137 121),Z4057⟩,⟨Z929,(R u56 Z2031 56),Z3510,Z929⟩⟩,⟨⟨Z88,(R u56 (R u32 Z1202 32) 56),(R Z2429 u127 127),Z3773⟩,⟨(R u65 Z440 65),(R u85 Z1478 85),(R Z2778 u53 53),(R (R Z3974 u15 15) u51 51)⟩,⟨Z764,(R (R (R u36 Z1839 36) u44 44) u52 52),(R Z3205 u122 122),Z4131⟩,⟨Z981,(R (R (R u42 (R Z2140 u10 10) 42) u44 44) u58 58),Z3572,Z981⟩⟩,⟨⟨Z139,(R u121 Z1277 121),Z2482,Z3833⟩,⟨Z528,Z1518,(R u57 Z2927 57),Z4001⟩,⟨(R u78 Z807 78),Z1905,Z3323,(R u78 Z807 78)⟩,⟨Z1036,(R Z2221 u123 123),Z3618,Z1036⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),(R Z1339 u122 122),(R (R Z2567 u52 52) u58 58),Z3876⟩,⟨(R (R (R u12 (R Z591 u10 10) 12) u28 28) u44 44),(R (R u32 (R (R Z1629 u28 28) u31 31) 32) u64 64),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),(R Z4027 u51 51)⟩,⟨Z898,(R u101 Z1941 101),Z3436,Z898⟩,⟨(R u85 Z1069 85),(R u101 Z2320 101),Z3665,(R u85 Z1069 85)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u85 Z1157 85),Z2383,Z3754⟩,⟨Z400,Z1422,(R (R Z2699 u100 100) u120 120),Z3913⟩,⟨(R u78 Z716 78),Z1765,Z3158,Z4063⟩,⟨Z934,(R (R Z2060 u100 100) u120 120),Z3517,Z934⟩⟩,⟨⟨(R u1 Z102 1),(R (R Z1232 u96 96) u120 120),Z2444,Z3780⟩,⟨(R u65 Z449 65),(R u85 Z1487 85),Z2799,Z3981⟩,⟨Z770,(R (R (R u36 Z1844 36) u44 44) u52 52),(R Z3210 u122 122),Z4138⟩,⟨Z989,Z2188,Z3578,Z989⟩⟩,⟨⟨(R u36 Z151 36),Z1293,Z2486,Z3858⟩,⟨Z551,(R u78 Z1536 78),(R u121 Z2940 121),Z4006⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1910 37),Z3331,(R u21 (R u1 Z836 1) 21)⟩,⟨Z1040,(R (R (R Z2273 u76 76) u100 100) u106 106),Z3645,Z1040⟩⟩,⟨⟨(R u78 Z288 78),(R (R (R Z1364 u28 28) u31 31) u59 59),(R Z2591 u122 122),Z3880⟩,⟨(R u78 Z647 78),(R u101 (R u65 Z1698 65) 101),Z3098,Z4034⟩,⟨Z904,(R u101 Z1988 101),Z3449,Z904⟩,⟨(R u21 Z1077 21),(R u42 Z2330 42),Z3707,(R u21 Z1077 21)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
